/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Iris.Algebra.Excl
public import Iris.Instances.IProp
public import Iris.ProofMode
public import Iris.Examples.FirstOrderProcesses

/-!
# First-order weakest preconditions

The WP starts with an empty trace and carries the current history through its
continuations. Each labeled step extends the exclusively owned newest-first trace
and checks the monitor on the new history. Ticks preserve the trace, and returns
check the value postcondition at the final history.
-/

public section

namespace Iris.Examples.FirstOrderProcesses

open Iris BI OFE COFE

section GhostState

/-- Ghost state for a single, exclusively owned trace. -/
class TraceG (GF : BundledGFunctors) (Label : Type) where
  elem : ElemG GF (constOF (Excl (DiscreteO (List Label))))

attribute [reducible, instance] TraceG.elem

/-- The ghost name of the trace in the current proof context. -/
class TraceName (Label : Type) where
  name : GName

variable {GF : BundledGFunctors} {Label : Type} [TraceG GF Label]
variable [trace : TraceName Label]
local bi (IProp GF)

/-- Exclusive ownership of the entire newest-first trace. -/
@[expose] def TraceOwn (tr : List Label) : IProp GF :=
  iOwn (E := TraceG.elem) trace.name (Excl.excl (DiscreteO.mk tr))

omit [TraceName Label] in
theorem trace_alloc :
    ⊢ |==> (∃ name : TraceName Label, letI := name; TraceOwn (GF := GF) ([] : List Label)) := by
  imod iOwn_alloc (E := TraceG.elem (Label := Label)) (Excl.excl (DiscreteO.mk [])) trivial with ⟨%γ, Hown⟩
  imodintro
  iexists (⟨γ⟩ : TraceName Label)
  unfold TraceOwn
  iexact Hown

theorem trace_exclusive (tr₁ tr₂ : List Label) :
    TraceOwn (GF := GF) tr₁ ∗ TraceOwn tr₂ ⊢ False := by
  unfold TraceOwn
  iintro H
  ihave H := iOwn_cmraValid_op $$ H
  icases internalCmraValid_discrete $$ H with %h
  exact h.elim

theorem trace_push (tr : List Label) (a : Label) :
    TraceOwn (GF := GF) tr ⊢ |==> TraceOwn (a :: tr) :=
  iOwn_update (Update.exclusive trivial)

end GhostState

section WeakestPre

variable {GF : BundledGFunctors} {Value Label : Type}
variable [COFE Value] [COFE Label] [Inhabited Label] [TraceG GF Label]
local bi (IProp GF)

/-- Which runs must satisfy the partial safety specification. -/
inductive TraceChoice where
  | demonic
  | angelic

variable [TraceName Label]
variable (Mon : List Label -n> IProp GF) (VP : List Label -n> (Value → IProp GF))

/-- A labeled edge records the label, checks the monitor, and advances the WP. -/
noncomputable abbrev traceStep (R : List Label → Proc Value Label → IProp GF)
    (tr : List Label) (a : Label) (q : Proc Value Label) : IProp GF :=
  iprop(|==> (TraceOwn (a :: tr) ∗ Mon (a :: tr) ∗ ▷ R (a :: tr) q))

@[expose] noncomputable def traceWPPre (choice : TraceChoice)
    (R : List Label → Proc Value Label → IProp GF)
    (tr : List Label) (p : Proc Value Label) : IProp GF :=
  match unfold p with
  | .inl v => iprop(TraceOwn tr -∗ VP tr v)
  | .inr (.inl q) => iprop(TraceOwn tr -∗ TraceOwn tr ∗ ▷ R tr q.car)
  | .inr (.inr s) => iprop(TraceOwn tr -∗
    match choice with
    | .demonic => iprop(∀ (a : Label) (q : Later (Proc _ _)),
        ⌜(a, q) ∈ s⌝ -∗ traceStep Mon R tr a q.car)
    | .angelic => iprop(∃ (a : Label) (q : Later (Proc _ _)),
        ⌜(a, q) ∈ s⌝ ∗ traceStep Mon R tr a q.car))

instance : Contractive (traceWPPre Mon VP choice) where
  distLater_dist := by
    intro n R R' h tr p
    have hstep (a : Label) (q : Proc Value Label) :
        traceStep Mon R tr a q ≡{n}≡ traceStep Mon R' tr a q :=
      bupd_ne.ne (sep_ne.ne .rfl (sep_ne.ne .rfl
        (Contractive.distLater_dist (fun m hm => h m hm (a :: tr) q))))
    unfold traceWPPre
    split
    · exact .rfl
    · exact wand_ne.ne .rfl (sep_ne.ne .rfl
        (Contractive.distLater_dist (fun m hm => h m hm tr _)))
    · apply wand_ne.ne .rfl
      split
      · exact forall_ne fun a => forall_ne fun q => wand_ne.ne .rfl (hstep a q.car)
      · exact exists_ne fun a => exists_ne fun q => sep_ne.ne .rfl (hstep a q.car)

/-- The continuation WP at the trace recorded so far. -/
@[expose] noncomputable def traceWPAt (choice : TraceChoice) :
    List Label → Proc Value Label → IProp GF :=
  fixpoint (traceWPPre Mon VP choice)

noncomputable abbrev wpaTraceAt := traceWPAt Mon VP .demonic
noncomputable abbrev wpeTraceAt := traceWPAt Mon VP .angelic

/-- The WP of a process starting with an empty trace. -/
noncomputable abbrev traceWP (choice : TraceChoice) := traceWPAt Mon VP choice []

/-- Every run must pass the monitor after each label and satisfy the postcondition if it returns.
A run that diverges while passing the monitor is safe. -/
noncomputable abbrev wpaTrace := traceWP Mon VP .demonic

/-- An angelic run must pass the monitor after each label and satisfy the postcondition if it
returns. Guarded existential choice permits safe divergence. -/
noncomputable abbrev wpeTrace := traceWP Mon VP .angelic

theorem traceWP_unfold (choice : TraceChoice) (tr : List Label) (p : Proc Value Label) :
    traceWPAt Mon VP choice tr p =
      traceWPPre Mon VP choice (traceWPAt Mon VP choice) tr p := by
  unfold traceWPAt
  exact congrArg (fun R => R tr p) (fixpoint_unfold (traceWPPre Mon VP choice).toContractiveHom)

theorem traceWP_ret (choice : TraceChoice) (tr : List Label) (v : Value) :
    traceWPAt Mon VP choice tr (Proc.Ret v) = iprop(TraceOwn tr -∗ VP tr v) := by
  conv => lhs; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Ret, unfold_fold]

theorem traceWP_tick (choice : TraceChoice) (tr : List Label) (q : Proc Value Label) :
    traceWPAt Mon VP choice tr (Proc.Tick q) =
      iprop(TraceOwn tr -∗ TraceOwn tr ∗ ▷ traceWPAt Mon VP choice tr q) := by
  conv => lhs; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Tick, Proc.Tau, unfold_fold]

theorem wpaTrace_branch (tr : List Label) (s : Hyperspace (Label × Later (Proc Value Label))) :
    wpaTraceAt Mon VP tr (Proc.Branch s) =
      iprop(TraceOwn tr -∗ ∀ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ -∗ traceStep Mon (wpaTraceAt Mon VP) tr a q.car) := by
  conv => lhs; unfold wpaTraceAt; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Branch, unfold_fold]

theorem wpeTrace_branch (tr : List Label) (s : Hyperspace (Label × Later (Proc Value Label))) :
    wpeTraceAt Mon VP tr (Proc.Branch s) =
      iprop(TraceOwn tr -∗ ∃ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ ∗ traceStep Mon (wpeTraceAt Mon VP) tr a q.car) := by
  conv => lhs; unfold wpeTraceAt; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Branch, unfold_fold]

theorem traceStep_intro {R : List Label → Proc Value Label → IProp GF}
    (tr : List Label) (a : Label) (q : Proc Value Label) :
    TraceOwn tr ∗ (Mon (a :: tr) ∗ ▷ R (a :: tr) q) ⊢ traceStep Mon R tr a q := by
  unfold traceStep
  iintro ⟨Hown, Hmon, Hwp⟩
  imod trace_push tr a $$ Hown with Hown
  imodintro
  iframe Hown Hmon Hwp

omit [TraceName Label] in
/-- Allocate the empty trace for a fresh run. -/
theorem traceWP_start (choice : TraceChoice) (p : Proc Value Label)
    (hwp : ∀ [TraceName Label], ⊢ traceWP Mon VP choice p) :
    ⊢ |==> (∃ name : TraceName Label, letI := name;
      iprop(TraceOwn ([] : List Label) ∗ traceWP Mon VP choice p)) := by
  imod trace_alloc (Label := Label) with ⟨%name, Hown⟩
  letI := name
  imodintro
  iexists name
  iframe Hown
  exact hwp

theorem wpaTrace_branch_intro (tr : List Label)
    (s : Hyperspace (Label × Later (Proc Value Label))) :
    (∀ (a : Label) (q : Later (Proc Value Label)), ⌜(a, q) ∈ s⌝ -∗
      Mon (a :: tr) ∗ ▷ wpaTraceAt Mon VP (a :: tr) q.car) ⊢
      wpaTraceAt Mon VP tr (Proc.Branch s) := by
  rw [wpaTrace_branch]
  iintro H Hown %a %q %hmem
  iapply traceStep_intro $$ [$Hown H]
  iapply H $$ %a %q %hmem

theorem wpeTrace_branch_intro (tr : List Label) {a : Label} {q : Later (Proc Value Label)}
    {s : Hyperspace (Label × Later (Proc Value Label))} (h : (a, q) ∈ s) :
    Mon (a :: tr) ∗ ▷ wpeTraceAt Mon VP (a :: tr) q.car ⊢
      wpeTraceAt Mon VP tr (Proc.Branch s) := by
  rw [wpeTrace_branch]
  iintro H Hown
  iexists a, q
  iframe %h
  iapply traceStep_intro $$ [$Hown $H]

theorem traceWP_act (choice : TraceChoice) (tr : List Label) (a : Label) (q : Proc Value Label) :
    traceWPAt Mon VP choice tr (act a q) =
      iprop(TraceOwn tr -∗ traceStep Mon (traceWPAt Mon VP choice) tr a q) := by
  unfold act
  apply BIBase.BiEntails.to_eq
  cases choice
  · change wpaTraceAt Mon VP tr (Proc.Branch (one_succ a q)) ⊣⊢ _
    rw [wpaTrace_branch]
    constructor
    · iintro H Hown
      iapply H $$ Hown %a %(Later.next q) %(Hyperspace.mem_singleton _ _ |>.mpr rfl)
    · iintro H Hown %b %r %hmem
      cases (Hyperspace.mem_singleton _ _).mp hmem
      iapply H $$ Hown
  · change wpeTraceAt Mon VP tr (Proc.Branch (one_succ a q)) ⊣⊢ _
    rw [wpeTrace_branch]
    constructor
    · iintro H Hown
      icases H $$ Hown with ⟨%b, %r, %hmem, H⟩
      cases (Hyperspace.mem_singleton _ _).mp hmem
      iexact H
    · iintro H Hown
      iexists a, Later.next q
      have hmem : (a, Later.next q) ∈ one_succ a q := (Hyperspace.mem_singleton ..).mpr rfl
      iframe %hmem
      iapply H $$ Hown

theorem traceWP_act_intro (choice : TraceChoice) (tr : List Label) (a : Label) (q : Proc Value Label) :
    Mon (a :: tr) ∗ ▷ traceWPAt Mon VP choice (a :: tr) q ⊢
      traceWPAt Mon VP choice tr (act a q) := by
  rw [traceWP_act]
  iintro H Hown
  iapply traceStep_intro $$ [$Hown $H]

theorem wpaTrace_step_elim {p q : Proc Value Label} {a : Label} (tr : List Label)
    (h : ⊢ trans unfold p a (Later.next q)) :
    TraceOwn tr ∗ wpaTraceAt Mon VP tr p ⊢
      traceStep Mon (wpaTraceAt Mon VP) tr a q := by
  obtain ⟨s, hunf, hmem⟩ := (trans_valid_iff unfold p a (Later.next q)).mp h
  have hp : p = Proc.Branch s := by
    apply unfold_inj
    simpa [Proc.Branch, unfold_fold] using hunf
  rw [hp, wpaTrace_branch]
  iintro ⟨Hown, H⟩
  iapply H $$ Hown %a %(Later.next q) %hmem

theorem wpeTrace_step_intro {p q : Proc Value Label} {a : Label} (tr : List Label)
    (h : ⊢ trans unfold p a (Later.next q)) :
    Mon (a :: tr) ∗ ▷ wpeTraceAt Mon VP (a :: tr) q ⊢ wpeTraceAt Mon VP tr p := by
  obtain ⟨s, hunf, hmem⟩ := (trans_valid_iff unfold p a (Later.next q)).mp h
  have hp : p = Proc.Branch s := by
    apply unfold_inj
    simpa [Proc.Branch, unfold_fold] using hunf
  rw [hp]
  exact wpeTrace_branch_intro Mon VP tr hmem

theorem wpeTrace_branch_elim (tr : List Label)
    (s : Hyperspace (Label × Later (Proc Value Label))) :
    TraceOwn tr ∗ wpeTraceAt Mon VP tr (Proc.Branch s) ⊢
      ∃ (a : Label) (q : Later (Proc Value Label)), ⌜(a, q) ∈ s⌝ ∗
        traceStep Mon (wpeTraceAt Mon VP) tr a q.car := by
  rw [wpeTrace_branch]
  iintro ⟨Hown, H⟩
  iapply H $$ Hown

end WeakestPre

/-! ## Trace runs -/

section Runs

variable {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]

/-- A process and its newest-first trace. -/
abbrev TraceConfig (Value Label : Type) [COFE Value] [COFE Label] [Inhabited Label] := Proc Value Label × List Label

/-- An unlabeled tick leaves the trace alone. A branch records its selected label. -/
inductive TraceTransition : TraceConfig Value Label →
    Option Label → TraceConfig Value Label → Prop where
  | tick (q : Proc Value Label) (tr : List Label) :
      TraceTransition (Proc.Tick q, tr) none (q, tr)
  | action (tr : List Label) {s : Hyperspace (Label × Later (Proc Value Label))}
      {a : Label} {q : Later (Proc Value Label)} (h : (a, q) ∈ s) :
      TraceTransition (Proc.Branch s, tr) (some a) (q.car, a :: tr)

/-- Finite executions, counting both ticks and labeled steps. The check is evaluated
on the selected event and the trace after that step. -/
inductive TraceRun (check : Option Label → List Label → Prop) :
    Nat → TraceConfig Value Label → TraceConfig Value Label → Prop where
  | nil (c) : TraceRun check 0 c c
  | cons {c d e obs n} : TraceTransition c obs d → check obs d.2 → TraceRun check n d e →
      TraceRun check (n + 1) c e

abbrev TraceSteps := TraceRun (Value := Value) (Label := Label) (fun _ _ => True)

@[expose] def traceCheck (safe : List Label → Prop) (obs : Option Label) (tr : List Label) : Prop :=
  obs.elim True (fun _ => safe tr)

abbrev SafeTraceSteps (safe : List Label → Prop) :=
  TraceRun (Value := Value) (Label := Label) (traceCheck safe)

theorem TraceRun.mono {check check' : Option Label → List Label → Prop} {n : Nat}
    {c d : TraceConfig Value Label} (run : TraceRun check n c d)
    (entails : ∀ obs tr, check obs tr → check' obs tr) : TraceRun check' n c d := by
  induction run with
  | nil c => exact .nil c
  | cons step h _ ih => exact .cons step (entails _ _ h) ih

omit [COFE Label] [Inhabited Label] in
private theorem traceCheck_mono {safe safe' : List Label → Prop}
    (h : ∀ tr, safe tr → safe' tr) (obs : Option Label) (tr : List Label) :
    traceCheck safe obs tr → traceCheck safe' obs tr := by
  cases obs
  · exact id
  · exact h tr

/-- A finite execution can record this trace and stop at any reached process. -/
@[expose] def HasTrace (p : Proc Value Label) (tr : List Label) : Prop :=
  ∃ n q, TraceSteps n (p, []) (q, tr)

/-- A finite execution records this trace and returns the given value. -/
@[expose] def ReturnsWithTrace (p : Proc Value Label) (tr : List Label) (v : Value) : Prop :=
  ∃ n, TraceSteps n (p, []) (Proc.Ret v, tr)

/-- An angelic execution meets the monitor for the given horizon, or returns safely
before the horizon. Ticks consume a step of the horizon. -/
inductive SafeThrough (safe : List Label → Prop) (post : List Label → Value → Prop) :
    Nat → TraceConfig Value Label → Prop where
  | zero (c) : SafeThrough safe post 0 c
  | ret {n tr v} : post tr v → SafeThrough safe post (n + 1) (Proc.Ret v, tr)
  | step {n c d obs} : TraceTransition c obs d → traceCheck safe obs d.2 →
      SafeThrough safe post n d → SafeThrough safe post (n + 1) c

theorem SafeThrough.runs {safe : List Label → Prop} {post : List Label → Value → Prop}
    {n : Nat} {c : TraceConfig Value Label} (h : SafeThrough safe post n c) :
    (∃ d, SafeTraceSteps safe n c d) ∨
      ∃ k < n, ∃ tr v, SafeTraceSteps safe k c (Proc.Ret v, tr) ∧ post tr v := by
  induction h with
  | zero c => exact .inl ⟨c, .nil c⟩
  | @ret n tr v hp => exact .inr ⟨0, Nat.zero_lt_succ n, tr, v, .nil _, hp⟩
  | @step n c d obs hstep hsafe _ ih =>
    rcases ih with ⟨e, he⟩ | ⟨k, hk, tr, v, hr, hp⟩
    · exact .inl ⟨e, .cons hstep hsafe he⟩
    · exact .inr ⟨k + 1, Nat.succ_lt_succ hk, tr, v, .cons hstep hsafe hr, hp⟩

/-- The monitor holds at the end of a safe run whenever the final trace is nonempty
and the starting trace already satisfies the same invariant. -/
theorem SafeTraceSteps.monitor {safe : List Label → Prop} {n : Nat}
    {c d : TraceConfig Value Label} (run : SafeTraceSteps safe n c d)
    (initial : c.2 ≠ [] → safe c.2) : d.2 ≠ [] → safe d.2 := by
  induction run with
  | nil => exact initial
  | cons step hsafe _ ih =>
    apply ih
    cases step with
    | tick => exact initial
    | action => exact fun _ => hsafe

/-- An infinite execution with one selected, monitor-safe transition at each step. -/
@[expose] def SafeInfiniteRun (safe : List Label → Prop) (c : TraceConfig Value Label) : Prop :=
  ∃ run : Nat → TraceConfig Value Label, run 0 = c ∧
    ∀ n, ∃ obs, TraceTransition (run n) obs (run (n + 1)) ∧ traceCheck safe obs (run (n + 1)).2

private def HasSafePrefix (safe : List Label → Prop) (n : Nat) (c : TraceConfig Value Label) : Prop :=
  ∃ d, SafeTraceSteps safe n c d

private theorem HasSafePrefix.shorten {safe : List Label → Prop} {m n : Nat}
    {c : TraceConfig Value Label} (hle : m ≤ n) (h : HasSafePrefix safe n c) :
    HasSafePrefix safe m c := by
  obtain ⟨d, run⟩ := h
  induction run generalizing m with
  | nil c => cases Nat.eq_zero_of_le_zero hle; exact ⟨c, .nil c⟩
  | @cons c d e obs n step hs _ ih =>
    cases m with
    | zero => exact ⟨c, .nil c⟩
    | succ m =>
      obtain ⟨endConfig, rest⟩ := ih (Nat.le_of_succ_le_succ hle)
      exact ⟨endConfig, .cons step hs rest⟩

private theorem HasSafePrefix.transfer {safe : List Label → Prop}
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {n : Nat} {c c' : TraceConfig Value Label}
    (h : HasSafePrefix safe n c) (hd : c ≡{n}≡ c') : HasSafePrefix safe n c' := by
  obtain ⟨d, run⟩ := h
  induction run generalizing c' with
  | nil => exact ⟨c', .nil c'⟩
  | @cons c d e obs n step hs _ ih =>
    obtain ⟨p', tr'⟩ := c'
    have htr := dist_snd hd
    have hu := unfold.ne.ne (dist_fst hd)
    cases step with
    | tick q tr =>
      change unfold (Proc.Tick q) ≡{n + 1}≡ unfold p' at hu
      simp only [Proc.Tick, Proc.Tau, Hom.comp_apply, unfold_fold] at hu
      rcases hp' : unfold p' with v | d' | s' <;> rw [hp'] at hu
      · cases hu
      · have dists : DistLater (n + 1) q d'.car := dist_ext_left (dist_ext_right hu)
        have eq : p' = Proc.Tick d'.car := by
          apply unfold_inj
          simpa [Proc.Tick, Proc.Tau, unfold_fold] using hp'
        obtain ⟨result, tail⟩ := ih (c' := (d'.car, tr'))
          (dist_prod_ext (dists.dist_lt (Nat.lt_succ_self n)) (htr.lt (Nat.lt_succ_self n)))
        exact ⟨result, eq ▸ .cons (.tick d'.car tr') trivial tail⟩
      · cases (dist_ext_right hu : (Sum.inl (Later.next q) ≡{n + 1}≡ Sum.inr s'))
    | action tr hmem =>
      rename_i s a q tail
      change unfold (Proc.Branch s) ≡{n + 1}≡ unfold p' at hu
      simp only [Proc.Branch, unfold_fold] at hu
      rcases hp' : unfold p' with v | d' | s' <;> rw [hp'] at hu
      · cases hu
      · cases (dist_ext_right hu : (Sum.inr s ≡{n + 1}≡ Sum.inl d'))
      · have hss' : s ≡{n + 1}≡ s' := dist_ext_right (dist_ext_right hu)
        have hm : Hyperspace.mem (a, q) s' (n + 1) :=
          (Hyperspace.internalMem_ne2.ne (.rfl : (a, q) ≡{n + 1}≡ (a, q)) hss'
            (Nat.le_refl _)).mp (hmem (n + 1))
        obtain ⟨⟨a', q'⟩, hm', hedge⟩ := Hyperspace.exists_mem_of_memN hm
        have htrace : a :: tr ≡{n + 1}≡ a' :: tr' := .cons (dist_fst hedge) htr
        have htarget : (q.car, a :: tr) ≡{n}≡ (q'.car, a' :: tr') :=
          dist_prod_ext ((dist_snd hedge).dist_lt (Nat.lt_succ_self n)) (htrace.lt (Nat.lt_succ_self n))
        have eq : p' = Proc.Branch s' := by
          apply unfold_inj
          simpa [Proc.Branch, unfold_fold] using hp'
        obtain ⟨result, tail⟩ := ih (c' := (q'.car, a' :: tr')) htarget
        exact ⟨result, eq ▸ .cons (.action tr' hm') (stable (htrace.le (Nat.zero_le _)) hs) tail⟩

private theorem unbounded_step {safe : List Label → Prop}
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {c : TraceConfig Value Label} (h : ∀ n, HasSafePrefix safe n c) :
    ∃ d obs, TraceTransition c obs d ∧ traceCheck safe obs d.2 ∧ ∀ n, HasSafePrefix safe n d := by
  obtain ⟨p, tr⟩ := c
  rcases hu : unfold p with v | q | s
  · obtain ⟨d, run⟩ := h 1
    cases run with
    | cons step _ _ =>
      cases step <;> simp [Proc.Tick, Proc.Tau, Proc.Branch, unfold_fold] at hu
  · have hp : p = Proc.Tick q.car := by
      apply unfold_inj
      simpa [Proc.Tick, Proc.Tau, unfold_fold] using hu
    refine ⟨(q.car, tr), none, hp ▸ .tick q.car tr, trivial, fun n => ?_⟩
    obtain ⟨d, run⟩ := h (n + 1)
    cases run with
    | cons step _ tail =>
      cases step with
      | tick q' _ =>
        have heq : Later.next q' = q := by
          simpa [Proc.Tick, Proc.Tau, unfold_fold] using hu
        exact ⟨d, (congrArg Later.car heq) ▸ tail⟩
      | action => simp [Proc.Branch, unfold_fold] at hu
  · let P (n : Nat) (edge : Label × Later (Proc Value Label)) :=
      safe (edge.1 :: tr) ∧ HasSafePrefix safe (n - 1) (edge.2.car, edge.1 :: tr)
    have hanti {i j edge} (hle : i ≤ j) (hp : P j edge) : P i edge :=
      ⟨hp.1, hp.2.shorten (by omega)⟩
    have hstable {n x y} (hd : x ≡{n}≡ y) (hx : P n x) : P n y := by
      have htrace : x.1 :: tr ≡{n}≡ y.1 :: tr := .cons (dist_fst hd) (Dist.rfl : tr ≡{n}≡ tr)
      refine ⟨stable (htrace.le (Nat.zero_le n)) hx.1, ?_⟩
      cases n with
      | zero => exact ⟨_, .nil _⟩
      | succ n =>
        exact hx.2.transfer stable
          (dist_prod_ext ((dist_snd hd).dist_lt (Nat.lt_succ_self n))
            (htrace.lt (Nat.lt_succ_self n)))
    have hex (n : Nat) : ∃ edge, Hyperspace.mem edge s n ∧ P n edge := by
      obtain ⟨d, run⟩ := h (n + 1)
      cases run with
      | cons step hs tail =>
        cases step with
        | tick => simp [Proc.Tick, Proc.Tau, unfold_fold] at hu
        | action _ hmem =>
          rename_i s' a q
          have heq : s' = s := by simpa [Proc.Branch, unfold_fold] using hu
          subst s'
          exact ⟨(a, q), hmem n, hs, (show HasSafePrefix safe n _ from ⟨d, tail⟩).shorten
            (Nat.sub_le ..)⟩
    obtain ⟨⟨a, q⟩, hm, hall⟩ := Hyperspace.exists_mem_of_approx s P hanti hstable hex
    have hp : p = Proc.Branch s := by
      apply unfold_inj
      simpa [Proc.Branch, unfold_fold] using hu
    exact ⟨(q.car, a :: tr), some a, hp ▸ .action tr hm, (hall 0).1, fun n => (hall (n + 1)).2⟩

private theorem safeInfiniteRun_of_prefixes {safe : List Label → Prop}
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {c : TraceConfig Value Label} (h : ∀ n, HasSafePrefix safe n c) : SafeInfiniteRun safe c := by
  let next (cfg : {d : TraceConfig Value Label // ∀ n, HasSafePrefix safe n d}) :
      {d : TraceConfig Value Label // ∀ n, HasSafePrefix safe n d} :=
    ⟨Classical.choose (unbounded_step stable cfg.2), by
      obtain ⟨_, _, _, hall⟩ := Classical.choose_spec (unbounded_step stable cfg.2)
      exact hall⟩
  let path : Nat → {d : TraceConfig Value Label // ∀ n, HasSafePrefix safe n d} :=
    Nat.rec ⟨c, h⟩ (fun _ cfg => next cfg)
  refine ⟨fun n => (path n).1, rfl, fun n => ?_⟩
  obtain ⟨obs, hstep, hs, _⟩ := Classical.choose_spec (unbounded_step stable (path n).2)
  exact ⟨obs, hstep, hs⟩

end Runs

/-! ## Adequacy -/

section Adequacy

variable {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]
variable {GF : BundledGFunctors} [TraceG GF Label]
local bi (IProp GF)

variable (Mon : List Label -n> IProp GF) (VP : List Label -n> (Value → IProp GF))
variable (safe : List Label → Prop) (post : List Label → Value → Prop)

private theorem pure_after (n : Nat) {P Q : Prop} (h : P → Q) :
    ▷^[n] (⌜P⌝ : IProp GF) ⊢ ▷^[n] ⌜Q⌝ :=
  laterN_mono n (pure_mono h)

private theorem traceWP_sound {P : Prop} {choice : TraceChoice} {p : Proc Value Label} {n : Nat}
    (hwp : ∀ [TraceName Label], ⊢ traceWP Mon VP choice p)
    (hresult : ∀ [TraceName Label], TraceOwn ([] : List Label) ∗ traceWP Mon VP choice p ⊢ ▷^[n] ⌜P⌝) :
    P := by
  apply pure_soundness (PROP := IProp GF)
  apply laterN_soundness (n := n)
  apply (traceWP_start Mon VP choice p hwp).trans
  apply (bupd_mono ?_).trans bupd_elim
  iintro ⟨%name, Hstate, Hwp⟩
  letI := name
  iapply hresult $$ [$Hstate $Hwp]

private theorem wpaTrace_follow [TraceName Label]
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) {P : Prop}
    {n : Nat} {c d : TraceConfig Value Label} (run : TraceSteps n c d)
    (finish : TraceOwn d.2 ∗ wpaTraceAt Mon VP d.2 d.1 ⊢ ⌜P⌝) :
    TraceOwn c.2 ∗ wpaTraceAt Mon VP c.2 c.1 ⊢
      ▷^[n] ⌜SafeTraceSteps safe n c d ∧ P⌝ := by
  induction run with
  | nil c =>
    exact finish.trans (pure_mono fun hp => ⟨.nil c, hp⟩)
  | @cons c d e obs n step _ _ ih =>
    cases step with
    | tick q tr =>
      change TraceOwn tr ∗
        traceWPAt Mon VP .demonic tr (Proc.Tick q) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_tick]
      iintro ⟨Hstate, Hwp⟩
      icases Hwp $$ Hstate with ⟨Hstate, Hwp⟩
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (P := SafeTraceSteps safe n (q, tr) e ∧ P)
        (fun ⟨hr, hp⟩ => ⟨.cons (.tick q tr) trivial hr, hp⟩)
      iapply ih finish $$ [$Hstate $Hwp]
    | action tr hmem =>
      rename_i s a q tail
      rw [wpaTrace_branch]
      iintro ⟨Hstate, Hwp⟩
      ihave >Hstep := Hwp $$ Hstate %a %q %hmem
      icases Hstep with ⟨Hstate, Hmon, Hwp⟩
      icases hmon (a :: tr) $$ Hmon with %hs
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (P := SafeTraceSteps safe n (q.car, a :: tr) e ∧ P)
        (fun ⟨hr, hp⟩ => ⟨.cons (.action tr hmem) hs hr, hp⟩)
      iapply ih finish $$ [$Hstate $Hwp]

/-- Every finite execution from a provable demonic WP passes the monitor at every
recorded label. A tick preserves the current history. -/
theorem wpaTrace_adequate
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) {p q : Proc Value Label} {tr : List Label} {n : Nat}
    (hwp : ∀ [TraceName Label], ⊢ wpaTrace Mon VP p)
    (run : TraceSteps n (p, []) (q, tr)) : SafeTraceSteps safe n (p, []) (q, tr) := by
  have result : SafeTraceSteps safe n (p, []) (q, tr) ∧ True := by
    apply traceWP_sound Mon VP (n := n) hwp
    intro trace
    apply wpaTrace_follow Mon VP safe hmon run
    exact pure_intro trivial
  exact result.1

/-- A demonic execution that returns also validates the postcondition at its final trace. -/
theorem wpaTrace_adequate_return
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} {tr : List Label} {v : Value} {n : Nat}
    (hwp : ∀ [TraceName Label], ⊢ wpaTrace Mon VP p)
    (run : TraceSteps n (p, []) (Proc.Ret v, tr)) :
    SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v := by
  apply traceWP_sound Mon VP hwp
  intro trace
  apply wpaTrace_follow Mon VP safe hmon run
  change TraceOwn tr ∗
    traceWPAt Mon VP .demonic tr (Proc.Ret v) ⊢ ⌜post tr v⌝
  rw [traceWP_ret]
  iintro ⟨Hstate, H⟩
  ispecialize H $$ Hstate
  iapply hpost tr v $$ H

/-- The return postcondition for any trace the process can terminate with. -/
theorem wpaTrace_adequate_returnsWithTrace
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} {tr : List Label} {v : Value}
    (hwp : ∀ [TraceName Label], ⊢ wpaTrace Mon VP p)
    (run : ReturnsWithTrace p tr v) : post tr v := by
  obtain ⟨n, run⟩ := run
  exact (wpaTrace_adequate_return Mon VP safe post hmon hpost hwp run).2

private theorem wpeTrace_through [TraceName Label]
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    (n : Nat) (c : TraceConfig Value Label) :
    TraceOwn c.2 ∗ wpeTraceAt Mon VP c.2 c.1 ⊢ ▷^[n] ⌜SafeThrough safe post n c⌝ := by
  induction n generalizing c with
  | zero => exact pure_intro (.zero c)
  | succ n ih =>
    obtain ⟨p, tr⟩ := c
    rcases hu : unfold p with v | q | s
    · have hp : p = Proc.Ret v := by
        apply unfold_inj
        simpa [Proc.Ret, unfold_fold] using hu
      subst p
      change TraceOwn tr ∗
        traceWPAt Mon VP .angelic tr (Proc.Ret v) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_ret]
      iintro ⟨Hstate, H⟩
      ispecialize H $$ Hstate
      icases hpost tr v $$ H with %hp
      iapply laterN_intro
      ipureintro
      exact .ret hp
    · have hp : p = Proc.Tick q.car := by
        apply unfold_inj
        simpa [Proc.Tick, Proc.Tau, unfold_fold] using hu
      subst p
      change TraceOwn tr ∗
        traceWPAt Mon VP .angelic tr (Proc.Tick q.car) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_tick]
      iintro ⟨Hstate, Hwp⟩
      icases Hwp $$ Hstate with ⟨Hstate, Hwp⟩
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (SafeThrough.step (.tick q.car tr) trivial (safe := safe) (post := post))
      iapply ih (q.car, tr) $$ [$Hstate $Hwp]
    · have hp : p = Proc.Branch s := by
        apply unfold_inj
        simpa [Proc.Branch, unfold_fold] using hu
      subst p
      iintro H
      icases wpeTrace_branch_elim Mon VP tr s $$ H with ⟨%a, %q, %hmem, >Hstep⟩
      icases Hstep with ⟨Hstate, Hmon, Hwp⟩
      icases hmon (a :: tr) $$ Hmon with %hs
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (SafeThrough.step (.action tr hmem) hs (safe := safe) (post := post))
      iapply ih (q.car, a :: tr) $$ [$Hstate $Hwp]

/-- A provable angelic WP supplies a safe execution through every finite horizon,
or a safe return before that horizon. -/
theorem wpeTrace_adequate_through
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} (hwp : ∀ [TraceName Label], ⊢ wpeTrace Mon VP p)
    (n : Nat) : SafeThrough safe post n (p, []) :=
  traceWP_sound Mon VP hwp fun [TraceName Label] =>
    wpeTrace_through Mon VP safe post hmon hpost n (p, [])

/-- Any nonempty trace admitted by demonic WP satisfies the monitor. -/
theorem wpaTrace_adequate_trace
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) {p : Proc Value Label} {tr : List Label}
    (hwp : ∀ [TraceName Label], ⊢ wpaTrace Mon VP p)
    (run : HasTrace p tr) (hne : tr ≠ []) : safe tr := by
  obtain ⟨n, q, run⟩ := run
  exact (wpaTrace_adequate Mon VP safe hmon hwp run).monitor (fun h => (h rfl).elim) hne

private theorem wpeTrace_adequate_stable
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {p : Proc Value Label} (hwp : ∀ [TraceName Label], ⊢ wpeTrace Mon VP p) :
    (∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v) ∨
      SafeInfiniteRun safe (p, []) := by
  classical
  by_cases hr : ∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v
  · exact .inl hr
  · apply Or.inr
    apply safeInfiniteRun_of_prefixes stable
    intro n
    rcases (wpeTrace_adequate_through Mon VP safe post hmon hpost hwp n).runs with
      ⟨d, hd⟩ | ⟨k, _, tr, v, run, hp⟩
    · exact ⟨d, hd⟩
    · exact (hr ⟨k, tr, v, run, hp⟩).elim

omit [Inhabited Label] [TraceG GF Label] in
/-- An Iris monitor entails a pure observation uniformly over all traces that
agree at index zero. Downward closure lets us apply the observation at that index. -/
private theorem monitor_at_zero (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (tr : List Label) :
    Mon tr ⊢ ⌜∀ tr', tr ≡{0}≡ tr' → safe tr'⌝ := by
  intro n r h tr' hd
  let r₀ := r.le (Nat.zero_le n)
  apply hmon tr' 0 r₀
  exact uPred_holds_ne (Mon.ne.ne hd).symm (Nat.zero_le n) r₀.property r.property h

/-- Angelic adequacy gives either a safe return or a single infinite execution
whose recorded steps pass the monitor. -/
theorem wpeTrace_adequate
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} (hwp : ∀ [TraceName Label], ⊢ wpeTrace Mon VP p) :
    (∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v) ∨
      SafeInfiniteRun safe (p, []) := by
  let stableSafe (tr : List Label) := ∀ tr', tr ≡{0}≡ tr' → safe tr'
  have forget : ∀ tr, stableSafe tr → safe tr := fun tr h => h tr .rfl
  have stable {tr tr'} (he : tr ≡{0}≡ tr') (hs : stableSafe tr) : stableSafe tr' :=
    fun other he' => hs other (he.trans he')
  rcases wpeTrace_adequate_stable Mon VP stableSafe post (monitor_at_zero Mon safe hmon)
    hpost stable hwp with ⟨n, tr, v, run, hp⟩ | ⟨run, hstart, hsteps⟩
  · exact .inl ⟨n, tr, v, run.mono (traceCheck_mono forget), hp⟩
  · refine .inr ⟨run, hstart, fun n => ?_⟩
    obtain ⟨obs, step, hs⟩ := hsteps n
    exact ⟨obs, step, traceCheck_mono forget _ _ hs⟩

end Adequacy

/-! ## Looping, waiting, and binary choice -/

section ProcessExamples

variable {GF : BundledGFunctors} {Value Label : Type}
variable [COFE Value] [COFE Label] [Inhabited Label] [TraceG GF Label]
variable [TraceName Label]
variable (Mon : List Label -n> IProp GF)
variable (VP : List Label -n> (Value → IProp GF))
local bi (IProp GF)

/-- A loop passes the monitor when every nonempty repetition of its label passes. -/
theorem traceWP_loop (choice : TraceChoice) (a : Label)
    (hmon : ∀ n : Nat, ⊢ Mon (List.replicate (n + 1) a)) :
    ⊢ traceWP Mon VP choice (loop a) := by
  suffices ⊢ ∀ n : Nat, traceWPAt Mon VP choice (List.replicate n a) (loop a) by
    change ⊢ traceWPAt Mon VP choice (List.replicate 0 a) (loop a)
    iapply this $$ %0
  iloeb as IH
  iintro %n
  conv => rhs; rw [loop_unfold]
  iapply traceWP_act_intro
  isplitl []
  · rw [← List.replicate_succ]
    iapply hmon n
  · inext
    rw [← List.replicate_succ]
    iapply IH $$ %(n + 1)

/-- Waiting checks the monitor on each label and the postcondition at the final trace. -/
theorem traceWP_wait (choice : TraceChoice) (a : Label) (k : Nat) (v : Value)
    (hmon : ∀ j : Nat, j < k → ⊢ Mon (List.replicate (j + 1) a))
    (hpost : ⊢ VP (List.replicate k a) v) :
    ⊢ traceWP Mon VP choice (wait a k v) := by
  suffices h : ∀ n j : Nat, j + n = k →
      ⊢ traceWPAt Mon VP choice (List.replicate j a) (wait a n v) from h k 0 (Nat.zero_add k)
  intro n
  induction n with
  | zero =>
    intro j hlen
    rw [Nat.add_zero] at hlen
    subst j
    rw [wait, traceWP_ret]
    iintro _
    iapply hpost
  | succ n ih =>
    intro j hlen
    rw [wait]
    iapply traceWP_act_intro
    isplitl []
    · exact hmon j (by omega)
    · inext
      exact ih (j + 1) (by omega)

/-- Both continuations of a demonic binary choice must be safe at the current history. -/
theorem wpaTrace_choose (tr : List Label) (a : Label) (p q : Proc Value Label) :
    wpaTraceAt Mon VP tr (choose a p q) ⊣⊢
      (TraceOwn tr -∗
        traceStep Mon (wpaTraceAt Mon VP) tr a p ∧
        traceStep Mon (wpaTraceAt Mon VP) tr a q) := by
  unfold choose
  rw [wpaTrace_branch]
  constructor
  · iintro H Hstate
    ispecialize H $$ Hstate
    isplit
    · iapply H $$ %a %(Later.next p)
      ipureintro
      exact Hyperspace.mem_union_left _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
    · iapply H $$ %a %(Later.next q)
      ipureintro
      exact Hyperspace.mem_union_right _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
  · iintro H Hstate %b %r %hmem
    ispecialize H $$ Hstate
    rcases (Hyperspace.mem_union ..).mp hmem with hp | hq
    · cases (Hyperspace.mem_singleton ..).mp hp
      icases H with ⟨$, -⟩
    · cases (Hyperspace.mem_singleton ..).mp hq
      icases H with ⟨-, $⟩

/-- Either continuation of an angelic binary choice may be selected at the current history. -/
theorem wpeTrace_choose (tr : List Label) (a : Label) (p q : Proc Value Label) :
    wpeTraceAt Mon VP tr (choose a p q) ⊣⊢
      (TraceOwn tr -∗
        traceStep Mon (wpeTraceAt Mon VP) tr a p ∨
        traceStep Mon (wpeTraceAt Mon VP) tr a q) := by
  unfold choose
  rw [wpeTrace_branch]
  constructor
  · iintro H Hstate
    icases H $$ Hstate with ⟨%b, %r, %hmem, H⟩
    rcases (Hyperspace.mem_union ..).mp hmem with hp | hq
    · cases (Hyperspace.mem_singleton ..).mp hp
      ileft
      iexact H
    · cases (Hyperspace.mem_singleton ..).mp hq
      iright
      iexact H
  · iintro H Hstate
    icases H $$ Hstate with (Hp | Hq)
    · iexists a, Later.next p
      iframe Hp
      ipureintro
      exact Hyperspace.mem_union_left _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
    · iexists a, Later.next q
      iframe Hq
      ipureintro
      exact Hyperspace.mem_union_right _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)

end ProcessExamples

/-! ## Four-state safety example -/

namespace NoFourB

inductive Label where
  | a | b
  deriving DecidableEq, Inhabited

inductive State where
  | s | zero | one | two
  deriving DecidableEq, Inhabited

instance : COFE Label := COFE.ofDiscrete _
instance : COFE State := COFE.ofDiscrete _

private noncomputable def successors {X : Type} [OFE X] (f : State -n> X) :
    State → Hyperspace (Label × Later X)
  | .s => Hyperspace.singleton (.a, Later.next (f .zero)) ∪
      (Hyperspace.singleton (.a, Later.next (f .one)) ∪
        Hyperspace.singleton (.a, Later.next (f .two)))
  | .zero => Hyperspace.singleton (.b, Later.next (f .s))
  | .one => Hyperspace.singleton (.b, Later.next (f .zero))
  | .two => Hyperspace.singleton (.b, Later.next (f .one))

private noncomputable def coalgebra : State -n> ProcF Unit Label State State where
  f state := .inr (.inr (successors Hom.id state))
  ne := ⟨fun _ x y h => (show x = y from h) ▸ Dist.rfl⟩

/-- The state graph interpreted in the first-order process domain. -/
noncomputable def process : State -n> Proc Unit Label :=
  final_homo coalgebra

private theorem map_singleton {α β : Type} [OFE α] [OFE β] (f : α -n> β) (x : α) :
    Hyperspace.map f (Hyperspace.singleton x) = Hyperspace.singleton (f x) := by
  simp only [Hyperspace.singleton_mk, Hyperspace.map_mk]
  apply Completion.sound
  intro n
  exact Agree.map_toAgree.dist

private theorem map_union {α β : Type} [OFE α] [OFE β] (f : α -n> β)
    (s t : Hyperspace α) :
    Hyperspace.map f (s ∪ t) = Hyperspace.map f s ∪ Hyperspace.map f t := by
  induction s using Completion.ind with
  | mk s =>
    induction t using Completion.ind with
    | mk t =>
      change Hyperspace.map f (Hyperspace.union (.mk s) (.mk t)) =
        Hyperspace.union (Hyperspace.map f (.mk s)) (Hyperspace.map f (.mk t))
      simp only [Hyperspace.union_mk, Hyperspace.map_mk]
      apply Completion.sound
      intro n
      exact ((Agree.map (f := (f : α → β))).op (s n) (t n)).dist

private theorem process_eq (state : State) : process state = Proc.Branch (successors process state) := by
  apply unfold_inj
  have h := congrArg (fun f => f state) (final_homo_square coalgebra)
  change unfold (process state) =
    .inr (.inr (Hyperspace.map (Prod.mapO Hom.id (laterMap process)) (successors Hom.id state))) at h
  rw [h]
  simp only [Proc.Branch, unfold_fold]
  cases state <;> simp only [successors, map_union, map_singleton] <;> rfl

/-- Edges of the state graph. -/
inductive Edge : State → Label → State → Prop where
  | toZero : Edge .s .a .zero
  | toOne : Edge .s .a .one
  | toTwo : Edge .s .a .two
  | fromZero : Edge .zero .b .s
  | fromOne : Edge .one .b .zero
  | fromTwo : Edge .two .b .one

private theorem successors_edge {state : State} {label : Label} {q : Later (Proc Unit Label)}
    (h : (label, q) ∈ successors process state) :
    ∃ t, Edge state label t ∧ q = Later.next (process t) := by
  cases state
  · simp only [successors, Hyperspace.mem_union] at h
    rcases h with h | h | h <;> cases (Hyperspace.mem_singleton ..).mp h
    · exact ⟨.zero, .toZero, rfl⟩
    · exact ⟨.one, .toOne, rfl⟩
    · exact ⟨.two, .toTwo, rfl⟩
  · change (label, q) ∈ ({(.b, Later.next (process .s))} : Hyperspace _) at h
    cases (Hyperspace.mem_singleton ..).mp h
    exact ⟨.s, .fromZero, rfl⟩
  · change (label, q) ∈ ({(.b, Later.next (process .zero))} : Hyperspace _) at h
    cases (Hyperspace.mem_singleton ..).mp h
    exact ⟨.zero, .fromOne, rfl⟩
  · change (label, q) ∈ ({(.b, Later.next (process .one))} : Hyperspace _) at h
    cases (Hyperspace.mem_singleton ..).mp h
    exact ⟨.one, .fromTwo, rfl⟩

/-- There are no four consecutive `b` labels anywhere in the trace. -/
@[expose] def Safe (tr : List Label) : Prop :=
  ¬ ∃ before after, tr = before ++ [.b, .b, .b, .b] ++ after

private def recentBs : List Label → Nat
  | .b :: tr => recentBs tr + 1
  | _ => 0

private def bound : State → Nat
  | .s => 3
  | .zero => 2
  | .one => 1
  | .two => 0

private def SafeAt (state : State) (tr : List Label) : Prop :=
  Safe tr ∧ recentBs tr ≤ bound state

private theorem safeAt_start : SafeAt .s [] := by
  refine ⟨?_, by decide⟩
  rintro ⟨before, after, h⟩
  have := congrArg List.length h
  simp at this

private theorem safeAt_step {state t : State} {label : Label} {tr : List Label}
    (edge : Edge state label t) (h : SafeAt state tr) : SafeAt t (label :: tr) := by
  have hbound : recentBs (label :: tr) ≤ bound t := by
    have := h.2
    cases edge <;> simp only [recentBs, bound] at * <;> omega
  refine ⟨?_, hbound⟩
  rintro ⟨before, after, heq⟩
  cases before with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.nil_append] at heq
    have hmax : bound t ≤ 3 := by cases t <;> decide
    rw [heq] at hbound
    simp only [recentBs] at hbound
    omega
  | cons head before =>
    simp only [List.cons_append, List.cons.injEq] at heq
    exact h.1 ⟨before, after, heq.2⟩

section Logic

variable {GF : BundledGFunctors} [TraceG GF Label]
local bi (IProp GF)

/-- The no-four-`b` monitor for the state graph. -/
@[expose] def monitor : List Label -n> IProp GF where
  f tr := iprop(⌜Safe tr⌝)
  ne := ⟨by
    intro n tr tr' h
    have heq : tr = tr' :=
      forall₂_eq_of_forall₂_dist fun _ => h.imp fun hab => .of_eq hab
    exact heq ▸ Dist.rfl⟩

variable [TraceName Label]

private theorem safeAt_wpa (VP : List Label -n> (Unit → IProp GF)) :
    ⊢ ∀ (state : State) (tr : List Label), ⌜SafeAt state tr⌝ -∗
      wpaTraceAt monitor VP tr (process state) := by
  iloeb as IH
  iintro %state %tr %hs
  rw [process_eq state]
  iapply wpaTrace_branch_intro
  iintro %label %q %hmem
  obtain ⟨t, edge, rfl⟩ := successors_edge hmem
  have ht := safeAt_step edge hs
  isplitl []
  · exact pure_intro ht.1
  · inext
    iapply IH $$ %t %(label :: tr) %ht

/-- Starting in `s` with an empty trace, every run passes the monitor. -/
theorem wpa (VP : List Label -n> (Unit → IProp GF)) :
    ⊢ wpaTrace monitor VP (process .s) := by
  iapply safeAt_wpa VP $$ %State.s %([] : List Label) %safeAt_start

end Logic

end NoFourB

/-! ## A three-state cycle with an exit -/

namespace ThreeCycle

inductive State where
  | zero | one | two | done

instance : COFE State := COFE.ofDiscrete _

abbrev Label := Unit

/-- The sole observable action. -/
def a : Label := ()

private noncomputable def shape {X : Type} [COFE X] (f : State -n> X) :
    State → ProcF Unit Label X X
  | .zero => .inr (.inr (Hyperspace.singleton (a, Later.next (f .one)) ∪
      Hyperspace.singleton (a, Later.next (f .done))))
  | .one => .inr (.inr (Hyperspace.singleton (a, Later.next (f .two))))
  | .two => .inr (.inr (Hyperspace.singleton (a, Later.next (f .zero))))
  | .done => .inl ()

private noncomputable def coalgebra : State -n> ProcF Unit Label State State where
  f := shape Hom.id
  ne := ⟨fun _ _ _ h => (show _ = _ from h) ▸ Dist.rfl⟩

/-- The cycle `0 -a> 1 -a> 2 -a> 0` with a silent exit from state 1.
The incoming `a` step can go directly to the return, absorbing that silent exit
without recording an extra label. -/
noncomputable def process : State -n> Proc Unit Label :=
  final_homo coalgebra

private theorem unfold_process (s : State) : unfold (process s) = shape process s := by
  have h := congrArg (fun f => f s) (final_homo_square coalgebra)
  change unfold (process s) = COFE.OFunctor.map (F := ProcF Unit Label) process process
    (shape Hom.id s) at h
  rw [h]
  cases s <;> rfl

/-- Observable transitions, including the incoming step followed by the silent exit. -/
private inductive Edge : State → State → Prop where
  | enter : Edge .zero .one
  | exit : Edge .zero .done
  | advance : Edge .one .two
  | close : Edge .two .zero

private theorem edge_mem {s t : State} (e : Edge s t) :
    ∃ b, unfold (process s) = .inr (.inr b) ∧ (a, Later.next (process t)) ∈ b := by
  rw [unfold_process]
  cases e
  · exact ⟨_, rfl, Hyperspace.mem_union_left _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)⟩
  · exact ⟨_, rfl, Hyperspace.mem_union_right _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)⟩
  · exact ⟨_, rfl, (Hyperspace.mem_singleton ..).mpr rfl⟩
  · exact ⟨_, rfl, (Hyperspace.mem_singleton ..).mpr rfl⟩

private theorem process_done : process .done = Proc.Ret () := by
  apply unfold_inj
  simp [unfold_process, shape, Proc.Ret, unfold_fold]

/-- A plan to exit after exactly the given number of further observations. -/
private inductive Plan : State → Nat → Prop where
  | done : Plan .done 0
  | step : Edge s t → Plan t n → Plan s (n + 1)

private theorem cycle_plan (k : Nat) : Plan .zero (3 * k + 1) := by
  induction k with
  | zero => exact .step .exit .done
  | succ k ih =>
    have h := Plan.step Edge.enter (Plan.step Edge.advance (Plan.step Edge.close ih))
    rwa [show 3 * (k + 1) + 1 = 3 * k + 1 + 1 + 1 + 1 by omega]

section Logic

variable {GF : BundledGFunctors} [TraceG GF Label]
local bi (IProp GF)

/-- Observe a property of the number of labels recorded so far. -/
@[expose] def lengthProp (P : Nat → Prop) : List Label -n> IProp GF where
  f tr := iprop(⌜P tr.length⌝)
  ne := ⟨fun _ _ _ h => by
    have heq := forall₂_eq_of_forall₂_dist fun _ => h.imp fun _ => Dist.rfl
    exact heq ▸ Dist.rfl⟩

/-- A return postcondition on the final trace length. -/
abbrev postLength (P : Nat → Prop) : List Label -n> (Unit → IProp GF) :=
  ⟨fun tr _ => lengthProp P tr, ⟨fun _ _ _ h _ => (lengthProp P).ne.ne h⟩⟩

private theorem wpe_plan [TraceName Label] {s : State} {n : Nat}
    (plan : Plan s n) (target : Nat) (tr : List Label) (hlen : tr.length + n = target) :
    ⊢ wpeTraceAt (lengthProp (· ≤ target)) (postLength (· = target)) tr (process s) := by
  induction plan generalizing tr with
  | done =>
    rw [process_done, wpeTraceAt, traceWP_ret]
    iintro _
    exact pure_intro (by simpa using hlen)
  | @step s t n edge _ ih =>
    obtain ⟨b, hu, hm⟩ := edge_mem edge
    have hp : process s = Proc.Branch b := by
      apply unfold_inj
      simpa [Proc.Branch, unfold_fold] using hu
    rw [hp]
    iapply wpeTrace_branch_intro _ _ _ hm
    have hnext : (a :: tr).length + n = target := by simp only [List.length_cons]; omega
    isplitl []
    · exact pure_intro (by omega)
    · inext
      exact ih (a :: tr) hnext

/-- For each number of complete cycles, an angelic execution exits at precisely the
corresponding observation length. -/
theorem termination_at_length [TraceName Label] (k : Nat) :
    ⊢ wpeTrace (lengthProp (· ≤ 3 * k + 1)) (postLength (· = 3 * k + 1)) (process .zero) :=
  wpe_plan (cycle_plan k) (3 * k + 1) [] (Nat.zero_add _)

end Logic

end ThreeCycle

end Iris.Examples.FirstOrderProcesses
