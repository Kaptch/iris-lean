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

The state interpretation pairs exclusive ownership of the newest-first trace with a
pure invariant relating the process to its history. Each labeled step extends the
trace and checks the monitor on the new history. Ticks preserve the trace, and
returns check the value postcondition at the final history.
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
variable (Inv : Proc Value Label → List Label → Prop)
variable (Mon : List Label -n> IProp GF) (VP : List Label -n> (Value → IProp GF))

/-- The state interpretation for a process and its current history. -/
@[expose] def TraceState (p : Proc Value Label) (tr : List Label) : IProp GF :=
  iprop(TraceOwn tr ∗ ⌜Inv p tr⌝)

/-- The state transition and monitor obligation of a single labeled edge. -/
noncomputable abbrev traceStep (R : Proc Value Label → IProp GF)
    (tr : List Label) (a : Label) (q : Proc Value Label) : IProp GF :=
  iprop(|==> (TraceState Inv q (a :: tr) ∗ Mon (a :: tr) ∗ ▷ R q))

@[expose] noncomputable def traceWPPre (choice : TraceChoice)
    (R : Proc Value Label → IProp GF) (p : Proc Value Label) : IProp GF :=
  match unfold p with
  | .inl v => iprop(∀ tr, TraceState Inv p tr -∗ VP tr v)
  | .inr (.inl q) => iprop(∀ tr, TraceState Inv p tr -∗
      TraceState Inv q.car tr ∗ ▷ R q.car)
  | .inr (.inr s) => iprop(∀ tr, TraceState Inv p tr -∗
    match choice with
    | .demonic => iprop(∀ (a : Label) (q : Later (Proc _ _)),
        ⌜(a, q) ∈ s⌝ -∗ traceStep Inv Mon R tr a q.car)
    | .angelic => iprop(∃ (a : Label) (q : Later (Proc _ _)),
        ⌜(a, q) ∈ s⌝ ∗ traceStep Inv Mon R tr a q.car))

instance : Contractive (traceWPPre Inv Mon VP choice) where
  distLater_dist := by
    intro n R R' h p
    have hstep (tr : List Label) (a : Label) (q : Proc Value Label) :
        traceStep Inv Mon R tr a q ≡{n}≡ traceStep Inv Mon R' tr a q :=
      bupd_ne.ne (sep_ne.ne .rfl (sep_ne.ne .rfl
        (Contractive.distLater_dist (fun m hm => h m hm q))))
    unfold traceWPPre
    split
    · exact .rfl
    · exact forall_ne fun _ => wand_ne.ne .rfl (sep_ne.ne .rfl
        (Contractive.distLater_dist (fun m hm => h m hm _)))
    · apply forall_ne
      intro tr
      apply wand_ne.ne .rfl
      split
      · exact forall_ne fun a => forall_ne fun q => wand_ne.ne .rfl (hstep tr a q.car)
      · exact exists_ne fun a => exists_ne fun q => sep_ne.ne .rfl (hstep tr a q.car)

@[expose] noncomputable def traceWP (choice : TraceChoice) : Proc Value Label → IProp GF :=
  fixpoint (traceWPPre Inv Mon VP choice)

/-- Every run must pass the monitor after each label and satisfy the postcondition if it returns.
A run that diverges while passing the monitor is safe. -/
noncomputable abbrev wpaTrace := traceWP Inv Mon VP .demonic

/-- An angelic run must pass the monitor after each label and satisfy the postcondition if it
returns. Guarded existential choice permits safe divergence. -/
noncomputable abbrev wpeTrace := traceWP Inv Mon VP .angelic

theorem traceWP_unfold (choice : TraceChoice) (p : Proc Value Label) :
    traceWP Inv Mon VP choice p =
      traceWPPre Inv Mon VP choice (traceWP Inv Mon VP choice) p := by
  unfold traceWP
  exact congrArg (fun R => R p) (fixpoint_unfold (traceWPPre Inv Mon VP choice).toContractiveHom)

theorem traceWP_ret (choice : TraceChoice) (v : Value) :
    traceWP Inv Mon VP choice (Proc.Ret v) =
      iprop(∀ tr, TraceState Inv (Proc.Ret v) tr -∗ VP tr v) := by
  conv => lhs; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Ret, unfold_fold]

theorem traceWP_tick (choice : TraceChoice) (q : Proc Value Label) :
    traceWP Inv Mon VP choice (Proc.Tick q) =
      iprop(∀ tr, TraceState Inv (Proc.Tick q) tr -∗ TraceState Inv q tr ∗
        ▷ traceWP Inv Mon VP choice q) := by
  conv => lhs; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Tick, Proc.Tau, unfold_fold]

theorem wpaTrace_branch (s : Hyperspace (Label × Later (Proc Value Label))) :
    wpaTrace Inv Mon VP (Proc.Branch s) =
      iprop(∀ tr, TraceState Inv (Proc.Branch s) tr -∗ ∀ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ -∗ traceStep Inv Mon (wpaTrace Inv Mon VP) tr a q.car) := by
  conv => lhs; unfold wpaTrace; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Branch, unfold_fold]

theorem wpeTrace_branch (s : Hyperspace (Label × Later (Proc Value Label))) :
    wpeTrace Inv Mon VP (Proc.Branch s) =
      iprop(∀ tr, TraceState Inv (Proc.Branch s) tr -∗ ∃ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ ∗ traceStep Inv Mon (wpeTrace Inv Mon VP) tr a q.car) := by
  conv => lhs; unfold wpeTrace; rw [traceWP_unfold]
  simp [traceWPPre, Proc.Branch, unfold_fold]

theorem traceStep_intro {R : Proc Value Label → IProp GF}
    (tr : List Label) (a : Label) (q : Proc Value Label) :
    TraceOwn tr ∗ (⌜Inv q (a :: tr)⌝ ∗ Mon (a :: tr) ∗ ▷ R q) ⊢
      traceStep Inv Mon R tr a q := by
  unfold traceStep TraceState
  iintro ⟨Hown, %hinv, Hmon, Hwp⟩
  imod trace_push tr a $$ Hown with Hown
  imodintro
  iframe %hinv Hown Hmon Hwp

omit [TraceName Label] in
/-- A fresh run starts with an empty trace satisfying the initial invariant. -/
theorem traceWP_start (choice : TraceChoice) (p : Proc Value Label) (hinv : Inv p [])
    (hwp : ∀ [TraceName Label], ⊢ traceWP Inv Mon VP choice p) :
    ⊢ |==> (∃ name : TraceName Label, letI := name;
      iprop(TraceState Inv p [] ∗ traceWP Inv Mon VP choice p)) := by
  imod trace_alloc (Label := Label) with ⟨%name, Hown⟩
  letI := name
  imodintro
  iexists name
  unfold TraceState
  iframe %hinv Hown
  exact hwp

theorem wpaTrace_branch_intro (s : Hyperspace (Label × Later (Proc Value Label))) :
    (∀ tr (a : Label) (q : Later (Proc Value Label)), ⌜Inv (Proc.Branch s) tr⌝ -∗ ⌜(a, q) ∈ s⌝ -∗
      ⌜Inv q.car (a :: tr)⌝ ∗ Mon (a :: tr) ∗ ▷ wpaTrace Inv Mon VP q.car) ⊢
      wpaTrace Inv Mon VP (Proc.Branch s) := by
  rw [wpaTrace_branch]
  unfold TraceState
  iintro H %tr ⟨Hown, %hinv⟩ %a %q %hmem
  iapply traceStep_intro $$ [$Hown H]
  iapply H $$ %tr %a %q %hinv %hmem

theorem wpeTrace_branch_intro {a : Label} {q : Later (Proc Value Label)}
    {s : Hyperspace (Label × Later (Proc Value Label))} (h : (a, q) ∈ s) :
    (∀ tr, ⌜Inv (Proc.Branch s) tr⌝ -∗
      ⌜Inv q.car (a :: tr)⌝ ∗ Mon (a :: tr) ∗ ▷ wpeTrace Inv Mon VP q.car) ⊢
      wpeTrace Inv Mon VP (Proc.Branch s) := by
  rw [wpeTrace_branch]
  unfold TraceState
  iintro H %tr ⟨Hown, %hinv⟩
  iexists a, q
  iframe %h
  iapply traceStep_intro $$ [$Hown H]
  iapply H $$ %tr %hinv

theorem traceWP_act (choice : TraceChoice) (a : Label) (q : Proc Value Label) :
    traceWP Inv Mon VP choice (act a q) =
      iprop(∀ tr, TraceState Inv (act a q) tr -∗
        traceStep Inv Mon (traceWP Inv Mon VP choice) tr a q) := by
  unfold act
  apply BIBase.BiEntails.to_eq
  cases choice
  · change wpaTrace Inv Mon VP (Proc.Branch (one_succ a q)) ⊣⊢ _
    rw [wpaTrace_branch]
    constructor
    · iintro H %tr Hstate
      iapply H $$ %tr Hstate %a %(Later.next q) %(Hyperspace.mem_singleton _ _ |>.mpr rfl)
    · iintro H %tr Hstate %b %r %hmem
      cases (Hyperspace.mem_singleton _ _).mp hmem
      iapply H $$ %tr Hstate
  · change wpeTrace Inv Mon VP (Proc.Branch (one_succ a q)) ⊣⊢ _
    rw [wpeTrace_branch]
    constructor
    · iintro H %tr Hstate
      icases H $$ %tr Hstate with ⟨%b, %r, %hmem, H⟩
      cases (Hyperspace.mem_singleton _ _).mp hmem
      iexact H
    · iintro H %tr Hstate
      iexists a, Later.next q
      have hmem : (a, Later.next q) ∈ one_succ a q := (Hyperspace.mem_singleton ..).mpr rfl
      iframe %hmem
      iapply H $$ %tr Hstate

theorem traceWP_act_intro (choice : TraceChoice) (a : Label) (q : Proc Value Label) :
    (∀ tr, ⌜Inv (act a q) tr⌝ -∗
      ⌜Inv q (a :: tr)⌝ ∗ Mon (a :: tr) ∗ ▷ traceWP Inv Mon VP choice q) ⊢
      traceWP Inv Mon VP choice (act a q) := by
  rw [traceWP_act]
  unfold TraceState
  iintro H %tr ⟨Hown, %hinv⟩
  iapply traceStep_intro $$ [$Hown H]
  iapply H $$ %tr %hinv

theorem wpaTrace_step_elim {p q : Proc Value Label} {a : Label} (tr : List Label)
    (h : ⊢ trans unfold p a (Later.next q)) :
    TraceState Inv p tr ∗ wpaTrace Inv Mon VP p ⊢
      traceStep Inv Mon (wpaTrace Inv Mon VP) tr a q := by
  obtain ⟨s, hunf, hmem⟩ := (trans_valid_iff unfold p a (Later.next q)).mp h
  have hp : p = Proc.Branch s := by
    apply unfold_inj
    simpa [Proc.Branch, unfold_fold] using hunf
  rw [hp, wpaTrace_branch]
  iintro ⟨Hstate, H⟩
  iapply H $$ %tr Hstate %a %(Later.next q) %hmem

theorem wpeTrace_step_intro {p q : Proc Value Label} {a : Label}
    (h : ⊢ trans unfold p a (Later.next q)) :
    (∀ tr, ⌜Inv p tr⌝ -∗
      ⌜Inv q (a :: tr)⌝ ∗ Mon (a :: tr) ∗ ▷ wpeTrace Inv Mon VP q) ⊢
      wpeTrace Inv Mon VP p := by
  obtain ⟨s, hunf, hmem⟩ := (trans_valid_iff unfold p a (Later.next q)).mp h
  have hp : p = Proc.Branch s := by
    apply unfold_inj
    simpa [Proc.Branch, unfold_fold] using hunf
  rw [hp]
  exact wpeTrace_branch_intro Inv Mon VP hmem

theorem wpeTrace_branch_elim (tr : List Label)
    (s : Hyperspace (Label × Later (Proc Value Label))) :
    TraceState Inv (Proc.Branch s) tr ∗ wpeTrace Inv Mon VP (Proc.Branch s) ⊢
      ∃ (a : Label) (q : Later (Proc Value Label)), ⌜(a, q) ∈ s⌝ ∗
        traceStep Inv Mon (wpeTrace Inv Mon VP) tr a q.car := by
  rw [wpeTrace_branch]
  iintro ⟨Hstate, H⟩
  iapply H $$ %tr Hstate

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

variable (Inv : Proc Value Label → List Label → Prop)
variable (Mon : List Label -n> IProp GF) (VP : List Label -n> (Value → IProp GF))
variable (safe : List Label → Prop) (post : List Label → Value → Prop)

private theorem pure_after (n : Nat) {P Q : Prop} (h : P → Q) :
    ▷^[n] (⌜P⌝ : IProp GF) ⊢ ▷^[n] ⌜Q⌝ :=
  laterN_mono n (pure_mono h)

private theorem traceWP_sound {P : Prop} {choice : TraceChoice} {p : Proc Value Label} {n : Nat}
    (hinit : Inv p []) (hwp : ∀ [TraceName Label], ⊢ traceWP Inv Mon VP choice p)
    (hresult : ∀ [TraceName Label], TraceState Inv p [] ∗ traceWP Inv Mon VP choice p ⊢ ▷^[n] ⌜P⌝) :
    P := by
  apply pure_soundness (PROP := IProp GF)
  apply laterN_soundness (n := n)
  apply (traceWP_start Inv Mon VP choice p hinit hwp).trans
  apply (bupd_mono ?_).trans bupd_elim
  iintro ⟨%name, Hstate, Hwp⟩
  letI := name
  iapply hresult $$ [$Hstate $Hwp]

private theorem wpaTrace_follow [TraceName Label]
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) {P : Prop}
    {n : Nat} {c d : TraceConfig Value Label} (run : TraceSteps n c d)
    (finish : TraceState Inv d.1 d.2 ∗ wpaTrace Inv Mon VP d.1 ⊢ ⌜P⌝) :
    TraceState Inv c.1 c.2 ∗ wpaTrace Inv Mon VP c.1 ⊢
      ▷^[n] ⌜SafeTraceSteps safe n c d ∧ P⌝ := by
  induction run with
  | nil c =>
    exact finish.trans (pure_mono fun hp => ⟨.nil c, hp⟩)
  | @cons c d e obs n step _ _ ih =>
    cases step with
    | tick q tr =>
      change TraceState Inv (Proc.Tick q) tr ∗
        traceWP Inv Mon VP .demonic (Proc.Tick q) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_tick]
      iintro ⟨Hstate, Hwp⟩
      icases Hwp $$ %tr Hstate with ⟨Hstate, Hwp⟩
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (P := SafeTraceSteps safe n (q, tr) e ∧ P)
        (fun ⟨hr, hp⟩ => ⟨.cons (.tick q tr) trivial hr, hp⟩)
      iapply ih finish $$ [$Hstate $Hwp]
    | action tr hmem =>
      rename_i s a q tail
      rw [wpaTrace_branch]
      iintro ⟨Hstate, Hwp⟩
      ihave >Hstep := Hwp $$ %tr Hstate %a %q %hmem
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
    (hinit : Inv p []) (hwp : ∀ [TraceName Label], ⊢ wpaTrace Inv Mon VP p)
    (run : TraceSteps n (p, []) (q, tr)) : SafeTraceSteps safe n (p, []) (q, tr) := by
  have result : SafeTraceSteps safe n (p, []) (q, tr) ∧ True := by
    apply traceWP_sound Inv Mon VP (n := n) hinit hwp
    intro trace
    apply wpaTrace_follow Inv Mon VP safe hmon run
    exact pure_intro trivial
  exact result.1

/-- A demonic execution that returns also validates the postcondition at its final trace. -/
theorem wpaTrace_adequate_return
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} {tr : List Label} {v : Value} {n : Nat}
    (hinit : Inv p []) (hwp : ∀ [TraceName Label], ⊢ wpaTrace Inv Mon VP p)
    (run : TraceSteps n (p, []) (Proc.Ret v, tr)) :
    SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v := by
  apply traceWP_sound Inv Mon VP hinit hwp
  intro trace
  apply wpaTrace_follow Inv Mon VP safe hmon run
  change TraceState Inv (Proc.Ret v) tr ∗
    traceWP Inv Mon VP .demonic (Proc.Ret v) ⊢ ⌜post tr v⌝
  rw [traceWP_ret]
  iintro ⟨Hstate, H⟩
  ispecialize H $$ %tr Hstate
  iapply hpost tr v $$ H

/-- The return postcondition for any trace the process can terminate with. -/
theorem wpaTrace_adequate_returnsWithTrace
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    {p : Proc Value Label} {tr : List Label} {v : Value}
    (hinit : Inv p []) (hwp : ∀ [TraceName Label], ⊢ wpaTrace Inv Mon VP p)
    (run : ReturnsWithTrace p tr v) : post tr v := by
  obtain ⟨n, run⟩ := run
  exact (wpaTrace_adequate_return Inv Mon VP safe post hmon hpost hinit hwp run).2

private theorem wpeTrace_through [TraceName Label]
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    (n : Nat) (c : TraceConfig Value Label) :
    TraceState Inv c.1 c.2 ∗ wpeTrace Inv Mon VP c.1 ⊢ ▷^[n] ⌜SafeThrough safe post n c⌝ := by
  induction n generalizing c with
  | zero => exact pure_intro (.zero c)
  | succ n ih =>
    obtain ⟨p, tr⟩ := c
    rcases hu : unfold p with v | q | s
    · have hp : p = Proc.Ret v := by
        apply unfold_inj
        simpa [Proc.Ret, unfold_fold] using hu
      subst p
      change TraceState Inv (Proc.Ret v) tr ∗
        traceWP Inv Mon VP .angelic (Proc.Ret v) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_ret]
      iintro ⟨Hstate, H⟩
      ispecialize H $$ %tr Hstate
      icases hpost tr v $$ H with %hp
      iapply laterN_intro
      ipureintro
      exact .ret hp
    · have hp : p = Proc.Tick q.car := by
        apply unfold_inj
        simpa [Proc.Tick, Proc.Tau, unfold_fold] using hu
      subst p
      change TraceState Inv (Proc.Tick q.car) tr ∗
        traceWP Inv Mon VP .angelic (Proc.Tick q.car) ⊢ ▷^[n + 1] ⌜_⌝
      rw [traceWP_tick]
      iintro ⟨Hstate, Hwp⟩
      icases Hwp $$ %tr Hstate with ⟨Hstate, Hwp⟩
      iapply (laterN_succ_left n).mpr
      imodintro (▷^[1] _)
      iapply pure_after n (SafeThrough.step (.tick q.car tr) trivial (safe := safe) (post := post))
      iapply ih (q.car, tr) $$ [$Hstate $Hwp]
    · have hp : p = Proc.Branch s := by
        apply unfold_inj
        simpa [Proc.Branch, unfold_fold] using hu
      subst p
      iintro H
      icases wpeTrace_branch_elim Inv Mon VP tr s $$ H with ⟨%a, %q, %hmem, >Hstep⟩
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
    {p : Proc Value Label} (hinit : Inv p []) (hwp : ∀ [TraceName Label], ⊢ wpeTrace Inv Mon VP p)
    (n : Nat) : SafeThrough safe post n (p, []) :=
  traceWP_sound Inv Mon VP hinit hwp fun [TraceName Label] =>
    wpeTrace_through Inv Mon VP safe post hmon hpost n (p, [])

/-- Any nonempty trace admitted by demonic WP satisfies the monitor. -/
theorem wpaTrace_adequate_trace
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) {p : Proc Value Label} {tr : List Label}
    (hinit : Inv p []) (hwp : ∀ [TraceName Label], ⊢ wpaTrace Inv Mon VP p)
    (run : HasTrace p tr) (hne : tr ≠ []) : safe tr := by
  obtain ⟨n, q, run⟩ := run
  exact (wpaTrace_adequate Inv Mon VP safe hmon hinit hwp run).monitor (fun h => (h rfl).elim) hne

private theorem wpeTrace_adequate_stable
    (hmon : ∀ tr, Mon tr ⊢ ⌜safe tr⌝) (hpost : ∀ tr v, VP tr v ⊢ ⌜post tr v⌝)
    (stable : ∀ {tr tr' : List Label}, tr ≡{0}≡ tr' → safe tr → safe tr')
    {p : Proc Value Label} (hinit : Inv p []) (hwp : ∀ [TraceName Label], ⊢ wpeTrace Inv Mon VP p) :
    (∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v) ∨
      SafeInfiniteRun safe (p, []) := by
  classical
  by_cases hr : ∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v
  · exact .inl hr
  · apply Or.inr
    apply safeInfiniteRun_of_prefixes stable
    intro n
    rcases (wpeTrace_adequate_through Inv Mon VP safe post hmon hpost hinit hwp n).runs with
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
    {p : Proc Value Label} (hinit : Inv p []) (hwp : ∀ [TraceName Label], ⊢ wpeTrace Inv Mon VP p) :
    (∃ n tr v, SafeTraceSteps safe n (p, []) (Proc.Ret v, tr) ∧ post tr v) ∨
      SafeInfiniteRun safe (p, []) := by
  let stableSafe (tr : List Label) := ∀ tr', tr ≡{0}≡ tr' → safe tr'
  have forget : ∀ tr, stableSafe tr → safe tr := fun tr h => h tr .rfl
  have stable {tr tr'} (he : tr ≡{0}≡ tr') (hs : stableSafe tr) : stableSafe tr' :=
    fun other he' => hs other (he.trans he')
  rcases wpeTrace_adequate_stable Inv Mon VP stableSafe post (monitor_at_zero Mon safe hmon)
    hpost stable hinit hwp with ⟨n, tr, v, run, hp⟩ | ⟨run, hstart, hsteps⟩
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
variable (Inv : Proc Value Label → List Label → Prop)
variable (Mon : List Label -n> IProp GF)
variable (VP : List Label -n> (Value → IProp GF))
local bi (IProp GF)

/-- In both choice modes, a loop is safe when each extension preserves the invariant
and passes the monitor. -/
theorem traceWP_loop (choice : TraceChoice) (a : Label)
    (hinv : ∀ tr, Inv (loop a) tr → Inv (loop a) (a :: tr))
    (hmon : ∀ tr, Inv (loop a) tr → ⊢ Mon (a :: tr)) :
    ⊢ traceWP Inv Mon VP choice (loop a) := by
  iloeb as IH
  conv => rhs; rw [loop_unfold]
  iapply traceWP_act_intro
  iintro %tr %hs
  have hs : Inv (loop a) tr := by rwa [loop_unfold]
  have hnext := hinv tr hs
  iframe %hnext
  isplitl []
  · iapply hmon tr hs
  · inext
    iexact IH

/-- Waiting adds one copy of the label per step before checking the return postcondition. -/
theorem traceWP_wait (choice : TraceChoice) (a : Label) (k : Nat) (v : Value)
    (hinv : ∀ j tr, Inv (wait a (j + 1) v) tr → Inv (wait a j v) (a :: tr))
    (hmon : ∀ j tr, Inv (wait a (j + 1) v) tr → ⊢ Mon (a :: tr))
    (hpost : ∀ tr, Inv (Proc.Ret v) tr → ⊢ VP tr v) :
    ⊢ traceWP Inv Mon VP choice (wait a k v) := by
  induction k with
  | zero =>
    rw [wait, traceWP_ret]
    unfold TraceState
    iintro %tr ⟨_, %hs⟩
    iapply hpost tr hs
  | succ k ih =>
    rw [wait]
    iapply traceWP_act_intro
    iintro %tr %hs
    have hnext := hinv k tr hs
    iframe %hnext
    isplitl []
    · exact hmon k tr hs
    · inext
      exact ih

/-- Both continuations of a demonic binary choice must be safe at the current history. -/
theorem wpaTrace_choose (a : Label) (p q : Proc Value Label) :
    wpaTrace Inv Mon VP (choose a p q) ⊣⊢
      (∀ tr, TraceState Inv (choose a p q) tr -∗
        traceStep Inv Mon (wpaTrace Inv Mon VP) tr a p ∧
        traceStep Inv Mon (wpaTrace Inv Mon VP) tr a q) := by
  unfold choose
  rw [wpaTrace_branch]
  constructor
  · iintro H %tr Hstate
    ispecialize H $$ %tr Hstate
    isplit
    · iapply H $$ %a %(Later.next p)
      ipureintro
      exact Hyperspace.mem_union_left _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
    · iapply H $$ %a %(Later.next q)
      ipureintro
      exact Hyperspace.mem_union_right _ _ _ ((Hyperspace.mem_singleton ..).mpr rfl)
  · iintro H %tr Hstate %b %r %hmem
    ispecialize H $$ %tr Hstate
    rcases (Hyperspace.mem_union ..).mp hmem with hp | hq
    · cases (Hyperspace.mem_singleton ..).mp hp
      icases H with ⟨$, -⟩
    · cases (Hyperspace.mem_singleton ..).mp hq
      icases H with ⟨-, $⟩

/-- Either continuation of an angelic binary choice may be selected at the current history. -/
theorem wpeTrace_choose (a : Label) (p q : Proc Value Label) :
    wpeTrace Inv Mon VP (choose a p q) ⊣⊢
      (∀ tr, TraceState Inv (choose a p q) tr -∗
        traceStep Inv Mon (wpeTrace Inv Mon VP) tr a p ∨
        traceStep Inv Mon (wpeTrace Inv Mon VP) tr a q) := by
  unfold choose
  rw [wpeTrace_branch]
  constructor
  · iintro H %tr Hstate
    icases H $$ %tr Hstate with ⟨%b, %r, %hmem, H⟩
    rcases (Hyperspace.mem_union ..).mp hmem with hp | hq
    · cases (Hyperspace.mem_singleton ..).mp hp
      ileft
      iexact H
    · cases (Hyperspace.mem_singleton ..).mp hq
      iright
      iexact H
  · iintro H %tr Hstate
    icases H $$ %tr Hstate with (Hp | Hq)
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

/-- Finite paths starting in `s`, with labels listed newest first. -/
inductive Run : State → List Label → Prop where
  | start : Run .s []
  | step : Run state tr → Edge state label t → Run t (label :: tr)

theorem run_safe {state : State} {tr : List Label} (run : Run state tr) : Safe tr := by
  suffices h : SafeAt state tr from h.1
  induction run with
  | start => exact safeAt_start
  | step _ edge ih => exact safeAt_step edge ih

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

/-- The current history is safe for a graph state denoting the current process. -/
def invariant (p : Proc Unit Label) (tr : List Label) : Prop :=
  ∃ state, p = process state ∧ SafeAt state tr

theorem invariant_start : invariant (process .s) [] :=
  ⟨.s, rfl, safeAt_start⟩

variable [TraceName Label]

private theorem safeAt_wpa (VP : List Label -n> (Unit → IProp GF)) :
    ⊢ ∀ (state : State), wpaTrace invariant monitor VP (process state) := by
  iloeb as IH
  iintro %state
  rw [process_eq state]
  iapply wpaTrace_branch_intro
  iintro %tr %label %q %hinv %hmem
  obtain ⟨source, heq, hs⟩ := hinv
  have hbranches : successors process state = successors process source := by
    have h := congrArg (fun p => unfold p) (heq.trans (process_eq source))
    simpa [Proc.Branch, unfold_fold] using h
  obtain ⟨t, edge, rfl⟩ := successors_edge (hbranches ▸ hmem)
  have ht := safeAt_step edge hs
  have hnext : invariant (process t) (label :: tr) := ⟨t, rfl, ht⟩
  iframe %hnext
  isplitl []
  · ieval (change _ ⊢@{IProp GF} ⌜Safe (label :: tr)⌝)
    ipureintro
    exact ht.1
  · inext
    iapply IH $$ %t

/-- Starting in `s` with an empty trace, every run passes the monitor. -/
theorem wpa (VP : List Label -n> (Unit → IProp GF)) :
    ⊢ wpaTrace invariant monitor VP (process .s) := by
  iapply safeAt_wpa VP $$ %State.s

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

private theorem mem_edge {s : State} {b : Hyperspace (Label × Later (Proc Unit Label))}
    {label : Label} {q : Later (Proc Unit Label)}
    (hu : unfold (process s) = .inr (.inr b)) (hm : (label, q) ∈ b) :
    ∃ t, Edge s t ∧ q.car = process t := by
  rw [unfold_process] at hu
  cases s <;> simp [shape] at hu
  · subst b
    rcases (Hyperspace.mem_union ..).mp hm with h | h <;> cases (Hyperspace.mem_singleton ..).mp h
    · exact ⟨.one, .enter, rfl⟩
    · exact ⟨.done, .exit, rfl⟩
  · subst b
    cases (Hyperspace.mem_singleton ..).mp hm
    exact ⟨.two, .advance, rfl⟩
  · subst b
    cases (Hyperspace.mem_singleton ..).mp hm
    exact ⟨.zero, .close, rfl⟩

private theorem process_ret {s : State} (h : unfold (process s) = .inl ()) : s = .done := by
  rw [unfold_process] at h
  cases s <;> simp [shape] at h ⊢

private theorem process_no_tick {s : State} {q : Later (Proc Unit Label)}
    (h : unfold (process s) = .inr (.inl q)) : False := by
  rw [unfold_process] at h
  cases s <;> simp [shape] at h

private theorem run_length {check : Option Label → List Label → Prop} {n : Nat}
    {c d : TraceConfig Unit Label} (run : TraceRun check n c d)
    (h : ∃ s, c.1 = process s) : d.2.length = c.2.length + n := by
  induction run with
  | nil => simp
  | cons step _ _ ih =>
    obtain ⟨s, hs⟩ := h
    cases step with
    | tick q tr =>
      have heq : Proc.Tick q = process s := hs
      have hu := congrArg (fun p => unfold p) heq.symm
      rw [Proc.Tick, Proc.Tau, Hom.comp_apply, unfold_fold] at hu
      exact (process_no_tick hu).elim
    | action tr hm =>
      have hu := congrArg (fun p => unfold p) hs.symm
      obtain ⟨t, _, ht⟩ := mem_edge (by simpa [Proc.Branch, unfold_fold] using hu) hm
      have hlen := ih ⟨t, ht⟩
      simp only [List.length_cons] at hlen
      change _ = tr.length + _
      omega

private def phase : State → Nat
  | .zero => 0
  | .one | .done => 1
  | .two => 2

private def phaseInv (p : Proc Unit Label) (tr : List Label) : Prop :=
  ∃ s, p = process s ∧ tr.length % 3 = phase s

private theorem phase_step {s t : State} (edge : Edge s t) {len : Nat}
    (h : len % 3 = phase s) : (len + 1) % 3 = phase t := by
  cases edge <;> simp [phase] at h ⊢ <;> omega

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

private def planInv (target : Nat) (p : Proc Unit Label) (tr : List Label) : Prop :=
  ∃ s n, p = process s ∧ Plan s n ∧ tr.length + n = target

section Logic

private def resources : BundledGFunctors :=
  BundledGFunctors.default.set 0 ⟨constOF (Excl (DiscreteO (List Label)))⟩

private instance : TraceG resources Label := ⟨{ τ := 0, transp := rfl }⟩

local bi (IProp resources)

private def lengthProp (P : Nat → Prop) : List Label -n> IProp resources where
  f tr := iprop(⌜P tr.length⌝)
  ne := ⟨fun _ _ _ h => by
    have heq := forall₂_eq_of_forall₂_dist fun _ => h.imp fun _ => Dist.rfl
    exact heq ▸ Dist.rfl⟩

private abbrev postLength (P : Nat → Prop) : List Label -n> (Unit → IProp resources) :=
  ⟨fun tr _ => lengthProp P tr, ⟨fun _ _ _ h _ => (lengthProp P).ne.ne h⟩⟩

private theorem wpa_cycle [TraceName Label] :
    ⊢ ∀ p : Proc Unit Label,
      wpaTrace phaseInv (Hom.const iprop(⌜True⌝)) (postLength (· % 3 = 1)) p := by
  iloeb as IH
  iintro %p
  unfold wpaTrace
  rw [traceWP_unfold]
  unfold traceWPPre
  unfold TraceState
  rcases hu : unfold p with v | q | b
  · cases v
    iintro %tr ⟨_, %hinv⟩
    obtain ⟨s, rfl, hs⟩ := hinv
    have hret := process_ret hu
    subst s
    exact pure_intro hs
  · iintro %tr ⟨_, %hinv⟩
    obtain ⟨s, rfl, _⟩ := hinv
    exact (process_no_tick hu).elim
  · iintro %tr ⟨Hown, %hinv⟩ %label %q %hm
    obtain ⟨s, rfl, hs⟩ := hinv
    obtain ⟨t, edge, heq⟩ := mem_edge hu hm
    have hnext : phaseInv q.car (label :: tr) := ⟨t, heq, phase_step edge hs⟩
    iapply traceStep_intro $$ [$Hown]
    iframe %hnext
    isplitl []
    · ieval (change _ ⊢@{IProp resources} ⌜True⌝)
      ipureintro
      trivial
    · inext
      iapply IH $$ %q.car

/-- Every terminating execution from state zero records a number of labels congruent to
one modulo three. -/
theorem termination_length_mod
    {tr : List Label} (run : ReturnsWithTrace (process .zero) tr ()) :
    tr.length % 3 = 1 := by
  apply wpaTrace_adequate_returnsWithTrace phaseInv (Hom.const iprop(⌜True⌝)) (postLength (· % 3 = 1))
    (fun _ => True) (fun tr _ => tr.length % 3 = 1) _ _ _ _ run
  · intro tr
    rfl
  · intro tr v
    rfl
  · exact ⟨.zero, rfl, rfl⟩
  · intro trace
    iapply wpa_cycle $$ %_

private theorem wpe_cycle [TraceName Label] (target : Nat) :
    ⊢ ∀ p : Proc Unit Label,
      wpeTrace (planInv target) (lengthProp (· ≤ target)) (postLength (· = target)) p := by
  iloeb as IH
  iintro %p
  unfold wpeTrace
  rw [traceWP_unfold]
  unfold traceWPPre
  unfold TraceState
  rcases hu : unfold p with v | q | b
  · cases v
    iintro %tr ⟨_, %hinv⟩
    obtain ⟨s, n, rfl, plan, hlen⟩ := hinv
    have hret := process_ret hu
    subst s
    cases plan with
    | done =>
      exact pure_intro (by simpa using hlen)
    | step edge _ => cases edge
  · iintro %tr ⟨_, %hinv⟩
    obtain ⟨s, n, rfl, _, _⟩ := hinv
    exact (process_no_tick hu).elim
  · iintro %tr ⟨Hown, %hinv⟩
    obtain ⟨s, n, rfl, plan, hlen⟩ := hinv
    cases plan with
    | done => simp [unfold_process, shape] at hu
    | @step s t n edge rest =>
      obtain ⟨b', hu', hm⟩ := edge_mem edge
      have hb : b' = b := by simpa [hu] using hu'.symm
      subst b'
      iexists a, Later.next (process t)
      iframe %hm
      iapply traceStep_intro $$ [$Hown]
      have hnext : planInv target (process t) (a :: tr) :=
        ⟨t, n, rfl, rest, by simpa [Nat.add_right_comm, Nat.add_assoc] using hlen⟩
      have hbound : (a :: tr).length ≤ target := by simp only [List.length_cons]; omega
      iframe %hnext
      isplitl []
      · exact pure_intro hbound
      · inext
        iapply IH $$ %(process t)

/-- For each number of complete cycles, an angelic execution exits at precisely the
corresponding observation length. -/
theorem termination_at_length (k : Nat) :
    ∃ tr : List Label, ReturnsWithTrace (process .zero) tr () ∧ tr.length = 3 * k + 1 := by
  let target := 3 * k + 1
  let safe (tr : List Label) := tr.length ≤ target
  let post (tr : List Label) (_ : Unit) := tr.length = target
  have hinit : planInv target (process .zero) [] := ⟨.zero, target, rfl, cycle_plan k, by simp⟩
  have hwp [TraceName Label] : ⊢ wpeTrace (planInv target) (lengthProp (· ≤ target))
      (postLength (· = target)) (process .zero) := by
    iapply wpe_cycle target $$ %_
  have h := wpeTrace_adequate_through (planInv target) (lengthProp (· ≤ target))
    (postLength (· = target)) safe post (fun _ => .rfl) (fun _ _ => .rfl)
    hinit hwp (target + 1)
  rcases h.runs with ⟨d, run⟩ | ⟨n, _, tr, v, run, hp⟩
  · have hlen := run_length run ⟨.zero, rfl⟩
    have hne : d.2 ≠ [] := by intro heq; simp [heq] at hlen
    have hsafe := run.monitor (by simp) hne
    simp only [safe] at hsafe
    simp at hlen
    omega
  · cases v
    exact ⟨tr, ⟨n, run.mono (fun _ _ _ => trivial)⟩, hp⟩

end Logic

end ThreeCycle

end Iris.Examples.FirstOrderProcesses
