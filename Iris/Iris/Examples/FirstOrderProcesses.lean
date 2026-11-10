/- Domain equation for first-order non-deterministic processes. -/
module

public import Iris.Algebra.COFESolver
public import Iris.Algebra.Hyperspace
public import Iris.Instances.IProp

@[expose] public section

open Iris BI OFE COFE

namespace Iris.Examples.FirstOrderProcesses

variable (Value Label : Type) [Inhabited Label] [COFE Value] [COFE Label]

/-- The functor `X |-> Value + D(Label × Later X)`. -/
abbrev ProcF : OFunctorPre :=
  SumOF (constOF Value)
    (HyperspaceOF (ProdOF (constOF Label) (LaterOF IdOF)))

instance : Inhabited (ProcF Value Label (ULift Unit) (ULift Unit)) where
  default := Sum.inr <| Hyperspace.singleton <| ⟨ Inhabited.default, Later.next (ULift.up ()) ⟩

noncomputable instance : OFunctorContractive (ProcF Value Label) := inferInstance

abbrev Proc := OFunctor.Fix (ProcF Value Label)

abbrev Proc1 := Value ⊕ Hyperspace (Label × Later (Proc Value Label))

noncomputable def fold : Proc1 Value Label -n> Proc Value Label :=
  OFunctor.Fix.fold (F := ProcF _ _)

noncomputable def unfold : Proc Value Label -n> Proc1 Value Label :=
  OFunctor.Fix.unfold (F := ProcF _ _)

theorem fold_unfold (x : Proc Value Label) : fold _ _ (unfold _ _ x) = x :=
  OFunctor.Fix.fold_unfold (F := ProcF _ _) x

theorem unfold_fold (x : Proc1 Value Label) : unfold _ _ (fold _ _ x) = x :=
  OFunctor.Fix.unfold_fold (F := ProcF _ _) x

/- fold : F D → D, unfold : D → F D

   F-algebra. A morphism g : F X → X
   F-algebra homomorphism
   (D, fold) is the initial algebra

   F-coalgebra. A morphism f : X → F X
   F-coalgebra homomorphism
   (D, unfold) is the final coalgebra

   We are only interested in non-empty objects.
-/
section InitialFinal
variable (X : Type) [COFE X]

/-- mix [g] once into the coalgebra homomorphism [h = fold ∘ Fh ∘ f] -/
noncomputable abbrev mix_coalg (g : X -n> ProcF Value Label X X) (k : X -n> Proc Value Label) : (X -n> Proc Value Label) :=
  (fold _ _).comp <| (OFunctor.map (F := ProcF _ _) k k).comp <| g

instance (g : X -n> ProcF Value Label X X) :
    Contractive (mix_coalg _ _ _ g) where
  distLater_dist H x := (fold _ _).ne.ne (OFunctorContractive.map_distLater (F := ProcF _ _) H H (g x))

/-- The unique coalgebra homomorphism (X, g) → (D, unfold) -/
noncomputable abbrev final_homo (g : X -n> ProcF Value Label X X) : X -n> Proc Value Label :=
  fixpoint (mix_coalg _ _ _ g)

/-- [k = mix g k = fold ∘ Fk ∘ g] -/
theorem final_homo_unfold (g : X -n> ProcF Value Label X X) :
  have k := final_homo _ _ _ g;
  k = mix_coalg  _ _ _ g k
  := fixpoint_unfold (mix_coalg _ _ _ g).toContractiveHom

/-- commuting square of the final homomorphism. unfold ∘ k = Fk ∘ g -/
theorem final_homo_square (g : X -n> ProcF Value Label X X) :
  have k := final_homo _ _ _ g;
  have Fk := OFunctor.map (F := ProcF _ _) k k;
  (unfold _ _).comp k = Fk.comp g := by
    intro k Fk
    ext x
    have H : k = (fold _ _).comp (Fk.comp g) := by apply final_homo_unfold
    rw [H]
    simp
    rw [unfold_fold]

/-- [fixpoint (mix g)] is the unique homomorphism [g → unfold] -/
theorem final_homo_unique (g : X -n> ProcF Value Label X X) (k : X -n> Proc Value Label)
  (H : have Fk := OFunctor.map (F := ProcF _ _) k k; (unfold _ _).comp k = Fk.comp g) :
  k = final_homo _ _ _ g := by
    apply fixpoint_unique (f := (mix_coalg _ _ _ g).toContractiveHom)
    ext x
    simp
    have Hx : ((unfold _ _).comp k) x = ((OFunctor.map (F := ProcF _ _) k k).comp g) x := by rw [H]
    simp at Hx
    rw [← fold_unfold _ _ (k x), Hx]


/-- mix [f] once into the algebra homomorphism [h = f ∘ Fh ∘ unfold] -/
noncomputable abbrev mix_alg (f : ProcF Value Label X X -n> X) (h : Proc Value Label -n> X) : (Proc Value Label -n> X) :=
  f.comp <| (OFunctor.map (F := ProcF _ _) h h).comp <| unfold _ _

instance (f : ProcF Value Label X X -n> X) :
    Contractive (mix_alg _ _ _ f) where
  distLater_dist H x := f.ne.ne (OFunctorContractive.map_distLater (F := ProcF _ _) H H (unfold _ _ x))

variable [Inhabited X]

/-- The unique algebra homomorphism (D, fold) → (X, f) -/
noncomputable abbrev init_homo (f : ProcF Value Label X X -n> X) : Proc Value Label -n> X :=
  fixpoint (mix_alg _ _ _ f)

/-- [h = mix f h = f ∘ Fh ∘ unfold] -/
theorem init_homo_unfold (f : ProcF Value Label X X -n> X) :
  have h := init_homo _ _ _ f;
  h = mix_alg _ _ _ f h
  := fixpoint_unfold (mix_alg _ _ _ f).toContractiveHom

/-- commuting square of the initial homomorphism. h ∘ fold = f ∘ Fh -/
theorem init_homo_square (f : ProcF Value Label X X -n> X) :
  have h := init_homo _ _ _ f;
  have Fh := OFunctor.map (F := ProcF _ _) h h;
  h.comp (fold _ _) = f.comp Fh := by
    intro h Fh
    ext x
    have H : h = f.comp (Fh.comp (unfold _ _)) := by apply init_homo_unfold
    rw [H]
    simp
    rw [unfold_fold]

/-- [fixpoint (mix f)] is the unique homomorphism [fold → f] -/
theorem init_homo_unique (f : ProcF Value Label X X -n> X) (h : Proc Value Label -n> X)
  (H : have Fh := (OFunctor.map (F := ProcF _ _) h h); h.comp (fold _ _) = f.comp Fh) :
  h = init_homo _ _ _ f := by
    apply fixpoint_unique (f := (mix_alg _ _ _ f).toContractiveHom)
    ext x
    rw [← fold_unfold _ _ x]
    generalize (unfold _ _ x) = y
    simp
    let Fh := (OFunctor.map (F := ProcF Value Label) h h);
    have Hy : (h.comp (fold _ _)) y = (f.comp Fh) y := by rw [H]
    simp at Hy
    rw [Hy, unfold_fold]

end InitialFinal

section TraceSemantics

/-- `Step p a q`: the process `p` may take a step labelled `a` to the process `q`. -/
def Step (p : Proc Value Label) (a : Label) (q : Proc Value Label) : Prop :=
  ∃ s ,
    unfold Value Label p = Sum.inr s ∧ (a, Later.next q) ∈ s

/-- Nondeterministic trace semantics: `Runs p labs q` means that `q` is a possible
endpoint of a run of `p` with labels `labs`. -/
def Runs : Proc Value Label → List Label → Proc Value Label → Prop
  | p, [], q => q = p
  | p, a :: rest, q => ∃ r, Step Value Label p a r ∧ Runs r rest q

/-- The set of all endpoints of runs of `p` with labels `labs`. -/
def traces (p : Proc Value Label) (labs : List Label) : Proc Value Label → Prop :=
  fun q => Runs Value Label p labs q

/-- A concrete path through the nondeterministic process, chosen classically.
This is the `X → List Label → X` view of the trace semantics; `traces` retains all
nondeterministic alternatives. -/
noncomputable def trace (p : Proc Value Label) : List Label → Proc Value Label
  | [] => p
  | a :: rest => by
      classical
      exact if h : ∃ q, Step Value Label p a q then
        trace (Classical.choose h) rest
      else p

end TraceSemantics

section WeakestPre

/-- Immediate termination with a value. -/
noncomputable def stop (v : Value) : Proc Value Label :=
  fold Value Label (Sum.inl v)

/-- Prefix a process with an action label. -/
noncomputable def act (a : Label) (p : Proc Value Label) : Proc Value Label :=
  fold Value Label (Sum.inr (Hyperspace.singleton (a, Later.next p)))

/-- Nondeterministic choice: take action `a` and then continue either as `p` or as `q`.
The two alternatives live in the hyperspace power domain. -/
noncomputable def branch (a : Label) (p q : Proc Value Label) : Proc Value Label :=
  fold Value Label (Sum.inr
    (Hyperspace.singleton (a, Later.next p) ∪ Hyperspace.singleton (a, Later.next q)))

/-- `act` is contractive: the recursive occurrence is guarded by `Later`. -/
instance act_contractive (a : Label) :
    Contractive (act (Value := Value) (Label := Label) a) where
  distLater_dist := by
    intro n p q H
    have hLater : Later.next p ≡{n}≡ Later.next q := Contractive.distLater_dist H
    have hpair : (a, Later.next p) ≡{n}≡ (a, Later.next q) :=
      Prod.mk_ne.ne .rfl hLater
    have hsing : Hyperspace.singleton (a, Later.next p) ≡{n}≡
        Hyperspace.singleton (a, Later.next q) :=
      Hyperspace.singleton_ne.ne hpair
    exact (fold Value Label).ne.ne (dist_inr hsing)

/-- A process that loops forever, repeatedly performing action `a`. -/
noncomputable def loop (a : Label) : Proc Value Label :=
  fixpoint (act (Value := Value) (Label := Label) a)

theorem loop_unfold (a : Label) :
    loop (Value := Value) (Label := Label) a =
      act (Value := Value) (Label := Label) a
        (loop (Value := Value) (Label := Label) a) := by
  unfold loop
  exact fixpoint_unfold (f := (act (Value := Value) (Label := Label) a).toContractiveHom)

/-- Wait `k` steps (performing `a` each time), then terminate with `v`. -/
noncomputable def wait (a : Label) : Nat → Value → Proc Value Label
  | 0, v => stop (Value := Value) (Label := Label) v
  | k + 1, v => act (Value := Value) (Label := Label) a (wait a k v)

/-! ## Weakest precondition -/

/-- No state is needed, so we use the trivial resource functor. -/
abbrev GF : BundledGFunctors := BundledGFunctors.default

/- TODO:: record the transition labels prefix and test it after transition -/

/-- The guarded functional defining the weakest precondition.  A value satisfies the
postcondition, and every possible step must satisfy the precondition of its target. -/
noncomputable def wpa_pre (P : Value → IProp GF) (wp : Proc Value Label → IProp GF)
    (p : Proc Value Label) : IProp GF :=
  match unfold Value Label p with
  | .inl v => P v
  | .inr s => iprop(∀ (a : Label) (q : Later (Proc Value Label)),
      ⌜(a, q) ∈ s⌝ -∗ ▷ wp q.car)

/-- `wp_F P` is contractive because the recursive call is under `▷`. -/
instance wpa_pre_contractive (P : Value → IProp GF) :
    Contractive (wpa_pre (Value := Value) (Label := Label) P) where
  distLater_dist := by
    intro n wp wp' H p
    unfold wpa_pre
    split
    · exact .rfl
    · refine forall_ne fun a => ?_
      refine forall_ne fun q => ?_
      refine wand_ne.ne .rfl ?_
      exact Contractive.distLater_dist (f := BI.later)
        (fun m hm => H m hm q.car)

/-- The weakest precondition: if a run of `p` ends in a value `v`, then `P v` holds. -/
noncomputable def wpa {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]
    (p : Proc Value Label) (P : Value → IProp GF) : IProp GF :=
  fixpoint (wpa_pre (Value := Value) (Label := Label) P) p

/-- The weakest precondition specialized to a pure postcondition. -/
noncomputable abbrev wpaPure {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]
    (p : Proc Value Label) (P : Value → Prop) : IProp GF :=
  wpa p (fun v => iprop(⌜P v⌝))

/-- Pure satisfaction of a weakest precondition. -/
abbrev satisfiesA {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]
    (p : Proc Value Label) (P : Value → Prop) : Prop :=
  ⊢ wpaPure p P

theorem wpa_unfold (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (Value := Value) (Label := Label) p P =
      wpa_pre (Value := Value) (Label := Label) P
        (fun q => wpa (Value := Value) (Label := Label) q P) p := by
  unfold wpa
  exact congrArg (fun f => f p)
    (fixpoint_unfold (f := (wpa_pre (Value := Value) (Label := Label) P).toContractiveHom))

/-- A value satisfies its postcondition immediately. -/
theorem wpa_stop (v : Value) (P : Value → IProp GF) :
    wpa (stop (Value := Value) (Label := Label) v) P = P v := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [show unfold Value Label (stop (Value := Value) (Label := Label) v) = Sum.inl v from
    unfold_fold (Value := Value) (Label := Label) (Sum.inl v)]

/-- The unfolding of the weakest precondition of a prefixed process. -/
theorem wpa_act (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (act (Value := Value) (Label := Label) a p) P =
      iprop(∀ (b : Label) (q : Later (Proc Value Label)),
        ⌜(b, q) ∈ Hyperspace.singleton (a, Later.next p)⌝ -∗
          ▷ wpa (Value := Value) (Label := Label) q.car P) := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [show unfold Value Label (act (Value := Value) (Label := Label) a p) =
      Sum.inr (Hyperspace.singleton (a, Later.next p)) from
    unfold_fold (Value := Value) (Label := Label) (Sum.inr _)]

/-- The universal precondition of a process whose unfolding is `Sum.inr s`. -/
theorem wpa_fold_inr (s : Hyperspace (Label × Later (Proc Value Label)))
    (P : Value → IProp GF) :
    wpa (Value := Value) (Label := Label) (fold Value Label (Sum.inr s)) P =
      iprop(∀ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ -∗ ▷ wpa (Value := Value) (Label := Label) q.car P) := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [unfold_fold (Value := Value) (Label := Label) (Sum.inr s)]

/-- Eliminating the weakest precondition of `act a p`. -/
theorem wpa_act_elim (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (Value := Value) (Label := Label)
        (act (Value := Value) (Label := Label) a p) P ⊢
      ▷ wpa (Value := Value) (Label := Label) p P := by
  rw [wpa_act]
  iintro H
  have hmem : (a, Later.next p) ∈ Hyperspace.singleton (a, Later.next p) :=
    Hyperspace.mem_singleton _ _ |>.mpr rfl
  ispecialize H $$ %a %(Later.next p) %hmem
  iexact H

/-- Introducing the weakest precondition of `act a p`. -/
theorem wpa_act_intro (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpa (Value := Value) (Label := Label) p P ⊢
      wpa (Value := Value) (Label := Label)
        (act (Value := Value) (Label := Label) a p) P := by
  rw [wpa_act]
  iintro H %b %q %Hmem
  have hq : q = Later.next p := by
    have hpair : (b, q) = (a, Later.next p) :=
      (Hyperspace.mem_singleton (b, q) (a, Later.next p)).mp Hmem
    exact Prod.ext_iff.mp hpair |>.2
  rw [hq]
  dsimp only
  iexact H

/-- The general step rule: a step takes the precondition of the target. -/
theorem wpa_step_elim {p : Proc Value Label} {a : Label} {q : Proc Value Label}
    {P : Value → IProp GF} (h : Step Value Label p a q) :
    wpa (Value := Value) (Label := Label) p P ⊢
      ▷ wpa (Value := Value) (Label := Label) q P := by
  obtain ⟨s, hunf, hmem⟩ := h
  rw [wpa_unfold]
  unfold wpa_pre
  rw [hunf]
  iintro H
  ispecialize H $$ %a %(Later.next q) %hmem
  dsimp only
  iexact H

/-- A looping process satisfies every safety precondition: it never terminates. -/
theorem wpa_loop (a : Label) (P : Value → IProp GF) :
    ⊢ wpa (Value := Value) (Label := Label)
      (loop (Value := Value) (Label := Label) a) P := by
  iapply loeb_weak
  iintro HLöb
  conv => rhs; rw [loop_unfold]
  iapply wpa_act_intro
  iexact HLöb
  itrivial

theorem wpa_wait_zero (a : Label) (v : Value) (P : Value → IProp GF) :
    wpa (Value := Value) (Label := Label)
        (wait (Value := Value) (Label := Label) a 0 v) P = P v := by
  change wpa (Value := Value) (Label := Label)
      (stop (Value := Value) (Label := Label) v) P = P v
  exact wpa_stop (Value := Value) (Label := Label) v P

/-- Waiting finitely many steps preserves a pure postcondition. -/
theorem wpa_wait_of (a : Label) (k : Nat) (v : Value) (P : Value → Prop) (h : P v) :
    ⊢ wpa (Value := Value) (Label := Label)
      (wait (Value := Value) (Label := Label) a k v) (fun v => iprop(⌜P v⌝)) := by
  induction k with
  | zero =>
    rw [wpa_wait_zero]
    exact pure_intro h
  | succ k IH =>
    change ⊢ wpa (Value := Value) (Label := Label)
      (act (Value := Value) (Label := Label) a
        (wait (Value := Value) (Label := Label) a k v)) (fun v => iprop(⌜P v⌝))
    iapply wpa_act_intro
    iapply later_intro
    exact IH

/-! ## Existential weakest precondition -/

/-- The guarded functional defining the existential weakest precondition: either the
process is already a value satisfying `P`, or there is a step to a target satisfying the
recursive precondition. -/
noncomputable def wpe_pre (P : Value → IProp GF) (wpe : Proc Value Label → IProp GF)
    (p : Proc Value Label) : IProp GF :=
  match unfold Value Label p with
  | .inl v => P v
  | .inr s => iprop(∃ (a : Label) (q : Later (Proc Value Label)),
      ⌜(a, q) ∈ s⌝ ∗ ▷ wpe q.car)

/-- `wpe_pre P` is contractive because the recursive call is under `▷`. -/
instance wpe_pre_contractive (P : Value → IProp GF) :
    Contractive (wpe_pre (Value := Value) (Label := Label) P) where
  distLater_dist := by
    intro n wpe wpe' H p
    unfold wpe_pre
    split
    · exact .rfl
    · refine exists_ne fun a => ?_
      refine exists_ne fun q => ?_
      refine sep_ne.ne .rfl ?_
      exact Contractive.distLater_dist (f := BI.later)
        (fun m hm => H m hm q.car)

/-- Existential weakest precondition: some run of `p` terminates in a value satisfying `P`. -/
noncomputable def wpe {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]
    (p : Proc Value Label) (P : Value → IProp GF) : IProp GF :=
  fixpoint (wpe_pre (Value := Value) (Label := Label) P) p

/-- The existential weakest precondition specialized to a pure postcondition. -/
noncomputable abbrev wpePure {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]
    (p : Proc Value Label) (P : Value → Prop) : IProp GF :=
  wpe p (fun v => iprop(⌜P v⌝))

/-- Pure satisfaction of an existential weakest precondition. -/
abbrev satisfiesE {Value Label : Type} [COFE Value] [COFE Label] [Inhabited Label]
    (p : Proc Value Label) (P : Value → Prop) : Prop :=
  ⊢ wpePure p P

theorem wpe_unfold (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (Value := Value) (Label := Label) p P =
      wpe_pre (Value := Value) (Label := Label) P
        (fun q => wpe (Value := Value) (Label := Label) q P) p := by
  unfold wpe
  exact congrArg (fun f => f p)
    (fixpoint_unfold (f := (wpe_pre (Value := Value) (Label := Label) P).toContractiveHom))

/-- A value satisfies its existential postcondition immediately. -/
theorem wpe_stop (v : Value) (P : Value → IProp GF) :
    wpe (stop (Value := Value) (Label := Label) v) P = P v := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [show unfold Value Label (stop (Value := Value) (Label := Label) v) = Sum.inl v from
    unfold_fold (Value := Value) (Label := Label) (Sum.inl v)]

/-- The unfolding of the existential precondition of a prefixed process. -/
theorem wpe_act (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (act (Value := Value) (Label := Label) a p) P =
      iprop(∃ (b : Label) (q : Later (Proc Value Label)),
        ⌜(b, q) ∈ Hyperspace.singleton (a, Later.next p)⌝ ∗
          ▷ wpe (Value := Value) (Label := Label) q.car P) := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [show unfold Value Label (act (Value := Value) (Label := Label) a p) =
      Sum.inr (Hyperspace.singleton (a, Later.next p)) from
    unfold_fold (Value := Value) (Label := Label) (Sum.inr _)]

/-- The existential precondition of a process whose unfolding is `Sum.inr s`. -/
theorem wpe_fold_inr (s : Hyperspace (Label × Later (Proc Value Label)))
    (P : Value → IProp GF) :
    wpe (Value := Value) (Label := Label) (fold Value Label (Sum.inr s)) P =
      iprop(∃ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ ∗ ▷ wpe (Value := Value) (Label := Label) q.car P) := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [unfold_fold (Value := Value) (Label := Label) (Sum.inr s)]

/-- Introducing the existential precondition of `act a p`. -/
theorem wpe_act_intro (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpe (Value := Value) (Label := Label) p P ⊢
      wpe (Value := Value) (Label := Label)
        (act (Value := Value) (Label := Label) a p) P := by
  rw [wpe_act]
  iintro H
  iexists a, Later.next p
  isplit
  · ipureintro
    exact (Hyperspace.mem_singleton _ _).mpr rfl
  · dsimp only
    iexact H

/-- Eliminating the existential precondition of `act a p`: the only step is the one
labelled `a`. -/
theorem wpe_act_elim (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (Value := Value) (Label := Label)
        (act (Value := Value) (Label := Label) a p) P ⊢
      ▷ wpe (Value := Value) (Label := Label) p P := by
  rw [wpe_act]
  iintro ⟨%b, %q, %Hmem, Hrec⟩
  have hq : q = Later.next p := by
    have hpair : (b, q) = (a, Later.next p) :=
      (Hyperspace.mem_singleton (b, q) (a, Later.next p)).mp Hmem
    exact Prod.ext_iff.mp hpair |>.2
  rw [hq]
  dsimp only
  iexact Hrec

/-- A concrete step introduces the existential precondition of its source. -/
theorem wpe_step_intro {p : Proc Value Label} {a : Label} {q : Proc Value Label}
    {P : Value → IProp GF} (h : Step Value Label p a q) :
    ▷ wpe (Value := Value) (Label := Label) q P ⊢
      wpe (Value := Value) (Label := Label) p P := by
  obtain ⟨s, hunf, hmem⟩ := h
  conv => rhs; rw [wpe_unfold]
  unfold wpe_pre
  rw [hunf]
  iintro H
  iexists a, Later.next q
  isplit
  · ipureintro
    exact hmem
  · dsimp only
    iexact H

theorem wpe_wait_zero (a : Label) (v : Value) (P : Value → IProp GF) :
    wpe (Value := Value) (Label := Label)
        (wait (Value := Value) (Label := Label) a 0 v) P = P v := by
  change wpe (Value := Value) (Label := Label)
      (stop (Value := Value) (Label := Label) v) P = P v
  exact wpe_stop (Value := Value) (Label := Label) v P

/-- Waiting finitely many steps preserves a pure existential postcondition. -/
theorem wpe_wait_of (a : Label) (k : Nat) (v : Value) (P : Value → Prop) (h : P v) :
    ⊢ wpe (Value := Value) (Label := Label)
      (wait (Value := Value) (Label := Label) a k v) (fun v => iprop(⌜P v⌝)) := by
  induction k with
  | zero =>
    rw [wpe_wait_zero]
    exact pure_intro h
  | succ k IH =>
    change ⊢ wpe (Value := Value) (Label := Label)
      (act (Value := Value) (Label := Label) a
        (wait (Value := Value) (Label := Label) a k v)) (fun v => iprop(⌜P v⌝))
    iapply wpe_act_intro
    iapply later_intro
    exact IH

/-! ## Nondeterministic choice -/

/-- Safety of a binary branch requires safety of both branches. -/
theorem wpa_branch_intro (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    (▷ wpa (Value := Value) (Label := Label) p P) ∗
      (▷ wpa (Value := Value) (Label := Label) q P) ⊢
        wpa (Value := Value) (Label := Label)
          (branch (Value := Value) (Label := Label) a p q) P := by
  unfold branch
  rw [wpa_fold_inr]
  iintro ⟨Hp, Hq⟩
  iintro %b %r %Hmem
  rcases (Hyperspace.mem_union _ _ _).mp Hmem with Hmem | Hmem
  · have hr : r = Later.next p := by
      have hpair : (b, r) = (a, Later.next p) :=
        (Hyperspace.mem_singleton _ _).mp Hmem
      exact Prod.ext_iff.mp hpair |>.2
    rw [hr]
    dsimp only
    iexact Hp
  · have hr : r = Later.next q := by
      have hpair : (b, r) = (a, Later.next q) :=
        (Hyperspace.mem_singleton _ _).mp Hmem
      exact Prod.ext_iff.mp hpair |>.2
    rw [hr]
    dsimp only
    iexact Hq

/-- Eliminating the left branch of a nondeterministic choice (safety). -/
theorem wpa_branch_elim_left (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    wpa (Value := Value) (Label := Label)
        (branch (Value := Value) (Label := Label) a p q) P ⊢
      ▷ wpa (Value := Value) (Label := Label) p P := by
  unfold branch
  rw [wpa_fold_inr]
  iintro H
  have hmem : (a, Later.next p) ∈
      (Hyperspace.singleton (a, Later.next p) ∪
        Hyperspace.singleton (a, Later.next q)) :=
    (Hyperspace.mem_union _ _ _).mpr
      (Or.inl ((Hyperspace.mem_singleton _ _).mpr rfl))
  ispecialize H $$ %a %(Later.next p) %hmem
  dsimp only
  iexact H

/-- Eliminating the right branch of a nondeterministic choice (safety). -/
theorem wpa_branch_elim_right (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    wpa (Value := Value) (Label := Label)
        (branch (Value := Value) (Label := Label) a p q) P ⊢
      ▷ wpa (Value := Value) (Label := Label) q P := by
  unfold branch
  rw [wpa_fold_inr]
  iintro H
  have hmem : (a, Later.next q) ∈
      (Hyperspace.singleton (a, Later.next p) ∪
        Hyperspace.singleton (a, Later.next q)) :=
    (Hyperspace.mem_union _ _ _).mpr
      (Or.inr ((Hyperspace.mem_singleton _ _).mpr rfl))
  ispecialize H $$ %a %(Later.next q) %hmem
  dsimp only
  iexact H

/-- Liveness of a branch can choose the left alternative. -/
theorem wpe_branch_intro_left (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpe (Value := Value) (Label := Label) p P ⊢
      wpe (Value := Value) (Label := Label)
        (branch (Value := Value) (Label := Label) a p q) P := by
  unfold branch
  rw [wpe_fold_inr]
  iintro H
  iexists a, Later.next p
  isplit
  · ipureintro
    exact (Hyperspace.mem_union _ _ _).mpr
      (Or.inl ((Hyperspace.mem_singleton _ _).mpr rfl))
  · dsimp only
    iexact H

/-- Liveness of a branch can choose the right alternative. -/
theorem wpe_branch_intro_right (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpe (Value := Value) (Label := Label) q P ⊢
      wpe (Value := Value) (Label := Label)
        (branch (Value := Value) (Label := Label) a p q) P := by
  unfold branch
  rw [wpe_fold_inr]
  iintro H
  iexists a, Later.next q
  isplit
  · ipureintro
    exact (Hyperspace.mem_union _ _ _).mpr
      (Or.inr ((Hyperspace.mem_singleton _ _).mpr rfl))
  · dsimp only
    iexact H

/-- Any terminating run of a branch goes through one of the two alternatives. -/
theorem wpe_branch_elim (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    wpe (Value := Value) (Label := Label)
        (branch (Value := Value) (Label := Label) a p q) P ⊢
      (▷ wpe (Value := Value) (Label := Label) p P) ∨
        (▷ wpe (Value := Value) (Label := Label) q P) := by
  unfold branch
  rw [wpe_fold_inr]
  iintro ⟨%b, %r, %Hmem, Hrec⟩
  rcases (Hyperspace.mem_union _ _ _).mp Hmem with Hmem | Hmem
  · ileft
    have hr : r = Later.next p := by
      have hpair : (b, r) = (a, Later.next p) :=
        (Hyperspace.mem_singleton _ _).mp Hmem
      exact Prod.ext_iff.mp hpair |>.2
    subst r
    dsimp only
    iexact Hrec
  · iright
    have hr : r = Later.next q := by
      have hpair : (b, r) = (a, Later.next q) :=
        (Hyperspace.mem_singleton _ _).mp Hmem
      exact Prod.ext_iff.mp hpair |>.2
    subst r
    dsimp only
    iexact Hrec

end WeakestPre

/- Note: we do not prove a loop rule for `wpe`.  A looping process has no terminating
run, so `wpe loop P` should not be provable.  Both `wpa` and `wpe` use the Banach fixed
point above; a true least-fixpoint treatment of liveness would use `bi_least_fixpoint`
instead. -/

section WpExample

abbrev V : Type := Nat
abbrev L : Type := Unit

local instance : COFE V := COFE.ofDiscrete _
local instance : Inhabited V := ⟨0⟩
local instance : COFE L := COFE.ofDiscrete _

/-- Terminates immediately with `42`. -/
noncomputable def stop42 : Proc V L :=
  stop (Value := V) (Label := L) 42

/-- Loops forever, performing `()` at every step. -/
noncomputable def loopUnit : Proc V L :=
  loop (Value := V) (Label := L) ()

/-- Waits three steps, then terminates with `42`. -/
noncomputable def wait3 : Proc V L :=
  wait (Value := V) (Label := L) () 3 42

/-- Terminates immediately with `7`. -/
noncomputable def stop7 : Proc V L :=
  stop (Value := V) (Label := L) 7

/-- Nondeterministically terminates with `42` or with `7`. -/
noncomputable def choose42or7 : Proc V L :=
  branch (Value := V) (Label := L) () stop42 stop7

/-- Nondeterministically loops forever or terminates with `42`. -/
noncomputable def chooseLoopOr42 : Proc V L :=
  branch (Value := V) (Label := L) () (loop (Value := V) (Label := L) ()) stop42

example : satisfiesA stop42 (· = 42) := by
  rw [show stop42 = stop (Value := V) (Label := L) 42 from rfl]
  change ⊢ wpa (stop (Value := V) (Label := L) 42) (fun v => iprop(⌜v = 42⌝))
  rw [wpa_stop]
  exact pure_intro rfl

example (P : V → IProp GF) : ⊢ wpa loopUnit P := by
  rw [show loopUnit = loop (Value := V) (Label := L) () from rfl]
  exact wpa_loop (Value := V) (Label := L) () P

example : satisfiesA wait3 (· = 42) := by
  rw [show wait3 = wait (Value := V) (Label := L) () 3 42 from rfl]
  change ⊢ wpa (wait (Value := V) (Label := L) () 3 42) (fun v => iprop(⌜v = 42⌝))
  exact wpa_wait_of (Value := V) (Label := L) () 3 42 (fun v => v = 42) rfl

example : satisfiesE stop42 (· = 42) := by
  rw [show stop42 = stop (Value := V) (Label := L) 42 from rfl]
  change ⊢ wpe (stop (Value := V) (Label := L) 42) (fun v => iprop(⌜v = 42⌝))
  rw [wpe_stop]
  exact pure_intro rfl

example : satisfiesE wait3 (· = 42) := by
  rw [show wait3 = wait (Value := V) (Label := L) () 3 42 from rfl]
  change ⊢ wpe (wait (Value := V) (Label := L) () 3 42) (fun v => iprop(⌜v = 42⌝))
  exact wpe_wait_of (Value := V) (Label := L) () 3 42 (fun v => v = 42) rfl

/-- Safety for a nondeterministic branch: both alternatives must satisfy the predicate. -/
example : satisfiesA choose42or7 (fun v => v = 42 ∨ v = 7) := by
  rw [show choose42or7 = branch (Value := V) (Label := L) () stop42 stop7 from rfl]
  change ⊢ wpa (branch (Value := V) (Label := L) () stop42 stop7)
    (fun v => iprop(⌜v = 42 ∨ v = 7⌝))
  iapply wpa_branch_intro
  isplitr
  · iapply later_intro
    rw [show stop42 = stop (Value := V) (Label := L) 42 from rfl]
    rw [wpa_stop]
    exact pure_intro (Or.inl rfl)
  · iapply later_intro
    rw [show stop7 = stop (Value := V) (Label := L) 7 from rfl]
    rw [wpa_stop]
    exact pure_intro (Or.inr rfl)

/-- Liveness for a nondeterministic branch may choose the left alternative. -/
example : satisfiesE choose42or7 (· = 42) := by
  rw [show choose42or7 = branch (Value := V) (Label := L) () stop42 stop7 from rfl]
  change ⊢ wpe (branch (Value := V) (Label := L) () stop42 stop7)
    (fun v => iprop(⌜v = 42⌝))
  iapply wpe_branch_intro_left
  iapply later_intro
  rw [show stop42 = stop (Value := V) (Label := L) 42 from rfl]
  rw [wpe_stop]
  exact pure_intro rfl

/-- Liveness may instead choose the right alternative. -/
example : satisfiesE choose42or7 (· = 7) := by
  rw [show choose42or7 = branch (Value := V) (Label := L) () stop42 stop7 from rfl]
  change ⊢ wpe (branch (Value := V) (Label := L) () stop42 stop7)
    (fun v => iprop(⌜v = 7⌝))
  iapply wpe_branch_intro_right
  iapply later_intro
  rw [show stop7 = stop (Value := V) (Label := L) 7 from rfl]
  rw [wpe_stop]
  exact pure_intro rfl

/-- Liveness can ignore a diverging branch and pick the terminating one. -/
example : satisfiesE chooseLoopOr42 (· = 42) := by
  rw [show chooseLoopOr42 =
    branch (Value := V) (Label := L) ()
      (loop (Value := V) (Label := L) ()) stop42 from rfl]
  change ⊢ wpe (branch (Value := V) (Label := L) ()
      (loop (Value := V) (Label := L) ()) stop42) (fun v => iprop(⌜v = 42⌝))
  iapply wpe_branch_intro_right
  iapply later_intro
  rw [show stop42 = stop (Value := V) (Label := L) 42 from rfl]
  rw [wpe_stop]
  exact pure_intro rfl

end WpExample

end Iris.Examples.FirstOrderProcesses
