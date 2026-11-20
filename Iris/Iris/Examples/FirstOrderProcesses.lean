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

variable {Value Label : Type} [Inhabited Label] [COFE Value] [COFE Label]

noncomputable def fold : Proc1 Value Label -n> Proc Value Label :=
  OFunctor.Fix.fold (F := ProcF _ _)

noncomputable def unfold : Proc Value Label -n> Proc1 Value Label :=
  OFunctor.Fix.unfold (F := ProcF _ _)

theorem fold_unfold (x : Proc Value Label) : fold (unfold x) = x :=
  OFunctor.Fix.fold_unfold (F := ProcF _ _) x

theorem unfold_fold (x : Proc1 Value Label) : unfold (fold x) = x :=
  OFunctor.Fix.unfold_fold (F := ProcF _ _) x

theorem fold_inj {x y : Proc1 Value Label} (H : fold x = fold y) : x = y := by
  rw [← unfold_fold x, ← unfold_fold y]
  rw [H]

theorem unfold_inj {x y : Proc Value Label} (H : unfold x = unfold y) : x = y := by
  rw [← fold_unfold x, ← fold_unfold y]
  rw [H]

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
variable {X : Type} [COFE X]
variable (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X)
variable (h : Proc Value Label -n> X) (k : X -n> Proc Value Label) 

/-- mix [g] once into the coalgebra homomorphism [k = fold ∘ Fk ∘ g] -/
noncomputable abbrev mix_coalg : X -n> Proc Value Label :=
  fold.comp <| (OFunctor.map (F := ProcF _ _) k k).comp <| g

instance : Contractive (mix_coalg g) where
  distLater_dist H x := fold.ne.ne (OFunctorContractive.map_distLater (F := ProcF _ _) H H (g x))

/-- The unique coalgebra homomorphism (X, g) → (D, unfold) -/
noncomputable abbrev final_homo : X -n> Proc Value Label :=
  fixpoint (mix_coalg g)

/-- [k = mix g k = fold ∘ Fk ∘ g] -/
theorem final_homo_unfold : have k := final_homo g;
  k = mix_coalg g k := fixpoint_unfold (mix_coalg g).toContractiveHom

/-- commuting square of the final homomorphism. unfold ∘ k = Fk ∘ g -/
theorem final_homo_square :
  have k := final_homo g;
  have Fk := OFunctor.map (F := ProcF _ _) k k;
  unfold.comp k = Fk.comp g := by
    intro k Fk
    ext x
    have H : k = fold.comp (Fk.comp g) := by apply final_homo_unfold
    rw [H]
    simp
    rw [unfold_fold]

/-- [fixpoint (mix g)] is the unique homomorphism [g → unfold] -/
theorem final_homo_unique (H : have Fk := OFunctor.map (F := ProcF _ _) k k; unfold.comp k = Fk.comp g) :
  k = final_homo g := by
    apply fixpoint_unique (f := (mix_coalg g).toContractiveHom)
    ext x
    simp
    have Hx : (unfold.comp k) x = ((OFunctor.map (F := ProcF _ _) k k).comp g) x := by rw [H]
    simp at Hx
    rw [← fold_unfold (k x), Hx]


/-- mix [f] once into the algebra homomorphism [h = f ∘ Fh ∘ unfold] -/
noncomputable abbrev mix_alg : (Proc Value Label -n> X) :=
  f.comp <| (OFunctor.map (F := ProcF _ _) h h).comp <| unfold

instance : Contractive (mix_alg f) where
  distLater_dist H x := f.ne.ne (OFunctorContractive.map_distLater (F := ProcF _ _) H H (unfold x))

variable [Inhabited X]

/-- The unique algebra homomorphism (D, fold) → (X, f) -/
noncomputable abbrev init_homo : Proc Value Label -n> X :=
  fixpoint (mix_alg f)

/-- [h = mix f h = f ∘ Fh ∘ unfold] -/
theorem init_homo_unfold :
  have h := init_homo f;
  h = mix_alg f h
  := fixpoint_unfold (mix_alg f).toContractiveHom

/-- commuting square of the initial homomorphism. h ∘ fold = f ∘ Fh -/
theorem init_homo_square :
  have h := init_homo f;
  have Fh := OFunctor.map (F := ProcF _ _) h h;
  h.comp fold = f.comp Fh := by
    intro h Fh
    ext x
    have H : h = f.comp (Fh.comp unfold) := by apply init_homo_unfold
    rw [H]
    simp
    rw [unfold_fold]

/-- [fixpoint (mix f)] is the unique homomorphism [fold → f] -/
theorem init_homo_unique (H : have Fh := (OFunctor.map (F := ProcF _ _) h h); h.comp fold = f.comp Fh) :
  h = init_homo f := by
    apply fixpoint_unique (f := (mix_alg f).toContractiveHom)
    ext x
    rw [← fold_unfold x]
    generalize (unfold x) = y
    simp
    let Fh := (OFunctor.map (F := ProcF Value Label) h h);
    have Hy : (h.comp fold) y = (f.comp Fh) y := by rw [H]
    simp at Hy
    rw [Hy, unfold_fold]

end InitialFinal

/- This part is a formalization of section 4 of
   On the foundations of final coalgebra semantics: non-well-founded sets, partial orders, metric spaces.
   Daniele Turi and Jan Rutten. MSCS'98.
-/
section bisim

variable {X : Type} [COFE X]
variable (g1 : X -n> ProcF Value Label X X)
variable {Y : Type} [COFE Y]
variable (g2 : Y -n> ProcF Value Label Y Y)

def halt x v := match g1 x with
    | Sum.inl v' => v = v'
    | Sum.inr _ => False

def trans x a x' := match g1 x with
    | Sum.inl _ => False
    | Sum.inr s => (a, Later.next x') ∈ s

def explicit_bisim (rel : X × Y → Prop) :=
  ∀ p, rel p → have (x, y) := p
    (∀ a x', trans g1 x a x' →
      ∃ y', trans g2 y a y' ∧ rel (x', y'))
    ∧ (∀ a y', trans g2 y a y' →
      ∃ x', trans g1 x a x' ∧ rel (x', y'))
    ∧ (∀ (v : Value), halt g1 x v → halt g2 y v)
    ∧ (∀ (v : Value), halt g2 y v → halt g1 x v)

def rel_proj1 (R : X × Y → Prop) : Subtype R -n> X
  := ⟨ Prod.fst.comp Subtype.val, NonExpansive.comp inferInstance inferInstance ⟩
def rel_proj2 (R : X × Y → Prop) : Subtype R -n> Y
  := ⟨ Prod.snd.comp Subtype.val, NonExpansive.comp inferInstance inferInstance ⟩

-- g₁ ∘ π₁ : R → X → F X
-- g₂ ∘ π₂ : R → Y → F Y
-- F π₁ ∘ step : R → F R → F X
-- F π₂ ∘ step : R → F R → F Y
def coalg_bisim {R : X × Y → Prop} {cofe : IsCOFE (Subtype R)}
  (gR : Subtype R -n> ProcF Value Label (Subtype R) (Subtype R))
  := have p1 := rel_proj1 R; have p2 := rel_proj2 R;
  g1.comp p1 = (OFunctor.map (F := ProcF _ _) p1 p1).comp gR
  ∧ g2.comp p2 = (OFunctor.map (F := ProcF _ _) p2 p2).comp gR

def exp_bisim_gR {R : X × Y → Prop} {cofe : IsCOFE (Subtype R)} (H : explicit_bisim g1 g2 R)
  : Subtype R -n> ProcF Value Label (Subtype R) (Subtype R) := by
  constructor
  case f =>
    intro ⟨ ⟨ x, y ⟩, HR ⟩
    obtain ⟨Ht1, ⟨Ht2, ⟨Hh1, Hh2⟩⟩⟩ := H (x, y) HR
    rcases H1 : g1 x with v1 | s1
    · have Halt1 : halt g1 x v1 := by unfold halt; rw [H1]
      have Halt2 : halt g2 y v1 := Hh1 _ Halt1
      exact Sum.inl v1
    · apply Sum.inr
      sorry
  case ne => sorry

-- TODO: co-algebra bisimulation and explicit bisimulation
theorem explicit_bisim_is_coalg_bisim {R : X × Y → Prop} {cofe : IsCOFE (Subtype R)} (H : explicit_bisim g1 g2 R)
  : coalg_bisim g1 g2 (cofe := cofe) (exp_bisim_gR g1 g2 H)
  := by sorry

-- (x : X) and (y : Y) have identical behavior are identify by their image in the final co-algebra
def final_eq (p : X × Y) : Prop := final_homo g1 p.1 = final_homo g2 p.2

-- bisimilarity relation induced by equality in the final co-algebra
def final_rel := Subtype (final_eq g1 g2)

-- the equality relation on final semantics is limit preserving
theorem final_eq_lim : LimitPreserving (final_eq g1 g2) := 
  LimitPreserving.equiv
    ((final_homo g1).comp ⟨Prod.fst, inferInstance⟩)
    ((final_homo g2).comp ⟨Prod.snd, inferInstance⟩)

instance final_rel_ofe : OFE (final_rel g1 g2) := inferInstanceAs (OFE (Subtype _))
instance final_rel_cofe : IsCOFE (final_rel g1 g2) := sigCofe (final_eq_lim g1 g2)

-- <a, <x',y'>> ∈ xR'y := <a,x'> ∈ g1(x) ∧ <a, y'> ∈ g2(y) ∧ x' R y'

/- [x ∼ y] steps to:
   (1) halting process: [v]
   (2) can take [a] step: { (a, x' ∼ y') } where [x -a> x'], [y -a> y'], and [x' ∼ y']
-/

-- instance final_gR_ne : NonExpansive (final_gR_f g1 g2) := by sorry

def final_gR : final_rel g1 g2 -n> ProcF Value Label (final_rel g1 g2) (final_rel g1 g2) := by
  constructor
  case f =>
    intro ⟨ ⟨ x, y ⟩, H ⟩
    replace H : final_homo g1 x = final_homo g2 y := H
    conv at H => lhs; rw [final_homo_unfold]
    conv at H => rhs; rw [final_homo_unfold]
    simp at H
    have H := fold_inj H
    rcases H1 : g1 x with v1 | s1
      <;> rcases H2 : g2 y with v2 | s2
      <;> rw [H1, H2] at H
      <;> simp [OFunctor.map, Sum.mapO] at H
    · exact Sum.inl v1
    · apply Sum.inr
      -- FIXME: blocker: define product and subset comprehension for hyperspaces
      sorry
  case ne => sorry

-- the final semantics equality is a co-algebraic bisimulation
theorem final_gR_bisim : coalg_bisim g1 g2 (cofe := final_rel_cofe g1 g2) (final_gR g1 g2) := by sorry

-- co-algebraic bisimulation implies final semantics equality
theorem coalg_bisim_final_rel {R : X × Y → Prop} {cofe : IsCOFE (Subtype R)}
  (gR : Subtype R -n> ProcF Value Label (Subtype R) (Subtype R))
  (H : coalg_bisim g1 g2 gR)
  : ∀ xy, R xy → final_eq g1 g2 xy := by
    obtain ⟨ H1, H2 ⟩ := H
    let g1r1 : Subtype R -n> Proc Value Label := (final_homo g1).comp (rel_proj1 R)
    let g2r2 : Subtype R -n> Proc Value Label := (final_homo g2).comp (rel_proj2 R)

    have H1 : g1r1 = final_homo gR := by
      apply final_homo_unique
      intro Fk
      subst g1r1 Fk
      ext z
      simp
      conv => lhs; rw [final_homo_unfold]; unfold mix_coalg; simp; rw [unfold_fold]
      have H1 := congrFun (congrArg Hom.f H1) z; simp at H1
      rw [H1]
      rw [OFunctor.map_comp]
      rcases (gR.f z) <;> simp [OFunctor.map]
    have H2 : g2r2 = final_homo gR := by
      apply final_homo_unique
      intro Fk
      subst g2r2 Fk
      ext z
      simp
      conv => lhs; rw [final_homo_unfold]; unfold mix_coalg; simp; rw [unfold_fold]
      have H2 := congrFun (congrArg Hom.f H2) z; simp at H2
      rw [H2]
      rw [OFunctor.map_comp]
      rcases (gR.f z) <;> simp [OFunctor.map]

    intro xy HR
    let p : Subtype R := ⟨ xy, HR ⟩
    change g1r1 p = g2r2 p
    rw [H1, H2]

end bisim

section TraceSemantics

/-- `Step p a q`: the process `p` may take a step labelled `a` to the process `q`. -/
def Step (p : Proc Value Label) (a : Label) (q : Proc Value Label) : Prop :=
  ∃ s , unfold p = Sum.inr s ∧ (a, Later.next q) ∈ s

/-- Nondeterministic trace semantics: `Runs p labs q` means that `q` is a possible
endpoint of a run of `p` with labels `labs`. -/
def Runs : Proc Value Label → List Label → Proc Value Label → Prop
  | p, [], q => q = p
  | p, a :: rest, q => ∃ r, Step p a r ∧ Runs r rest q

/-- The set of all endpoints of runs of `p` with labels `labs`. -/
def traces (p : Proc Value Label) (labs : List Label) : Proc Value Label → Prop :=
  fun q => Runs p labs q

end TraceSemantics

section WeakestPre

noncomputable def stop (v : Value) : Proc Value Label :=
  fold (Sum.inl v)

noncomputable abbrev one_succ (a : Label) (p : Proc Value Label) :=
  Hyperspace.singleton (a, Later.next p)

noncomputable def act (a : Label) (p : Proc Value Label) : Proc Value Label :=
  fold (Sum.inr (one_succ a p))

noncomputable def choose (a : Label) (p q : Proc Value Label) : Proc Value Label :=
  fold (Sum.inr (one_succ a p ∪ one_succ a q))

noncomputable def branch (a b : Label) (p q : Proc Value Label) : Proc Value Label :=
  fold (Sum.inr (one_succ a p ∪ one_succ b q))

/-- `act` is contractive: the recursive occurrence is guarded by `Later`. -/
instance act_contractive (a : Label) :
    Contractive (act (Value := Value) a) where
  distLater_dist := by
    intro n p q H
    apply fold.ne.ne
    apply dist_inr
    apply Hyperspace.singleton_ne.ne
    constructor
    · exact Dist.rfl
    · exact NextContractive.distLater_dist H

/-- A process that loops forever, repeatedly performing action `a`. -/
noncomputable def loop (a : Label) : Proc Value Label :=
  fixpoint (act a)

theorem loop_unfold (a : Label) :
    loop (Value := Value) a = act a (loop a) := by
  unfold loop
  exact fixpoint_unfold (f := (act a).toContractiveHom)

/-- Wait `k` steps (performing `a` each time), then terminate with `v`. -/
noncomputable def wait (a : Label) : Nat → Value → Proc Value Label
  | 0, v => stop v
  | k + 1, v => act a (wait a k v)

/-! ## Weakest precondition -/

variable {GF : BundledGFunctors}
local bi (IProp GF)

/- TODO:: record the transition labels prefix and test it after transition -/

/-- The guarded functional defining the weakest precondition.  A value satisfies the
postcondition, and every possible step must satisfy the precondition of its target. -/
noncomputable def wpa_pre (P : Value → IProp GF) (wp : Proc Value Label → IProp GF)
    (p : Proc Value Label) : IProp GF :=
  match unfold p with
  | .inl v => P v
  | .inr s => iprop(∀ (a : Label) (q : Later (Proc Value Label)),
      ⌜(a, q) ∈ s⌝ -∗ ▷ wp q.car)

/-- `wp_F P` is contractive because the recursive call is under `▷`. -/
instance wpa_pre_contractive (P : Value → IProp GF) :
    Contractive (wpa_pre (Label := Label) P) where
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
noncomputable def wpa (p : Proc Value Label) (P : Value → IProp GF) : IProp GF :=
  fixpoint (wpa_pre P) p

/-- The weakest precondition specialized to a pure postcondition. -/
noncomputable abbrev wpaPure (p : Proc Value Label) (P : Value → Prop) : IProp GF :=
  wpa p (fun v => iprop(⌜P v⌝))

theorem wpa_unfold (p : Proc Value Label) (P : Value → IProp GF) :
    wpa p P = wpa_pre P (fun q => wpa q P) p := by
  unfold wpa
  exact congrArg (fun f => f p) (fixpoint_unfold (f := (wpa_pre P).toContractiveHom))

/-- A value satisfies its postcondition immediately. -/
theorem wpa_stop (v : Value) (P : Value → IProp GF) :
    wpa (stop (Label := Label) v) P = P v := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [show unfold (stop v) = Sum.inl v from unfold_fold (Sum.inl v)]

/-- The unfolding of the weakest precondition of a prefixed process. -/
theorem wpa_act (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (act a p) P =
      iprop(∀ (b : Label) (q : Later (Proc Value Label)),
        ⌜(b, q) ∈ Hyperspace.singleton (a, Later.next p)⌝ -∗ ▷ wpa q.car P) := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [show unfold (act a p) = Sum.inr (Hyperspace.singleton (a, Later.next p)) from unfold_fold (Sum.inr _)]

/-- The universal precondition of a process whose unfolding is `Sum.inr s`. -/
theorem wpa_fold_inr (s : Hyperspace (Label × Later (Proc Value Label)))
    (P : Value → IProp GF) :
    wpa (fold (Sum.inr s)) P =
      iprop(∀ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ -∗ ▷ wpa q.car P) := by
  rw [wpa_unfold]
  unfold wpa_pre
  rw [unfold_fold (Sum.inr s)]

/-- Eliminating the weakest precondition of `act a p`. -/
theorem wpa_act_elim (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpa (act a p) P ⊢ ▷ wpa p P := by
  rw [wpa_act]
  iintro H
  have hmem : (a, Later.next p) ∈ Hyperspace.singleton (a, Later.next p) :=
    Hyperspace.mem_singleton _ _ |>.mpr rfl
  ispecialize H $$ %a %(Later.next p) %hmem
  iexact H

/-- Introducing the weakest precondition of `act a p`. -/
theorem wpa_act_intro (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpa p P ⊢
      wpa (act a p) P := by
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
    {P : Value → IProp GF} (h : Step p a q) :
    wpa p P ⊢ ▷ wpa q P := by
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
    ⊢ wpa (loop a) P := by
  iapply loeb_weak
  iintro HLöb
  conv => rhs; rw [loop_unfold]
  iapply wpa_act_intro
  iexact HLöb
  itrivial

theorem wpa_wait_zero (a : Label) (v : Value) (P : Value → IProp GF) :
    wpa (wait a 0 v) P = P v := wpa_stop v P

/-- Waiting finitely many steps preserves a pure postcondition. -/
theorem wpa_wait_of (a : Label) (k : Nat) (v : Value) (P : Value → Prop) (h : P v) :
    ⊢ wpa (wait a k v) (fun v => iprop(⌜P v⌝)) := by
  induction k with
  | zero =>
    rw [wpa_wait_zero]
    exact pure_intro h
  | succ k IH =>
    change ⊢ wpa (act a (wait a k v)) (fun v => iprop(⌜P v⌝))
    iapply wpa_act_intro
    iapply later_intro
    exact IH

/-! ## Existential weakest precondition -/

/-- The guarded functional defining the existential weakest precondition: either the
process is already a value satisfying `P`, or there is a step to a target satisfying the
recursive precondition. -/
noncomputable def wpe_pre (P : Value → IProp GF) (wpe : Proc Value Label → IProp GF)
    (p : Proc Value Label) : IProp GF :=
  match unfold p with
  | .inl v => P v
  | .inr s => iprop(∃ (a : Label) (q : Later (Proc Value Label)),
      ⌜(a, q) ∈ s⌝ ∗ ▷ wpe q.car)

/-- `wpe_pre P` is contractive because the recursive call is under `▷`. -/
instance wpe_pre_contractive (P : Value → IProp GF) :
    Contractive (wpe_pre (Label := Label) P) where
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
noncomputable def wpe (p : Proc Value Label) (P : Value → IProp GF) : IProp GF :=
  fixpoint (wpe_pre P) p

/-- The existential weakest precondition specialized to a pure postcondition. -/
noncomputable abbrev wpePure (p : Proc Value Label) (P : Value → Prop) : IProp GF :=
  wpe p (fun v => iprop(⌜P v⌝))

theorem wpe_unfold (p : Proc Value Label) (P : Value → IProp GF) :
    wpe p P = wpe_pre P (fun q => wpe q P) p := by
  unfold wpe
  exact congrArg (fun f => f p) (fixpoint_unfold (f := (wpe_pre P).toContractiveHom))

/-- A value satisfies its existential postcondition immediately. -/
theorem wpe_stop (v : Value) (P : Value → IProp GF) :
    wpe (stop (Label := Label) v) P = P v := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [show unfold (stop v) = Sum.inl v from unfold_fold (Sum.inl v)]

/-- The unfolding of the existential precondition of a prefixed process. -/
theorem wpe_act (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    wpe (act a p) P =
      iprop(∃ (b : Label) (q : Later (Proc Value Label)),
        ⌜(b, q) ∈ Hyperspace.singleton (a, Later.next p)⌝ ∗
          ▷ wpe q.car P) := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [show unfold (act a p) = Sum.inr (Hyperspace.singleton (a, Later.next p)) from unfold_fold (Sum.inr _)]

/-- The existential precondition of a process whose unfolding is `Sum.inr s`. -/
theorem wpe_fold_inr (s : Hyperspace (Label × Later (Proc Value Label))) (P : Value → IProp GF) :
    wpe (fold (Sum.inr s)) P =
      iprop(∃ (a : Label) (q : Later (Proc Value Label)),
        ⌜(a, q) ∈ s⌝ ∗ ▷ wpe q.car P) := by
  rw [wpe_unfold]
  unfold wpe_pre
  rw [unfold_fold (Sum.inr s)]

/-- Introducing the existential precondition of `act a p`. -/
theorem wpe_act_intro (a : Label) (p : Proc Value Label) (P : Value → IProp GF) :
    ▷ wpe p P ⊢ wpe (act a p) P := by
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
    wpe (act a p) P ⊢ ▷ wpe p P := by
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
    {P : Value → IProp GF} (h : Step p a q) :
    ▷ wpe q P ⊢ wpe p P := by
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
    wpe (wait a 0 v) P = P v := wpe_stop v P

/-- Waiting finitely many steps preserves a pure existential postcondition. -/
theorem wpe_wait_of (a : Label) (k : Nat) (v : Value) (P : Value → Prop) (h : P v) :
    ⊢ wpe 
      (wait a k v) (fun v => iprop(⌜P v⌝)) := by
  induction k with
  | zero =>
    rw [wpe_wait_zero]
    exact pure_intro h
  | succ k IH =>
    change ⊢ wpe 
      (act a (wait a k v)) (fun v => iprop(⌜P v⌝))
    iapply wpe_act_intro
    iapply later_intro
    exact IH

/-! ## Nondeterministic choice -/

/-- Safety of a binary branch requires safety of both branches. -/
theorem wpa_branch_intro (a : Label) (p q : Proc Value Label) (P : Value → IProp GF) :
    (▷ wpa p P) ∗ (▷ wpa q P) ⊢ wpa (choose a p q) P := by
  unfold choose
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
    wpa (choose a p q) P ⊢ ▷ wpa p P := by
  unfold choose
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
    wpa (choose a p q) P ⊢ ▷ wpa q P := by
  unfold choose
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
    ▷ wpe p P ⊢ wpe (choose a p q) P := by
  unfold choose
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
    ▷ wpe q P ⊢ wpe (choose a p q) P := by
  unfold choose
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
    wpe (choose a p q) P ⊢ (▷ wpe p P) ∨ (▷ wpe q P) := by
  unfold choose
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

end Iris.Examples.FirstOrderProcesses
