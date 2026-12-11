/- Domain equation for higher-order non-deterministic processes. -/
module

public import Iris.Algebra.COFESolver
public import Iris.Algebra.Hyperspace
public import Iris.Instances.IProp

@[expose] public section

open Iris BI OFE COFE

namespace Iris.Examples.HigherOrderProcesses

variable (Value Label : Type) [COFE Value] [COFE Label] [Inhabited Label]

/-- The functor `X ↦ Value ⊕ ▸X ⊕ [X → X] ⊕ D(▸X)`. -/
abbrev ProcF : OFunctorPre :=
  SumOF (constOF Value) <|
  SumOF (LaterOF IdOF)  <|
  SumOF (LaterOF (HomOF IdOF IdOF))  <|
    (HyperspaceOF (ProdOF (constOF Label) (LaterOF IdOF)))

instance : Inhabited (ProcF Value Label (ULift Unit) (ULift Unit)) where
  default := Sum.inr <| Sum.inr <| Sum.inr <|
              Hyperspace.singleton <| ⟨ Inhabited.default, Later.next (ULift.up ()) ⟩

noncomputable instance : OFunctorContractive (ProcF Value Label) := inferInstance

abbrev Proc := OFunctor.Fix (ProcF Value Label)

abbrev Proc1 := let D := Proc Value Label;
  Value ⊕ Later D ⊕ Later (D -n> D) ⊕ Hyperspace (Label × Later D)

noncomputable def fold : Proc1 Value Label -n> Proc Value Label :=
  OFunctor.Fix.fold (F := ProcF _ _)

noncomputable def unfold : Proc Value Label -n> Proc1 Value Label :=
  OFunctor.Fix.unfold (F := ProcF _ _)

theorem fold_unfold (x : Proc Value Label) : fold _ _ (unfold _ _ x) = x :=
  OFunctor.Fix.fold_unfold (F := ProcF _ _) x

theorem unfold_fold (x : Proc1 Value Label) : unfold _ _ (fold _ _ x) = x :=
  OFunctor.Fix.unfold_fold (F := ProcF _ _) x

/-- Build an element of a nested sum type by trying `Sum.inl`/`Sum.inr` and
finally using an assumption from the context. -/
syntax "solve_sum" : tactic
macro_rules
  | `(tactic| solve_sum) =>
    `(tactic|
      (first
       | assumption
       | (apply Sum.inl; solve_sum)
       | (apply Sum.inr; solve_sum)))

macro "solve_ne_inj" : tactic =>
  `(tactic|
    (constructor
     case f =>
       intro
       apply (fold _ _).f
       solve_sum
     case ne =>
       constructor
       intros
       apply (fold _ _).ne.ne
       repeat (first | apply dist_inl | apply dist_inr | assumption)))

noncomputable def Proc.Ret : Value -n> Proc Value Label := by solve_ne_inj
noncomputable def Proc.Tau : Later (Proc Value Label) -n> Proc Value Label := by solve_ne_inj
noncomputable def Proc.Fun : Later (Proc Value Label -n> Proc Value Label) -n> Proc Value Label := by solve_ne_inj
noncomputable def Proc.Choice : Hyperspace (Label × Later (Proc Value Label))-n> Proc Value Label := by solve_ne_inj

noncomputable abbrev Proc.Act (a : Label) (p : Later (Proc Value Label)) : Proc Value Label := Proc.Choice _ _ (Hyperspace.singleton (a, p))

noncomputable instance Proc.Act.ne : NonExpansive₂ (Proc.Act Value Label) where
  ne n a a' Ha p p' Hp := by
    unfold Proc.Act
    apply (Proc.Choice _ _).ne.ne
    apply Hyperspace.singleton_ne.ne
    apply Prod.mk_ne.ne <;> assumption


section InitialFinal

variable (X : Type) [COFE X] [Inhabited X]

/-- mix [f,g] once into the bialgebra homomorphism [h = f ∘ F(k,h) ∘ unfold] and [k = fold ∘ F(h,k) ∘ g] -/
noncomputable abbrev mix_bialg (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X) :
  (Proc Value Label -n> X) × (X -n> Proc Value Label) -> (Proc Value Label -n> X) × (X -n> Proc Value Label)
  := fun (h, k) =>
  let Fkh := OFunctor.map (F := ProcF _ _) k h;
  let Fhk := OFunctor.map (F := ProcF _ _) h k;
  let h' := f.comp <| Fkh.comp <| unfold _ _;
  let k' := (fold _ _).comp <| Fhk.comp <| g;
  (h', k')

instance (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X) :
  Contractive (mix_bialg _ _ _ f g) where
  distLater_dist H :=
    let H1 x := f.ne.ne <|
        OFunctorContractive.map_distLater (F := ProcF _ _)
          (fun m hm => (H m hm).2) (fun m hm => (H m hm).1) (unfold _ _ x);
    let H2 x := (fold _ _).ne.ne <|
        OFunctorContractive.map_distLater (F := ProcF _ _)
          (fun m hm => (H m hm).1) (fun m hm => (H m hm).2) (g x);
    ⟨H1 , H2⟩


/-- The unique bialgebra homomorphism for [f,g]: fix (mix f g) -/
noncomputable abbrev bialg_homo (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X) :
  (Proc Value Label -n> X) × (X -n> Proc Value Label)
  := fixpoint (mix_bialg _ _ _ f g)

/-- [h = f ∘ F(k,h) ∘ unfold] and [k = fold ∘ F(h,k) ∘ g] -/
theorem bialg_homo_unfold (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X) :
  have (h, k) := bialg_homo  _ _ _ f g;
  have Fkh := OFunctor.map (F := ProcF _ _) k h;
  have Fhk := OFunctor.map (F := ProcF _ _) h k;
  h = (f.comp <| Fkh.comp <| unfold _ _) ∧ k = ((fold _ _).comp <| Fhk.comp <| g) := by
    cases H : bialg_homo _ _ _ f g with
    | mk h k =>
      simp
      have Hfix : (h, k) = mix_bialg _ _ _ f g (h, k) := by
        rw [← H]
        exact fixpoint_unfold (f:= (mix_bialg _ _ _ f g).toContractiveHom)
      injection Hfix with Hh Hk
      exact ⟨Hh, Hk⟩

/-- The two commuting squares [h ∘ fold = f ∘ F(k,h)] and [unfold ∘ k = F(h,k) ∘ g] -/
theorem bialg_homo_squares (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X) :
  have (h, k) := bialg_homo _ _ _ f g;
  have Fkh := OFunctor.map (F := ProcF Value Label) k h;
  have Fhk := OFunctor.map (F := ProcF Value Label) h k;
  h.comp (fold _ _) = f.comp Fkh ∧ (unfold _ _).comp k = Fhk.comp g := by
    cases H : bialg_homo _ _ _ f g with
    | mk h k =>
      simp
      have E := bialg_homo_unfold _ _ _ f g
      rw [H] at E
      simp only at E
      obtain ⟨Hh, Hk⟩ := E
      constructor
      · ext x
        conv => lhs; rw [Hh]
        simp
        rw [unfold_fold]
      · ext x
        conv => lhs; rw [Hk]
        simp
        rw [unfold_fold]

theorem bialg_homo_unique (f : ProcF Value Label X X -n> X) (g : X -n> ProcF Value Label X X)
  (h : Proc Value Label -n> X) (k : X -n> Proc Value Label)
  (Hh : have Fkh := (OFunctor.map (F := ProcF _ _) k h); h.comp (fold _ _) = f.comp Fkh)
  (Hk : have Fkh := (OFunctor.map (F := ProcF _ _) h k); (unfold _ _).comp k = Fkh.comp g) :
  (h, k) = bialg_homo _ _ _ f g := by
    simp at Hh Hk
    apply fixpoint_unique (f := (mix_bialg _ _ _ f g).toContractiveHom)
    apply equiv_prod_ext
    · change h = f.comp ((OFunctor.map k h).comp (unfold _ _))
      ext x
      conv => lhs; rw [← fold_unfold _ _ x]
      simp
      apply congrFun (congrArg Hom.f Hh)
    · change k = (fold _ _).comp ((OFunctor.map h k).comp g)
      ext x
      rw [← fold_unfold _ _ (k x)]
      simp
      have Hkx := congrFun (congrArg Hom.f Hk) x
      simp at Hkx
      rw [Hkx]


end InitialFinal

section TraceSemantics

/- TODO: operational semantics of [Proc]

  Silent step: later(next g) → g
  Visible step: p → (a,q)

  Note that because of the way that function application is defined,
  it is possible for a process to take more than one Tau steps before taking a Label step.
-/

end TraceSemantics

section WeakestPre
end WeakestPre

section WpExample
end WpExample

/- Dealing with the problem caused by [▸D → D] -/
section WeakBisim
end WeakBisim

end Iris.Examples.HigherOrderProcesses
