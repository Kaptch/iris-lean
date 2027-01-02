/- Domain equation for processes with labeled steps and deadlock. -/
module

public import Iris.Examples.FirstOrderProcesses

@[expose] public section

namespace Iris.Examples.LabeledProcesses

open BI OFE COFE

abbrev ProcF (Label : Type) [COFE Label] : OFunctorPre :=
  OptionOF (HyperspaceOF (ProdOF (constOF Label) (LaterOF IdOF)))

abbrev ProcF' (Label : Type) [COFE Label] : OFunctorPre :=
  OptionOF (HyperspaceOF (ProdOF (constOF Label) IdOF))

abbrev Proc (Label : Type) [COFE Label] := OFunctor.Fix (ProcF Label)

abbrev Proc1 (Label : Type) [COFE Label] := Hyperspace.WithEmpty (Label × Later (Proc Label))

variable {Label : Type} [COFE Label]

noncomputable def fold : Proc1 Label -n> Proc Label :=
  OFunctor.Fix.fold (F := ProcF Label)

noncomputable def unfold : Proc Label -n> Proc1 Label :=
  OFunctor.Fix.unfold (F := ProcF Label)

@[simp] theorem fold_unfold (x : Proc Label) : fold (unfold x) = x :=
  OFunctor.Fix.fold_unfold (F := ProcF Label) x

@[simp] theorem unfold_fold (x : Proc1 Label) : unfold (fold x) = x :=
  OFunctor.Fix.unfold_fold (F := ProcF Label) x

section Coalgebra

variable {X : Type} [COFE X]
variable (g : X -n> ProcF Label X X) (k : X -n> Proc Label)

noncomputable abbrev mix_coalg : X -n> Proc Label :=
  fold.comp <| (OFunctor.map (F := ProcF _) k k).comp <| g

instance : Contractive (mix_coalg g) where
  distLater_dist H x := fold.ne.ne (OFunctorContractive.map_distLater (F := ProcF _) H H (g x))

/-- The unique coalgebra homomorphism (X, g) → (D, unfold) -/
noncomputable abbrev final_homo : X -n> Proc Label :=
  fixpoint (mix_coalg g)

/-- [k = mix g k = fold ∘ Fk ∘ g] -/
theorem final_homo_unfold : have k := final_homo g;
  k = mix_coalg g k := fixpoint_unfold (mix_coalg g).toContractiveHom

/-- commuting square of the final homomorphism. unfold ∘ k = Fk ∘ g -/
theorem final_homo_square :
  have k := final_homo g;
  have Fk := OFunctor.map (F := ProcF _) k k;
  unfold.comp k = Fk.comp g := by
    intro k Fk
    ext x
    have H : k = fold.comp (Fk.comp g) := by apply final_homo_unfold
    rw [H]
    simp

/-- [fixpoint (mix g)] is the unique homomorphism [g → unfold] -/
theorem final_homo_unique (H : have Fk := OFunctor.map (F := ProcF _) k k; unfold.comp k = Fk.comp g) :
  k = final_homo g := by
    apply fixpoint_unique (f := (mix_coalg g).toContractiveHom)
    ext x
    simp
    have Hx : (unfold.comp k) x = ((OFunctor.map (F := ProcF _) k k).comp g) x := by rw [H]
    simp at Hx
    rw [← fold_unfold (k x), Hx]

private theorem final_homo_uniqueI' [Sbi PROP] :
  k ≡ mix_coalg g k ⊢@{PROP} k ≡ final_homo g := by
    iloeb as IH
    iintro #H
    irewrite [H]
    { exact (internalEq.ne_l _) }
    conv => rhs; rw [final_homo_unfold g]
    iapply f_equivI_contractive (mix_coalg g)
    inext
    iapply IH $$ H

/-- A map into the final coalgebra that commutes internally agrees with the final homomorphism. -/
theorem final_homo_uniqueI [Sbi PROP] :
  unfold.comp k ≡ (OFunctor.map (F := ProcF _) k k).comp g ⊢@{PROP} k ≡ final_homo g := by
  iintro #Hsquare
  iapply final_homo_uniqueI'
  iunfold mix_coalg
  irewrite [← Hsquare]
  { exact (internalEq.ne_r _).comp (Hom.comp_ne _) }
  ipureintro
  symm
  ext x
  apply fold_unfold

/-- Put the successor of each labeled transition under one guard. -/
noncomputable def proc_later_embed (g' : X -n> ProcF' Label X X) :
    X -n> ProcF Label X X :=
  (optionMap (Hyperspace.map (Prod.mapO Hom.id ⟨Later.next, inferInstance⟩))).comp g'

end Coalgebra

section Bisimulation

variable {X Y : Type} [COFE X] [COFE Y] [Sbi PROP]
variable (g1 : X -n> ProcF Label X X) (g2 : Y -n> ProcF Label Y Y)

/-- A common transition coalgebra whose projections are coalgebra morphisms. -/
noncomputable def coalgebraic_bisimulation {R} [COFE R] (p1 : R -n> X) (p2 : R -n> Y)
  (gR : R -n> ProcF Label R R) : PROP := iprop(
    g1.comp p1 ≡ (OFunctor.map (F := ProcF _) p1 p1).comp gR
    ∗ g2.comp p2 ≡ (OFunctor.map (F := ProcF _) p2 p2).comp gR)

/-- "Take the coalgebra homomorphism first then do final semantics".
  Direct take the final semantics. -/
theorem final_comp_coalg_homo (p : X -n> Y) :
    g2.comp p ≡ (OFunctor.map (F := ProcF _) p p).comp g1
      ⊢@{PROP} (final_homo g2).comp p ≡ final_homo g1 := by
  let k := final_homo g2
  let Fk := OFunctor.map (F := ProcF Label) k k
  let Fp := OFunctor.map (F := ProcF Label) p p
  have map_comp : OFunctor.map (F := ProcF _) (k.comp p) (k.comp p) = Fk.comp Fp :=
    OFunctor.map_comp_eq (F := ProcF _) Hom.id Hom.id p k
  iintro Hp
  iapply final_homo_uniqueI
  iapply ofeMorO_equivI_mpr
  iintro %x
  isimp
  iapply internalEq.trans (b := Fk (g2 (p x)))
  isplit
  · ihave Hsquare := internalEq.of_equiv (final_homo_square g2) $$ [$]
    ihave Hsquare := ofeMorO_equivI_mp $$ Hsquare %(p x)
    isimp at Hsquare
    iexact Hsquare
  · ihave Hr := ofeMorO_equivI_mp $$ Hp %x
    ieval (rewrite [map_comp])
    ihave Hr := (internalEq.of_internalEquiv_ne Fk) $$ Hr
    subst Fk Fp k; isimp at Hr; isimp; iexact Hr

-- co-algebraic bisimulation implies final semantics equality
theorem coalgebraic_bisimulation_final_equal {R} [COFE R] (p1 : R -n> X) (p2 : R -n> Y)
  (gR : R -n> ProcF Label R R) :
  coalgebraic_bisimulation g1 g2 p1 p2 gR
  ⊢@{PROP} ∀ r : R, final_homo g1 (p1 r) ≡ final_homo g2 (p2 r) := by
    unfold coalgebraic_bisimulation
    change _ ⊢ ∀ r, ((final_homo g1).comp p1) r ≡ ((final_homo g2).comp p2) r
    iintro ⟨Hsquare1, Hsquare2⟩
    iapply ofeMorO_equivI_mp
    ihave Heq1 := (final_comp_coalg_homo gR g1 p1) $$ Hsquare1
    ihave Heq2 := (final_comp_coalg_homo gR g2 p2) $$ Hsquare2
    iapply internalEq.trans
    isplit
    · iexact Heq1
    · iapply internalEq.symm $$ Heq2

end Bisimulation

section LabeledBisimilarity

variable {X Y : Type} [COFE X] [COFE Y] [Sbi PROP]
variable (g1 : X -n> ProcF Label X X) (g2 : Y -n> ProcF Label Y Y)

namespace bisimilar

/-- Each outgoing transition in `s` has a matching transition in `t` with the same label. -/
def matchSteps (R : X → Y → PROP) (s : Hyperspace (Label × Later X))
    (t : Hyperspace (Label × Later Y)) : PROP :=
  iprop(∀ a u, (a, u) ∈ s → ∃ v, (a, v) ∈ t ∧ ▷ R u.car v.car)

instance matchSteps_absorbing (R : X → Y → PROP) (s : Hyperspace (Label × Later X))
    (t : Hyperspace (Label × Later Y)) [∀ u v, Absorbing (R u v)] :
    Absorbing (matchSteps R s t) := by
  unfold matchSteps
  infer_instance

/-- Deadlock must match deadlock, and nonempty heads must match in both directions. -/
def step (R : X → Y → PROP) (s : ProcF Label X X) (t : ProcF Label Y Y) : PROP :=
  match s, t with
  | none, none => iprop(True)
  | some s, some t => iprop(matchSteps R s t ∧ matchSteps (flip R) t s)
  | _, _ => iprop(False)

private theorem matches_dist {R S : X → Y → PROP} {s s' : Hyperspace (Label × Later X)}
    {t t' : Hyperspace (Label × Later Y)} (hs : s ≡{n}≡ s') (ht : t ≡{n}≡ t')
    (h : ∀ u v, iprop(▷ R u v) ≡{n}≡ iprop(▷ S u v)) :
    matchSteps R s t ≡{n}≡ matchSteps S s' t' :=
  forall_ne fun _ => forall_ne fun u =>
    imp_ne.ne (Hyperspace.internalMem'_ne2.ne .rfl hs)
      (exists_ne fun v => and_ne.ne (Hyperspace.internalMem'_ne2.ne .rfl ht) (h u.car v.car))

theorem step_dist {R S : X → Y → PROP}
    {s s' : ProcF Label X X} {t t' : ProcF Label Y Y}
    (hs : s ≡{n}≡ s') (ht : t ≡{n}≡ t')
    (h : ∀ u v, iprop(▷ R u v) ≡{n}≡ iprop(▷ S u v)) :
    step R s t ≡{n}≡ step S s' t' := by
  cases s <;> cases s' <;> cases t <;> cases t' <;> first
    | exact .rfl
    | exact (not_some_dist_none hs).elim
    | exact (not_none_dist_some hs).elim
    | exact (not_some_dist_none ht).elim
    | exact (not_none_dist_some ht).elim
    | exact and_ne.ne (matches_dist (some_dist_some.mp hs) (some_dist_some.mp ht) h)
        (matches_dist (some_dist_some.mp ht) (some_dist_some.mp hs) (fun v u => h u v))

instance step_plain (R : X → Y → PROP) (s : ProcF Label X X) (t : ProcF Label Y Y)
    [∀ x y, Plain (R x y)] : Plain (step R s t) := by
  cases s <;> cases t <;> simp only [step, matchSteps, flip, Hyperspace.internalMem'] <;> infer_instance

instance step_absorbing (R : X → Y → PROP) (s : ProcF Label X X) (t : ProcF Label Y Y)
    [∀ x y, Absorbing (R x y)] : Absorbing (step R s t) := by
  cases s <;> cases t <;> simp only [step, matchSteps, flip] <;> infer_instance

def pre (R : X -n> Y -n> PROP) : X -n> Y -n> PROP where
  f x := {
    f y := step (fun u v => R u v) (g1 x) (g2 y)
    ne.ne _ _ _ h := step_dist .rfl (g2.ne.ne h) fun _ _ => .rfl
  }
  ne.ne _ _ _ h _ := step_dist (g1.ne.ne h) .rfl fun _ _ => .rfl

instance [BILaterContractive PROP] : Contractive (pre g1 g2 (PROP := PROP)) where
  distLater_dist h _ _ :=
    step_dist .rfl .rfl fun u v => Contractive.distLater_dist fun m hm => h m hm u v

private theorem matches_mono {R S : X → Y → PROP}
    (s : Hyperspace (Label × Later X)) (t : Hyperspace (Label × Later Y)) :
    ▷ (∀ u v, R u v -∗ S u v) ⊢ matchSteps R s t -∗ matchSteps S s t := by
  isimp [matchSteps]
  iintro Himp Hmatch %a %u #Hu
  icases Hmatch $$ %a %u Hu with ⟨%v, ⟨Hv, Hr⟩⟩
  iexists v
  isplit
  · iexact Hv
  · inext
    iapply Himp $$ Hr

private theorem step_mono {R S : X → Y → PROP}
    (s : ProcF Label X X) (t : ProcF Label Y Y) :
    ▷ (∀ u v, R u v -∗ S u v) ⊢ step R s t -∗ step S s t := by
  cases s <;> cases t <;> simp only [step]
  all_goals try exact BI.wand_intro BI.sep_elim_right
  iintro Himp Hmatch
  isplit
  · icases Hmatch with ⟨Hl, -⟩
    iapply matches_mono $$ Himp Hl
  · icases Hmatch with ⟨-, Hr⟩
    iapply matches_mono $$ [Himp] Hr
    inext
    iintro %v %u H
    isimp [flip] at H
    isimp [flip]
    iapply Himp $$ %u %v H

end bisimilar

variable [BILaterContractive PROP]

/-- Internal bisimilarity is the guarded fixed point of mutual transition matching. -/
def bisimilar : X -n> Y -n> PROP := fixpoint (bisimilar.pre g1 g2)

private theorem bisimilar_plain_absorbing (x : X) (y : Y) :
    Plain (bisimilar g1 g2 x y : PROP) ∧ Absorbing (bisimilar g1 g2 x y : PROP) := by
  apply FirstOrderProcesses.fixpoint_relation_plain_absorbing (bisimilar.pre g1 g2)
  intro R hPlain hAbsorbing x y
  letI := hPlain
  letI := hAbsorbing
  exact ⟨inferInstanceAs (Plain (bisimilar.step (fun u v => R u v) (g1 x) (g2 y))),
    inferInstanceAs (Absorbing (bisimilar.step (fun u v => R u v) (g1 x) (g2 y)))⟩

instance bisimilar_plain (x : X) (y : Y) : Plain (bisimilar g1 g2 x y : PROP) :=
  (bisimilar_plain_absorbing g1 g2 x y).1

instance bisimilar_absorbing (x : X) (y : Y) : Absorbing (bisimilar g1 g2 x y : PROP) :=
  (bisimilar_plain_absorbing g1 g2 x y).2

instance bisimilar_persistent (x : X) (y : Y) : Persistent (bisimilar g1 g2 x y : PROP) :=
  plain_persistent

theorem bisimilar_unfold (x : X) (y : Y) :
    bisimilar g1 g2 x y ⊣⊢@{PROP}
      bisimilar.step (fun u v => bisimilar g1 g2 u v) (g1 x) (g2 y) := by
  rw [← BI.equiv_iff]
  have h := fixpoint_unfold (bisimilar.pre g1 g2 (PROP := PROP)).toContractiveHom
  exact congrArg (fun R => R x y) h

/-- A relation is a bisimulation if each related pair satisfies the one-step clauses. -/
def IsBisimulation (R : X -n> Y -n> PROP) : PROP :=
  iprop(∀ x y, R x y -∗ bisimilar.step (fun u v => R u v) (g1 x) (g2 y))

instance isBisimulation_plain (R : X -n> Y -n> PROP)
    [∀ x y, Plain (R x y)] [∀ x y, Absorbing (R x y)] :
    Plain (IsBisimulation g1 g2 R) := by
  unfold IsBisimulation
  infer_instance

instance isBisimulation_absorbing (R : X -n> Y -n> PROP)
    [∀ x y, Absorbing (R x y)] : Absorbing (IsBisimulation g1 g2 R) := by
  unfold IsBisimulation
  infer_instance

theorem bisimulation_entails_bisimilar (R : X -n> Y -n> PROP)
    [∀ x y, Plain (R x y)] [∀ x y, Absorbing (R x y)] :
    IsBisimulation g1 g2 R ⊢ ∀ x y, R x y -∗ bisimilar g1 g2 x y := by
  iloeb as IH
  iintro #Hbi %x %y Hr
  iapply (bisimilar_unfold g1 g2 x y).mpr
  iapply bisimilar.step_mono (R := fun u v => R u v) $$ [] [Hr]
  · inext
    iapply IH $$ Hbi
  · isimp [IsBisimulation] at Hbi
    iapply Hbi $$ Hr

theorem bisimilar_is_bisimulation : ⊢@{PROP} IsBisimulation g1 g2 (bisimilar g1 g2) := by
  isimp [IsBisimulation]
  iintro %x %y Hr
  iapply (bisimilar_unfold g1 g2 x y).mp $$ Hr

omit [BILaterContractive PROP] in
private theorem matchSteps_map {Z : Type} [COFE Z] (f : X -n> Z) (g : Y -n> Z)
    (s : Hyperspace (Label × Later X)) (t : Hyperspace (Label × Later Y))
    (R : X → Y → PROP) [∀ u v, Absorbing (R u v)]
    (h : ∀ (u : Later X) (v : Later Y), ▷ R u.car v.car ⊣⊢ laterMap f u ≡ laterMap g v) :
    let F := Prod.mapO (Hom.id (α := Label)) (laterMap f)
    let G := Prod.mapO (Hom.id (α := Label)) (laterMap g)
    bisimilar.matchSteps R s t ⊣⊢
      ∀ z, z ∈ Hyperspace.map F s → ∃ w, w ∈ Hyperspace.map G t ∧ z ≡ w := by
  intro F G
  constructor
  · isimp [bisimilar.matchSteps]
    iintro Hmatch %z #Hz
    icases Hyperspace.mem_mapI $$ Hz with ⟨%⟨a, u⟩, #Hu, #Hzu⟩
    icases Hmatch $$ %a %u Hu with ⟨%v, ⟨Hv, Hr⟩⟩
    iexists G (a, v)
    isplit
    · iapply Hyperspace.map_memI $$ Hv
    · iapply internalEq.trans (b := F (a, u))
      isplit
      · iexact Hzu
      · iapply (prod_equivI _ _).mpr
        isplit
        · exact internalEq.refl
        · isimp [F, G, Prod.mapO]
          iapply (h u v).mp $$ Hr
  · isimp [bisimilar.matchSteps]
    iintro Hmatch %a %u #Hu
    ihave #Hfu := Hyperspace.map_memI (f := F) $$ Hu
    icases Hmatch $$ %(F (a, u)) Hfu with ⟨%w, ⟨#Hw, #Huw⟩⟩
    icases Hyperspace.mem_mapI $$ Hw with ⟨%⟨b, v⟩, #Hv, #Hwv⟩
    ihave #Heq : F (a, u) ≡ G (b, v) $$ []
    · iapply internalEq.trans (b := w)
      isplit
      · iexact Huw
      · iexact Hwv
    icases prod_equivI $$ Heq with ⟨#Hlabel, #Hstep⟩
    iexists v
    isplit
    · isimp [F, G, Prod.mapO] at Hlabel
      irewrite [Hlabel]
      · exact (NonExpansive₂.ne_left Hyperspace.internalMem' t).comp (prod_mk_ne_left v)
      · iexact Hv
    · isimp [F, G, Prod.mapO] at Hstep
      iapply (h u v).mpr $$ Hstep

omit [BILaterContractive PROP] in
private theorem final_equal_unfold (x : X) (y : Y) :
    final_homo g1 x ≡ final_homo g2 y ⊣⊢@{PROP}
      bisimilar.step (fun u v => iprop(final_homo g1 u ≡ final_homo g2 v)) (g1 x) (g2 y) := by
  have unfold_eq : final_homo g1 x ≡ final_homo g2 y ⊣⊢@{PROP}
      unfold (final_homo g1 x) ≡ unfold (final_homo g2 y) := by
    refine ⟨internalEq.of_internalEquiv_ne unfold, ?_⟩
    simpa only [fold_unfold] using
      (internalEq.of_internalEquiv_ne (PROP := PROP) fold
        (x := unfold (final_homo g1 x)) (y := unfold (final_homo g2 y)))
  refine unfold_eq.trans ?_
  let f := final_homo g1
  let g := final_homo g2
  let F := Prod.mapO (Hom.id (α := Label)) (laterMap f)
  let G := Prod.mapO (Hom.id (α := Label)) (laterMap g)
  have square1 : unfold (f x) = optionMap (Hyperspace.map F) (g1 x) :=
    congrArg (· x) (final_homo_square g1)
  have square2 : unfold (g y) = optionMap (Hyperspace.map G) (g2 y) :=
    congrArg (· y) (final_homo_square g2)
  change unfold (f x) ≡ unfold (g y) ⊣⊢ _
  rw [square1, square2]
  cases g1 x with
  | none =>
    cases g2 y with
    | none => exact option_none_equivI _
    | some t => exact option_none_some_equivI _
  | some s =>
    cases g2 y with
    | none => exact option_some_none_equivI _
    | some t =>
      refine (option_some_equivI _ _).trans ?_
      have hl := matchSteps_map f g s t (fun u v => (iprop(f u ≡ g v) : PROP)) fun u v =>
        (later_equivI (f u.car) (g v.car)).symm
      have hr := matchSteps_map g f t s (fun v u => (iprop(f u ≡ g v) : PROP)) fun v u =>
        ⟨(later_equivI_mpr (f u.car) (g v.car)).trans internalEq.symm,
          internalEq.symm.trans (later_equivI_mp (f u.car) (g v.car))⟩
      change Hyperspace.map F s ≡ Hyperspace.map G t ⊣⊢
        bisimilar.matchSteps (fun u v => iprop(f u ≡ g v)) s t ∧
        bisimilar.matchSteps (fun v u => iprop(f u ≡ g v)) t s
      constructor
      · iintro Heq
        isplit
        · iapply hl.mpr
          ihave ⟨Hl, -⟩ := Hyperspace.dist_iff_mem2I.mp $$ Heq
          iexact Hl
        · iapply hr.mpr
          ihave Hsym := internalEq.symm $$ Heq
          ihave ⟨Hr, -⟩ := Hyperspace.dist_iff_mem2I.mp $$ Hsym
          iexact Hr
      · iintro Hmatch
        iapply Hyperspace.dist_iff_mem2I.mpr
        isplit
        · icases Hmatch with ⟨Hl, -⟩
          iapply hl.mp $$ Hl
        · icases Hmatch with ⟨-, Hr⟩
          iintro %w #Hw
          icases hr.mp $$ Hr %w Hw with ⟨%z, Hz⟩
          iexists z
          isplit
          · icases Hz with ⟨$, -⟩
          · icases Hz with ⟨-, Heq⟩
            iapply internalEq.symm $$ Heq

theorem bisimilar_final_equal :
    ⊢@{PROP} ∀ x y, bisimilar g1 g2 x y -∗ final_homo g1 x ≡ final_homo g2 y := by
  iloeb as IH
  iintro %x %y Hr
  iapply (final_equal_unfold g1 g2 x y).mpr
  ihave Hstep := (bisimilar_unfold g1 g2 x y).mp $$ Hr
  iapply bisimilar.step_mono $$ IH Hstep

theorem final_equal_bisimilar :
    ⊢@{PROP} ∀ x y, final_homo g1 x ≡ final_homo g2 y -∗ bisimilar g1 g2 x y := by
  let f := final_homo g1
  let g := final_homo g2
  let R : X -n> Y -n> PROP :=
    ⟨fun x => ⟨fun y => iprop(f x ≡ g y), (internalEq.ne_r _).comp g.ne⟩,
      ⟨fun _ _ _ h _ => (internalEq.ne_l _).ne (f.ne.ne h)⟩⟩
  have hPlain (x : X) (y : Y) : Plain (R x y) := inferInstanceAs (Plain iprop(f x ≡ g y))
  have hAbsorbing (x : X) (y : Y) : Absorbing (R x y) :=
    inferInstanceAs (Absorbing iprop(f x ≡ g y))
  iapply bisimulation_entails_bisimilar g1 g2 R
  isimp [IsBisimulation]
  iintro %x %y Hr
  iapply (final_equal_unfold g1 g2 x y).mp $$ Hr

/-- The final semantics identifies exactly the internally bisimilar processes. -/
theorem final_fully_abstract (x : X) (y : Y) :
    bisimilar g1 g2 x y ⊣⊢@{PROP} final_homo g1 x ≡ final_homo g2 y := by
  constructor
  · iintro H
    iapply bisimilar_final_equal $$ H
  · iintro H
    iapply final_equal_bisimilar $$ H

end LabeledBisimilarity

end Iris.Examples.LabeledProcesses
