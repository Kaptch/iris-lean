/-
Copyright (c) 2026 Sergei Stepanenko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergei Stepanenko
-/
module

public import Iris.Algebra.OFE
public import Iris.Algebra.Agree
public import Iris.Algebra.CMRA
public import Iris.Algebra.Chain

/-!
# Hyperspace Camera

In this file we construct a (hyper)space of compact subspaces of a given X : UMet, show that it is complete, and provide CMRA for it.
Note that CMRA instance has nothing to do with nondeterminism. It's a sanity check that hyperspace can be used instead of agreement, while also being a complete ultrametric space.
As the intention is to use hyperspaces for domain equations, probably the CMRA instance should be (re)moved.
-/

@[expose] public section

-- TODO:
-- - Figure out and derive more algebraic properties of Powerset
-- - ?Leibniz? need to change Agree/provide an alternative for it
-- - See if it's enough to model nondeterminism
-- - Experiment with Vietoris spaces
-- - Does completion commute with Agree? or with agree via finsets?

-- Refs:
-- - 10.4230/LIPIcs.CONCUR.2020.28
-- - https://doi.org/10.1016/S0304-3975(96)00243-5
-- - https://arxiv.org/abs/0806.3209
-- - https://arxiv.org/abs/2509.00205
-- - https://arxiv.org/abs/2505.06571

namespace Iris

open OFE

/-- The hyperspace of a type: the completion of its agreement algebra. -/
abbrev Hyperspace (α : Type u) [OFE α] := Completion (Agree α)

namespace Hyperspace

variable {α : Type u} [OFE α]

/-! ## Singleton, union and membership -/

/-- The hyperspace element consisting of a single point. -/
def singleton (a : α) : Hyperspace α :=
  Completion.unit (toAgree a)

instance : Singleton α (Hyperspace α) := ⟨singleton⟩

instance singleton_ne : NonExpansive (singleton (α := α)) where
  ne := by
    rintro n a b h
    refine Completion.dist_mk.mpr fun m hm => ?_
    exact toAgree.ne.ne (h.le hm)

/-- Pointwise composition of representative chains. -/
def chainOp (x y : Chain (Agree α)) : Chain (Agree α) where
  chain n := x n • y n
  cauchy h := Agree.op_ne₂.ne (x.cauchy h) (y.cauchy h)

/-- Union of hyperspace elements, defined pointwise on representative chains. -/
def union (s t : Hyperspace α) : Hyperspace α :=
  Completion.lift₂ (fun x y => Completion.mk (chainOp x y)) (by
    intro a b c d hac hbd
    apply Completion.sound
    intro n
    exact Agree.op_ne₂.ne (hac n) (hbd n)) s t

instance : Union (Hyperspace α) := ⟨union⟩

@[simp]
theorem union_mk (x y : Chain (Agree α)) :
    union (Completion.mk x) (Completion.mk y) = Completion.mk (chainOp x y) :=
  rfl

@[simp]
theorem singleton_mk (a : α) :
    singleton a = Completion.mk (Chain.const (toAgree a)) :=
  rfl

/-- Step-indexed membership in a hyperspace element. -/
noncomputable def mem (a : α) (s : Hyperspace α) (n : Nat) : Prop :=
  Completion.lift (fun c : Chain (Agree α) => ∃ b ∈ c n, a ≡{n}≡ b) (by
    intro x y hxy
    apply propext
    constructor
    · rintro ⟨b, hb, hab⟩
      obtain ⟨b', hb', hbb'⟩ := Agree.exists_mem_of_dist (hxy n) hb
      exact ⟨b', hb', hab.trans hbb'⟩
    · rintro ⟨b', hb', hab'⟩
      obtain ⟨b, hb, hbb'⟩ := Agree.exists_mem_of_dist (hxy n).symm hb'
      exact ⟨b, hb, hab'.trans hbb'⟩) s

@[simp]
theorem mem_mk (a : α) (c : Chain (Agree α)) (n : Nat) :
    mem a (Completion.mk c) n ↔ ∃ b ∈ c n, a ≡{n}≡ b :=
  Iff.rfl

instance : Membership α (Hyperspace α) := ⟨fun s a => ∀ n, mem a s n⟩

theorem mem_def (a : α) (s : Hyperspace α) : a ∈ s ↔ ∀ n, mem a s n := Iff.rfl

/-! ## Basic lemmas -/

theorem union_comm (s t : Hyperspace α) : union s t = union t s := by
  induction s using Completion.ind with
  | mk x =>
    induction t using Completion.ind with
    | mk y =>
      apply Completion.sound
      intro n
      exact (Agree.op_comm (x := x n) (y := y n)).dist

theorem union_assoc (s t u : Hyperspace α) :
    union (union s t) u = union s (union t u) := by
  induction s using Completion.ind with
  | mk x =>
    induction t using Completion.ind with
    | mk y =>
      induction u using Completion.ind with
      | mk z =>
        apply Completion.sound
        intro n
        exact (Agree.op_assoc (x := x n) (y := y n) (z := z n)).symm.dist

theorem mem_singleton (a b : α) : a ∈ ({b} : Hyperspace α) ↔ a = b := by
  constructor
  · intro h
    apply OFE.eq_dist_2
    intro n
    obtain ⟨c, hc, hac⟩ := (mem_mk a _ n).mp (h n)
    simp only [Chain.const_apply, mem_toAgree] at hc
    rw [show c = b from hc] at hac
    exact hac
  · intro h n
    exact (mem_mk a _ n).mpr ⟨b, by simp, (show a = b from h).dist⟩

@[simp]
theorem mem_union_iff (a : α) (s t : Hyperspace α) (n : Nat) :
    mem a (s ∪ t) n ↔ mem a s n ∨ mem a t n := by
  induction s using Completion.ind with
  | mk x =>
    induction t using Completion.ind with
    | mk y =>
      simp only [Union.union, union_mk, mem_mk, chainOp]
      constructor
      · rintro ⟨b, hb, hab⟩
        rcases Agree.mem_op.mp hb with hb | hb
        · exact Or.inl ⟨b, hb, hab⟩
        · exact Or.inr ⟨b, hb, hab⟩
      · rintro (⟨b, hb, hab⟩ | ⟨b, hb, hab⟩)
        · exact ⟨b, Agree.mem_op.mpr (Or.inl hb), hab⟩
        · exact ⟨b, Agree.mem_op.mpr (Or.inr hb), hab⟩

theorem mem_union_left (a : α) (s t : Hyperspace α) : a ∈ s → a ∈ s ∪ t :=
  fun h n => (mem_union_iff a s t n).mpr (Or.inl (h n))

theorem mem_union_right (a : α) (s t : Hyperspace α) : a ∈ t → a ∈ s ∪ t :=
  fun h n => (mem_union_iff a s t n).mpr (Or.inr (h n))

private theorem mem_anti {a : α} {s : Hyperspace α} {n : Nat} :
    mem a s (n + 1) → mem a s n := by
  induction s using Completion.ind with
  | mk c =>
    rintro ⟨b, hb, hab⟩
    have hcauchy : c (n + 1) ≡{n}≡ c n := c.cauchy (Nat.le_succ n)
    obtain ⟨b', hb', hbb'⟩ := Agree.exists_mem_of_dist hcauchy hb
    exact ⟨b', hb', (hab.le (Nat.le_succ n)).trans hbb'⟩

private theorem mem_antitone {a : α} {s : Hyperspace α} {n m : Nat} (h : n ≤ m) :
    mem a s m → mem a s n := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hmem => ih (mem_anti hmem)

theorem mem_union (a : α) (s t : Hyperspace α) : a ∈ (s ∪ t) ↔ a ∈ s ∨ a ∈ t := by
  constructor
  · intro h
    by_cases hs : ∀ n, mem a s n
    · exact Or.inl hs
    · right
      obtain ⟨N, hN⟩ := Classical.not_forall.mp hs
      intro n
      rcases Nat.lt_or_ge N n with hn | hn
      · have hns : ¬mem a s n := fun hmem => hN (mem_antitone (Nat.le_of_lt hn) hmem)
        rcases (mem_union_iff a s t n).mp (h n) with hs' | ht'
        · exact absurd hs' hns
        · exact ht'
      · have htN : mem a t N := by
          rcases (mem_union_iff a s t N).mp (h N) with hs' | ht'
          · exact absurd hs' hN
          · exact ht'
        exact mem_antitone hn htN
  · rintro (hs | ht)
    · exact mem_union_left a s t hs
    · exact mem_union_right a s t ht

theorem singleton_union (a : α) (s : Hyperspace α) :
    ({a} : Hyperspace α) ∪ s = union (singleton a) s := rfl

theorem union_idemp (s : Hyperspace α) : union s s = s := by
  induction s using Completion.ind with
  | mk c =>
    apply Completion.sound
    intro n
    exact (Agree.op_idemp (x := c n)).dist

/-! ## The resource-algebra structure -/

/-- Step-indexed validity of a hyperspace element. -/
noncomputable def validN (n : Nat) (s : Hyperspace α) : Prop :=
  Completion.lift (fun c : Chain (Agree α) => Agree.validN n (c n)) (by
    intro x y h
    apply propext
    exact ⟨Agree.validN_ne (h n), Agree.validN_ne (h n).symm⟩) s

@[simp]
theorem validN_mk (n : Nat) (c : Chain (Agree α)) :
    validN n (Completion.mk c) ↔ Agree.validN n (c n) :=
  Iff.rfl

noncomputable instance : Op (Hyperspace α) where
  op := union
  op_ne := by
    intro x
    refine ⟨fun {n y₁ y₂} h => ?_⟩
    induction x using Completion.ind with
    | mk xr =>
      induction y₁ using Completion.ind with
      | mk y₁r =>
        induction y₂ using Completion.ind with
        | mk y₂r =>
          refine Completion.dist_mk.mpr fun m hm => ?_
          simp only [chainOp]
          exact Agree.op_ne.ne ((Completion.dist_mk.mp h) m hm)
  assoc := by
    intro x y z
    induction x using Completion.ind with
    | mk xr =>
      induction y using Completion.ind with
      | mk yr =>
        induction z using Completion.ind with
        | mk zr =>
          apply Completion.sound
          intro n
          simp only [chainOp]
          exact (Agree.op_assoc (x := xr n) (y := yr n) (z := zr n)).dist
  comm := by
    intro x y
    induction x using Completion.ind with
    | mk xr =>
      induction y using Completion.ind with
      | mk yr =>
        apply Completion.sound
        intro n
        simp only [chainOp]
        exact (Agree.op_comm (x := xr n) (y := yr n)).dist

instance : PCore (Hyperspace α) where
  pcore s := some s
  pcore_ne := fun hxy hcx => by
    obtain rfl := Option.some.inj hcx
    exact ⟨_, rfl, hxy⟩
  pcore_idem := fun _ => rfl

noncomputable instance : Valid (Hyperspace α) where
  ValidN := validN
  Valid s := ∀ n, validN n s
  validN_ne := by
    rintro n x y h hx
    induction x using Completion.ind with
    | mk xr =>
      induction y using Completion.ind with
      | mk yr =>
        change Agree.validN n (xr n) at hx
        change Agree.validN n (yr n)
        exact Agree.validN_ne ((Completion.dist_mk.mp h) n (Nat.le_refl n)) hx
  valid_iff_validN := Iff.rfl
  validN_succ := by
    rintro x n hx
    induction x using Completion.ind with
    | mk xr =>
      change Agree.validN n.succ (xr n.succ) at hx
      have hx' : Agree.validN n (xr n.succ) := Agree.validN_succ hx
      have hc : xr n.succ ≡{n}≡ xr n := xr.cauchy (Nat.le_succ n)
      change Agree.validN n (xr n)
      exact Agree.validN_ne hc hx'

noncomputable instance : CMRAData (Hyperspace α) where
  toOp := inferInstance
  toPCore := inferInstance
  toValid := inferInstance
  validN_op_left := by
    rintro n x y hval
    induction x using Completion.ind with
    | mk xr =>
      induction y using Completion.ind with
      | mk yr =>
        change Agree.validN n (xr n • yr n) at hval
        change Agree.validN n (xr n)
        exact Agree.validN_op_left hval
  pcore_op_left := by
    rintro x cx h
    obtain rfl := Option.some.inj h
    exact union_idemp x
  extend := by
    rintro n x y₁ y₂ hval heq
    classical
    have hex : ∃ z₁ z₂ : Hyperspace α,
        x = z₁ • z₂ ∧ z₁ ≡{n}≡ y₁ ∧ z₂ ≡{n}≡ y₂ := by
      induction x using Completion.ind with
      | mk xr =>
        induction y₁ using Completion.ind with
        | mk y₁r =>
          induction y₂ using Completion.ind with
          | mk y₂r =>
            change Completion.mk xr ≡{n}≡ Completion.mk (chainOp y₁r y₂r) at heq
            have heq_n : xr n ≡{n}≡ y₁r n • y₂r n :=
              (Completion.dist_mk.mp heq) n (Nat.le_refl n)
            change Agree.validN n (xr n) at hval
            have heq₂ : y₁r n ≡{n}≡ y₂r n :=
              Agree.op_invN (Agree.validN_ne heq_n hval)
            have heq₃ : y₁r n • y₂r n ≡{n}≡ y₁r n :=
              (Agree.op_ne.ne heq₂.symm).trans (Agree.op_idemp (x := y₁r n)).dist
            have heq₃' : ((Completion.mk y₁r) • (Completion.mk y₂r) : Hyperspace α) ≡{n}≡
                Completion.mk y₁r := by
              refine Completion.dist_mk.mpr fun m hm => ?_
              change y₁r m • y₂r m ≡{m}≡ y₁r m
              exact (Agree.op_ne₂.ne (y₁r.cauchy hm).symm (y₂r.cauchy hm).symm).trans
                ((heq₃.le hm).trans (y₁r.cauchy hm))
            have heq₂' : (Completion.mk y₁r : Hyperspace α) ≡{n}≡ Completion.mk y₂r := by
              refine Completion.dist_mk.mpr fun m hm => ?_
              exact (y₁r.cauchy hm).symm.trans ((heq₂.le hm).trans (y₂r.cauchy hm))
            exact ⟨Completion.mk xr, Completion.mk xr,
              (union_idemp (Completion.mk xr)).symm, heq.trans heq₃',
              (heq.trans heq₃').trans heq₂'⟩
    let z₁ := Classical.choose hex
    have hz₁ : ∃ z₂ : Hyperspace α, x = z₁ • z₂ ∧ z₁ ≡{n}≡ y₁ ∧ z₂ ≡{n}≡ y₂ :=
      Classical.choose_spec hex
    exact ⟨z₁, Classical.choose hz₁, Classical.choose_spec hz₁⟩
  pcore_op_mono := by
    rintro x cx h y
    obtain rfl := Option.some.inj h
    exact ⟨y, rfl⟩

noncomputable instance : CMRA (Hyperspace α) := ORA.ofCMRAData (inferInstance)

instance : IsTotal (Hyperspace α) where
  total x := ⟨x, rfl⟩

instance [OFE.Discrete α] : OFE.Discrete (Hyperspace α) := inferInstance

instance [OFE.Discrete α] : ORA.Discrete (Hyperspace α) where
  discrete_valid := by
    rintro x hval
    rw [Valid.valid_iff_validN]
    intro n
    induction x using Completion.ind with
    | mk c =>
      change Agree.validN 0 (c 0) at hval
      have hval_full : ✓ (c 0) := ORA.discrete_valid (α := Agree α) hval
      have hc : c n = c 0 := OFE.Discrete.discrete (c.cauchy (Nat.zero_le n))
      change Agree.validN n (c n)
      rw [hc]
      exact Agree.validN_def.mp (Valid.valid_iff_validN.mp hval_full n)
  discrete_ord := CMRA.ord_of_ord0

instance {x : Hyperspace α} : ORA.Cancelable x where
  cancelableN := by
    intro n y z hval heq
    induction x using Completion.ind with
    | mk xr =>
      induction y using Completion.ind with
      | mk yr =>
        induction z using Completion.ind with
        | mk zr =>
          change ✓{n} (Completion.mk (chainOp xr yr)) at hval
          change Completion.mk (chainOp xr yr) ≡{n}≡ Completion.mk (chainOp xr zr) at heq
          refine Completion.dist_mk.mpr fun m hm => ?_
          have hval_nm : ✓{m} (xr n • yr n) := by
            change ✓{n} (xr n • yr n) at hval
            exact ORA.validN_of_le hm hval
          have hval_m : ✓{m} (xr m • yr m) :=
            Agree.validN_ne (Agree.op_ne₂.ne (xr.cauchy hm) (yr.cauchy hm)) hval_nm
          have heq_m : xr m • yr m ≡{m}≡ xr m • zr m :=
            (Completion.dist_mk.mp heq) m hm
          exact ORA.cancelableN (x := xr m) hval_m heq_m

instance (a : α) : ORA.CoreId ({a} : Hyperspace α) where
  core_id := by
    change (some ({a} : Hyperspace α)) = some {a}
    rfl

/-! ## Functoriality -/

section Functoriality

variable {β γ : Type u} [OFE β] [OFE γ]

/-- The agreement map induced by a non-expansive map, as a morphism of OFEs. -/
def agreeHom (f : α -n> β) : Agree α -n> Agree β :=
  (Agree.map (f := (f : α → β))).toHom

/-- The map induced on hyperspaces by a non-expansive map. -/
noncomputable def map (f : α -n> β) : Hyperspace α -n> Hyperspace β :=
  Completion.map (agreeHom f)

@[simp]
theorem map_mk (f : α -n> β) (c : Chain (Agree α)) :
    Hyperspace.map f (Completion.mk c) =
      Completion.mk (Chain.map (agreeHom f) c) :=
  Completion.map_mk _ _

theorem map_id (x : Hyperspace α) :
    Hyperspace.map (OFE.Hom.id (α := α)) x = x := by
  induction x using Completion.ind with
  | mk c =>
    rw [map_mk]
    have h : agreeHom (OFE.Hom.id (α := α)) = OFE.Hom.id := by
      ext y
      change Agree.map (id : α → α) y = y
      exact Agree.map_id y
    rw [h, Chain.map_id]

theorem map_compose (f : α -n> β) (g : β -n> γ) (x : Hyperspace α) :
    Hyperspace.map (g.comp f) x = Hyperspace.map g (Hyperspace.map f x) := by
  induction x using Completion.ind with
  | mk c =>
    rw [map_mk, map_mk, map_mk]
    have h : agreeHom (g.comp f) = (agreeHom g).comp (agreeHom f) := by
      ext y
      change Agree.map ((g.comp f : α -n> γ) : α → γ) y =
        Agree.map (g : β → γ) (Agree.map (f : α → β) y)
      exact Agree.map_compose f g y
    rw [h, Chain.map_comp]

theorem map_ne {f g : α -n> β} {n : Nat} (h : ∀ a, f a ≡{n}≡ g a) (x : Hyperspace α) :
    Hyperspace.map f x ≡{n}≡ Hyperspace.map g x := by
  refine Completion.map_ext_ne (agreeHom f) (agreeHom g) x ?_
  intro a
  change Agree.map (f : α → β) a ≡{n}≡ Agree.map (g : α → β) a
  exact Agree.map_ne h

instance map_ne' (f : α -n> β) : NonExpansive (Hyperspace.map f) where
  ne := by
    rintro n x y h
    induction x using Completion.ind with
    | mk c =>
      induction y using Completion.ind with
      | mk d =>
        rw [map_mk, map_mk]
        refine Completion.dist_mk.mpr fun m hm => ?_
        exact (agreeHom f).ne.ne ((Completion.dist_mk.mp h) m hm)

end Functoriality

/-- `Hyperspace` is a functorial construction on COFE functors. -/
abbrev HyperspaceOF (F : COFE.OFunctorPre) [COFE.OFunctor F] : COFE.OFunctorPre :=
  fun A B _ _ => Hyperspace (F A B)

noncomputable instance {F} [COFE.OFunctor F] : COFE.OFunctor (HyperspaceOF F) where
  ofe := inferInstance
  map f g := Hyperspace.map (COFE.OFunctor.map f g)
  map_ne.ne := by
    rintro n f f' hf g g' hg
    change (Hyperspace.map (COFE.OFunctor.map f g)).f ≡{n}≡
      (Hyperspace.map (COFE.OFunctor.map f' g')).f
    exact Hyperspace.map_ne (COFE.OFunctor.map_ne.ne hf hg)
  map_id x := by
    rw [COFE.OFunctor.map_id_eq]
    exact Hyperspace.map_id x
  map_comp f g f' g' x := by
    rw [COFE.OFunctor.map_comp_eq]
    exact Hyperspace.map_compose _ _ x

noncomputable instance {F} [COFE.OFunctorContractive F] :
    COFE.OFunctorContractive (HyperspaceOF F) where
  map_contractive := by
    refine ⟨?_⟩
    intro n f g H
    change (Hyperspace.map (COFE.OFunctor.map f.1 f.2)).f ≡{n}≡
      (Hyperspace.map (COFE.OFunctor.map g.1 g.2)).f
    exact Hyperspace.map_ne (COFE.OFunctorContractive.map_contractive.1 H)

/-! ## Embedding a completion as a hyperspace -/

/-- Embedd a completion into the hyperspace by taking pointwise singletons. -/
noncomputable def ofChain (c : Completion α) : Hyperspace α :=
  Completion.map (⟨toAgree, toAgree.ne⟩ : α -n> Agree α) c

theorem mem_ofChain_mk (c : Chain α) (a : α) :
    a ∈ ofChain (Completion.mk c) ↔ ∀ n, a ≡{n}≡ c n := by
  constructor
  · intro h n
    obtain ⟨b, hb, hab⟩ := (mem_mk a _ n).mp (h n)
    simp only [Chain.map_apply, mem_toAgree] at hb
    exact hb ▸ hab
  · intro h n
    exact (mem_mk a _ n).mpr ⟨c n, by simp, h n⟩

instance ofChain_ne : NonExpansive (ofChain (α := α)) where
  ne := by
    rintro n x y h
    induction x using Completion.ind with
    | mk c =>
      induction y using Completion.ind with
      | mk d =>
        change Completion.map (⟨toAgree, toAgree.ne⟩ : α -n> Agree α) (Completion.mk c) ≡{n}≡
          Completion.map (⟨toAgree, toAgree.ne⟩ : α -n> Agree α) (Completion.mk d)
        rw [Completion.map_mk, Completion.map_mk]
        refine Completion.dist_mk.mpr fun m hm => ?_
        exact (⟨toAgree, toAgree.ne⟩ : α -n> Agree α).ne.ne
          ((Completion.dist_mk.mp h) m hm)

theorem map_ofChain {β : Type u} [OFE β] (f : α -n> β) (c : Completion α) :
    Hyperspace.map f (ofChain c) = ofChain (Completion.map f c) := by
  induction c using Completion.ind with
  | mk c =>
    apply Completion.sound
    intro n
    simp only [Chain.map_apply]
    exact (Agree.map_toAgree (f := f) (x := c n)).dist

theorem ofChain_singleton [IsCOFE α] (c : Completion α) :
    ofChain c = singleton (Completion.complete c) := by
  induction c using Completion.ind with
  | mk c =>
    apply Completion.sound
    intro n
    simp only [Chain.map_apply, Chain.const_apply, Completion.complete_mk]
    exact toAgree.ne.ne (COFE.conv_compl.symm)

end Hyperspace

/-- `Hyperspace` is a functorial construction on COFE functors. -/
abbrev HyperspaceOF (F : COFE.OFunctorPre) [COFE.OFunctor F] := Hyperspace.HyperspaceOF F

end Iris

end
