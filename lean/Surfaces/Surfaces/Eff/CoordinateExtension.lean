/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrimitiveGenerators

/-! # Extending generic coordinates through the closed points

An integral linear form at every prime divisor is integral at every
point. We work on the normal target of the height-one morphism, so this
also tests generation of the normalization as an algebra.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNormalScheme X]
    (f : Y ⟶ X) [IsDominant f] [Algebra X.functionField Y.functionField]
    (comp : algebraMap X.functionField Y.functionField = f.functionFieldMap.hom)
    {p : ℕ} (hp : 0 < p) (ht : ∀ y, Frobenius.HeightOne p (f.stalkMap y).hom)

include comp hp ht in
theorem preimage_stalk (y : Y) (z : X.functionField) :
    algebraMap X.functionField Y.functionField z ∈
      (algebraMap (Y.presheaf.stalk y) Y.functionField).range ↔
    z ∈ (algebraMap (X.presheaf.stalk (f y)) X.functionField).range := by
  let A := X.presheaf.stalk (f y)
  let B := Y.presheaf.stalk y
  let _ := (f.stalkMap y).hom.toAlgebra
  have : Algebra.IsIntegral A B := Frobenius.HeightOne.integral hp (ht y)
  let _ := ((algebraMap B Y.functionField).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A X.functionField Y.functionField := .of_algebraMap_eq fun a ↦ by
    rw [comp]
    exact (f.functionFieldMap_algebraMap_stalk y a).symm
  exact integral_preimage (A := A) (B := B) (L := Y.functionField) _

variable [IsNoetherian X] [IsFinite f]

include comp hp ht in
theorem extend_coordinate (l : Y.functionField →ₗ[X.functionField] X.functionField)
    (reg : ∀ t : CodimensionOnePoint Y, IntegralDual (localRing t) l)
    (y : Y) (z : Y.presheaf.stalk y) :
    l (algebraMap _ Y.functionField z) ∈
      (algebraMap (X.presheaf.stalk (f y)) X.functionField).range := by
  have homeo := height_homeomorph f hp ht
  let e : Y ≃o X :=
    { Equiv.ofBijective f homeo.bijective with
      map_rel_iff' := by
        intro a b
        change f a ≤ f b ↔ a ≤ b
        rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
        exact homeo.isEmbedding.isInducing.specializes_iff }
  obtain ⟨W, hw, s, rfl⟩ := Y.presheaf.exists_germ_eq z
  have : Nonempty W := ⟨⟨y, hw⟩⟩
  let U : X.Opens := ⟨f '' W, homeo.isOpenMap _ W.isOpen⟩
  have mem : f y ∈ U := ⟨y, hw, rfl⟩
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  rw [Y.algebraMap_germ_eq_germToFunctionField hw]
  have pos (t : CodimensionOnePoint X) (h : (t : X) ∈ U) :
      0 ≤ X.ord (l (Y.germToFunctionField W s)) (t : X) := by
    obtain ⟨a, ha, eq⟩ := h
    let b : CodimensionOnePoint Y := ⟨a, (Order.coheight_orderIso e a).symm.trans
      ((congrArg Order.coheight eq).trans t.property)⟩
    apply regular_order t
    change _ ∈ (algebraMap (X.presheaf.stalk (t : X)) X.functionField).range
    rw [← eq, ← preimage_stalk f comp hp ht]
    exact reg b _ ⟨Y.presheaf.germ W a ha s,
    Y.algebraMap_germ_eq_germToFunctionField ha s⟩
  obtain ⟨a, ha⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (U := U) (fun _ _ ↦ inferInstance) pos
  exact ⟨X.presheaf.germ U (f y) mem a, (X.algebraMap_germ_eq_germToFunctionField mem a).trans ha⟩

include comp ht in
theorem generated_surjective [ExpChar Y.functionField p] (prime : 1 < p)
    (generic : Frobenius.HeightOne p (algebraMap X.functionField Y.functionField))
    (r : Y ⟶ Z) (w : Z ⟶ X) (fac : r ≫ w = f)
    {n : ℕ} {x : Fin n → Y.functionField}
    (gen : Algebra.adjoin X.functionField (Set.range x) = ⊤)
    (nz : top X.functionField p x ≠ 0)
    (good : ∀ t : CodimensionOnePoint Y, Generates X.functionField (localRing t) x)
    (lifts : ∀ (y : Y) (i : Fin n), x i ∈
      ((algebraMap (Y.presheaf.stalk y) Y.functionField).comp (r.stalkMap y).hom).range) :
    SurjectiveOnStalks r := by
  classical
  subst f
  obtain ⟨b, hb⟩ := rational_basis prime generic gen nz
  constructor
  intro y z
  let R := ((algebraMap (Y.presheaf.stalk y) Y.functionField).comp (r.stalkMap y).hom).range
  let a := algebraMap (Y.presheaf.stalk y) Y.functionField z
  have coords (i) : algebraMap X.functionField Y.functionField (b.coord i a) ∈ R := by
    obtain ⟨c, hc⟩ := extend_coordinate (r ≫ w) comp (by omega : 0 < p) ht (b.coord i)
      (fun t ↦ integral_coordinates prime generic (good t) b hb i) y z
    refine ⟨w.stalkMap (r y) c, ?_⟩
    rw [← show algebraMap _ X.functionField c = b.coord i a from hc, comp]
    rw [(r ≫ w).functionFieldMap_algebraMap_stalk y c, Scheme.Hom.stalkMap_comp]
    rfl
  have reg (i) : b i ∈ R := by
    rw [hb, mon]
    exact R.prod_mem fun j _ ↦ R.pow_mem (lifts y j) _
  have mem : a ∈ R := by
    rw [← b.sum_repr a]
    apply Subring.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact R.mul_mem (coords i) (reg i)
  obtain ⟨d, hd⟩ := mem
  exact ⟨d, IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField hd⟩

theorem constant_lift {K : Type u} [Field K] [Y.Over (Spec (.of K))]
    (r : Y ⟶ Z) (β : Z ⟶ Spec (.of K)) (base : r ≫ β = Y ↘ Spec (.of K)) (y : Y) (c : K) :
    algebraMap K Y.functionField c ∈
      ((algebraMap (Y.presheaf.stalk y) Y.functionField).comp (r.stalkMap y).hom).range := by
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨y, trivial⟩⟩
  let s := β.appTop ((Scheme.ΓSpecIso (.of K)).inv c)
  refine ⟨Z.presheaf.germ ⊤ (r y) trivial s, ?_⟩
  change algebraMap _ Y.functionField (r.stalkMap y _) = Scheme.baseRingToFunctionField K Y c
  erw [r.germ_stalkMap_apply ⊤ y trivial s,
    Y.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := y) trivial,
    Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_apply,
    ← base, Scheme.Hom.comp_appTop]
  rfl

include comp ht in
theorem normal_of_generated [IsNormalScheme Y] [IsReduced Z] [ExpChar Y.functionField p]
    {K : Type u} [Field K] [Y.Over (Spec (.of K))]
    (prime : 1 < p) (generic : Frobenius.HeightOne p (algebraMap X.functionField Y.functionField))
    (r : Y ⟶ Z) [Surjective r] [IsFinite r] (w : Z ⟶ X) (fac : r ≫ w = f)
    (β : Z ⟶ Spec (.of K)) (base : r ≫ β = Y ↘ Spec (.of K))
    {n : ℕ} {x : Fin n → Y.functionField}
    (constants : Set.range x ⊆ Set.range (algebraMap K Y.functionField))
    (gen : Algebra.adjoin X.functionField (Set.range x) = ⊤)
    (nz : top X.functionField p x ≠ 0)
    (good : ∀ t : CodimensionOnePoint Y, Generates X.functionField (localRing t) x) :
    IsNormalScheme Z := by
  have lifts (y : Y) (i) : x i ∈
      ((algebraMap (Y.presheaf.stalk y) Y.functionField).comp (r.stalkMap y).hom).range := by
    obtain ⟨c, eq⟩ := constants (Set.mem_range_self i)
    rw [← eq]
    exact constant_lift r β base y c
  have := generated_surjective f comp ht prime generic r w fac gen nz good lifts
  have incl : Function.Injective r := by
    intro a b e
    apply (height_homeomorph f (by omega : 0 < p) ht).bijective.1
    rw [← fac]
    exact congrArg w e
  have : IsClosedImmersion r :=
    ⟨.of_continuous_injective_isClosedMap r.continuous incl r.isClosedMap⟩
  have := isIso_of_isClosedImmersion_of_surjective r
  exact IsNormalScheme.of_isOpenImmersion (inv r)

end Surfaces.Eff
