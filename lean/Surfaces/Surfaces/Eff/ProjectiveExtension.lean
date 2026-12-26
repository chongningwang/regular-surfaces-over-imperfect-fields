/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProjectiveCoordinates
public import Surfaces.Eff.Principalization
public import Surfaces.Eff.PrincipalTree
public import Mathlib.RingTheory.Localization.Integer

/-! # Elimination of projective indeterminacy over a regular local surface -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Eff

universe u

open ProjectiveCoordinates QuadraticTransform

variable {R : Type u} [CommRing R]

theorem coordinate_ideal {Z : Scheme.{u}} (q : Z ⟶ Spec (.of R)) (x : Z)
    {ι : Type*} (v : ι → R) :
    let I := Scheme.IdealSheafData.ofIdealTop (X := Spec (.of R))
      ((Ideal.span (Set.range v)).map (Scheme.ΓSpecIso (.of R)).inv.hom)
    ((I.comap q).stalkIdeal x) =
      Ideal.span (Set.range ((Spec.preimage (Z.fromSpecStalk x ≫ q)).hom ∘ v)) := by
  intro I
  rw [Scheme.IdealSheafData.stalkIdeal_comap,
    I.stalkIdeal_eq_map ⟨⊤, isAffineOpen_top _⟩ _ trivial,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq,
    ← Spec.map_comp, Spec.preimage_map]
  simp only [I, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span,
    homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
    CommRingCat.hom_comp, Set.image_image, Function.comp_def]
  rw [← Set.range_comp]
  rfl

theorem extend_coordinates {K L A : Type u} [Field K] [Field L] [CommRing A] [IsLocalRing A]
    {n : ℕ} (f : SymmetricAlgebra R (Fin (n + 2) → R) →+* K)
    (i : Fin (n + 2)) (hi : IsUnit (f (X R i))) (v : Fin (n + 2) → R)
    (α : R →+* A) (β : A →+* L) (γ : K →+* L)
    (base : β.comp α = (γ.comp f).comp (algebraMap R _))
    (c : Lˣ) (eq : ∀ k, β (α (v k)) = c.val * γ (f (X R k)))
    (pr : (Ideal.span (Set.range (α ∘ v))).IsPrincipal) :
    ∃ l : Spec (.of A) ⟶ ambient R n,
      l ≫ ambient R n ↘ Spec (.of R) = Spec.map (CommRingCat.ofHom α) ∧
      Spec.map (CommRingCat.ofHom β) ≫ l = Spec.map (CommRingCat.ofHom γ) ≫ point f i hi := by
  have nz : (α ∘ v) i ≠ 0 := by
    intro e
    have h := eq i
    rw [show α (v i) = 0 from e, map_zero] at h
    exact (c.isUnit.mul (hi.map γ)).ne_zero h.symm
  obtain ⟨j, _, w, hw, fac⟩ := normalized_coordinates _ ⟨i, nz⟩ pr
  obtain ⟨g, ag, wg⟩ := exists_eval α w
  have hj : IsUnit (g (X R j)) := by rw [wg, hw]; exact isUnit_one
  refine ⟨point g j hj, by rw [point_base, ag], ?_⟩
  rw [point_map, point_map]
  have rel (k) : c.val * γ (f (X R k)) = β (α (v j)) * β (g (X R k)) := by
    rw [← eq, wg, ← map_mul]
    exact congrArg β (fac k)
  have u : IsUnit (β (α (v j))) := by
    apply isUnit_of_mul_isUnit_left (y := β (g (X R i)))
    rw [← rel]
    exact c.isUnit.mul (hi.map γ)
  refine point_eq _ _ _ _ _ _ ?_ (c⁻¹ * u.unit) (fun k ↦ ?_)
  · rw [RingHom.comp_assoc, ag, base]
  · change γ (f (X R k)) = (↑c⁻¹ * β (α (v j))) * β (g (X R k))
    rw [mul_assoc, ← rel, ← mul_assoc, Units.inv_mul, one_mul]

open scoped nonZeroDivisors

/-- Clearing denominators gives a coordinate ideal on the base. Any dominant
model making it stalkwise principal admits all the required local lifts. -/
theorem projective_coordinate_ideal [IsDomain R] (n : ℕ)
    (s : Spec (Spec (.of R)).functionField ⟶ ambient R n)
    (over : s ≫ ambient R n ↘ Spec (.of R) = (Spec (.of R)).fromSpecStalk (genericPoint _)) :
    ∃ I : (Spec (.of R)).IdealSheafData,
      ∀ {Z : Scheme.{u}} [IsIntegral Z] (q : Z ⟶ Spec (.of R)) [IsDominant q],
        (∀ x, ((I.comap q).stalkIdeal x).IsPrincipal) →
        ∀ x : Z, ∃ l : Spec (Z.presheaf.stalk x) ⟶ ambient R n,
          l ≫ ambient R n ↘ Spec (.of R) = Z.fromSpecStalk x ≫ q ∧
          Spec.map (Z.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l =
            Spec.map q.functionFieldMap ≫ s := by
  obtain ⟨f, i, hi, rfl⟩ := represent s
  let Y := Spec (.of R)
  let K := Y.functionField
  let : Algebra R K := (StructureSheaf.toStalk R (genericPoint Y)).hom.toAlgebra
  have : IsFractionRing R K := functionField_isFractionRing_of_affine (.of R)
  have coeff : f.comp (algebraMap R _) = algebraMap R K := by
    rw [point_base, Spec.fromSpecStalk_eq'] at over
    erw [Spec.map_inj] at over
    exact congrArg CommRingCat.Hom.hom over
  let a := fun j : Fin (n + 2) ↦ f (X R j)
  let d := IsLocalization.commonDenom R⁰ Finset.univ a
  let v := fun j ↦ IsLocalization.integerMultiple R⁰ Finset.univ a ⟨j, Finset.mem_univ j⟩
  have scaled (j) : algebraMap R K (v j) = algebraMap R K d.val * a j := by
    exact (IsLocalization.map_integerMultiple R⁰ Finset.univ a ⟨j, Finset.mem_univ j⟩).trans
      (Algebra.smul_def d.val (a j))
  let I := Scheme.IdealSheafData.ofIdealTop (X := Y)
    ((Ideal.span (Set.range v)).map (Scheme.ΓSpecIso (.of R)).inv.hom)
  refine ⟨I, ?_⟩
  intro Z _ q _ pr x
  let α := Spec.preimage (Z.fromSpecStalk x ≫ q)
  let β := Z.presheaf.stalkSpecializes (genericPoint_specializes x)
  let γ := q.functionFieldMap
  have square : α ≫ β = CommRingCat.ofHom (algebraMap R K) ≫ γ := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp]
    unfold α β γ
    rw [Spec.map_preimage, ← Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, Spec.fromSpecStalk_eq']
    rfl
  have comp : β.hom.comp α.hom = γ.hom.comp (algebraMap R K) :=
    congrArg CommRingCat.Hom.hom square
  have unit : IsUnit (γ.hom (algebraMap R K d.val)) :=
    (IsLocalization.map_units K d).map γ.hom
  have rel (j) : β.hom (α.hom (v j)) = unit.unit.val * γ.hom (a j) := by
    rw [← RingHom.comp_apply, comp, RingHom.comp_apply, scaled, map_mul]
    rfl
  have princ := pr x
  unfold I Y at princ
  rw [coordinate_ideal q x v] at princ
  obtain ⟨l, hl, gen⟩ := extend_coordinates f i hi v α.hom β.hom γ.hom
    (by rw [RingHom.comp_assoc, coeff, comp]) unit.unit rel princ
  exact ⟨l, hl.trans (Spec.map_preimage _), gen⟩

theorem regular_stalk_elimination [IsRegularLocalRing R]
    (dim : ringKrullDim R = 2) : StalkElimination R := by
  intro n s over
  obtain ⟨I, lifts⟩ := projective_coordinate_ideal n s over
  obtain ⟨Z, int, _, q, tower, pr⟩ := principalize dim I
  have := tower.modification
  exact ⟨Z, int, q, inferInstance, tower, lifts q pr⟩

theorem regular_rational_modifications [IsRegularLocalRing R]
    (dim : ringKrullDim R = 2) : RationalModifications (Spec (.of R)) :=
  (regular_stalk_elimination dim).rational

end Surfaces.Eff
