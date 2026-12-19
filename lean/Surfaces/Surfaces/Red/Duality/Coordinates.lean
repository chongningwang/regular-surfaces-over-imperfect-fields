/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-! # Coordinates for a map to projective space -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace Surfaces.Red.Coordinates

universe u

variable {k : Type u} [Field k] {ι : Type u} [Fintype ι]

abbrev grading (k : Type u) [Field k] (ι : Type u) := homogeneousSubmodule k (ι → k)
abbrev space (k : Type u) [Field k] (ι : Type u) := Proj (grading k ι)
abbrev coord (k : Type u) [Field k] (j : ι) :=
  SymmetricAlgebra.ι k (ι → k) (Pi.basisFun k ι j)

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))

abbrev scalars := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop

theorem eval (r : ι → Γ(Y, ⊤)) :
    ∃ F : SymmetricAlgebra k (ι → k) →+* Γ(Y, ⊤),
      (∀ a, F (algebraMap k _ a) = scalars f a) ∧ ∀ i, F (coord k i) = r i := by
  let _ : Algebra k Γ(Y, ⊤) := (scalars f).hom.toAlgebra
  let b := Pi.basisFun k ι
  let G := SymmetricAlgebra.lift (b.constr k r)
  exact ⟨G.toRingHom, G.commutes, fun i ↦ by
    change G (SymmetricAlgebra.ι k _ (b i)) = r i
    rw [show G = SymmetricAlgebra.lift (b.constr k r) from rfl,
      SymmetricAlgebra.lift_ι_apply, Module.Basis.constr_basis]⟩

theorem irrelevant {F : SymmetricAlgebra k (ι → k) →+* Γ(Y, ⊤)}
    (i : ι) (hi : F (coord k i) = 1) :
    (HomogeneousIdeal.irrelevant (grading k ι)).toIdeal.map F = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← hi]
  apply Ideal.mem_map_of_mem
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne _ (ι_mem_homogeneousSubmodule k (ι → k) _) one_ne_zero]

theorem scale {A : Type u} [CommRing A] (F G : SymmetricAlgebra k (ι → k) →+* A)
    (coeff : ∀ a, F (algebraMap k _ a) = G (algebraMap k _ a)) (c : A)
    (h : ∀ i, G (coord k i) = c * F (coord k i)) :
    ∀ n, ∀ a ∈ grading k ι n, G a = c ^ n * F a := by
  intro n a ha
  rw [grading, homogeneousSubmodule_eq_span_of_span k _ (Pi.basisFun k ι)
    (Pi.basisFun k ι).span_eq] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, rfl, rfl⟩ := ha
    change G (l.map (coord k)).prod = c ^ l.length * F (l.map (coord k)).prod
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, h, ih, List.length_cons, pow_succ]
      ring
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | smul a b _ hb => rw [Algebra.smul_def, map_mul, map_mul, coeff, hb]; ring

omit [Fintype ι] in
theorem over (F : SymmetricAlgebra k (ι → k) →+* Γ(Y, ⊤))
    (coeff : ∀ a, F (algebraMap k _ a) = scalars f a)
    (hf : (HomogeneousIdeal.irrelevant (grading k ι)).toIdeal.map F = ⊤) :
    Proj.fromOfGlobalSections (grading k ι) F hf ≫ (space k ι ↘ Spec (.of k)) = f := by
  have tower : (algebraMap (grading k ι 0) (SymmetricAlgebra k (ι → k))).comp
      (algebraMap k (grading k ι 0)) = algebraMap k _ := by
    ext x
    exact SetLike.GradeZero.coe_algebraMap (grading k ι) x
  rw [over_eq_projToSpec, projToSpec_def, Proj.fromOfGlobalSections_toSpecZero_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc,
    tower]
  have e : CommRingCat.ofHom (F.comp (algebraMap k _)) = scalars f := by
    ext a
    exact coeff a
  rw [e, scalars, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

end Surfaces.Red.Coordinates
