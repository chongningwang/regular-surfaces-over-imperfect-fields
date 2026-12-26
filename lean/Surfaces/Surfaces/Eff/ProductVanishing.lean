/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.ProductDimension
public import Surfaces.Eff.ProductAmple
public import Surfaces.Red.Duality.SurfaceTrace

/-! # Cohomological dimension of products of projective curves -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory CartesianMonoidalCategory

namespace Surfaces.Eff

universe u
variable {k : Type u} [Field k]

@[expose] def HasAmpleLine (X : Scheme.{u}) : Prop := ∃ L : LineBundleClass X, L.IsAmple

namespace HasAmpleLine

open Coordinates TauCeti.SymmetricAlgebra

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

theorem finite_map (amp : HasAmpleLine X) :
    ∃ (J : Type u) (_ : Fintype J) (f : X ⟶ space k J),
      f.IsOver (Spec (.of k)) ∧ IsFinite f := by
  obtain ⟨a, ha⟩ := amp
  obtain ⟨L, J, fin, s, cover, aff⟩ := Ample.common ha
  obtain ⟨R⟩ := ratios L s
  obtain ⟨f, over, affine⟩ := R.to_space (k := k) cover aff
  have : IsProper (space k J ↘ Spec (.of k)) := by rw [over_eq_projToSpec]; infer_instance
  have : IsProper (f ≫ space k J ↘ Spec (.of k)) := by
    rw [HomIsOver.comp_over]
    infer_instance
  exact ⟨J, fin, f, over, IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp f (space k J ↘ Spec (.of k)), affine⟩⟩

theorem finite (amp : HasAmpleLine X) (M : X.Modules) [M.IsFinitePresentation] (i : ℕ) :
    FiniteDimensional k (Cohomology M i) := by
  obtain ⟨J, fin, f, over, hf⟩ := amp.finite_map (k := k)
  have : IsProper (space k J ↘ Spec (.of k)) := by rw [over_eq_projToSpec]; infer_instance
  have := isNoetherian_of_finiteType (space k J ↘ Spec (.of k))
  apply (f.moduleFinite_cohomology_pushforward_iff_of_isAffineHom k M i).mp
  exact finite_cohomology_of_isProjectiveOver k _ _

include k in
theorem two_opens [IsIntegral X] (amp : HasAmpleLine X) (dim : topologicalKrullDim X = 1) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨_, _, f, _, hf⟩ := amp.finite_map (k := k)
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have finite := TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
    dim.le U.isOpen.isClosed_compl (by exact not_not.mpr hx)
  obtain ⟨V, hv, mem, _⟩ := f.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver k
    (W := ⊤) finite (Set.subset_univ _)
  exact ⟨U, V, hu, hv, top_unique fun x _ ↦ or_iff_not_imp_left.mpr fun h ↦ mem h⟩

end HasAmpleLine

namespace ProductTrace

variable (A B : Over (Spec (.of k))) [IsProper A.hom] [IsProper B.hom]

omit [IsProper A.hom] in
theorem strip (M : (A ⊗ B).left.Modules) [M.IsQuasicoherent]
    {U : A.left.Opens} (hu : IsAffineOpen U) {V W : B.left.Opens}
    (hv : IsAffineOpen V) (hw : IsAffineOpen W) (cov : V ⊔ W = ⊤) (i : ℕ) :
    Subsingleton (cohomologyOn M (i + 1 + 1) ((fst A B).left ⁻¹ᵁ U)) := by
  let T := (fst A B).left ⁻¹ᵁ U
  let g := (snd A B).left
  have := Scheme.IsSeparated.of_isSeparated B.hom
  have eq : T ⊓ g ⁻¹ᵁ V ⊔ T ⊓ g ⁻¹ᵁ W = T := by
    rw [← inf_sup_left, show g ⁻¹ᵁ V ⊔ g ⁻¹ᵁ W = ⊤ from
      congrArg (fun L ↦ g ⁻¹ᵁ L) cov, inf_eq_left.mpr le_top]
  have e : IsAffineOpen (T ⊓ g ⁻¹ᵁ V ⊓ (T ⊓ g ⁻¹ᵁ W)) := by
    rw [← inf_inf_distrib_left]
    exact affine_rectangle A.hom B.hom hu (hv.inf hw)
  change Subsingleton (cohomologyOn M _ T)
  rw [← eq]
  exact subsingleton_cohomologyOn_sup_succ M (i + 1)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ e i)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _
      (affine_rectangle A.hom B.hom hu hv) (i + 1))
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _
      (affine_rectangle A.hom B.hom hu hw) (i + 1))

variable [IsIntegral A.left] [IsIntegral B.left]

theorem vanish_three (ha : HasAmpleLine A.left) (hb : HasAmpleLine B.left)
    (da : topologicalKrullDim A.left = 1) (db : topologicalKrullDim B.left = 1)
    (M : (A ⊗ B).left.Modules) [M.IsQuasicoherent] : Subsingleton (Cohomology M 3) := by
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let _ : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  have : IsProper (B.left ↘ Spec (.of k)) := inferInstanceAs (IsProper B.hom)
  have := Scheme.IsSeparated.of_isSeparated A.hom
  obtain ⟨P, Q, hp, hq, c⟩ := ha.two_opens (k := k) da
  obtain ⟨V, W, hv, hw, e⟩ := hb.two_opens (k := k) db
  let f := (fst A B).left
  have cover : f ⁻¹ᵁ P ⊔ f ⁻¹ᵁ Q = ⊤ := congrArg (fun U ↦ f ⁻¹ᵁ U) c
  exact subsingleton_cohomology_succ M cover 2
    (strip A B M (hp.inf hq) hv hw e 0)
    (strip A B M hp hv hw e 1) (strip A B M hq hv hw e 1)

end ProductTrace

end Surfaces.Eff
