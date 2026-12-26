/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinConnected

/-! # Stein factorization for the maps to curves used in Eff -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

/-- Relative normalization supplies the finite map. Its contraction has
connected closed fibers by the projective modification argument. -/
theorem steinFactorization (k : Type u) [Field k] : SteinFactorization k := by
  intro X Y _ _ _ _ _ _ f _ _ dim nc
  have := LinearSystem.finite_image (Y ↘ Spec (.of k)) f
  have : IsProper (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  have := IsProper.of_comp f.toNormalization f.fromNormalization
  have := Stein.contraction f
  have := SteinFactorization.normal f.toNormalization
  have := f.toNormalization.surjective.irreducibleSpace f.toNormalization.continuous
  have := isIntegral_of_irreducibleSpace_of_isReduced f.normalization
  have := isNoetherian_of_finiteType (f.fromNormalization ≫ Y ↘ Spec (.of k))
  have one := SteinFactorization.dimension f.toNormalization f.fromNormalization dim
    (by rw [Scheme.Hom.toNormalization_fromNormalization]; exact nc)
  refine ⟨_, f.toNormalization, f.fromNormalization, f.toNormalization_fromNormalization,
    inferInstance, ?_, Stein.connected f.toNormalization one⟩
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro U
  exact IsContraction.isIso_app (f := f.toNormalization) U.unop

theorem steinCurve (k : Type u) [Field k] : SteinCurve k :=
  SteinFactorization.curve (steinFactorization k)

end Surfaces.Eff
