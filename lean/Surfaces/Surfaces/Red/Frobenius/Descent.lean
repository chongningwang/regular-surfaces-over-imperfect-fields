/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Frobenius.Normalization

/-! # Descent from an extension such as the separable closure -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {X Y : Scheme.{u}} {k K : Type u} [Field k] [Field K]

theorem reduced_descent (f : X ⟶ Y) [Flat f] [Surjective f] [IsReduced X] :
    IsReduced Y := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro y
  obtain ⟨x, rfl⟩ := ‹Surjective f›.surj y
  apply isReduced_of_injective (f.stalkMap x).hom
  algebraize [(f.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  exact ‹RingHom.FaithfullyFlat _›.injective

/-- A Frobenius square reduces descent of geometric reducedness to faithfully
flat descent of ordinary reducedness. -/
theorem reduced_of_extension [Algebra k K] {p : ℕ} [ExpChar k p] [ExpChar K p]
    (hp : 1 < p) (f : X ⟶ Spec (.of k))
    (h : GeometricallyReduced (pullback.snd f (Spec.algebraMap k K))) :
    GeometricallyReduced f := by
  let g := Spec.algebraMap k K
  have comm : g ≫ frobeniusBase k p = frobeniusBase K p ≫ g := by
    unfold g frobeniusBase Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact map_pow (algebraMap k K) x p
  have : IsReduced (pullback (pullback.snd f g) (frobeniusBase K p)) :=
    (frobenius_test hp _).mp h
  let e := pullbackLeftPullbackSndIso f (frobeniusBase k p) g ≪≫
    pullback.congrHom rfl comm ≪≫ (pullbackLeftPullbackSndIso f g (frobeniusBase K p)).symm
  have := isReduced_of_isOpenImmersion e.hom
  rw [frobenius_test hp]
  exact reduced_descent (pullback.fst (pullback.snd f (frobeniusBase k p)) g)

end Surfaces.Red
