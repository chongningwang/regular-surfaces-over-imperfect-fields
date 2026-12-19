/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.SplittingRulingOver

/-! # Representing a section of a split ruling by its prime divisor -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k l : Type u} [Field k] [Field l] {X C D : Scheme.{u}}

/-- Transport local product charts to an isomorphic base. -/
theorem IsProjectiveLineBundle.reindex [C.Over (Spec (.of l))] [D.Over (Spec (.of l))]
    {g : X ⟶ C} (bundle : IsProjectiveLineBundle l g) (e : C ≅ D)
    (base : e.hom ≫ D ↘ Spec (.of l) = C ↘ Spec (.of l)) :
    IsProjectiveLineBundle l (g ≫ e.hom) := by
  intro y
  obtain ⟨U, mem, q, sq⟩ := bundle (e.inv y)
  obtain ⟨V, rfl⟩ : ∃ V : D.Opens, e.hom ⁻¹ᵁ V = U := by
    exact ⟨e.inv ⁻¹ᵁ U, by rw [← Scheme.Hom.comp_preimage, e.hom_inv_id, Scheme.Hom.id_preimage]⟩
  change e.hom (e.inv y) ∈ V at mem
  rw [← Scheme.Hom.comp_apply, e.inv_hom_id] at mem
  refine ⟨V, mem, q, ?_⟩
  rw [morphismRestrict_comp]
  exact sq.of_iso (Iso.refl _) (Iso.refl _) (asIso (e.hom ∣_ V)) (Iso.refl _)
    (by simp) (by simp) (by simp) (by
      rw [Iso.refl_hom, Category.comp_id, asIso_hom, morphismRestrict_ι_assoc, base])

namespace Conic

open RegularSurface

/-- The section is a closed immersion. Its image is a prime curve, and replacing
the base by that curve preserves the splitting square and the finite cover. -/
theorem section_image {A : Model k} {B : Model l} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [IsNormalScheme C] (amp : ∃ a : LineBundleClass C, a.IsAmple)
    {f : A.X ⟶ C} [Smooth f] (over : f ≫ C ↘ Spec (.of k) = A.X ↘ Spec (.of k))
    [D.Over (Spec (.of l))] [IsIntegral D] (dim : topologicalKrullDim D = 1)
    {h : D ⟶ C} [IsFinite h] [IsDominant h] {φ : B.X ⟶ A.X} {g : B.X ⟶ D}
    (sq : IsPullback φ g f h) (compat : g ≫ D ↘ Spec (.of l) = B.X ↘ Spec (.of l))
    (bundle : IsProjectiveLineBundle l g) (s : D ⟶ B.X) (sec : s ≫ g = 𝟙 _) :
    Nonempty (SmoothSplittingRuling A l) := by
  have := A.regular.proper
  have : IsProper (f ≫ C ↘ Spec (.of k)) := by rw [over]; infer_instance
  have := IsProper.of_comp f (C ↘ Spec (.of k))
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have : IsClosedImmersion (s ≫ g) := by rw [sec]; infer_instance
  have := IsClosedImmersion.of_comp s g
  obtain ⟨S, i, iso, fac⟩ := B.regular.curve_prime s dim
  let e := asIso i
  have se : (prime S).subschemeι ≫ (g ≫ e.hom) = 𝟙 _ := by
    rw [← cancel_epi i, ← Category.assoc, fac, ← Category.assoc, sec, Category.id_comp,
      Category.comp_id]
    rfl
  let _ := curveOver l S
  have be : e.hom ≫ (prime S).subscheme ↘ Spec (.of l) = D ↘ Spec (.of l) := by
    change i ≫ (prime S).subschemeι ≫ B.X ↘ Spec (.of l) = _
    rw [← Category.assoc, fac, ← compat, ← Category.assoc, sec, Category.id_comp]
  have ge : (g ≫ e.hom) ≫ (prime S).subscheme ↘ Spec (.of l) = B.X ↘ Spec (.of l) := by
    rw [Category.assoc, be, compat]
  let R : ProjectiveLineRuling B := ⟨S, g ≫ e.hom, se, ge, bundle.reindex e be⟩
  refine ⟨⟨C, inferInstance, inferInstance, amp, f, inferInstance, over, B, R,
    e.inv ≫ h, inferInstance, inferInstance, φ, ?_⟩⟩
  change IsPullback φ (g ≫ e.hom) f (e.inv ≫ h)
  exact sq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end Conic
end Surfaces.Red
