/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinarySurface
public import Surfaces.Eff.DiagonalMap
public import TauCeti.RingTheory.RegularLocalRing.Descent

/-! # Descent of regularity, dimension and constants along a finite torsor
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

theorem iso_base_of_epi {U V S : Scheme.{u}} (f : U ⟶ V) [Epi f] (p : V ⟶ S)
    (iso : IsIso (f ≫ p).appTop) : IsIso p.appTop := by
  have m : Mono f.appTop := inferInstanceAs (Mono (Scheme.Γ.rightOp.map f).unop)
  rw [Scheme.Hom.comp_appTop] at iso
  refine ⟨f.appTop ≫ inv (p.appTop ≫ f.appTop), ?_, ?_⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · rw [← cancel_mono f.appTop, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem regular_of_faithfully_flat {U V : Scheme.{u}} (f : U ⟶ V) [Flat f] [Surjective f]
    [IsLocallyNoetherian V] (reg : ∀ x, IsRegularLocalRing (U.presheaf.stalk x)) :
    TauCeti.AlgebraicGeometry.IsRegular V := by
  constructor
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  let _ := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (V.presheaf.stalk (f x)) (U.presheaf.stalk x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (V.presheaf.stalk (f x)) (U.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have := reg x
  exact TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := U.presheaf.stalk x)

variable {k : Type u} [Field k] {H Y Z R : Over (Spec (.of k))} [GrpObj H]
  {q : Y ⟶ Z} {c : PointAction H Y}

/-- Projectivity here follows from the finite morphism to the auxiliary projective target. -/
theorem FiniteTorsor.surface (h : FiniteTorsor c q) (up : SurfaceOver Y)
    (r : Z ⟶ R) [IsFinite r.left] [IsProper R.hom]
    (amp : ∃ L : LineBundleClass R.left, L.IsAmple) : SurfaceOver Z := by
  let _ : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
  change RegularSurface k Y.left at up
  have := h.flat
  have := h.surjective
  have := h.finite
  have := h.effective
  have proper : IsProper Z.hom := by rw [← Over.w r]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have reg := regular_of_faithfully_flat q.left up.regular
  have iso : IsIso (q.left ≫ Z.hom).appTop := by
    rw [Over.w]
    exact iso_of_exact up.constants
  have constants := exact_of_iso (k := k) (Y := Z.left) (iso_base_of_epi q.left Z.hom iso)
  obtain ⟨L, a⟩ := amp
  have dim := q.left.topologicalKrullDim_eq_of_isClosedMap_of_surjective q.left.isClosedMap
  exact ⟨regular_integral constants, dim.symm.trans up.dimension, reg.isRegularLocalRing_stalk,
    proper, ⟨_, LinearSystem.ample_inverse r.left a⟩, constants⟩

end Surfaces.Eff
