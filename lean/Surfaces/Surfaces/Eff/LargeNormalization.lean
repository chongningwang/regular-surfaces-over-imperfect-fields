/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistSplit
public import Surfaces.Eff.LargePicard

/-! # Triviality on the normalized field change in large characteristic

Use geometric integrality to retain the original extension of constants
through the normalization. This remembers the map to the fiber product
when we apply the single-power argument.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p] {ω : InvertibleSheaf X} {L : LineBundleClass X}

theorem large_normalized (hp : 5 ≤ p) (th : SurfaceGeometryIn.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (geom : GeometricallyIntegral (X ↘ Spec (.of k))) (line : NumTrivial k X L)
    (w : Witness h p F) (N : NormalizedChange F (Spec.algebraMap k F) (X ↘ Spec (.of k))) :
    pullback (N.π ≫ Extend.fst k F X) L = 1 := by
  have := h.integral
  have := h.regularScheme
  have := w.finite
  have := N.integral
  have := N.normal
  have := N.finite
  have : IsFinite (Spec.algebraMap k F) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let f := N.π ≫ Extend.fst k F X
  obtain ⟨dom, ht⟩ := Frobenius.extension_height h w.height N
  have : IsDominant f := dom
  have : IsFinite f := by unfold f Extend.fst; infer_instance
  obtain ⟨-, -, -, -, uni⟩ := root_factor f
    (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p)) (height_generic f ht)
  let _ : N.Y.Over (Spec (.of F)) := ⟨N.π ≫ Extend.base k F X⟩
  have : IsProper (N.Y ↘ Spec (.of F)) := N.proper
  have := isNoetherian_of_finiteType (N.Y ↘ Spec (.of F))
  have const := Twist.constants N.π rfl (Canonical.generic_mono N) geom
  have comm : f ≫ (X ↘ Spec (.of k)) = (N.Y ↘ Spec (.of F)) ≫ Spec.algebraMap k F := by
    unfold f
    rw [Category.assoc, (Extend.square k F X).w]
    exact (Category.assoc _ _ _).symm
  let b : HeightCover k X p :=
    ⟨F, inferInstance, Spec.algebraMap k F, inferInstance, N.Y, inferInstance,
      N.integral, N.normal, N.proper, const, f, inferInstance, uni, ht, comm⟩
  obtain ⟨D, formula, det, moves⟩ := w.formula N can (by omega)
  have cf : CoverFormula h b (mk ω) D := ⟨formula, det, moves⟩
  have := b.characteristic
  obtain ⟨A, Ω, K, E, min, canS, rep, cycle⟩ := cf.boundary.resolve (th b.F).toResolutionTheory
    (b.dimension h) (b.ample h) b.constants (b.pull h num)
  let m : ResolvedChange h p ω := ⟨b, D, cf, A, min, Ω, canS, K, rep, E, cycle⟩
  exact m.large_pull hp th line

end Surfaces.Eff
