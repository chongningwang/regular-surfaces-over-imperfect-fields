/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PowerInvariant
public import Surfaces.Eff.FixedSection
public import Surfaces.Eff.SurfaceQuotient
public import Surfaces.Eff.FourModels

/-! # Regular projective surfaces associated to the four scaling models
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Binary.Model

variable {k : Type u} [Field k] {n : ℕ} [NeZero n] (M : Model k n)
  {A B : Over (Spec (.of k))} {v : A ⟶ B} {d : PointAction (Mu.group k n) A}

/-- The quotient surface, its torsor and its projection to the base curve. -/
theorem surface (h : FiniteTorsor (H := Mu.group k n) d v)
    [IsProper A.hom] [Smooth A.hom] [IsIntegral A.left]
    [IsIso A.hom.appTop] [IsProper B.hom] (dim : topologicalKrullDim A.left = 1)
    (a : ∃ L : LineBundleClass A.left, L.IsAmple)
    (b : ∃ L : LineBundleClass B.left, L.IsAmple) :
    ∃ (Z : Over (Spec (.of k))) (q : A ⊗ M.data.obj ⟶ Z) (f : Z ⟶ B),
      SurfaceOver Z ∧
      FiniteTorsor (H := Mu.group k n) (PointAction.prod (H := Mu.group k n) d M.weights.action) q ∧
      IsPullback q.left (fst A M.data.obj).left f.left v.left := by
  let P := (projectiveLine k).asOver (Spec (.of k))
  have hp : IsProper P.hom := inferInstanceAs (IsProper (projectiveLine k ↘ Spec (.of k)))
  have pr : IsProper (B ⊗ P).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace (projectiveLine k ↘ Spec (.of k))
  have p : ∃ L : LineBundleClass (projectiveLine k), L.IsAmple :=
    ample_of_proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
      (Iso.refl (projectiveLine k))
  obtain ⟨Z, q, r, hr, hq, sq⟩ := FiniteTorsor.associated (H := Mu.group k n)
    (c := M.weights.action) h (Scaling.invariantMap M.data n)
    (fun {_} s y ↦ M.weights.invariant s y)
  refine ⟨Z, q, r ≫ fst B P, ?_, hq, sq⟩
  exact hq.surface (smooth_product M.regular A dim a) r (product_ample B.hom P.hom b p)

end Binary.Model

namespace Binary.Scaling

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {D : Binary k} {n : ℕ} {w : D.Scaling n} {x : D.Chart 0 →ₐ[k] K}

theorem Center.singular (h : w.Center x) (g : K →ₐ[k] L) (p : Spec (.of L)) :
    ¬ IsRegularLocalRing ((SpecOver k L ⊗ D.obj).left.presheaf.stalk
      ((lift (𝟙 _) (specMap g ≫ D.atChart 0 x)).left p)) := by
  rw [comp_atChart]
  exact D.fiber_singular _ (h.map g).1 (h.map g).2.1 p

end Binary.Scaling

end Surfaces.Eff
