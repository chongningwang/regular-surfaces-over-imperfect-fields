/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TransversePencil
public import Surfaces.Eff.PowerPencil

/-! # Descending a transverse pencil to a separably closed field

Transversality is tested by a point lying over a closed member of the
pencil whose image under the other map is not closed. This condition
survives both Frobenius and Stein factorization.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k K : Type u} [Field k] [Field K] {X Y P : Scheme.{u}}
  [X.Over (Spec (.of k))] {π : P ⟶ Spec (.of k)} {a : X ⟶ P}

theorem stein_transverse (stein : SteinCurve k) (h : RegularSurface k X)
    (A : Albanese k X π a) (f : X ⟶ projectiveLine k)
    (over : f ≫ projectiveLine k ↘ Spec (.of k) = X ↘ Spec (.of k))
    (nc : ¬ (Set.range f).Subsingleton)
    {x : X} (cl : IsClosed {f x}) (open_image : ¬ IsClosed {a x}) :
    Nonempty (TransversePencil k a) := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := A.target.1
  have : f.IsOver (Spec (.of k)) := ⟨over⟩
  have dim : topologicalKrullDim (projectiveLine k) + 1 ≤ 2 := by
    rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k]
    norm_num
  obtain ⟨B, o, g, d, curve, normal, amp, base, contr, conn, fac⟩ := stein f dim nc
  have cg : IsClosed {g x} := by
    apply Scheme.isClosed_singleton_of_ne_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
    intro e
    apply nc
    have same (z : X) : f z = f x := by
      rw [← fac, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e]
      rw [← fac, Scheme.Hom.comp_apply, e] at cl
      exact ((genericPoint_specializes _).map d.continuous).mem_closed cl rfl
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact (same s).trans (same t).symm
  refine ⟨⟨⟨B, o, curve, normal, amp, g, base, contr, conn⟩, fun v eq ↦ ?_⟩⟩
  have w : v ≫ π = B ↘ Spec (.of k) := by
    rw [← cancel_epi g, ← Category.assoc, eq, A.overBase, base]
  have : IsProper (v ≫ π) := by rw [w]; infer_instance
  have := IsProper.of_comp v π
  apply open_image
  rw [← eq, Scheme.Hom.comp_apply]
  simpa using v.isClosedMap _ cg

theorem geometric_pencil [IsSepClosed k] [Algebra k K] [Algebra.IsAlgebraic k K]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (stein : SteinCurve k) (h : RegularSurface k X) (A : Albanese k X π a)
    {y : Y ⟶ X} {s : Y ⟶ Spec (.of K)}
    (sq : IsPullback y s (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    (q : Y ⟶ projectiveLine K) [Surjective q]
    (over : q ≫ projectiveLine K ↘ Spec (.of K) = s)
    {z : Y} (cl : IsClosed {q z}) (open_image : ¬ IsClosed {a (y z)}) :
    Nonempty (TransversePencil k a) := by
  have := h.proper
  let l := projectiveLine.baseChangeProjection k K
  have t : IsPullback l (projectiveLine K ↘ Spec (.of K)) (projectiveLine k ↘ Spec (.of k))
      (Spec.algebraMap k K) := projectiveLine.isPullback_baseChangeProjection k K
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom l := MorphismProperty.of_isPullback t.flip inferInstance
  have : Surjective l := MorphismProperty.of_isPullback t.flip inferInstance
  have w : (q ≫ l) ≫ projectiveLine k ↘ Spec (.of k) = y ≫ X ↘ Spec (.of k) := by
    rw [Category.assoc, t.w, ← Category.assoc, over, sq.w]
  have closed : IsClosed {(q ≫ l) z} := by
    rw [Scheme.Hom.comp_apply]
    simpa using l.isClosedMap _ cl
  have nc : ¬ (Set.range (q ≫ l)).Subsingleton := by
    rw [Set.range_eq_univ.mpr (q ≫ l).surjective, Set.subsingleton_univ_iff]
    intro hsub
    have zero := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr hsub
    rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at zero
    contradiction
  obtain ⟨g, hg, clg, ng⟩ := descend_line (p := p) sq (q ≫ l) w z closed nc
  exact stein_transverse stein h A g hg ng clg open_image

end Surfaces.Eff
