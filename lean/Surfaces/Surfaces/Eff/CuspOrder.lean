/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryFiber
public import Surfaces.Eff.SimpleRoot

/-! # The exact order of the point difference on the marked cusp
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace Binary

variable {k L : Type u} [Field k] [Field L] [Algebra k L] (D : Binary k)
  (f : D.Chart 0 →ₐ[k] L)

theorem nonnormal (h : D.Parameters) [IsIntegral (Extend k L D.curve)]
    (u : Critical D.e (f (D.x 0))) (v : Critical D.r (f (D.y 0))) :
    ¬ IsNormalScheme (Extend k L D.curve) := by
  intro n
  have := h.curve
  let _ := Extend.over k L D.curve
  obtain ⟨curve, -, -⟩ := curve_change D.constants L
  have := Scheme.IsCurveOver.isNoetherian L (Extend k L D.curve)
  have := TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one L (X := Extend k L D.curve)).le
  have h' := TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion
    (Limits.pullbackSymmetry (D.curve ↘ Spec (.of k)) (Spec.algebraMap k L)).inv
  have : TauCeti.AlgebraicGeometry.IsRegular (SpecOver k L ⊗ D.obj).left := h'
  exact D.fiber_singular f u v (IsLocalRing.closedPoint L) inferInstance

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem critical_power [FiniteDimensional k L]
    (h : D.Parameters) (B : PowerBasis k L)
    (ht : Frobenius.HeightOne p (algebraMap k L))
    (u : Critical D.e (f (D.x 0))) (v : Critical D.r (f (D.y 0)))
    {M : LineBundleClass D.curve} (d : eulerDegree k M = 0) : M ^ p = 1 := by
  have := h.curve
  have := h.regular
  have := extend_integral_simple D.constants B
  exact curve_power_of_change D.constants D.genus_one ht (D.nonnormal f h u v) d

theorem cusp_order (hp : p = 2 ∨ p = 3) {b : k} (h : (cusp b).Parameters) (s t : k)
    (eq : t ^ 2 = s ^ 3 + b) :
    ∃ M : LineBundleClass (cusp b).curve, orderOf M = p := by
  obtain ⟨M, d, ne⟩ := cusp_class b h s t eq
  refine ⟨M, orderOf_eq_prime ?_ ne⟩
  rcases hp with rfl | rfl
  · obtain ⟨K, field, alg, fin, B, ht, e⟩ := simple_root 2 b
    have := charP_of_injective_algebraMap (algebraMap k K).injective 2
    let g := (cusp b).point 0 (0 : K) B.gen (by simpa [cusp] using e)
    refine (cusp b).critical_power g h B ht ⟨by norm_num [cusp], Or.inl ?_⟩
      ⟨by norm_num [cusp], Or.inr (inferInstanceAs (CharP K 2))⟩ d
    exact point_x ..
  · obtain ⟨K, field, alg, fin, B, ht, e⟩ := simple_root 3 (-b)
    have := charP_of_injective_algebraMap (algebraMap k K).injective 3
    let g := (cusp b).point 0 B.gen 0 (by simp [cusp, e])
    refine (cusp b).critical_power g h B ht
      ⟨by norm_num [cusp], Or.inr (inferInstanceAs (CharP K 3))⟩
      ⟨by norm_num [cusp], Or.inl ?_⟩ d
    exact point_y ..

end Binary

end

end Surfaces.Eff
