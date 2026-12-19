/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DominantPullback

/-! # Effective divisors and numerical equivalences on a dominant cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.CartierDivisor Surfaces.Red.Canonical

variable {k F : Type u} [Field k] [Field F] {X S : Scheme.{u}}
  [X.Over (Spec (.of k))] [S.Over (Spec (.of F))]
  (h : RegularSurface k X) (s : RegularSurface F S) {D H : SchemeWeilDivisor X}
  {T B : SchemeWeilDivisor S} {e : ℕ}

theorem pull_effective (f : S ⟶ X) [IsDominant f] (eff : ∀ i, 0 ≤ D i) :
    ∃ T, (∀ i, 0 ≤ T i) ∧ s.line T = pullback f (h.line D) := by
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := s.integral
  have := s.proper
  have := s.regularScheme
  have := s.factorial
  have := isNoetherian_of_finiteType (S ↘ Spec (.of F))
  obtain ⟨Q, eq, line⟩ := cartier_line h D
  obtain ⟨P, rep, coeff⟩ := dominant_pullback f Q
  refine ⟨P.toWeilDivisor, fun i ↦ ?_, Additive.ofMul.injective ?_⟩
  · have pos : 0 ≤ Q.toWeilDivisor := by rw [eq]; exact eff
    obtain ⟨a, ha, b, hb⟩ := isEffective_iff_exists.mp
      ((isEffective_iff_toWeilDivisor_nonneg Q).mpr pos) (f i)
    rw [coeff i a ha]
    exact regular_order i ⟨f.stalkMap i b,
      (f.functionFieldMap_algebraMap_stalk i b).symm.trans (congrArg f.functionFieldMap.hom hb)⟩
  rw [← s.line_compat, weilToLineBundleClassHom_toWeilDivisor, rep, line]

theorem pairing_zero_iff :
    h.pairing D = 0 ↔ NumTrivial k X (h.line D) := by
  constructor
  · intro eq
    apply (numTrivial_rows h).mpr
    intro i
    rw [row, h.pairing_comm, eq, LinearMap.zero_apply]
  intro num
  exact LinearMap.ext (numTrivial_pair h num)

variable (f : S ⟶ X) (v : Spec (.of F) ⟶ Spec (.of k)) [IsIntegralHom v]
  (comm : f ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ v)

include comm in
theorem pairing_pull (eq : h.pairing D = 0) (rep : s.line T = pullback f (h.line D)) :
    s.pairing T = 0 := by
  have := h.proper
  have := s.proper
  rw [pairing_zero_iff, rep]
  exact ((pairing_zero_iff h).mp eq).pull f v comm

include comm in
theorem EffectiveMultiple.pull [IsDominant f] (m : EffectiveMultiple h H D e)
    (rep : s.line B = pullback f (h.line H)) : ∃ T, EffectiveMultiple s B T e := by
  obtain ⟨T, eff, eq⟩ := pull_effective h s f m.eff
  refine ⟨T, m.pos, eff, ?_⟩
  have z : h.pairing (D - e • H) = 0 := by rw [map_sub, map_nsmul, m.multiple, sub_self]
  have lift : s.line (T - e • B) = pullback f (h.line (D - e • H)) := by
    rw [line_sub, line_sub, line_nsmul, line_nsmul, eq, rep, div_eq_mul_inv, div_eq_mul_inv,
      pullback_mul, pullback_inv, pullback_pow]
  have a := pairing_pull h s f v comm z lift
  rwa [map_sub, map_nsmul, sub_eq_zero] at a

end Surfaces.Eff
