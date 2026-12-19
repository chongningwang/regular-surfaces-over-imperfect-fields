/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FlatSaturation

/-! # An anticanonical basis of at most three sections

If there are three independent sections, the generation of a fiber
twist provides a generic expression for every section. Saturation
at all closed points makes every coefficient constant.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Module

namespace FlatRuling

variable {k : Type u} [Field k] {ι : Type*} [Fintype ι] {A : Model k}
  {r : NegativeRuling k A.X A.K} {D : SchemeWeilDivisor A.X}
  (a : FlatRuling A r) (eff : ∀ t, 0 ≤ D t) (num : NumTrivial k A.X (A.regular.line (A.K + D)))
  (j : CodimensionOnePoint r.B)

include a eff num j

theorem three_span {x : ι → A.X.functionField} (sec : ∀ t, InSystem D (x t))
    (lin : LinearIndependent k x) (three : Fintype.card ι = 3)
    (z : A.X.functionField) (hz : InSystem D z) :
    ∃ u : ι → k, ∑ t, u t • x t = z := by
  obtain ⟨F, c⟩ := curve_pull A.regular r.g (primeDiv j)
  have le : D ≤ F + D := le_add_of_nonneg_left (c.full r.base).effective
  obtain ⟨v, -, eq⟩ := a.triple_spans eff num sec lin three c (hz.mono le)
  have reg (t) (b : CodimensionOnePoint r.B) : 0 ≤ r.B.ord (v t) (b : r.B) := by
    obtain ⟨i, ib⟩ := r.above A.serre b
    have cl : IsClosed {r.g (i : A.X)} := ib.symm ▸ codim_closed k b
    apply a.triple_saturation eff num ib sec lin three
    rw [eq]
    exact OrderGe.of_le (a.order_zero eff (a.orthogonal num) hz cl).ge
  choose u hu using fun t ↦ constant_of_regular (r.base_constants A.regular) (reg t)
  exact ⟨u, (genericSum_constants r.base x u).symm.trans (by rw [funext hu, eq])⟩

theorem short_basis :
    ∃ (n : ℕ) (x : Fin n → A.X.functionField), Fintype.card (Fin n) ≤ 3 ∧
      (∀ t, InSystem D (x t)) ∧ LinearIndependent k x ∧
      ∀ z, InSystem D z → ∃ u : Fin n → k, ∑ t, u t • x t = z := by
  let V := systemSpace k D
  have : Module.Finite k V := surface_system_finite _ A.regular
  have inj := LinearMap.ker_eq_bot.mpr V.subtype_injective
  by_cases high : 3 ≤ finrank k V
  · obtain ⟨y, lin⟩ := exists_linearIndependent_of_le_finrank high
    let x := V.subtype ∘ y
    have independent : LinearIndependent k x := lin.map' _ inj
    have sec (t) : InSystem D (x t) := (mem_systemSpace k _).mp (y t).property
    exact ⟨3, x, by simp, sec, independent, a.three_span eff num j sec independent (by simp)⟩
  let b := finBasis k V
  refine ⟨_, V.subtype ∘ b, by rw [Fintype.card_fin]; omega,
    fun t ↦ (mem_systemSpace k _).mp (b t).property, b.linearIndependent.map' _ inj, ?_⟩
  intro z hz
  let v : V := ⟨z, (mem_systemSpace k _).mpr hz⟩
  refine ⟨b.repr v, ?_⟩
  have e := congrArg V.subtype (b.sum_repr v)
  rwa [map_sum] at e

end FlatRuling

end Surfaces.Eff
