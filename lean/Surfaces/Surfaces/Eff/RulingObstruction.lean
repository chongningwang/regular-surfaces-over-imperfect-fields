/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HorizontalIndex

/-! # Excluding the ruling in large characteristic

Over a separably closed field, every closed point has degree a power
of the characteristic. In odd characteristic the adjunction obstruction
therefore applies to any whole fiber found in the moving boundary.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {B X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {p : ℕ} {ω : InvertibleSheaf X}

theorem HeightCover.separably_closed [IsSepClosed k] (b : HeightCover k X p) :
    IsSepClosed b.F := by
  let _ := (Spec.preimage b.v).hom.toAlgebra
  have eq : Spec.algebraMap k b.F = b.v := Spec.map_preimage b.v
  have : IsFinite (Spec.algebraMap k b.F) := eq.symm ▸ b.finiteBase
  have : Module.Finite k b.F := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp this)
  exact Algebra.IsAlgebraic.isSepClosed (F := k)

theorem residue_odd [IsSepClosed k] [ExpChar k p] (odd : Odd p)
    [B.Over (Spec (.of k))] [B.IsCurveOver k] {b : B} (cl : IsClosed {b}) :
    Odd ((B ↘ Spec (.of k)).residueDegree b : ℤ) := by
  have nz := (B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl
  rw [Scheme.Hom.residueDegree_eq_finrank, ← Scheme.residueFieldBaseAlgebra_eq_compHom k] at nz ⊢
  have := FiniteDimensional.of_finrank_pos (Nat.pos_of_ne_zero nz)
  obtain ⟨n, eq⟩ := IsPurelyInseparable.finrank_eq_pow k (B.residueField b) p
  rw [Int.odd_natCast, eq]
  exact odd.pow

namespace ResolvedChange

variable (m : ResolvedChange h p ω) [Fact p.Prime] [CharP k p] [IsSepClosed k]

theorem exclude_ruling (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) (hp : 7 ≤ p)
    (r : NegativeRuling m.b.F m.A.Y m.K) : False := by
  have := m.A.regular.integral
  have := m.b.characteristic
  have := m.b.separably_closed
  have c := m.cycle
  have odd := (Fact.out (p := p.Prime)).odd_of_ne_two (by omega)
  obtain ⟨P, rep, ⟨i, neg⟩, le⟩ := m.moving bad
  have vert := vertical_small r.g (Finsupp.le_def.mp (negPart_nonneg P)) le
    (by rw [c.total_degree r]; omega)
  obtain ⟨F, f, sub, cl⟩ := whole_fiber r c.theory rep neg vert
  have bound := (nsmul_le_nsmul_right sub (p - 1)).trans le
  obtain ⟨W, exc, flat⟩ := cleared_transform m.A.regular m.A.σ
    (m.b.cartier h (by omega)) F
  have amp := m.b.ample h
  have eff := cleared_effective amp f.nef exc flat
  have dom := cleared_dominates amp c bound exc flat
  exact odd_fiber_obstruction c odd f (residue_odd odd cl) exc flat
    (cleared_degree c r hp f bound eff flat dom)

end ResolvedChange

end Surfaces.Eff
