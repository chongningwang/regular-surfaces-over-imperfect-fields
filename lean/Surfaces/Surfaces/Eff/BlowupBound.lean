/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupCompare

/-! # Strict descent on the exceptional fibre of a point blowup -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace Surfaces.Eff.QuadraticTransform

universe u

variable {X Y : Scheme.{u}} {g : X ⟶ Y} {y : Y} {x z : Y.presheaf.stalk y}
  {I : Y.IdealSheafData} {n : ℕ}

/-- Points over y where the extended ideal still needs principalization. -/
@[expose] def Above (g : X ⟶ Y) (I : Y.IdealSheafData) (y : Y) : Set X :=
  {w | g w = y ∧ ¬ ((I.comap g).stalkIdeal w).IsPrincipal}

private theorem transfer {A B : Type*} [CommRing A] [CommRing B] {J : Ideal A} {K : Ideal B}
    (bad : ¬ J.IsPrincipal) (h : Bound K n) (e : A ≃+* B) (eq : J.map e.toRingHom = K) :
    (¬ K.IsPrincipal) ∧ Bound J n := by
  subst K
  refine ⟨fun hp ↦ bad ?_, Bound.descend e.bijective h⟩
  have b : (((J.map e.toRingHom).map e.symm.toRingHom).IsPrincipal) := inferInstance
  rw [Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
    RingHom.ext fun r ↦ e.symm_apply_apply r, Ideal.map_id] at b
  exact b

private theorem chart_bad [IsNoetherianRing (Y.presheaf.stalk y)]
    (gen : maximalIdeal (Y.presheaf.stalk y) = Ideal.span {x, z})
    (c : LocalChart g y x) (h : Bound (I.stalkIdeal y) (n + 1))
    (bad : ¬ (I.stalkIdeal y).IsPrincipal) :
    (c.j ⁻¹' Above g I y).Finite ∧ ∀ p : PrimeSpectrum (Chart x), c.j p ∈ Above g I y →
      IsClosed {p} ∧ Bound ((I.comap g).stalkIdeal (c.j p)) n := by
  have nz : I.stalkIdeal y ≠ ⊥ := by
    intro e
    apply bad
    rw [e]
    infer_instance
  obtain ⟨T, fin, cl, -, bound⟩ := h.chart nz bad gen
  have aux (p : PrimeSpectrum (Chart x)) (hp : c.j p ∈ Above g I y) :
      p ∈ T ∧ Bound ((I.comap g).stalkIdeal (c.j p)) n := by
    obtain ⟨e, eq⟩ := c.compare p hp.1 I
    have ⟨l, r⟩ := bound p
    have pair := transfer hp.2 l e eq
    exact ⟨not_not.mp (mt r pair.1), pair.2⟩
  exact ⟨fin.subset fun p hp ↦ (aux p hp).1,
    fun p hp ↦ ⟨cl p (aux p hp).1, (aux p hp).2⟩⟩

private theorem chart_closed (c : LocalChart g y x)
    (cl : ∀ p : PrimeSpectrum (Chart x), c.j p ∈ Above g I y → IsClosed {p})
    {w v : X} (hw : w ∈ Above g I y) (sp : w ⤳ v) (hv : v ∈ Set.range c.j) : v = w := by
  obtain ⟨q, rfl⟩ := hv
  obtain ⟨p, s, rfl⟩ := Flat.generalizingMap c.j sp
  have closed := cl p hw
  have mem := specializes_iff_mem_closure.mp s
  exact congrArg c.j (show q = p from closed.closure_eq.le mem)

/-- A single scheme blowup replaces a nonprincipal center by finitely many
closed points with strictly smaller residual colength bound. Both charts
contribute to one set, including their overlap only once. -/
theorem point_drop (y : Y) (cl : IsClosed {y}) [IsRegularLocalRing (Y.presheaf.stalk y)]
    (dim : ringKrullDim (Y.presheaf.stalk y) = 2)
    (h : Bound (I.stalkIdeal y) (n + 1)) (bad : ¬ (I.stalkIdeal y).IsPrincipal) :
    let g := (Y.fromSpecResidueField y).ker.blowupToBase
    (Above g I y).Finite ∧ ∀ w ∈ Above g I y,
      IsClosed {w} ∧ Bound ((I.comap g).stalkIdeal w) n := by
  intro g
  obtain ⟨a, b, gen⟩ := TauCeti.IsRegularLocalRing.exists_span_pair_eq_maximalIdeal dim
  obtain ⟨c, d, cover⟩ := point_charts y cl gen.symm
  obtain ⟨fc, hc⟩ := chart_bad gen.symm c h bad
  obtain ⟨fd, hd⟩ := chart_bad (by rw [Set.pair_comm]; exact gen.symm :
    maximalIdeal (Y.presheaf.stalk y) = Ideal.span {b, a}) d h bad
  constructor
  · apply ((fc.image c.j).union (fd.image d.j)).subset
    intro w hw
    rcases cover w hw.1 with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨p, hw, rfl⟩
    · exact Or.inr ⟨p, hw, rfl⟩
  intro w hw
  constructor
  · apply isClosed_of_closure_subset
    intro v hv
    have sp := specializes_iff_mem_closure.mpr hv
    have m := specializes_iff_mem_closure.mp (sp.map g.continuous)
    rw [hw.1, cl.closure_eq] at m
    rcases cover v m with m | m
    · exact chart_closed c (fun p hp ↦ (hc p hp).1) hw sp m
    · exact chart_closed d (fun p hp ↦ (hd p hp).1) hw sp m
  rcases cover w hw.1 with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact (hc p hw).2
  · exact (hd p hw).2

end Surfaces.Eff.QuadraticTransform
