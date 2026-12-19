/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RulingStep
public import Surfaces.Eff.VerticalCycle

/-! # Fibers on a relatively minimal ruling

A component of nonnegative square cannot meet another component
of the same fiber. Every fiber contains a component of negative
canonical degree, so absence of contractible vertical primes
forces the fiber to be irreducible.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K D F : SchemeWeilDivisor X}

theorem Linked.isolated (conn : Linked h F) (eff : ∀ i, 0 ≤ F i)
    {j : CodimensionOnePoint X} (mem : j ∈ F.support)
    (flat : row h j F = 0) (self : 0 ≤ h.entry j j) :
    ∀ i ∈ F.support, i = j := by
  have nn (i) (_ : i ∈ F.support) : 0 ≤ F i * h.entry i j := by
    refine mul_nonneg (eff i) ?_
    by_cases e : i = j
    · exact e.symm ▸ self
    exact (h.entry_facts e).2
  rw [row_eq_sum] at flat
  have z (i) (hi : i ∈ F.support) : h.entry i j = 0 :=
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).mp flat i hi)).resolve_left
      (Finsupp.mem_support_iff.mp hi)
  have aux (a : F.support) : a.val = j := by
    induction conn ⟨j, mem⟩ a with
    | refl => rfl
    | @tail a b _ edge ih =>
      rw [ih, h.entry_comm, z b b.property] at edge
      exact (lt_irrefl _ edge).elim
  exact fun i hi ↦ aux ⟨i, hi⟩

/-- No vertical prime can be blown down by the negative curve criterion. -/
@[expose] def RelMinimal (h : RegularSurface k X) (r : NegativeRuling k X K) : Prop :=
  ∀ i : CodimensionOnePoint X, IsClosed {r.g (i : X)} →
    row h i K < 0 → 0 ≤ h.entry i i

namespace RelMinimal

variable {r : NegativeRuling k X K} (a : RelMinimal h r)

include a

theorem prime {i : CodimensionOnePoint X} (cl : IsClosed {r.g (i : X)}) :
    row h i K < 0 ∧ 0 ≤ h.entry i i ∧
    ∀ j : CodimensionOnePoint X, r.g (j : X) = r.g (i : X) → j = i := by
  obtain ⟨F, M, rep, deg, eff, supp, conn, -⟩ := closed_fiber h cl (r.connected _ cl)
  have neg : h.pairing F K < 0 := by
    have nz := (r.B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl
    rw [h.pairing_comm, fiber_pairing h r.base rep, deg]
    exact mul_neg_of_neg_of_pos r.negative (Int.natCast_pos.mpr (Nat.pos_of_ne_zero nz))
  obtain ⟨j, hj, low⟩ : ∃ j ∈ F.support, row h j K < 0 := by
    by_contra! bad
    rw [expand_left] at neg
    exact neg.not_ge (Finset.sum_nonneg fun j hj ↦ mul_nonneg (eff j) (bad j hj))
  have closed : IsClosed {r.g (j : X)} := ((supp j).mp hj).symm ▸ cl
  have sq := a j closed low
  have single := conn.isolated eff hj (flat_vertical h r.base closed rep) sq
  obtain rfl := single i ((supp i).mpr rfl)
  exact ⟨low, sq, fun l hl ↦ single l ((supp l).mpr hl)⟩

theorem vertical (eff : ∀ i, 0 ≤ D i) (deg : fiberDegree r.g D = 0) :
    (∀ i, 0 ≤ row h i D) ∧ (D ≠ 0 → h.pairing D K < 0) := by
  have p (i) (hi : i ∈ D.support) :=
    a.prime (closed_of_fiberDegree_zero h r.base r.ample eff deg hi)
  constructor
  · intro i
    rw [row_eq_sum]
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (eff j)
    by_cases e : j = i
    · subst i
      exact (p j hj).2.1
    exact (h.entry_facts e).2
  intro ne
  rw [expand_left]
  refine Finset.sum_neg (fun i hi ↦ ?_) (Finsupp.support_nonempty_iff.mpr ne)
  exact mul_neg_of_pos_of_neg ((eff i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm) (p i hi).1

end RelMinimal

end Surfaces.Eff
