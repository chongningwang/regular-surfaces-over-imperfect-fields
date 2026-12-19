/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.OddCartier
public import Surfaces.Red.Kummer.Affine.OddQuotient

/-! # Testing the full Chow group on a nonempty open -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

/-- Every Weil divisor has an odd multiple represented by a Cartier divisor. -/
@[expose] def OddCartier (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] : Prop :=
  ∀ D : SchemeWeilDivisor X, ∃ n : ℕ, Odd n ∧
    ∃ E : Scheme.CartierDivisor X, E.toWeilDivisor = n • D

variable {X U : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  (dim : topologicalKrullDim X = 2)

theorem OddCartier.multiple (h : OddCartier X) (b : ChowGroup X 1) :
    ∃ n : ℕ, Odd n ∧ ∃ a, picardCycle k dim a = n • b := by
  obtain ⟨c, rfl⟩ := (classGroupEquivChowGroup k (n := 2) dim).surjective b
  obtain ⟨D, rfl⟩ := (WeilDivisor.OrderSystem.ofScheme X).divisorClass_surjective c
  obtain ⟨n, hn, E, he⟩ := h D
  refine ⟨n, hn, classGroupAddEquivLineBundleClass X (divisorClass E), ?_⟩
  rw [picardCycle_cartier, he, map_nsmul, map_nsmul]

/-- On a normal surface with odd Cartier indices the Picard and Weil class
groups agree modulo doubles. -/
def picardChowTwo [IsNormalScheme X] (h : OddCartier X) :
    ModN (Additive (LineBundleClass X)) 2 ≃+ ModN (ChowGroup X 1) 2 :=
  oddQuotientEquiv _ (picardCycle_injective k dim) (h.multiple k dim)

variable [IsLocallyNoetherian U] (j : U ⟶ X) [IsOpenImmersion j]

/-- Even when restriction misses some classes, its image gives the entire
group modulo doubles, with no extra kernel. -/
def restrictedChowTwo (h : OddCartier X) :
    ModN (restrictedCycle k dim j).range 2 ≃+ ModN (ChowGroup U 1) 2 := by
  apply oddQuotientEquiv _ (restrictedCycle k dim j).range.subtype_injective
  intro b
  obtain ⟨c, rfl⟩ := ChowGroup.restrict_surjective k j b
  obtain ⟨n, hn, a, ha⟩ := h.multiple k dim c
  refine ⟨n, hn, (restrictedCycle k dim j).rangeRestrict a, ?_⟩
  change restrictedCycle k dim j a = _
  rw [restrictedCycle_apply, ha, map_nsmul]

include k dim j in
theorem finite_picard_iff_chow [Nonempty U] [IsNormalScheme X] (h : OddCartier X) :
    Finite (LineBundleClass X ⧸ (powMonoidHom (α := LineBundleClass X) 2).range) ↔
      Finite (ModN (ChowGroup U 1) 2) :=
  (finite_picard_iff_restricted k dim j).trans
    (finiteDoubles_iff.trans (restrictedChowTwo k dim j h).toEquiv.finite_iff)

theorem divisible_iff_chow (h : OddCartier X) :
    (∀ x, ∃ y, restrictedCycle k dim j x = 2 • restrictedCycle k dim j y) ↔
      ∀ a : ChowGroup U 1, ∃ b, a = 2 • b := by
  let f := restrictedCycle k dim j
  rw [← subsingleton_modTwo_iff, ← (restrictedChowTwo k dim j h).toEquiv.subsingleton_congr,
    subsingleton_modTwo_iff]
  constructor
  · rintro half ⟨_, x, rfl⟩
    obtain ⟨y, hy⟩ := half x
    exact ⟨f.rangeRestrict y, Subtype.ext hy⟩
  · intro half x
    obtain ⟨⟨_, y, rfl⟩, eq⟩ := half (f.rangeRestrict x)
    exact ⟨y, congrArg Subtype.val eq⟩

theorem divisibleOpen_iff_chow (h : OddCartier X) :
    HasDivisibleOpen k dim ↔ ∃ V : X.Opens, IsAffineOpen V ∧ Nonempty V ∧
      ∀ a : ChowGroup V 1, ∃ b, a = 2 • b := by
  unfold HasDivisibleOpen
  exact exists_congr fun V ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    divisible_iff_chow k dim V.ι h

end Surfaces.Red.Kummer
