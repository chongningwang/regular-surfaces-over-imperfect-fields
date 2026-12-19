/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Pencils.LineComponents
public import Surfaces.Red.Kummer.ClassGroups.CurveNormalization

/-! # A pencil on one principal open suffices -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] [IsDomain A]

/-- It is enough that the parameter is regular on a dense principal chart. -/
@[expose] def OpenPencils (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A]
    [IsRegularRing A], ringKrullDim A = 2 →
      ∃ d : A, d ≠ 0 ∧ ∃ t : Localization.Away d, GoodPencil k t

theorem ParallelLines.openPencils (test : ParallelLines k) : OpenPencils k := by
  intro R _ _ _ _ _ dim
  obtain ⟨d, hd, alg, tower, et⟩ := plane_chart k R dim
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  exact ⟨d, hd, test.pencil (Localization.Away d)⟩

theorem LineFibers.openPencils (test : LineFibers k) : OpenPencils k :=
  test.parallel.openPencils

omit [IsAlgClosed k] in
theorem SurfacePencils.openPencils (pick : SurfacePencils k) : OpenPencils k := by
  intro R _ _ _ _ _ dim
  obtain ⟨t, ht⟩ := pick R dim
  let B := Localization.Away (1 : R)
  refine ⟨1, one_ne_zero, algebraMap R B t, ?_⟩
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors (one_ne_zero : (1 : R) ≠ 0)
  exact GoodPencil.localize B (.powers (1 : R)) nz ht

/-- The omitted divisor contributes only finitely many height-one primes. -/
theorem exceptional_powers {A : Type u} [CommRing A] [IsDomain A] {d : A} (hd : d ≠ 0) :
    FiniteExceptional (.powers d) := by
  refine ⟨{d}, Set.finite_singleton _, by simpa using hd, fun P hp _ meet ↦ ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, mem⟩ := Set.not_disjoint_iff.mp meet
  exact ⟨d, hp.mem_of_pow_mem n mem, .inl rfl⟩

theorem OpenPencils.finite [IsRegularRing A] (pick : OpenPencils k) (fin : CurveClasses k)
    (dim : ringKrullDim A = 2) :
    Finite (CommRing.Pic A ⧸ (powMonoidHom (α := CommRing.Pic A) 2).range) := by
  obtain ⟨d, hd, t, ht⟩ := pick A dim
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors hd
  have := IsLocalization.isDomain_localization nz
  have : Algebra.FinitePresentation A (Localization.Away d) :=
    IsLocalization.Away.finitePresentation d
  have : Algebra.FiniteType k (Localization.Away d) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have bound := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans_le dim.le
  apply (finite_picard_iff_localization bound _ nz (exceptional_powers hd)).mpr
  exact ht.finite_of_curve ((TauCeti.ringKrullDim_localization_away k hd _).trans_le dim.le) fin

end Surfaces.Red.Kummer
