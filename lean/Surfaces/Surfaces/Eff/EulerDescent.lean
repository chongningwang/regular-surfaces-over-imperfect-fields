/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PullMultiples
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! # Two numerical tests in terms of Euler characteristics

Second differences test a line bundle against all classes. Serre duality
identifies vanishing of the canonical functional with symmetry under
inversion. Both tests descend under arbitrary field extension.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

namespace FieldLimit

variable {X Y : Scheme.{u}} {k K : Type u} [Field k] [Field K]
  [X.Over (Spec (.of K))] [Y.Over (Spec (.of k))]

theorem num_test (h : RegularSurface k Y) (L : LineBundleClass Y) :
    NumTrivial k Y L ↔ ∀ M, chi k (M * L) - chi k L =
      chi k M - chi k (1 : LineBundleClass Y) := by
  obtain ⟨D, rfl⟩ := h.line_surjective L
  rw [← pairing_zero_iff h, LinearMap.ext_iff]
  constructor
  · intro pair M
    obtain ⟨T, rfl⟩ := h.line_surjective M
    rw [← h.line_add, h.chi_pairing h.cohomologyBounds, pair, LinearMap.zero_apply, add_zero]
  intro eq T
  specialize eq (h.line T)
  rw [← h.line_add, h.chi_pairing h.cohomologyBounds] at eq
  exact add_left_cancel (eq.trans (add_zero _).symm)

theorem canonical_test (h : RegularSurface k Y) {ω : InvertibleSheaf Y}
    (can : IsCanonical k Y ω) :
    NumTrivial k Y (mk ω) ↔ ∀ L : LineBundleClass Y, chi k L⁻¹ = chi k L := by
  have dual := h.serreRanks can
  have a : chi k (mk ω) = chi k (1 : LineBundleClass Y) :=
    chi_dual dual (mul_one _)
  have b (M : LineBundleClass Y) : chi k (M * mk ω) = chi k M⁻¹ :=
    chi_dual dual (by rw [mul_comm M, mul_inv_cancel_right])
  simp only [num_test h, b, a, sub_left_inj]

variable [Algebra k K] {g : X ⟶ Y}
  (q : IsPullback g (X ↘ Spec (.of K)) (Y ↘ Spec (.of k)) (Spec.algebraMap k K))

include q

theorem euler [IsProper (Y ↘ Spec (.of k))] (L : LineBundleClass Y) :
    chi K (pullback g L) = chi k L := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨M, rfl⟩ := mk_surjective L
  rw [pullback_mk, chi, chi, eulerCharBelow_mk, eulerCharBelow_mk,
    InvertibleSheaf.pullback_obj_obj]
  exact eulerCharBelow_pullback_eq_of_isPullback q M.obj 3

theorem numerical (h : RegularSurface K X) (s : RegularSurface k Y)
    {L : LineBundleClass Y} (num : NumTrivial K X (pullback g L)) : NumTrivial k Y L := by
  have := s.proper
  apply (num_test s _).mpr
  intro M
  have test := (num_test h _).mp num (pullback g M)
  rwa [← pullback_mul, ← pullback_one g, euler q, euler q, euler q, euler q] at test

theorem canonical (h : RegularSurface K X) (s : RegularSurface k Y)
    {ω : InvertibleSheaf X} {Ω : InvertibleSheaf Y}
    (can : IsCanonical K X ω) (can' : IsCanonical k Y Ω)
    (num : NumTrivial K X (mk ω)) : NumTrivial k Y (mk Ω) := by
  have := s.proper
  apply (canonical_test s can').mpr
  intro M
  have test := (canonical_test h can).mp num (pullback g M)
  rwa [← pullback_inv, euler q, euler q] at test

end FieldLimit

end Surfaces.Eff
