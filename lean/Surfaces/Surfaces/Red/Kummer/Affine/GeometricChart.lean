/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.SmoothChart

/-! # Reduction to smooth affine surfaces for Red's numerical hypothesis -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {p : ℕ} [ExpChar k p]

include h in
/-- Normalizing the reduced base change along any algebraic extension in odd
exponential characteristic introduces only odd Cartier indices. -/
theorem NormalizedChange.oddCartier {K : Type u} [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K]
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k))) (hp : Odd p) :
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    Kummer.OddCartier N.Y := by
  intro int proper noeth
  have := N.normal
  obtain ⟨Z, iz, fac, q, dom, powers⟩ := Kummer.geometric_stalks hp h N
  exact Kummer.odd_cartier_of_stalks q powers

/-- Square roots of invertible modules on one smooth affine chart suffice.
The roots need no extension data on the boundary. -/
theorem geometricDivisibleOpen_iff_smooth_chart (hp : Odd p) :
    GeometricDivisibleOpen h ↔
      let K := AlgebraicClosure k
      let g := Spec.algebraMap k K
      let N := h.normalizedChange K g
      let f := N.π ≫ pullback.snd (X ↘ Spec (.of k)) g
      ∃ V : N.Y.Opens, IsAffineOpen V ∧ Nonempty V ∧ Smooth (V.ι ≫ f) ∧
        ∀ a : CommRing.Pic Γ(V.toScheme, ⊤), ∃ b, a = b ^ 2 := by
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  let f := N.π ≫ pullback.snd (X ↘ Spec (.of k)) g
  have := N.integral
  have : IsProper f := N.proper
  have := isNoetherian_of_finiteType f
  let : N.Y.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (N.Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  exact Kummer.divisibleOpen_iff_smooth_chart K (N.dimension h) (N.oddCartier h hp)

variable [CharP k p]

/-- The only finiteness input in this reduction concerns coordinate rings of
smooth affine surfaces over the algebraic closure. -/
theorem geometric_squares_of_smooth_affine
    (fin : ∀ (S : Scheme.{u}) [IsAffine S] [IsIntegral S]
      (f : S ⟶ Spec (.of (AlgebraicClosure k))) [Smooth f], topologicalKrullDim S = 2 →
        Finite (CommRing.Pic Γ(S, ⊤) ⧸ (powMonoidHom (α := CommRing.Pic Γ(S, ⊤)) 2).range)) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h := by
  intro hp h
  have prime := (CharP.char_is_prime_or_zero k p).resolve_right (by omega)
  have odd := prime.odd_of_ne_two (by omega)
  let K := AlgebraicClosure k
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  let f := N.π ≫ pullback.snd (X ↘ Spec (.of k)) g
  have := N.integral
  have := N.normal
  have : IsProper f := N.proper
  have := isNoetherian_of_finiteType f
  let : N.Y.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (N.Y ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, le⟩ := N.Y.isBasis_affineOpens.exists_subset_of_mem_open
    f.genericPoint_mem_smoothLocus_of_perfectField f.smoothLocus.isOpen
  let V : N.Y.Opens := U
  have ne : Nonempty V := ⟨⟨_, hx⟩⟩
  have : IsAffine V.toScheme := hu
  have := isIntegral_of_isOpenImmersion V.ι
  have sm : Smooth (V.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ le x.property
  have dv := (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    f V.ι.isOpenEmbedding).trans (N.dimension h)
  exact (Kummer.finite_picard_iff_smooth K (N.dimension h) (N.oddCartier h odd) V hu sm).mpr
    (fin V.toScheme (V.ι ≫ f) dv)

end Surfaces.Red
