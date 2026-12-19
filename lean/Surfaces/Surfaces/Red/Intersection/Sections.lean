/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.RiemannRoch
public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial

/-! # Divisor classes of sections and the effectivity alternative in Riemann–Roch -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

include h in
theorem factorial (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  have := h.regularScheme
  exact IsRegular.uniqueFactorizationMonoid_stalk x (h.bound x)

theorem line_compat [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] (D : SchemeWeilDivisor X) :
    weilToLineBundleClassHom X D = Additive.ofMul (h.line D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E ih jh => rw [map_add, h.line_add, ih, jh, ofMul_mul]
  | single i n =>
    rw [weilToLineBundleClassHom_single]
    apply Additive.toMul.injective
    by_cases hn : n = 0 <;> simp [line, hn]

theorem line_surjective : Function.Surjective h.line := by
  have := h.integral
  have := h.proper
  have := h.factorial
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  intro a
  obtain ⟨D, eq⟩ := weilToLineBundleClassHom_surjective (X := X) (Additive.ofMul a)
  rw [h.line_compat] at eq
  exact ⟨D, Additive.ofMul.injective eq⟩

theorem pairing_congr {D E : SchemeWeilDivisor X} (eq : h.line D = h.line E)
    (B : SchemeWeilDivisor X) : h.pairing D B = h.pairing E B := by
  have e : h.pairing.flip D = h.pairing.flip E := by
    ext i
    change h.pairing (Finsupp.single i 1) D = h.pairing (Finsupp.single i 1) E
    let _ := curveOver k i
    rw [h.pairing_eq_degree, h.pairing_eq_degree, eq]
  rw [h.pairing_comm D, h.pairing_comm E]
  exact DFunLike.congr_fun e B

/-- Produce an actual effective Weil divisor on X from a nonzero global section. -/
theorem divisor_of_nonzero (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    ∃ D : SchemeWeilDivisor X, (∀ i, 0 ≤ D i) ∧ h.line D = LineBundleClass.mk L := by
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := h.factorial
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨I, hI, rep⟩ := L.exists_isEffectiveCartier_of_ne_zero s hs
  let D := hI.toCartierDivisor
  refine ⟨D.toWeilDivisor, (isEffective_iff_toWeilDivisor_nonneg D).mp
    hI.isEffective_toCartierDivisor, ?_⟩
  apply Additive.ofMul.injective
  rw [← h.line_compat, weilToLineBundleClassHom_toWeilDivisor,
    hI.toLineBundleClass_toCartierDivisor,
    rep, inv_inv]

theorem divisor_of_section (L : InvertibleSheaf X)
    (pos : 0 < Module.finrank k (Scheme.Modules.Cohomology L.obj 0)) :
    ∃ D : SchemeWeilDivisor X, (∀ i, 0 ≤ D i) ∧ h.line D = LineBundleClass.mk L := by
  rw [Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections] at pos
  have : Nontrivial Γ(L.obj, ⊤) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(L.obj, ⊤))
  exact h.divisor_of_nonzero L s hs

/-- Positive Euler characteristic forces an effective representative on one side
of Serre duality. -/
theorem effective_or_dual {K : SchemeWeilDivisor X} (dual : SerreRanks k (h.line K))
    (D : SchemeWeilDivisor X) (pos : 0 < chi k (h.line D)) :
    ∃ E : SchemeWeilDivisor X, (∀ i, 0 ≤ E i) ∧
      (h.line E = h.line D ∨ h.line E = h.line (K - D)) := by
  obtain ⟨L, eq⟩ := LineBundleClass.mk_surjective (h.line D)
  obtain ⟨M, eq'⟩ := LineBundleClass.mk_surjective (h.line (K - D))
  have sym := dual L M (by rw [eq, eq', ← h.line_add, add_sub_cancel]) 2 le_rfl
  rw [← eq, chi, LineBundleClass.eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_two, sym] at pos
  change 0 < (Module.finrank k (Scheme.Modules.Cohomology L.obj 0) : ℤ) -
    Module.finrank k (Scheme.Modules.Cohomology L.obj 1) +
    1 * Module.finrank k (Scheme.Modules.Cohomology M.obj 0) at pos
  rw [one_mul] at pos
  by_cases hs : 0 < Module.finrank k (Scheme.Modules.Cohomology L.obj 0)
  · obtain ⟨E, he, rep⟩ := h.divisor_of_section L hs
    exact ⟨E, he, Or.inl (rep.trans eq)⟩
  obtain ⟨E, he, rep⟩ := h.divisor_of_section M (by omega)
  exact ⟨E, he, Or.inr (rep.trans eq')⟩

end Surfaces.Red.RegularSurface
