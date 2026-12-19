/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FirstBlowup
public import Surfaces.Eff.Numerical

/-! # Uniqueness of a regular model with numerically trivial canonical class

On any regular model over such a surface, every prime of negative
canonical degree is contracted. Apply this to the two projections from
a resolution of the graph and cancel a last blowup on both sides.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

namespace MinimalMap

variable {k : Type u} [Field k] {A : Model k} {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  (th : ResolutionTheory k) (first : FirstBlowup k) (h : RegularSurface k Y)
  {ω : InvertibleSheaf Y} (can : IsCanonical k Y ω) (num : NumTrivial k Y (mk ω))

include th h can num

theorem iso_degree (src : CanonicalModel A)
    (p : A.X ⟶ Y) [IsIso p] [p.IsOver (Spec (.of k))] (i : CodimensionOnePoint A.X) :
    row A.regular i A.K = 0 := by
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := A.regular.proper
  obtain ⟨Ω, dual, rep⟩ := src
  let R : Desingularization (Y ↘ Spec (.of k)) :=
    ⟨A.X, A.over, A.regular, p, inferInstance, HomIsOver.comp_over⟩
  obtain ⟨E, supp, formula⟩ := WeilRestriction.cartier th.restrict R ω Ω can dual
  have zero : E = 0 := by
    ext j
    apply Finsupp.notMem_support_iff.mp
    intro mem
    have cl : IsClosed {p (j : A.X)} := supp j mem
    apply A.regular.prime_not_closed j
    have eq : p ⁻¹' {p (j : A.X)} = {(j : A.X)} := by
      ext x
      exact p.homeomorph.injective.eq_iff
    rw [← eq]
    exact cl.preimage p.continuous
  rw [zero, R.regular.line_zero, mul_one] at formula
  apply (numTrivial_rows A.regular).mp _ i
  rw [rep, formula]
  exact num.pull p (𝟙 _) (by rw [Category.comp_id, HomIsOver.comp_over]; rfl)

include first

theorem negative_contracted {A : Model k} (src : CanonicalModel A)
    (p : A.X ⟶ Y) [IsModification p] [p.IsOver (Spec (.of k))]
    (i : CodimensionOnePoint A.X) (neg : row A.regular i A.K < 0) :
    IsClosed {p (i : A.X)} := by
  by_cases iso : IsIso p
  · exact (neg.ne (iso_degree th h can num src p i)).elim
  obtain ⟨B, s, r, canB, -, cl, m, o, fac, lt⟩ := remove h p th first src iso
  rcases s.data.cover i with rfl | ⟨j, rfl⟩
  · exact cl
  rw [← fac, Scheme.Hom.comp_apply, (s.data.image j).generic]
  exact negative_contracted canB r j (negative_image s j neg)
termination_by exceptionalCount p
decreasing_by exact lt

theorem comparison {A : Model k} (src : CanonicalModel A)
    (p q : A.X ⟶ Y) [IsModification p] [p.IsOver (Spec (.of k))]
    [IsModification q] [q.IsOver (Spec (.of k))] :
    ∃ g : Y ⟶ Y, p ≫ g = q ∧ g ≫ Y ↘ Spec (.of k) = Y ↘ Spec (.of k) := by
  by_cases iso : IsIso p
  · refine ⟨inv p ≫ q, IsIso.hom_inv_id_assoc _ _, ?_⟩
    rw [Category.assoc, IsIso.inv_comp_eq, HomIsOver.comp_over, HomIsOver.comp_over]
  have := h.proper
  obtain ⟨B, s, r, canB, fibers, -, m, o, fac, lt⟩ := remove h p th first src iso
  have cl := negative_contracted th first h can num src q _ (step_negative s)
  obtain ⟨t, mt, ot, fac'⟩ := descend q s fibers cl
  obtain ⟨g, e, w⟩ := comparison canB r t
  exact ⟨g, by rw [← fac, Category.assoc, e, fac'], w⟩
termination_by exceptionalCount p
decreasing_by exact lt

end MinimalMap

end Surfaces.Eff
