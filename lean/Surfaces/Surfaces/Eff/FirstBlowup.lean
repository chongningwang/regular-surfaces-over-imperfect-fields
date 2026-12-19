/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowdownStep
public import Surfaces.Eff.BlowdownTest
public import Surfaces.Eff.IndexTransport

/-! # Contracting a last point blowup of a modification

Only the existence of a last exceptional curve uses the factorization
theorem. Castelnuovo contraction, discrepancy, descent and termination
are supplied by the surface library.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

/-- The last exceptional divisor in the factorization of a proper
birational morphism of regular surfaces by point blowups
(Stacks Project, Section 54.17). Closed points need not be rational. -/
@[expose] def FirstBlowup (k : Type u) [Field k] : Prop :=
  ∀ {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))],
    RegularSurface k X → RegularSurface k Y →
    ∀ (f : X ⟶ Y) [IsModification f] [f.IsOver (Spec (.of k))], ¬ IsIso f →
      ∃ i : CodimensionOnePoint X, IsClosed {f (i : X)} ∧
        (prime i).IsExceptionalCurveOfFirstKind

namespace MinimalMap

variable {k : Type u} [Field k] {A B : Model k} {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  (h : RegularSurface k Y) (p : A.X ⟶ Y) [IsModification p] [p.IsOver (Spec (.of k))]

theorem descend (s : Model.Step A B) (fibers : ExceptionalFibers s)
    (cl : IsClosed {p (s.data.e : A.X)}) [IsProper (Y ↘ Spec (.of k))] :
    ∃ r : B.X ⟶ Y, IsModification r ∧ r.IsOver (Spec (.of k)) ∧ s.f ≫ r = p := by
  have := B.regular.regularScheme
  have := s.over
  have := s.modification
  have := Modification.contraction s.f
  have const : Function.FactorsThrough p s.f := by
    intro x y eq
    by_cases e : x = y
    · exact congrArg p e
    have a : p x = p s.data.e :=
      ((fibers x y eq e).map p.continuous).mem_closed cl rfl
    have b : p y = p s.data.e :=
      ((fibers y x eq.symm (Ne.symm e)).map p.continuous).mem_closed cl rfl
    exact a.trans b.symm
  obtain ⟨r, fac, -⟩ := Modification.descend s.f p const
  have base : r ≫ Y ↘ Spec (.of k) = B.X ↘ Spec (.of k) := by
    apply (cancel_epi s.f).mp
    rw [← Category.assoc, fac, HomIsOver.comp_over, HomIsOver.comp_over]
  have : IsProper (r ≫ Y ↘ Spec (.of k)) := base.symm ▸ B.regular.proper
  have : IsProper r := IsProper.of_comp r (Y ↘ Spec (.of k))
  have : IsModification (s.f ≫ r) := by rw [fac]; infer_instance
  exact ⟨r, Modification.right_factor s.f r, ⟨base⟩, fac⟩

include h in
theorem remove (th : ResolutionTheory k) (first : FirstBlowup k)
    (can : CanonicalModel A) (ne : ¬ IsIso p) :
    ∃ (B : Model k) (s : Model.Step A B) (r : B.X ⟶ Y),
      CanonicalModel B ∧ ExceptionalFibers s ∧ IsClosed {p (s.data.e : A.X)} ∧
      IsModification r ∧ r.IsOver (Spec (.of k)) ∧ s.f ≫ r = p ∧
      exceptionalCount r < exceptionalCount p := by
  have := h.proper
  obtain ⟨i, cl, kind⟩ := first A.regular h p ne
  obtain ⟨gen, sq⟩ := (A.regular.first_kind_iff i).mp kind
  have w := A.regular.weight_positive i
  have adj := A.serre.adjunction i
  rw [gen, Nat.cast_zero, sq] at adj
  have self : A.regular.entry i i < 0 := sq.trans_lt (neg_neg_of_pos w)
  have neg : row A.regular i A.K < 0 := by omega
  obtain ⟨B, s, canB, -, fibers, eq⟩ := contraction_step_at th.canonical
    (WeilRestriction.cartier th.restrict) can self neg
  subst i
  obtain ⟨r, m, o, fac⟩ := descend p s fibers cl
  have := s.modification
  refine ⟨B, s, r, canB, fibers, cl, m, o, fac, exceptionalCount_lt A.regular B.regular
    p r s.f fac ?_⟩
  intro iso
  have := s.over
  obtain ⟨H, -, -, pos⟩ := A.regular.positive_section
  apply (pos s.data.e).ne'
  exact s.data.contracted.zero (M := pullback (inv s.f) (A.regular.line H))
    (by rw [pullback_comp, IsIso.hom_inv_id, pullback_id])

theorem negative_image (s : Model.Step A B) (t : CodimensionOnePoint B.X)
    (neg : row A.regular (s.data.strict t) A.K < 0) :
    row B.regular t B.K < 0 := by
  rw [row, pairing_comm, discrepancy_degree s, s.data.keep, B.regular.pairing_comm] at neg
  have nn : 0 ≤ row A.regular s.data.e (Finsupp.single (s.data.strict t) 1) := by
    rw [row, pairing_single, one_mul, one_mul]
    exact (A.regular.entry_facts (s.data.separate t).symm).2
  exact lt_of_le_of_lt (le_add_of_nonneg_right nn) neg

end MinimalMap

end Surfaces.Eff
