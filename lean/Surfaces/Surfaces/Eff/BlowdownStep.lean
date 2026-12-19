/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.StrictImage

/-! # A geometric contraction gives a step of the surface program

For a Cartier dualizing sheaf, restriction at the strict primes gives
the usual discrepancy statement. Apply it to the contraction actually
constructed by Castelnuovo's criterion.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {k : Type u} [Field k]

theorem WeilRestriction.cartier (res : WeilRestriction k) : CanonicalRestriction k := by
  intro Z _ _ _ _ A η ω can dual
  have := isNoetherian_of_finiteType (Z ↘ Spec (.of k))
  have := A.regular.integral
  have := A.regular.proper
  have := A.regular.regularScheme
  have := isNoetherian_of_finiteType (A.Y ↘ Spec (.of k))
  let _ : ∀ t : CodimensionOnePoint Z, IsDiscreteValuationRing (Z.presheaf.stalk (t : Z)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨Q, rep⟩ := toLineBundleClass_surjective (mk η)
  obtain ⟨iso⟩ := toLineBundleClass_eq_mk_iff.mp rep
  have top : Canonical.TopDual k Z Q.toWeilDivisor.sheaf :=
    Canonical.TopDual.iso (R := η.obj) can ((Canonical.Normal.sheafIsoToWeilDivisor Q).symm ≪≫ iso)
  obtain ⟨K, line, coeff⟩ := res A _ ω top dual
  obtain ⟨R, miss, lift⟩ := exceptional_part A.σ A.regular Q
  refine ⟨strict A.σ Q.toWeilDivisor + R - K, ?_, ?_⟩
  · intro i hi
    apply closed_of_not_strict A.σ (Z ↘ Spec (.of k)) A.regular.dimension
    rintro ⟨j, rfl⟩
    apply Finsupp.mem_support_iff.mp hi
    rw [Finsupp.sub_apply, Finsupp.add_apply, miss, strict_coeff, coeff, add_zero, sub_self]
  rw [← line, ← A.regular.line_add, add_sub_cancel, lift, rep]

/-- The chosen divisor actually represents a dualizing bundle. -/
@[expose] def CanonicalModel (A : Model k) : Prop :=
  ∃ ω : InvertibleSheaf A.X, IsCanonical k A.X ω ∧ A.regular.line A.K = mk ω

/-- A nontrivial fiber is contained in the exceptional curve. -/
@[expose] def ExceptionalFibers {A B : Model k} (s : Model.Step A B) : Prop :=
  ∀ x y : A.X, s.f x = s.f y → x ≠ y → (s.data.e : A.X) ⤳ x

theorem contraction_step_at (existsK : CanonicalExists k) (res : CanonicalRestriction k)
    {A : Model k} (can : CanonicalModel A) {i : CodimensionOnePoint A.X}
    (self : A.regular.entry i i < 0) (neg : row A.regular i A.K < 0) :
    ∃ (B : Model k) (s : Model.Step A B),
      CanonicalModel B ∧ FiberGeneric s.f ∧ ExceptionalFibers s ∧ s.data.e = i := by
  obtain ⟨ω, dual, rep⟩ := can
  obtain ⟨gen, sq, -⟩ := negative_exception A.serre i self neg
  have first := (A.regular.first_kind_iff i).mpr ⟨gen, sq⟩
  obtain ⟨c⟩ := A.regular.castelnuovo i first
  have := c.modification A.regular
  have := (c.regular A.regular).regularScheme
  have := isNoetherian_of_finiteType (c.Y ↘ Spec (.of k))
  obtain ⟨d, e⟩ := ContractionMap.blowdown A.regular c first
  obtain ⟨η, canY⟩ := existsK (c.regular A.regular)
  obtain ⟨K, line⟩ := (c.regular A.regular).line_surjective (mk η)
  let B : Model k :=
    ⟨c.Y, c.over, c.regular A.regular, K, (c.regular A.regular).serreTheory canY line⟩
  let R : Desingularization (c.Y ↘ Spec (.of k)) :=
    ⟨A.X, A.over, A.regular, c.f, c.modification A.regular, c.comm⟩
  obtain ⟨E, exc, formula⟩ := res R η ω canY dual
  change mk ω * A.regular.line E = pullback c.f (mk η) at formula
  have supported : E = Finsupp.single i (E i) := by
    apply ContractionMap.supported c
    intro t
    apply Finsupp.notMem_support_iff.mp
    intro mem
    exact Exceptional.outside A.regular (c.Y ↘ Spec (.of k))
      (σ := c.f) ⟨_, exc _ mem⟩ ⟨t, rfl⟩
  have fibers (x y : A.X) (eq : c.f x = c.f y) (ne : x ≠ y) : (d.e : A.X) ⤳ x :=
    e.symm ▸ c.fibres _ _ eq ne
  refine ⟨B, ⟨c.f, d, c.modification A.regular, inferInstance, ?_⟩, ⟨η, canY, line⟩,
    contraction_generic c, fibers, e⟩
  intro L lift
  change A.regular.line L = pullback c.f ((c.regular A.regular).line K) at lift
  rw [line, ← formula] at lift
  refine ⟨-E i, ?_⟩
  rw [e, Finsupp.single_neg, ← supported, A.regular.line_add, lift, rep, mul_assoc,
    ← A.regular.line_add, add_neg_cancel, A.regular.line_zero, mul_one]

theorem contraction_step (existsK : CanonicalExists k) (res : CanonicalRestriction k)
    {A : Model k} (can : CanonicalModel A) {i : CodimensionOnePoint A.X}
    (self : A.regular.entry i i < 0) (neg : row A.regular i A.K < 0) :
    ∃ (B : Model k) (s : Model.Step A B),
      CanonicalModel B ∧ FiberGeneric s.f ∧ ExceptionalFibers s := by
  obtain ⟨B, s, canB, gen, fibers, -⟩ := contraction_step_at existsK res can self neg
  exact ⟨B, s, canB, gen, fibers⟩

end Surfaces.Eff
