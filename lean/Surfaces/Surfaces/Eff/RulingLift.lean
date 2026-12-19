/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowdownTest

/-! # Lifting a ruling through a blowdown

A fiber of a point blowup has a generic point. This gives connectedness
of inverse images of connected sets. The projection formula and the
exceptional discrepancy preserve the generic canonical degree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  {i : CodimensionOnePoint X}

/-- Any two points over the same point have a common generalization
in their fiber. -/
@[expose] def FiberGeneric (f : X ⟶ Y) : Prop :=
  ∀ a b : X, f a = f b → ∃ z : X, f z = f a ∧ z ⤳ a ∧ z ⤳ b

theorem contraction_generic (c : ContractionMap k i) : FiberGeneric c.f := by
  intro a b eq
  by_cases e : a = b
  · exact ⟨a, rfl, specializes_refl _, e ▸ specializes_refl _⟩
  have ha := c.fibres a b eq e
  exact ⟨i, ((ha.map c.f.continuous).mem_closed c.closed rfl : c.f a = c.f i).symm,
    ha, c.fibres _ _ eq.symm (Ne.symm e)⟩

theorem FiberGeneric.preconnected {f : X ⟶ Y} [IsProper f] [Surjective f]
    (gen : FiberGeneric f) {s : Set Y} (hs : _root_.IsPreconnected s) :
    _root_.IsPreconnected (f ⁻¹' s) := by
  apply isPreconnected_closed_iff.mpr
  intro u v hu hv sub hsu hsv
  have cov : s ⊆ f '' u ∪ f '' v := by
    rw [← Set.image_union]
    exact (Set.image_preimage_eq s f.surjective).symm.subset.trans (Set.image_mono sub)
  have meet (w : Set X) (hw : (f ⁻¹' s ∩ w).Nonempty) : (s ∩ f '' w).Nonempty := by
    obtain ⟨a, ha, h⟩ := hw
    exact ⟨f a, ha, a, h, rfl⟩
  obtain ⟨_, has, ⟨a, au, rfl⟩, ⟨b, bv, eq⟩⟩ :=
    isPreconnected_closed_iff.mp hs _ _ (f.isClosedMap _ hu) (f.isClosedMap _ hv)
      cov (meet _ hsu) (meet _ hsv)
  obtain ⟨z, az, za, zb⟩ := gen _ _ eq.symm
  have hz : z ∈ f ⁻¹' s := show f z ∈ s from az.symm ▸ has
  rcases sub hz with h | h
  · exact ⟨b, show f b ∈ s from eq.symm ▸ has, zb.mem_closed hu h, bv⟩
  exact ⟨a, has, au, za.mem_closed hv h⟩

variable {A B : Model k} (s : Model.Step A B) (r : NegativeRuling k B.X B.K)

theorem ruling_base : (s.f ≫ r.g) ≫ r.B ↘ Spec (.of k) = A.X ↘ Spec (.of k) := by
  have := s.over
  have base : r.g ≫ r.B ↘ Spec (.of k) = B.X ↘ Spec (.of k) := r.base
  rw [Category.assoc, base, HomIsOver.comp_over]

theorem ruling_degree : fiberDegree (s.f ≫ r.g) A.K = fiberDegree r.g B.K := by
  obtain ⟨M, amp⟩ := r.ample
  have pos := Ample.positive (𝟙 r.B) k amp
  rw [intersectionNumber_def, pullback_id] at pos
  obtain ⟨J, rep⟩ := B.regular.line_surjective (pullback r.g M)
  obtain ⟨H, lift, push⟩ := s.data.lift J
  have e := discrepancy_degree s H
  rw [push, s.data.contracted.zero lift, add_zero] at e
  have eq : A.regular.line H = pullback (s.f ≫ r.g) M := by rw [lift, rep, pullback_comp]
  rw [fiber_pairing A.regular (ruling_base s r) eq, fiber_pairing B.regular r.base rep] at e
  exact mul_right_cancel₀ pos.ne' e

include r in
theorem ruling_lift (gen : FiberGeneric s.f) : Nonempty (NegativeRuling k A.X A.K) := by
  have := s.modification
  have := B.regular.regularScheme
  have := Modification.contraction s.f
  exact ⟨r.B, r.over, r.curve, r.normal, r.ample, s.f ≫ r.g, ruling_base s r,
    inferInstance, fun b cl ↦ gen.preconnected (r.connected b cl),
    (ruling_degree s r).trans_lt r.negative⟩

end Surfaces.Eff
