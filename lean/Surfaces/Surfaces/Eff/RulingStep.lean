/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowdownStep

/-! # Contracting a curve in a fiber

The map to the base is constant on the exceptional set and hence
descends through the blowdown. The degree of every pushed divisor
is unchanged, including its multiplicities.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {A B : Model k} (s : Model.Step A B)
  (r : NegativeRuling k A.X A.K)

include s r

theorem ruling_factor (fibers : ExceptionalFibers s) (cl : IsClosed {r.g (s.data.e : A.X)}) :
    ∃ g : B.X ⟶ r.B, s.f ≫ g = r.g ∧ g ≫ r.B ↘ Spec (.of k) = B.X ↘ Spec (.of k) ∧
      IsContraction g ∧ ∀ b : r.B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b}) := by
  have := A.regular.integral
  have := B.regular.integral
  have := B.regular.regularScheme
  have := s.over
  have := s.modification
  have := Modification.contraction s.f
  have const : Function.FactorsThrough r.g s.f := by
    intro x y eq
    by_cases e : x = y
    · exact congrArg r.g e
    have a : r.g x = r.g s.data.e :=
      ((fibers x y eq e).map r.g.continuous).mem_closed cl rfl
    have b : r.g y = r.g s.data.e :=
      ((fibers y x eq.symm (Ne.symm e)).map r.g.continuous).mem_closed cl rfl
    exact a.trans b.symm
  obtain ⟨g, fac, -⟩ := Modification.descend s.f r.g const
  have base : g ≫ r.B ↘ Spec (.of k) = B.X ↘ Spec (.of k) := by
    apply (cancel_epi s.f).mp
    rw [← Category.assoc, fac]
    exact r.base.trans HomIsOver.comp_over.symm
  have := B.regular.proper
  have : IsProper (g ≫ r.B ↘ Spec (.of k)) := by rw [base]; infer_instance
  have : IsProper g := IsProper.of_comp g (r.B ↘ Spec (.of k))
  refine ⟨g, fac, base, { isIso_app := fun U ↦ ?_ }, ?_⟩
  · have c : IsContraction (s.f ≫ g) := fac.symm ▸ r.contraction
    have app := IsContraction.isIso_app (f := s.f ≫ g) U
    rw [Scheme.Hom.comp_app] at app
    have : IsIso (g.app U ≫ s.f.app (g ⁻¹ᵁ U)) := app
    exact IsIso.of_isIso_comp_right (g.app U) (s.f.app (g ⁻¹ᵁ U))
  intro z hz
  have connected := r.connected z hz
  rw [← fac] at connected
  have mem : s.f '' ((s.f ≫ g) ⁻¹' {z}) = g ⁻¹' {z} :=
    Set.image_preimage_eq (g ⁻¹' {z}) s.f.surjective
  rw [← mem]
  exact connected.image _ s.f.continuous.continuousOn

theorem ruling_push_degree {g : B.X ⟶ r.B} (fac : s.f ≫ g = r.g)
    (base : g ≫ r.B ↘ Spec (.of k) = B.X ↘ Spec (.of k))
    (D : SchemeWeilDivisor A.X) : fiberDegree g (s.data.push D) = fiberDegree r.g D := by
  obtain ⟨M, amp⟩ := r.ample
  have pos := Ample.positive (𝟙 r.B) k amp
  rw [intersectionNumber_def, pullback_id] at pos
  obtain ⟨J, rep⟩ := B.regular.line_surjective (pullback g M)
  obtain ⟨H, lift, -⟩ := s.data.lift J
  have eq : A.regular.line H = pullback r.g M := by rw [lift, rep, pullback_comp, fac]
  apply mul_right_cancel₀ pos.ne'
  rw [← fiber_pairing B.regular base rep, ← fiber_pairing A.regular r.base eq,
    s.data.projection J lift]

theorem ruling_down (fibers : ExceptionalFibers s) (cl : IsClosed {r.g (s.data.e : A.X)}) :
    ∃ t : NegativeRuling k B.X B.K,
      ∀ D, fiberDegree t.g (s.data.push D) = fiberDegree r.g D := by
  obtain ⟨g, fac, base, ctr, conn⟩ := ruling_factor s r fibers cl
  have deg := ruling_push_degree s r fac base
  have neg : fiberDegree g B.K < 0 := by
    obtain ⟨M, amp⟩ := r.ample
    have pos := Ample.positive (𝟙 r.B) k amp
    rw [intersectionNumber_def, pullback_id] at pos
    obtain ⟨J, rep⟩ := B.regular.line_surjective (pullback g M)
    obtain ⟨H, lift, push⟩ := s.data.lift J
    have e := discrepancy_degree s H
    rw [push, s.data.contracted.zero lift, add_zero] at e
    have eq : A.regular.line H = pullback r.g M := by rw [lift, rep, pullback_comp, fac]
    rw [fiber_pairing A.regular r.base eq, fiber_pairing B.regular base rep] at e
    exact (mul_right_cancel₀ pos.ne' e).symm.trans_lt r.negative
  exact ⟨⟨r.B, r.over, r.curve, r.normal, r.ample, g, base, ctr, conn, neg⟩, deg⟩

end Surfaces.Eff
