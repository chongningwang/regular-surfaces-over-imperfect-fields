/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CartierFrobenius

/-! # Growth of functions on Frobenius multiples

At each step the functions on the smaller multiple inject as sections
vanishing on a nonempty closed subscheme of the larger one. The constant
function one is outside the image.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {I : X.IdealSheafData} {p : ℕ}

theorem h0_quotient_bound {S : ShortComplex X.Modules} (ex : S.ShortExact)
    (fa : Module.Finite k (Cohomology S.X₁ 1)) (fb : Module.Finite k (Cohomology S.X₂ 0)) :
    Module.finrank k (Cohomology S.X₃ 0) ≤ Module.finrank k (Cohomology S.X₂ 0) +
      Module.finrank k (Cohomology S.X₁ 1) := by
  have := finite_cohomology_X₃ k X ex 0 1 rfl
  let d := cohomologyδBaseLinear k X ex 0 1 rfl
  let g := cohomologyMapBaseLinear k X S.g 0
  have le : LinearMap.ker d ≤ LinearMap.range g := by
    intro x hx
    change d x = 0 at hx
    rw [show d = _ from rfl, coe_cohomologyδBaseLinear] at hx
    rw [LinearMap.mem_range, show g = _ from rfl, coe_cohomologyMapBaseLinear]
    exact (exact_cohomologyMap_cohomologyδ ex 0 1 rfl x).mp hx
  rw [← d.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add ((Submodule.finrank_mono le).trans (LinearMap.finrank_range_le g))
    (Submodule.finrank_le _)

theorem thickening_finite (h : RegularSurface k X) (e : I.IsEffectiveCartier) :
    Module.Finite k (Cohomology I.pushforwardSubscheme 0) := by
  have fa : Module.Finite k (Cohomology I.sheaf 1) := by
    rw [← e.toInvertibleSheaf_obj]
    exact h.cohomologyBounds.finite _ 1 (by decide)
  have fb := (finiteDimensional_cohomology_congr k (InvertibleSheaf.trivialObjIsoUnit X) 0).mp
    (h.cohomologyBounds.finite (InvertibleSheaf.trivial X) 0 (by decide))
  exact @finite_cohomology_X₃ k _ X _ _ I.shortExact_toPushforwardSubscheme 0 1 rfl fb
    (inferInstanceAs (_root_.IsNoetherian k (Cohomology I.sheaf 1)))

theorem h0_strict {M N P : X.Modules} (f : M ⟶ N) [Mono f] (g : N ⟶ P)
    (zero : f ≫ g = 0) (s : Γ(N, ⊤)) (non : g.app ⊤ s ≠ 0)
    (finite : Module.Finite k (Cohomology N 0)) :
    Module.finrank k (Cohomology M 0) < Module.finrank k (Cohomology N 0) := by
  let j := cohomologyMapBaseLinear k X f 0
  have inj : Function.Injective j := by
    rw [show j = _ from rfl, coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective f
  have lt : j.range < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    obtain ⟨x, he⟩ := LinearMap.range_eq_top.mp eq ((cohomologyZeroEquiv N).symm s)
    have rep : f.app ⊤ (cohomologyZeroEquiv M x) = s := by
      rw [← cohomologyZeroEquiv_cohomologyMap]
      rw [show j = _ from rfl, coe_cohomologyMapBaseLinear] at he
      exact (congrArg (cohomologyZeroEquiv N) he).trans (AddEquiv.apply_symm_apply ..)
    apply non
    rw [← rep]
    change (f ≫ g).app ⊤ _ = _
    rw [zero]
    rfl
  have b := Submodule.finrank_lt_finrank_of_lt lt
  rwa [finrank_top, LinearMap.finrank_range_of_inj inj] at b

theorem TrivialConormal.growth (h : RegularSurface k X) (t : TrivialConormal I)
    (mem : (I.support : Set X).Nonempty) (hp : 1 < p) :
    Module.finrank k (Cohomology I.pushforwardSubscheme 0) <
      Module.finrank k (Cohomology (I ^ p).pushforwardSubscheme 0) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨f, g, mono, z, eq⟩ := t.layer a
  refine h0_strict f g z ((I ^ (a + 1)).toPushforwardSubscheme.app ⊤ (1 : Γ(X, ⊤))) ?_
    (thickening_finite h (TauCeti.isEffectiveCartier_pow t.choose _))
  change ((I ^ (a + 1)).toPushforwardSubscheme ≫ g).app ⊤ (1 : Γ(X, ⊤)) ≠ 0
  rw [eq, Scheme.IdealSheafData.toPushforwardSubscheme_app, map_one]
  have n : (Set.range (I ^ a).subschemeι).Nonempty := by
    rw [Scheme.IdealSheafData.range_subschemeι, I.support_pow a (by omega)]
    exact mem
  obtain ⟨_, y, -⟩ := n
  have : Nonempty ((I ^ a).subschemeι ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨y, trivial⟩⟩
  exact one_ne_zero (α := Γ((I ^ a).subscheme, (I ^ a).subschemeι ⁻¹ᵁ (⊤ : X.Opens)))

theorem TrivialConormal.many [Fact p.Prime] (h : RegularSurface k X) (t : TrivialConormal I)
    (mem : (I.support : Set X).Nonempty) (zero : (p : Γ(X, ⊤)) = 0) (r : ℕ) :
    r ≤ Module.finrank k (Cohomology (I ^ p ^ r).pushforwardSubscheme 0) := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have pr : p.Prime := Fact.out
    rw [pow_succ p, pow_mul]
    exact Nat.succ_le_of_lt (ih.trans_lt ((t.iterate zero r).growth h
      (by rw [I.support_pow _ (pow_pos pr.pos r).ne']; exact mem) pr.one_lt))

end Surfaces.Eff
