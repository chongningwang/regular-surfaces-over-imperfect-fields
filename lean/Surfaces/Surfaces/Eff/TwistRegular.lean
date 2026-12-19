/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CyclicConstants
public import Surfaces.Eff.TwistDuality

/-! # Regularity, the field of constants and the two line comparisons

The weight components of global functions of positive weight vanish.
Otherwise a proper power of the torsion line would be principal.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.CartierDivisor

namespace Twist

variable {k : Type u} [Field k] {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
  [X.Over (Spec (.of k))] [S.Over (Spec (.of (RatFunc k)))]
  {p : ℕ} {L : LineBundleClass X} {d : Datum p L} {g : S ⟶ X} [IsDominant g]
  (q : IsPullback g (S ↘ Spec (.of (RatFunc k))) (X ↘ Spec (.of k))
    (Spec.algebraMap k (RatFunc k)))

include q in
theorem no_weight (h : RegularVariety k X) (d : Datum p L) (hp : 0 < p) (ord : orderOf L = p)
    (i : ℕ) (pos : 0 < i) (lt : i < p) (a : S.functionField) (na : a ≠ 0) (t : RatFunc k) :
    algebraMap (RatFunc k) S.functionField t ≠ a ^ p * coefficient k d g ^ i := by
  intro eq
  have := h.proper
  have := h.regular
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have s := variety q h
  have := s.regular
  have := s.proper
  have := isNoetherian_of_finiteType (S ↘ Spec (.of (RatFunc k)))
  obtain ⟨P, rep, val⟩ := d.orders g
  have div : i • P = Scheme.principalCartierDivisor S (Units.mk0 a⁻¹ (inv_ne_zero na)) := by
    apply toWeilDivisor_injective
    apply Finsupp.ext
    intro j
    have e := order_constant (RatFunc k) j t
    have nz := (map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr d.a.ne_zero
    have nt := (map_ne_zero_iff _ (algebraMap (RatFunc k) S.functionField).injective).mpr
      RatFunc.X_ne_zero
    rw [eq, Scheme.ord_mul (pow_ne_zero _ na) (pow_ne_zero _ (coefficient_ne_zero d g)),
      Scheme.ord_pow, Scheme.ord_pow, coefficient, Scheme.ord_mul nt nz, order_constant,
      zero_add, val] at e
    rw [← toWeilDivisorHom_apply, map_nsmul, toWeilDivisorHom_apply, Finsupp.smul_apply,
      nsmul_eq_mul, principal_coeff, Units.val_mk0, Scheme.ord_inv]
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega)
    linear_combination e
  have triv := congrArg toLineBundleClass div
  rw [cartier_nsmul, rep, inv_pow, toLineBundleClass_principalCartierDivisor,
    inv_eq_one, ← pullback_pow] at triv
  have dv := orderOf_dvd_of_pow_eq_one (field_injective q (triv.trans (pullback_one g).symm))
  rw [ord] at dv
  exact lt.not_ge (Nat.le_of_dvd pos dv)

variable [Fact p.Prime] [CharP k p] (c : CyclicCover p (coefficient k d g))

include q in
theorem projective (h : RegularVariety k X) (ord : orderOf L = p) :
    let _ := c.over (RatFunc k)
    RegularVariety (RatFunc k) c.Y := by
  intro _
  have s := variety q h
  have := s.proper
  have := c.proper (RatFunc k)
  have := isNoetherian_of_finiteType (c.Y ↘ Spec (.of (RatFunc k)))
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨A, amp⟩ := s.ample
  exact ⟨c.integral, regular q c h hp, inferInstance, ⟨_, LinearSystem.ample_inverse c.f amp⟩,
    (graded c h q).constants s hp (no_weight q h d hp ord)⟩

include q in
omit [CharP k p] in
theorem trivial (h : RegularVariety k X) : pullback c.f (pullback g L) = 1 := by
  have := h.proper
  have := h.regular
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := (variety q h).proper
  let _ := c.over (RatFunc k)
  have := c.proper (RatFunc k)
  have := isNoetherian_of_finiteType (c.Y ↘ Spec (.of (RatFunc k)))
  have : c.f.IsOver (Spec (.of (RatFunc k))) := ⟨rfl⟩
  rw [pullback_comp]
  apply d.trivial_of_root (F := RatFunc k) (c.f ≫ g) (Fact.out : p.Prime).pos RatFunc.X_ne_zero
    (z := c.root)
  have e := c.root_pow
  have eq : c.f.functionFieldMap.hom (coefficient k d g) =
      algebraMap (RatFunc k) c.Y.functionField RatFunc.X *
        (c.f ≫ g).functionFieldMap.hom d.a := by
    refine (map_mul c.f.functionFieldMap.hom _ _).trans ?_
    rw [Scheme.Hom.functionFieldMap_comp, CommRingCat.hom_comp,
      RingHom.comp_apply]
    exact congrArg (· * _) (c.f.functionFieldMap_algebraMap (RatFunc k) RatFunc.X)
  exact e.trans eq

include q in
theorem canonical (h : RegularVariety k X) {n : ℕ} {ω : InvertibleSheaf S}
    (can : DualizingAt (RatFunc k) S n ω.obj) :
    let _ := c.over (RatFunc k)
    DualizingAt (RatFunc k) c.Y n ((InvertibleSheaf.pullback c.f).obj ω).obj := by
  intro _
  have s := variety q h
  have := s.proper
  have := s.regular
  have := isNoetherian_of_finiteType (S ↘ Spec (.of (RatFunc k)))
  have := c.proper (RatFunc k)
  have := isNoetherian_of_finiteType (c.Y ↘ Spec (.of (RatFunc k)))
  have := charP_of_injective_ringHom (algebraMap k (RatFunc k)).injective p
  exact (graded c h q).canonical can

end Twist

end Surfaces.Eff
