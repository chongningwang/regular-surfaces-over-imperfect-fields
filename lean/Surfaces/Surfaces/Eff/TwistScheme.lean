/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistChart
public import Surfaces.Eff.CyclicCover

/-! # The generically twisted cyclic cover

Over the field of a rational parameter, normalize in the equation
$y^p=ta$. The local generator on the chart of $D$ with equation $u$ is
$w=y/u$, and its p-th power is the unit $t(a/u^p)$.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace Twist

variable {k : Type u} [Field k] {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
  [X.Over (Spec (.of k))] [S.Over (Spec (.of (RatFunc k)))]
  {p : ℕ} {L : LineBundleClass X} (d : Datum p L) (g : S ⟶ X) [IsDominant g]

noncomputable abbrev coefficient (k : Type u) [Field k] {S X : Scheme.{u}} [IsIntegral S]
    [IsIntegral X] [S.Over (Spec (.of (RatFunc k)))] {L : LineBundleClass X} (d : Datum p L)
    (g : S ⟶ X) [IsDominant g] : S.functionField :=
  algebraMap (RatFunc k) S.functionField RatFunc.X * g.functionFieldMap.hom d.a

omit [X.Over (Spec (.of k))] in
theorem coefficient_ne_zero : coefficient k d g ≠ 0 :=
  mul_ne_zero ((map_ne_zero_iff _ (algebraMap (RatFunc k) S.functionField).injective).mpr
    RatFunc.X_ne_zero) ((map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr d.a.ne_zero)

variable {d g} (q : IsPullback g (S ↘ Spec (.of (RatFunc k))) (X ↘ Spec (.of k))
    (Spec.algebraMap k (RatFunc k)))

theorem exists_cover [Fact p.Prime] [CharP k p] (h : RegularVariety k X) (d : Datum p L)
    (ne : L ≠ 1) (sq : IsPullback g (S ↘ Spec (.of (RatFunc k))) (X ↘ Spec (.of k))
      (Spec.algebraMap k (RatFunc k))) : Nonempty (CyclicCover p (coefficient k d g)) := by
  have hs := variety sq h
  have := h.proper
  have := h.regular
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := hs.proper
  have := hs.regular
  have := isNoetherian_of_finiteType (S ↘ Spec (.of (RatFunc k)))
  have := charP_of_injective_ringHom (algebraMap k (RatFunc k)).injective p
  apply CyclicCover.exists_of_nonpower (RatFunc k)
  intro z e
  exact ne (field_injective sq ((d.trivial_of_root g (Fact.out : p.Prime).pos
    RatFunc.X_ne_zero e).trans (pullback_one g).symm))

variable (c : CyclicCover p (coefficient k d g))

omit [X.Over (Spec (.of k))] in
theorem chart_root {u : X.functionFieldˣ} {U : X.Opens} [Nonempty U] (r : Γ(X, U)ˣ)
    (hr : X.germToFunctionField U r.val * (u : X.functionField) ^ p = d.a) :
    let v := g.functionFieldMap.hom u
    let w := c.root / c.f.functionFieldMap.hom v
    let t := scalar (RatFunc k) (g ⁻¹ᵁ U) RatFunc.X
    w ^ p = c.f.functionFieldMap.hom (S.germToFunctionField (g ⁻¹ᵁ U) t) *
      c.f.functionFieldMap.hom (S.germToFunctionField (g ⁻¹ᵁ U) (g.app U r.val)) := by
  intro v w t
  have nz := (map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr u.ne_zero
  have e : g.functionFieldMap.hom (X.germToFunctionField U r.val) =
      S.germToFunctionField (g ⁻¹ᵁ U) (g.app U r.val) :=
    ConcreteCategory.congr_hom (g.germToFunctionField_functionFieldMap U) _
  have b : coefficient k d g = S.germToFunctionField (g ⁻¹ᵁ U) t *
      S.germToFunctionField (g ⁻¹ᵁ U) (g.app U r.val) * v ^ p := by
    unfold coefficient t v
    rw [← hr, map_mul, map_pow, e, scalar_image, mul_assoc]
  have power := c.root_pow.trans (congrArg c.f.functionFieldMap.hom b)
  unfold w v
  rw [div_pow, power, map_mul, map_pow, mul_div_cancel_right₀ _
    (pow_ne_zero _ ((map_ne_zero_iff _ c.f.functionFieldMap.hom.injective).mpr nz)), map_mul]

/-- An actual presentation of the coordinate ring above a point, as a
subring of the function field. The chosen coordinate is a unit. -/
theorem local_chart (h : RegularVariety k X) (hp : 0 < p) (y : c.Y)
    (sq : IsPullback g (S ↘ Spec (.of (RatFunc k))) (X ↘ Spec (.of k))
      (Spec.algebraMap k (RatFunc k))) :
    ∃ (V : S.Opens) (_ : IsAffineOpen V) (hy : c.f y ∈ V)
      (v : S.functionField) (a : Γ(S, V)ˣ),
      let _ : Nonempty V := ⟨⟨_, hy⟩⟩
      let w := c.root / c.f.functionFieldMap.hom v
      v ≠ 0 ∧ w ^ p = c.f.functionFieldMap.hom (S.germToFunctionField V a.val) ∧
      IsRegularRing Γ(c.Y, c.f ⁻¹ᵁ V) ∧ Generated c.f V w := by
  have := h.regular
  have : IsAffineHom g := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨U, hx, hu, u, r, -, hr⟩ := d.frame (g (c.f y))
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  let V := g ⁻¹ᵁ U
  let v := g.functionFieldMap.hom u
  let w := c.root / c.f.functionFieldMap.hom v
  let t := scalar (RatFunc k) V RatFunc.X
  let T := Units.map (scalar (RatFunc k) V).toMonoidHom (Units.mk0 _ RatFunc.X_ne_zero)
  let R := Units.map (g.app U).hom.toMonoidHom r
  have nv : v ≠ 0 := (map_ne_zero_iff _ g.functionFieldMap.hom.injective).mpr u.ne_zero
  have eq := chart_root c r hr
  refine ⟨V, hu.preimage g, hx, v, T * R, nv, ?_, ?_⟩
  · rw [Units.val_mul, map_mul, map_mul]
    exact eq
  let _ := (g.app U).hom.toAlgebra
  let _ := c.f.functionFieldMap.hom.toAlgebra
  have : IsRegularRing Γ(X, U) := IsRegular.component_regular ⟨U, hu⟩
  have gen : Algebra.adjoin S.functionField {w} = ⊤ := by
    have e : c.root = algebraMap S.functionField c.Y.functionField v * w +
        algebraMap S.functionField c.Y.functionField 0 := by
      rw [map_zero, add_zero, mul_comm]
      exact (div_mul_cancel₀ _ ((map_ne_zero_iff _ c.f.functionFieldMap.hom.injective).mpr nv)).symm
    simpa only [Set.range_const] using adjoin_affine e c.generate
  apply normalized_chart c.f (hu.preimage g) (chart sq hu) hp r⁻¹ gen
  change _ = _ * c.f.functionFieldMap.hom (S.germToFunctionField V R.inv)
  change w ^ p = c.f.functionFieldMap.hom (S.germToFunctionField V t) *
    c.f.functionFieldMap.hom (S.germToFunctionField V R.val) at eq
  rw [eq, mul_assoc, ← map_mul, ← map_mul (S.germToFunctionField V).hom, R.val_inv,
    map_one, map_one, mul_one]

include q in
theorem regular (h : RegularVariety k X) (hp : 0 < p) :
    TauCeti.AlgebraicGeometry.IsRegular c.Y := by
  apply isRegular_iff_forall_exists_affineOpens.mpr
  intro y
  obtain ⟨V, aff, mem, _, _, _, _, reg, _⟩ := local_chart c h hp y q
  exact ⟨⟨_, aff.preimage c.f⟩, mem, reg⟩

end Twist

end Surfaces.Eff
