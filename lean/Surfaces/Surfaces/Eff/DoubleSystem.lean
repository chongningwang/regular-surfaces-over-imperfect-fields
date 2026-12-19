/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveSpace
public import Surfaces.Eff.RegularOver

/-! # Counting sections on a double cover

A bound for one coordinate on regular elements gives a bound for the
Euler characteristic. We apply it after a high twist, where the two
spaces on the base have dimensions given exactly by Riemann–Roch.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Module

theorem coordinate_bound {k U V : Type u} [Field k] [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] (A : Submodule k V) (B C : Submodule k U)
    [Module.Finite k A] [Module.Finite k B] [Module.Finite k C]
    (p : U →ₗ[k] V) (q : V →ₗ[k] U)
    (ker : ∀ v ∈ A, q v = 0 → ∃ u ∈ B, p u = v) (im : ∀ v ∈ A, q v ∈ C) :
    finrank k A ≤ finrank k B + finrank k C := by
  let l := q.domRestrict A
  have low : LinearMap.range l ≤ C := by
    rintro _ ⟨v, rfl⟩
    exact im v v.property
  let incl := A.subtype.comp (LinearMap.ker l).subtype
  have le : LinearMap.range incl ≤ B.map p := by
    rintro _ ⟨v, rfl⟩
    exact ker v.val v.val.property v.property
  have inj : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  have := Submodule.finrank_mono low
  have hi := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le p B)
  rw [LinearMap.finrank_range_of_inj inj] at hi
  have rank := l.finrank_range_add_finrank_ker
  omega

section

variable {T B : Scheme.{u}} [IsIntegral T] [IsIntegral B] [IsNoetherian T] [IsNoetherian B]

structure SecondCoordinate (k : Type u) [Field k] [T.Over (Spec (.of k))]
    [B.Over (Spec (.of k))] (f : T ⟶ B) [IsDominant f] where
  q : T.functionField →ₗ[k] B.functionField
  scalar : ∀ (a : B.functionField) (z), q (f.functionFieldMap.hom a * z) = a * q z
  ker : ∀ z, q z = 0 → ∃ a, f.functionFieldMap.hom a = z

@[expose] def OverSystem (f : T ⟶ B) [IsDominant f] (W : SchemeWeilDivisor B)
    (P : SchemeWeilDivisor T) : Prop :=
  ∀ (i : CodimensionOnePoint T) (j : CodimensionOnePoint B), f i = j →
    ∃ e : ℤ, 0 < e ∧ P i = e * W j ∧ ∀ z : B.functionField,
      T.ord (f.functionFieldMap.hom z) (i : T) = e * B.ord z (j : B)

end

variable {k : Type u} [Field k] {T B : Scheme.{u}} [T.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [T.IsCurveOver k] [B.IsCurveOver k] [IsNoetherian T] [IsNoetherian B]
  [IsNormalScheme T] [IsNormalScheme B] {f : T ⟶ B} [IsDominant f]
variable {W N : SchemeWeilDivisor B} {P : SchemeWeilDivisor T}

theorem over_system (base : f ≫ B ↘ Spec (.of k) = T ↘ Spec (.of k))
    (W : SchemeWeilDivisor B) :
    ∃ P, OverSystem f W P ∧ (horizontalDegree f : ℤ) * baseDegree k W + curveEuler k T ≤
      (finrank k (systemSpace k P) : ℤ) := by
  obtain ⟨Q, rfl, deg⟩ := curve_cartier k W
  obtain ⟨R, line, ord⟩ := dominant_pullback f Q
  refine ⟨R.toWeilDivisor, ?_, ?_⟩
  · intro i j ij
    obtain ⟨a, ha⟩ := Scheme.CartierDivisor.exists_isLocalEquationAt Q (f i)
    obtain ⟨e, he, scale⟩ := order_scale f i j ij
    refine ⟨e, he, ?_, scale⟩
    rw [ord i a ha, scale, local_equation_ord Q j (u := a) (ij ▸ ha)]
  rw [← deg, ← curve_degree_formula f base, ← line]
  exact cartier_system_lower R

omit [IsNormalScheme T] [IsNormalScheme B] in
theorem OverSystem.base [IsFinite f] (s : OverSystem f W P) {z : B.functionField}
    (sec : InSystem P (f.functionFieldMap.hom z)) : InSystem W z := by
  intro nz j
  obtain ⟨i, ij⟩ := curve_above (k := k) f j
  obtain ⟨e, he, eq, scale⟩ := s i j ij
  have h := sec ((map_ne_zero_iff _ f.functionFieldMap.hom.injective).mpr nz) i
  rw [scale, eq, ← mul_add] at h
  exact nonneg_of_mul_nonneg_right h he

omit [IsNormalScheme T] in
theorem OverSystem.coordinate (s : OverSystem f W P) (l : SecondCoordinate k f)
    (bound : ∀ (j : CodimensionOnePoint B) (z), RegularOver f j z → l.q z ≠ 0 →
      0 ≤ B.ord (l.q z) (j : B) + N j) {z : T.functionField}
    (sec : InSystem P z) : InSystem (W + N) (l.q z) := by
  intro nz j
  obtain ⟨t, ht, one⟩ := uniformizing_function j
  let u := t ^ (W j)
  have hu : u ≠ 0 := zpow_ne_zero _ ht
  have ord : B.ord u (j : B) = W j := by rw [show u = _ from rfl, Scheme.ord_zpow, one, mul_one]
  have zh : z ≠ 0 := fun e ↦ nz (by rw [e, map_zero])
  have reg : RegularOver f j (f.functionFieldMap.hom u * z) := by
    intro i ij
    obtain ⟨e, -, eq, scale⟩ := s i j ij
    rw [Scheme.ord_mul ((map_ne_zero_iff _ f.functionFieldMap.hom.injective).mpr hu) zh,
      scale, ord, ← eq, add_comm]
    exact sec zh i
  have h := bound j _ reg
  rw [l.scalar] at h
  have low := h (mul_ne_zero hu nz)
  rw [Scheme.ord_mul hu nz, ord] at low
  rw [Finsupp.add_apply]
  omega

theorem SecondCoordinate.euler_le (l : SecondCoordinate k f)
    (base : f ≫ B ↘ Spec (.of k) = T ↘ Spec (.of k)) (two : horizontalDegree f = 2)
    (const : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k B))
    (j : CodimensionOnePoint B) (eff : 0 ≤ N)
    (bound : ∀ (t : CodimensionOnePoint B) (z), RegularOver f t z → l.q z ≠ 0 →
      0 ≤ B.ord (l.q z) (t : B) + N t) :
    curveEuler k T + 2 * (Scheme.genus k B : ℤ) - 2 ≤ baseDegree k N := by
  have := over_curve_finite f base
  have : f.IsOver (Spec (.of k)) := ⟨base⟩
  let p : B.functionField →ₗ[k] T.functionField :=
    { toFun := f.functionFieldMap.hom
      map_add' := map_add _
      map_smul' a b := by
        rw [Algebra.smul_def, map_mul, f.functionFieldMap_algebraMap k, RingHom.id_apply,
          Algebra.smul_def] }
  obtain ⟨W, high⟩ := high_divisor k B j
  obtain ⟨P, s, low⟩ := over_system base W
  have := curve_system_finite (k := k) W
  have := curve_system_finite (k := k) (W + N)
  have := curve_system_finite (k := k) P
  have hi : finrank k (systemSpace k P) ≤
      finrank k (systemSpace k W) + finrank k (systemSpace k (W + N)) := by
    apply coordinate_bound _ _ _ p l.q
    · intro z sec hz
      obtain ⟨w, rfl⟩ := l.ker _ hz
      exact ⟨w, (mem_systemSpace k W).mpr (s.base (k := k) ((mem_systemSpace k P).mp sec)), rfl⟩
    intro z sec
    exact (mem_systemSpace k _).mpr (s.coordinate l bound ((mem_systemSpace k P).mp sec))
  have e := curve_system_high const high
  have e' := curve_system_high const (W := W + N) (by
    rw [map_add]
    exact high.trans_le (le_add_of_nonneg_right (SchemeWeilDivisor.relativeDegree_nonneg _ eff)))
  rw [map_add] at e'
  rw [two, Nat.cast_ofNat] at low
  omega

end Surfaces.Eff
