/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CartierLayer
public import Surfaces.Eff.ThickeningFrame

/-! # Trivializing the normal bundle on a multiple of a genus-one curve

Let m be the order of the normal bundle. The lower positive powers
have vanishing cohomology. The last restriction to the reduced curve
is therefore surjective on sections, and the lifted unit is a frame
on the whole divisor mC.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules MonoidalCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {i : CodimensionOnePoint X} {n : ℕ}

theorem normal_vanishing (sq : h.entry i i = 0) (gen : (curveGenus k i : ℤ) = weight k i)
    (pos : 0 < n) (lt : n < orderOf (normalLine h i))
    (L : InvertibleSheaf X) (rep : mk L = h.line ((n : ℕ) • primeDiv i)) :
    Subsingleton (Cohomology (L.obj ⊗ (prime i).pushforwardSubscheme) 1) := by
  let _ := curveOver k i
  have := h.prime_curve i
  let P := (InvertibleSheaf.pullback (prime i).subschemeι).obj L
  have eq : mk P = normalLine h i ^ n := by
    rw [show P = _ from rfl, ← pullback_mk, rep, line_nsmul, pullback_pow]
  have deg : eulerDegree k (mk P) = 0 := by
    rw [eq, degree_pow, normal_degree, sq, mul_zero]
  have z : Module.finrank k (Cohomology P.obj 0) = 0 := by
    by_contra ne
    have p := Nat.pos_of_ne_zero ne
    rw [finrank_cohomology_zero_eq_finrank_globalSections] at p
    have : Nontrivial Γ(P.obj, ⊤) := Module.nontrivial_of_finrank_pos p
    obtain ⟨s, nz⟩ := exists_ne (0 : Γ(P.obj, ⊤))
    exact pow_ne_one_of_lt_orderOf pos.ne' lt (eq.symm.trans (degree_zero_section deg s nz))
  obtain ⟨e⟩ := pushed_restriction (prime i) L
  let v := (cohomologyBaseLinearEquivOfIso k e 1).trans
    ((prime i).subschemeι.cohomologyPushforwardBaseLinearEquiv k P.obj 1)
  let M := (h.cartier i).toInvertibleSheaf
  let a : (L.tensorProduct M).obj ≅ L.obj ⊗ (prime i).sheaf :=
    L.tensorProductObjIso M ≪≫ whiskerLeftIso L.obj (eqToIso (h.cartier i).toInvertibleSheaf_obj)
  let b : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have fa := (finiteDimensional_cohomology_congr k a 2).mp
    (h.cohomologyBounds.finite _ 2 (by decide))
  have fb := (finiteDimensional_cohomology_congr k b 1).mpr
    (h.cohomologyBounds.finite L 1 (by decide))
  have fc : Module.Finite k (Cohomology (L.obj ⊗ (prime i).pushforwardSubscheme) 1) :=
    @finite_cohomology_X₃ k _ X _ _ ((prime i).shortExact_tensor_toPushforwardSubscheme L.obj)
      1 2 rfl fb (inferInstanceAs (_root_.IsNoetherian k (Cohomology (L.obj ⊗ (prime i).sheaf) 2)))
  have := Module.Finite.of_surjective v.toLinearMap v.surjective
  have van : Subsingleton (Cohomology P.obj 1) := by
    rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_eq_finrank_sub, z] at deg
    change (Module.finrank k (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 1) : ℤ) =
      Module.finrank k (Cohomology (InvertibleSheaf.trivial (prime i).subscheme).obj 0) at gen
    rw [← Module.finrank_zero_iff (R := k)]
    omega
  exact v.injective.subsingleton

theorem normal_layers (sq : h.entry i i = 0) (gen : (curveGenus k i : ℤ) = weight k i)
    (pos : 0 < n) (lt : n < orderOf (normalLine h i)) (L : InvertibleSheaf X)
    (rep : mk L = h.line (n • primeDiv i)) :
    Subsingleton (Cohomology (L.obj ⊗ (prime i ^ n).pushforwardSubscheme) 1) := by
  induction n, pos using Nat.le_induction generalizing L with
  | base =>
    rw [pow_one]
    exact normal_vanishing sq gen Nat.one_pos lt L rep
  | succ n pos ih =>
    let I := prime i
    rw [pow_succ']
    obtain ⟨f, g, z, ex, -⟩ := cartier_layer (h.cartier i) (TauCeti.isEffectiveCartier_pow
      (h.cartier i) n)
    refine subsingleton_cohomology_X₂ (shortExact_map_tensorLeft L.obj ex) 1 ?_
      (normal_vanishing sq gen (by omega) lt L rep)
    let M := (h.cartier i).toInvertibleSheaf
    let N := L.tensorProduct M
    have rep' : mk N = h.line (n • primeDiv i) := by
      rw [mk_tensorProduct, rep, succ_nsmul, h.line_add, h.line_prime, inv_mul_cancel_right]
    have van := ih (by omega) N rep'
    let a : N.obj ≅ L.obj ⊗ I.sheaf := L.tensorProductObjIso M ≪≫
      whiskerLeftIso L.obj (eqToIso (h.cartier i).toInvertibleSheaf_obj)
    let b := whiskerRightIso a (I ^ n).pushforwardSubscheme ≪≫ α_ _ _ _
    exact (cohomologyBaseLinearEquivOfIso k b 1).symm.injective.subsingleton

theorem normal_thickening (sq : h.entry i i = 0) (gen : (curveGenus k i : ℤ) = weight k i)
    (ord : orderOf (normalLine h i) = n) (pos : 0 < n) :
    LineBundleClass.pullback (prime i ^ n).subschemeι (h.line (n • primeDiv i)) = 1 := by
  obtain ⟨L, rep⟩ := mk_surjective (h.line (n • primeDiv i))
  have triv : LineBundleClass.pullback (prime i).subschemeι (mk L) = 1 := by
    rw [rep, line_nsmul, pullback_pow, ← ord]
    exact pow_orderOf_eq_one _
  rw [← rep]
  rcases n with _ | n
  · contradiction
  cases n with
  | zero => rw [zero_add, pow_one]; exact triv
  | succ n =>
    let I := prime i
    obtain ⟨f, g, z, ex, -⟩ := cartier_layer (h.cartier i) (TauCeti.isEffectiveCartier_pow
      (h.cartier i) (n + 1))
    have eq := (prime i).support_pow (n + 1 + 1) pos.ne'
    rw [pow_succ'] at eq ⊢
    refine trivial_extension eq L triv (L.obj ◁ g)
      (sections_surjective (shortExact_map_tensorLeft L.obj ex) ?_)
    let M := (h.cartier i).toInvertibleSheaf
    let N := L.tensorProduct M
    have rep' : mk N = h.line ((n + 1) • primeDiv i) := by
      rw [mk_tensorProduct, rep, succ_nsmul, h.line_add, h.line_prime, inv_mul_cancel_right]
    have van := normal_layers sq gen (Nat.succ_pos n) (by omega) N rep'
    let a : N.obj ≅ L.obj ⊗ I.sheaf := L.tensorProductObjIso M ≪≫
      whiskerLeftIso L.obj (eqToIso (h.cartier i).toInvertibleSheaf_obj)
    let b := whiskerRightIso a (I ^ (n + 1)).pushforwardSubscheme ≪≫ α_ _ _ _
    exact (cohomologyBaseLinearEquivOfIso k b 1).symm.injective.subsingleton

end Surfaces.Eff
