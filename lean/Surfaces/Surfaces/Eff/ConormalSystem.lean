/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalThickening
public import Surfaces.Eff.ThickeningGrowth

/-! # Sections of large multiples of a curve with torsion normal bundle

The functions on a multiple D with trivial conormal give sections of
O(D) on D. The obstruction to extending them has dimension at most
the irregularity of the surface.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules MonoidalCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {I : X.IdealSheafData} {h : RegularSurface k X}
  {i : CodimensionOnePoint X} {m n p : ℕ}

theorem TrivialConormal.upper (h : RegularSurface k X) (t : TrivialConormal I)
    (L : InvertibleSheaf X) (rep : mk L * mk t.choose.toInvertibleSheaf = 1) :
    Module.finrank k (Cohomology I.pushforwardSubscheme 0) ≤
      Module.finrank k (Cohomology L.obj 0) +
      Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  let M := t.choose.toInvertibleSheaf
  let N := L.tensorProduct M
  let O := InvertibleSheaf.trivial X
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk N = mk O from
    (mk_tensorProduct L M).trans rep)
  let a : O.obj ≅ L.obj ⊗ I.sheaf := e.symm ≪≫ L.tensorProductObjIso M ≪≫
    whiskerLeftIso L.obj (eqToIso t.choose.toInvertibleSheaf_obj)
  let b : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have fa := (finiteDimensional_cohomology_congr k a 1).mp
    (h.cohomologyBounds.finite _ 1 (by decide))
  have fb := (finiteDimensional_cohomology_congr k b 0).mpr
    (h.cohomologyBounds.finite _ 0 (by decide))
  have le := h0_quotient_bound (k := k) (I.shortExact_tensor_toPushforwardSubscheme L.obj) fa fb
  obtain ⟨c⟩ := LinearSystem.quotient_iso I L (by
    rw [← pullback_mk, eq_inv_of_mul_eq_one_left rep, pullback_inv, t.choose_spec, inv_one])
  rw [← (cohomologyBaseLinearEquivOfIso k c 0).finrank_eq,
    ← (cohomologyBaseLinearEquivOfIso k b 0).finrank_eq,
    (cohomologyBaseLinearEquivOfIso k a 1).finrank_eq]
  exact le

theorem multiple_ideal (h : RegularSurface k X) (i : CodimensionOnePoint X) (m : ℕ)
    (d : (prime i ^ m).IsEffectiveCartier) :
    h.line (m • primeDiv i) * mk d.toInvertibleSheaf = 1 := by
  rw [line_nsmul, primeDiv, h.line_prime, mk_toInvertibleSheaf_pow (h.cartier i) m,
    inv_pow, inv_mul_cancel]

theorem trivial_conormal (sq : h.entry i i = 0) (gen : (curveGenus k i : ℤ) = weight k i)
    (ord : orderOf (normalLine h i) = n) (pos : 0 < n) :
    TrivialConormal (prime i ^ n) := by
  let e := TauCeti.isEffectiveCartier_pow (h.cartier i) n
  refine ⟨e, ?_⟩
  rw [eq_inv_of_mul_eq_one_right (multiple_ideal h i n e), pullback_inv,
    normal_thickening sq gen ord pos, inv_one]

theorem conormal_system [Fact p.Prime] [CharP k p]
    (sq : h.entry i i = 0) (gen : (curveGenus k i : ℤ) = weight k i)
    (tor : IsOfFinOrder (normalLine h i)) :
    ∃ (m : ℕ) (L : InvertibleSheaf X), mk L = h.line (m • primeDiv i) ∧
      1 < Module.finrank k (Cohomology L.obj 0) := by
  let n := orderOf (normalLine h i)
  have pos : 0 < n := orderOf_pos_iff.mpr tor
  have t := trivial_conormal sq gen rfl pos
  have zero : (p : Γ(X, ⊤)) = 0 := by
    rw [← map_natCast (baseRingToGlobalSections k X), CharP.cast_eq_zero k p, map_zero]
  have mem : ((prime i ^ n).support : Set X).Nonempty := by
    rw [Scheme.IdealSheafData.support_pow _ _ pos.ne']
    exact ⟨i, (LinearSystem.prime_mem _ _).mpr (specializes_refl _)⟩
  let r := Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) + 2
  have lo := t.many h mem zero r
  have thick := t.iterate zero r
  rw [← pow_mul] at lo thick
  obtain ⟨L, rep⟩ := mk_surjective (h.line ((n * p ^ r) • primeDiv i))
  have hi := thick.upper h L (by rw [rep]; exact multiple_ideal h i _ _)
  exact ⟨_, L, rep, by have b := lo.trans hi; unfold r at b; omega⟩

end Surfaces.Eff
