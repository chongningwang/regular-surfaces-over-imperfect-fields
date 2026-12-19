/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Frobenius.Principal
public import Surfaces.Red.Intersection.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes

/-! # Equations for p times a prime on the local scheme of a point -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme IsLocalRing

namespace Surfaces.Red.Frobenius

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
  {p : ℕ}

omit [IsNormalScheme X] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] in
theorem height_of_specializes {x : X} {t : CodimensionOnePoint X} (sp : (t : X) ⤳ x) :
    ((maximalIdeal (X.presheaf.stalk (t : X))).comap
      (X.presheaf.stalkSpecializes sp).hom).height = 1 := by
  obtain ⟨z, hz, hz', eq⟩ := exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq
    ((maximalIdeal (X.presheaf.stalk (t : X))).comap (X.presheaf.stalkSpecializes sp).hom)
  have e : z = (t : X) := by
    apply Inseparable.eq
    rw [inseparable_iff_specializes_and]
    exact ⟨
      (specializes_of_comap_stalkSpecializes_maximalIdeal_le hz' sp eq.le),
      (specializes_of_comap_stalkSpecializes_maximalIdeal_le sp hz' eq.ge)⟩
  rw [← hz, e, t.property]

/-- Clear the denominator of a uniformizer at a codimension-one generization. -/
theorem uniformizer {x : X} {t : CodimensionOnePoint X} (sp : (t : X) ⤳ x) :
    ∃ b : X.presheaf.stalk x, b ≠ 0 ∧
      X.ord (algebraMap (X.presheaf.stalk x) X.functionField b) t = 1 := by
  let B := X.presheaf.stalk x
  let L := X.presheaf.stalk (t : X)
  let φ := (X.presheaf.stalkSpecializes sp).hom
  let Q := (maximalIdeal L).comap φ
  let _ := φ.toAlgebra
  have : IsLocalization.AtPrime L Q := isLocalization_stalkSpecializes sp
  have : IsDiscreteValuationRing L := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible L
  obtain ⟨⟨b, s⟩, eq⟩ := IsLocalization.surj Q.primeCompl π
  change π * φ s.val = φ b at eq
  have unit : IsUnit (φ s.val) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff L Q s.val).mpr s.property
  refine ⟨b, fun e ↦ (mul_ne_zero hπ.ne_zero unit.ne_zero) (eq.trans (by rw [e, map_zero])), ?_⟩
  rw [ord_algebraMap_stalk_of_specializes t.property sp]
  have val : Ring.ord L (φ b) = 1 := by
    rw [Ring.ord, ← eq, Ideal.span_singleton_mul_right_unit unit, ← hπ.maximalIdeal_eq,
      Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
    exact (maximalIdeal.isMaximal _).out
  rw [val, ENat.toNat_one, Nat.cast_one]

theorem local_orders {x : X} (t : CodimensionOnePoint X) (sp : (t : X) ⤳ x)
    {A : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (f : A →+* X.presheaf.stalk x) (inj : Function.Injective f)
    (hp : 0 < p) (height : HeightOne p f) :
    ∃ g : Additive X.functionFieldˣ, ∀ y : CodimensionOnePoint X, (y : X) ⤳ x →
      SchemeWeilDivisor.orderAt y g = (Finsupp.single t (p : ℤ)) y := by
  let B := X.presheaf.stalk x
  let Q := (maximalIdeal (X.presheaf.stalk (t : X))).comap (X.presheaf.stalkSpecializes sp).hom
  let j := algebraMap B X.functionField
  let _ := f.toAlgebra
  have h : HeightOne p (algebraMap A B) := height
  have := h.integral hp
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  obtain ⟨b, hb, one⟩ := uniformizer sp
  have mem : b ∈ Q := by
    by_contra out
    have zero := (ord_algebraMap_stalk_eq_zero_iff t.property sp hb).mpr out
    exact one_ne_zero (one.symm.trans zero)
  obtain ⟨c, d, eq, hd, supp⟩ := h.localEquation hp Q (height_of_specializes sp) b mem hb
  have ne := (mul_ne_zero_iff.mp (show c * d ≠ 0 by rw [← eq]; exact pow_ne_zero _ hb))
  have jc : j c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B _)).mpr ne.1
  have jd : j d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B _)).mpr ne.2
  refine ⟨Additive.ofMul (Units.mk0 _ jc), fun y hy ↦ ?_⟩
  rw [SchemeWeilDivisor.orderAt_apply]
  change X.ord (j c) (y : X) = _
  by_cases e : y = t
  · subst y
    have zd := (ord_algebraMap_stalk_eq_zero_iff t.property sp ne.2).mpr hd
    have val := congrArg (fun z ↦ X.ord (j z) (t : X)) eq
    change X.ord (j (b ^ p)) (t : X) = X.ord (j (c * d)) (t : X) at val
    rw [map_pow, X.ord_pow, map_mul, X.ord_mul jc jd, one, zd, mul_one, add_zero] at val
    rw [Finsupp.single_eq_same, val]
  · rw [Finsupp.single_eq_of_ne e]
    apply (ord_algebraMap_stalk_eq_zero_iff y.property hy ne.1).mpr
    intro mem'
    have le := (supp _ (Ideal.comap_isPrime _ _) |>.mp mem')
    exact e (CodimensionOnePoint.eq_of_specializes
      (specializes_of_comap_stalkSpecializes_maximalIdeal_le sp hy le)).symm

end Surfaces.Red.Frobenius
