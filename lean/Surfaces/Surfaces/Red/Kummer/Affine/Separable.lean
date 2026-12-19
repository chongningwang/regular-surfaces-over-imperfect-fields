/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Affine.GeometricOpen
public import Surfaces.Red.Frobenius.Extension
public import TauCeti.RingTheory.TensorProduct.Reduced
public import TauCeti.RingTheory.RegularLocalRing.Flat

/-! # Regularity after a separable algebraic extension of the ground field -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

open scoped TensorProduct
open IsLocalRing

private theorem regular_integral {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Module.Flat A B] [IsRegularRing A] [IsNoetherianRing B]
    (rad : ∀ P : Ideal A, P.IsPrime → (P.map (algebraMap A B)).IsRadical) :
    IsRegularRing B := by
  apply isRegularRing_iff.mpr
  intro Q hQ
  let P := Q.under A
  let L := Localization.AtPrime Q
  let f := algebraMap A B
  let g := Localization.localRingHom P Q f rfl
  let := g.toAlgebra
  have flat : f.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Module.Flat (Localization.AtPrime P) L := flat.localRingHom Q P rfl
  have := isRegularRing_iff.mp ‹IsRegularRing A› P
  apply TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq (R := Localization.AtPrime P)
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P, Ideal.map_map]
  have comp : g.comp (algebraMap A (Localization.AtPrime P)) = (algebraMap B L).comp f :=
    RingHom.ext (Localization.localRingHom_to_map P Q f rfl)
  change P.map (g.comp _) = maximalIdeal L
  rw [comp, ← Ideal.map_map]
  have le : (P.map f).map (algebraMap B L) ≤ maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q]
    exact Ideal.map_mono (Ideal.map_comap_le)
  apply le.antisymm
  nth_rw 1 [← (rad P inferInstance).radical]
  rw [IsLocalization.map_radical Q.primeCompl, Ideal.radical_eq_sInf]
  apply le_sInf
  rintro J ⟨hle, hj⟩
  have sub : J.under B ≤ Q := by
    apply le_trans _ (IsLocalization.AtPrime.under_maximalIdeal L Q).le
    exact Ideal.comap_mono (le_maximalIdeal_of_isPrime J)
  have eq : J.under B = Q := by
    by_contra ne
    exact (Ideal.IsIntegral.under_lt_under (R := A) (lt_of_le_of_ne sub ne)).not_ge
      (Ideal.map_le_iff_le_comap.mp (Ideal.map_le_iff_le_comap.mp hle))
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q]
  apply le_trans (Ideal.map_mono eq.ge)
  exact (IsLocalization.map_under Q.primeCompl L J).le

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsSeparable k K]

private theorem regular_tensor (A : Type u) [CommRing A] [Algebra k A] [IsRegularRing A]
    [IsNoetherianRing (A ⊗[k] K)] : IsRegularRing (A ⊗[k] K) := by
  apply regular_integral (A := A)
  intro P hP
  rw [Ideal.isRadical_iff_quotient_reduced]
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (A ⊗[k] K) P).toRingEquiv.trans
    ((Algebra.TensorProduct.comm A (A ⊗[k] K) (A ⧸ P)).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k A A (A ⧸ P) K).toRingEquiv)
  exact isReduced_of_injective e e.injective

private theorem regular_pushout {A B : CommRingCat.{u}} [IsRegularRing A] [IsNoetherianRing B]
    (a : CommRingCat.of k ⟶ A) (b : CommRingCat.of K ⟶ B) (i : A ⟶ B)
    (sq : IsPushout a (CommRingCat.ofHom (algebraMap k K)) i b) : IsRegularRing B := by
  let : Algebra k A := a.hom.toAlgebra
  let e := ((CommRingCat.isPushout_tensorProduct k A K).isoIsPushout A _ sq)
    |>.commRingCatIsoToRingEquiv
  have := isNoetherianRing_of_ringEquiv B e.symm
  have := regular_tensor (k := k) (K := K) A
  exact IsRegularRing.of_ringEquiv e

set_option backward.isDefEq.respectTransparency.types false in
/-- The extension may be infinite, as needed for the separable closure. -/
theorem regular_separable {X : Scheme.{u}} [IsRegular X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (K : Type u) [Field K] [Algebra k K] [Algebra.IsSeparable k K] :
    IsRegular (pullback f (Spec.algebraMap k K) : Scheme) := by
  let g := Spec.algebraMap k K
  let r := pullback.fst f g
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsAffineHom r := MorphismProperty.pullback_fst f g (inferInstanceAs (IsAffineHom g))
  let : (pullback f g : Scheme).Over (Spec (.of K)) := ⟨pullback.snd f g⟩
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)
  have sq : IsPullback r (pullback f g ↘ Spec (.of K)) f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback f g
  apply isRegular_iff_forall_exists_affineOpens.mpr
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (r x)) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have aff := hU.preimage r
  refine ⟨⟨_, aff⟩, hx, ?_⟩
  have := IsRegular.component_regular (X := X) ⟨U, hU⟩
  have := IsLocallyNoetherian.component_noetherian (X := pullback f g) ⟨_, aff⟩
  exact regular_pushout (k := k) (K := K) _ _ _
    (isPushout_baseRingToStructurePresheaf_app_of_flat sq hU.isCompact hU.isQuasiSeparated rfl)

end Surfaces.Red.Kummer
