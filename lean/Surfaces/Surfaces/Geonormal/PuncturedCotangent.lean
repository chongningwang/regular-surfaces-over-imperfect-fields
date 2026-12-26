/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.NodeExclusion
import all Surfaces.Geonormal.NodeExclusion
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-! # Differential fibers on the punctured spectrum of a normal surface -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open IsLocalRing KaehlerDifferential TensorProduct Submodule.IsPrincipal

universe u
variable (K : Type u) [Field K]

/-- In the conormal sequence for a principal kernel, the kernel of the differential
map is spanned by the differential of a generator. -/
theorem conormal_rank_bound (A B : Type u) [CommRing A] [Field B] [Algebra K A]
    [Algebra A B] [Algebra K B] [IsScalarTower K A B]
    (surj : Function.Surjective (algebraMap A B)) [IsPrincipalIdealRing A] :
    Module.rank B (B ⊗[A] KaehlerDifferential K A) ≤
      Module.rank B (KaehlerDifferential K B) +
        if RingHom.ker (algebraMap A B) = ⊥ then 0 else 1 := by
  classical
  let I := RingHom.ker (algebraMap A B)
  let f := mapBaseChange K A B
  let z : I := ⟨generator I, generator_mem I⟩
  let v := kerToTensor K A B z
  have le : LinearMap.ker f ≤ Submodule.span B {v} := by
    intro w hw
    have hw' : w ∈ (LinearMap.ker f).restrictScalars A := hw
    rw [show f = mapBaseChange K A B from rfl, ← range_kerCotangentToTensor K A B surj] at hw'
    obtain ⟨b, rfl⟩ := hw'
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ b
    obtain ⟨c, hc⟩ := (mem_iff_generator_dvd I).mp a.prop
    have eq : a = c • z := Subtype.ext (hc.trans (mul_comm _ _))
    rw [eq, map_smul, map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  rw [← f.rank_range_add_rank_ker]
  refine add_le_add f.range.rank_le ((Submodule.rank_mono le).trans ?_)
  split
  · rename_i h
    have hz : z = 0 := Subtype.ext (show z.val ∈ (⊥ : Ideal A) from h ▸ z.prop)
    simp [v, hz]
  · exact (rank_span_le _).trans (by simp)

variable {R : Type u} [CommRing R] [Algebra K R]

/-- Localizing before taking the differential fiber leaves its dimension unchanged. -/
theorem localized_fiber_rank (P : Ideal R) [P.IsPrime] :
    Module.rank P.ResidueField (P.ResidueField ⊗[R] KaehlerDifferential K R) =
      Module.rank P.ResidueField
        (P.ResidueField ⊗[Localization.AtPrime P]
          KaehlerDifferential K (Localization.AtPrime P)) := by
  let A := Localization.AtPrime P
  have et := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) P.primeCompl
  let e := (isBaseChange_of_formallyEtale K R A).equiv
  let d := AlgebraTensorModule.cancelBaseChange R A P.ResidueField P.ResidueField
    (KaehlerDifferential K R)
  exact (d.symm.trans (AlgebraTensorModule.congr (LinearEquiv.refl _ _) e)).rank_eq

variable [IsLocalRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- The remaining field calculation at each nonclosed prime. -/
def ResidueDifferentialBound (K R : Type u) [Field K] [CommRing R] [Algebra K R]
    [IsLocalRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], P ≠ maximalIdeal R →
    Module.rank P.ResidueField (KaehlerDifferential K P.ResidueField) ≤
      if P = ⊥ then 2 else 1

omit [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] in
/-- Off the closed point of a two-dimensional local ring, primes have height at most one. -/
theorem punctured_height_le_one (dim : ringKrullDim R = 2) {P : Ideal R} [hp : P.IsPrime]
    (ne : P ≠ maximalIdeal R) : P.height ≤ 1 := by
  have lt : P < maximalIdeal R := lt_of_le_of_ne (le_maximalIdeal hp.ne_top) ne
  have h := Ideal.height_add_one_le_of_lt_of_isPrime lt
  have hm : (maximalIdeal R).height = 2 := by
    apply WithBot.coe_eq_coe.mp
    rw [maximalIdeal_height_eq_ringKrullDim, dim]
    norm_num
  rw [hm] at h
  exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    (h.trans (by norm_num))

/-- Normality makes the nonclosed localizations principal ideal rings. The generic
point contributes no conormal term and a height-one point contributes at most one. -/
theorem punctured_of_normal (dim : ringKrullDim R = 2)
    (res : ResidueDifferentialBound K R) : PuncturedDifferentialBound K R := by
  intro P hp ne
  have small := punctured_height_le_one dim ne
  let A := Localization.AtPrime P
  have pid := IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one small A
  rw [localized_fiber_rank]
  refine (conormal_rank_bound K A P.ResidueField residue_surjective).trans ?_
  have bound := res P ne
  by_cases eq : P = ⊥
  · have hk : RingHom.ker (algebraMap A P.ResidueField) = ⊥ := by
      change RingHom.ker (residue A) = ⊥
      rw [ker_residue, ← IsLocalization.AtPrime.map_eq_maximalIdeal P A]
      exact (congrArg (Ideal.map (algebraMap R A)) eq).trans Ideal.map_bot
    simpa [hk, eq] using bound
  · rw [ite_eq_right eq] at bound
    split
    · simpa using (bound.trans (by norm_num : (1 : Cardinal.{u}) ≤ 2))
    · exact (add_le_add_left bound 1).trans (by norm_num)

end Surfaces.Geonormal.Taylor
