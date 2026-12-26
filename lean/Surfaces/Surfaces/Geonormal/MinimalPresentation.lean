/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RankTwoGenus
import all Surfaces.Geonormal.RankTwoGenus
import all Surfaces.Geonormal.PowerSeriesPresentation

/-! # Independence of the minimal presentation in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open MvPowerSeries IsLocalRing

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
  [IsNoetherianRing R] [Finite ι]

/-- Maps into a Noetherian local ring that agree on variables, with the first surjective, agree
modulo every power of the maximal ideal, hence on all series. -/
theorem presentation_ext (φ ψ : MvPowerSeries ι K →ₐ[K] R)
    (onto : Function.Surjective φ) (eq : ∀ i, φ (X i) = ψ (X i)) : φ = ψ := by
  let := Fintype.ofFinite ι
  have mem (i : ι) : φ (X i) ∈ maximalIdeal R := by
    rw [← map_maximalIdeal_of_surjective φ.toRingHom onto]
    apply Ideal.mem_map_of_mem
    rw [maximalIdeal_eq_span_range_X]
    exact Ideal.subset_span ⟨i, rfl⟩
  have approx (n : ℕ) (z : MvPowerSeries ι K) : φ z - ψ z ∈ maximalIdeal R ^ n := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      have hz : z - C (constantCoeff z) ∈ maximalIdeal (MvPowerSeries ι K) := by
        rw [maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C,
          sub_self]
      rw [maximalIdeal_eq_span_range_X, Ideal.mem_span_range_iff_exists_fun] at hz
      obtain ⟨a, ha⟩ := hz
      have h : ∑ i, (φ (a i) - ψ (a i)) * φ (X i) ∈ maximalIdeal R ^ n * maximalIdeal R :=
        Ideal.sum_mem _
          (fun i _ ↦ Ideal.mul_mem_mul (ih (a i)) (mem i))
      simp only [sub_mul, Finset.sum_sub_distrib] at h
      have p := congrArg φ ha
      have q := congrArg ψ ha
      simp only [map_sum, map_mul, map_sub, c_eq_algebraMap, AlgHom.commutes, ← eq] at p q
      rw [p, q, sub_sub_sub_cancel_right] at h
      rwa [pow_succ]
  apply DFunLike.ext
  intro z
  have h : φ z - ψ z ∈ ⨅ n : ℕ, maximalIdeal R ^ n := Ideal.mem_iInf.mpr (fun n ↦ approx n z)
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot, sub_eq_zero] at h

omit [IsNoetherianRing R] in
/-- Lifting the images of the variables through another minimal presentation
produces generators of the ambient maximal ideal. -/
theorem lifted_variables (φ ψ : MvPowerSeries ι K →ₐ[K] R)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (dim : (maximalIdeal R).spanFinrank = Nat.card ι)
    (v : ι → MvPowerSeries ι K) (hv : ∀ i, ψ (v i) = φ (X i)) :
    Ideal.span (Set.range v) = maximalIdeal _ := by
  let I := Ideal.span (Set.range v)
  let m := maximalIdeal (MvPowerSeries ι K)
  have mapped : I.map ψ = m.map ψ := by
    unfold I
    rw [Ideal.map_span, ← Set.range_comp, show ψ ∘ v = φ ∘ X from funext hv,
      Set.range_comp, ← Ideal.map_span, ← maximalIdeal_eq_span_range_X]
    exact (map_maximalIdeal_of_surjective φ.toRingHom hφ).trans
      (map_maximalIdeal_of_surjective ψ.toRingHom hψ).symm
  have h := congrArg (Ideal.comap ψ) mapped
  rw [Ideal.comap_map_of_surjective ψ hψ, Ideal.comap_map_of_surjective ψ hψ,
    ← RingHom.ker_eq_comap_bot] at h
  have sqr := kernel_order ψ hψ dim
  rw [sup_eq_left.mpr (sqr.trans (Ideal.pow_le_self (by decide : 2 ≠ 0)))] at h
  refine le_antisymm (le_sup_left.trans h.le) ?_
  have jac : m ≤ Ring.jacobson _ := (ringJacobson_eq_maximalIdeal _).ge
  refine Submodule.le_of_le_smul_of_le_jacobson m.fg_of_isNoetherianRing jac ?_
  rw [smul_eq_mul, ← sq]
  exact h.ge.trans (sup_le_sup_left sqr I)

/-- Minimal power series presentations of the same ring are related by a change
of coordinates over the coefficient field. -/
theorem presentation_change (φ ψ : MvPowerSeries ι K →ₐ[K] R)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (dim : (maximalIdeal R).spanFinrank = Nat.card ι) :
    ∃ e : MvPowerSeries ι K ≃ₐ[K] MvPowerSeries ι K, φ = ψ.comp e.toAlgHom := by
  let A := MvPowerSeries ι K
  obtain ⟨v, hv⟩ := hψ.comp_left (φ ∘ X)
  have lift (i) : ψ (v i) = φ (X i) := congrFun hv i
  have gen := lifted_variables φ ψ hφ hψ dim v lift
  have : IsAdicComplete (maximalIdeal A) A := by
    rw [maximalIdeal_eq_span_range_X]
    infer_instance
  have onto : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal A)).comp
      (algebraMap K A)) := bijective_algebraMap_residueField.surjective
  obtain ⟨f, hs, hc, fx⟩ := exists_surjective_ringHom_of_isAdicComplete _ onto v gen
  let g : A →ₐ[K] A := { f with commutes' := fun a ↦ DFunLike.congr_fun hc a }
  let e := AlgEquiv.ofBijective g ⟨RankTwo.injective f hs, hs⟩
  refine ⟨e, presentation_ext _ _ hφ fun i ↦ ?_⟩
  change φ (X i) = ψ (f (X i))
  rw [fx, lift]

/-- Transport the list of equations, preserving both regularity and its kernel ideal. -/
theorem transport_equations {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) (e : A ≃ₐ[K] A) (rs : List A)
    (reg : RingTheory.Sequence.IsRegular A rs)
    (ker : RingHom.ker (φ.comp e.toAlgHom) = Ideal.ofList rs) :
    RingTheory.Sequence.IsRegular A (rs.map e) ∧ RingHom.ker φ = Ideal.ofList (rs.map e) := by
  have eq : RingTheory.Sequence.IsRegular A rs ↔
      RingTheory.Sequence.IsRegular A (rs.map e) := by
    apply AddEquiv.isRegular_congr (e := e.toAddEquiv)
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr fun r _ x ↦ map_mul e r x
  refine ⟨eq.mp reg, ?_⟩
  change Ideal.comap e.toRingEquiv.toRingHom (RingHom.ker φ) = _ at ker
  have h := congrArg (Ideal.map e.toRingEquiv.toRingHom) ker
  rw [Ideal.map_comap_of_surjective e.toRingEquiv.toRingHom e.surjective, Ideal.map_ofList] at h
  exact h

/-- One minimal power series presentation by a regular sequence. -/
def OnePresentation (K R : Type*) [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
    (c : ℕ) : Prop :=
  ∃ φ : Ambient (Fin (c + 1)) K →ₐ[K] Hat R, Function.Surjective φ ∧
    ∃ rs : List (Ambient (Fin (c + 1)) K),
      RingTheory.Sequence.IsRegular (Ambient (Fin (c + 1)) K) rs ∧ RingHom.ker φ = Ideal.ofList rs

theorem OnePresentation.completeIntersection {c : ℕ} (h : OnePresentation K R c)
    (emb : (maximalIdeal R).spanFinrank = c + 2) : CompleteIntersection K R c := by
  obtain ⟨φ, hφ, rs, reg, ker⟩ := h
  intro ψ hψ
  have dim : (maximalIdeal (Hat R)).spanFinrank = Nat.card (Unit ⊕ Fin (c + 1)) := by
    rw [AdicCompletion.spanFinrank_maximalIdeal_eq, emb]
    simp [Nat.card_eq_fintype_card]
    omega
  obtain ⟨e, rfl⟩ := presentation_change φ ψ hφ hψ dim
  exact ⟨rs.map e, transport_equations ψ e rs reg ker⟩

/-- With the residue field and embedding dimension fixed, it suffices to verify
the complete intersection condition for one minimal presentation. -/
theorem completeIntersection_iff_onePresentation {c : ℕ}
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (emb : (maximalIdeal R).spanFinrank = c + 2) :
    CompleteIntersection K R c ↔ OnePresentation K R c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.completeIntersection emb⟩
  obtain ⟨v, hv⟩ := generators _ (maximalIdeal R).fg_of_isNoetherianRing emb.le
  let e : (Unit ⊕ Fin (c + 1)) ≃ Fin (c + 2) := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨φ, hs, _⟩ := presentation res (v ∘ e) (by rw [e.surjective.range_comp, hv])
  exact ⟨φ, hs, h φ hs⟩

end Surfaces.Geonormal.Taylor
