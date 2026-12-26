/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.TaylorSection
import all Surfaces.Geonormal.TaylorSection
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Nakayama

/-! # Completed Taylor sections and lifting defining equations in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open AdicCompletion hiding map_zero

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
  (D : Derivation K R R) (I : Ideal R)

theorem derivative_mem (n : ℕ) {x : R} (hx : x ∈ I ^ (n + 1)) : D x ∈ I ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      apply Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
      rw [pow_succ', ← smul_eq_mul]
      exact Submodule.smul_mem_smul hb (ih ha)
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb

private def diffSeq (a : AdicCauchySequence I R) : AdicCauchySequence I R :=
  AdicCauchySequence.mk I R (fun n ↦ D (a (n + 1))) fun n ↦ by
    have h := SModEq.sub_mem.mp (a.property (Nat.le_succ (n + 1)))
    rw [smul_eq_mul, Ideal.mul_top] at h
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
    exact derivative_mem D I n h

private def diff (x : AdicCompletion I R) :=
  mk I R (diffSeq D I ((mk_surjective I R) x).choose)

private theorem diff_eval (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : evalₐ I (n + 1) x = Ideal.Quotient.mk _ a) :
    evalₐ I n (diff D I x) = Ideal.Quotient.mk _ (D a) := by
  let b := ((mk_surjective I R) x).choose
  have hb : mk I R b = x := ((mk_surjective I R) x).choose_spec
  rw [← hb, evalₐ_mk] at ha
  rw [diff, evalₐ_mk]
  change Ideal.Quotient.mk _ (D (b (n + 1))) = _
  rw [Ideal.Quotient.eq, ← map_sub]
  exact derivative_mem D I n (Ideal.Quotient.eq.mp ha)

private theorem diff_of (a : R) : diff D I (of I R a) = of I R (D a) := by
  apply ext_evalₐ
  intro n
  rw [diff_eval D I _ n a (evalₐ_of _ _ _), evalₐ_of]

private theorem diff_mul (x y : AdicCompletion I R) :
    diff D I (x * y) = x * diff D I y + y * diff D I x := by
  obtain ⟨a, rfl⟩ := mk_surjective I R x
  obtain ⟨b, rfl⟩ := mk_surjective I R y
  apply ext_evalₐ
  intro n
  have ha := evalₐ_mk I (n + 1) a
  have hb := evalₐ_mk I (n + 1) b
  rw [diff_eval D I _ n (a (n + 1) * b (n + 1)) (by rw [map_mul, ha, hb, map_mul]),
    map_add (evalₐ I n), map_mul (evalₐ I n), map_mul (evalₐ I n),
    diff_eval D I _ n _ ha, diff_eval D I _ n _ hb,
    evalₐ_mk, evalₐ_mk, ← AdicCompletion.Ideal.mk_eq_mk I (Nat.le_succ n) a,
    ← AdicCompletion.Ideal.mk_eq_mk I (Nat.le_succ n) b, D.leibniz, smul_eq_mul, smul_eq_mul,
    map_add, map_mul, map_mul]

/-- Differentiate Cauchy representatives with one extra order of precision. -/
def completedDerivation : Derivation K (AdicCompletion I R) (AdicCompletion I R) where
  toFun := diff D I
  map_add' x y := by
    apply ext_evalₐ
    intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) y)
    rw [diff_eval D I _ n (a + b) (by rw [map_add, map_add, ha, hb]), map_add (evalₐ I n),
      diff_eval D I _ n _ ha.symm, diff_eval D I _ n _ hb.symm, map_add, map_add]
  map_smul' c x := by
    change diff D I (c • x) = c • diff D I x
    rw [Algebra.smul_def, Algebra.smul_def, diff_mul, AdicCompletion.algebraMap_apply,
      diff_of, D.map_algebraMap, map_zero, mul_zero, add_zero]
  map_one_eq_zero' := by
    change diff D I (of I R 1) = 0
    rw [diff_of]
    simp
  leibniz' := diff_mul D I

theorem completedDerivation_of (a : R) :
    completedDerivation D I (algebraMap R (AdicCompletion I R) a) =
      algebraMap R (AdicCompletion I R) (D a) := diff_of D I a

variable {p : ℕ} [CharP K p] (hp : p.Prime) {t : R}

/-- The Taylor section on the completion, for the image of the same parameter. -/
def completedSplit (hit : D t = 1) :=
  split (completedDerivation D I) hp
    (t := algebraMap R (AdicCompletion I R) t) (by rw [completedDerivation_of, hit, map_one])

theorem reduce_completedSplit (hit : D t = 1)
    (x : AdicCompletion I R ⧸ Ideal.span {algebraMap R (AdicCompletion I R) t}) :
    Ideal.Quotient.factorₐ K (below hp _) (completedSplit D I hp hit x) = x :=
  reduce_split _ _ _ _

/-- Passing to the completion preserves the chosen representatives of
Taylor lifts, so the variables can already be chosen in the local ring. -/
theorem completedSplit_lift (hit : D t = 1) (x y : R)
    (lift : Ideal.Quotient.mkₐ K (Ideal.span {t ^ p}) y =
      split D hp hit (Ideal.Quotient.mkₐ K (Ideal.span {t}) x)) :
    let j := algebraMap R (AdicCompletion I R)
    Ideal.Quotient.mkₐ K (Ideal.span {(j t) ^ p}) (j y) =
      completedSplit D I hp hit (Ideal.Quotient.mkₐ K (Ideal.span {j t}) (j x)) := by
  let j := IsScalarTower.toAlgHom K R (AdicCompletion I R)
  let q := Ideal.Quotient.mkₐ K (Ideal.span {t ^ p})
  let Q := Ideal.Quotient.mkₐ K (Ideal.span {(j t) ^ p})
  let L := Ideal.Quotient.liftₐ (Ideal.span {t ^ p}) (Q.comp j) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have zero : Q ((j t) ^ p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [AlgHom.comp_apply, map_mul, map_pow, map_mul, zero, zero_mul])
  have iter (n : ℕ) : (completedDerivation D I)^[n] (j x) = j (D^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' D, ih]
      exact completedDerivation_of D I _
  change L (q y) = ∑ n ∈ Finset.range p, term (completedDerivation D I) Q (-Q (j t)) (j x) n
  change q y = ∑ n ∈ Finset.range p, term D q (-q t) x n at lift
  rw [lift, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [term, term, map_mul, map_mul, map_pow, map_neg, L.commutes, iter]
  rfl

section Series

open MvPowerSeries IsLocalRing

variable {ι A : Type*} [Finite ι] [CommRing A] [Algebra K A]

private theorem approximate (F : MvPowerSeries ι K) (n : ℕ) :
    ∃ P : MvPolynomial ι K, F - ↑P ∈ (Ideal.span (.range X) : Ideal (MvPowerSeries ι K)) ^ n := by
  let J := MvPolynomial.idealOfVars ι K
  let e := toAdicCompletionAlgEquiv ι K
  obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval J _ n (e F))
  refine ⟨P, ?_⟩
  have h : e F - algebraMap _ (AdicCompletion J _) P ∈
      J ^ n • (⊤ : Submodule (MvPolynomial ι K) (AdicCompletion J (MvPolynomial ι K))) := by
    rw [pow_smul_top_eq_ker_eval (MvPolynomial.fg_idealOfVars ι K), LinearMap.mem_ker,
      map_sub, sub_eq_zero]
    exact hP.symm
  rw [Ideal.smul_top_eq_map, Ideal.map_pow, Submodule.restrictScalars_mem] at h
  have he : Ideal.map e (Ideal.span (Set.range X)) = J.map (algebraMap _ _) := by
    unfold J MvPolynomial.idealOfVars
    rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext i
    change e (X i) = algebraMap (MvPolynomial ι K) _ (MvPolynomial.X i)
    rw [← MvPolynomial.coe_X, ← e.commutes]
    rfl
  rw [← he, ← Ideal.map_pow, ← e.commutes P, ← map_sub] at h
  exact (Ideal.mem_map_iff_of_surjective e e.surjective).mp h |>.elim
    fun _ h ↦ e.injective h.2 ▸ h.1

/-- In a Noetherian local target, the images of the variables determine a
formal series map whenever they lie in the maximal ideal. -/
theorem series_ext [IsLocalRing A] [IsNoetherianRing A]
    (f g : MvPowerSeries ι K →ₐ[K] A)
    (small : ∀ i, f (X i) ∈ maximalIdeal A) (agree : ∀ i, f (X i) = g (X i)) : f = g := by
  have poly : f.comp (MvPolynomial.coeToMvPowerSeries.algHom K) =
      g.comp (MvPolynomial.coeToMvPowerSeries.algHom K) := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (↑(MvPolynomial.X i : MvPolynomial ι K)) = g (↑(MvPolynomial.X i : MvPolynomial ι K))
    rw [MvPolynomial.coe_X, agree]
  apply AlgHom.ext
  intro F
  apply sub_eq_zero.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    Ideal.IsPrime.ne_top']
  rw [Submodule.mem_iInf]
  intro n
  obtain ⟨P, hP⟩ := approximate F n
  have aux (u : MvPowerSeries ι K →ₐ[K] A) (hu : ∀ i, u (X i) ∈ maximalIdeal A) :
      u F - u ↑P ∈ maximalIdeal A ^ n := by
    have le : Ideal.map u (Ideal.span (Set.range X)) ≤ maximalIdeal A := by
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hu i
    rw [← map_sub]
    apply Ideal.pow_right_mono le n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem u hP
  have eq : f ↑P = g ↑P := DFunLike.congr_fun poly P
  have h := (maximalIdeal A ^ n).sub_mem (aux f small)
    (aux g (fun i ↦ by rw [← agree]; exact small i))
  rwa [eq, sub_sub_sub_cancel_right] at h

end Series

open IsLocalRing

variable {S A κ : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [CommRing A] [Algebra K S] [Algebra K A]

omit [CharP K p] in
include hp in
/-- Correct equations by multiples of the p-th power. Regularity gives the
intersection identity needed to apply Nakayama to the presentation kernel. -/
theorem generate (φ : S →ₐ[K] A) (surj : Function.Surjective φ)
    (u : S) (hu : u ∈ maximalIdeal S) (reg : ∀ a, φ u * a = 0 → a = 0)
    (f : κ → S) (modu : RingHom.ker φ ≤ Ideal.span (Set.range f) ⊔ Ideal.span {u})
    (vanish : ∀ i, φ (f i) ∈ Ideal.span {φ u ^ p}) :
    ∃ h : κ → S, RingHom.ker φ = Ideal.span (Set.range (fun i ↦ f i + u ^ p * h i)) := by
  have corr (i : κ) : ∃ b, φ (f i + u ^ p * b) = 0 := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (vanish i)
    obtain ⟨b, hb⟩ := surj (-a)
    exact ⟨b, by rw [map_add, map_mul, map_pow, hb, ha, mul_neg, add_neg_cancel]⟩
  choose h hh using corr
  let J := Ideal.span (Set.range (fun i ↦ f i + u ^ p * h i))
  have sub : J ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hh i
  refine ⟨h, le_antisymm ?_ sub⟩
  have le : RingHom.ker φ ≤ J ⊔ Ideal.span {u} := by
    refine modu.trans (sup_le (Ideal.span_le.mpr ?_) le_sup_right)
    rintro _ ⟨i, rfl⟩
    have mem : f i + u ^ p * h i ∈ J := Ideal.subset_span ⟨i, rfl⟩
    have div : u ^ p * h i ∈ Ideal.span {u} :=
      Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ hp.ne_zero) _)
    exact Submodule.mem_sup.mpr ⟨_, mem, _, (Ideal.span {u}).neg_mem div, by simp⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (RingHom.ker φ).fg_of_isNoetherianRing
    (I := Ideal.span {u}) (by rw [ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem]
                              exact hu)
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (le hx)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have zero := RingHom.mem_ker.mp hx
  rw [map_add, RingHom.mem_ker.mp (sub ha), zero_add, map_mul] at zero
  exact Submodule.mem_sup.mpr ⟨a, ha, u * c,
    Ideal.mem_span_singleton_mul.mpr ⟨c, RingHom.mem_ker.mpr (reg _ zero), rfl⟩, rfl⟩

open MvPowerSeries

/-- Given a presentation of the completed ring and equations on the special
fiber, lift them using only the prescribed images of the variables. -/
theorem formalEquations {ι : Type*} [Finite ι]
    (φ : S →ₐ[K] A) (surj : Function.Surjective φ) (u : S) (hu : u ∈ maximalIdeal S)
    (reg : ∀ a, φ u * a = 0 → a = 0)
    (inc : MvPowerSeries ι K →ₐ[K] S) (small : ∀ i, inc (X i) ∈ maximalIdeal S)
    (fiber : MvPowerSeries ι K →ₐ[K] A ⧸ Ideal.span {φ u})
    (δ : Derivation K A A) (hit : δ (φ u) = 1)
    (lifts : ∀ i, Ideal.Quotient.mkₐ K (Ideal.span {φ u ^ p}) (φ (inc (X i))) =
      split δ hp hit (fiber (X i)))
    (f : κ → MvPowerSeries ι K) (relations : ∀ i, fiber (f i) = 0)
    (modu : RingHom.ker φ ≤ Ideal.span (Set.range (inc ∘ f)) ⊔ Ideal.span {u}) :
    ∃ h : κ → S, RingHom.ker φ =
      Ideal.span (Set.range (fun i ↦ inc (f i) + u ^ p * h i)) := by
  apply generate hp φ surj u hu reg (inc ∘ f) modu
  let J := Ideal.span {φ u ^ p}
  let q := Ideal.Quotient.mkₐ K J
  have eq : q.comp (φ.comp inc) = (split δ hp hit).comp fiber := by
    rcases subsingleton_or_nontrivial (A ⧸ J) with h | h
    · exact Subsingleton.elim _ _
    let r := (q.comp φ).toRingHom
    have onto : Function.Surjective r :=
      (show Function.Surjective q from Ideal.Quotient.mk_surjective).comp surj
    have := IsLocalHom.of_surjective r onto
    have := IsLocalRing.of_surjective r onto
    have := isNoetherianRing_of_surjective S _ r onto
    apply series_ext _ _ _ lifts
    intro i
    change r (inc (X i)) ∈ maximalIdeal _
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact (mem_maximalIdeal _).mp (small i)
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q.comp (φ.comp inc) (f i) = 0
  rw [eq, AlgHom.comp_apply, relations, map_zero]

/-- For a presentation of the completion, it suffices to choose the
Taylor lifts in R and take equations generating the special fiber kernel. -/
theorem completedEquations {ι : Type*} [Finite ι] (hit : D t = 1)
    (φ : S →ₐ[K] AdicCompletion I R) (surj : Function.Surjective φ)
    (u : S) (hu : u ∈ maximalIdeal S) (param : φ u = algebraMap R (AdicCompletion I R) t)
    (reg : ∀ a, φ u * a = 0 → a = 0)
    (inc : MvPowerSeries ι K →ₐ[K] S) (small : ∀ i, inc (X i) ∈ maximalIdeal S)
    (expand : ∀ a, ∃ F, a - inc F ∈ Ideal.span {u})
    (x y : ι → R)
    (lifts : ∀ i, Ideal.Quotient.mkₐ K (Ideal.span {t ^ p}) (y i) =
      split D hp hit (Ideal.Quotient.mkₐ K (Ideal.span {t}) (x i)))
    (vars : ∀ i, φ (inc (X i)) = algebraMap R (AdicCompletion I R) (y i))
    (f : κ → MvPowerSeries ι K)
    (fiber : ∀ F, φ (inc F) ∈ Ideal.span {φ u} ↔ F ∈ Ideal.span (Set.range f)) :
    ∃ h : κ → S, RingHom.ker φ =
      Ideal.span (Set.range (fun i ↦ inc (f i) + u ^ p * h i)) := by
  let q := Ideal.Quotient.mkₐ K (Ideal.span {φ u})
  have one : completedDerivation D I (φ u) = 1 := by
    rw [param, completedDerivation_of, hit, map_one]
  refine formalEquations hp φ surj u hu reg inc small (q.comp (φ.comp inc))
    (completedDerivation D I) one ?_ f ?_ ?_
  · intro i
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (show y i - x i ∈ Ideal.span {t} by
      apply Ideal.Quotient.eq.mp
      change Ideal.Quotient.factorₐ K (below hp t)
        (Ideal.Quotient.mkₐ K (Ideal.span {t ^ p}) (y i)) = _
      rw [lifts, reduce_split]
      rfl)
    simp only [AlgHom.comp_apply, vars]
    have eq : q (algebraMap R (AdicCompletion I R) (y i)) =
        q (algebraMap R (AdicCompletion I R) (x i)) := by
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub, hb, map_mul, ← param]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    rw [eq]
    unfold q
    revert one
    rw [param]
    intro _
    exact completedSplit_lift D I hp hit _ _ (lifts i)
  · intro i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((fiber _).mpr (Ideal.subset_span ⟨i, rfl⟩))
  · intro a ha
    obtain ⟨F, hF⟩ := expand a
    have mem : F ∈ Ideal.span (Set.range f) := by
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hF
      apply (fiber F).mp
      have e := congrArg φ hb
      rw [map_sub, map_mul, RingHom.mem_ker.mp ha, zero_sub] at e
      exact Ideal.mem_span_singleton.mpr ⟨-φ b, by rw [mul_neg, ← e, neg_neg]⟩
    have img := Ideal.mem_map_of_mem inc mem
    rw [Ideal.map_span, ← Set.range_comp] at img
    exact Submodule.mem_sup.mpr ⟨_, img, _, hF, add_sub_cancel _ _⟩

end Surfaces.Geonormal.Taylor
