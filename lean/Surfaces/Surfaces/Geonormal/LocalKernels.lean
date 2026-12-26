/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.LatticeExclusion
import all Surfaces.Geonormal.ExceptionalDeterminant

/-! # The determinant calculation in Lemma 6.3 from the modular kernels -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

section
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private theorem fourFacts : ∀ a : ZMod 4,
    (a + a = 0 ↔ a = 0 ∨ a = 2) ∧ (¬ IsUnit a ↔ a = 0 ∨ a = 2) ∧
    (a + a = 0 → ∃ b, b + b = a) := by
  decide

private theorem updateFormula (M : Matrix ι ι (ZMod 4)) (x y : ι → ZMod 4) (i : ι) :
    (M.updateCol i y) *ᵥ x = M *ᵥ (Function.update x i 0) + x i • y := by
  ext j
  simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k ↦ M j k * Function.update x i 0 k) (Finset.mem_univ i)]
  simp only [updateCol_self, Function.update_self, mul_zero, zero_add]
  rw [add_comm, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have ne := (Finset.mem_erase.mp hk).1
  rw [updateCol_ne ne, Function.update_of_ne ne]

/-- A two-element kernel modulo four forces determinant two modulo four.
A column replacement makes the map injective on the subgroup killed by two. -/
theorem detModFour (M : Matrix ι ι (ZMod 4))
    (ker : ∃! w, w ≠ 0 ∧ M *ᵥ w = 0) : M.det = 2 := by
  obtain ⟨w, ⟨nw, zw⟩, uniq⟩ := ker
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  have ww : w + w = 0 := by
    by_contra ne
    have eq := uniq _ ⟨ne, by rw [mulVec_add, zw, add_zero]⟩
    exact nw (add_left_cancel (eq.trans (add_zero w).symm))
  let T := {x : ι → ZMod 4 // x + x = 0}
  let f : T → T := fun x ↦ ⟨M *ᵥ x.val, by rw [← mulVec_add, x.property, mulVec_zero]⟩
  have ns : ¬ Function.Surjective f := by
    intro h
    have inj := Finite.injective_iff_surjective.mpr h
    exact nw (congrArg Subtype.val (inj (a₁ := ⟨w, ww⟩) (a₂ := ⟨0, add_zero _⟩)
      (Subtype.ext (zw.trans (mulVec_zero M).symm))))
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨z, miss⟩ := ns
  choose y hy using fun j ↦ (fourFacts (z.val j)).2.2 (congrFun z.property j)
  have yy : (2 : ZMod 4) • y = z.val := by
    ext j
    rw [Pi.smul_apply, smul_eq_mul, two_mul, hy]
  let N := M.updateCol i y
  have test (x : ι → ZMod 4) (tx : x + x = 0) (hx : N *ᵥ x = 0) : x = 0 := by
    unfold N at hx
    rw [updateFormula] at hx
    rcases (fourFacts (x i)).1.mp (congrFun tx i) with e | e
    · rw [← e, Function.update_eq_self, e, zero_smul, add_zero] at hx
      by_contra ne
      exact hi ((congrFun (uniq x ⟨ne, hx⟩) i).symm.trans e)
    · rw [e, yy] at hx
      let u := Function.update x i 0
      have tu : u + u = 0 := by
        ext j
        by_cases h : j = i
        · simp [u, h]
        simpa [u, h] using congrFun tx j
      exact (miss ⟨u, tu⟩ (Subtype.ext (add_right_cancel (hx.trans z.property.symm)))).elim
  have inj : Function.Injective N.mulVec := by
    intro a b eq
    have zero : N *ᵥ (a - b) = 0 := by rw [mulVec_sub, eq, sub_self]
    apply sub_eq_zero.mp
    apply test _ _ zero
    apply test
    · ext j
      simp only [Pi.add_apply, Pi.zero_apply]
      exact (by decide : ∀ x : ZMod 4, x + x + (x + x) = 0) _
    · rw [mulVec_add, zero, add_zero]
  have unit := (isUnit_iff_isUnit_det N).mp
    (mulVec_surjective_iff_isUnit.mp (Finite.injective_iff_surjective.mp inj))
  have nonunit : ¬ IsUnit M.det := by
    intro h
    have sur := mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr h)
    exact nw (Finite.injective_iff_surjective.mpr sur (zw.trans (mulVec_zero M).symm))
  refine ((fourFacts _).2.1.mp nonunit).resolve_left fun eq ↦ ?_
  have h := mulVec_cramer M y
  rw [eq, zero_smul] at h
  have e : M.cramer y + M.cramer y = 0 := by
    by_cases n : M.cramer y = 0
    · rw [n, add_zero]
    rw [uniq _ ⟨n, h⟩, ww]
  have r := congrFun e i
  rw [Pi.add_apply, cramer_apply] at r
  exact (fourFacts _).2.1.mpr ((fourFacts _).1.mp r) unit

/-- Intersection matrix with coefficients reduced modulo q. -/
def reduction (M : Matrix ι ι ℤ) (q : ℕ) : Matrix ι ι (ZMod q) :=
  (Int.castRingHom (ZMod q)).mapMatrix M

theorem primeExcluded (M : Matrix ι ι ℤ) {q : ℕ} (hq : q.Prime)
    (ker : ∀ v, reduction M q *ᵥ v = 0 → v = 0) : ¬ q ∣ M.det.natAbs := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  have z : (reduction M q).det = 0 := by
    rw [reduction, ← RingHom.map_det, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_dvd]
    exact h
  obtain ⟨v, ne, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  exact ne (ker v eq)

theorem ordinaryDet (M : Matrix ι ι ℤ) {p : ℕ} (hp : 2 < p)
    (ker : ∀ q : ℕ, q.Prime → q ≠ p → ∀ v, reduction M q *ᵥ v = 0 → v = 0) :
    ∃ e : ℕ, M.det.natAbs = p ^ e := by
  have nz : M.det.natAbs ≠ 0 := by
    intro h
    exact primeExcluded M Nat.prime_two (ker 2 Nat.prime_two hp.ne)
      (by rw [h]; exact dvd_zero 2)
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd nz fun {q} hq dvd ↦
    by_contra fun ne ↦ primeExcluded M hq (ker q hq ne) dvd⟩

theorem specialDet (M : Matrix ι ι ℤ) {p : ℕ}
    (ker : ∀ q : ℕ, q.Prime → q ≠ p → q ≠ 2 → ∀ v, reduction M q *ᵥ v = 0 → v = 0)
    (four : ∃! w, w ≠ 0 ∧ reduction M 4 *ᵥ w = 0) :
    ∃ e : ℕ, M.det.natAbs = 2 * p ^ e := by
  have h := detModFour _ four
  rw [reduction, ← RingHom.map_det, Int.coe_castRingHom] at h
  change (M.det : ZMod 4) = 2 at h
  have h4 : ¬ 4 ∣ M.det.natAbs := by
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, h]
    decide
  have h2 : 2 ∣ M.det.natAbs := by
    have eq : ((M.det - 2 : ℤ) : ZMod 4) = 0 := by rw [Int.cast_sub, h]; norm_num
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at eq
    rw [← Int.natCast_dvd]
    norm_num at eq ⊢
    omega
  obtain ⟨m, eq⟩ := h2
  rw [eq] at h4 ⊢
  have nz : m ≠ 0 := by omega
  refine ⟨_, congrArg (2 * ·) (Nat.eq_prime_pow_of_unique_prime_dvd nz ?_)⟩
  intro q hq hd
  by_contra ne
  have odd : q ≠ 2 := by rintro rfl; omega
  exact primeExcluded M hq (ker q hq ne odd) (eq.symm ▸ dvd_mul_of_dvd_right hd 2)

end

variable {Z : Scheme.{u}} (μ : A.X ⟶ Z) [IsModification μ]

local instance finiteVertices : Fintype (Exceptional.Vertex μ) :=
  (finite_exceptional A.regular μ).fintype

open scoped Classical in
/-- The modular consequences of the Kummer sequence at the exceptional centres.
Only the special point needs a computation modulo four. -/
structure LocalKernels (p : ℕ) where
  special : Z
  occupied : special ∈ centresOfResolution μ
  trivial : ∀ z ∈ centresOfResolution μ, ∀ q : ℕ, q.Prime → q ≠ p →
    (z ≠ special ∨ q ≠ 2) → ∀ v,
      reduction ((exceptionalGram μ).toSquareBlock (imagePoint μ) z) q *ᵥ v = 0 → v = 0
  four : ∃! w, w ≠ 0 ∧
    reduction ((exceptionalGram μ).toSquareBlock (imagePoint μ) special) 4 *ᵥ w = 0

variable {μ} {p : ℕ}

open scoped Classical in
theorem LocalKernels.point (h : LocalKernels μ p) (hp : 2 < p)
    (z : Z) (hz : z ∈ centresOfResolution μ) :
    ∃ e : ℕ, pointDet μ z = (if h.special = z then 2 else 1) * p ^ e := by
  let M := (exceptionalGram μ).toSquareBlock (imagePoint μ) z
  by_cases eq : h.special = z
  · subst z
    rw [ite_eq_left rfl]
    exact specialDet M (fun q prime ne odd ↦ h.trivial _ hz q prime ne (.inr odd)) h.four
  simp only [ite_eq_right eq, one_mul]
  exact ordinaryDet M hp (fun q prime ne ↦ h.trivial _ hz q prime ne (.inl (Ne.symm eq)))

def LocalKernels.discriminants (h : LocalKernels μ p) (hp : 2 < p) : LocalDiscriminants μ p := by
  classical
  refine ⟨h.special, h.occupied, fun z ↦ if hz : z ∈ centresOfResolution μ then
    (h.point hp z hz).choose else 0, fun z hz ↦ ?_⟩
  rw [dite_eq_left hz]
  exact (h.point hp z hz).choose_spec

variable [IsAlgClosed k] [CharP k p] [Z.Over (Spec (.of k))]
  [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [IsProper (Z ↘ Spec (.of k))]
  {s : ConductorData k Z p} {H : SchemeWeilDivisor A.X}
  (d : Resolved s μ H) (large : 13 ≤ p) (theory : ResolutionTheory k)
  (can : CanonicalModel A) (r : NegativeRuling k A.X A.K) (gen : Scheme.genus k r.B = 0)
  (h : LocalKernels μ p)

/-- The local kernels determine the exponent used by both the lattice and cover. -/
theorem excludedOfLocalKernels
    (double : (modelOfRuling d large theory can r gen
      (h.discriminants (by omega)).total).CoverGeometry) : False :=
  excludedOfLocalDiscriminants d large theory can r gen (h.discriminants (by omega)) double

/-- The determinant identity of Proposition 7.5 with the exponent and the
multiplicities obtained from the geometry. -/
theorem determinantOfRuling :
    let D := (modelOfRuling d large theory can r gen (h.discriminants (by omega)).total).data
    2 * D.p ^ D.e * D.a ^ 2 = D.h * (D.fibres.map fun f ↦ f.m ^ 2).prod := by
  obtain ⟨L⟩ := latticeOfRuling d large theory can r gen (h.discriminants (by omega))
  exact RuledModel.determinant L (presentation (modelOfRuling_spec d large theory can r gen _))

end Surfaces.Geonormal.PointSequence
