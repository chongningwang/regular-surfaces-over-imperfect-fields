module

public import TauCeti.RingTheory.Etale.Normal
public import Mathlib.RingTheory.LocalProperties.Basic

/-! # A finite divisibility criterion for normality, including disconnected rings -/

public section

open Polynomial Finset

namespace Surfaces.Normality

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Normality in the local sense used by TauCeti. -/
@[expose] def Normal (R : Type*) [CommRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], IsDomain (Localization.AtPrime P) ∧
    IsIntegrallyClosed (Localization.AtPrime P)

/-- A homogeneous monic relation in two elements. -/
@[expose] def Rel (a b : R) (n : ℕ) (c : ℕ → R) : Prop :=
  a ^ n = ∑ i ∈ range n, c i * a ^ i * b ^ (n - i)

/-- Divisibility is required even when the denominator is a zero divisor. -/
@[expose] def Divides (R : Type*) [CommRing R] : Prop :=
  ∀ {a b : R} {n : ℕ} {c : ℕ → R}, 0 < n → Rel a b n c → b ∣ a

variable {a b : R} {n : ℕ} {c : ℕ → R}

theorem Rel.map (h : Rel a b n c) (f : R →+* S) :
    Rel (f a) (f b) n (f ∘ c) := by
  simpa only [Rel, map_pow, map_sum, map_mul, Function.comp_apply] using
    congrArg f (h : a ^ n = ∑ i ∈ range n, c i * a ^ i * b ^ (n - i))

theorem Rel.scale (h : Rel a b n c) (t : R) : Rel (t * a) (t * b) n c := by
  unfold Rel at *
  rw [mul_pow, h, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_pow, mul_pow, show t ^ n = t ^ i * t ^ (n - i) by
    rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hi).le]]
  ring

theorem rel_iff [Algebra R S] {x : S} (eq : x * algebraMap R S b = algebraMap R S a)
    (nz : algebraMap R S b ≠ 0) [IsDomain S] :
    Rel (algebraMap R S a) (algebraMap R S b) n (algebraMap R S ∘ c) ↔
      x ^ n = ∑ i ∈ range n, algebraMap R S (c i) * x ^ i := by
  unfold Rel
  conv_rhs => rw [← mul_left_inj' (pow_ne_zero n nz), sum_mul]
  rw [← eq, mul_pow]
  apply iff_of_eq
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Function.comp_apply, mul_pow, show algebraMap R S b ^ n =
      algebraMap R S b ^ i * algebraMap R S b ^ (n - i) by
    rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hi).le]]
  ring

theorem divides_domain [IsDomain R] [IsIntegrallyClosed R] : Divides R := by
  intro a b n c hn h
  by_cases hb : b = 0
  · subst b
    unfold Rel at h
    rw [sum_eq_zero (fun i hi ↦ by
      rw [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hi)).ne', mul_zero])] at h
    simp [eq_zero_of_pow_eq_zero h]
  let f := algebraMap R (FractionRing R)
  have nz : f b ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective R _)).mpr hb
  have e := (rel_iff (div_mul_cancel₀ (f a) nz) nz).mp (h.map f)
  have hi : IsIntegral R (f a / f b) := by
    refine ⟨X ^ n - ∑ i ∈ range n, C (c i) * X ^ i, monic_X_pow_sub ?_, ?_⟩
    · refine (degree_sum_le ..).trans_lt ?_
      refine (Finset.sup_lt_iff (by simp)).mpr fun i hi ↦ ?_
      exact (degree_C_mul_X_pow_le ..).trans_lt (by exact_mod_cast mem_range.mp hi)
    · change aeval (f a / f b) _ = (0 : FractionRing R)
      simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, sub_eq_zero]
      exact e
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨y, IsFractionRing.injective R (FractionRing R) (by
    rw [map_mul, mul_comm]; exact ((eq_div_iff nz).mp hy).symm)⟩

theorem Normal.divides (h : Normal R) : Divides R := by
  intro a b n c hn e
  apply Ideal.mem_span_singleton.mp
  refine Ideal.mem_of_localization_maximal fun P _ ↦ ?_
  obtain ⟨_, _⟩ := h P
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact divides_domain hn (e.map _)

theorem Divides.power (h : Divides R) (hn : 0 < n) (d : b ^ n ∣ a ^ n) : b ∣ a := by
  classical
  obtain ⟨x, hx⟩ := d
  apply h (c := fun i ↦ if i = 0 then x else 0) hn
  simpa [Rel, hn, mul_comm] using hx

theorem Divides.domain (h : Divides R) [IsLocalRing R] : IsDomain R := by
  have sq (a : R) (ha : a ^ 2 = 0) : a = 0 :=
    zero_dvd_iff.mp (h.power (by decide : 0 < 2) (by rw [ha]; exact dvd_zero _))
  have : NoZeroDivisors R := by
    constructor
    intro a b e
    have d : a + b ∣ a := by
      apply h (c := fun i ↦ (i : R)) (by decide : 0 < 2)
      simp [Rel, sum_range_succ, mul_add, e, pow_two]
    obtain ⟨t, ht⟩ := d
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self t with u | u
    · right
      apply sq
      apply u.mul_left_inj.mp
      rw [zero_mul, show b ^ 2 * t = a * b by
        calc
          _ = (a + b) * t * b := by linear_combination -t * e
          _ = _ := by rw [← ht], e]
    · left
      apply sq
      apply u.mul_left_inj.mp
      rw [zero_mul]
      linear_combination a * ht + t * e
  exact NoZeroDivisors.to_isDomain _

theorem Divides.closed (h : Divides R) [IsDomain R] : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective R x
  let f := algebraMap R (FractionRing R)
  have inj := IsFractionRing.injective R (FractionRing R)
  have nz : f b ≠ 0 := (map_ne_zero_iff f inj).mpr (nonZeroDivisors.ne_zero hb)
  have e := (div_eq_iff nz).mp he
  obtain ⟨P, m, hp⟩ := hx
  change aeval x P = 0 at hp
  have hn : 0 < P.natDegree := by
    by_contra! h0
    rw [m.degree_le_zero_iff_eq_one.mp (degree_le_of_natDegree_le h0), map_one] at hp
    exact one_ne_zero hp
  rw [aeval_eq_sum_range, sum_range_succ, m.coeff_natDegree, one_smul] at hp
  have hr : Rel (f a) (f b) P.natDegree (f ∘ fun i ↦ -P.coeff i) := by
    apply (rel_iff e.symm nz).mpr
    simpa [Algebra.smul_def, f] using (eq_neg_of_add_eq_zero_right hp)
  have r : Rel a b P.natDegree (fun i ↦ -P.coeff i) := by
    unfold Rel at *
    apply inj
    simpa only [map_pow, map_sum, map_mul, Function.comp_apply, f] using hr
  obtain ⟨y, hy⟩ := h hn r
  exact ⟨y, mul_right_cancel₀ nz (by rw [← e, hy, map_mul, mul_comm])⟩


theorem Divides.localized (h : Divides R) (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] : Divides S := by
  classical
  intro x y n c hn e
  let f := algebraMap R S
  obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, l⟩, hb⟩ := IsLocalization.surj M y
  let t := f (m * l)
  have tu : IsUnit t := IsLocalization.map_units S (m * l)
  have ea : t * x = f (a * l) := by
    rw [map_mul, show f a = x * f m from ha.symm]
    simp only [t, map_mul]
    ring
  have eb : t * y = f (b * m) := by
    rw [map_mul, show f b = y * f l from hb.symm]
    simp only [t, map_mul]
    ring
  have r := e.scale t
  rw [ea, eb] at r
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples M (range n) c
  have he (i) (hi : i ∈ range n) : ∃ z, f z = f d ^ (n-i) * c i := by
    obtain ⟨w, hw⟩ := hd i hi
    change f w = (d : R) • c i at hw
    rw [Algebra.smul_def] at hw
    refine ⟨(d : R) ^ (n-i-1) * w, ?_⟩
    rw [map_mul, map_pow, hw, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel
      (Nat.sub_pos_of_lt (mem_range.mp hi))]
  choose! g hg using he
  let A := (d : R) * (a * l)
  let B := b * (m : R)
  have heq : f (A ^ n) = f (∑ i ∈ range n, g i * A ^ i * B ^ (n-i)) := by
    unfold Rel at r
    simp only [A, B, map_pow, map_mul, map_sum]
    simp only [map_mul] at r
    rw [mul_pow, r, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hg i hi, mul_pow, show f d ^ n = f d ^ i * f d ^ (n-i) by
      rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hi).le]]
    ring
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M S).mp heq
  have hr : Rel ((u : R) * A) ((u : R) * B) n g := by
    unfold Rel
    rw [mul_pow, show (u : R) ^ n = (u : R) ^ (n-1) * u by
      rw [← pow_succ, Nat.sub_add_cancel hn], mul_assoc, hu, ← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel hn, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, mul_pow, show (u : R) ^ n = (u : R) ^ i * (u : R) ^ (n-i) by
      rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hi).le]]
    ring
  obtain ⟨z, hz⟩ := h hn hr
  have hz' := congrArg f hz
  rw [map_mul f (u : R), map_mul f _ z, map_mul f (u : R), mul_assoc] at hz'
  have hz'' := (IsLocalization.map_units S u).mul_right_inj.mp hz'
  change f ((d : R) * (a * l)) = f (b * m) * f z at hz''
  rw [map_mul, ← ea, ← eb] at hz''
  obtain ⟨w, hw⟩ := ((IsLocalization.map_units S d).dvd : f d ∣ f z)
  rw [hw, mul_left_comm (t * y)] at hz''
  have hxy := (IsLocalization.map_units S d).mul_right_inj.mp hz''
  rw [mul_assoc] at hxy
  exact ⟨w, tu.mul_right_inj.mp hxy⟩

theorem Divides.normal (h : Divides R) : Normal R := by
  intro P _
  have hl : Divides (Localization.AtPrime P) := h.localized P.primeCompl (Localization.AtPrime P)
  have := hl.domain
  exact ⟨this, hl.closed⟩

end Surfaces.Normality
