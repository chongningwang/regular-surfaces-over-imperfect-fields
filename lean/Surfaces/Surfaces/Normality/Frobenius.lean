module

public import Surfaces.Normality.Division
public import Surfaces.Red.Frobenius.Detection
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Normality over a perfect purely inseparable extension -/

public section

open scoped TensorProduct
open TensorProduct
namespace Surfaces.Normality

variable {k K L A : Type*} [Field k] [Field K] [Field L] [CommRing A]
  [Algebra k K] [Algebra k L] [Algebra k A] {p : ℕ} [ExpChar k p]

theorem Divides.reduced {R : Type*} [CommRing R] (h : Divides R) : IsReduced R := by
  apply (isReduced_iff_pow_one_lt 2 (by decide)).mpr
  intro a ha
  exact zero_dvd_iff.mp (h.power (by decide : 0 < 2) (by rw [ha]; exact dvd_zero _))

section Coordinates
variable {ι : Type*} [DecidableEq ι] (e : Module.Basis ι k L)

theorem coord_mul (s : A) (v : L ⊗[k] A) (i : ι) :
    equivFinsuppOfBasisLeft e ((1 ⊗ₜ[k] s) * v) i =
      s * equivFinsuppOfBasisLeft e v i := by
  induction v using TensorProduct.inductionOn with
  | tmul l a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      equivFinsuppOfBasisLeft_apply_tmul_apply, equivFinsuppOfBasisLeft_apply_tmul_apply,
      mul_smul_comm]
  | add x y hx hy => simp only [mul_add, map_add, Finsupp.add_apply, hx, hy]

theorem coord_power [Nontrivial A] (roots : ∀ t : k, ∃ u : K, u ^ p = algebraMap k K t)
    (v : L ⊗[k] A) (i : ι) :
    ∃ z : K ⊗[k] A, z ^ p = 1 ⊗ₜ[k] equivFinsuppOfBasisLeft e (v ^ p) i := by
  have := expChar_of_injective_algebraMap (algebraMap k (K ⊗[k] A)).injective p
  have := expChar_of_injective_algebraMap (algebraMap k (L ⊗[k] A)).injective p
  induction v using TensorProduct.inductionOn with
  | tmul l a =>
    obtain ⟨u, hu⟩ := roots (e.repr (l ^ p) i)
    refine ⟨u ⊗ₜ[k] a, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      equivFinsuppOfBasisLeft_apply_tmul_apply, hu, tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨z + w, by rw [add_pow_expChar, add_pow_expChar, map_add,
      Finsupp.add_apply, tmul_add, hz, hw]⟩

end Coordinates

/-- Each coordinate of a power has a root over the first extension. Divide
these roots there, then reassemble using roots of the basis vectors. -/
theorem divide_pure [Nontrivial A] [IsReduced (L ⊗[k] A)]
    (roots : ∀ t : k, ∃ u : K, u ^ p = algebraMap k K t)
    (h : Normal (K ⊗[k] A)) (j : K →ₐ[k] L) (sur : ∀ l : L, ∃ u : L, u ^ p = l)
    (s : A) (x : L ⊗[k] A) (dv : (1 ⊗ₜ[k] s : L ⊗[k] A) ^ p ∣ x ^ p) :
    (1 ⊗ₜ[k] s : L ⊗[k] A) ∣ x := by
  classical
  have := expChar_of_injective_algebraMap (algebraMap k (L ⊗[k] A)).injective p
  let e := Module.Free.chooseBasis k L
  let f := Algebra.TensorProduct.map j (AlgHom.id k A)
  obtain ⟨v, hv⟩ := dv
  have part (i) : ∃ z : L ⊗[k] A,
      ((1 ⊗ₜ[k] s) * z) ^ p = e i ⊗ₜ[k] equivFinsuppOfBasisLeft e (x ^ p) i := by
    obtain ⟨r, hr⟩ := coord_power e roots x i
    have d : (1 ⊗ₜ[k] s : K ⊗[k] A) ∣ r := by
      apply Divides.power h.divides (expChar_pos k p)
      refine ⟨1 ⊗ₜ[k] equivFinsuppOfBasisLeft e v i, ?_⟩
      rw [hr, hv, Algebra.TensorProduct.tmul_pow, one_pow, coord_mul,
        Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    obtain ⟨z, hz⟩ := d
    obtain ⟨u, hu⟩ := sur (e i)
    refine ⟨f z * (u ⊗ₜ[k] (1 : A)), ?_⟩
    have hf : f r = 1 ⊗ₜ[k] s * f z := by
      rw [hz, map_mul]
      simp [f]
    rw [← mul_assoc, ← hf, mul_pow, ← map_pow, hr, Algebra.TensorProduct.tmul_pow, hu]
    simp [f, Algebra.TensorProduct.tmul_mul_tmul]
  choose z hz using part
  let w := equivFinsuppOfBasisLeft e (x ^ p)
  refine ⟨∑ i ∈ w.support, z i, frobenius_inj _ p ?_⟩
  rw [Finset.mul_sum, map_sum]
  change x ^ p = ∑ i ∈ w.support, ((1 ⊗ₜ[k] s) * z i) ^ p
  simp_rw [hz]
  exact (show (equivFinsuppOfBasisLeft e).symm w = x ^ p from
    (equivFinsuppOfBasisLeft e).symm_apply_apply _).symm.trans
      (equivFinsuppOfBasisLeft_symm_apply e w)


theorem exists_power [IsPurelyInseparable k L] (p : ℕ) [ExpChar k p] (v : L ⊗[k] A) :
    ∃ n : ℕ, ∃ s : A, (1 : L) ⊗ₜ[k] s = v ^ p ^ n := by
  let g := Algebra.TensorProduct.comm k L A
  obtain ⟨n, s, hs⟩ :=
    IsPurelyInseparable.exists_pow_pow_mem_range_tensorProduct_of_expChar p (g v)
  exact ⟨n, s, g.injective (by rw [map_pow]; exact hs)⟩

theorem divide_power [Nontrivial A] [IsReduced (L ⊗[k] A)] [IsPurelyInseparable k L]
    (roots : ∀ t : k, ∃ u : K, u ^ p = algebraMap k K t)
    (h : Normal (K ⊗[k] A)) (j : K →ₐ[k] L) (sur : ∀ l : L, ∃ u : L, u ^ p = l)
    {a b : L ⊗[k] A} (dv : b ^ p ∣ a ^ p) : b ∣ a := by
  obtain ⟨n, s, hs⟩ := exists_power p b
  let m := p ^ n - 1
  have he : 1 ⊗ₜ[k] s = b ^ m * b := by
    rw [← pow_succ, Nat.sub_add_cancel (pow_pos (expChar_pos k p) n)]
    exact hs
  have dd : (1 ⊗ₜ[k] s : L ⊗[k] A) ^ p ∣ (b ^ m * a) ^ p := by
    rw [he, mul_pow, mul_pow]
    exact mul_dvd_mul_left _ dv
  obtain ⟨z, hz⟩ := divide_pure roots h j sur s _ dd
  rw [he, mul_assoc] at hz
  have zero : b ^ m * (a - b * z) = 0 := by rw [mul_sub, hz, sub_self]
  have aux : b ∣ (a - b * z) ^ p := by
    have := expChar_of_injective_algebraMap (algebraMap k (L ⊗[k] A)).injective p
    change b ∣ frobenius _ p (a - b * z)
    rw [map_sub, frobenius_def, frobenius_def, mul_pow]
    exact (dvd_pow_self b (expChar_pos k p).ne').trans (dvd_sub dv (dvd_mul_right ..))
  obtain ⟨t, ht⟩ := aux
  refine ⟨z, sub_eq_zero.mp (IsReduced.eq_zero _ ⟨p * m + 1, ?_⟩)⟩
  rw [pow_succ, pow_mul, ht, mul_pow, mul_right_comm, zero, zero_mul]

/-- Reflect a finite homogeneous relation through an injective ring map. -/
theorem divides_of_range {R S : Type*} [CommRing R] [CommRing S] (h : Normal R)
    (f : R →+* S) (inj : Function.Injective f)
    {a b : S} {n : ℕ} {c : ℕ → S} (hn : 0 < n) (e : Rel a b n c)
    (ha : a ∈ f.range) (hb : b ∈ f.range)
    (hc : ∀ i ∈ Finset.range n, c i ∈ f.range) : b ∣ a := by
  classical
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  choose! d hd using (show ∀ i ∈ Finset.range n, ∃ t, f t = c i from hc)
  apply map_dvd f
  apply h.divides (c := d) hn
  unfold Rel
  apply inj
  rw [map_pow, map_sum, e]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [map_mul, map_mul, map_pow, map_pow, hd i hi]


theorem Normal.descend (h : Normal (K ⊗[k] A)) : Normal A := by
  have hd : Divides A := by
    intro a b n c hn e
    let f := algebraMap A (A ⊗[k] K)
    have hh : Normal (A ⊗[k] K) :=
      (Algebra.TensorProduct.comm k K A).toRingEquiv.forall_isDomain_and_isIntegrallyClosed h
    have dv := hh.divides hn (e.map f)
    apply Ideal.mem_span_singleton.mp
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := A ⊗[k] K) (Ideal.span {b})]
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact dv
  exact hd.normal

theorem powers_in_range [IsPurelyInseparable k L] (p : ℕ) [ExpChar k p]
    (s : Finset (L ⊗[k] A)) :
    ∃ n : ℕ, ∀ x ∈ s, x ^ p ^ n ∈
      (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom.range := by
  let f := (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom
  choose n y hy using (exists_power (k := k) (A := A) (L := L) p)
  refine ⟨s.sup n, fun x hx ↦ ⟨y x ^ p ^ (s.sup n - n x), ?_⟩⟩
  change f _ = _
  rw [map_pow, show f (y x) = _ from hy x, ← pow_mul, ← pow_add,
    Nat.add_sub_of_le (Finset.le_sup hx)]

/-- Iterate the one-step divisibility test using a common exponent for the
finite list of coefficients of a monic relation. -/
theorem normal_pure [IsPurelyInseparable k L] (hp : 1 < p)
    (roots : ∀ t : k, ∃ u : K, u ^ p = algebraMap k K t)
    (h : Normal (K ⊗[k] A)) (j : K →ₐ[k] L) (sur : ∀ l : L, ∃ u : L, u ^ p = l) :
    Normal (L ⊗[k] A) := by
  classical
  apply Divides.normal
  intro a b n c hn e
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨0, Subsingleton.elim ..⟩
  have := expChar_of_injective_algebraMap (algebraMap k (L ⊗[k] A)).injective p
  have := Red.Frobenius.reduced_extension hp roots (Divides.reduced h.divides) L
  obtain ⟨r, hr⟩ := powers_in_range p (insert a (insert b ((Finset.range n).image c)))
  have dv : b ^ p ^ r ∣ a ^ p ^ r := by
    let f := (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom
    exact divides_of_range h.descend f
      (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective) hn
      (e.map (iterateFrobenius _ p r)) (hr a (by simp)) (hr b (by simp))
      (fun i hi ↦ hr (c i) (by simp [Finset.mem_image_of_mem c hi]))
  clear hr
  induction r with
  | zero => simpa using dv
  | succ r ih =>
    rw [pow_succ, pow_mul, pow_mul] at dv
    exact ih (divide_power roots h j sur dv)

end Surfaces.Normality
