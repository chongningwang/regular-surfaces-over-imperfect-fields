/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RankOneGenus
public import Surfaces.Geonormal.NodeExclusion
import all Surfaces.Geonormal.RankTwoGenus
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import all Surfaces.Geonormal.KoszulComparison
import all Surfaces.Geonormal.PowerSeriesPresentation
import all Surfaces.Geonormal.FirstGradedPiece
import all Surfaces.Geonormal.SliceDescent

/-! # Binary quadratic reduction for Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor.Binary

open MvPowerSeries IsLocalRing RankTwo

universe u
variable {K : Type u} [Field K]

/-- The rows of the change of variables are (a,b) and (c,d). -/
theorem classify [IsAlgClosed K] (two : (2 : K) ≠ 0) (l m n : K) :
    ∃ a b c d : K, a * d - b * c ≠ 0 ∧
      ((l = 0 ∧ m = 0 ∧ n = 0) ∨
       (l = c ^ 2 ∧ m = 2 * c * d ∧ n = d ^ 2) ∨
       (l = a * c ∧ m = a * d + b * c ∧ n = b * d)) := by
  by_cases hl : l = 0
  · subst l
    by_cases hm : m = 0
    · subst m
      by_cases hn : n = 0
      · exact ⟨1, 0, 0, 1, by simp, Or.inl ⟨rfl, rfl, hn⟩⟩
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq n (by decide : 0 < 2)
      have h : z ≠ 0 := by rintro rfl; simp_all
      exact ⟨1, 0, 0, z, by simpa, Or.inr (Or.inl ⟨by simp, by simp, hz.symm⟩)⟩
    exact ⟨m, n, 0, 1, by simpa, Or.inr (Or.inr ⟨by simp, by simp, by simp⟩)⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq l (by decide : 0 < 2)
  have hr0 : r ≠ 0 := by rintro rfl; simp_all
  let s := m / (2 * r)
  have hs : m = 2 * r * s := (mul_div_cancel₀ _ (mul_ne_zero two hr0)).symm
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - n) (by decide : 0 < 2)
  by_cases h : z = 0
  · subst z
    exact ⟨0, 1, r, s, by simp [hr0], Or.inr (Or.inl ⟨hr.symm, hs, by linear_combination hz⟩)⟩
  refine ⟨r, s - z, r, s + z, ?_, Or.inr (Or.inr ⟨by rw [← hr, sq], ?_, ?_⟩)⟩
  · rw [show r * (s + z) - (s - z) * r = 2 * r * z by ring]
    exact mul_ne_zero (mul_ne_zero two hr0) h
  · linear_combination hs
  · linear_combination hz

abbrev Fiber (K : Type*) [Field K] := MvPowerSeries (Fin 2) K

private theorem decompose {f : Fiber K} (hf : f ∈ maximalIdeal _) :
    ∃ a b : Fiber K, f = a * X 0 + b * X 1 := by
  have eq : Set.range (X : Fin 2 → Fiber K) = {X 0, X 1} := by
    ext z
    simp [Fin.exists_fin_two, eq_comm]
  rw [maximalIdeal_eq_span_range_X, eq, Ideal.mem_span_pair] at hf
  obtain ⟨a, b, h⟩ := hf
  exact ⟨a, b, h.symm⟩

/-- The three scalar coefficients of the quadratic part of a fiber equation. -/
theorem quadratic {f : Fiber K} (hf : f ∈ maximalIdeal _ ^ 2) :
    ∃ l m n : K, f - (C l * X 0 ^ 2 + C m * X 0 * X 1 + C n * X 1 ^ 2) ∈
      maximalIdeal _ ^ 3 := by
  let I := maximalIdeal (Fiber K)
  have expand (z : Fiber K) (hz : z ∈ I) :
      ∃ a b : K, z - (C a * X 0 + C b * X 1) ∈ I ^ 2 := by
    obtain ⟨a, b, rfl⟩ := decompose hz
    have aux (r : Fiber K) (i : Fin 2) : (r - C (constantCoeff r)) * X i ∈ I ^ 2 := by
      rw [sq]
      apply Ideal.mul_mem_mul
      · unfold I; rw [maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C,
          sub_self]
      · unfold I; rw [maximalIdeal_eq_span_range_X]
        exact Ideal.subset_span ⟨_, rfl⟩
    refine ⟨constantCoeff a, constantCoeff b, ?_⟩
    convert Ideal.add_mem _ (aux a 0) (aux b 1) using 1
    ring
  rw [sq] at hf
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro u hu v hv
    obtain ⟨a, b, hab⟩ := expand u hu
    obtain ⟨c, d, hcd⟩ := expand v hv
    have hlin := I.sub_mem hu (Ideal.pow_le_self (by decide : 2 ≠ 0) hab)
    rw [sub_sub_cancel] at hlin
    refine ⟨a * c, a * d + b * c, b * d, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, map_mul, pow_succ]
    convert Ideal.add_mem _ (Ideal.mul_mem_mul hab hv) (Ideal.mul_mem_mul hcd hlin) using 1
    ring
  · rintro u v ⟨a, b, c, hu⟩ ⟨d, e, g, hv⟩
    refine ⟨a + d, b + e, c + g, ?_⟩
    simp only [map_add]
    convert Ideal.add_mem _ hu hv using 1
    ring

def lin (a b : K) : A K := C a * x + C b * y

private theorem span {a b c d : K} (det : a * d - b * c ≠ 0) :
    Ideal.span {lin a b, lin c d} = Ideal.span {(x : A K), y} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (rfl | rfl)
    · exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩
    · exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩
  · have unit : IsUnit (C (a * d - b * c) : A K) := (isUnit_iff_ne_zero.mpr det).map C
    apply Ideal.span_le.mpr
    rintro _ (rfl | rfl)
    · apply (Ideal.unit_mul_mem_iff_mem _ unit).mp
      refine Ideal.mem_span_pair.mpr ⟨C d, -C b, ?_⟩
      simp only [lin, map_sub, map_mul]
      ring
    · apply (Ideal.unit_mul_mem_iff_mem _ unit).mp
      refine Ideal.mem_span_pair.mpr ⟨-C c, C a, ?_⟩
      simp only [lin, map_sub, map_mul]
      ring

private theorem cut_eq (n : ℕ) : (cut n : Ideal (A K)) = Ideal.span {t ^ n, x, y} := by
  unfold cut
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    rcases i with ⟨⟩ | i
    · exact Or.inl rfl
    · fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr 0, rfl⟩
    · exact ⟨.inr 1, rfl⟩

theorem change {a b c d : K} (det : a * d - b * c ≠ 0) :
    ∃ e : A K ≃ₐ[K] A K, e t = t ∧ e x = lin a b ∧ e y = lin c d ∧
      ∀ n, Ideal.map e (cut n) = cut n := by
  let v : Unit ⊕ Fin 2 → A K :=
    Sum.elim (fun _ ↦ t) (fun i ↦ if i = 0 then lin a b else lin c d)
  have vx : v (.inr 0) = lin a b := by simp [v]
  have vy : v (.inr 1) = lin c d := by simp [v]
  have range : Set.range v = {t, lin a b, lin c d} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with ⟨⟩ | i
      · exact Or.inl rfl
      · fin_cases i
        · exact Or.inr (Or.inl vx)
        · exact Or.inr (Or.inr vy)
    · rintro (rfl | rfl | rfl)
      · exact ⟨.inl (), rfl⟩
      · exact ⟨_, vx⟩
      · exact ⟨_, vy⟩
  obtain ⟨e, hv⟩ := RankTwo.change_variables v (by
    rw [range, RankTwo.generators, Ideal.span_insert, span det, ← Ideal.span_insert])
  have ht : e t = t := hv (.inl ())
  have hx : e x = lin a b := (hv (.inr 0)).trans vx
  have hy : e y = lin c d := (hv (.inr 1)).trans vy
  refine ⟨e, ht, hx, hy, fun n ↦ ?_⟩
  rw [cut_eq, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    map_pow, ht, hx, hy, Ideal.span_insert, span det, ← Ideal.span_insert]

/-- Normalize the equation modulo the cube without changing the parameter or the cut. -/
theorem normalize [IsAlgClosed K] (two : (2 : K) ≠ 0) {p n : ℕ} (bound : 3 * n ≤ p)
    {f : Fiber K} (hf : f ∈ maximalIdeal _ ^ 2) (r : A K) :
    ∃ (e : A K ≃ₐ[K] A K) (q : A K), e t = t ∧
      (∃ a b c d, e x = lin a b ∧ e y = lin c d) ∧
      (q = 0 ∨ q = y ^ 2 ∨ q = x * y) ∧
      e.symm (includeFiber f + parameter ^ p * r) - q ∈ cut n ^ 3 := by
  obtain ⟨l, j, k, h⟩ := quadratic hf
  obtain ⟨a, b, c, d, det, cases⟩ := classify two l j k
  obtain ⟨e, ht, hx, hy, stable⟩ := change det
  let Q : A K := C l * x ^ 2 + C j * x * y + C k * y ^ 2
  have norm : ∃ q : A K, (q = 0 ∨ q = y ^ 2 ∨ q = x * y) ∧ Q = e q := by
    unfold Q
    rcases cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨0, Or.inl rfl, by simp⟩
    · refine ⟨y ^ 2, Or.inr (Or.inl rfl), ?_⟩
      rw [map_pow, map_mul, map_mul, map_ofNat, map_pow, map_pow, hy]
      unfold lin
      ring
    · refine ⟨x * y, Or.inr (Or.inr rfl), ?_⟩
      simp only [map_add, map_mul, hx, hy, lin]
      ring
  obtain ⟨q, hq, eq⟩ := norm
  refine ⟨e, q, ht, ⟨a, b, c, d, hx, hy⟩, hq, ?_⟩
  have le : Ideal.map includeFiber (maximalIdeal (Fiber K)) ≤ cut n := by
    rw [maximalIdeal_eq_span_range_X, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change includeFiber (X i) ∈ cut n
    rw [includeFiber_X]
    exact gen_mem _ (.inr i)
  have hh : includeFiber f - Q ∈ cut n ^ 3 := by
    apply Ideal.pow_right_mono le 3
    rw [← Ideal.map_pow]
    have aux := Ideal.mem_map_of_mem includeFiber h
    simp only [map_sub, map_add, map_mul, map_pow, includeFiber_X, c_eq_algebraMap,
      AlgHom.commutes] at aux
    exact aux
  rw [eq] at hh
  have mem : includeFiber f + parameter ^ p * r - e q ∈ cut n ^ 3 := by
    rw [add_sub_right_comm]
    exact Ideal.add_mem _ hh (correction_mem_cube n bound r)
  have st : Ideal.map e (cut n ^ 3) = cut n ^ 3 := by rw [Ideal.map_pow, stable]
  rw [← st, Ideal.mem_map_iff_of_surjective e e.surjective] at mem
  obtain ⟨z, hz, ez⟩ := mem
  rwa [show e.symm (includeFiber f + parameter ^ p * r) - q = z by
    apply e.injective; rw [map_sub, e.apply_symm_apply, ez]]

variable {R : Type u} [CommRing R] [Algebra K R] [IsLocalRing R] [IsNoetherianRing R]

/-- The normalized coordinates still come from elements of the uncompleted local ring. -/
theorem normalized_slice [IsAlgClosed K] [IsDomain R] {p : ℕ} [CharP K p]
    (hp : p.Prime) (large : 7 ≤ p) (D : Derivation K R R) {z : R}
    (res : ∀ w : R, ∃ a : K, w - algebraMap K R a ∈ maximalIdeal R)
    (ht : z ∈ maximalIdeal R) (hit : D z = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = 1 + 2)
    (ci : CompleteIntersection K R 1) :
    ∃ (S : Slice K R (Fin 2) (2 * (p / 6))) (G q : A K),
      S.φ parameter = algebraMap R (Hat R) z ∧ S.v (.inl ()) = z ^ (2 * (p / 6)) ∧
      RingHom.ker S.φ = Ideal.span {G} ∧ (q = 0 ∨ q = y ^ 2 ∨ q = x * y) ∧
      G - q ∈ cut (2 * (p / 6)) ^ 3 := by
  obtain ⟨w, φ, f, h, hs, param, vars, order, ker⟩ :=
    local_equations_with_variables hp D res ht hit dim emb ci
  have two : (2 : K) ≠ 0 := by
    have ne : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using (mt (CharP.cast_eq_zero_iff K p 2).mp ne)
  let n := 2 * (p / 6)
  obtain ⟨e, q, et, ⟨a, b, c, d, ex, ey⟩, cases, err⟩ :=
    normalize two (by unfold n; omega : 3 * n ≤ p) (order 0) (h 0)
  let G := e.symm (includeFiber (f 0) + parameter ^ p * h 0)
  let ψ := φ.comp e.toAlgHom
  have kψ : RingHom.ker ψ = Ideal.span {G} := by
    change Ideal.comap e.toRingEquiv (RingHom.ker φ) = _
    rw [ker, ← Ideal.map_symm e.toRingEquiv, Ideal.map_span]
    have range (g : Fin 1 → A K) : Set.range g = {g 0} := by
      ext v
      simp [Set.mem_range, Fin.exists_fin_one, eq_comm]
    rw [range, Set.image_singleton]
    rfl
  have k2 : RingHom.ker ψ ≤ cut n ^ 2 := by
    rw [kψ, Ideal.span_singleton_le_iff_mem]
    have hq : q ∈ cut n ^ 2 := by
      rcases cases with rfl | rfl | rfl
      · exact Ideal.zero_mem _
      · exact Ideal.pow_mem_pow (gen_mem n (.inr 1)) 2
      · rw [sq]
        exact Ideal.mul_mem_mul (gen_mem n (.inr 0)) (gen_mem n (.inr 1))
    exact (sub_add_cancel G q) ▸ (cut n ^ 2).add_mem
      (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) err) hq
  let l (i j : K) := algebraMap K R i * w 0 + algebraMap K R j * w 1
  let v : Unit ⊕ Fin 2 → R :=
    Sum.elim (fun _ ↦ z ^ n) (fun i ↦ if i = 0 then l a b else l c d)
  have lift (i j : K) : algebraMap R (Hat R) (l i j) = φ (lin i j) := by
    simp only [l, lin, x, y, map_add, map_mul, vars, c_eq_algebraMap, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K R (Hat R)]
  have par : ψ parameter = algebraMap R (Hat R) z := by
    change φ (e t) = _
    rw [et]
    exact param
  have lifts (i) : algebraMap R (Hat R) (v i) = ψ (gen n i) := by
    rcases i with ⟨⟩ | i
    · change algebraMap R (Hat R) (z ^ n) = ψ (parameter ^ n)
      rw [map_pow, map_pow, par]
    · fin_cases i
      · change algebraMap R (Hat R) (l a b) = φ (e x)
        rw [ex, lift]
      · change algebraMap R (Hat R) (l c d) = φ (e y)
        rw [ey, lift]
  exact ⟨⟨ψ, hs.comp e.surjective, k2, v, lifts⟩, G, q, par, rfl, kψ, cases, err⟩

private theorem same_relation {G q : A K} {I : Ideal (A K)} (h : G - q ∈ I) :
    Ideal.span {G} ⊔ I = Ideal.span {q} ⊔ I := by
  have aux {a b : A K} (hab : a - b ∈ I) : Ideal.span {a} ⊔ I ≤ Ideal.span {b} ⊔ I := by
    refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    exact Submodule.mem_sup.mpr ⟨b, Ideal.subset_span rfl, _, hab, add_sub_cancel _ _⟩
  exact le_antisymm (aux h) (aux (by rw [← neg_sub]; exact I.neg_mem h))

/-- The resolution inputs for the two genus cases of a hypersurface. -/
structure Geometry (K R : Type u) [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
    (s g : ℕ) : Prop where
  zero : ∀ S : Slice K R (Fin 2) (2 * s), S.J.radical = maximalIdeal R →
    RingHom.ker S.φ ≤ cut (2 * s) ^ 3 → HasKoszulPair K S.J 1 g
  one : ∀ S : Slice K R (Fin 2) (2 * s), S.J.radical = maximalIdeal R →
    S.v (.inr 1) ^ 2 ∈ S.J ^ 3 →
    ∃ d : KoszulData K S.J (S.generator (.inr 0)) (S.generator (.inl ())) g, NormalCharts d.L

/-- The hypersurface dichotomy of Theorem 8.3 in completed coordinates. -/
theorem hypersurface [IsAlgClosed K] [IsDomain R]
    {p g : ℕ} [CharP K p] (hp : p.Prime) (large : 7 ≤ p)
    (D : Derivation K R R) {z : R}
    (res : ∀ w : R, ∃ a : K, w - algebraMap K R a ∈ maximalIdeal R)
    (ht : z ∈ maximalIdeal R) (hit : D z = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = 1 + 2)
    (ci : CompleteIntersection K R 1) (geom : Geometry K R (p / 6) g)
    (regular : IsDomain (Hat R) ∨ PuncturedDifferentialBound K R := by exact Or.inl inferInstance) :
    (∃ n : ℕ, 3 ≤ n ∧ Nonempty (Hat R ≃ₐ[K] A K ⧸ Ideal.span {(x : A K) * y + t ^ n})) ∨
      p / 6 ≤ g := by
  obtain ⟨S, G, q, par, pow, ker, cases, err⟩ :=
    normalized_slice hp large D res ht hit dim emb ci
  have rad := S.radical (by omega)
  rcases cases with rfl | rfl | rfl
  · right
    rw [sub_zero] at err
    have le : RingHom.ker S.φ ≤ cut (2 * (p / 6)) ^ 3 := by
      rw [ker, Ideal.span_singleton_le_iff_mem]
      exact err
    obtain ⟨w, B, hw, ⟨d⟩⟩ := geom.zero S rad le
    have span : Submodule.span (R ⧸ S.J) (Set.range (S.J.toCotangent ∘ w)) = ⊤ := by
      rw [show S.J.toCotangent ∘ w = B from funext hw]
      exact B.span_eq
    have count := quadratic_count (c := 1) S (fun _ : Fin 0 ↦ 0)
      (by rw [sup_eq_right.mpr le]; simp) w span
    have bound := count.trans (counted_le_genus w d (pair_intersection w B hw))
    simp only [Nat.sub_zero, Nat.choose_self, mul_one] at bound
    omega
  · right
    let f : Fin 1 → Fiber K := fun _ ↦ X 1 ^ 2
    have eq : RingHom.ker S.φ ⊔ cut (2 * (p / 6)) ^ 3 =
        Ideal.span (Set.range (includeFiber ∘ f)) ⊔ cut (2 * (p / 6)) ^ 3 := by
      rw [ker, same_relation err]
      have range : Set.range (includeFiber ∘ f) = {(y : A K) ^ 2} := by
        ext a
        simp [f, Function.comp_def, includeFiber_X, y]
      rw [range]
    have quad : X 1 ^ 2 - f 0 ∈ maximalIdeal _ ^ 3 := by simp [f]
    obtain ⟨d, charts⟩ := geom.one S rad (S.rankOne_cube f eq quad)
    exact S.rankOne_genus par pow f eq quad d charts
  · left
    have le : (cut (2 * (p / 6)) : Ideal (A K)) ≤ m K := by
      rw [cut_eq, RankTwo.generators]
      apply Ideal.span_le.mpr
      rintro _ (rfl | rfl | rfl)
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Or.inl rfl)) _ (by omega)
      · exact Ideal.subset_span (Or.inr (Or.inl rfl))
      · exact Ideal.subset_span (Or.inr (Or.inr rfl))
    have exclude (e : A K ≃ₐ[K] A K) (fixes : e t = t) (eq : e G = x * y) : False := by
      rcases regular with domain | rel
      · exact exclude_of_prime (by rw [← ker]; exact RingHom.ker_isPrime S.φ) e fixes eq
      let w : Unit ⊕ Fin 2 → R := Sum.elim (fun _ ↦ z) (fun i ↦ S.v (.inr i))
      have lifts (i) : algebraMap R (Hat R) (w i) = S.φ (X i) := by
        rcases i with ⟨⟩ | i
        · exact par.symm
        · exact S.lifts (.inr i)
      exact rel.exclude_node S.φ S.onto w lifts ht ker e fixes eq
    obtain ⟨n, hn, ⟨e⟩⟩ := typeA_of_exclusion (Ideal.pow_right_mono le 3 err) exclude
    exact ⟨n, hn, ⟨(Ideal.quotientKerAlgEquivOfSurjective S.onto).symm.trans
      ((Ideal.quotientEquivAlgOfEq K ker).trans e)⟩⟩

end Surfaces.Geonormal.Taylor.Binary

namespace Surfaces.Geonormal.Taylor

open IsLocalRing RankTwo

universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] [IsLocalRing R]
  [IsNoetherianRing R] [IsDomain R]

/-- The completed equation in the type A alternative of Theorem 8.3. -/
def HasTypeACompletion (K R : Type u) [Field K] [CommRing R] [Algebra K R] [IsLocalRing R] :=
  ∃ n : ℕ, 3 ≤ n ∧ Nonempty (Hat R ≃ₐ[K] A K ⧸ Ideal.span {(x : A K) * y + t ^ n})

/-- The local dichotomy in all positive codimensions, given the resolution inputs. -/
theorem local_genus [IsAlgClosed K]
    {c p g : ℕ} [CharP K p] (hp : p.Prime) (large : 7 ≤ p) (hc : 1 ≤ c)
    (D : Derivation K R R) {z : R}
    (res : ∀ w : R, ∃ a : K, w - algebraMap K R a ∈ maximalIdeal R)
    (ht : z ∈ maximalIdeal R) (hit : D z = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c)
    (hyp : c = 1 → Binary.Geometry K R (p / 6) g)
    (geom : 2 ≤ c → ∀ S : Slice K R (Fin (c + 1)) (2 * (p / 6)),
      S.J.radical = maximalIdeal R → HasKoszulPair K S.J c g)
    (regular : IsDomain (Hat R) ∨ PuncturedDifferentialBound K R := by exact Or.inl inferInstance) :
    HasTypeACompletion K R ∨ p / 6 ≤ g := by
  by_cases h : c = 1
  · subst c
    exact Binary.hypersurface hp large D res ht hit dim emb ci (hyp rfl) regular
  have high : 2 ≤ c := by omega
  obtain ⟨_, _, _, _, _, _, bound⟩ :=
    genus_comparison hp large D res ht hit dim emb ci (geom high)
  have := bound (Or.inl high)
  exact Or.inr (by omega)

end Surfaces.Geonormal.Taylor
