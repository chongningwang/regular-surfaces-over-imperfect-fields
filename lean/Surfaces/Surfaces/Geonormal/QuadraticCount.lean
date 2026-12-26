/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SliceDescent
import all Surfaces.Geonormal.SliceDescent
import all Surfaces.Geonormal.FirstGradedPiece
import all Surfaces.Geonormal.PowerSeriesPresentation
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Quadratic monomials for the local length count in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open MvPowerSeries IsLocalRing

variable {K R A ι : Type*} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]

open Module

/-- The image of I in R/U, regarded as a vector space over K. -/
def layer (K : Type*) [Field K] [Algebra K R] (I U : Ideal R) : Submodule K (R ⧸ U) :=
  (I.map (Ideal.Quotient.mk U)).restrictScalars K

theorem in_layer {I U : Ideal R} {x : R ⧸ U} :
    x ∈ layer K I U ↔ ∃ a ∈ I, Ideal.Quotient.mk U a = x :=
  Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective

private def wt (n : ℕ) : Unit ⊕ ι → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ n)
private def power (n : ℕ) : Unit ⊕ ι → ℕ := Sum.elim (fun _ ↦ n) (fun _ ↦ 1)
private def expn (n : ℕ) (i : Unit ⊕ ι) := Finsupp.single i (power n i)
private def pairExp (n : ℕ) : Sym2 (Unit ⊕ ι) → (Unit ⊕ ι →₀ ℕ) :=
  Sym2.lift ⟨fun i j ↦ expn n i + expn n j, fun _ _ ↦ add_comm _ _⟩
private def index (n : ℕ) (z : Fin n × Sym2 (Unit ⊕ ι)) :=
  Finsupp.single (.inl ()) z.1.val + pairExp n z.2

private theorem weight_gen (n : ℕ) (i : Unit ⊕ ι) :
    Finsupp.weight (wt n) (expn n i) = n := by
  cases i <;> simp [expn, Finsupp.weight_single, wt, power]

private theorem weight_index (n : ℕ) (z : Fin n × Sym2 (Unit ⊕ ι)) :
    Finsupp.weight (wt n) (index n z) = z.1.val + (n + n) := by
  obtain ⟨k, z⟩ := z
  induction z using Sym2.ind with
  | _ i j =>
    simp only [index, pairExp, Sym2.lift_mk, map_add, weight_gen, Finsupp.weight_single]
    simp [wt]

private theorem index_inj (n : ℕ) :
    Function.Injective (index (ι := ι) n) := by
  classical
  rintro ⟨k, p⟩ ⟨l, q⟩ h
  have e := congrArg (Finsupp.weight (wt n)) h
  rw [weight_index, weight_index] at e
  obtain rfl : k = l := Fin.ext (Nat.add_right_cancel e)
  have he : pairExp n p = pairExp n q := add_left_cancel h
  congr 1
  clear h e
  induction p using Sym2.ind with
  | _ a b =>
    induction q using Sym2.ind with
    | _ c d =>
      change expn n a + expn n b = expn n c + expn n d at he
      have pos (i : Unit ⊕ ι) : power n i ≠ 0 := by
        cases i
        · exact k.pos.ne'
        · exact one_ne_zero
      have aux (x y : Unit ⊕ ι) (hxy : expn n x = expn n y) : x = y := by
        by_contra ne
        have := DFunLike.congr_fun hxy x
        simp [expn, ne, pos] at this
      rw [Sym2.eq_iff]
      by_cases hac : a = c
      · subst c
        exact Or.inl ⟨rfl, aux _ _ (add_left_cancel he)⟩
      by_cases had : a = d
      · subst d
        rw [add_comm (expn n c)] at he
        exact Or.inr ⟨rfl, aux _ _ (add_left_cancel he)⟩
      have := DFunLike.congr_fun he a
      simp [expn, Finsupp.single_apply, hac, had, pos] at this

private theorem mon_gen (n : ℕ) (i : Unit ⊕ ι) :
    gen n i = (monomial (expn n i) 1 : Ambient ι K) := by
  cases i with
  | inl u => exact X_pow_eq _ _
  | inr i => rfl

private theorem cut_weight (n : ℕ) {a : Ambient ι K} (ha : a ∈ cut n) :
    n ≤ weightedOrder (wt n) a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [mon_gen, weightedOrder_monomial_of_ne_zero _ one_ne_zero, weight_gen]
  | zero => simp
  | add x y _ _ hx hy => exact (le_min hx hy).trans (min_weightedOrder_le_add _)
  | smul r x _ hx =>
    rw [smul_eq_mul, mul_comm]
    exact hx.trans ((le_self_add).trans (le_weightedOrder_mul _))

private theorem cube_coeff (n : ℕ) {a : Ambient ι K} (ha : a ∈ cut n ^ 3)
    (z : Fin n × Sym2 (Unit ⊕ ι)) : coeff (index n z) a = 0 := by
  have bound (k : ℕ) {x : Ambient ι K} (hx : x ∈ cut n ^ k) :
      ↑(k * n) ≤ weightedOrder (wt n) x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro u hu v hv
        rw [Nat.succ_mul, Nat.cast_add]
        exact (add_le_add (ih hu) (cut_weight n hv)).trans (le_weightedOrder_mul _)
      · intro u v hu hv
        exact (le_min hu hv).trans (min_weightedOrder_le_add _)
  apply coeff_eq_zero_of_lt_weightedOrder (wt n)
  apply lt_of_lt_of_le _ (bound 3 ha)
  rw [weight_index]
  exact_mod_cast (show z.1.val + (n + n) < 3 * n by omega)

private theorem mon_mem (n : ℕ) (z : Fin n × Sym2 (Unit ⊕ ι)) :
    (monomial (index n z) 1 : Ambient ι K) ∈ cut n ^ 2 := by
  obtain ⟨k, z⟩ := z
  induction z using Sym2.ind with
  | _ i j =>
    have h := Ideal.mul_mem_mul (gen_mem (K := K) n i) (gen_mem n j)
    rw [mon_gen, mon_gen, monomial_mul_monomial, one_mul] at h
    have g := Ideal.mul_mem_left _ (monomial (Finsupp.single (.inl ()) k.val) 1) h
    rw [monomial_mul_monomial, one_mul, ← sq] at g
    exact g

theorem ambient_lower [Fintype ι] (n : ℕ)
    [Module.Finite K (layer K (cut n ^ 2 : Ideal (Ambient ι K)) (cut n ^ 3))] :
    n * (Fintype.card ι + 2).choose 2 ≤
      finrank K (layer K (cut n ^ 2 : Ideal (Ambient ι K)) (cut n ^ 3)) := by
  classical
  let B := layer K (cut n ^ 2 : Ideal (Ambient ι K)) (cut n ^ 3)
  let q := Ideal.Quotient.mkₐ K (cut n ^ 3 : Ideal (Ambient ι K))
  let v : Fin n × Sym2 (Unit ⊕ ι) → B := fun z ↦
    ⟨q (monomial (index n z) 1), in_layer.mpr ⟨_, mon_mem n z, rfl⟩⟩
  have lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha z
    have hz := congrArg B.subtype ha
    simp only [map_sum, map_smul, map_zero, Submodule.subtype_apply, v] at hz
    have mem : ∑ j, a j • monomial (index n j) (1 : K) ∈ (cut n ^ 3 : Ideal (Ambient ι K)) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q _ = 0
      rw [map_sum]
      simpa only [map_smul] using hz
    have e := cube_coeff n mem z
    simpa [map_sum, map_smul, coeff_monomial, (index_inj n).eq_iff] using e
  simpa [Sym2.card, Nat.add_comm 1, Nat.add_assoc] using lin.fintype_card_le_finrank

/-- Each generator of an ideal annihilated modulo U by L costs at most
the K-dimension of R/L. -/
theorem relation_cost {δ : Type*} [Fintype δ] (L U : Ideal R) [Module.Finite K (R ⧸ L)]
    (r : δ → R) (kill : ∀ i, ∀ x ∈ L, x * r i ∈ U) :
    Module.Finite K (layer K (Ideal.span (Set.range r)) U) ∧
    finrank K (layer K (Ideal.span (Set.range r)) U) ≤ finrank K (R ⧸ L) * Fintype.card δ := by
  classical
  let b := Module.finBasis K (R ⧸ L)
  let q := Ideal.Quotient.mkₐ K U
  choose y hy using fun i ↦ Ideal.Quotient.mk_surjective (b i)
  let v := fun z : Fin (finrank K (R ⧸ L)) × δ ↦ q (y z.1 * r z.2)
  let P := Submodule.span K (Set.range v)
  have le : layer K (Ideal.span (Set.range r)) U ≤ P := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := in_layer.mp hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
    change q _ ∈ P
    rw [map_sum]
    apply P.sum_mem
    intro i _
    let d := b.repr (Ideal.Quotient.mk L (c i))
    have mem : c i - ∑ j, d j • y j ∈ L := by
      apply Ideal.Quotient.eq.mp
      change _ = Ideal.Quotient.mkₐ K L _
      rw [map_sum]
      simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk, hy]
      exact (b.sum_repr _).symm
    have eq : q ((c i - ∑ j, d j • y j) * r i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (kill i _ mem)
    rw [sub_mul, map_sub, sub_eq_zero, Finset.sum_mul, map_sum] at eq
    rw [eq]
    apply P.sum_mem
    intro j _
    rw [smul_mul_assoc, map_smul]
    exact P.smul_mem _ (Submodule.subset_span ⟨(j, i), rfl⟩)
  have : Module.Finite K P := Module.Finite.span_of_finite K (Set.finite_range v)
  refine ⟨Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective _),
    (Submodule.finrank_mono le).trans ?_⟩
  apply (finrank_span_le_ncard (R := K) _ (Set.finite_range v)).trans
  change Nat.card (Set.range v) ≤ _
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_range_le v

theorem finite_layer [IsNoetherianRing R] (L I U : Ideal R) [Module.Finite K (R ⧸ L)]
    (kill : L * I ≤ U) : Module.Finite K (layer K I U) := by
  classical
  obtain ⟨s, hs, eq⟩ := Submodule.fg_def.mp I.fg_of_isNoetherianRing
  let := hs.fintype
  let r : s → R := Subtype.val
  have e : Ideal.span (Set.range r) = I := by rw [Subtype.range_coe]; exact eq
  rw [← e]
  exact (relation_cost (K := K) L U r (fun i x hx ↦
    kill (Ideal.mul_mem_mul hx (show r i ∈ I by rw [← e]; exact Ideal.subset_span ⟨i, rfl⟩)))).1

/-- Compare layers by rank-nullity, bounding the kernel in the source. -/
theorem transfer {I U W : Ideal R} {I' U' : Ideal A}
    [Module.Finite K (layer K I U)] [Module.Finite K (layer K W U)]
    [Module.Finite K (layer K I' U')] (f : R →ₐ[K] A)
    (hi : ∀ a ∈ I, f a ∈ I') (hu : ∀ a ∈ U, f a ∈ U')
    (hk : ∀ a ∈ I, f a ∈ U' → a ∈ W ⊔ U) :
    finrank K (layer K I U) ≤ finrank K (layer K I' U') + finrank K (layer K W U) := by
  let g := Ideal.Quotient.liftₐ U ((Ideal.Quotient.mkₐ K U').comp f)
    (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hu a ha))
  let F := g.toLinearMap.domRestrict (layer K I U)
  have le : F.range ≤ layer K I' U' := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := in_layer.mp hx
    exact in_layer.mpr ⟨_, hi a ha, rfl⟩
  have ker : ∀ x ∈ F.ker, (x : R ⧸ U) ∈ layer K W U := by
    rintro ⟨x, hx⟩ h
    obtain ⟨a, ha, rfl⟩ := in_layer.mp hx
    have mem : f a ∈ U' := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp h)
    obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp (hk _ ha mem)
    refine in_layer.mpr ⟨b, hb, ?_⟩
    change _ = Ideal.Quotient.mk U a
    rw [← he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hc, add_zero]
  let H := ((layer K I U).subtype.comp F.ker.subtype).codRestrict (layer K W U)
    (fun x ↦ ker x x.property)
  rw [← F.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono le)
    (LinearMap.finrank_le_finrank_of_injective (f := H)
      (fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun z : layer K W U ↦ z.val) e))))

theorem truncated_finite {I : Ideal R} (n : ℕ)
    (e : (R ⧸ (I : Ideal R)) ≃ₐ[K] Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n}) :
    Module.Finite K (R ⧸ I) := by
  have : Module.Finite K (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ n}) :=
    (Polynomial.monic_X_pow n).finite_adjoinRoot
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem finite_quad [IsNoetherianRing R] (I : Ideal R) [Module.Finite K (R ⧸ I)] :
    Module.Finite K (layer K (I ^ 2) (I ^ 3)) :=
  finite_layer I _ _ (by rw [pow_succ' I 2])

variable [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}

namespace Slice

theorem quad_descent [Finite ι] (s : Slice K R ι n) :
    Module.finrank K (layer K (sliceIdeal s.φ n ^ 2) (sliceIdeal s.φ n ^ 3)) ≤
      Module.finrank K (layer K (s.J ^ 2) (s.J ^ 3)) := by
  have := truncated_finite n s.truncated
  have := finite_quad (K := K) s.J
  let V := layer K (s.J ^ 2) (s.J ^ 3)
  let W := layer K (sliceIdeal s.φ n ^ 2) (sliceIdeal s.φ n ^ 3)
  have mem (x : W) : (s.quotient 3).symm x.val ∈ V := by
    obtain ⟨a, ha, e⟩ := in_layer.mp x.property
    obtain ⟨b, hb⟩ := s.approx 3 a
    have bb : b ∈ s.J ^ 2 := by
      rw [← s.contract, Ideal.mem_comap]
      simpa using (sliceIdeal s.φ n ^ 2).sub_mem ha
        (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) hb)
    refine in_layer.mpr ⟨b, bb, ?_⟩
    rw [AlgEquiv.eq_symm_apply, ← e]
    exact (Ideal.Quotient.eq.mpr hb).symm
  let F := ((s.quotient 3).symm.toLinearMap.comp W.subtype).codRestrict V mem
  exact LinearMap.finrank_le_finrank_of_injective (f := F) fun x y h ↦
    Subtype.ext ((s.quotient 3).symm.injective (congrArg (fun z : V ↦ z.val) h))

end Slice

private theorem cut_size [Finite ι] (n : ℕ) :
    Module.Finite K (Ambient ι K ⧸ (cut n : Ideal (Ambient ι K))) ∧
    finrank K (Ambient ι K ⧸ (cut n : Ideal (Ambient ι K))) = n := by
  let f := AlgHom.id K (Ambient ι K)
  have h : RingHom.ker f ≤ cut n ^ 2 := by
    intro x hx
    have : x = 0 := RingHom.mem_ker.mp hx
    rw [this]
    exact Ideal.zero_mem _
  have eq : sliceIdeal f n = cut n := Ideal.map_id _
  rw [← eq]
  exact ⟨truncated_finite _ (sliceEquiv f n Function.surjective_id h),
    slice_finrank f n Function.surjective_id h⟩

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Unordered products generate the square of the ideal. -/
theorem symmetric_products (g : ι → R) :
    Ideal.span (Set.range g) ^ 2 =
      Ideal.span (Set.range (Sym2.lift ⟨fun i j ↦ g i * g j, fun _ _ ↦ mul_comm _ _⟩)) := by
  rw [sq, Ideal.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨s(i, j), rfl⟩
  · rintro ⟨z, rfl⟩
    induction z using Sym2.ind with
    | _ i j => exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩

/-- The ambient degree-two layer has one copy of the truncated parameter
algebra per unordered pair, including the squares. -/
theorem ambient_dimension [Fintype ι] (n : ℕ) :
    finrank K (layer K (cut n ^ 2 : Ideal (Ambient ι K)) (cut n ^ 3)) =
      n * (Fintype.card ι + 2).choose 2 := by
  classical
  obtain ⟨hf, size⟩ := cut_size (ι := ι) (K := K) n
  let L : Ideal (Ambient ι K) := cut n
  have := finite_quad (K := K) L
  apply le_antisymm _ (ambient_lower n)
  let r : Sym2 (Unit ⊕ ι) → Ambient ι K :=
    Sym2.lift ⟨fun i j ↦ gen n i * gen n j, fun _ _ ↦ mul_comm _ _⟩
  have eq : L ^ 2 = Ideal.span (Set.range r) := symmetric_products (gen n)
  have kill (i) (x : Ambient ι K) (hx : x ∈ L) : x * r i ∈ L ^ 3 := by
    rw [pow_succ', eq]
    exact Ideal.mul_mem_mul hx (Ideal.subset_span ⟨i, rfl⟩)
  have bound := (relation_cost (K := K) L (L ^ 3) r kill).2
  rw [← eq, show finrank K (_ ⧸ L) = n from size] at bound
  simpa [Sym2.card, Nat.add_comm 1, Nat.add_assoc] using bound

omit [IsNoetherianRing R] in
/-- Membership in the kernel of the map on degree two is exactly
membership in the span of the displayed relations modulo the cube. -/
theorem quadratic_kernel {δ : Type*} (s : Slice K R ι n)
    (f : δ → Ambient ι K)
    (eq : RingHom.ker s.φ ⊔ cut n ^ 3 = Ideal.span (Set.range f) ⊔ cut n ^ 3)
    (a : Ambient ι K) :
    s.φ a ∈ sliceIdeal s.φ n ^ 3 ↔ a ∈ Ideal.span (Set.range f) ⊔ cut n ^ 3 := by
  change a ∈ Ideal.comap s.φ (Ideal.map s.φ (cut n) ^ 3) ↔ _
  rw [← Ideal.map_pow, Ideal.comap_map_of_surjective _ s.onto,
    ← RingHom.ker_eq_comap_bot, sup_comm, eq]

/-- Passing to the surface removes at most one copy of the parameter
algebra for each equation that survives modulo the cube. -/
theorem quadratic_lower {c r : ℕ} (s : Slice K R (Fin (c + 1)) n)
    (f : Fin r → Ambient (Fin (c + 1)) K)
    (eq : RingHom.ker s.φ ⊔ cut n ^ 3 = Ideal.span (Set.range f) ⊔ cut n ^ 3) :
    n * (c + 3).choose 2 ≤ finrank K (layer K (s.J ^ 2) (s.J ^ 3)) + n * r := by
  let L : Ideal (Ambient (Fin (c + 1)) K) := cut n
  obtain ⟨hf, size⟩ := cut_size (ι := Fin (c + 1)) (K := K) n
  have := finite_quad (K := K) L
  have := truncated_finite n (sliceEquiv s.φ n s.onto s.ker)
  have := finite_quad (K := K) (sliceIdeal s.φ n)
  have mem : Ideal.span (Set.range f) ≤ L ^ 2 := by
    refine le_trans (le_sup_left (b := cut n ^ 3)) ?_
    rw [← eq]
    exact sup_le s.ker (Ideal.pow_le_pow_right (by decide))
  obtain ⟨hw, bound⟩ := relation_cost (K := K) L (L ^ 3) f (fun i x hx ↦ by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hx (mem (Ideal.subset_span ⟨i, rfl⟩)))
  rw [Fintype.card_fin, show finrank K (_ ⧸ L) = n from size] at bound
  have push (k : ℕ) (a : Ambient (Fin (c + 1)) K) (ha : a ∈ L ^ k) :
      s.φ a ∈ sliceIdeal s.φ n ^ k := by
    unfold sliceIdeal
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  have loss := transfer (W := Ideal.span (Set.range f)) s.φ (push 2) (push 3)
    (fun a _ h ↦ (quadratic_kernel s f eq a).mp h)
  have lo := ambient_lower (K := K) (ι := Fin (c + 1)) n
  rw [Fintype.card_fin] at lo
  exact lo.trans (loss.trans (Nat.add_le_add s.quad_descent bound))

/-- The indexing singles out the first two classes of the chosen basis. -/
abbrev Frame (c : ℕ) := Unit ⊕ Unit ⊕ Fin c

variable {c : ℕ} {J : Ideal R}

def pairIdeal (w : Frame c → J) : Ideal R :=
  Ideal.span {(w (.inl ()) : R), (w (.inr (.inl ())) : R)}

private def products (w : Frame c → J) : Frame c ⊕ (Unit ⊕ Fin c) → R :=
  Sum.elim (fun i ↦ (w (.inl ()) : R) * w i)
    (fun j ↦ (w (.inr (.inl ())) : R) * w (.inr j))

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem pair_le (w : Frame c → J) : pairIdeal w ≤ J := by
  apply Ideal.span_le.mpr
  rintro _ (rfl | h)
  · exact (w _).property
  · rw [Set.mem_singleton_iff] at h
    rw [h]
    exact (w _).property

omit [IsLocalRing R] [IsNoetherianRing R] in
private theorem products_span (w : Frame c → J)
    (span : Submodule.span (R ⧸ J) (Set.range (J.toCotangent ∘ w)) = ⊤) :
    pairIdeal w * J ⊔ J ^ 3 ≤ Ideal.span (Set.range (products w)) ⊔ J ^ 3 := by
  have small : Submodule.span R (Set.range (J.toCotangent ∘ w)) = ⊤ := by
    apply top_unique
    intro x htop
    clear htop
    have hx : x ∈ Submodule.span (R ⧸ J) (Set.range (J.toCotangent ∘ w)) := by simp [span]
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
      exact Submodule.smul_mem _ _ hx
  have gen := Ideal.le_span_sup_sq_of_span_toCotangent_eq_top J (f := w) small
  refine sup_le ((Ideal.mul_mono le_rfl gen).trans ?_) le_sup_right
  rw [Ideal.mul_sup]
  apply sup_le_sup
  · unfold pairIdeal
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, _, ⟨i, rfl⟩, rfl⟩
    rcases hx with rfl | hx
    · exact Ideal.subset_span ⟨.inl i, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    subst x
    cases i with
    | inl u =>
      exact Ideal.subset_span ⟨.inl (.inr (.inl ())), mul_comm _ _⟩
    | inr j => exact Ideal.subset_span ⟨.inr j, rfl⟩
  · rw [pow_succ' J 2]
    exact Ideal.mul_mono (pair_le w) le_rfl

/-- Quotienting by products involving the first two basis elements costs
at most (2c+3) copies of R/J. The mixed product occurs just once. -/
theorem pair_cost (s : Slice K R (Fin (c + 1)) n) (w : Frame c → s.J)
    (span : Submodule.span (R ⧸ s.J) (Set.range (s.J.toCotangent ∘ w)) = ⊤) :
    finrank K (layer K (s.J ^ 2) (s.J ^ 3)) ≤
      finrank K (layer K (s.J ^ 2) (pairIdeal w * s.J ⊔ s.J ^ 3)) + n * (2 * c + 3) := by
  have := truncated_finite n s.truncated
  have := finite_quad (K := K) s.J
  have hu : s.J ^ 3 ≤ pairIdeal w * s.J ⊔ s.J ^ 3 := le_sup_right
  have := finite_layer (K := K) s.J (s.J ^ 2) (pairIdeal w * s.J ⊔ s.J ^ 3)
    (by rw [← pow_succ']; exact hu)
  have kill (i) (x : R) (hx : x ∈ s.J) : x * products w i ∈ s.J ^ 3 := by
    rw [pow_succ', sq]
    cases i with
    | inl i => exact Ideal.mul_mem_mul hx (Ideal.mul_mem_mul (w _).property (w i).property)
    | inr j => exact Ideal.mul_mem_mul hx (Ideal.mul_mem_mul (w _).property (w _).property)
  obtain ⟨hw, bound⟩ := relation_cost (K := K) s.J (s.J ^ 3) (products w) kill
  have card : Fintype.card (Frame c ⊕ (Unit ⊕ Fin c)) = 2 * c + 3 := by
    simp [Frame]
    omega
  rw [s.finrank, card] at bound
  have loss := transfer (I := s.J ^ 2) (I' := s.J ^ 2) (W := Ideal.span (Set.range (products w)))
    (U := s.J ^ 3) (U' := pairIdeal w * s.J ⊔ s.J ^ 3) (AlgHom.id K R)
    (fun _ h ↦ h) (fun _ h ↦ hu h) (fun _ _ h ↦ products_span w span h)
  exact loss.trans (Nat.add_le_add_left bound _)

/-- The quadratic estimate with r relations, including r = 0 if all
defining equations vanish modulo the cube. -/
theorem quadratic_count {r : ℕ} (s : Slice K R (Fin (c + 1)) n)
    (f : Fin r → Ambient (Fin (c + 1)) K)
    (eq : RingHom.ker s.φ ⊔ cut n ^ 3 = Ideal.span (Set.range f) ⊔ cut n ^ 3)
    (w : Frame c → s.J)
    (span : Submodule.span (R ⧸ s.J) (Set.range (s.J.toCotangent ∘ w)) = ⊤) :
    n * ((c + 1).choose 2 - r) ≤
      finrank K (layer K (s.J ^ 2) (pairIdeal w * s.J ⊔ s.J ^ 3)) := by
  have lo := quadratic_lower s f eq
  have cost := pair_cost s w span
  have ident : (c + 3).choose 2 = (c + 1).choose 2 + (2 * c + 3) := by
    rw [Nat.choose_succ_succ (c + 2) 1, Nat.choose_succ_succ (c + 1) 1,
      Nat.choose_one_right, Nat.choose_one_right]
    norm_num
    omega
  rw [ident, Nat.mul_add] at lo
  rw [Nat.mul_sub]
  omega

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- If the two classes extend to a basis then intersecting their ideal
with the square introduces no additional relations. -/
theorem pair_intersection (w : Frame c → J)
    (B : Module.Basis (Frame c) (R ⧸ J) J.Cotangent)
    (hw : ∀ i, J.toCotangent (w i) = B i) :
    pairIdeal w ⊓ J ^ 2 = pairIdeal w * J := by
  classical
  refine le_antisymm ?_ (le_inf Ideal.mul_le_left (by
    rw [sq]
    exact Ideal.mul_mono (pair_le w) le_rfl))
  intro x hx
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hx.1
  let i : Frame c := .inl ()
  let j : Frame c := .inr (.inl ())
  have ne : i ≠ j := by simp [i, j]
  have zero : J.toCotangent (u • w i + v • w j) = 0 := by
    rw [Ideal.toCotangent_eq_zero]
    change u * (w i : R) + v * (w j : R) ∈ J ^ 2
    exact e.symm ▸ hx.2
  rw [map_add, map_smul, map_smul, hw, hw, ← algebraMap_smul (R ⧸ J) u,
    ← algebraMap_smul (R ⧸ J) v] at zero
  have hu : u ∈ J := by
    have h := DFunLike.congr_fun (congrArg B.repr zero) i
    simpa [Finsupp.single_apply, ne, Ne.symm ne, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] using h
  have hv : v ∈ J := by
    have h := DFunLike.congr_fun (congrArg B.repr zero) j
    simpa [Finsupp.single_apply, ne, Ne.symm ne, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] using h
  rw [← e, mul_comm u, mul_comm v]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) hu)
    (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hv)

/-- If the defining equations have order at least three, no quadratic
relation needs to be subtracted. -/
theorem no_quadratic_relations (s : Slice K R (Fin (c + 1)) n)
    (f : Fin c → MvPowerSeries (Fin (c + 1)) K)
    (eq : RingHom.ker s.φ ⊔ cut n ^ 3 =
      Ideal.span (Set.range (includeFiber ∘ f)) ⊔ cut n ^ 3)
    (high : ∀ i, f i ∈ maximalIdeal _ ^ 3)
    (w : Frame c → s.J)
    (span : Submodule.span (R ⧸ s.J) (Set.range (s.J.toCotangent ∘ w)) = ⊤) :
    n * (c + 1).choose 2 ≤
      finrank K (layer K (s.J ^ 2) (pairIdeal w * s.J ⊔ s.J ^ 3)) := by
  have le : Ideal.map includeFiber (maximalIdeal (MvPowerSeries (Fin (c + 1)) K)) ≤ cut n := by
    rw [maximalIdeal_eq_span_range_X, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change includeFiber (MvPowerSeries.X i) ∈ cut n
    rw [includeFiber_X]
    exact gen_mem n (.inr i)
  have zero : Ideal.span (Set.range (includeFiber ∘ f)) ≤ cut n ^ 3 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Ideal.pow_right_mono le 3
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (high i)
  have empty : RingHom.ker s.φ ⊔ cut n ^ 3 =
      Ideal.span (Set.range (fun _ : Fin 0 ↦ (0 : Ambient (Fin (c + 1)) K))) ⊔ cut n ^ 3 := by
    rw [eq, sup_eq_right.mpr zero]
    simp
  exact quadratic_count s _ empty w span

/-- The length estimate before the Koszul comparison in Theorem 8.3.
The first two classes may be any pair extending to a conormal basis. -/
theorem local_quadratic_count [IsDomain R] {p : ℕ} [CharP K p] (hp : p.Prime)
    (D : Derivation K R R) {t : R}
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (ht : t ∈ maximalIdeal R) (hit : D t = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c) :
    ∃ (s : Slice K R (Fin (c + 1)) (2 * (p / 6))) (f : Fin c → MvPowerSeries (Fin (c + 1)) K),
      s.v (.inl ()) = t ^ (2 * (p / 6)) ∧ (∀ i, f i ∈ maximalIdeal _ ^ 2) ∧
      (RingHom.ker s.φ ⊔ cut (2 * (p / 6)) ^ 3 =
        Ideal.span (Set.range (includeFiber ∘ f)) ⊔ cut (2 * (p / 6)) ^ 3) ∧
      ∀ (w : Frame c → s.J) (B : Module.Basis (Frame c) (R ⧸ s.J) s.J.Cotangent),
        (∀ i, s.J.toCotangent (w i) = B i) →
        let d := finrank K (layer K (s.J ^ 2) (pairIdeal w * s.J ⊔ s.J ^ 3))
        pairIdeal w ⊓ s.J ^ 2 = pairIdeal w * s.J ∧
        2 * (p / 6) * ((c + 1).choose 2 - c) ≤ d ∧
        (2 ≤ c ∨ (c = 1 ∧ ∀ i, f i ∈ maximalIdeal _ ^ 3) → 2 * (p / 6) ≤ d) := by
  obtain ⟨s, f, param, order, eq⟩ := local_slice hp D res ht hit dim emb ci
  refine ⟨s, f, param, order, eq, fun w B hw ↦ ?_⟩
  have span : Submodule.span (R ⧸ s.J) (Set.range (s.J.toCotangent ∘ w)) = ⊤ := by
    rw [show s.J.toCotangent ∘ w = B from funext hw]
    exact B.span_eq
  have bound := quadratic_count s _ eq w span
  refine ⟨pair_intersection w B hw, bound, ?_⟩
  rintro (hc | ⟨hc, high⟩)
  · have h : 1 ≤ (c + 1).choose 2 - c := by
      rw [Nat.choose_succ_succ c 1, Nat.choose_one_right]
      rw [Nat.add_sub_cancel_left]
      exact Nat.choose_pos hc
    exact le_trans (Nat.le_mul_of_pos_right _ h) bound
  · have full := no_quadratic_relations s f eq high w span
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega : 2 ≤ c + 1))) full

end Surfaces.Geonormal.Taylor
