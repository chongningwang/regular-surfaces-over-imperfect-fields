/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.KrullDimension.PowerSeries
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.KrullDimension.Regular
public import Surfaces.Geonormal.CompletedEquations
public import TauCeti.RingTheory.MvPowerSeries.Ideal
public import TauCeti.RingTheory.MvPowerSeries.Evaluation
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square

/-! # The ambient presentation and special fiber in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open IsLocalRing MvPowerSeries

variable {K R ι : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The distinguished variable is separate from the special fiber variables. -/
abbrev Ambient (ι K : Type*) [Field K] := MvPowerSeries (Unit ⊕ ι) K

def parameter : Ambient ι K := X (.inl ())

def includeFiber : MvPowerSeries ι K →ₐ[K] Ambient ι K :=
  (sumAlgEquiv K K Unit ι).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom K (MvPowerSeries ι K) (PowerSeries (MvPowerSeries ι K)))

def specialize : Ambient ι K →+* MvPowerSeries ι K :=
  PowerSeries.constantCoeff.comp (sumAlgEquiv K K Unit ι).toRingEquiv.toRingHom

theorem includeFiber_X (i : ι) : includeFiber (X i) = (X (.inr i) : Ambient ι K) :=
  sumAlgEquiv_symm_C_X i

theorem specialize_include (F : MvPowerSeries ι K) : specialize (includeFiber F) = F := by
  change PowerSeries.constantCoeff ((sumAlgEquiv K K Unit ι)
    ((sumAlgEquiv K K Unit ι).symm (PowerSeries.C F))) = F
  rw [AlgEquiv.apply_symm_apply, PowerSeries.constantCoeff_C]

theorem specialize_parameter : specialize (parameter : Ambient ι K) = 0 := by
  change PowerSeries.constantCoeff ((sumAlgEquiv K K Unit ι) (X (.inl ()))) = 0
  rw [sumAlgEquiv_X_inl]
  exact PowerSeries.constantCoeff_X

theorem expand (a : Ambient ι K) : a - includeFiber (specialize a) ∈ Ideal.span {parameter} := by
  let e := sumAlgEquiv K K Unit ι
  rw [Ideal.mem_span_singleton]
  have h : PowerSeries.X ∣ e (a - includeFiber (specialize a)) := by
    rw [PowerSeries.X_dvd_iff]
    change specialize (a - includeFiber (specialize a)) = 0
    rw [map_sub, specialize_include, sub_self]
  obtain ⟨b, hb⟩ := h
  refine ⟨e.symm b, e.injective ?_⟩
  rw [map_mul, AlgEquiv.apply_symm_apply, hb]
  rw [show e parameter = PowerSeries.X from sumAlgEquiv_X_inl ()]

variable [Finite ι] [IsLocalRing R] [IsNoetherianRing R]

abbrev Hat (R : Type*) [CommRing R] [IsLocalRing R] := AdicCompletion (maximalIdeal R) R

theorem presentation (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (v : ι → R) (gen : Ideal.span (Set.range v) = maximalIdeal R) :
    ∃ φ : MvPowerSeries ι K →ₐ[K] Hat R, Function.Surjective φ ∧
      ∀ i, φ (X i) = algebraMap R (Hat R) (v i) := by
  let j := algebraMap R (Hat R)
  have onto : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (Hat R))).comp
      (algebraMap K (Hat R))) := by
    intro z
    obtain ⟨w, hw⟩ := (AdicCompletion.residueField_map_bijective R).surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨a, ha⟩ := res x
    have eq : residue R x = residue R (algebraMap K R a) := Ideal.Quotient.eq.mpr ha
    change ResidueField.map j (residue R x) = z at hw
    rw [eq, ResidueField.map_residue] at hw
    exact ⟨a, hw⟩
  have h : Ideal.span (Set.range (j ∘ v)) = maximalIdeal (Hat R) := by
    rw [AdicCompletion.maximalIdeal_eq_map, Set.range_comp, ← Ideal.map_span]
    exact congrArg (Ideal.map j) gen
  obtain ⟨φ, hs, hc, hv⟩ := exists_surjective_ringHom_of_isAdicComplete
    (algebraMap K (Hat R)) onto (j ∘ v) h
  exact ⟨{ φ with commutes' := fun a ↦ DFunLike.congr_fun hc a }, hs, hv⟩

omit [IsNoetherianRing R] in
/-- A minimal system of generators excludes constant and linear relations. -/
theorem kernel_order (φ : MvPowerSeries ι K →ₐ[K] R) (hs : Function.Surjective φ)
    (dim : (maximalIdeal R).spanFinrank = Nat.card ι) :
    RingHom.ker φ ≤ maximalIdeal (MvPowerSeries ι K) ^ 2 := by
  classical
  let e := (Finite.equivFin ι).symm
  let v : Fin (Nat.card ι) → MvPowerSeries ι K := X ∘ e
  have gen : Ideal.span (Set.range v) = maximalIdeal _ := by
    rw [maximalIdeal_eq_span_range_X, show Set.range v = Set.range X from
      e.surjective.range_comp X]
  have img : Ideal.span (Set.range (φ ∘ v)) = maximalIdeal R := by
    rw [Set.range_comp, ← Ideal.map_span, gen]
    exact map_maximalIdeal_of_surjective φ.toRingHom hs
  intro F hF
  have hm : F ∈ maximalIdeal _ := (mem_maximalIdeal _).mpr fun h ↦ by
    have u := h.map φ
    rw [RingHom.mem_ker.mp hF] at u
    exact not_isUnit_zero u
  rw [← gen, Ideal.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, rfl⟩ := hm
  have zero := RingHom.mem_ker.mp hF
  simp only [map_sum, map_mul] at zero
  have hc : ∑ i, φ (c i) * (φ ∘ v) i ∈ maximalIdeal R ^ 2 := by
    simpa only [Function.comp_apply, zero] using (maximalIdeal R ^ 2).zero_mem
  rw [sq]
  apply Ideal.sum_mem
  intro i _
  have hi := TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq img dim (c := φ ∘ c) hc i
  apply Ideal.mul_mem_mul
  · exact (mem_maximalIdeal _).mpr fun h ↦ (mem_maximalIdeal _).mp hi (h.map φ)
  · rw [← gen]
    exact Ideal.subset_span ⟨i, rfl⟩

theorem series_dimension (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) K) = n := by
  induction n with
  | zero =>
    let e : K ≃+* MvPowerSeries (Fin 0) K :=
      RingEquiv.ofBijective C ⟨C_injective, C_surjective⟩
    rw [← ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_isField (Field.toIsField K)]
    simp
  | succ n ih =>
    let e : Fin (n + 1) ≃ Unit ⊕ Fin n := Fintype.equivOfCardEq (by simp [Nat.add_comm])
    rw [ringKrullDim_eq_of_ringEquiv (renameEquiv K e).toRingEquiv,
      ringKrullDim_eq_of_ringEquiv (sumAlgEquiv K K Unit (Fin n)).toRingEquiv]
    change ringKrullDim (PowerSeries (MvPowerSeries (Fin n) K)) = _
    rw [PowerSeries.ringKrullDim_of_isNoetherianRing, ih, Nat.cast_succ]

/-- A regular sequence presenting a completed surface in c+2 variables has length c. -/
theorem relation_count {c : ℕ} (dim : ringKrullDim R = 2)
    (φ : Ambient (Fin (c + 1)) K →ₐ[K] Hat R) (hs : Function.Surjective φ)
    (rs : List (Ambient (Fin (c + 1)) K))
    (reg : RingTheory.Sequence.IsRegular (Ambient (Fin (c + 1)) K) rs)
    (ker : RingHom.ker φ = Ideal.ofList rs) : rs.length = c := by
  have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs reg
  have eq : ringKrullDim (Ambient (Fin (c + 1)) K ⧸ RingHom.ker φ) = 2 := by
    refine (ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hs)).trans ?_
    exact (TauCeti.AdicCompletion.ringKrullDim_eq (I := maximalIdeal R) le_rfl).trans dim
  rw [← ker, eq, ringKrullDim_eq_of_ringEquiv
    (sumAlgEquiv K K Unit (Fin (c + 1))).toRingEquiv] at h
  change 2 + (rs.length : WithBot ENat) =
    ringKrullDim (PowerSeries (MvPowerSeries (Fin (c + 1)) K)) at h
  rw [PowerSeries.ringKrullDim_of_isNoetherianRing, series_dimension] at h
  have q : 2 + rs.length = c + 1 + 1 := by exact_mod_cast h
  omega

omit [IsNoetherianRing R] [IsLocalRing R] [Finite ι] in
theorem special_fiber (φ : Ambient ι K →ₐ[K] R) (hs : Function.Surjective φ) :
    ∀ F : MvPowerSeries ι K, φ (includeFiber F) ∈ Ideal.span {φ parameter} ↔
      F ∈ (RingHom.ker φ).map specialize := by
  intro F
  have onto : Function.Surjective (specialize : Ambient ι K →+* MvPowerSeries ι K) :=
    fun a ↦ ⟨includeFiber a, specialize_include a⟩
  rw [Ideal.mem_map_iff_of_surjective _ onto]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
    obtain ⟨a, rfl⟩ := hs b
    refine ⟨includeFiber F - parameter * a, RingHom.mem_ker.mpr ?_, ?_⟩
    · rw [map_sub, map_mul, hb, sub_self]
    · rw [map_sub, specialize_include, map_mul, specialize_parameter, zero_mul, sub_zero]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (expand a)
    have e := congrArg φ hb
    rw [map_sub, map_mul, RingHom.mem_ker.mp ha, zero_sub] at e
    exact Ideal.mem_span_singleton.mpr ⟨-φ b, by rw [mul_neg, ← e, neg_neg]⟩

private theorem generators {A : Type*} [CommRing A] (J : Ideal A) (fg : J.FG)
    {n : ℕ} (bound : J.spanFinrank ≤ n) :
    ∃ z : Fin n → A, Ideal.span (Set.range z) = J := by
  classical
  obtain ⟨s, card, span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank fg
  obtain ⟨e⟩ : Nonempty (s ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [card] using bound)
  let z := Function.extend e (fun i : s ↦ i.val) (fun _ ↦ (0 : A))
  refine ⟨z, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [show z (e a) = a.val from e.injective.extend_apply _ _ a, ← span]
      exact Submodule.subset_span a.property
    · rw [show z i = 0 from Function.extend_apply' _ _ _ hi]
      exact J.zero_mem
  · rw [← span]
    apply Submodule.span_le.mpr
    intro a ha
    exact Ideal.subset_span ⟨e ⟨a, ha⟩, e.injective.extend_apply _ _ _⟩

variable {p : ℕ} [CharP K p] (hp : p.Prime) (D : Derivation K R R) {t : R}

/-- Choose the remaining generators in the fiber and lift them through Taylor. -/
theorem choose_variables {n : ℕ} (ht : t ∈ maximalIdeal R) (hit : D t = 1)
    (dim : (maximalIdeal R).spanFinrank = n + 1) :
    ∃ x y : Fin n → R, (∀ i, Ideal.Quotient.mkₐ K (Ideal.span {t ^ p}) (y i) =
      split D hp hit (Ideal.Quotient.mkₐ K (Ideal.span {t}) (x i))) ∧
      Ideal.span (Set.range (Sum.elim (fun _ : Unit ↦ t) y)) = maximalIdeal R := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  have fg := (maximalIdeal R).fg_of_isNoetherianRing
  have le := TauCeti.IsLocalRing.spanFinrank_map_maximalIdeal_quotient_add_one_le
    fg ht (nonzero_cotangent D hit)
  rw [dim] at le
  obtain ⟨z, hz⟩ := generators _ (fg.map q) (Nat.le_of_succ_le_succ le)
  choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (z i)
  choose y hy using fun i ↦ Ideal.Quotient.mk_surjective (split D hp hit (z i))
  refine ⟨x, y, fun i ↦ ?_, ?_⟩
  · change _ = split D hp hit (q (x i))
    rw [show q (x i) = z i from hx i]
    exact hy i
  have eq : q ∘ y = z := by
    funext i
    change Ideal.Quotient.factorₐ K (below hp t)
      (Ideal.Quotient.mk (Ideal.span {t ^ p}) (y i)) = z i
    rw [hy, reduce_split]
  have range : Set.range (Sum.elim (fun _ : Unit ↦ t) y) = Set.range y ∪ {t} := by
    ext a
    simp [Set.mem_range, eq_comm]
  rw [range, Ideal.span_union]
  have e := congrArg (Ideal.comap q) hz
  rw [← eq, Set.range_comp, ← Ideal.map_span, Ideal.comap_map_of_surjective q
    Ideal.Quotient.mk_surjective, Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)] at e
  exact e

omit [CharP K p] [IsNoetherianRing R] in
/-- Specializing generators of a minimal presentation gives generators of
order at least two in the fiber, with the same indexing set. -/
theorem fiber_relations (φ : Ambient ι K →ₐ[K] R) (hs : Function.Surjective φ)
    (dim : (maximalIdeal R).spanFinrank = Nat.card (Unit ⊕ ι))
    (rs : List (Ambient ι K)) (ker : RingHom.ker φ = Ideal.ofList rs)
    {c : ℕ} (len : rs.length = c) :
    ∃ f : Fin c → MvPowerSeries ι K, (∀ i, f i ∈ maximalIdeal _ ^ 2) ∧
      ∀ F, φ (includeFiber F) ∈ Ideal.span {φ parameter} ↔ F ∈ Ideal.span (Set.range f) := by
  subst c
  have range : Set.range rs.get = {r | r ∈ rs} := by
    ext r
    exact List.mem_iff_get.symm
  have eq : (RingHom.ker φ).map specialize = Ideal.span (Set.range (specialize ∘ rs.get)) := by
    rw [ker, Ideal.ofList, Ideal.map_span, Set.range_comp, range]
  refine ⟨specialize ∘ rs.get, fun i ↦ ?_, fun F ↦ by rw [special_fiber φ hs, eq]⟩
  have h := Ideal.map_mono (f := specialize) (kernel_order φ hs dim)
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective (specialize (ι := ι) (K := K))
    (fun a ↦ ⟨includeFiber a, specialize_include a⟩), eq] at h
  exact h (Ideal.subset_span ⟨i, rfl⟩)

omit [CharP K p] in
theorem regular_parameter [IsDomain R] (hit : D t = 1) (a : Hat R)
    (h : algebraMap R (Hat R) t * a = 0) : a = 0 := by
  have nz : t ≠ 0 := by
    intro he
    rw [he, map_zero] at hit
    exact zero_ne_one hit
  apply Module.Flat.isSMulRegular_of_isRegular (M := Hat R) (IsRegular.of_ne_zero nz)
  change t • a = t • (0 : Hat R)
  rw [smul_zero, Algebra.smul_def, h]

/-- The complete intersection input is expressed on minimal power series
presentations. The length of the sequence is a conclusion. -/
def CompleteIntersection (K R : Type*) [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]
    (c : ℕ) : Prop :=
  ∀ φ : Ambient (Fin (c + 1)) K →ₐ[K] Hat R, Function.Surjective φ →
    ∃ rs : List (Ambient (Fin (c + 1)) K),
      RingTheory.Sequence.IsRegular (Ambient (Fin (c + 1)) K) rs ∧ RingHom.ker φ = Ideal.ofList rs

include hp in
/-- Keep the chosen generators in R for descent from the completion. -/
theorem local_equations_with_variables [IsDomain R] {c : ℕ}
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (ht : t ∈ maximalIdeal R) (hit : D t = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c) :
    ∃ (y : Fin (c + 1) → R) (φ : Ambient (Fin (c + 1)) K →ₐ[K] Hat R)
      (f : Fin c → MvPowerSeries (Fin (c + 1)) K) (h : Fin c → Ambient (Fin (c + 1)) K),
      Function.Surjective φ ∧ φ parameter = algebraMap R (Hat R) t ∧
      (∀ i, φ (X (.inr i)) = algebraMap R (Hat R) (y i)) ∧
      (∀ i, f i ∈ maximalIdeal _ ^ 2) ∧
      RingHom.ker φ = Ideal.span
        (Set.range (fun i ↦ includeFiber (f i) + parameter ^ p * h i)) := by
  obtain ⟨x, y, lifts, gen⟩ := choose_variables hp D ht hit emb
  obtain ⟨φ, hs, vars⟩ := presentation res _ gen
  have param : φ parameter = algebraMap R (Hat R) t := vars (.inl ())
  obtain ⟨rs, reg, ker⟩ := ci φ hs
  have len := relation_count dim φ hs rs reg ker
  have rank : (maximalIdeal (Hat R)).spanFinrank = Nat.card (Unit ⊕ Fin (c + 1)) := by
    rw [AdicCompletion.spanFinrank_maximalIdeal_eq, emb]
    simp [Nat.card_eq_fintype_card]
    omega
  obtain ⟨f, order, fiber⟩ := fiber_relations φ hs rank rs ker len
  have mem (i : Unit ⊕ Fin (c + 1)) : (X i : Ambient (Fin (c + 1)) K) ∈ maximalIdeal _ := by
    rw [maximalIdeal_eq_span_range_X]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨h, eq⟩ := completedEquations D (maximalIdeal R) hp hit φ hs parameter
    (mem (.inl ())) param (by rw [param]; exact regular_parameter D hit)
    includeFiber (fun i ↦ by rw [includeFiber_X]; exact mem _)
    (fun a ↦ ⟨_, expand a⟩) x y lifts (fun i ↦ by rw [includeFiber_X]; exact vars (.inr i))
    f fiber
  exact ⟨y, φ, f, h, hs, param, fun i ↦ vars (.inr i), order, eq⟩

include hp in
/-- The local equations in Theorem 8.3, with c relations in c+2 variables. -/
theorem local_equations [IsDomain R] {c : ℕ}
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (ht : t ∈ maximalIdeal R) (hit : D t = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c) :
    ∃ (φ : Ambient (Fin (c + 1)) K →ₐ[K] Hat R)
      (f : Fin c → MvPowerSeries (Fin (c + 1)) K) (h : Fin c → Ambient (Fin (c + 1)) K),
      Function.Surjective φ ∧ φ parameter = algebraMap R (Hat R) t ∧
      (∀ i, f i ∈ maximalIdeal _ ^ 2) ∧
      RingHom.ker φ = Ideal.span
        (Set.range (fun i ↦ includeFiber (f i) + parameter ^ p * h i)) := by
  obtain ⟨_, φ, f, h, hs, param, _, order, eq⟩ :=
    local_equations_with_variables hp D res ht hit dim emb ci
  exact ⟨φ, f, h, hs, param, order, eq⟩

end Surfaces.Geonormal.Taylor
