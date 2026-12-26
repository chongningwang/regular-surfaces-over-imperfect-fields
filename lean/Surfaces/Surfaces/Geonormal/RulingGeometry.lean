/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.Ruling
public import Surfaces.Eff.Intersection
public import Surfaces.Eff.NegativeRuling

/-! # From divisors on a ruled surface to the numerical exclusion in Proposition 7.5

We use the Weil divisor pairing of a regular surface. The construction of the contraction
and its total transforms, the lattice presentation and the cover remain geometric inputs.
-/

public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix

open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Starting from a reduced fibre, append the multiplicity of each new exceptional
component at the front. A centre lies on one component or two distinct components. -/
inductive Crossings : List ℕ → Prop
  | start : Crossings [1]
  | single {xs x} : Crossings xs → x ∈ xs → Crossings (x :: xs)
  | double {xs x y} : Crossings xs → [x, y].Sublist xs → Crossings ((x + y) :: xs)

private theorem Crossings.short {xs : List ℕ} (c : Crossings xs) :
    xs.length ≤ 3 → xs = [1] ∨ xs = [1, 1] ∨ xs = [1, 1, 1] ∨ xs = [2, 1, 1] := by
  induction c with
  | start => exact fun _ ↦ .inl rfl
  | single prev hx ih =>
    intro l
    simp only [List.length_cons] at l
    rcases ih (by omega) with rfl | rfl | rfl | rfl <;> simp_all
  | double prev sub ih =>
    intro l
    simp only [List.length_cons] at l
    have lb := sub.length_le
    simp only [List.length_cons, List.length_nil] at lb
    have eq := sub.eq_of_length (by simp; omega)
    rcases ih (by omega) with rfl | rfl | rfl | rfl <;> simp_all

theorem Crossings.centres {xs : List ℕ} {m : ℕ} (c : Crossings (m :: xs))
    (hm : 2 ≤ m) : min m 4 ≤ xs.length := by
  by_cases h : (m :: xs).length ≤ 3
  · have := c.short h
    simp only [List.cons.injEq] at this
    rcases this with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
  simp only [List.length_cons] at h
  by_cases l : xs.length = 3
  · cases c with
    | start => simp at l
    | single prev hx =>
      rcases prev.short l.le with rfl | rfl | rfl | rfl <;> simp_all; omega
    | double prev sub =>
      have t := List.mem_sublists.mpr sub
      rcases prev.short l.le with rfl | rfl | rfl | rfl <;> simp_all [List.sublists]; omega
  omega

/-- The fibre cycle, the unique surviving component and the total transforms in order. -/
structure FibreCycles (X : Scheme.{u}) where
  cycle : SchemeWeilDivisor X
  G : CodimensionOnePoint X
  transforms : List (SchemeWeilDivisor X)

variable {s : RegularSurface k X} {K H : SchemeWeilDivisor X} {a : ℕ}

def degree (s : RegularSurface k X) (H L : SchemeWeilDivisor X) : ℕ :=
  (s.pairing L H).toNat

def FibreCycles.extract (s : RegularSurface k X) (H : SchemeWeilDivisor X)
    (f : FibreCycles X) : Fibre :=
  ⟨(f.cycle f.G).toNat, f.transforms.map (degree s H)⟩

/-- The surviving component is the last exceptional curve. The other components
are H-orthogonal with nonnegative canonical degree. -/
structure FibreGeometry (s : RegularSurface k X) (K H : SchemeWeilDivisor X)
    (f : FibreCycles X) : Prop where
  effective : ∀ i, 0 ≤ f.cycle i
  last : row s f.G K = -1
  contracted : ∀ i ∈ f.cycle.support, i ≠ f.G → row s i H = 0 ∧ 0 ≤ row s i K
  history : ∃ xs, Crossings ((f.cycle f.G).toNat :: xs) ∧ xs.length = f.transforms.length
  exceptional : ∀ L ∈ f.transforms, (∀ i, 0 ≤ L i ∧ L i ≤ f.cycle i) ∧ s.pairing L K = -1
  proximity : f.transforms.Pairwise (fun L R ↦ ∀ i, R i ≤ L i)
  original : ∀ L R ls, f.transforms = L :: R :: ls → ∀ i, L i + R i ≤ f.cycle i

namespace FibreGeometry
variable {f : FibreCycles X} (g : FibreGeometry s K H f)
include g

private theorem supported {L : SchemeWeilDivisor X} (eff : ∀ i, 0 ≤ L i ∧ L i ≤ f.cycle i) :
    s.pairing L H = L f.G * row s f.G H ∧ L f.G * (-1) ≤ s.pairing L K := by
  classical
  have supp (i) (hi : i ∈ L.support) : i ∈ f.cycle.support := by
    have := Finsupp.mem_support_iff.mp hi
    have := eff i
    exact Finsupp.mem_support_iff.mpr (by omega)
  rw [expand_left, expand_left s L K]
  constructor
  · apply Finset.sum_eq_single
    · intro i hi ne
      rw [(g.contracted i (supp i hi) ne).1, mul_zero]
    · intro h
      rw [Finsupp.notMem_support_iff.mp h, zero_mul]
  · rw [← g.last]
    by_cases h : f.G ∈ L.support
    · rw [← Finset.add_sum_erase _ _ h]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ mul_nonneg (eff i).1
        (g.contracted i (supp i (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1).2)
    · rw [Finsupp.notMem_support_iff.mp h, zero_mul]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (eff i).1
        (g.contracted i (supp i hi) (by rintro rfl; contradiction)).2

theorem valid (general : s.pairing f.cycle H = a) (canonical : s.pairing f.cycle K = -2)
    (ha : 0 < a) (nef : ∀ i, 0 ≤ row s i H) : (f.extract s H).Valid a := by
  obtain ⟨tot, neg⟩ := g.supported (L := f.cycle) fun i ↦ ⟨g.effective i, le_rfl⟩
  rw [general] at tot
  rw [canonical] at neg
  have hm : 2 ≤ (f.cycle f.G).toNat := by omega
  have pos : 0 < row s f.G H := by
    have := nef f.G
    by_contra! hn
    rw [show row s f.G H = 0 by omega, mul_zero] at tot
    omega
  have eq : a = (f.cycle f.G).toNat * (row s f.G H).toNat := by
    rw [← Int.toNat_mul (by omega) pos.le, ← tot, Int.toNat_natCast]
  refine ⟨hm, ⟨_, eq⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨xs, c, len⟩ := g.history
    simpa only [FibreCycles.extract, List.length_map, ← len] using c.centres hm
  · intro c hc
    obtain ⟨L, hl, rfl⟩ := List.mem_map.mp hc
    obtain ⟨eff, kl⟩ := g.exceptional L hl
    obtain ⟨lh, lk⟩ := g.supported eff
    have rem := (g.supported (L := f.cycle - L) (fun i ↦ by
      rw [Finsupp.sub_apply]
      have := eff i
      omega)).2
    rw [Finsupp.sub_apply, map_sub, LinearMap.sub_apply, kl, canonical] at rem
    rw [kl] at lk
    have low := mul_pos (by omega : 0 < L f.G) pos
    have high := mul_lt_mul_of_pos_right (by omega : L f.G < f.cycle f.G) pos
    change 0 < (s.pairing L H).toNat ∧ (s.pairing L H).toNat < a ∧
      a / (f.cycle f.G).toNat ∣ (s.pairing L H).toNat
    refine ⟨by omega, by omega, ?_⟩
    rw [eq, Nat.mul_div_cancel_left _ (by omega), lh, Int.toNat_mul (by omega) pos.le]
    exact dvd_mul_left _ _
  · apply List.pairwise_map.mpr
    refine g.proximity.imp ?_
    intro L R le
    have h := pair_nonneg s (A := L - R) (fun i ↦ sub_nonneg.mpr (le i)) nef
    rw [map_sub, LinearMap.sub_apply] at h
    unfold degree
    omega
  · intro x y ls eqs
    change f.transforms.map (degree s H) = _ at eqs
    obtain ⟨L, R, rest, h, rfl, rfl, rfl⟩ : ∃ L R rest, f.transforms = L :: R :: rest ∧
        degree s H L = x ∧ degree s H R = y ∧ rest.map (degree s H) = ls := by
      cases hf : f.transforms with
      | nil => simp [hf] at eqs
      | cons L r =>
        cases r with
        | nil => simp [hf] at eqs
        | cons R rest => exact ⟨L, R, rest, rfl, by simpa [hf] using eqs⟩
    have b := pair_nonneg s (A := f.cycle - (L + R))
      (fun i ↦ sub_nonneg.mpr (g.original L R rest h i)) nef
    rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, general] at b
    have l := pair_nonneg s (A := L)
      (fun i ↦ ((g.exceptional L (by simp [h])).1 i).1) nef
    have r := pair_nonneg s (A := R)
      (fun i ↦ ((g.exceptional R (by simp [h])).1 i).1) nef
    unfold degree
    omega

end FibreGeometry

/-- Data on a ruled surface before imposing the intersection conditions. -/
structure RuledModel (s : RegularSurface k X) where
  K : SchemeWeilDivisor X
  ruling : NegativeRuling k X K
  H : SchemeWeilDivisor X
  A : SchemeWeilDivisor X
  F : SchemeWeilDivisor X
  fibres : List (FibreCycles X)
  p : ℕ
  e : ℕ

namespace RuledModel

variable (R : RuledModel s)

@[expose] def data : RulingData where
  p := R.p
  e := R.e
  a := degree s R.H R.F
  b := (-s.pairing R.A R.A).toNat
  h := degree s R.H R.H
  M := (-s.pairing R.K R.H).toNat
  fibres := R.fibres.map (FibreCycles.extract s R.H)

@[expose] def centres := R.fibres.flatMap FibreCycles.transforms

def correction : SchemeWeilDivisor X :=
  (R.centres.map fun L ↦ s.pairing L R.H • L).sum

/-- A fibre represented by the pullback of a degree-one class on the base. -/
@[expose] def IsFibre (D : SchemeWeilDivisor X) : Prop :=
  ∃ L : LineBundleClass R.ruling.B, s.line D = pullback R.ruling.g L ∧ eulerDegree k L = 1

theorem fibrePair {D : SchemeWeilDivisor X} (hd : R.IsFibre D) (E : SchemeWeilDivisor X) :
    s.pairing D E = fiberDegree R.ruling.g E := by
  obtain ⟨L, rep, deg⟩ := hd
  rw [s.pairing_comm, fiber_pairing s R.ruling.base rep, deg, mul_one]

/-- Intersection data of the section, a fibre and the total transforms.
After adding back the exceptional part, H descends to the span of A and F. -/
structure Presentation : Prop where
  nef : ∀ i, 0 ≤ row s i R.H
  big : 0 < s.pairing R.H R.H
  anticanonical : 0 < -s.pairing R.K R.H
  horizontal : 0 < s.pairing R.F R.H
  negative : s.pairing R.A R.A < 0
  orthogonal : s.pairing R.A R.H = 0
  duality : s.SerreTheory R.K
  fibre : R.IsFibre R.F
  sectionDegree : fiberDegree R.ruling.g R.A = 1
  fibreVertical : fiberDegree R.ruling.g R.F = 0
  adjunction : s.pairing R.A R.K + s.pairing R.A R.A = -2
  cycles : ∀ f ∈ R.fibres, R.IsFibre f.cycle
  localData : ∀ f ∈ R.fibres, FibreGeometry s R.K R.H f
  vertical : ∀ L ∈ R.centres, s.pairing L R.F = 0 ∧ s.pairing L R.A = 0
  distinct : R.centres.Nodup
  square : ∀ L ∈ R.centres, s.pairing L L = -1
  disjoint : ∀ L ∈ R.centres, ∀ J ∈ R.centres, L ≠ J → s.pairing L J = 0
  expansion : ∃ (x y : ℤ) (z : SchemeWeilDivisor X → ℤ), ∀ D,
    s.pairing R.H D = s.pairing (x • R.A + y • R.F) D +
      (R.centres.map fun L ↦ z L * s.pairing L D).sum

theorem coefficients : R.data.coeffs = R.centres.map (degree s R.H) := by
  simp only [data, RulingData.coeffs, centres, List.flatMap_map, List.map_flatMap,
    FibreCycles.extract]

variable {R} (P : R.Presentation)
include P

omit P in
private theorem correctionPair (D : SchemeWeilDivisor X) :
    s.pairing R.correction D =
      (R.centres.map fun L ↦ s.pairing L R.H * s.pairing L D).sum := by
  unfold correction
  induction R.centres with
  | nil => simp
  | cons L ls ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, ih]

/-- Orthogonality identifies every exceptional coefficient in the expansion of H. -/
theorem descent : ∃ x y : ℤ, ∀ D, s.pairing (R.H + R.correction) D =
    s.pairing (x • R.A + y • R.F) D := by
  classical
  obtain ⟨x, y, z, exp⟩ := P.expansion
  have coeff (L) (hl : L ∈ R.centres) : z L = -s.pairing L R.H := by
    have e := exp L
    obtain ⟨hf, ha⟩ := P.vertical L hl
    rw [s.pairing_comm R.H, s.pairing_comm _ L, map_add, map_smul, map_smul,
      ha, hf, smul_zero, smul_zero, add_zero, zero_add, ← List.sum_toFinset _ P.distinct,
      Finset.sum_eq_single L] at e
    · rw [P.square L hl, mul_neg, mul_one] at e
      omega
    · intro J hj ne
      rw [P.disjoint J (List.mem_toFinset.mp hj) L hl ne, mul_zero]
    · exact fun h ↦ (h (List.mem_toFinset.mpr hl)).elim
  refine ⟨x, y, fun D ↦ ?_⟩
  have cancel : R.centres.map (fun L ↦ z L * s.pairing L D) =
      (R.centres.map fun L ↦ s.pairing L R.H * s.pairing L D).map Neg.neg := by
    rw [List.map_map]
    exact List.map_congr_left fun L hl ↦ by rw [coeff L hl, neg_mul]; rfl
  have negSum (xs : List ℤ) : (xs.map Neg.neg).sum = -xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]
  rw [map_add, LinearMap.add_apply, exp, correctionPair, cancel, negSum,
    add_assoc, neg_add_cancel, add_zero]

private theorem moments :
    s.pairing R.correction R.H = (squares R.data.coeffs : ℤ) ∧
    s.pairing R.correction R.K = -(R.data.coeffs.sum : ℤ) ∧
    s.pairing R.correction R.F = 0 ∧ s.pairing R.correction R.A = 0 := by
  have good : ∀ L ∈ R.centres, 0 ≤ s.pairing L R.H ∧ s.pairing L R.K = -1 ∧
      s.pairing L R.F = 0 ∧ s.pairing L R.A = 0 := by
    intro L hl
    have vert := P.vertical L hl
    obtain ⟨f, hf, hL⟩ := List.mem_flatMap.mp hl
    obtain ⟨eff, can⟩ := (P.localData f hf).exceptional L hL
    exact ⟨pair_nonneg s (fun i ↦ (eff i).1) P.nef, can, vert⟩
  simp only [correctionPair, coefficients, squares]
  revert good
  induction R.centres with
  | nil => simp
  | cons L ls ih =>
    intro good
    obtain ⟨⟨pos, can, vf, va⟩, tail⟩ := List.forall_mem_cons.mp good
    obtain ⟨h, k', f, a'⟩ := ih tail
    simp only [List.map_cons, List.sum_cons, h, k', f, a', degree, Nat.cast_add,
      Nat.cast_mul, Int.toNat_of_nonneg pos, can, vf, va, mul_zero, add_zero, mul_neg,
      mul_one, neg_add, pow_two, and_self]

/-- The blowup identities follow by evaluating the descended class on F, A, H and K. -/
theorem intersections :
    R.data.h + squares R.data.coeffs = R.data.a ^ 2 * R.data.b ∧
    R.data.M + R.data.coeffs.sum = R.data.a * (R.data.b + 2) := by
  obtain ⟨x, y, desc⟩ := descent P
  obtain ⟨h, can, f, a'⟩ := moments P
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at desc
  have sectionDeg := (R.fibrePair P.fibre R.A).trans P.sectionDegree
  have fibreSq := (R.fibrePair P.fibre R.F).trans P.fibreVertical
  have genus := (R.fibrePair P.fibre R.K).trans (R.ruling.degree P.duality)
  have fx := desc R.F
  rw [f, s.pairing_comm R.H, s.pairing_comm R.A, sectionDeg, fibreSq,
    mul_one, mul_zero, add_zero, add_zero] at fx
  have ay := desc R.A
  rw [a', s.pairing_comm R.H, P.orthogonal, sectionDeg, mul_one] at ay
  have hx := desc R.H
  rw [h, P.orthogonal, mul_zero, zero_add] at hx
  have ky := desc R.K
  rw [can, genus, s.pairing_comm R.H] at ky
  have ha : (R.data.a : ℤ) = x := (Int.toNat_of_nonneg P.horizontal.le).trans fx
  have hb : (R.data.b : ℤ) = -s.pairing R.A R.A :=
    Int.toNat_of_nonneg (neg_nonneg.mpr P.negative.le)
  have hh : (R.data.h : ℤ) = s.pairing R.H R.H := Int.toNat_of_nonneg P.big.le
  have yb : y = x * R.data.b := by rw [hb, mul_neg]; omega
  have adj := P.adjunction
  have mk : -s.pairing R.K R.H + R.data.coeffs.sum = x * ((R.data.b : ℤ) + 2) := by
    rw [yb] at ky
    rw [hb] at ky ⊢
    linear_combination -x * adj - ky
  constructor
  · apply Int.ofNat_inj.mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hh, ha, hx, fx, yb]
    ring
  · have mpos := P.anticanonical
    apply Int.ofNat_inj.mp
    have hm : (R.data.M : ℤ) = -s.pairing R.K R.H := Int.toNat_of_nonneg mpos.le
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hm, ha, mk]

omit P

/-- A presentation with fibre in position zero and exceptional curves elsewhere.
The change of basis is from a unimodular lattice. Its index comes from omitting
the surviving component in each fibre relation. -/
structure Lattice (R : RuledModel s) (n : ℕ) where
  V : Fin (n+1) → SchemeWeilDivisor X
  first : V 0 = R.F
  orth : ∀ i, i ≠ 0 → s.pairing (V i) R.H = 0
  span : ∃ (d : ℤ) (z : Fin (n+1) → ℤ), d ≠ 0 ∧
    ∀ D, s.pairing D (d • R.H) = s.pairing D (∑ i, z i • V i)
  U : Matrix (Fin (n+1)) (Fin (n+1)) ℤ
  T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ
  unimodular : U.det.natAbs = 1
  index : T.det.natAbs = (R.data.fibres.map Fibre.m).prod
  gram : Matrix.of (fun i j ↦ s.pairing (V i) (V j)) = Tᵀ * U * T
  exceptional : (Matrix.of (fun i j : Fin n ↦
    s.pairing (V i.succ) (V j.succ))).det.natAbs = 2 * R.p ^ R.e

private theorem prodSquares (fs : List Fibre) :
    (fs.map Fibre.m).prod ^ 2 = (fs.map fun f ↦ f.m ^ 2).prod := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [List.map_cons, List.prod_cons, mul_pow, ih]

/-- Evaluate the adjugate at the fibre coordinate to compute the orthogonal projection. -/
theorem determinant {n : ℕ} (L : R.Lattice n) (P : R.Presentation) :
    2 * R.data.p ^ R.data.e * R.data.a ^ 2 =
      R.data.h * (R.data.fibres.map fun f ↦ f.m ^ 2).prod := by
  classical
  let B := Matrix.of fun i j ↦ s.pairing (L.V i) (L.V j)
  let a := s.pairing R.F R.H
  obtain ⟨d, z, hd, span⟩ := L.span
  have eq : B *ᵥ z = Pi.single 0 (d * a) := by
    ext i
    have ev := span (L.V i)
    simp only [map_smul, smul_eq_mul, map_sum] at ev
    change (∑ j, s.pairing (L.V i) (L.V j) * z j) = _
    simp_rw [mul_comm _ (z _)]
    rw [← ev, Pi.single_apply]
    split
    · next hi => rw [hi, L.first]
    · next hi => rw [L.orth i hi, mul_zero]
  have hz : d * s.pairing R.H R.H = z 0 * a := by
    have ev := span R.H
    simp only [map_smul, smul_eq_mul, map_sum] at ev
    rw [ev, Finset.sum_eq_single 0]
    · rw [L.first, s.pairing_comm R.H]
    · intro i _ hi
      rw [s.pairing_comm R.H, L.orth i hi, mul_zero]
    · simp
  have adj := congrArg (fun v ↦ B.adjugate *ᵥ v) eq
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_single] at adj
  have c : B.det * z 0 = B.adjugate 0 0 * (d * a) := congrFun adj 0
  have ident : B.adjugate 0 0 * a ^ 2 = s.pairing R.H R.H * B.det := by
    apply mul_left_cancel₀ hd
    linear_combination -a * c - B.det * hz
  have det : B.det.natAbs = (R.data.fibres.map fun f ↦ f.m ^ 2).prod := by
    unfold B
    rw [L.gram, det_mul, det_mul, det_transpose, Int.natAbs_mul, Int.natAbs_mul,
      L.unimodular, mul_one, L.index, ← sq, prodSquares]
  have minor : (B.adjugate 0 0).natAbs = 2 * R.p ^ R.e := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, zero_add, pow_zero, one_mul, Fin.succAbove_zero]
    exact L.exceptional
  have ab (x : ℤ) (hx : 0 ≤ x) : x.natAbs = x.toNat := by omega
  have res := congrArg Int.natAbs ident
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, minor, det,
    ab _ P.big.le, ab a P.horizontal.le] at res
  exact res

/-- Numerical inputs from the rank-one setup and the slope inequality. -/
structure RankOne (R : RuledModel s) : Prop where
  prime : R.p.Prime
  large : 7 ≤ R.p
  hDvd : (2 * (R.p : ℤ)) ∣ s.pairing R.H R.H
  mDvd : ((R.p : ℤ) - 1) ∣ -s.pairing R.K R.H
  slope : (-s.pairing R.K R.H) * s.pairing R.F R.H ≤ 2 * s.pairing R.H R.H

theorem constraints {n : ℕ} (P : R.Presentation) (B : R.RankOne) (L : R.Lattice n) :
    RulingConstraints R.data := by
  have ha : (R.data.a : ℤ) = s.pairing R.F R.H := Int.toNat_of_nonneg P.horizontal.le
  have hh : (R.data.h : ℤ) = s.pairing R.H R.H := Int.toNat_of_nonneg P.big.le
  have hm : (R.data.M : ℤ) = -s.pairing R.K R.H := Int.toNat_of_nonneg P.anticanonical.le
  have pos := P.horizontal
  have apos : 0 < R.data.a := by omega
  obtain ⟨sq, can⟩ := intersections P
  refine ⟨B.prime, B.large, apos, ?_, ?_, ?_, ?_, ?_, ?_, sq, can, determinant L P⟩
  · intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    apply (P.localData c hc).valid _ _ apos P.nef
    · rw [R.fibrePair (P.cycles c hc), ha, R.fibrePair P.fibre]
    · exact (R.fibrePair (P.cycles c hc) _).trans (R.ruling.degree P.duality)
  · have := P.big
    omega
  · rw [← Int.ofNat_dvd, Nat.cast_mul, Nat.cast_ofNat, hh]
    exact B.hDvd
  · have := P.anticanonical
    omega
  · have hp : 1 ≤ R.data.p := le_trans (by decide : 1 ≤ 7) B.large
    rw [← Int.ofNat_dvd, Nat.cast_sub hp, Nat.cast_one, hm]
    exact B.mDvd
  · rw [← Int.ofNat_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hm, ha, hh]
    exact B.slope

end RuledModel

/-- Four columns of the exceptional matrix on the cover. The two lifts of u meet
the same other components with the same multiplicities. -/
structure SplitCurves (b p n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℤ
  determinant : ∃ r : ℕ, A.det.natAbs = p ^ r
  plus : Fin n
  minus : Fin n
  u : Fin n
  v : Fin n
  distinct : plus ≠ minus ∧ plus ≠ u ∧ plus ≠ v ∧ minus ≠ u ∧ minus ≠ v ∧ u ≠ v
  left : A.col plus = -(b : ℤ) • Pi.single plus 1 + Pi.single u 1
  right : A.col minus = -(b : ℤ) • Pi.single minus 1 + Pi.single v 1
  shared : A.col u - A.col v =
    (Pi.single plus 1 - Pi.single minus 1) - (2 : ℤ) • (Pi.single u 1 - Pi.single v 1)

/-- The anti-invariant vector has coordinate one at A₊. -/
theorem SplitCurves.vector {b p n : ℕ} (C : SplitCurves b p n) (hb : 0 < b) :
    ∃ (z w : Fin n → ℤ) (i : Fin n), z i = 1 ∧
      C.A *ᵥ z = ((2 * b - 1 : ℕ) : ℤ) • w := by
  classical
  let x : Fin n → ℤ := Pi.single C.plus 1 - Pi.single C.minus 1
  let y : Fin n → ℤ := Pi.single C.u 1 - Pi.single C.v 1
  refine ⟨x + (b : ℤ) • y, -y, C.plus, ?_, ?_⟩
  · obtain ⟨h, i, j, _⟩ := C.distinct
    simp [x, y, h, i, j]
  · have col (i : Fin n) : C.A *ᵥ Pi.single i 1 = C.A.col i := by
      rw [mulVec_single, MulOpposite.op_one, one_smul]
    rw [mulVec_add, mulVec_smul, Nat.cast_sub (by omega : 1 ≤ 2 * b),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    unfold x y
    rw [mulVec_sub, mulVec_sub, col, col, col, col, C.left, C.right, C.shared]
    module

namespace RuledModel

variable {R : RuledModel s}

/-- Only the long chain needs a geometric construction of a cover. Its branch and
resolution data must furnish the split curves and the determinant from Lemma 6.3. -/
def CoverGeometry (R : RuledModel s) : Prop :=
  R.data.a = 2 → ∀ c, R.fibres = [c] → c.cycle c.G = 2 →
    (∀ L ∈ c.transforms, s.pairing L R.H = 1) →
    4 ≤ c.transforms.length → Even c.transforms.length →
    ∃ n, Nonempty (SplitCurves R.data.b R.p n)

theorem coverInput (P : R.Presentation) (cover : R.CoverGeometry) : DoubleCoverInput R.data := by
  intro ha f hf m ones len even
  change R.fibres.map (FibreCycles.extract s R.H) = [f] at hf
  obtain ⟨c, hc, rfl⟩ := List.map_eq_singleton_iff.mp hf
  simp only [FibreCycles.extract, List.length_map] at m ones len even
  have one (L) (hl : L ∈ c.transforms) : s.pairing L R.H = 1 := by
    have t := ones _ (List.mem_map_of_mem hl)
    unfold degree at t
    omega
  obtain ⟨n, ⟨C⟩⟩ := cover ha c hc (by omega) one len even
  have hb : 0 < R.data.b := by
    change 0 < (-s.pairing R.A R.A).toNat
    have := P.negative
    omega
  obtain ⟨z, w, i, hi, hz⟩ := C.vector hb
  obtain ⟨r, det⟩ := C.determinant
  exact ⟨n, r, C.A, z, w, i, det, hi, hz⟩

/-- Conditional geometric form of Proposition 7.5 on a regular surface. -/
theorem excluded {n : ℕ} (P : R.Presentation) (B : R.RankOne) (L : R.Lattice n)
    (cases : Alternatives R.data) (cover : R.CoverGeometry) : False :=
  noRuling (constraints P B L) cases (coverInput P cover)

end RuledModel
end Surfaces.Geonormal
