/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SuppliedRuling
public import Surfaces.Eff.NormalInputs
public import Surfaces.Eff.HorizontalSquare
import Surfaces.Eff.SteinProof
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import all Surfaces.Geonormal.ExceptionalDeterminant

/-! # Rational resolutions and the last contraction to a positive surface -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {Z : Scheme.{u}}

/-- A nonempty principal open in the affine plane bounds the length of
contraction sequences on any smooth rational model. -/
theorem shortOfRational (rat : RationalSurface k A.X) : ∃ n, ShortChains n A := by
  let Y := Spec (.of (MvPolynomial (Fin 2) k))
  obtain ⟨f, -⟩ := rat
  obtain ⟨x, hx⟩ := f.dense_target.nonempty
  have aff : IsAffineOpen (⊤ : Y.Opens) := isAffineOpen_top _
  obtain ⟨a, le, mem⟩ := aff.exists_basicOpen_le (V := f.target) ⟨x, hx⟩ (by trivial)
  let U := Y.basicOpen a
  have : Nonempty U := ⟨⟨x, mem⟩⟩
  have : IsAffine U := aff.basicOpen a
  let e := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k))).symm.commRingCatIsoToRingEquiv
  have : UniqueFactorizationMonoid Γ(Y, ⊤) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have := aff.isLocalization_basicOpen a
  have : UniqueFactorizationMonoid Γ(Y, U) :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers a) _
  have : UniqueFactorizationMonoid Γ(U, ⊤) :=
    U.topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid
      inferInstance
  exact shortChains_of_ground_chart A (U := U) (Y.homOfLE le ≫ f.iso.inv ≫ f.source.ι)

theorem rationalModification [Z.Over (Spec (.of k))] {μ : A.X ⟶ Z} [IsModification μ]
    (base : μ ≫ Z ↘ Spec (.of k) = A.X ↘ Spec (.of k)) :
    RationalSurface k A.X ↔ RationalSurface k Z := by
  have e : Scheme.BirationalOver (A.X ↘ Spec (.of k)) (Z ↘ Spec (.of k)) := by
    obtain ⟨f, hf⟩ := IsModification.birationalOver μ
    refine ⟨f, ?_⟩
    simp only [Scheme.PartialIso.IsOver, Category.comp_id] at hf
    rw [Scheme.PartialIso.IsOver, ← base, ← Category.assoc, ← Category.assoc, hf]
  exact ⟨fun h ↦ e.symm.trans h, fun h ↦ e.trans h⟩

/-- The only numerical consequence of rational surface classification used here. -/
def PlaneSquare (k : Type u) [Field k] : Prop :=
  ∀ B : Model k, RationalSurface k B.X → PositiveEnd B →
    B.regular.pairing B.K B.K = 9

variable [IsAlgClosed k]

/-- Adjunction gives the contact bound on a blowup of a positive endpoint.
Equality produces a square-zero prime of negative canonical degree. -/
theorem planeContact (s : Model.Step A B) (endpt : PositiveEnd B)
    (nine : B.regular.pairing B.K B.K = 9) (i : CodimensionOnePoint B.X)
    (hit : -row B.regular i B.K ≤ 3 * Configuration.contact s i) :
    A.regular.entry (s.data.strict i) (s.data.strict i) = 0 ∧
      row A.regular (s.data.strict i) A.K < 0 := by
  have rank := endpt.rank B.K (primeDiv i) (primeDiv i)
  rw [nine, B.regular.pairing_comm B.K] at rank
  change 9 * row B.regular i (primeDiv i) = row B.regular i B.K * row B.regular i B.K at rank
  rw [row_prime] at rank
  have pos := endpt.anti i
  rw [map_neg] at pos
  have sq := Configuration.strictPair s (weightOne A _) i i
  have can := Configuration.strictCanonical s i
  have adj := A.serre.adjunction (s.data.strict i)
  rw [weightOne] at adj
  have low : 3 ≤ -row B.regular i B.K := by
    by_contra! h
    nlinarith [endpt.2.1 i]
  have le : B.regular.entry i i ≤ Configuration.contact s i * Configuration.contact s i := by
    nlinarith [mul_self_le_mul_self pos.le hit]
  have eq : -row B.regular i B.K = 3 * Configuration.contact s i := by
    by_contra ne
    have m : 2 ≤ Configuration.contact s i := by omega
    have e := mul_nonneg (sub_nonneg.mpr hit)
      (show 0 ≤ 3 * Configuration.contact s i - row B.regular i B.K - 3 by omega)
    nlinarith [Int.natCast_nonneg (curveGenus k (s.data.strict i))]
  constructor
  · nlinarith
  · omega

/-- On the blowup, the class −π*K − 3E has square zero and negative
canonical degree. If no strict transform gives the pencil, the class is
strictly positive on every prime, contradicting effectivity of a multiple. -/
theorem rulingAbovePlane (s : Model.Step A B) (endpt : PositiveEnd B)
    (nine : B.regular.pairing B.K B.K = 9)
    {H : SchemeWeilDivisor A.X} (t : NegativeTest A.regular A.K H) :
    Nonempty (NegativeRuling k A.X A.K) := by
  classical
  by_contra none
  let L := Transform.pull s B.K
  let E := Transform.exceptional s
  let T := -L - (3 : ℤ) • E
  have one := weightOne A s.data.e
  have ee : A.regular.pairing E E = -1 := Transform.square s one
  have el : A.regular.pairing E L = 0 := Transform.orthogonal s B.K
  have ll : A.regular.pairing L L = 9 := (Transform.pair s B.K B.K).trans nine
  have lk : A.regular.pairing L A.K = 9 := (Transform.canonical s B.K).trans nine
  have ek : A.regular.pairing E A.K = -1 := Transform.exceptionalCanonical s one
  have sq : A.regular.pairing T T = 0 := by
    simp only [T, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
      map_zsmul, LinearMap.smul_apply, smul_eq_mul, ll, ee, el, A.regular.pairing_comm L E]
    norm_num
  have neg : A.regular.pairing A.K T < 0 := by
    rw [A.regular.pairing_comm]
    simp only [T, map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
      map_zsmul, LinearMap.smul_apply, smul_eq_mul, lk, ek]
    norm_num
  have pos (j) : 0 < row A.regular j T := by
    rw [show T = -L - (3 : ℤ) • E from rfl, map_sub, map_neg, map_zsmul, smul_eq_mul]
    rcases s.data.cover j with rfl | ⟨i, rfl⟩
    · change 0 < -A.regular.pairing E L - 3 * A.regular.pairing E E
      omega
    have dl : row A.regular (s.data.strict i) L = row B.regular i B.K := by
      rw [row, s.data.projection _ (Transform.line s B.K), s.data.keep]
    have de : row A.regular (s.data.strict i) E = Configuration.contact s i := by
      rw [row, A.regular.pairing_comm]
      exact row_prime _ _ _
    rw [dl, de, sub_pos]
    by_contra! hit
    obtain ⟨a, b⟩ := planeContact s endpt nine i hit
    exact none (square_zero_ruling (steinCurve k) t A.serre a b)
  obtain ⟨n, D, hn, eff, rep⟩ := t.isotropic_effective A.serre (fun j ↦ (pos j).le) sq neg
  have ne : D ≠ 0 := by
    intro z
    have h := A.regular.pairing_congr rep A.K
    rw [z, map_zero, LinearMap.zero_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul,
      A.regular.pairing_comm T] at h
    exact (mul_neg_of_pos_of_neg hn neg).ne h.symm
  have strict := pair_pos A.regular eff ne pos
  rw [A.regular.pairing_congr rep, map_zsmul, LinearMap.smul_apply, smul_eq_mul, sq,
    mul_zero] at strict
  exact lt_irrefl _ strict

/-- Contract negative canonical curves until a pencil appears. At a
positive endpoint the preceding blowup supplies the pencil instead. -/
theorem positiveOrRuled (theory : ResolutionTheory k)
    (plane : PlaneSquare k) (n : ℕ) (bound : ShortChains n A)
    (rat : RationalSurface k A.X) (can : CanonicalModel A)
    {H : SchemeWeilDivisor A.X} (t : NegativeTest A.regular A.K H) :
    PositiveEnd A ∨ Nonempty (NegativeRuling k A.X A.K) := by
  induction n generalizing A with
  | zero => simp [ShortChains] at bound
  | succ n ih =>
    rw [ShortChains] at bound
    rcases t.alternative A.serre with pos | ⟨i, le, neg⟩
    · exact .inl ⟨can, pos, H, t⟩
    right
    rcases le.lt_or_eq with self | sq
    · obtain ⟨B, s, canB, gen, -⟩ := contraction_step theory.canonical
        (WeilRestriction.cartier theory.restrict) can self neg
      have := s.modification
      have := s.over
      have ratB := (rationalModification (A := A) (μ := s.f) (by rw [HomIsOver.comp_over])).mp rat
      rcases ih (bound B s) ratB canB (push_test s t) with pt | ruled
      · exact rulingAbovePlane s pt (plane B ratB pt) t
      · obtain ⟨r⟩ := ruled
        exact ruling_lift s r gen
    exact square_zero_ruling (steinCurve k) t A.serre sq neg

theorem rulingOfRationalResolution (theory : ResolutionTheory k)
    (plane : PlaneSquare k) (rat : RationalSurface k A.X) (can : CanonicalModel A)
    {H : SchemeWeilDivisor A.X} (t : NegativeTest A.regular A.K H)
    {i : CodimensionOnePoint A.X} (neg : A.regular.entry i i < 0) :
    Nonempty (NegativeRuling k A.X A.K) := by
  obtain ⟨n, bound⟩ := shortOfRational rat
  exact (positiveOrRuled theory plane n bound rat can t).resolve_left
    fun pt ↦ (pt.2.1 i).not_ge neg.le

end Surfaces.Geonormal.PointSequence
