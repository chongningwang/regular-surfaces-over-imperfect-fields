/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.ExceptionalCurves.Negativity
public import Surfaces.Red.Intersection.Contraction

/-! # From the strict transforms of a blowdown to the contraction formulas -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {Y Z : Scheme.{u}} [Y.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))] {h : RegularSurface k Y} {s : RegularSurface k Z} {f : Y ⟶ Z}

open RegularSurface

omit [Z.Over (Spec (.of k))] in
theorem RegularSurface.weight_positive (h : RegularSurface k Y) (i : CodimensionOnePoint Y) :
    0 < weight k i := by
  obtain ⟨H, _, _, pos⟩ := h.positive_section
  have ne : weight k i ≠ 0 := by
    intro e
    have dv := row_dvd h i H
    rw [e, zero_dvd_iff] at dv
    exact (pos i).ne' dv
  exact lt_of_le_of_ne (Int.natCast_nonneg _) ne.symm

/-- Geometry of a single contraction. Away from the exceptional prime every
curve is the strict transform of a unique curve on the target. -/
structure Blowdown (h : RegularSurface k Y) (s : RegularSurface k Z) (f : Y ⟶ Z) where
  e : CodimensionOnePoint Y
  first : (prime e).IsExceptionalCurveOfFirstKind
  contracted : Contracted f e
  strict : CodimensionOnePoint Z ↪ CodimensionOnePoint Y
  separate : ∀ t, strict t ≠ e
  cover : ∀ i, i = e ∨ ∃ t, strict t = i
  image : ∀ t, PrimeImage k f (strict t) (Finsupp.single t 1)
  total : ∀ t, ∃ a : ℤ, h.line (Finsupp.single (strict t) 1 + Finsupp.single e a) =
    pullback f (s.line (Finsupp.single t 1))

namespace Blowdown

variable (B : Blowdown h s f)

@[expose] def push : SchemeWeilDivisor Y →ₗ[ℤ] SchemeWeilDivisor Z :=
  Finsupp.lcomapDomain B.strict B.strict.injective

theorem erase (n : ℤ) : B.push (Finsupp.single B.e n) = 0 := by
  ext t
  change Finsupp.single B.e n (B.strict t) = 0
  exact Finsupp.single_eq_of_ne (B.separate t)

theorem keep (t) (n : ℤ) :
    B.push (Finsupp.single (B.strict t) n) = Finsupp.single t n :=
  Finsupp.comapDomain_single _ _ _ _

theorem images (i) : PrimeImage k f i (B.push (Finsupp.single i 1)) := by
  rcases B.cover i with rfl | ⟨t, rfl⟩
  · rw [B.erase]
    exact .contracted B.contracted
  rw [B.keep]
  exact B.image t

/-- Total transforms split the pushforward even for signed Weil divisors. -/
theorem lift (D : SchemeWeilDivisor Z) :
    ∃ L, h.line L = pullback f (s.line D) ∧ B.push L = D := by
  have gen (t : CodimensionOnePoint Z) :
      ∃ L, h.line L = pullback f (s.line (Finsupp.single t 1)) ∧
        B.push L = Finsupp.single t 1 := by
    obtain ⟨a, eq⟩ := B.total t
    exact ⟨_, eq, by rw [map_add, B.keep, B.erase, add_zero]⟩
  choose g rep left using gen
  let T := Finsupp.linearCombination ℤ g
  have section_eq : B.push.comp T = LinearMap.id := by
    ext t
    simp [T, left]
  let H : SchemeWeilDivisor Y →ₗ[ℤ] Additive (LineBundleClass Y) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun L ↦ Additive.ofMul (h.line L)
        map_zero' := by simp
        map_add' := fun _ _ ↦ congrArg Additive.ofMul (h.line_add _ _) }
  let S : SchemeWeilDivisor Z →ₗ[ℤ] Additive (LineBundleClass Y) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun D ↦ Additive.ofMul (pullback f (s.line D))
        map_zero' := by simp
        map_add' := fun a b ↦ by rw [s.line_add, pullback_mul]; rfl }
  have eq : H.comp T = S := by
    ext t
    change h.line (T (Finsupp.single t 1)) = pullback f (s.line (Finsupp.single t 1))
    simp only [T, Finsupp.linearCombination_single, one_smul, rep]
  exact ⟨T D, Additive.ofMul.injective (DFunLike.congr_fun eq D),
    DFunLike.congr_fun section_eq D⟩

theorem projection (D : SchemeWeilDivisor Z) {L : SchemeWeilDivisor Y}
    (rep : h.line L = pullback f (s.line D)) (E : SchemeWeilDivisor Y) :
    h.pairing E L = s.pairing (B.push E) D :=
  birational_projection B.push B.images rep E

theorem discrepancy {K L : SchemeWeilDivisor Y} (serre : h.SerreTheory K)
    (ortho : row h B.e L = 0) {a : ℤ}
    (eq : h.line K = h.line (L + Finsupp.single B.e a)) : a = 1 := by
  let _ := curveOver k B.e
  have genus : curveGenus k B.e = 0 := B.first.finrank_cohomology_one_trivial_eq_zero k
  have adj := serre.adjunction B.e
  have self := exceptional_self h B.e B.first
  have e := h.pairing_congr eq (Finsupp.single B.e 1)
  rw [h.pairing_comm K, h.pairing_comm (_ + _), map_add, h.pairing_single, one_mul, self] at e
  unfold row at ortho adj
  rw [genus, Nat.cast_zero, self] at adj
  have pos := h.weight_positive B.e
  exact mul_right_cancel₀ pos.ne' (by linarith)

theorem step {K : SchemeWeilDivisor Y} {D : SchemeWeilDivisor Z} (serre : h.SerreTheory K)
    (canonical : ∀ L, h.line L = pullback f (s.line D) →
      ∃ a : ℤ, h.line K = h.line (L + Finsupp.single B.e a))
    {n : ℤ} (tail : Contractions k (s.pairing D D) n) :
    Contractions k (h.pairing K K) n ∧ h.pairing K K < s.pairing D D := by
  obtain ⟨L, rep, image⟩ := B.lift D
  obtain ⟨a, eq⟩ := canonical L rep
  have ortho := B.contracted.zero rep
  have := B.discrepancy serre ortho eq
  subst a
  let G := L + Finsupp.single B.e 1
  have same : h.pairing K K = h.pairing G G := by
    rw [h.pairing_congr eq, h.pairing_comm _ K, h.pairing_congr eq]
  rw [same]
  refine ⟨.step h B.e B.first s f B.contracted B.push B.images L D rep image tail, ?_⟩
  rw [blowup_square h B.e B.first L ortho, B.projection D rep, image]
  exact sub_lt_self _ (h.weight_positive B.e)

end Blowdown

end Surfaces.Red
