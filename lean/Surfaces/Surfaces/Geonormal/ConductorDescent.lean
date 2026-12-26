/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ConductorExclusion
public import Surfaces.Red.Canonical.Homeomorphism
public import Surfaces.Eff.OrderScale
public import Surfaces.Red.Models.Projective.ProjectiveImage
public import Surfaces.Eff.GeometryInputs

/-! # Descent of twice the first conductor in Lemma 7.3(2) -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal.PointSequence

universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [IsNoetherian X] [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]
  (f : Y ⟶ X) [IsDominant f] [IsFinite f] {p : ℕ} (hp : 0 < p)
  (height : ∀ y, Frobenius.HeightOne p (f.stalkMap y).hom)

include hp height in
/-- At a prime of a finite height-one cover, the order multiplier divides p. -/
theorem orderDivides (i : CodimensionOnePoint Y) (j : CodimensionOnePoint X)
    (ij : f i = j) :
    ∃ e : ℤ, 0 < e ∧ e ∣ (p : ℤ) ∧ ∀ z : X.functionField,
      Y.ord (f.functionFieldMap.hom z) (i : Y) = e * X.ord z (j : X) := by
  obtain ⟨e, pos, scale⟩ := order_scale f i j ij
  obtain ⟨u, _, val⟩ := uniformizing_function i
  obtain ⟨z, hz⟩ := (Canonical.height_at f hp (genericPoint Y) height).2 u
  change f.functionFieldMap.hom z = u ^ p at hz
  refine ⟨e, pos, ⟨X.ord z (j : X), ?_⟩, scale⟩
  rw [← scale, hz, Y.ord_pow, val, mul_one]

include hp height in
/-- If every double is Cartier on X, the multiple 2p of a nonzero effective
divisor on Y is the pullback of a nonzero effective Cartier divisor on X. -/
theorem descendDouble (twice : ∀ D : SchemeWeilDivisor X,
    ∃ Q : Scheme.CartierDivisor X, Q.toWeilDivisor = (2 : ℤ) • D)
    (C : SchemeWeilDivisor Y) (eff : 0 ≤ C) (ne : C ≠ 0) :
    ∃ (Q : Scheme.CartierDivisor X) (P : Scheme.CartierDivisor Y),
      0 ≤ Q.toWeilDivisor ∧ Q.toWeilDivisor ≠ 0 ∧
      P.toLineBundleClass = pullback f Q.toLineBundleClass ∧
      P.toWeilDivisor = (2 * (p : ℤ)) • C := by
  classical
  have homeo := Canonical.height_homeomorph f hp height
  let iso : Y ≃o X :=
    { Equiv.ofBijective f homeo.bijective with
      map_rel_iff' := by
        intro x y
        change f x ≤ f y ↔ x ≤ y
        rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
        exact homeo.isEmbedding.isInducing.specializes_iff }
  let j : CodimensionOnePoint Y ↪ CodimensionOnePoint X :=
    ⟨fun i ↦ ⟨f i, (Order.coheight_orderIso iso i).trans i.property⟩,
      fun _ _ h ↦ Subtype.ext (homeo.bijective.1 (congrArg Subtype.val h))⟩
  choose e pos dvd scale using fun i ↦ orderDivides f hp height i (j i) rfl
  choose d hd using dvd
  have dp (i) : 0 < d i := pos_of_mul_pos_right ((hd i) ▸ (Int.natCast_pos.mpr hp)) (pos i).le
  let W := Finsupp.onFinset C.support (fun i ↦ d i * C i)
    (fun i hi ↦ Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi))
  obtain ⟨Q, eq⟩ := twice (Finsupp.embDomain j W)
  obtain ⟨P, rep, orders⟩ := dominant_pullback f Q
  have coeff (i) : Q.toWeilDivisor (j i) = 2 * (d i * C i) := by
    rw [eq, Finsupp.smul_apply, Finsupp.embDomain_apply_self, smul_eq_mul]
    rfl
  refine ⟨Q, P, ?_, ?_, rep, Finsupp.ext fun i ↦ ?_⟩
  · intro x
    change 0 ≤ Q.toWeilDivisor x
    by_cases mem : x ∈ Set.range j
    · obtain ⟨i, rfl⟩ := mem
      rw [coeff]
      exact mul_nonneg (by decide) (mul_nonneg (dp i).le (eff i))
    rw [eq, Finsupp.smul_apply, Finsupp.embDomain_of_notMem_range _ _ _ mem, smul_zero]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ne
    intro zero
    have h := coeff i
    rw [zero, Finsupp.zero_apply] at h
    exact (mul_ne_zero (by decide : (2 : ℤ) ≠ 0)
      (mul_ne_zero (dp i).ne' (Finsupp.mem_support_iff.mp hi))) h.symm
  · obtain ⟨a, ha⟩ := exists_isLocalEquationAt Q (f i)
    rw [orders i a ha, scale, ← local_equation_ord Q (j i) ha, coeff,
      Finsupp.smul_apply, smul_eq_mul, hd i]
    ring

variable {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  (g : Z ⟶ Y) [IsDominant g] (j : CodimensionOnePoint Z → CodimensionOnePoint Y)
  (image : ∀ i : CodimensionOnePoint Z, g i = j i) (onto : Function.Surjective j)

/-- The local comparison used to transport the conductor. It tests orders of
functions with the prescribed first conductor multiplicity at each prime. -/
@[expose] def ConductorComparison {Z Y : Scheme.{u}} [IsIntegral Z] [IsIntegral Y]
    [IsNoetherian Z] [IsNoetherian Y] (g : Z ⟶ Y) [IsDominant g]
    (j : CodimensionOnePoint Z → CodimensionOnePoint Y)
    (C : SchemeWeilDivisor Y) (D : SchemeWeilDivisor Z) : Prop :=
  ∀ (i : CodimensionOnePoint Z) (u : Y.functionField),
    Y.ord u (j i : Y) = C (j i) → Z.ord (g.functionFieldMap.hom u) (i : Z) ≤ D i

include hp image onto in
theorem transportConductor {P : Scheme.CartierDivisor Y} {C : SchemeWeilDivisor Y}
    {D : SchemeWeilDivisor Z} (compare : ConductorComparison g j C D)
    (eff : 0 ≤ C) (ne : C ≠ 0) (mult : P.toWeilDivisor = (2 * (p : ℤ)) • C) :
    ∃ (Q : Scheme.CartierDivisor Z) (B : SchemeWeilDivisor Z),
      Q.toLineBundleClass = pullback g P.toLineBundleClass ∧
      Q.toWeilDivisor = (2 * (p : ℤ)) • B ∧ 0 ≤ B ∧ B ≠ 0 ∧ B ≤ D := by
  classical
  obtain ⟨Q, rep, orders⟩ := dominant_pullback g P
  choose e pos scale using fun i ↦ order_scale g i (j i) (image i)
  have rule (i) : Q.toWeilDivisor i = 2 * (p : ℤ) * (e i * C (j i)) := by
    obtain ⟨a, ha⟩ := exists_isLocalEquationAt P (g i)
    rw [orders i a ha, scale, ← local_equation_ord P (j i) (image i ▸ ha), mult,
      Finsupp.smul_apply, smul_eq_mul]
    ring
  let B := Finsupp.onFinset Q.toWeilDivisor.support (fun i ↦ e i * C (j i))
    (fun i h ↦ Finsupp.mem_support_iff.mpr (by rw [rule]; exact mul_ne_zero (by positivity) h))
  refine ⟨Q, B, rep, Finsupp.ext rule, fun i ↦ mul_nonneg (pos i).le (eff (j i)), ?_, ?_⟩
  · obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr ne
    obtain ⟨i, rfl⟩ := onto y
    intro z
    exact mul_ne_zero (pos i).ne' (Finsupp.mem_support_iff.mp hy)
      (show B i = 0 by rw [z]; rfl)
  · intro i
    obtain ⟨u, _, val⟩ := uniformizing_function (j i)
    have hi : Y.ord (u ^ (C (j i)).toNat) (j i : Y) = C (j i) := by
      rw [Y.ord_pow, val, mul_one, Int.toNat_of_nonneg (eff _)]
    have h := compare i _ hi
    rw [scale, hi] at h
    exact h

variable {k : Type u} [Field k] [Z.Over (Spec (.of k))]

/-- Package the canonical representative −(p−1)D as a boundary with trivial twist. -/
theorem conductorBoundary {D : SchemeWeilDivisor Z} (eff : 0 ≤ D) (ne : D ≠ 0)
    (dual : let _ : ∀ t : CodimensionOnePoint Z,
      IsDiscreteValuationRing (Z.presheaf.stalk (t : Z)) :=
        fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
      Canonical.TopDual k Z (-((p - 1) • D)).sheaf) : BoundaryFormula k p 1 D := by
  refine ⟨eff, ne, -((p - 1) • D), 0, dual, ?_, toLineBundleClass_zero⟩
  rw [neg_add_cancel, ← toWeilDivisorHom_apply, map_zero]

include hp height image onto in
/-- Build the target inputs from the two conductor calculations and the
Cartier-index and ampleness properties of the contracted surface. -/
theorem targetOfSetup [IsAffineHom g] (twice : ∀ W : SchemeWeilDivisor X,
    ∃ Q : Scheme.CartierDivisor X, Q.toWeilDivisor = (2 : ℤ) • W)
    (positive : ∀ Q : Scheme.CartierDivisor X, 0 ≤ Q.toWeilDivisor →
      Q.toWeilDivisor ≠ 0 → Q.toLineBundleClass.IsAmple)
    {C : SchemeWeilDivisor Y} {D : SchemeWeilDivisor Z} (eff : 0 ≤ C) (ne : C ≠ 0)
    (compare : ConductorComparison g j C D)
    (dual : let _ : ∀ t : CodimensionOnePoint Z,
      IsDiscreteValuationRing (Z.presheaf.stalk (t : Z)) :=
        fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
      Canonical.TopDual k Z (-((p - 1) • D)).sheaf)
    (pic : Module.rank ℤ (Family.NeronSeveri (Z ↘ Spec (.of k))) = 1)
    (cart : Exceptional.CartierMultiples Z) : Nonempty (ConductorData k Z p) := by
  obtain ⟨Q, P, qe, qn, line, mult⟩ := descendDouble f hp height twice C eff ne
  obtain ⟨T, B, rep, eq, be, bn, le⟩ := transportConductor hp g j image onto compare eff ne mult
  have amp : T.toLineBundleClass.IsAmple := by
    rw [rep, line]
    exact LinearSystem.ample_inverse g (LinearSystem.ample_inverse f (positive Q qe qn))
  have dn : D ≠ 0 := by
    intro z
    exact bn (le_antisymm (le.trans_eq z) be)
  exact ⟨⟨pic, cart, T, amp, B, D, be, bn, eq, le, conductorBoundary (be.trans le) dn dual⟩⟩

open Scheme.Modules in
/-- Over the algebraically closed ground field, properness supplies exact constants.
The two general surface inputs suffice for the minimal resolution and boundary lift. -/
theorem ConductorData.resolveGeometric [IsAlgClosed k] [IsProper (Z ↘ Spec (.of k))]
    (s : ConductorData k Z p) (resolve : ResolutionExists k) (can : CanonicalExists k)
    (dim : topologicalKrullDim Z = 2) :
    ∃ (A : Model k) (μ : A.X ⟶ Z) (_ : IsModification μ) (H : SchemeWeilDivisor A.X),
      Nonempty (Resolved s μ H) := by
  have theory : ResolutionTheory k := (resolutionTheory_iff k).mpr
    ⟨fun {_} [_] [_] [_] [_] d amp _ ↦ resolve _ d amp, can⟩
  apply s.resolve theory dim
  refine ⟨(baseRingToGlobalSections k Z).injective, ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := (Z.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace k).2 x
  refine ⟨(Scheme.ΓSpecIso (.of k)).hom z, ?_⟩
  rw [baseRingToGlobalSections_apply]
  simp

end Surfaces.Geonormal.PointSequence
