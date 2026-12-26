/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RationalResolution
import all Surfaces.Geonormal.ExceptionalDeterminant
import all Surfaces.Geonormal.RulingGeometry
import all Surfaces.Geonormal.SuppliedRuling

/-! # Excluding the contracted surface in Proposition 7.5 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Model k} {Z : Scheme.{u}}
  [Z.Over (Spec (.of k))] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  [IsProper (Z ↘ Spec (.of k))] {μ : A.X ⟶ Z} [IsModification μ] {p : ℕ}

omit [IsAlgClosed k] in
theorem LocalKernels.negative (h : LocalKernels μ p) (cart : Exceptional.CartierMultiples Z) :
    ∃ i : CodimensionOnePoint A.X, A.regular.entry i i < 0 := by
  classical
  have mem := h.occupied
  rw [centresOfResolution, Finset.mem_image] at mem
  obtain ⟨i, -, -⟩ := mem
  exact ⟨i.val, Exceptional.self_negative A.regular (σ := μ) i (Z ↘ Spec (.of k)) cart⟩

variable [CharP k p] {s : ConductorData k Z p} {H : SchemeWeilDivisor A.X}
  (d : Resolved s μ H) (large : 13 ≤ p)
  (curves : ∀ i : Exceptional.Vertex μ, curveGenus k i.val = 0)

include d large curves in
/-- Lemma 7.4 identifies the base with one of the rational exceptional curves. -/
theorem conclusionOfResolution (r : NegativeRuling k A.X A.K) :
    Scheme.genus k r.B = 0 ∧ RulingConclusion μ H r p := by
  obtain ⟨F, fib⟩ := degreeOneFibre r
  let R : RuledModel A.regular := ⟨A.K, r, H, 0, F, [], p, 0⟩
  obtain ⟨i, single, one, iso, cases⟩ := rulingOfSetup (R := R) d rfl fib large
  have cl := ((mem_horizontals i).mp (show i ∈ horizontals μ R by simp [single])).1
  constructor
  · let _ := curveOver k i
    have : IsIso (onPrime r.g i) := iso
    have : (onPrime r.g i).IsOver (Spec (.of k)) := by
      constructor
      erw [onPrime, Category.assoc, r.base]
      rfl
    have gen : curveGenus k i = 0 := curves ⟨i, cl⟩
    dsimp only [curveGenus] at gen
    rw [Scheme.Hom.finrank_cohomology_trivial_of_isIso (onPrime r.g i) k 1] at gen
    rw [Scheme.genus_def]
    exact gen
  · refine ⟨i, F, fib, ?_, one, ?_⟩
    · ext j
      rw [mem_horizontals, ← single, mem_horizontals]
    · simpa only [RuledModel.data, R, primeDiv, pairing_single, one_mul] using cases

variable (theory : ResolutionTheory k) (plane : PlaneSquare k)
  (rat : RationalSurface k Z)

include d large curves theory plane rat in
/-- The second assertion of Proposition 7.5, starting on a minimal resolution.
The negative curve and the ruling are both derived. -/
theorem excludedOfRationalResolution (can : CanonicalModel A) (h : LocalKernels μ p)
    (cover : CoverTheory μ h.special p) : False := by
  obtain ⟨i, neg⟩ := h.negative s.cart
  obtain ⟨T, test⟩ := d.cycle.test (by omega)
  obtain ⟨r⟩ := rulingOfRationalResolution theory plane
    ((rationalModification d.over).mpr rat) can test neg
  obtain ⟨gen, given⟩ := conclusionOfResolution d large curves r
  exact excludedOfSuppliedRuling d theory can r h cover (by omega) gen given

/-- The remaining exceptional-curve, Kummer and cover inputs on the minimal
resolution of the target, independent of any choice of ruling. -/
def ResolutionLocalData (k : Type u) [Field k] (Z : Scheme.{u}) [Z.Over (Spec (.of k))]
    (p : ℕ) : Prop :=
  ∀ (A : Model k) (μ : A.X ⟶ Z) [IsModification μ],
    μ ≫ Z ↘ Spec (.of k) = A.X ↘ Spec (.of k) → A.NoExceptionalFirstKind μ →
    (∀ i : Exceptional.Vertex μ, curveGenus k i.val = 0) ∧
      ∃ h : LocalKernels μ p, CoverTheory μ h.special p

variable (dim : topologicalKrullDim Z = 2) (loc : ResolutionLocalData k Z p)

include large theory plane rat dim loc in
theorem excludedOfConductorData (data : ConductorData k Z p) : False := by
  obtain ⟨A, μ, modif, H, can, ⟨d⟩⟩ := data.resolveCanonical theory dim
  obtain ⟨curves, h, cover⟩ := loc A μ d.over d.minimal
  exact excludedOfRationalResolution d large curves theory plane rat can h cover

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [IsNoetherian X] [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]
  (f : Y ⟶ X) [IsDominant f] [IsFinite f]
  (height : ∀ y, Frobenius.HeightOne p (f.stalkMap y).hom)
  (g : Z ⟶ Y) [IsDominant g] (j : CodimensionOnePoint Z → CodimensionOnePoint Y)
  (image : ∀ i : CodimensionOnePoint Z, g i = j i) (onto : Function.Surjective j)

include large theory plane rat dim loc height image onto in
/-- Proposition 7.5 from the maps and divisors of the contracted setup.
The two conductor calculations and the minimal resolution are internal. -/
theorem rankOneExclusion [IsAffineHom g] (twice : ∀ W : SchemeWeilDivisor X,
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
    (cart : Exceptional.CartierMultiples Z) : False := by
  obtain ⟨data⟩ := targetOfSetup f (show 0 < p by omega) height g j image onto
    twice positive eff ne compare dual pic cart
  exact excludedOfConductorData large theory plane rat dim loc data

end Surfaces.Geonormal.PointSequence
