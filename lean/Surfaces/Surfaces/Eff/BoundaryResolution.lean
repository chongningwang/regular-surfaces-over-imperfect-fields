/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalCycle
public import Surfaces.Eff.NormalInputs
public import Surfaces.Red.Canonical.Model
public import Surfaces.Red.Models.Resolution.Cartier

/-! # From the Weil divisor formula to the resolved canonical cycle

Apply the restriction of the dualizing sheaf only at codimension-one
points of the normal surface. The signed difference with the full
Cartier pullback is exceptional. Its sign follows from minimality.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

/-- Existence of a projective regular resolution over a possibly imperfect
field. The source of a desingularization has the given exact constants. -/
@[expose] def SurfaceResolution (F : Type u) [Field F] : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of F))] [IsNormalScheme Y] [IsIntegral Y]
    [IsProper (Y ↘ Spec (.of F))], topologicalKrullDim Y = 2 →
    (∃ a : LineBundleClass Y, a.IsAmple) →
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections F Y) →
      Nonempty (Desingularization (Y ↘ Spec (.of F)))

/-- Restriction of a canonical divisor on a resolution to the codimension-one
points of the target. A rational trivialization on the isomorphism locus
yields the same coefficients on the two surfaces. -/
@[expose] def WeilRestriction (F : Type u) [Field F] : Prop :=
  ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of F))] [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] [IsProper (Y ↘ Spec (.of F))]
    (A : Desingularization (Y ↘ Spec (.of F))) (D : SchemeWeilDivisor Y)
    (Ω : InvertibleSheaf A.Y),
    let _ := A.regular.integral
    let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    Canonical.TopDual F Y D.sheaf → IsCanonical F A.Y Ω →
      ∃ K, A.regular.line K = mk Ω ∧ ∀ j, K (strictPrime A.σ j) = D j

structure ResolutionTheory (F : Type u) [Field F] : Prop where
  resolve : SurfaceResolution F
  canonical : CanonicalExists F
  restrict : WeilRestriction F

variable {F : Type u} [Field F] {Y : Scheme.{u}} [Y.Over (Spec (.of F))]
  [IsNormalScheme Y] [IsIntegral Y] [IsNoetherian Y]
  {C : SchemeWeilDivisor Y} {p : ℕ} {L : LineBundleClass Y}

/-- A canonical Weil divisor, a genuine Cartier representative of the
corrected class, and an effective boundary that may be empty. -/
@[expose] def WeilBoundary (F : Type u) [Field F] {Y : Scheme.{u}} [Y.Over (Spec (.of F))]
    [IsNormalScheme Y] [IsIntegral Y] [IsNoetherian Y] (p : ℕ) (L : LineBundleClass Y)
    (C : SchemeWeilDivisor Y) : Prop :=
  let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  0 ≤ C ∧ ∃ (D : SchemeWeilDivisor Y) (Q : Scheme.CartierDivisor Y),
    Canonical.TopDual F Y D.sheaf ∧ Q.toWeilDivisor = D + (p - 1) • C ∧ Q.toLineBundleClass = L

/-- A canonical Weil divisor, a genuine Cartier representative of the
corrected class, and an effective nonempty boundary. -/
@[expose] def BoundaryFormula (F : Type u) [Field F] {Y : Scheme.{u}} [Y.Over (Spec (.of F))]
    [IsNormalScheme Y] [IsIntegral Y] [IsNoetherian Y] (p : ℕ) (L : LineBundleClass Y)
    (C : SchemeWeilDivisor Y) : Prop :=
  let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  0 ≤ C ∧ C ≠ 0 ∧ ∃ (D : SchemeWeilDivisor Y) (Q : Scheme.CartierDivisor Y),
    Canonical.TopDual F Y D.sheaf ∧ Q.toWeilDivisor = D + (p - 1) • C ∧ Q.toLineBundleClass = L

variable [IsProper (Y ↘ Spec (.of F))] (A : Desingularization (Y ↘ Spec (.of F)))

theorem strict_part (pos : 0 ≤ C) :
    let _ := A.regular.integral
    StrictPart A.σ (strict A.σ C) := by
  intro _
  exact ⟨strict_effective _ pos, fun j cl ↦
    strict_zero _ _ j (Exceptional.outside A.regular (Y ↘ Spec (.of F)) ⟨j, cl⟩)⟩

theorem WeilBoundary.lift (b : WeilBoundary F p L C)
    (restrict : WeilRestriction F) (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (min : A.Minimal) {Ω : InvertibleSheaf A.Y} (can : IsCanonical F A.Y Ω) :
    let _ := A.regular.integral
    ∃ K E, A.regular.line K = mk Ω ∧ Exceptional.Supported A.σ E ∧ (∀ i, 0 ≤ E i) ∧
      A.regular.line (K + ((p - 1) • strict A.σ C + E)) = pullback A.σ L := by
  intro _
  have := A.regular.proper
  have := A.regular.regularScheme
  have := isNoetherian_of_finiteType (A.Y ↘ Spec (.of F))
  obtain ⟨pos, D, Q, dual, eq, rep⟩ := b
  obtain ⟨K, hK, coeff⟩ := restrict A D Ω dual can
  obtain ⟨R, hr, line⟩ := exceptional_part A.σ A.regular Q
  let E := strict A.σ D + R - K
  have supp : Exceptional.Supported A.σ E := by
    intro i hi
    apply closed_of_not_strict A.σ (Y ↘ Spec (.of F)) A.regular.dimension
    rintro ⟨j, rfl⟩
    apply Finsupp.mem_support_iff.mp hi
    simp only [E, Finsupp.sub_apply, Finsupp.add_apply, coeff, strict_coeff, hr, add_zero, sub_self]
  have lift : A.regular.line (K + ((p - 1) • strict A.σ C + E)) = pullback A.σ L := by
    rw [← rep, ← line, eq, map_add, map_nsmul]
    congr 1
    unfold E
    abel
  have low := minimal_rows amp min can hK
  have strictC := strict_part A pos
  refine ⟨K, E, hK, supp, ?_, lift⟩
  apply exceptional_effective A.regular amp supp
  intro i hi
  have cl := supp i hi
  have hz : row A.regular i (K + ((p - 1) • strict A.σ C + E)) = 0 :=
    (Exceptional.contracted (σ := A.σ) ⟨i, cl⟩).zero lift
  have hk := low i cl
  have hc := away_nonneg A.regular (scaled_effective strictC.effective (p - 1)) (i := i)
    (by rw [Finsupp.smul_apply, strictC.away i cl, smul_zero])
  rw [map_add, map_add] at hz
  omega

theorem BoundaryFormula.lift (b : BoundaryFormula F p L C)
    (restrict : WeilRestriction F) (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (min : A.Minimal) {Ω : InvertibleSheaf A.Y} (can : IsCanonical F A.Y Ω) :
    let _ := A.regular.integral
    ∃ K E, A.regular.line K = mk Ω ∧ Exceptional.Supported A.σ E ∧ (∀ i, 0 ≤ E i) ∧
      A.regular.line (K + ((p - 1) • strict A.σ C + E)) = pullback A.σ L := by
  obtain ⟨pos, -, rest⟩ := b
  exact WeilBoundary.lift A (F := F) (p := p) (L := L) (C := C) ⟨pos, rest⟩ restrict amp min can

theorem BoundaryFormula.cycle (b : BoundaryFormula F p L C)
    (restrict : WeilRestriction F) (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (min : A.Minimal) {Ω : InvertibleSheaf A.Y} (can : IsCanonical F A.Y Ω)
    (num : NumTrivial F Y L) :
    let _ := A.regular.integral
    ∃ K E, A.regular.line K = mk Ω ∧
      CanonicalCycle A.regular A.σ p K (strict A.σ C) E (pullback A.σ L) := by
  intro _
  have := A.regular.proper
  obtain ⟨K, E, hK, supp, eff, lift⟩ := b.lift A restrict amp min can
  exact ⟨K, E, hK, A.regular.serreTheory can hK, minimal_rows amp min can hK, strict_part A b.1,
    fun ez ↦ b.2.1 (strict_injective A.σ (ez.trans (map_zero _).symm)), supp, eff, lift,
    num.map A.σ A.comm⟩

theorem BoundaryFormula.resolve (b : BoundaryFormula F p L C)
    (theory : ResolutionTheory F) (dim : topologicalKrullDim Y = 2)
    (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (const : Function.Bijective (Scheme.Modules.baseRingToGlobalSections F Y))
    (num : NumTrivial F Y L) :
    ∃ A : Desingularization (Y ↘ Spec (.of F)),
      let _ := A.regular.integral
      ∃ (Ω : InvertibleSheaf A.Y) (K E : SchemeWeilDivisor A.Y),
        A.Minimal ∧ IsCanonical F A.Y Ω ∧ A.regular.line K = mk Ω ∧
        CanonicalCycle A.regular A.σ p K (strict A.σ C) E (pullback A.σ L) := by
  obtain ⟨B⟩ := theory.resolve dim amp const
  obtain ⟨A, -, -, min⟩ := B.exists_minimal
  obtain ⟨Ω, can⟩ := theory.canonical A.regular
  obtain ⟨K, E, rep, c⟩ := b.cycle A theory.restrict amp min can num
  exact ⟨A, Ω, K, E, min, can, rep, c⟩

end Surfaces.Eff
