import Surfaces.Geonormal.Smoothness
import Surfaces.Eff.CaseCLarge
import Surfaces.Normality.Scheme
import SurfaceLib.AlgebraicGeometry.GeometricNormality
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Geonormal.P11.Example
import Surfaces.Geonormal.ResolutionGenus
/-! Checked examples for the Geonormal blueprint. See README.md for the pinned environment. -/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff

namespace GeonormalPlan
universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
variable (p : ℕ)

/-- Theorem 7.6 as a proposition. The characteristic instance must remain in its signature. -/
def NormalityTarget [CharP k p] : Prop :=
  13 ≤ p → RegularSurface k X → ∀ ω : InvertibleSheaf X,
    IsCanonical k X ω → TestDegrees k X ω (· = 0) → GeomNormal k X

/-- The smoothness bound of Theorem 8.1(2), without the classification. -/
def SmoothnessTarget [CharP k p] : Prop :=
  23 ≤ p → RegularSurface k X → ∀ ω : InvertibleSheaf X,
    IsCanonical k X ω → TestDegrees k X ω (· = 0) → Smooth (X ↘ Spec (.of k))

/-- Comparison of the two stalkwise normality conventions on a fixed scheme. -/
theorem normalityBridge (Y : Scheme.{u}) :
    SurfaceLib.IsNormalScheme Y ↔ TauCeti.AlgebraicGeometry.IsNormalScheme Y := by
  constructor
  · intro h
    exact ⟨fun y ↦ (h y).1, fun y ↦ (h y).2⟩
  · intro h y
    exact ⟨h.isDomain_stalk y, h.isIntegrallyClosed_stalk y⟩

/-- Transport the existing characteristic-eleven witness to the normality predicate of Eff. -/
theorem p11Nonnormal :
    ¬ geometrically TauCeti.AlgebraicGeometry.IsNormalScheme Geonormal.P11.xToBase := by
  intro h
  apply Geonormal.P11.x_not_geometrically_normal
  intro K _ y Z fst snd sq
  exact (normalityBridge Z).mpr (h y fst snd sq)

/-- Proposition 3.3(1) for a line class, conditional on the Eff geometry input. -/
theorem picardTrivial [Fact p.Prime] [CharP k p] (hp : 7 ≤ p)
    (geom : SurfaceGeometryIn.{u} p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (nn : ¬ GeomNormal k X) (L : LineBundleClass X) (hL : NumTrivial k X L) : L = 1 :=
  caseC_large hp geom h can ((numTrivial_mk ω).mpr deg) nn hL

/-- Numerical alternative in the potentially good branch of Proposition 5.13. -/
theorem additiveBound (hp : p.Prime) (h : 11 ≤ p) (b : ℕ)
    (hb : b ≤ 11) (hd : p - 1 ∣ b) : b = 0 ∨ (p = 11 ∧ b = 10) := by
  have h12 : p ≠ 12 := by
    intro he
    subst p
    exact (by decide : ¬ Nat.Prime 12) hp
  by_cases h0 : b = 0
  · exact Or.inl h0
  have hle := Nat.le_of_dvd (by omega : 0 < b) hd
  have hp11 : p = 11 := by omega
  subst p
  have hd10 : 10 ∣ b := hd
  right
  omega

/-- Residual primes in Theorem 8.1 once the exceptional curve bound is known. -/
theorem singularPrime (hp : p.Prime) (h : 13 ≤ p) (hc : p - 1 ≤ 21) :
    p = 13 ∨ p = 17 ∨ p = 19 := by
  have ht : ∀ n : Fin 23, 13 ≤ n.val → Nat.Prime n.val →
      n.val = 13 ∨ n.val = 17 ∨ n.val = 19 := by decide
  exact ht ⟨p, by omega⟩ h hp

/-- The bundle case of Proposition 7.5 after the intersection identities. -/
theorem noBundle (hp : p.Prime) (h : 7 ≤ p) (a e : ℕ) (ha : a = 1 ∨ a = 2)
    (hd : p - 1 ∣ a * (2 * p ^ e + 2)) : False := by
  exact Surfaces.Geonormal.noBundle hp h a e ha hd

end GeonormalPlan

#print axioms GeonormalPlan.noBundle
#print axioms GeonormalPlan.picardTrivial
#print axioms GeonormalPlan.additiveBound
#print axioms GeonormalPlan.singularPrime
#check GeonormalPlan.NormalityTarget
#check GeonormalPlan.SmoothnessTarget
#print axioms GeonormalPlan.normalityBridge
#print axioms GeonormalPlan.p11Nonnormal
#check Surfaces.Eff.caseC_large
#check Surfaces.Normality.rootNormality
#print axioms Surfaces.Normality.rootNormality
#print axioms Surfaces.Eff.caseC_large

#check Surfaces.Geonormal.noRuling
#print axioms Surfaces.Geonormal.fourCoefficients
#print axioms Surfaces.Geonormal.dvdDetOfMulVec
#print axioms Surfaces.Geonormal.noRuling_four
#print axioms Surfaces.Geonormal.noRuling_three
#print axioms Surfaces.Geonormal.noRuling_bundle
#print axioms Surfaces.Geonormal.noRuling_two
#print axioms Surfaces.Geonormal.noRuling

#check Surfaces.Geonormal.RuledModel.excluded
#print axioms Surfaces.Geonormal.Crossings.centres
#print axioms Surfaces.Geonormal.FibreGeometry.valid
#print axioms Surfaces.Geonormal.RuledModel.descent
#print axioms Surfaces.Geonormal.RuledModel.intersections
#print axioms Surfaces.Geonormal.RuledModel.determinant
#print axioms Surfaces.Geonormal.RuledModel.constraints
#print axioms Surfaces.Geonormal.SplitCurves.vector
#print axioms Surfaces.Geonormal.RuledModel.coverInput
#print axioms Surfaces.Geonormal.RuledModel.excluded

#check Surfaces.Geonormal.PointSequence.excluded
#print axioms Surfaces.Geonormal.PointSequence.start
#print axioms Surfaces.Geonormal.PointSequence.ofReaches
#print axioms Surfaces.Geonormal.PointSequence.modification
#print axioms Surfaces.Geonormal.PointSequence.totalLine
#print axioms Surfaces.Geonormal.PointSequence.totalMonotone
#print axioms Surfaces.Geonormal.PointSequence.totalPair
#print axioms Surfaces.Geonormal.PointSequence.effectiveCanonical
#print axioms Surfaces.Geonormal.PointSequence.squares
#print axioms Surfaces.Geonormal.PointSequence.orthogonalPairs
#print axioms Surfaces.Geonormal.PointSequence.vertical
#print axioms Surfaces.Geonormal.PointSequence.pairing
#print axioms Surfaces.Geonormal.PointSequence.expansion
#print axioms Surfaces.Geonormal.PointSequence.presentation
#print axioms Surfaces.Geonormal.PointSequence.excluded

#check Surfaces.Geonormal.PointSequence.excludedOfLocal
#print axioms Surfaces.Geonormal.Transform.nestedPull
#print axioms Surfaces.Geonormal.PointSequence.nestedFibre
#print axioms Surfaces.Geonormal.PointSequence.nestedPairs
#print axioms Surfaces.Geonormal.PointSequence.proximity
#print axioms Surfaces.Geonormal.PointSequence.multiplicity
#print axioms Surfaces.Geonormal.PointSequence.crossing
#print axioms Surfaces.Geonormal.PointSequence.traceOfSimple
#print axioms Surfaces.Geonormal.PointSequence.FibreTrace.components
#print axioms Surfaces.Geonormal.PointSequence.incidence
#print axioms Surfaces.Geonormal.PointSequence.over_iff
#print axioms Surfaces.Geonormal.PointSequence.groupFibres
#print axioms Surfaces.Geonormal.PointSequence.assembled_spec
#print axioms Surfaces.Geonormal.PointSequence.excludedOfLocal

#check Surfaces.Geonormal.PointSequence.excludedOfSpan
#print axioms Surfaces.Geonormal.PointSequence.Configuration.strictPair
#print axioms Surfaces.Geonormal.PointSequence.Configuration.strictGenus
#print axioms Surfaces.Geonormal.PointSequence.Configuration.separated
#print axioms Surfaces.Geonormal.PointSequence.Configuration.transverse
#print axioms Surfaces.Geonormal.PointSequence.Configuration.step
#print axioms Surfaces.Geonormal.PointSequence.crossingsOfPrime
#print axioms Surfaces.Geonormal.PointSequence.Configuration.projective
#print axioms Surfaces.Geonormal.PointSequence.Configuration.noTriple
#print axioms Surfaces.Geonormal.PointSequence.Configuration.reducedMeeting
#print axioms Surfaces.Geonormal.PointSequence.totalDown
#print axioms Surfaces.Geonormal.PointSequence.primeDown
#print axioms Surfaces.Geonormal.PointSequence.crossingsOfFibre
#print axioms Surfaces.Geonormal.PointSequence.normalCrossings
#print axioms Surfaces.Geonormal.PointSequence.localFibres
#print axioms Surfaces.Geonormal.PointSequence.excludedOfSpan

#check Surfaces.Geonormal.PointSequence.excludedOfRank
#print axioms Surfaces.Geonormal.PointSequence.componentBound
#print axioms Surfaces.Geonormal.PointSequence.uniqueSurvivor
#print axioms Surfaces.Geonormal.PointSequence.canonicalNonneg
#print axioms Surfaces.Geonormal.PointSequence.contractedOfRank
#print axioms Surfaces.Geonormal.PointSequence.excludedOfRank

#check Surfaces.Geonormal.PointSequence.excludedOfPicard
#print axioms Surfaces.Geonormal.PointSequence.exceptionalCountLe
#print axioms Surfaces.Geonormal.PointSequence.numericalZero
#print axioms Surfaces.Geonormal.PointSequence.detects
#print axioms Surfaces.Geonormal.PointSequence.transformsLe
#print axioms Surfaces.Geonormal.PointSequence.mem_verticalPrimes
#print axioms Surfaces.Geonormal.PointSequence.rankEquality
#print axioms Surfaces.Geonormal.PointSequence.contractedOfPicard
#print axioms Surfaces.Geonormal.PointSequence.excludedOfPicard

#check Surfaces.Geonormal.PointSequence.excludedOfPicardNumber
#print axioms Surfaces.Geonormal.PointSequence.algebraicPullbackZero
#print axioms Surfaces.Geonormal.PointSequence.pullbackRankOneOfPicardNumber
#print axioms Surfaces.Geonormal.PointSequence.rankEqualityOfPicardNumber
#print axioms Surfaces.Geonormal.PointSequence.contractedOfPicardNumber
#print axioms Surfaces.Geonormal.PointSequence.excludedOfPicardNumber

#check Surfaces.Geonormal.PointSequence.horizontalSection
#check Surfaces.Geonormal.PointSequence.excludedOfDiscrepancy
#print axioms Surfaces.Geonormal.PointSequence.horizontalExists
#print axioms Surfaces.Geonormal.PointSequence.rulingIndex
#print axioms Surfaces.Geonormal.PointSequence.horizontalPositive
#print axioms Surfaces.Geonormal.PointSequence.fibreEquation
#print axioms Surfaces.Geonormal.PointSequence.discrepancyBound
#print axioms Surfaces.Geonormal.PointSequence.horizontalBound
#print axioms Surfaces.Geonormal.PointSequence.fibreSquare
#print axioms Surfaces.Geonormal.PointSequence.fibrePositive
#print axioms Surfaces.Geonormal.PointSequence.horizontalSection
#print axioms Surfaces.Geonormal.PointSequence.sectionOnlyOfDiscrepancy
#print axioms Surfaces.Geonormal.PointSequence.contractedOfDiscrepancy
#print axioms Surfaces.Geonormal.PointSequence.excludedOfDiscrepancy

#check Surfaces.Geonormal.PointSequence.rulingLemma
#check Surfaces.Geonormal.PointSequence.excludedOfRulingLemma
#print axioms Surfaces.Geonormal.PointSequence.fibreDegreeLeFour
#print axioms Surfaces.Geonormal.PointSequence.sectionIndex
#print axioms Surfaces.Geonormal.PointSequence.sectionAlternatives
#print axioms Surfaces.Geonormal.PointSequence.rulingLemma
#print axioms Surfaces.Geonormal.PointSequence.alternativesOfDiscrepancy
#print axioms Surfaces.Geonormal.PointSequence.excludedOfRulingLemma

/-! Lemma 7.3 and the numerical inputs of Proposition 7.5. -/

#check Surfaces.Geonormal.PointSequence.targetOfSetup
#check Surfaces.Geonormal.PointSequence.ConductorData.resolveGeometric
#check Surfaces.Geonormal.PointSequence.discrepancyOfSetup
#check Surfaces.Geonormal.PointSequence.rankOneOfSetup
#check Surfaces.Geonormal.PointSequence.rulingOfSetup
#check Surfaces.Geonormal.PointSequence.excludedOfSetup
#print axioms Surfaces.Geonormal.PointSequence.orderDivides
#print axioms Surfaces.Geonormal.PointSequence.descendDouble
#print axioms Surfaces.Geonormal.PointSequence.transportConductor
#print axioms Surfaces.Geonormal.PointSequence.conductorBoundary
#print axioms Surfaces.Geonormal.PointSequence.targetOfSetup
#print axioms Surfaces.Geonormal.PointSequence.resolutionOfSetup
#print axioms Surfaces.Geonormal.PointSequence.ConductorData.resolve
#print axioms Surfaces.Geonormal.PointSequence.ConductorData.resolveGeometric
#print axioms Surfaces.Geonormal.PointSequence.discrepancyOrthogonal
#print axioms Surfaces.Geonormal.PointSequence.positiveOffExceptional
#print axioms Surfaces.Geonormal.PointSequence.nefOfPullback
#print axioms Surfaces.Geonormal.PointSequence.supportedOfStrictZero
#print axioms Surfaces.Geonormal.PointSequence.cartierMultiple
#print axioms Surfaces.Geonormal.PointSequence.liftCartier
#print axioms Surfaces.Geonormal.PointSequence.polarizationSquare
#print axioms Surfaces.Geonormal.PointSequence.polarizationBig
#print axioms Surfaces.Geonormal.PointSequence.Resolved.square
#print axioms Surfaces.Geonormal.PointSequence.Resolved.big
#print axioms Surfaces.Geonormal.PointSequence.Resolved.canonical
#print axioms Surfaces.Geonormal.PointSequence.Resolved.canonicalDegree
#print axioms Surfaces.Geonormal.PointSequence.Resolved.comparison
#print axioms Surfaces.Geonormal.PointSequence.Resolved.lower
#print axioms Surfaces.Geonormal.PointSequence.Resolved.anticanonical
#print axioms Surfaces.Geonormal.PointSequence.exceptionalCorrection
#print axioms Surfaces.Geonormal.PointSequence.discrepancyOfSetup
#print axioms Surfaces.Geonormal.PointSequence.slopeOfDiscrepancy
#print axioms Surfaces.Geonormal.PointSequence.rankOneOfSetup
#print axioms Surfaces.Geonormal.PointSequence.rulingOfSetup
#print axioms Surfaces.Geonormal.PointSequence.spanDivisors
#print axioms Surfaces.Geonormal.PointSequence.baseOfSetup
#print axioms Surfaces.Geonormal.PointSequence.localOfSetup
#print axioms Surfaces.Geonormal.PointSequence.excludedOfSetup

/-! Proposition 7.5, contraction to a relatively minimal ruling. -/

#check Surfaces.Geonormal.PointSequence.contractSection
#check Surfaces.Geonormal.PointSequence.towerOfRuling
#check Surfaces.Geonormal.PointSequence.towerOfSetup
#check Surfaces.Geonormal.PointSequence.excludedOfRationalRuling
#print axioms Surfaces.Geonormal.PointSequence.hirzebruchSpan
#print axioms Surfaces.Geonormal.PointSequence.disjointComponent
#print axioms Surfaces.Geonormal.PointSequence.descendRuling
#print axioms Surfaces.Geonormal.PointSequence.contractSection
#print axioms Surfaces.Geonormal.PointSequence.rationalAdjunction
#print axioms Surfaces.Geonormal.PointSequence.degreeOneFibre
#print axioms Surfaces.Geonormal.PointSequence.towerOfRuling
#print axioms Surfaces.Geonormal.PointSequence.shortOfSetup
#print axioms Surfaces.Geonormal.PointSequence.ConductorData.resolveCanonical
#print axioms Surfaces.Geonormal.PointSequence.towerOfSetup
#print axioms Surfaces.Geonormal.PointSequence.HirzebruchTower.fibre
#print axioms Surfaces.Geonormal.PointSequence.chosenTower
#print axioms Surfaces.Geonormal.PointSequence.modelOfRuling
#print axioms Surfaces.Geonormal.PointSequence.modelOfRuling_spec
#print axioms Surfaces.Geonormal.PointSequence.excludedOfRationalRuling

/-! Phase 6. Local kernels, fibre indices and the exceptional lattice. -/

#check Surfaces.Geonormal.PointSequence.fibreIndex
#check Surfaces.Geonormal.PointSequence.occupiedIffReducible
#check Surfaces.Geonormal.PointSequence.latticeOfTower
#check Surfaces.Geonormal.PointSequence.latticeOfRuling
#check Surfaces.Geonormal.PointSequence.determinantOfRuling
#check Surfaces.Geonormal.PointSequence.excludedOfLocalKernels
#print axioms Surfaces.Geonormal.PointSequence.cofactorIndex
#print axioms Surfaces.Geonormal.PointSequence.fibreIndex
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.append_det
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.append_list
#print axioms Surfaces.Geonormal.PointSequence.blockIndex
#print axioms Surfaces.Geonormal.PointSequence.groupedBound
#print axioms Surfaces.Geonormal.PointSequence.occupiedIffReducible
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.index
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.rows
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.gram
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.unimodular
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.span
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.injective
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.vertical
#print axioms Surfaces.Geonormal.PointSequence.separateBlocks
#print axioms Surfaces.Geonormal.PointSequence.determinantProduct
#print axioms Surfaces.Geonormal.PointSequence.LocalDiscriminants.determinant
#print axioms Surfaces.Geonormal.PointSequence.exceptionalReindex
#print axioms Surfaces.Geonormal.PointSequence.multiplicityProductPos
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.verticalMem
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.verticalRange
#print axioms Surfaces.Geonormal.PointSequence.FibreChange.exceptionalBasis
#print axioms Surfaces.Geonormal.PointSequence.latticeOfTower
#print axioms Surfaces.Geonormal.PointSequence.latticeOfSetup
#print axioms Surfaces.Geonormal.PointSequence.latticeOfRuling
#print axioms Surfaces.Geonormal.PointSequence.excludedOfLocalDiscriminants
#print axioms Surfaces.Geonormal.PointSequence.detModFour
#print axioms Surfaces.Geonormal.PointSequence.primeExcluded
#print axioms Surfaces.Geonormal.PointSequence.ordinaryDet
#print axioms Surfaces.Geonormal.PointSequence.specialDet
#print axioms Surfaces.Geonormal.PointSequence.LocalKernels.point
#print axioms Surfaces.Geonormal.PointSequence.LocalKernels.discriminants
#print axioms Surfaces.Geonormal.PointSequence.determinantOfRuling
#print axioms Surfaces.Geonormal.PointSequence.excludedOfLocalKernels

/-! Phase 7. Long chains, quadratic normalization and lifted intersections. -/
#check Surfaces.Geonormal.PointSequence.longFibreOfTower
#check Surfaces.Geonormal.PointSequence.LongFibre.branchLocus
#check Surfaces.Geonormal.PointSequence.RootWitness.cover
#check Surfaces.Geonormal.PointSequence.LiftedResolution.columns
#check Surfaces.Geonormal.PointSequence.coverOfLongChain
#check Surfaces.Geonormal.PointSequence.excludedOfCoverTheory
#print axioms Surfaces.Geonormal.PointSequence.lastPrime
#print axioms Surfaces.Geonormal.PointSequence.chainPrime
#print axioms Surfaces.Geonormal.PointSequence.originalPrime
#print axioms Surfaces.Geonormal.PointSequence.singleOrder
#print axioms Surfaces.Geonormal.PointSequence.longFibreOfTower
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.rootPair
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.uPair
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.sectionRoot
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.survivorPair
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.rootOrth
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.rootVertical
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.different
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.rootInjective
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.mem_alternating
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.disjoint
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.avoidsSection
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.avoidsOriginal
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.branchPair
#print axioms Surfaces.Geonormal.PointSequence.OverCentre.meet
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.exhausts
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.commonCentre
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.branchLocus
#print axioms Surfaces.Geonormal.PointSequence.QuadraticCover.exists_of_nonpower
#print axioms Surfaces.Geonormal.PointSequence.RootWitness.cover
#print axioms Surfaces.Geonormal.PointSequence.RootWitness.ramification
#print axioms Surfaces.Geonormal.PointSequence.rationalSection
#print axioms Surfaces.Geonormal.PointSequence.LiftedResolution.orient
#print axioms Surfaces.Geonormal.PointSequence.LiftedResolution.columns
#print axioms Surfaces.Geonormal.PointSequence.LongFibre.splitCurves
#print axioms Surfaces.Geonormal.PointSequence.coverOfLongChain
#print axioms Surfaces.Geonormal.PointSequence.coverOfSetup
#print axioms Surfaces.Geonormal.PointSequence.coverOfRuling
#print axioms Surfaces.Geonormal.PointSequence.excludedOfCoverTheory

/-! Phase 8. Both assertions of Proposition 7.5 under geometric hypotheses. -/
#check Surfaces.Geonormal.PointSequence.excludedOfSuppliedRuling
#check Surfaces.Geonormal.PointSequence.rulingOfRationalResolution
#check Surfaces.Geonormal.PointSequence.excludedOfRationalResolution
#check Surfaces.Geonormal.PointSequence.excludedOfConductorData
#check Surfaces.Geonormal.PointSequence.rankOneExclusion
#print axioms Surfaces.Geonormal.PointSequence.baseOfSection
#print axioms Surfaces.Geonormal.PointSequence.excludedOfSection
#print axioms Surfaces.Geonormal.PointSequence.excludedOfSuppliedRuling
#print axioms Surfaces.Geonormal.PointSequence.shortOfRational
#print axioms Surfaces.Geonormal.PointSequence.rationalModification
#print axioms Surfaces.Geonormal.PointSequence.planeContact
#print axioms Surfaces.Geonormal.PointSequence.rulingAbovePlane
#print axioms Surfaces.Geonormal.PointSequence.positiveOrRuled
#print axioms Surfaces.Geonormal.PointSequence.rulingOfRationalResolution
#print axioms Surfaces.Geonormal.PointSequence.LocalKernels.negative
#print axioms Surfaces.Geonormal.PointSequence.conclusionOfResolution
#print axioms Surfaces.Geonormal.PointSequence.excludedOfRationalResolution
#print axioms Surfaces.Geonormal.PointSequence.excludedOfConductorData
#print axioms Surfaces.Geonormal.PointSequence.rankOneExclusion

/-! Phase 9. Check the global implications against the original target statements. -/

namespace GeonormalPlan
open Surfaces.Geonormal
universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  (p : ℕ) [CharP k p]

theorem normalityOfInputs (I : ∀ [Fact p.Prime], NormalityInputs.{u} p) :
    NormalityTarget k X p :=
  fun large h _ can deg ↦ geometricNormality large I h can deg

theorem smoothnessOfInputs (I : ∀ [Fact p.Prime], NormalityInputs.{u} p)
    (S : RegularSurface k X → ∀ ω : InvertibleSheaf X, IsCanonical k X ω →
      TestDegrees k X ω (· = 0) → GeomNormal k X → SingularityInputs (k := k) ω p) :
    SmoothnessTarget k X p :=
  fun bound h ω can deg ↦ smoothOfLargeCharacteristic bound I h can deg (S h ω can deg)

end GeonormalPlan

#check Surfaces.Geonormal.geometricNormality
#check Surfaces.Geonormal.resolutionAlternative
#check Surfaces.Geonormal.crepantResolution
#check Surfaces.Geonormal.geometricClassification
#check Surfaces.Geonormal.smoothOfLargeCharacteristic
#print axioms GeonormalPlan.normalityOfInputs
#print axioms GeonormalPlan.smoothnessOfInputs
#print axioms Surfaces.Geonormal.normalOfExtension
#print axioms Surfaces.Geonormal.geomNormalOfExtension
#print axioms Surfaces.Geonormal.normalOfSmallModel
#print axioms Surfaces.Geonormal.Transported.impossible
#print axioms Surfaces.Geonormal.normalOfCases
#print axioms Surfaces.Geonormal.NormalityInputs.small
#print axioms Surfaces.Geonormal.geometricNormality
#print axioms Surfaces.Geonormal.tameVanishing
#print axioms Surfaces.Geonormal.residualCharacteristic
#print axioms Surfaces.Geonormal.exceptionalRanks
#print axioms Surfaces.Geonormal.chainRank
#print axioms Surfaces.Geonormal.trivialCanonical
#print axioms Surfaces.Geonormal.singularOfNotSmooth
#print axioms Surfaces.Geonormal.canonicalOfK3
#print axioms Surfaces.Geonormal.ResolutionProfile.rankBound
#print axioms Surfaces.Geonormal.ResolutionProfile.stronglyRegular
#print axioms Surfaces.Geonormal.ResolutionProfile.uniqueChain
#print axioms Surfaces.Geonormal.ResolutionProfile.classification
#print axioms Surfaces.Geonormal.resolutionAlternative
#print axioms Surfaces.Geonormal.derivationParameter
#print axioms Surfaces.Geonormal.Taylor.sum_mul
#print axioms Surfaces.Geonormal.Taylor.eval_parameter
#print axioms Surfaces.Geonormal.Taylor.split
#print axioms Surfaces.Geonormal.Taylor.reduce_split
#print axioms Surfaces.Geonormal.Taylor.nonzero_cotangent
#print axioms Surfaces.Geonormal.Taylor.lift_relations
#print axioms Surfaces.Geonormal.Taylor.derivative_mem
#print axioms Surfaces.Geonormal.Taylor.completedDerivation
#print axioms Surfaces.Geonormal.Taylor.completedDerivation_of
#print axioms Surfaces.Geonormal.Taylor.completedSplit
#print axioms Surfaces.Geonormal.Taylor.reduce_completedSplit
#print axioms Surfaces.Geonormal.Taylor.completedSplit_lift
#print axioms Surfaces.Geonormal.Taylor.series_ext
#print axioms Surfaces.Geonormal.Taylor.generate
#print axioms Surfaces.Geonormal.Taylor.formalEquations
#print axioms Surfaces.Geonormal.Taylor.completedEquations
#print axioms Surfaces.Geonormal.Taylor.expand
#print axioms Surfaces.Geonormal.Taylor.presentation
#print axioms Surfaces.Geonormal.Taylor.kernel_order
#print axioms Surfaces.Geonormal.Taylor.series_dimension
#print axioms Surfaces.Geonormal.Taylor.relation_count
#print axioms Surfaces.Geonormal.Taylor.special_fiber
#print axioms Surfaces.Geonormal.Taylor.choose_variables
#print axioms Surfaces.Geonormal.Taylor.fiber_relations
#print axioms Surfaces.Geonormal.Taylor.regular_parameter
#print axioms Surfaces.Geonormal.Taylor.local_equations
#print axioms Surfaces.Geonormal.Taylor.local_equations_with_variables
#print axioms Surfaces.Geonormal.Taylor.axis_mem
#print axioms Surfaces.Geonormal.Taylor.truncEquiv
#print axioms Surfaces.Geonormal.Taylor.sliceEquiv
#print axioms Surfaces.Geonormal.Taylor.slice_finrank
#print axioms Surfaces.Geonormal.Taylor.coefficients_mem
#print axioms Surfaces.Geonormal.Taylor.sliceBasis
#print axioms Surfaces.Geonormal.Taylor.sliceBasis_apply
#print axioms Surfaces.Geonormal.Taylor.correction_mem_cube
#print axioms Surfaces.Geonormal.Taylor.fiber_mem_square
#print axioms Surfaces.Geonormal.Taylor.kernel_mem_square
#print axioms Surfaces.Geonormal.Taylor.equations_mod_cube
#print axioms Surfaces.Geonormal.Taylor.Slice.quotient
#print axioms Surfaces.Geonormal.Taylor.Slice.truncated
#print axioms Surfaces.Geonormal.Taylor.Slice.finrank
#print axioms Surfaces.Geonormal.Taylor.Slice.linear_relation
#print axioms Surfaces.Geonormal.Taylor.Slice.basis
#print axioms Surfaces.Geonormal.Taylor.Slice.basis_apply
#print axioms Surfaces.Geonormal.Taylor.local_slice
#print axioms Surfaces.Geonormal.Taylor.ambient_lower
#print axioms Surfaces.Geonormal.Taylor.relation_cost
#print axioms Surfaces.Geonormal.Taylor.finite_layer
#print axioms Surfaces.Geonormal.Taylor.transfer
#print axioms Surfaces.Geonormal.Taylor.Slice.quad_descent
#print axioms Surfaces.Geonormal.Taylor.symmetric_products
#print axioms Surfaces.Geonormal.Taylor.ambient_dimension
#print axioms Surfaces.Geonormal.Taylor.quadratic_kernel
#print axioms Surfaces.Geonormal.Taylor.quadratic_lower
#print axioms Surfaces.Geonormal.Taylor.pair_cost
#print axioms Surfaces.Geonormal.Taylor.quadratic_count
#print axioms Surfaces.Geonormal.Taylor.pair_intersection
#print axioms Surfaces.Geonormal.Taylor.no_quadratic_relations
#print axioms Surfaces.Geonormal.Taylor.local_quadratic_count
#print axioms Surfaces.Geonormal.Taylor.image_bound
#print axioms Surfaces.Geonormal.Taylor.layer_bound
#print axioms Surfaces.Geonormal.Taylor.section_product
#print axioms Surfaces.Geonormal.Taylor.koszul_zero
#print axioms Surfaces.Geonormal.Taylor.mulSection_top
#print axioms Surfaces.Geonormal.Taylor.mem_readH0
#print axioms Surfaces.Geonormal.Taylor.square_sections
#print axioms Surfaces.Geonormal.Taylor.koszul_top
#print axioms Surfaces.Geonormal.Taylor.koszul_image
#print axioms Surfaces.Geonormal.Taylor.koszul_bound
#print axioms Surfaces.Geonormal.Taylor.KoszulData.bound
#print axioms Surfaces.Geonormal.Taylor.counted_le_genus
#print axioms Surfaces.Geonormal.Taylor.Slice.radical
#print axioms Surfaces.Geonormal.Taylor.genus_comparison
#print axioms Surfaces.Geonormal.Taylor.Slice.y_coeff
#print axioms Surfaces.Geonormal.Taylor.Slice.rankOne_independent
#print axioms Surfaces.Geonormal.Taylor.NormalCharts.square
#print axioms Surfaces.Geonormal.Taylor.Slice.rankOne_cube
#print axioms Surfaces.Geonormal.Taylor.Slice.rankOne_genus
#print axioms Surfaces.Geonormal.Taylor.RankTwo.generators
#print axioms Surfaces.Geonormal.Taylor.RankTwo.t_mem
#print axioms Surfaces.Geonormal.Taylor.RankTwo.split
#print axioms Surfaces.Geonormal.Taylor.RankTwo.pureT_X
#print axioms Surfaces.Geonormal.Taylor.RankTwo.Approx.improve
#print axioms Surfaces.Geonormal.Taylor.RankTwo.complete
#print axioms Surfaces.Geonormal.Taylor.RankTwo.splitting
#print axioms Surfaces.Geonormal.Taylor.RankTwo.coordinates
#print axioms Surfaces.Geonormal.Taylor.RankTwo.fixes_parameter_series
#print axioms Surfaces.Geonormal.Taylor.RankTwo.exclude_of_prime
#print axioms Surfaces.Geonormal.Taylor.RankTwo.normal_form_of_exclusion
#print axioms Surfaces.Geonormal.Taylor.RankTwo.typeA_of_exclusion
#print axioms Surfaces.Geonormal.Taylor.PuncturedDifferentialBound.exclude_node
#print axioms Surfaces.Geonormal.Taylor.RankTwo.normal_form
#print axioms Surfaces.Geonormal.Taylor.RankTwo.typeA
#print axioms Surfaces.Geonormal.Taylor.RankTwo.presented_typeA
#print axioms Surfaces.Geonormal.Taylor.Binary.classify
#print axioms Surfaces.Geonormal.Taylor.Binary.quadratic
#print axioms Surfaces.Geonormal.Taylor.Binary.change
#print axioms Surfaces.Geonormal.Taylor.Binary.normalize
#print axioms Surfaces.Geonormal.Taylor.Binary.normalized_slice
#print axioms Surfaces.Geonormal.Taylor.Binary.hypersurface
#print axioms Surfaces.Geonormal.Taylor.local_genus
#print axioms Surfaces.Geonormal.Taylor.square_eq_pair_mul
#print axioms Surfaces.Geonormal.Taylor.pair_map_of_principal
#print axioms Surfaces.Geonormal.Taylor.Slice.pair_sup_y
#print axioms Surfaces.Geonormal.Taylor.Slice.rankOnePair_le
#print axioms Surfaces.Geonormal.Taylor.Slice.rankOne_reduction
#print axioms Surfaces.Geonormal.Taylor.Slice.rankOnePair_radical
#print axioms Surfaces.Geonormal.Taylor.transformed_lift
#print axioms Surfaces.Geonormal.Taylor.transformed_eq
#print axioms Surfaces.Geonormal.Taylor.Slice.rankOne_generates
#print axioms Surfaces.Geonormal.Taylor.Principalization.toKoszul
#print axioms Surfaces.Geonormal.Taylor.Binary.Geometry.ofPrincipalization
#print axioms Surfaces.Geonormal.Taylor.koszul_relation
#print axioms Surfaces.Geonormal.Taylor.koszul_preimage
#print axioms Surfaces.Geonormal.Taylor.koszul_shortExact
#print axioms Surfaces.Geonormal.Taylor.NormalCharts.regular
#print axioms Surfaces.Geonormal.Taylor.Principalization.exactForGenerators
#print axioms Surfaces.Geonormal.Taylor.Principalization.hasKoszulPair
#print axioms Surfaces.Geonormal.Taylor.Slice.nonzero
#print axioms Surfaces.Geonormal.Taylor.Binary.Geometry.ofIntegralPrincipalization
#print axioms Surfaces.Geonormal.Taylor.Slice.frame
#print axioms Surfaces.Geonormal.Taylor.ConormalFrame.shear
#print axioms Surfaces.Geonormal.Taylor.ConormalFrame.avoid
#print axioms Surfaces.Geonormal.Taylor.finite_zeros
#print axioms Surfaces.Geonormal.Taylor.GeneralPair.isOpen_good
#print axioms Surfaces.Geonormal.Taylor.GeneralPair.bad_ideal
#print axioms Surfaces.Geonormal.Taylor.GeneralPair.on_fiber
#print axioms Surfaces.Geonormal.Taylor.Principalization.general_pair
#print axioms Surfaces.Geonormal.Taylor.Principalization.fiber_dim
#print axioms Surfaces.Geonormal.Taylor.Slice.hasGeneralPair
#print axioms Surfaces.Geonormal.Taylor.local_genus_of_principalizations
#print axioms Surfaces.Geonormal.LocalEstimate.ofPrincipalizations
#print axioms Surfaces.Geonormal.Taylor.presentation_ext
#print axioms Surfaces.Geonormal.Taylor.lifted_variables
#print axioms Surfaces.Geonormal.Taylor.presentation_change
#print axioms Surfaces.Geonormal.Taylor.transport_equations
#print axioms Surfaces.Geonormal.Taylor.OnePresentation.completeIntersection
#print axioms Surfaces.Geonormal.Taylor.completeIntersection_iff_onePresentation
#print axioms Surfaces.Geonormal.Taylor.local_genus_of_one_presentation
#print axioms Surfaces.Geonormal.LocalEstimate.ofOnePresentation
#print axioms Surfaces.Geonormal.Taylor.surface_stalk_dim
#print axioms Surfaces.Geonormal.Taylor.closed_residue_surjective
#print axioms Surfaces.Geonormal.Taylor.closed_residue_lift
#print axioms Surfaces.Geonormal.Taylor.singular_embedding
#print axioms Surfaces.Geonormal.Taylor.surface_point_genus
#print axioms Surfaces.Geonormal.Taylor.conormal_rank_bound
#print axioms Surfaces.Geonormal.Taylor.localized_fiber_rank
#print axioms Surfaces.Geonormal.Taylor.punctured_of_normal
#print axioms Surfaces.Geonormal.Taylor.span_of_separating
#print axioms Surfaces.Geonormal.Taylor.differential_rank_le_trdeg
#print axioms Surfaces.Geonormal.Taylor.stalk_prime_rank_le
#print axioms Surfaces.Geonormal.Taylor.surface_residue_bound
#print axioms Surfaces.Geonormal.Taylor.normal_surface_point_genus
#print axioms Surfaces.Geonormal.Taylor.sliceCenter_comap
#print axioms Surfaces.Geonormal.Taylor.charts_of_blowup
#print axioms Surfaces.Geonormal.Taylor.functionsProjection_basePull
#print axioms Surfaces.Geonormal.Taylor.basePull_bijective
#print axioms Surfaces.Geonormal.Taylor.BlowupModel.functions
#print axioms Surfaces.Geonormal.Taylor.BlowupModel.principalization
#print axioms Surfaces.Geonormal.Taylor.SurfaceBlowupModels.principalizations
#print axioms Surfaces.Geonormal.Taylor.genus_of_blowup_models
#print axioms Surfaces.Geonormal.Taylor.punctured_height_le_one
#print axioms Surfaces.Geonormal.Taylor.sliceCenter_support
#print axioms Surfaces.Geonormal.Taylor.slice_blowup_iso
#print axioms Surfaces.Geonormal.Taylor.punctured_section
#print axioms Surfaces.Geonormal.Taylor.dim_of_algebraic_finite_type
#print axioms Surfaces.Geonormal.Taylor.dim_global_of_birational
#print axioms Surfaces.Geonormal.Taylor.dim_birational_surface
#print axioms Surfaces.Geonormal.Taylor.dim_of_open_section
#print axioms Surfaces.Geonormal.Taylor.slice_composite_iso
#print axioms Surfaces.Geonormal.Taylor.slice_blowup_integral
#print axioms Surfaces.Geonormal.Taylor.slice_blowup_dim
#print axioms Surfaces.Geonormal.Taylor.SliceResolution.dim
#print axioms Surfaces.Geonormal.Taylor.dense_section_of_slice_blowup
#print axioms Surfaces.Geonormal.Taylor.punctured_regular
#print axioms Surfaces.Geonormal.Taylor.slice_blowup_regular
#print axioms Surfaces.Geonormal.Taylor.SliceResolution.model
#print axioms Surfaces.Geonormal.Taylor.SurfaceSliceResolutions.models
#print axioms Surfaces.Geonormal.Taylor.genus_of_slice_resolutions
#print axioms Surfaces.Eff.contractionUnitIso
#print axioms Surfaces.Eff.ProperExcision.edgeLinear
#print axioms Surfaces.Eff.contractionH1Equiv
#print axioms Surfaces.Eff.PointBlowup.h1Equiv
#print axioms Surfaces.Eff.BlowupTower.h1Equiv
#print axioms Surfaces.Eff.QuadraticTransform.badSet_closed
#print axioms Surfaces.Eff.QuadraticTransform.badSet_finite
#print axioms Surfaces.Eff.QuadraticTransform.regular_initial_stage
#print axioms Surfaces.Eff.QuadraticTransform.regular_principalize
#print axioms Surfaces.Geonormal.Taylor.tower_punctured_iso
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.principalize
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.model
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.models
#print axioms Surfaces.Geonormal.Taylor.genus_of_reference_resolution
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.finite_over_base
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.affine_basic
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.torsion
#print axioms Surfaces.Geonormal.Taylor.finite_of_local_torsion
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.finite
#print axioms Surfaces.Geonormal.Taylor.genus_on_resolution
#print axioms Surfaces.Eff.projective_coordinate_ideal
#print axioms Surfaces.Eff.regular_stalk_elimination
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.modification
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.dominate
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.h1Rank_le
#print axioms Surfaces.Geonormal.Taylor.ReferenceResolution.h1Dim_eq
#print axioms Surfaces.Geonormal.Taylor.localGeometricGenus_eq
#print axioms Surfaces.Geonormal.Taylor.local_geometric_genus_bound
#print axioms Surfaces.Geonormal.LocalEstimate.ofKoszul
#print axioms Surfaces.Geonormal.LocalEstimate.ofHypersurface
#print axioms Surfaces.Geonormal.LocalEstimate.ofSection
#print axioms Surfaces.Geonormal.LocalEstimate.bound
#print axioms Surfaces.Geonormal.LocalGenera.unique
#print axioms Surfaces.Geonormal.LocalGenera.impossible
#print axioms Surfaces.Geonormal.crepantResolution
#print axioms Surfaces.Geonormal.classificationOfNormal
#print axioms Surfaces.Geonormal.geometricClassification
#print axioms Surfaces.Geonormal.smoothOfLargeCharacteristic
