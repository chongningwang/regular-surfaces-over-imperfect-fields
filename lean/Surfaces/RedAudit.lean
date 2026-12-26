import Surfaces
import Lean.Util.CollectAxioms
import Lean.Util.Path

-- Exercise the public API all the way to the scheme-theoretic conclusion.
section PublicInterface

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [CharP k p] [ExpChar k p]

example (f : ClassGroupFiniteness k) (r : ResolutionHypothesis k X p)
    (c : ClassificationHypothesis k X p) (hp : 7 ≤ p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_conditional { finiteness := f, resolution := r, classification := c } hp h ω can nef

example (f : ClassGroupFiniteness k) (g : ResolutionGeometry k p)
    (c : ClassificationHypothesis k X p) (hp : 7 ≤ p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_resolution_geometry f g c hp h ω can nef

example (f : ClassGroupFiniteness k) (g : IntersectionGeometry k p)
    (c : ClassificationHypothesis k X p) (hp : 7 ≤ p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_intersection_geometry f g c hp h ω can nef

example (f : ClassGroupFiniteness k) (g : FiberGeometry k p)
    (c : ClassificationHypothesis k X p) (hp : 7 ≤ p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_fiber_geometry f g c hp h ω can nef

example [IsSepClosed k] (f : ClassGroupFiniteness k) (g : ClosedFiberGeometry k p)
    (c : ClassificationHypothesis k X p) (hp : 7 ≤ p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_closed_fiber_geometry f g c hp h ω can nef

example (f : ClassGroupFiniteness (SeparableClosure k))
    (g : ClosedFiberGeometry (SeparableClosure k) p)
    (existence : CanonicalExistence (SeparableClosure k) (scalarExtension k X (SeparableClosure k)))
    (c : ClassificationHypothesis k X p) (hp : 7 ≤ p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_separable_closure (SeparableClosure k) f g existence c hp h ω can nef

example (H : SeparableHypotheses k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_separable_hypotheses H hp h ω can nef

example (H : CurveTraceHypotheses k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_curve_duality H hp h ω can nef

example (H : GeometricHypotheses k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_geometric_model H hp h ω can nef

example (H : RulingHypotheses k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_pullback_ruling H hp h ω can nef

example (H : ProjectiveLineHypotheses k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_projective_line_bundle H hp h ω can nef

example (H : SplittingHypotheses k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_splitting_cover H hp h ω can nef

example (H : SplittingHypothesesWithExtension k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_splitting_cover_with_extension H hp h ω can nef

example (H : SmoothSplittingHypotheses k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_smooth_splitting_cover H hp h ω can nef

example (H : ConicHypotheses k X p (SeparableClosure k))
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_generic_conic H hp h ω can nef

-- Red 1.2 through the anti-nef argument, with no numerical branch assumptions.
omit [ExpChar k p] in
open Surfaces.Eff in
example (resolve : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], SurfaceResolution F)
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_resolution resolve hp h ω can nef

omit [ExpChar k p] in
open Surfaces.Eff in
example (resolve : RationalSurfaceResolution.{u} p)
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_rational_resolution resolve hp h ω can nef

omit [ExpChar k p] in
open Surfaces.Eff in
example (resolve : DegreePResolution.{u} p)
    (hp : 7 ≤ p) (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (can : IsCanonical k X ω) (nef : TestDegrees k X ω (· ≤ 0)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) :=
  regularCase_of_degreeP resolve hp h ω can nef

#print axioms Surfaces.Eff.DegreePResolution.heightOne
#print axioms Surfaces.Eff.regularCase_of_heightOne
#print axioms Surfaces.Eff.HeightCover.vanishing_model
#print axioms Surfaces.Eff.HeightCover.rational_model
#print axioms Surfaces.Eff.rational_closed_chart
#print axioms Surfaces.Eff.rational_persistence
#print axioms Surfaces.Eff.CanonicalExistence.surface_dualizing
#print axioms Surfaces.Eff.CanonicalExistence.ideal_atlas
#print axioms Surfaces.Eff.simultaneous_cartier
#print axioms Surfaces.Eff.principal_dualizing_model
#print axioms Surfaces.Eff.free_on_principal_chart
#print axioms Surfaces.Eff.rational_pullback_bijective
#print axioms Surfaces.Eff.rational_dualizing_iso
#print axioms Surfaces.Eff.rational_dualizing_model
#print axioms Surfaces.Eff.rational_ideal_power_one
#print axioms Surfaces.Eff.rational_ideal_sections
#print axioms Surfaces.Eff.rational_cartier_sections
#print axioms Surfaces.Eff.cartier_relations
#print axioms Surfaces.Eff.radical_center_map
#print axioms Surfaces.Eff.center_powers_of_lift
#print axioms Surfaces.Eff.rational_generated_one
#print axioms Surfaces.Eff.rational_generated_sections
#print axioms Surfaces.Eff.RationalSurfaceResolution.heightOne
#print axioms Surfaces.Eff.regularCase_of_rational_resolution
#print axioms Surfaces.Eff.regularCase_of_degreeP
#print axioms Surfaces.Eff.boundedBlowdowns
#print axioms Surfaces.Eff.regularCase_of_resolution
#print axioms Surfaces.Eff.CanonicalExistence.canonicalExists

end PublicInterface

#print axioms Surfaces.Red.regularCase_of_generic_conic
#print axioms Surfaces.Red.ConicRuling.splitting
#print axioms Surfaces.Red.Conic.section_image
#print axioms Surfaces.Red.Conic.splitting_cover
#print axioms Surfaces.Red.Conic.extend
#print axioms Surfaces.Red.Conic.normalization_generic

#print axioms Surfaces.Red.regularCase_of_smooth_splitting_cover
#print axioms Surfaces.Red.SmoothSplittingRuling.relative
#print axioms Surfaces.Red.FiniteProjection.canonical_of_push
#print axioms Surfaces.Red.FiniteProjection.compare_lines
#print axioms Surfaces.Red.FiniteProjection.push_dual
#print axioms Surfaces.Red.TraceDuality.restrict
#print axioms Surfaces.Red.RegularSurface.trace_of_ranks

#print axioms Surfaces.Red.regularCase_of_splitting_cover_with_extension
#print axioms Surfaces.Red.SplittingRulingOver.square
#print axioms Surfaces.Red.SplittingRulingOver.constant_extension
#print axioms Surfaces.Red.RegularSurface.pairing_pullback_tower
#print axioms Surfaces.Red.regularCase_of_splitting_cover
#print axioms Surfaces.Red.SplittingRuling.square
#print axioms Surfaces.Red.SplittingRuling.relative_pairings
#print axioms Surfaces.Red.RegularSurface.pairing_pullback_finite_flat
#print axioms Surfaces.Red.regularCase_of_projective_line_bundle
#print axioms Surfaces.Red.ProjectiveLineRuling.pullback
#print axioms Surfaces.Red.ProjectiveLineFibers.canonical_twist
#print axioms Surfaces.Red.ProjectiveLineFibers.fiber_class
#print axioms Surfaces.Red.RegularSurface.effective_twist
#print axioms Surfaces.Red.regularCase_of_pullback_ruling
#print axioms Surfaces.Red.PullbackRuling.geometric
#print axioms Surfaces.Red.RegularSurface.vertical_pullback
#print axioms Surfaces.Red.regularCase_of_geometric_model
#print axioms Surfaces.Red.GeometricRuling.toTraceRuling
#print axioms Surfaces.Red.CurveDuality.exists_trace
#print axioms Surfaces.Red.regularCase_of_curve_duality
#print axioms Surfaces.Red.TraceRuling.toSectionRuling
#print axioms Surfaces.Red.CurveFormula.of_trace
#print axioms Surfaces.Red.Canonical.curve_change
#print axioms Surfaces.Red.Canonical.normalized_correction
#print axioms Surfaces.Red.Canonical.trace_divisor
#print axioms Surfaces.Red.TraceDuality.curve_degree
#print axioms Surfaces.Red.regularCase_of_separable_hypotheses
#print axioms Surfaces.Red.SeparableHypotheses.of_classification
#print axioms Surfaces.Red.ClosedFiberGeometry.reduced_over_base
#print axioms Surfaces.Red.ClosedFiberGeometry.reduced
#print axioms Surfaces.Red.ClosedFiberGeometry.resolve_change
#print axioms Surfaces.Red.RegularSurface.reduced_of_resolved_changes
#print axioms Surfaces.Red.ClassificationHypothesis.alternative
#print axioms Surfaces.Red.Model.Endpoints.alternative
#print axioms Surfaces.Red.BirationalAlternative.reduced
#print axioms Surfaces.Red.regularCase_of_separable_closure
#print axioms Surfaces.Red.RegularSurface.reduced_of_separable
#print axioms Surfaces.Red.RegularSurface.finite_of_extension_squares
#print axioms Surfaces.Red.RegularSurface.canonical_class_extension
#print axioms Surfaces.Red.RegularSurface.canonical_zero_extension
#print axioms Surfaces.Red.RegularSurface.scalar_zero
#print axioms Surfaces.Red.Curve.zero_over
#print axioms Surfaces.Red.RegularSurface.separable_extension
#print axioms Surfaces.Red.RegularSurface.scalar_constants
#print axioms Surfaces.Red.RegularSurface.scalar_regular
#print axioms Surfaces.Red.regular_tensor
#print axioms Surfaces.Red.regularCase_of_closed_fiber_geometry
#print axioms Surfaces.Red.ClosedFiberGeometry.toFiberGeometry
#print axioms Surfaces.Red.ClosedRulingFiber.toRulingFiber
#print axioms Surfaces.Red.Model.CurveRuling.contracted_of_closed_image
#print axioms Surfaces.Red.residueDegree_odd
#print axioms Surfaces.Red.residueDegree_eq_pow
#print axioms Surfaces.Red.regularCase_of_fiber_geometry
#print axioms Surfaces.Red.FiberGeometry.intersections
#print axioms Surfaces.Red.RulingFiber.section_and_vertical
#print axioms Surfaces.Red.Model.CurveRuling.isIso_iff_degree_one
#print axioms Surfaces.Red.Model.CurveRuling.contracted_of_degree_zero
#print axioms Surfaces.Red.Model.CurveRuling.weight_of_isIso
#print axioms Surfaces.Red.Model.CurveRuling.intersection_of_base
#print axioms Surfaces.Red.regularCase_of_intersection_geometry
#print axioms Surfaces.Red.IntersectionGeometry.resolve_change
#print axioms Surfaces.Red.RulingIntersections.exclude
#print axioms Surfaces.Red.FiberDegrees.horizontal
#print axioms Surfaces.Red.FiberDegrees.vertical
#print axioms Surfaces.Red.FiberDegrees.residual_zero
#print axioms Surfaces.Red.NumericalResolution.exclude
#print axioms Surfaces.Red.regularCase_of_resolution_geometry
#print axioms Surfaces.Red.ResolutionGeometry.resolve_change
#print axioms Surfaces.Red.regularCase_conditional
#print axioms Surfaces.Red.ClassificationHypothesis.reduced

#print axioms Surfaces.Red.regularCase_of_branches
#print axioms Surfaces.Red.SectionData.characteristic
#print axioms Surfaces.Red.SectionData.exclude
#print axioms Surfaces.Red.CharacteristicFive.attainable
#print axioms Surfaces.Red.RegularSurface.pairing_eq_degree
#print axioms Surfaces.Red.adjunction
#print axioms Surfaces.Red.RegularSurface.square_nonneg
#print axioms Surfaces.Red.Modification.vanish
#print axioms Surfaces.Red.RegularSurface.riemannRoch
#print axioms Surfaces.Red.Coordinates.finite_map
#print axioms Surfaces.Red.RegularSurface.coherent_finite
#print axioms Surfaces.Red.Trace.ranks
#print axioms Surfaces.Red.CurveBounds.bound
#print axioms Surfaces.Red.RegularSurface.middle_dual
#print axioms Surfaces.Red.RegularSurface.serreTheory
#print axioms Surfaces.Red.RegularSurface.serreRanks
#print axioms Surfaces.Red.RegularSurface.SerreTheory.adjunction
#print axioms Surfaces.Red.RegularSurface.polarization
#print axioms Surfaces.Red.RegularSurface.square_nonneg_of_serre
#print axioms Surfaces.Red.Modification.projection
#print axioms Surfaces.Red.birational_projection
#print axioms Surfaces.Red.Contractions.le
#print axioms Surfaces.Red.Frobenius.normalized_height
#print axioms Surfaces.Red.Frobenius.normalized_p_cartier
#print axioms Surfaces.Red.Frobenius.normalizedEquation
#print axioms Surfaces.Red.Frobenius.primePower_of_equation
#print axioms Surfaces.Red.Frobenius.HeightOne.localEquation
#print axioms Surfaces.Red.frobenius_test
#print axioms Surfaces.Red.RegularSurface.normalizedChange
#print axioms Surfaces.Red.Canonical.volume_change
#print axioms Surfaces.Red.Canonical.comparison
#print axioms Surfaces.Red.Canonical.dvr_generators
#print axioms Surfaces.Red.Canonical.relative_of_duality
#print axioms Surfaces.Red.Canonical.correction
#print axioms Surfaces.Red.Canonical.variation
#print axioms Surfaces.Red.Canonical.formula
#print axioms Surfaces.Red.Canonical.normalizedFormula
#print axioms Surfaces.Red.Canonical.pullbackFormula
#print axioms Surfaces.Red.CurveFormula.of_canonical
#print axioms Surfaces.Red.Resolution.formula_at
#print axioms Surfaces.Red.Resolution.exclude
#print axioms Surfaces.Red.MoriOutput.reduced
#print axioms Surfaces.Red.regularCase_perfect
#print axioms Surfaces.Red.regularCase_of_inputs
#print axioms Surfaces.Red.regularCase_of_extension

#print axioms Surfaces.Red.Canonical.dual_frame
#print axioms Surfaces.Red.Canonical.local_frame
#print axioms Surfaces.Red.Canonical.almost_integral
#print axioms Surfaces.Red.Canonical.exists_duality
#print axioms Surfaces.Red.Canonical.finite_formula
#print axioms Surfaces.Red.Canonical.finite_trace
#print axioms Surfaces.Red.Canonical.dual_bijection
#print axioms Surfaces.Red.Canonical.stalk_duality
#print axioms Surfaces.Red.Frobenius.extension_height
#print axioms Surfaces.Red.Canonical.finite_obstruction
#print axioms Surfaces.Red.Canonical.corrected_model
#print axioms Surfaces.Red.Canonical.finite_model
#print axioms Surfaces.Red.Exceptional.Cycle.negative
#print axioms Surfaces.Red.Exceptional.Cycle.nonnegative
#print axioms Surfaces.Red.RegularSurface.minimal_degree
#print axioms Surfaces.Red.Resolution.negative_definite
#print axioms Surfaces.Red.Resolution.unique_coefficients
#print axioms Surfaces.Red.Resolution.discrepancy_nonneg
#print axioms Surfaces.Red.Blowdown.lift
#print axioms Surfaces.Red.Blowdown.projection
#print axioms Surfaces.Red.Blowdown.discrepancy
#print axioms Surfaces.Red.Blowdown.step
#print axioms Surfaces.Red.Modification.bijective
#print axioms Surfaces.Red.Model.Step.anticanonical
#print axioms Surfaces.Red.Model.run_nef
#print axioms Surfaces.Red.Model.Step.raise
#print axioms Surfaces.Red.Model.rank_bound
#print axioms Surfaces.Red.Model.terminate
#print axioms Surfaces.Red.SectionRuling.square
#print axioms Surfaces.Red.SectionRuling.reduced
#print axioms Surfaces.Red.point_excluded
#print axioms Surfaces.Red.Model.Step.push_ne
#print axioms Surfaces.Red.Model.Step.push_nef
#print axioms Surfaces.Red.Model.transport
#print axioms Surfaces.Red.Model.Transform.effective
#print axioms Surfaces.Red.Model.Lift.correction
#print axioms Surfaces.Red.Model.Resolved.exclude
#print axioms Surfaces.Red.Model.Endpoints.reduced
#print axioms Surfaces.Red.small_tensor
#print axioms Surfaces.Red.obstruction_degree
#print axioms Surfaces.Red.regularCase_of_models

#print axioms Surfaces.Red.Canonical.evaluate
#print axioms Surfaces.Red.Canonical.glue
#print axioms Surfaces.Red.Canonical.Frame.counit
#print axioms Surfaces.Red.Canonical.relative_adjunction
#print axioms Surfaces.Red.Canonical.height_homeomorph
#print axioms Surfaces.Red.Canonical.projectionTwist
#print axioms Surfaces.Red.Canonical.twisted_adjunction
#print axioms Surfaces.Red.Canonical.acyclic
#print axioms Surfaces.Red.Canonical.top_of_adjunction
#print axioms Surfaces.Red.Canonical.global_duality
#print axioms Surfaces.Red.Canonical.Normal.sheafIsoToWeilDivisor
#print axioms Surfaces.Red.Canonical.Normal.tensorProductSheafIso
#print axioms Surfaces.Red.Canonical.canonical_divisor
#print axioms Surfaces.Red.Canonical.TopDual.over
#print axioms Surfaces.Red.Canonical.canonical_model
#print axioms Surfaces.Red.finite_exceptional
#print axioms Surfaces.Red.finite_of_no_exceptional
#print axioms Surfaces.Red.exists_exceptional
#print axioms Surfaces.Red.exceptionalCount_lt
#print axioms Surfaces.Red.modification_of_triangle
#print axioms Surfaces.Red.Desingularization.exists_minimal
#print axioms Surfaces.Red.Canonical.nonzero_member
#print axioms Surfaces.Red.Modification.iso_near
#print axioms Surfaces.Red.Modification.unique_prime
#print axioms Surfaces.Red.Modification.strictPrime_image
#print axioms Surfaces.Red.Modification.strict_injective
#print axioms Surfaces.Red.Modification.strict_coeff
#print axioms Surfaces.Red.Modification.strict_zero
#print axioms Surfaces.Red.Modification.strict_effective
#print axioms Surfaces.Red.Curve.finite_of_not_closed
#print axioms Surfaces.Red.Curve.lift_normal
#print axioms Surfaces.Red.Curve.same_degree
#print axioms Surfaces.Red.Curve.degree
#print axioms Surfaces.Red.Curve.projection
#print axioms Surfaces.Red.Curve.pullback_zero
#print axioms Surfaces.Red.RegularSurface.factor_base
#print axioms Surfaces.Red.RegularSurface.degree_zero
#print axioms Surfaces.Red.RegularSurface.resolution_degree
#print axioms Surfaces.Red.Modification.bijective_sections
#print axioms Surfaces.Red.Modification.transport_ratio
#print axioms Surfaces.Red.Modification.rational_scalar
#print axioms Surfaces.Red.Modification.pullback_generator
#print axioms Surfaces.Red.Modification.equation_generator
#print axioms Surfaces.Red.Modification.order_of_generator
#print axioms Surfaces.Red.Modification.total_orders
#print axioms Surfaces.Red.Modification.pullback_coeff
#print axioms Surfaces.Red.Modification.pullback_of_coeff
#print axioms Surfaces.Red.Modification.cartier_pullback
#print axioms Surfaces.Red.Modification.cartier_representative
#print axioms Surfaces.Red.Modification.move_cartier
#print axioms Surfaces.Red.Modification.closed_of_not_strict
#print axioms Surfaces.Red.Modification.exceptional_part
#print axioms Surfaces.Red.Modification.strict_coefficient
#print axioms Surfaces.Red.Exceptional.partition
#print axioms Surfaces.Red.Exceptional.connected
#print axioms Surfaces.Red.Exceptional.disjoint_entry
#print axioms Surfaces.Red.Exceptional.part_on
#print axioms Surfaces.Red.Exceptional.part_out
#print axioms Surfaces.Red.Exceptional.rest_mem
#print axioms Surfaces.Red.Exceptional.pairing_part
#print axioms Surfaces.Red.Exceptional.orthogonal
#print axioms Surfaces.Red.Exceptional.row_eq_sum
#print axioms Surfaces.Red.Exceptional.fresh_prime
#print axioms Surfaces.Red.Exceptional.through_point
#print axioms Surfaces.Red.Exceptional.meeting_prime
#print axioms Surfaces.Red.Exceptional.contracted
#print axioms Surfaces.Red.Exceptional.pullback_effective
#print axioms Surfaces.Red.Exceptional.outside
#print axioms Surfaces.Red.Exceptional.exceptional_difference
#print axioms Surfaces.Red.Exceptional.cycle_divisor
#print axioms Surfaces.Red.Exceptional.positive_of_connected
#print axioms Surfaces.Red.Exceptional.Cycle.diagonal_negative
#print axioms Surfaces.Red.Exceptional.cycle_of_divisor
#print axioms Surfaces.Red.Exceptional.component_cycle
#print axioms Surfaces.Red.Exceptional.negative_definite
#print axioms Surfaces.Red.Exceptional.self_negative
#print axioms Surfaces.Red.Exceptional.part_negative
#print axioms Surfaces.Red.Exceptional.square_negative
#print axioms Surfaces.Red.Model.blocks
#print axioms Surfaces.Red.Model.StrictLift.lift
#print axioms Surfaces.Red.Curve.regular_of_degree
#print axioms Surfaces.Red.Curve.constant_base
#print axioms Surfaces.Red.Curve.line_of_degree
#print axioms Surfaces.Red.RegularSurface.first_kind_iff
#print axioms Surfaces.Red.RegularSurface.exceptional_restriction
#print axioms Surfaces.Red.RegularSurface.supporting_divisor
#print axioms Surfaces.Red.RegularSurface.extend_step
#print axioms Surfaces.Red.RegularSurface.extend_sections
#print axioms Surfaces.Red.RegularSurface.supporting_sections
#print axioms Surfaces.Red.Serre.good_prime
#print axioms Surfaces.Red.Serre.good_ideal
#print axioms Surfaces.Red.Serre.good_section
#print axioms Surfaces.Red.Serre.kill_boundary
#print axioms Surfaces.Red.Serre.kill_cover
#print axioms Surfaces.Red.Serre.vanish_min
#print axioms Surfaces.Red.Serre.affine_vanishing
#print axioms Surfaces.Red.Serre.vanishing
#print axioms Surfaces.Red.RegularSurface.middle_vanishing
#print axioms Surfaces.Red.RegularSurface.supporting_powers
#print axioms Surfaces.Red.Ample.common_exponent
#print axioms Surfaces.Red.Coordinates.Ratios.charts
#print axioms Surfaces.Red.LinearSystem.lifting_section
#print axioms Surfaces.Red.LinearSystem.cut
#print axioms Surfaces.Red.LinearSystem.finite_image
#print axioms Surfaces.Red.LinearSystem.quasi
#print axioms Surfaces.Red.LinearSystem.away
#print axioms Surfaces.Red.LinearSystem.functions
#print axioms Surfaces.Red.LinearSystem.normalize
#print axioms Surfaces.Red.LinearSystem.project
#print axioms Surfaces.Red.LinearSystem.coordinates
#print axioms Surfaces.Red.LinearSystem.contract_chart
#print axioms Surfaces.Red.LinearSystem.contract
#print axioms Surfaces.Red.LinearSystem.Image.prime_ideal
#print axioms Surfaces.Red.LinearSystem.Image.maximal
#print axioms Surfaces.Red.LinearSystem.Image.generators
#print axioms Surfaces.Red.LinearSystem.castelnuovo
#print axioms Surfaces.Red.LinearSystem.chart_constants
#print axioms Surfaces.Red.LinearSystem.conormal_rank
#print axioms Surfaces.Red.LinearSystem.conormal_kernel
#print axioms Surfaces.Red.LinearSystem.first_order
#print axioms Surfaces.Red.LinearSystem.square_le
#print axioms Surfaces.Red.LinearSystem.castelnuovo_of_square
#print axioms Surfaces.Red.LinearSystem.extend_class
#print axioms Surfaces.Red.LinearSystem.splits
#print axioms Surfaces.Red.LinearSystem.chart_splits
#print axioms Surfaces.Red.LinearSystem.divide_square
#print axioms Surfaces.Red.LinearSystem.patch_products
#print axioms Surfaces.Red.LinearSystem.square_of_pair
#print axioms Surfaces.Red.LinearSystem.tensor_locus
#print axioms Surfaces.Red.LinearSystem.chart_basic
#print axioms Surfaces.Red.LinearSystem.coordinate_pair
#print axioms Surfaces.Red.LinearSystem.conormal_pair
#print axioms Surfaces.Red.LinearSystem.lift_pair
#print axioms Surfaces.Red.LinearSystem.chart_pair
#print axioms Surfaces.Red.LinearSystem.basic_iso
#print axioms Surfaces.Red.LinearSystem.Image.shrink
#print axioms Surfaces.Red.LinearSystem.square_chart
#print axioms Surfaces.Red.RegularSurface.castelnuovo
#print axioms Surfaces.Red.Modification.contraction
#print axioms Surfaces.Red.Modification.right_factor
#print axioms Surfaces.Red.Modification.descend
#print axioms Surfaces.Red.Desingularization.Minimal.isIso_of_constant
#print axioms Surfaces.Red.Desingularization.Minimal.no_contraction
#print axioms Surfaces.Red.ContractionMap.closed
#print axioms Surfaces.Red.ContractionMap.fibres
#print axioms Surfaces.Red.ContractionMap.modification
#print axioms Surfaces.Red.ContractionMap.regular
#print axioms Surfaces.Red.Desingularization.Minimal.exclude_first_kind
#print axioms Surfaces.Red.Desingularization.Minimal.strictLift
#print axioms Surfaces.Red.Desingularization.Minimal.geometry
#print axioms Surfaces.Red.Desingularization.Minimal.no_first_kind
#print axioms Surfaces.Red.Desingularization.Minimal.geometry_of_comparisons
#print axioms Surfaces.Red.Desingularization.resolved
#print axioms Surfaces.Red.regularCase_of_resolutions

#print axioms Surfaces.Red.RegularSurface.curve_prime
#print axioms Surfaces.Red.RegularSurface.test_of_pairing_zero
#print axioms Surfaces.Red.RegularSurface.numerical_pullback
#print axioms Surfaces.Red.RegularSurface.numerical_evaluation
#print axioms Surfaces.Red.RegularSurface.finite_of_tests
#print axioms Surfaces.Red.RegularSurface.coeff_support
#print axioms Surfaces.Red.RegularSurface.prime_transform
#print axioms Surfaces.Red.RegularSurface.detect_prime
#print axioms Surfaces.Red.RegularSurface.finite_of_prime_images
#print axioms Surfaces.Red.RegularSurface.finite_resolution
#print axioms Surfaces.Red.Curve.positive_over
#print axioms Surfaces.Red.RegularSurface.geometric_curve
#print axioms Surfaces.Red.dual_finite_of_powers
#print axioms Surfaces.Red.finite_of_kernel
#print axioms Surfaces.Red.RegularSurface.geometric_test
#print axioms Surfaces.Red.RegularSurface.finite_of_power_classes
#print axioms Surfaces.Red.power_representatives
#print axioms Surfaces.Red.RegularSurface.finite_of_geometric_squares
#print axioms Surfaces.Red.RegularSurface.finite_witness_resolution
#print axioms Surfaces.Red.regularCase_of_geometric_squares

#print axioms Surfaces.Red.Kummer.epi_square
#print axioms Surfaces.Red.Kummer.shortExact
#print axioms Surfaces.Red.Kummer.boundary_eq_zero_iff
#print axioms Surfaces.Red.Kummer.ker_boundary
#print axioms Surfaces.Red.Kummer.quotientEmbedding
#print axioms Surfaces.Red.Kummer.finite_squares
#print axioms Surfaces.Red.Kummer.two_isUnit
#print axioms Surfaces.Red.RegularSurface.geometric_squares_of_kummer
#print axioms Surfaces.Red.geometric_squares_of_etale

#print axioms Surfaces.Red.Kummer.Resize.classes
#print axioms Surfaces.Red.Kummer.torsorEquiv
#print axioms Surfaces.Red.Kummer.frameClass_surjective_iff
#print axioms Surfaces.Red.Kummer.add_of_pairing
#print axioms Surfaces.Red.Kummer.torsorEquiv_pair
#print axioms Surfaces.Red.Kummer.pair_map
#print axioms Surfaces.Red.Kummer.pair_smul
#print axioms Surfaces.Red.Kummer.frameClass_mul
#print axioms Surfaces.Red.Kummer.picardHom_injective
#print axioms Surfaces.Red.Kummer.picardComparison
#print axioms Surfaces.Red.Kummer.transition
#print axioms Surfaces.Red.Kummer.iso_of_transition
#print axioms Surfaces.Red.Kummer.affine_sections
#print axioms Surfaces.Red.Kummer.frameDescent_of_effective
#print axioms Surfaces.Red.geometric_squares_of_effective_units

#print axioms Surfaces.Red.Kummer.datum
#print axioms Surfaces.Red.Kummer.relation
#print axioms Surfaces.Red.Kummer.realized_of_compatible
#print axioms Surfaces.Red.Kummer.realized_of_descent
#print axioms Surfaces.Red.Kummer.realized_spec
#print axioms Surfaces.Red.Kummer.realized_openCover
#print axioms Surfaces.Red.Kummer.restrictTorsor
#print axioms Surfaces.Red.Kummer.spec_section
#print axioms Surfaces.Red.Kummer.frames_of_cover
#print axioms Surfaces.Red.Kummer.frameDescent
#print axioms Surfaces.Red.Kummer.etalePicard
#print axioms Surfaces.Red.Kummer.picardHom_surjective
#print axioms Surfaces.Red.Kummer.Symbols.exists_torsor
#print axioms Surfaces.Red.Kummer.effectiveUnits
#print axioms Surfaces.Red.geometric_squares_of_finite_H2

#print axioms Surfaces.Red.Kummer.smallSiteEquiv
#print axioms Surfaces.Red.Kummer.locally_sign
#print axioms Surfaces.Red.Kummer.rootsIso
#print axioms Surfaces.Red.Kummer.modTwoEquiv
#print axioms Surfaces.Red.Kummer.finite_H2_iff
#print axioms Surfaces.Red.Kummer.H2_double
#print axioms Surfaces.Red.Kummer.finite_H2_iff_finiteDimensional
#print axioms Surfaces.Red.Kummer.finite_H2_point
#print axioms Surfaces.Red.Kummer.finite_H2_affine
#print axioms Surfaces.Red.Kummer.boundaryRange
#print axioms Surfaces.Red.Kummer.finite_H2_iff_picard_brauer
#print axioms Surfaces.Red.NormalizedChange.surjective
#print axioms Surfaces.Red.NormalizedChange.dimension
#print axioms Surfaces.Red.NormalizedChange.ample
#print axioms Surfaces.Red.Kummer.picardModTwo
#print axioms Surfaces.Red.geometric_squares_of_surface_modTwo
#print axioms Surfaces.Red.Kummer.finiteDoubles_iff_range
#print axioms Surfaces.Red.Kummer.restrictedCycle_kernel_finite
#print axioms Surfaces.Red.Kummer.finite_image_iff_restricted
#print axioms Surfaces.Red.Kummer.finite_image_iff_divisibleOpen
#print axioms Surfaces.Red.Kummer.picard_fg_of_factorial_chart
#print axioms Surfaces.Red.Kummer.finite_image_of_factorial_chart
#print axioms Surfaces.Red.Kummer.finite_picard_iff_affine
#print axioms Surfaces.Red.geometricSquares_iff_divisibleOpen
#print axioms Surfaces.Red.RegularSurface.finite_of_divisibleOpen
#print axioms Surfaces.Red.geometric_squares_of_factorial_chart
#print axioms Surfaces.Red.Kummer.regular_separable
#print axioms Surfaces.Red.Kummer.geometric_stalks
#print axioms Surfaces.Red.Kummer.odd_cartier_of_stalks
#print axioms Surfaces.Red.NormalizedChange.oddCartier
#print axioms Surfaces.Red.Kummer.picardChowTwo
#print axioms Surfaces.Red.Kummer.restrictedChowTwo
#print axioms Surfaces.Red.Kummer.finite_picard_iff_chow
#print axioms Surfaces.Red.Kummer.finite_picard_iff_smooth
#print axioms Surfaces.Red.geometricDivisibleOpen_iff_smooth_chart
#print axioms Surfaces.Red.geometric_squares_of_smooth_affine
#print axioms Surfaces.Red.Kummer.Restriction.kernel_finite
#print axioms Surfaces.Red.Kummer.prime_class_zero
#print axioms Surfaces.Red.Kummer.finite_picard_iff_localization
#print axioms Surfaces.Red.Kummer.GoodPencil.finite_iff
#print axioms Surfaces.Red.Kummer.generic_finite_type
#print axioms Surfaces.Red.Kummer.generic_dedekind
#print axioms Surfaces.Red.Kummer.GoodPencil.classGroup_iff
#print axioms Surfaces.Red.Kummer.curve_classes_of_odd_cover
#print axioms Surfaces.Red.Kummer.GoodPencil.finite_of_odd_pid_cover
#print axioms Surfaces.Red.Kummer.plane_finite
#print axioms Surfaces.Red.geometric_squares_of_pencils

#print axioms Surfaces.Red.Kummer.finite_bad_cancellation
#print axioms Surfaces.Red.Kummer.fiber_contraction
#print axioms Surfaces.Red.Kummer.GoodPencil.of_away
#print axioms Surfaces.Red.Kummer.GoodPencil.localize
#print axioms Surfaces.Red.Kummer.cylinder_pencil
#print axioms Surfaces.Red.Kummer.pencil_of_cylinder
#print axioms Surfaces.Red.Kummer.generic_smooth
#print axioms Surfaces.Red.Kummer.dimension_etale
#print axioms Surfaces.Red.Kummer.plane_chart
#print axioms Surfaces.Red.Kummer.fiber_embedding
#print axioms Surfaces.Red.Kummer.prime_map_of_domain_fiber
#print axioms Surfaces.Red.Kummer.line_prime
#print axioms Surfaces.Red.Kummer.prime_line_of_domain_fiber
#print axioms Surfaces.Red.Kummer.choose_slope
#print axioms Surfaces.Red.Kummer.line_nonempty
#print axioms Surfaces.Red.Kummer.line_reduced
#print axioms Surfaces.Red.Kummer.prime_line_of_idempotents
#print axioms Surfaces.Red.Kummer.LineFibers.parallel
#print axioms Surfaces.Red.Kummer.ParallelLines.pencil
#print axioms Surfaces.Red.Kummer.ParallelLines.openPencils
#print axioms Surfaces.Red.Kummer.LineFibers.pencil
#print axioms Surfaces.Red.Kummer.LineFibers.openPencils
#print axioms Surfaces.Red.Kummer.ParallelLines.direction
#print axioms Surfaces.Red.Kummer.series_zero
#print axioms Surfaces.Red.Kummer.series_change
#print axioms Surfaces.Red.Kummer.series_descent
#print axioms Surfaces.Red.Kummer.descend_factor
#print axioms Surfaces.Red.Kummer.constant_factor
#print axioms Surfaces.Red.Kummer.map_at_zero
#print axioms Surfaces.Red.Kummer.irreducible_lift
#print axioms Surfaces.Red.Kummer.swap_coeff
#print axioms Surfaces.Red.Kummer.swap_map
#print axioms Surfaces.Red.Kummer.factor_bound
#print axioms Surfaces.Red.Kummer.pack_coeffs
#print axioms Surfaces.Red.Kummer.point_ext
#print axioms Surfaces.Red.Kummer.pack_monic
#print axioms Surfaces.Red.Kummer.FactorAt.map
#print axioms Surfaces.Red.Kummer.pack_factors
#print axioms Surfaces.Red.Kummer.factorScalars_finite
#print axioms Surfaces.Red.Kummer.lift_scalars
#print axioms Surfaces.Red.Kummer.FactorAt.finiteType
#print axioms Surfaces.Red.Kummer.range_contains_open
#print axioms Surfaces.Red.Kummer.DenseIrreducible.exclude
#print axioms Surfaces.Red.Kummer.DenseIrreducible.spread
#print axioms Surfaces.Red.Kummer.planeMap_x
#print axioms Surfaces.Red.Kummer.planeMap_y
#print axioms Surfaces.Red.Kummer.planeMap_c
#print axioms Surfaces.Red.Kummer.plane_ext
#print axioms Surfaces.Red.Kummer.radial_zero
#print axioms Surfaces.Red.Kummer.py_sub_ne
#print axioms Surfaces.Red.Kummer.radial_inverse
#print axioms Surfaces.Red.Kummer.monic_irr_of_map
#print axioms Surfaces.Red.Kummer.radial_irr
#print axioms Surfaces.Red.Kummer.moving_generic
#print axioms Surfaces.Red.Kummer.slope_injection
#print axioms Surfaces.Red.Kummer.nonzero_at
#print axioms Surfaces.Red.Kummer.dense_radial
#print axioms Surfaces.Red.Kummer.separable_certificate
#print axioms Surfaces.Red.Kummer.lineSub_eq
#print axioms Surfaces.Red.Kummer.general_irreducible
#print axioms Surfaces.Red.Kummer.parallel_irreducible
#print axioms Surfaces.Red.Kummer.line_quotient
#print axioms Surfaces.Red.Kummer.line_residue_irr
#print axioms Surfaces.Red.Kummer.fiber_polynomial
#print axioms Surfaces.Red.Kummer.fiber_idempotent
#print axioms Surfaces.Red.Kummer.generator_derivative
#print axioms Surfaces.Red.Kummer.general_line_nonempty
#print axioms Surfaces.Red.Kummer.line_fibers
#print axioms Surfaces.Red.Kummer.parallel_lines
#print axioms Surfaces.Red.Kummer.global_coordinates
#print axioms Surfaces.Red.Kummer.global_plane_chart
#print axioms Surfaces.Red.Kummer.global_pencil
#print axioms Surfaces.Red.Kummer.surface_pencils
#print axioms Surfaces.Red.Kummer.SurfacePencils.openPencils
#print axioms Surfaces.Red.Kummer.exceptional_powers
#print axioms Surfaces.Red.Kummer.OpenPencils.finite
#print axioms Surfaces.Red.Kummer.affine_of_regular_rings
#print axioms Surfaces.Red.Kummer.pair_power
#print axioms Surfaces.Red.Kummer.OddPowers.classes
#print axioms Surfaces.Red.Kummer.OddPowers.finite_classes
#print axioms Surfaces.Red.Kummer.odd_normalization
#print axioms Surfaces.Red.Kummer.SeparableClasses.finite_normalization
#print axioms Surfaces.Red.Kummer.SeparableClasses.finite_cover
#print axioms Surfaces.Red.Kummer.curve_normalization
#print axioms Surfaces.Red.Kummer.CurveClasses.separable
#print axioms Surfaces.Red.Kummer.curve_classes_iff_separable
#print axioms Surfaces.Red.geometric_squares_of_open_pencils
#print axioms Surfaces.Red.geometric_squares_of_parallel_lines
#print axioms Surfaces.Red.geometric_squares_of_line_fibers

#print axioms Surfaces.Red.geometric_squares_of_curve_classes
#print axioms Surfaces.Red.geometric_squares_of_separable_classes

-- Check both directions so that stale build products cannot hide a missing source.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut sources : NameSet := {}
  for file in ← System.FilePath.walkDir "Surfaces/Red" do
    if file.extension != some "lean" then continue
    let mod ← moduleNameOfFileName file none
    unless (env.getModuleIdx? mod).isSome do
      throwError "{file} is missing from the public import Surfaces"
    sources := sources.insert mod
  let label := fun n : Name ↦ reprStr (n.replacePrefix `Surfaces.Red .anonymous).toString
  let mut graph := "digraph Red {\n  rankdir=LR;\n  node [shape=box];\n"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Surfaces.Red).isPrefixOf mod do continue
    unless sources.contains mod do
      throwError "Imported {mod} has no source under Surfaces/Red"
    graph := graph ++ s!"  {label mod};\n"
    for dep in data.imports do
      if (`Surfaces.Red).isPrefixOf dep.module then
        graph := graph ++ s!"  {label mod} -> {label dep.module};\n"
  IO.FS.writeFile ".lake/build/red-imports.dot" (graph ++ "}\n")
  logInfo m!"Checked coverage of {sources.size} Red modules."

-- Include generated declarations, as in the separate Red61 audit.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`Surfaces.Red).isPrefixOf mod do continue
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    count := count + 1
  if count == 0 then throwError "No red declarations found"
  logInfo m!"Checked {count} declarations in Surfaces.Red."
