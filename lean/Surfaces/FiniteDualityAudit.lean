import Surfaces.Eff
import TauCeti.Algebra.Category.ModuleCat.CoextendScalars
import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Tilde.InternalHom
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Gluing
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # FD1–FD8. Reuse and compatibility checks for the finite duality note

This standalone audit checks the installed APIs without adding assumptions
to the surface theorems. The finite trace test isolates the cohomological step.
-/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Scheme.Modules
universe u

-- §§1–2. Restriction has the required right adjoint. Verify its counit on elements.
#check ModuleCat.restrictCoextendScalarsAdj
#check ModuleCat.CoextendScalars.smul_apply
#check ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction_hom_apply_apply
#check ModuleCat.RestrictionCoextensionAdj.HomEquiv.toRestriction_hom_apply
#check ModuleCat.coextendScalars_map_shortExact
#check ModuleCat.restrictScalarsComp'
#check CategoryTheory.Adjunction.rightAdjointUniq

example {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (M : ModuleCat.{u} A)
    (g : (ModuleCat.coextendScalars f).obj M) :
    ((ModuleCat.restrictCoextendScalarsAdj f).counit.app M) g = g (1 : B) := rfl

-- The two distinct hypotheses in the Hom base change statement.
#check Module.FinitePresentation.isLocalizedModule_mapExtendScalars
#check Module.FinitePresentation.isBaseChange_map
#check LinearMap.isBaseChange_baseChangeHom
#check IsBaseChange.linearMapLeftRight_of_projective
#check IsBaseChange.linearMapLeftRightHom_comp_apply

-- Affine sheafification, pushforward and gluing.
#check tildeRestrictScalarsIsoPushforward
#check tildeIhomIso
#check isQuasicoherent_ihom_of_isFinitePresentation
#check TauCeti.ModulesGlueData.restrictGluedIso
#check Scheme.Modules.isFinitePresentation_pushforward_of_isFinite
#check Scheme.Modules.isIso_pushforwardBaseChange_app

-- §3. Check the scope of existing project results separately.
#check Canonical.finite_trace
#check Canonical.relative_adjunction
#check DualizingAt.adjunction
#check trace_iso_unique
#check Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsAffineHom

-- §§4–6. Perfect pairings, actions and applications.
#check RootAlgebra.residue_perfect
#check RootAlgebra.residue_preserved_iff
#check RootAlgebra.residue_transport
#check CyclicCover.Graded.canonical
#check biIntegral
#check BiIntegral.conjugation
#check FiniteTorsor.action_iff_weight
#check FiniteFrameDuality.comparison
#check SplitDuality.change
#check Binary.MonogenicDuality.fixed
#check Binary.Model.eigen_of_fiber
#check canonical_character_descent_of_finite_order
#check example_8_4

namespace FiniteDualityAudit

open scoped TensorProduct

/-- Both Hom base change theorems give this evaluation identity at 1.
This checks the underlying S-linear comparison, before transport of the B-action. -/
theorem base_change_test {A S B M : Type u} [CommRing A] [CommRing S] [CommRing B]
    [Algebra A S] [Algebra A B] [AddCommGroup M] [Module A M]
    (h : IsBaseChange S (LinearMap.baseChangeHom A S B M)) (φ : B →ₗ[A] M) (s : S) :
    h.equiv (s ⊗ₜ[A] φ) (1 ⊗ₜ[A] (1 : B)) = s ⊗ₜ[A] φ 1 := by
  rw [h.equiv_tmul, LinearMap.smul_apply]
  change s • φ.baseChange S ((1 : S) ⊗ₜ[A] (1 : B)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

#print axioms base_change_test

/-- Test Proposition 2.1 for associated sheaves on affine schemes.
This is an objectwise equivalence. Gluing it requires naturality on overlaps. -/
noncomputable def affine_test {A B : CommRingCat.{u}} (f : A ⟶ B)
    (M : ModuleCat.{u} A) (N : ModuleCat.{u} B) :
    (tilde N ⟶ tilde ((ModuleCat.coextendScalars f.hom).obj M)) ≃
      ((pushforward (Spec.map f)).obj (tilde N) ⟶ tilde M) :=
  (tilde.fullyFaithfulFunctor (R := B)).homEquiv.symm.trans <|
    ((ModuleCat.restrictCoextendScalarsAdj f.hom).homEquiv N M).symm.trans <|
      (tilde.fullyFaithfulFunctor (R := A)).homEquiv.trans <|
        Iso.homCongr (tildeRestrictScalarsIsoPushforward f N) (Iso.refl _)

#print axioms affine_test

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] {n : ℕ}

/-- The finite map need not be a homeomorphism. We still require the
sheaf counit and its adjunction property on finitely presented objects. -/
theorem finite_trace_test (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f]
    [IsLocallyNoetherian X] {W : X.Modules} (can : DualizingAt k X n W)
    {R : Y.Modules} [R.IsFinitePresentation] (t : (pushforward f).obj R ⟶ W)
    (bij : ∀ (M : Y.Modules) [M.IsFinitePresentation],
      Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ t)) :
    DualizingAt k Y n R := by
  obtain ⟨tr, ht⟩ := can
  exact ⟨FiniteDuality.inducedTrace f t tr,
    FiniteDuality.inducedTrace_represents f t bij (tr := tr) ht⟩

#print axioms finite_trace_test

end FiniteDualityAudit

namespace FiniteDualityAudit

-- FD2. Exercise the bundled algebra actions from an importing module.
attribute [local instance low] Coextension.action Coextension.tower
  TauCeti.CentralBaseChange.module

open scoped TensorProduct

variable {A B S M N : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [CommRing S] [Algebra A S] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

example [Module.Finite A B] [Module.Projective A B] (r : S ⊗[A] B)
    (z : S ⊗[A] (B →ₗ[A] M)) :
    Coextension.projective A B S M (r • z) = r • Coextension.projective A B S M z :=
  map_smul _ _ _

example [Module.FinitePresentation A B] [Module.Flat A S] (g : M →ₗ[A] N)
    (z : S ⊗[A] (B →ₗ[A] M)) :
    Coextension.flat A B S N ((LinearMap.llcomp A B M N g).baseChange S z) =
      (g.baseChange S).comp (Coextension.flat A B S M z) :=
  Coextension.natural g z

example [Module.FinitePresentation A B] (p : Submonoid A) [IsLocalization p S]
    (z : S ⊗[A] (B →ₗ[A] M)) :
    Coextension.localization A B S M p z 1 =
      (Coextension.counit A B M).baseChange S z :=
  Coextension.counit_compare z

example [Module.FinitePresentation A B] (a : A) (φ : B →ₗ[A] M)
    (s t : Localization.Away a) (b : B) :
    Coextension.localization A B (Localization.Away a) M (Submonoid.powers a)
      (s ⊗ₜ φ) (t ⊗ₜ b) = (s * t) ⊗ₜ[A] φ b :=
  Coextension.compare_apply s t φ b

#print axioms Surfaces.Eff.Coextension.projective
#print axioms Surfaces.Eff.Coextension.flat
#print axioms Surfaces.Eff.Coextension.localization
#print axioms Surfaces.Eff.Coextension.natural
#print axioms Surfaces.Eff.Coextension.counit_compare
#print axioms Surfaces.Eff.Coextension.identity
#print axioms Surfaces.Eff.Coextension.trans
#print axioms Surfaces.Eff.Coextension.moduleCat_counit
#print axioms Surfaces.Eff.Coextension.moduleCat_natural

end FiniteDualityAudit

namespace FiniteDualityAudit

open Surfaces.Eff.FiniteDuality

/-- Proposition 2.1 on a quasi-compact separated target. Test the exact Hom
bijection used by the trace argument on finitely presented sources. -/
theorem global_test {X Y : Scheme.{u}} [CompactSpace X] [X.IsSeparated]
    (f : Y ⟶ X) [IsFinite f] (W : X.Modules) :
    ∃ R : Y.Modules, R.IsQuasicoherent ∧
      ∃ t : (pushforward f).obj R ⟶ W, ∀ (M : Y.Modules) [M.IsFinitePresentation],
        Function.Bijective (fun b : M ⟶ R ↦ (pushforward f).map b ≫ t) := by
  have := quasiSeparatedSpace_of_quasiSeparated f
  exact ⟨dual f W (affineCover X), dual_qc f (affineCover X) W, counit f W (affineCover X),
    fun M _ ↦ bijective f W (affineCover X) M⟩

#print axioms global_test
#print axioms Surfaces.Eff.FiniteDuality.adjunction
#print axioms Surfaces.Eff.FiniteDuality.adjunction_counit
#print axioms Surfaces.Eff.FiniteDuality.counit_apply

end FiniteDualityAudit

namespace FiniteDualityAudit

open Surfaces.Eff.FiniteDuality

/-- The trace test now takes the actual finite dual and its counit.
No separate adjunction or coherence hypothesis upstairs is needed. -/
theorem coherent_trace_test {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [CompactSpace X] [X.IsSeparated]
    [IsLocallyNoetherian X] (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f]
    {n : ℕ} {W : X.Modules} [W.IsFinitePresentation] (can : DualizingAt k X n W) :
    ∃ R : Y.Modules, R.IsFinitePresentation ∧ DualizingAt k Y n R := by
  have := quasiSeparatedSpace_of_quasiSeparated f
  have := dual_fp f W (affineCover X)
  exact ⟨dual f W (affineCover X), this, dualizing f (affineCover X) can⟩

#print axioms Surfaces.Eff.FiniteDuality.pushforwardIso
#print axioms Surfaces.Eff.FiniteDuality.chartEquiv
#print axioms Surfaces.Eff.FiniteDuality.dual_fp
#print axioms coherent_trace_test

end FiniteDualityAudit

namespace FiniteDualityAudit

open Surfaces.Eff.FiniteDuality

section BaseChange

open MonoidalCategory

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X} {p : Y' ⟶ Y}
  (H : IsPullback p f' f g) [IsFinite f] [IsFinite f']
  [IsLocallyNoetherian X] [IsLocallyNoetherian X']
  [QuasiSeparatedSpace Y] [QuasiSeparatedSpace Y'] (D : Cover X) (D' : Cover X')
  (W : X.Modules) [W.IsQuasicoherent]

include H in
/-- Test both base change regimes with the actual square of counits. -/
theorem base_change_counit_test (h : Flat g ∨ (Flat f ∧ LocallyOfFinitePresentation f)) :
    ∃ a : (pullback p).obj (dual f W D) ≅ dual f' ((pullback g).obj W) D',
      (pushforwardBaseChange H.toCommSq).app (dual f W D) ≫ (pushforward f').map a.hom ≫
        counit f' ((pullback g).obj W) D' = (pullback g).map (counit f W D) := by
  have : (algebraSheaf f).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (𝟙_ Y.Modules)
  have : (algebraSheaf f').IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f' (𝟙_ Y'.Modules)
  have ok : Flat g ∨ (algebraSheaf f).IsLocallyFree := by
    rcases h with h | ⟨hf, hp⟩
    · exact .inl h
    · exact .inr (isLocallyFree_pushforward f (𝟙_ Y.Modules))
  exact ⟨baseChangeIso H D' D W ok, baseChange_counit H D' D W ok⟩

end BaseChange

#print axioms base_change_counit_test
#print axioms Surfaces.Eff.FiniteDuality.inducedTrace_smul
#print axioms Surfaces.Eff.FiniteDuality.canonical_iso_unique
#print axioms Surfaces.Eff.FiniteDuality.canonicalTrace_spec
#print axioms Surfaces.Eff.FiniteDuality.canonicalTrace_unique
#print axioms Surfaces.Eff.FiniteDuality.transport_unique
#print axioms Surfaces.Eff.FiniteDuality.transport_trace

end FiniteDualityAudit

namespace FiniteDualityAudit

open scoped TensorProduct
open Surfaces.Eff.FixedDual

attribute [local instance low] Surfaces.Eff.Coextension.action

/-- All multiples of the extended generator transform equivariantly, even
over a nonreduced test ring. -/
theorem generator_test {k R A : Type u} [Field k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Module.Finite k A] {f : A →ₗ[k] k}
    (hf : f.IsFrobeniusFunctional) {p : WithConv (A →ₐ[k] R ⊗[k] A)}
    (hp : PreservesForm f p) :
    ∃ σ : R ⊗[k] A ≃ₐ[R] R ⊗[k] A, (∀ a, σ (1 ⊗ₜ[k] a) = p.ofConv a) ∧
      ∀ b : R ⊗[k] A, pull σ (b • form R f) = σ b • form R f := by
  obtain ⟨σ, he, h⟩ := lift_preserving hf hp
  exact ⟨σ, he, (equivariant_iff σ _).mpr h⟩

#print axioms generator_test
#print axioms Surfaces.Eff.FixedDual.Perfect.generator
#print axioms Surfaces.Eff.FixedDual.tensor_pull
#print axioms Surfaces.Eff.FixedDual.compare_pull
#print axioms Surfaces.Eff.FixedDual.counit
#print axioms Surfaces.Eff.PairingFrames.toSplitDuality
#print axioms Surfaces.Eff.canonical_character_descent_of_pairing
#print axioms Surfaces.Eff.canonical_character_descent_of_finite_order

end FiniteDualityAudit

-- FD6. The scheme construction, the change of coordinates, and the final
-- theorem must all be free of additional axioms.
#print axioms Surfaces.Eff.FiniteDuality.specGenerator
#print axioms Surfaces.Eff.FiniteDuality.generatedIso
#print axioms Surfaces.Eff.SplitChart.canonical
#print axioms Surfaces.Eff.AffineTest.value_transport
#print axioms Surfaces.Eff.FiniteTorsor.canonicalPairing
#print axioms Surfaces.Eff.FiniteTorsor.pairingOfLink_chart
#print axioms Surfaces.Eff.FiniteTorsor.inducedAction_eq
#print axioms Surfaces.Eff.canonical_character_descent_independent
#print axioms Surfaces.Eff.FiniteTorsor.action_unique
#print axioms Surfaces.Eff.FiniteTorsor.action_eq_of_duality
#print axioms Surfaces.Eff.canonical_order_of_torsor

-- FD7. Moving base, Čech action and the diagonal models.
#print axioms Surfaces.Eff.Binary.FiberLift.polynomial
#print axioms Surfaces.Eff.Binary.FiberLift.substitution
#print axioms Surfaces.Eff.Binary.dx_eq
#print axioms Surfaces.Eff.Binary.FiberLift.multiplier_transport
#print axioms Surfaces.Eff.Binary.gapClass_span
#print axioms Surfaces.Eff.Binary.Scaling.trace_iff
#print axioms Surfaces.Eff.Binary.Scaling.comparison
#print axioms Surfaces.Eff.Binary.Scaling.symbol
#print axioms Surfaces.Eff.FiniteTorsor.trivial_eigen
#print axioms Surfaces.Eff.Binary.Model.order_of_product
#print axioms Surfaces.Eff.example_8_4_of_products
#print axioms Surfaces.Eff.Binary.Model.comparison_cover

-- FD8. Exterior action and the conditional top cohomology calculation.
#print axioms Surfaces.Eff.LineFrame.box_res
#print axioms Surfaces.Eff.LineFrame.box_scale
#print axioms Surfaces.Eff.LineFrame.globalBox_at
#print axioms Surfaces.Eff.exteriorAction_box
#print axioms Surfaces.Eff.tensorFrames_iff_action
#print axioms Surfaces.Eff.FiniteTorsor.weight_of_class
#print axioms Surfaces.Eff.class_faithful
#print axioms Surfaces.Eff.effaceQC
#print axioms Surfaces.Eff.pullback_twice
#print axioms Surfaces.Eff.LineFrame.testClass_pull
#print axioms Surfaces.Eff.pullback_ne_of_split
#print axioms Surfaces.Eff.FiniteTorsor.invariant_of_split
#print axioms Surfaces.Eff.Binary.BoundaryProducts.weight
#print axioms Surfaces.Eff.FiniteTorsor.eigen_of_products
#print axioms Surfaces.Eff.Binary.Model.productComparison_of_top
#print axioms Surfaces.Eff.example_8_4_of_cohomology
#print axioms Surfaces.Eff.DualizingAt.dualSections
#print axioms Surfaces.Eff.Mu.expand
#print axioms Surfaces.Eff.Mu.avg_map
#print axioms Surfaces.Eff.Mu.orbit_change
#print axioms Surfaces.Eff.Mu.mean_map
#print axioms Surfaces.Eff.Mu.unique_mean
#print axioms Surfaces.Eff.Mu.retraction_unit
#print axioms Surfaces.Eff.Mu.splitOn
#print axioms Surfaces.Eff.Binary.BoundaryPair.of_weight
#print axioms Surfaces.Eff.Binary.top_span
#print axioms Surfaces.Eff.Binary.BoundaryWitness.products
#print axioms Surfaces.Eff.Binary.Model.productComparison_of_boundaries
#print axioms Surfaces.Eff.example_8_4_of_boundaries
#print axioms Surfaces.Eff.DoubleCover.boundary_test
#print axioms Surfaces.Eff.DoubleCover.ofFunction_test
#print axioms Surfaces.Eff.Binary.Scaling.chart_stable
#print axioms Surfaces.Eff.Binary.Scaling.gap_local
#print axioms Surfaces.Eff.Binary.Patch.test_weight
#print axioms Surfaces.Eff.LocalBoundary.read_delta
#print axioms Surfaces.Eff.LocalBoundary.gap_span
#print axioms Surfaces.Eff.LocalBoundary.affine_span
#print axioms Surfaces.Eff.LocalBoundary.read_product
#print axioms Surfaces.Eff.LocalBoundary.inner_span
#print axioms Surfaces.Eff.Binary.product_span
#print axioms Surfaces.Eff.Binary.Patch.nonzero_pull
#print axioms Surfaces.Eff.Elliptic.cover
#print axioms Surfaces.Eff.Binary.Model.chartProducts
#print axioms Surfaces.Eff.Binary.Model.productComparison
#print axioms Surfaces.Eff.example_8_4_of_duality
#print axioms Surfaces.Eff.diagonal_witnesses_of_duality

/- PD1. Reduction of product duality to the two Künneth comparisons. -/
#print axioms Surfaces.Eff.dimension_product
#print axioms Surfaces.Eff.HasAmpleLine.finite_map
#print axioms Surfaces.Eff.HasAmpleLine.finite
#print axioms Surfaces.Eff.HasAmpleLine.two_opens
#print axioms Surfaces.Eff.ProductTrace.vanish_three
#print axioms Surfaces.Eff.ProductTrace.twisting_line
#print axioms Surfaces.Eff.ProductTrace.of_exterior
#print axioms Surfaces.Eff.ProductTrace.tensorTrace_apply
#print axioms Surfaces.Eff.ProductTrace.perfect_tensor
#print axioms Surfaces.Eff.ProductTrace.perfect_iff
#print axioms Surfaces.Eff.ProductTrace.Kunneth.perfect
#print axioms Surfaces.Eff.ProductTrace.of_kunneth
#print axioms Surfaces.Eff.ProductTrace.productDuality_of_kunneth
#print axioms Surfaces.Eff.cusp_example_of_kunneth
#print axioms Surfaces.Eff.example_8_4_of_kunneth
#print axioms Surfaces.Eff.Parameters.picard_example_of_kunneth

/- PD2. Degree-zero Künneth and its use in product duality. -/
#print axioms Surfaces.Eff.ProductTrace.coordinates
#print axioms Surfaces.Eff.ProductTrace.sectionsFree
#print axioms Surfaces.Eff.ProductTrace.exteriorImage
#print axioms Surfaces.Eff.ProductTrace.exteriorSections
#print axioms Surfaces.Eff.ProductTrace.homLine_exterior
#print axioms Surfaces.Eff.ProductTrace.degreeZero
#print axioms Surfaces.Eff.ProductTrace.TopComparison.comparison
#print axioms Surfaces.Eff.ProductTrace.of_topComparison
#print axioms Surfaces.Eff.Parameters.picard_example_of_topComparison
#print axioms Surfaces.Eff.example_8_4_of_topComparison

/- PD3. The degree-zero map given by products of pulled-back sections. -/
#print axioms Surfaces.Eff.ProductTrace.independent_chart
#print axioms Surfaces.Eff.ProductTrace.independent_pull
#print axioms Surfaces.Eff.ProductTrace.independent_products
#print axioms Surfaces.Eff.ProductTrace.productMap_tmul
#print axioms Surfaces.Eff.ProductTrace.productMap_injective
#print axioms Surfaces.Eff.ProductTrace.pureComparison
#print axioms Surfaces.Eff.ProductTrace.pureComparison_tmul
#print axioms Surfaces.Eff.ProductTrace.PureTop.comparison
#print axioms Surfaces.Eff.ProductTrace.of_pureTop
#print axioms Surfaces.Eff.Parameters.picard_example_of_pureTop
#print axioms Surfaces.Eff.example_8_4_of_pureTop

/- PD4. Degree two by iterated Mayer–Vietoris boundaries. -/
#print axioms Surfaces.Eff.ProductTrace.cut_res
#print axioms Surfaces.Eff.ProductTrace.PairCover.first_surjective
#print axioms Surfaces.Eff.ProductTrace.PairCover.first_kernel
#print axioms Surfaces.Eff.ProductTrace.PairCover.row_res
#print axioms Surfaces.Eff.ProductTrace.PairCover.row_kill
#print axioms Surfaces.Eff.ProductTrace.PairCover.kill_left
#print axioms Surfaces.Eff.ProductTrace.PairCover.kill_right
#print axioms Surfaces.Eff.ProductTrace.descent_apply
#print axioms Surfaces.Eff.ProductTrace.PairCover.product_first
#print axioms Surfaces.Eff.ProductTrace.PairCover.linearProduct_first
#print axioms Surfaces.Eff.ProductTrace.PairCover.first_map
#print axioms Surfaces.Eff.ProductTrace.boundary_map
#print axioms Surfaces.Eff.ProductTrace.doubleMap
#print axioms Surfaces.Eff.ProductTrace.doubleMap_first
#print axioms Surfaces.Eff.ProductTrace.doubleMap_natural
#print axioms Surfaces.Eff.ProductTrace.affine_pair
#print axioms Surfaces.Eff.ProductTrace.pureTop_of_doubleMap

/- PD5. Local evaluation and the multiplication square. -/
#print axioms Surfaces.Eff.ProductTrace.sectionMap_app
#print axioms Surfaces.Eff.ProductTrace.tensor_app
#print axioms Surfaces.Eff.ProductTrace.swap_app
#print axioms Surfaces.Eff.ProductTrace.identify
#print axioms Surfaces.Eff.ProductTrace.pullEval_app
#print axioms Surfaces.Eff.ProductTrace.pullEval_local
#print axioms Surfaces.Eff.ProductTrace.exchange_app
#print axioms Surfaces.Eff.ProductTrace.exterior_local
#print axioms Surfaces.Eff.ProductTrace.boxCompatible
#print axioms Surfaces.Eff.ProductTrace.pureTop_of_bijective
#print axioms Surfaces.Eff.ProductTrace.HasDoubleComparison.pureTop
#print axioms Surfaces.Eff.ProductTrace.of_doubleComparison
#print axioms Surfaces.Eff.Parameters.picard_example_of_doubleComparison
#print axioms Surfaces.Eff.example_8_4_of_doubleComparison

/- PD6. Descent through the two boundaries and the product formula. -/
#print axioms Surfaces.Eff.ProductTrace.cancel_tensor
#print axioms Surfaces.Eff.ProductTrace.second_tensor
#print axioms Surfaces.Eff.ProductTrace.rectangle_equiv
#print axioms Surfaces.Eff.ProductTrace.tile_induction
#print axioms Surfaces.Eff.ProductTrace.read_tile
#print axioms Surfaces.Eff.ProductTrace.PairCover.side_left
#print axioms Surfaces.Eff.ProductTrace.PairCover.side_right
#print axioms Surfaces.Eff.ProductTrace.PairCover.twice_onto
#print axioms Surfaces.Eff.ProductTrace.PairCover.twice_kernel
#print axioms Surfaces.Eff.ProductTrace.GridAffine.kernel
#print axioms Surfaces.Eff.ProductTrace.tensor_bijective
#print axioms Surfaces.Eff.ProductTrace.cocycle_tile
#print axioms Surfaces.Eff.ProductTrace.GridAffine.bijective
#print axioms Surfaces.Eff.ProductTrace.doubleBijective
#print axioms Surfaces.Eff.ProductTrace.hasDoubleComparison
#print axioms Surfaces.Eff.ProductTrace.of_ample
#print axioms Surfaces.Eff.ProductTrace.productDuality_of_ample
#print axioms Surfaces.Eff.Parameters.picard_example_unconditional
#print axioms Surfaces.Eff.example_8_4_of_canonical

/- PD7. Ampleness on integral proper curves and the product formula. -/
#print axioms Surfaces.Eff.CurveAmple.divisor
#print axioms Surfaces.Eff.CurveAmple.moving
#print axioms Surfaces.Eff.CurveAmple.cutting
#print axioms Surfaces.Eff.CurveAmple.ample
#print axioms Surfaces.Eff.hasAmpleLine_of_curve
#print axioms Surfaces.Eff.productDuality
#print axioms Surfaces.Eff.DiagonalGeometry.of_canonical
#print axioms Surfaces.Eff.diagonal_witnesses_of_canonical

/- PD8. Descent of a dualizing line for diagonal quotients. -/
#print axioms Surfaces.Eff.QuotientTrace.Split.ret_unit
#print axioms Surfaces.Eff.QuotientTrace.Split.natural
#print axioms Surfaces.Eff.QuotientTrace.bundle_retract
#print axioms Surfaces.Eff.QuotientTrace.Lifts.represents
#print axioms Surfaces.Eff.QuotientTrace.upstairs_bijective
#print axioms Surfaces.Eff.QuotientTrace.upstairs_natural
#print axioms Surfaces.Eff.QuotientTrace.Split.descend
#print axioms Surfaces.Eff.QuotientTrace.line_of_comparison
#print axioms Surfaces.Eff.QuotientTrace.Split.positive
#print axioms Surfaces.Eff.QuotientTrace.Split.line
#print axioms Surfaces.Eff.QuotientTrace.mu_line
#print axioms Surfaces.Eff.Binary.Model.realizes_unconditional
#print axioms Surfaces.Eff.example_8_4_unconditional
#print axioms Surfaces.Eff.diagonal_witnesses_unconditional
#print axioms Surfaces.Eff.diagonal_exponents_of_surface_inputs
#print axioms Surfaces.Eff.diagonal_canonical_away_of_uniform_inputs
