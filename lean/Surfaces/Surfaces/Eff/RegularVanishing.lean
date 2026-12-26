/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProjectiveExtension
public import Surfaces.Eff.Modification
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! # Vanishing on the inverse images of affine opens of a regular surface -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {X Y W Z : Scheme.{u}}

theorem modification_flat_dense [IrreducibleSpace X] (j : Z ⟶ X) [Flat j]
    (U : X.Opens) (h : Dense (U : Set X)) : Dense (j ⁻¹ᵁ U : Set Z) := by
  have : Nonempty U := h.nonempty.to_subtype
  intro z
  obtain ⟨w, hw, eq⟩ := Flat.generalizingMap j (genericPoint_specializes (j z))
  exact hw.mem_closed isClosed_closure (subset_closure
    (show j w ∈ U by rw [eq]; exact Scheme.genericPoint_mem U))

theorem flat_modification [IsIntegral X] [IsIntegral W] [IsIntegral Y]
    {π : W ⟶ X} [IsModification π] {j : Y ⟶ X} [Flat j]
    {v : Z ⟶ W} {m : Z ⟶ Y} (sq : IsPullback v m π j) : IsModification m := by
  have : Flat v := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsProper m := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨U, h, d, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
  obtain ⟨_, t⟩ := FieldLimit.restrict_square sq U
  refine ⟨⟨j ⁻¹ᵁ U, modification_flat_dense j U h, ?_, t.isIso_fst_of_isIso⟩⟩
  rw [← Scheme.Hom.comp_preimage, ← sq.w, Scheme.Hom.comp_preimage]
  exact modification_flat_dense v _ d

theorem rational_pullback [IsIntegral X] [IsIntegral W] [IsNormalScheme W] [IsIntegral Y]
    {π : W ⟶ X} [IsModification π] {j : Y ⟶ X} [Flat j] [IsPreimmersion j]
    {v : Z ⟶ W} {m : Z ⟶ Y} (sq : IsPullback v m π j) (h : RationalModifications Y) :
    Subsingleton (Cohomology (unit Z) 1) := by
  have := flat_modification sq
  have : Flat v := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsPreimmersion v := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsNormalScheme Z := by
    apply isNormalScheme_iff_forall_stalk.mpr
    intro z
    let e := RingEquiv.ofBijective _ (QuadraticTransform.flat_stalk_bijective v z)
    exact ⟨Function.Injective.isDomain e.symm.toRingHom e.symm.injective,
      IsIntegrallyClosed.of_equiv e⟩
  have := (IsModification.birational m).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced Z
  exact h m

theorem regular_chart_h1 {k : Type u} [Field k] [X.Over (Spec (.of k))]
    (r : RegularSurface k X) [IsIntegral W] [IsNormalScheme W]
    {π : W ⟶ X} [IsModification π] {R : Type u} [CommRing R]
    {j : Spec (.of R) ⟶ X} [IsOpenImmersion j] {v : Z ⟶ W} {m : Z ⟶ Spec (.of R)}
    (sq : IsPullback v m π j) : Subsingleton (Cohomology (unit Z) 1) := by
  have := r.integral
  have := r.proper
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  let _ : Z.Over (Spec (.of R)) := ⟨m⟩
  have : IsProper (Z ↘ Spec (.of R)) := MorphismProperty.of_isPullback sq inferInstance
  apply PointBlowup.local_to_global_h1 (R := R) Z
  intro p hp A
  let g := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have : Flat g := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ p.asIdeal.primeCompl))
  have : IsPreimmersion g := IsPreimmersion.of_isLocalization p.asIdeal.primeCompl
  have closed : IsClosed {j p} := by
    change p ∈ j ⁻¹' closedPoints X
    rw [j.isOpenEmbedding.preimage_closedPoints]
    exact p.isClosed_singleton_iff_isMaximal.mpr hp
  let e := (asIso (j.stalkMap (show Spec (.of R) from p))).commRingCatIsoToRingEquiv.trans
    (Spec.stalkIso (.of R) p).commRingCatIsoToRingEquiv
  have := r.regular (j p)
  have : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv e
  have dim : ringKrullDim A = 2 := e.ringKrullDim.symm.trans
    ((ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed (X ↘ Spec (.of k)) closed).trans
      r.dimension)
  have t := IsPullback.of_hasPullback m g
  exact ⟨_, _, _, t, rational_pullback (t.paste_horiz sq) (regular_rational_modifications dim)⟩

/-- On a regular surface every normal modification has vanishing first
structure sheaf cohomology over each affine open. -/
theorem regular_affine_h1 {k : Type u} [Field k] [X.Over (Spec (.of k))]
    (r : RegularSurface k X) [IsIntegral W] [IsNormalScheme W]
    (π : W ⟶ X) [IsModification π] {U : X.Opens} (hu : IsAffineOpen U) :
    Subsingleton (cohomologyOn (unit W) 1 (π ⁻¹ᵁ U)) := by
  have sq := IsPullback.of_hasPullback π hu.fromSpec
  let i := Limits.pullback.fst π hu.fromSpec
  have van := regular_chart_h1 (R := Γ(X, U)) r sq
  rw [← hu.opensRange_fromSpec, Scheme.preimage_opensRange_of_isPullback sq.flip]
  let e := cohomologyOnOpensRangeIso i (unit W) 1 ≪≫
    (cohomologyFunctor _ 1).mapIso (restrictUnitIso i)
  exact @Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv van

end Surfaces.Eff
