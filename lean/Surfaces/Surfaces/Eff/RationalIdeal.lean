/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalDuality
public import Surfaces.Eff.CartierLayer
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

/-! # Total transforms of ideals above rational affine charts -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [X.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [IsIntegral X] [IsIntegral Y] [IsNormalScheme X]
  (f : X ⟶ Y) [IsModification f] (amp : HasAmpleLine X) (dim : topologicalKrullDim Y = 2)
  (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)

theorem ideal_coherent {Z : Scheme.{u}} [IsLocallyNoetherian Z] (I : Z.IdealSheafData) :
    I.sheaf.IsFinitePresentation := by
  have : I.pushforwardSubscheme.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward _ I.subschemeι
  exact (SheafOfModules.isFinitePresentation Z.ringCatSheaf).prop_of_iso
    (Limits.IsLimit.conePointUniqueUpToIso (Limits.kernelIsKernel _) I.isLimitKernelForkSheafι)
    (Scheme.Modules.isFinitePresentation_kernel (N := I.pushforwardSubscheme)
      I.toPushforwardSubscheme)

include k amp dim rat

theorem rational_quotient_one (M : Y.Modules) [M.IsFinitePresentation]
    {P : X.Modules} [P.IsFinitePresentation] (e : (pullback f).obj M ⟶ P) [Epi e]
    (U : Y.Opens) (aff : IsAffineOpen U) :
    Subsingleton (Cohomology (P.restrict (f ⁻¹ᵁ U).ι) 1) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨_, _, q, _, _⟩ := amp.finite_map (k := k)
  have dx := ((IsModification.birational f).topologicalKrullDim_eq_of_locallyOfFiniteType
    (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).trans dim
  have ex : (ShortComplex.kernelSequence e).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  let V := f ⁻¹ᵁ U
  have hs := ex.map_of_exact (restrictFunctor V.ι)
  have van := (ProperExcision.restrict_subsingleton _ _ _).mp
    (rational_pullback_one (k := k) f amp dim rat M U aff)
  have := isFinitePresentation_kernel e
  have top := ResolutionDimensionOne.modification_vanishing dx q f U aff
    ((CategoryTheory.Limits.kernel e).restrict V.ι) 0
  have sur := cohomologyMap_surjective hs 1 2 rfl top
  exact @Function.Surjective.subsingleton _ _ _ van sur

theorem rational_ideal_one (I : Y.IdealSheafData) (U : Y.Opens) (aff : IsAffineOpen U) :
    Subsingleton (Cohomology ((I.comap f).sheaf.restrict (f ⁻¹ᵁ U).ι) 1) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have := ideal_coherent I
  have := ideal_coherent (I.comap f)
  exact rational_quotient_one (k := k) f amp dim rat I.sheaf (I.pullbackSheafHom f) U aff


theorem rational_ideal_power_one (I : Y.IdealSheafData) (n : ℕ)
    (U : Y.Opens) (aff : IsAffineOpen U) :
    Subsingleton (Cohomology (((I.comap f) ^ n).sheaf.restrict (f ⁻¹ᵁ U).ι) 1) := by
  rw [← Scheme.IdealSheafData.comap_pow]
  exact rational_ideal_one (k := k) f amp dim rat _ U aff

set_option maxHeartbeats 800000 in
-- Comparing restriction of the short complex with restriction of its maps unfolds sheaf modules.
omit k amp dim rat [IsIntegral X] [IsNormalScheme X] in
private theorem lift_restrict {S : ShortComplex X.Modules} (ex : S.ShortExact) (V : X.Opens)
    (van : Subsingleton (Cohomology (S.X₁.restrict V.ι) 1)) :
    Function.Surjective ⇑(((restrictFunctor V.ι).map S.g).app ⊤) :=
  sections_surjective (ex.map_of_exact (restrictFunctor V.ι)) van

theorem rational_ideal_sections (I : Y.IdealSheafData) (n : ℕ)
    (U : Y.Opens) (aff : IsAffineOpen U) :
    Function.Surjective ⇑(((restrictFunctor (f ⁻¹ᵁ U).ι).map
      ((I.comap f) ^ n).toPushforwardSubscheme).app ⊤) := by
  have van := rational_ideal_power_one (k := k) f amp dim rat I n U aff
  exact lift_restrict ((I.comap f) ^ n).shortExact_toPushforwardSubscheme (f ⁻¹ᵁ U) van

open MonoidalCategory

omit k amp dim rat [IsIntegral X] [IsNormalScheme X] in
private theorem tensor_lift {A B : X.IdealSheafData}
    (a : A.IsEffectiveCartier) (b : B.IsEffectiveCartier) (V : X.Opens)
    (van : Subsingleton (Cohomology ((A * B).sheaf.restrict V.ι) 1)) :
    Function.Surjective ⇑(((restrictFunctor V.ι).map
      (A.sheaf ◁ B.toPushforwardSubscheme)).app ⊤) := by
  have lf : A.sheaf.IsLocallyFree := by rw [← a.toInvertibleSheaf_obj]; infer_instance
  have ft : A.sheaf.IsFiniteType := by rw [← a.toInvertibleSheaf_obj]; infer_instance
  have := iso_sheafMul A b
  let e := (cohomologyFunctor _ 1).mapIso ((restrictFunctor V.ι).mapIso (asIso (A.sheafMul B)))
  exact lift_restrict (B.shortExact_tensor_toPushforwardSubscheme A.sheaf) V
    (@Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv van)

/-- Sections of any power of a Cartier transform lift from every infinitesimal layer. -/
theorem rational_cartier_sections (I : Y.IdealSheafData)
    (eff : (I.comap f).IsEffectiveCartier) (n m : ℕ) (U : Y.Opens) (aff : IsAffineOpen U) :
    Function.Surjective ⇑(((restrictFunctor (f ⁻¹ᵁ U).ι).map
      (((I.comap f) ^ n).sheaf ◁ ((I.comap f) ^ m).toPushforwardSubscheme)).app ⊤) := by
  apply tensor_lift (TauCeti.isEffectiveCartier_pow eff n) (TauCeti.isEffectiveCartier_pow eff m)
  rw [← pow_add]
  exact rational_ideal_power_one (k := k) f amp dim rat I (n + m) U aff

end Surfaces.Eff
