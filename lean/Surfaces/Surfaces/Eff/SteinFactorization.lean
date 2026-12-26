/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinRuling
public import Surfaces.Eff.ProjAmple
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Scheme.GlobalFunctions
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Recovering the ruling curve from Stein factorization

The finite factor need not surject onto the given target. Its source has
dimension one because the original map is nonconstant. The isomorphism on
structure sheaves transfers normality, and the two-chart model of the
function field gives an ample line bundle without any rational point.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

/-- The classical factorization input restricted to the maps used for rulings.
Only connectedness over closed points is needed. -/
@[expose] def SteinFactorization (k : Type u) [Field k] : Prop :=
  ∀ {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral X] [IsNormalScheme X] [IsProper (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f],
    topologicalKrullDim Y + 1 ≤ 2 → ¬ (Set.range f).Subsingleton →
    ∃ (B : Scheme.{u}) (g : X ⟶ B) (v : B ⟶ Y), g ≫ v = f ∧ IsFinite v ∧ IsIso g.c ∧
      ∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b})

namespace SteinFactorization

variable {X B Y : Scheme.{u}}

/-- Sections on a nonempty open of the source are integrally closed in its
function field. Transfer this to each affine neighborhood on the target. -/
theorem normal [IsIntegral X] [IsNormalScheme X] (g : X ⟶ B) [IsContraction g] :
    IsNormalScheme B := by
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun b ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hb, -⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ b) isOpen_univ
  refine ⟨⟨U, hU⟩, hb, ?_⟩
  obtain ⟨x, rfl⟩ := g.surjective b
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨x, hb⟩⟩
  have := X.isIntegrallyClosedIn_functionField (g ⁻¹ᵁ U) (fun _ _ ↦ inferInstance)
  have := IsIntegrallyClosed.of_isIntegrallyClosedIn Γ(X, g ⁻¹ᵁ U) X.functionField
  let e := (asIso (g.app U)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(B, U) := e.toMulEquiv.isDomain _
  exact (isNormalScheme_Spec_iff Γ(B, U)).mpr (.of_equiv e.symm)

/-- Nonconstancy rules out dimension zero, and finiteness bounds the dimension above. -/
theorem dimension [IsIntegral B] (g : X ⟶ B) (v : B ⟶ Y) [IsFinite v]
    (dim : topologicalKrullDim Y + 1 ≤ 2) (nc : ¬ (Set.range (g ≫ v)).Subsingleton) :
    topologicalKrullDim B = 1 := by
  have le : topologicalKrullDim Y ≤ 1 :=
    ENat.WithBot.add_le_add_natCast_right_iff (c := 1) |>.mp (by norm_num; exact dim)
  have ne : topologicalKrullDim B ≠ 0 := by
    intro eq
    have := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp eq
    apply nc
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact congrArg v (Subsingleton.elim (g x) (g y))
  have : Nonempty (TopologicalSpace.IrreducibleCloseds B) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  exact le_antisymm (v.topologicalKrullDim_le.trans le)
    ((WithBot.one_le_iff_pos _).mpr ((show 0 ≤ topologicalKrullDim B from
      Order.krullDim_nonneg).lt_of_ne ne.symm))

open TauCeti in
/-- A normal proper integral curve admits an ample class over the original field. -/
theorem ample (k : Type u) [Field k] [B.Over (Spec (.of k))] [B.IsCurveOver k]
    [IsNormalScheme B] : ∃ L : LineBundleClass B, L.IsAmple := by
  have := isNoetherian_of_finiteType (B ↘ Spec (.of k))
  let _ : ∀ t : CodimensionOnePoint B, IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := B)
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  let _ := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := hF.finiteDimensional_adjoin hx
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  have hX := algebraMap_ratFuncAlgebraOfTranscendental_X hx
  let ν : B ⟶ projectiveLine k := (B.isoTwoChartModel (hX ▸ hx.ne_zero) (hX ▸ hx)).hom ≫
    twoChartModel.toProjectiveLine hF (hX ▸ hx.ne_zero)
  have := QuasiCompact.compactSpace_of_compactSpace (projectiveLine k ↘ Spec (.of k))
  obtain ⟨L, h⟩ := ample_of_proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
    (Iso.refl (projectiveLine k))
  exact ⟨_, LinearSystem.ample_inverse ν h⟩

/-- Construct the normal projective base and the contraction required by the surface program. -/
theorem curve {k : Type u} [Field k] (stein : SteinFactorization k) : SteinCurve k := by
  intro X Y _ _ _ _ _ _ f _ dim nc
  have : IsProper (f ≫ Y ↘ Spec (.of k)) := by rw [HomIsOver.comp_over]; infer_instance
  have := IsProper.of_comp f (Y ↘ Spec (.of k))
  obtain ⟨B, g, v, eq, fin, iso, connected⟩ := stein f dim nc
  let _ : B.Over (Spec (.of k)) := ⟨v ≫ Y ↘ Spec (.of k)⟩
  have proper : IsProper (B ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (v ≫ Y ↘ Spec (.of k)))
  have over : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k) := by
    change g ≫ v ≫ _ = _
    rw [← Category.assoc, eq, HomIsOver.comp_over]
  have : IsProper (g ≫ v) := eq.symm ▸ ‹IsProper f›
  have := IsProper.of_comp g v
  have : IsContraction g := ⟨fun U ↦ NatIso.isIso_app_of_isIso g.c (Opposite.op U)⟩
  have := normal g
  have := g.surjective.irreducibleSpace g.continuous
  have := isIntegral_of_irreducibleSpace_of_isReduced B
  have : B.IsCurveOver k := ⟨dimension g v dim (by rw [eq]; exact nc)⟩
  exact ⟨B, inferInstance, g, v, inferInstance, inferInstance, ample k, over,
    inferInstance, connected, eq⟩

end SteinFactorization

end Surfaces.Eff
