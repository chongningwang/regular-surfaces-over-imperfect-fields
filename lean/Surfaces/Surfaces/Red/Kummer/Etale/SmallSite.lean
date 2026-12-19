/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.Sequence
public import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Comparing the big and small étale sites -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace Surfaces.Red.Kummer

universe u

section

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]

-- Adapted from Andrew Yang's Mathlib.CategoryTheory.Functor.Flat (Apache 2.0).
-- The scheme sites have arrows one universe below their objects.
set_option backward.isDefEq.respectTransparency false in
private def lanEval (E : Type (u + 2)) [Category.{u + 1} E]
    (F : C ⥤ D) (X : D)
    [∀ X : D, HasColimitsOfShape (CostructuredArrow F X) E] :
    F.lan ⋙ (evaluation D E).obj X ≅
      (Functor.whiskeringLeft _ _ E).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G ↦
    IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
    (colimit.isColimit _)) (fun {G₁ G₂} φ ↦ by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
      intro T
      have h₁ := fun (G : C ⥤ E) ↦ IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
      have h₂ := congr_app (F.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
      rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
        ι_colimMap, Functor.whiskerLeft_app]
      rfl)

private theorem lan_leftExact (F : C ⥤ D) [RepresentablyFlat F] :
    PreservesFiniteLimits (F.op.lan : _ ⥤ Dᵒᵖ ⥤ AddCommGrpCat.{u + 1}) := by
  constructor
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation
  intro X
  have : IsFiltered (CostructuredArrow F.op X) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F X.unop)
  have : PreservesFiniteLimits (colim (J := CostructuredArrow F.op X)
      (C := AddCommGrpCat.{u + 1})) := HasExactColimitsOfShape.preservesFiniteLimits
  exact preservesLimitsOfShape_of_natIso (lanEval _ _ _).symm

end

variable (S : Scheme.{u})

local notation "U" => Etale.forget S
local notation "J" => smallEtaleTopology S
local notation "K" => etaleTopology.over S

local instance flatU : RepresentablyFlat U := flat_of_preservesFiniteLimits _

local instance cocont : (U).IsCocontinuous J K := by
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (U).LocallyCoverDense K := locallyCoverDense_of_le (P := @Etale) (Q := @Etale) S le_rfl
  exact inferInstanceAs ((U).IsCocontinuous ((U).restrictedTopology K) K)

local instance exactPull :
    PreservesFiniteLimits ((U).sheafPullback AddCommGrpCat.{u + 1} J K) := by
  have := lan_leftExact U
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

local instance exactRestrict :
    PreservesFiniteColimits ((U).sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K) := by
  have h := (U).preservesEpimorphisms_sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K
  have := Functor.preservesHomology_of_preservesEpis_and_kernels
    ((U).sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K)
  apply Functor.preservesFiniteColimits_of_preservesHomology

local instance : HasExt.{u + 2} (Sheaf J AddCommGrpCat.{u + 1}) := HasExt.standard _
local instance : HasExt.{u + 2} (Sheaf K AddCommGrpCat.{u + 1}) := HasExt.standard _

/-- Restrict a big étale sheaf to schemes étale over the base. -/
abbrev restrictEtale := (U).sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K

/-- Restriction to the small étale site computes cohomology in every degree.
Both functors in the adjunction are exact, and pullback preserves the constant ℤ. -/
def smallSiteEquiv (F : Sheaf K AddCommGrpCat.{u + 1}) (n : ℕ) :
    Sheaf.H.{u + 2} F n ≃+ Sheaf.H.{u + 2} ((restrictEtale S).obj F) n := by
  let adj := (U).sheafAdjunctionContinuous AddCommGrpCat.{u + 1} J K
  let e := (U).sheafPullbackConstantSheafIso AddCommGrpCat.{u + 1} J K
    (AddCommGrpCat.of (ULift ℤ))
  exact (Iso.addCommGroupIsoToAddEquiv (((Abelian.extFunctor n).mapIso e.op).app F)).trans
    adj.extEquiv

end Surfaces.Red.Kummer
