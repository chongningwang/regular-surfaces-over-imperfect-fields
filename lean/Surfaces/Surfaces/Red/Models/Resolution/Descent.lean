/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Modification
public import Surfaces.Red.Models.Resolution.Minimal
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
public import TauCeti.AlgebraicGeometry.Descent.Contraction

/-! # Descending a resolution through an absolute contraction -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Modification

universe u

variable {X Y Z : Scheme.{u}}

/-- Over a normal target a modification has no extra regular functions. -/
theorem contraction [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsModification f] : IsContraction f where
  isIso_app U := by
    refine f.isIso_app_of_isBasis (B := fun i : Y.affineOpens ↦ i.val)
      (by rw [Subtype.range_coe]; exact Y.isBasis_affineOpens) ?_ U
    rintro ⟨V, hV⟩
    change IsAffineOpen V at hV
    change IsIso (f.app V)
    rw [ConcreteCategory.isIso_iff_bijective]
    by_cases emp : V = ⊥
    · subst V
      have : Subsingleton Γ(X, f ⁻¹ᵁ ⊥) := by
        rw [Scheme.Hom.preimage_bot]
        infer_instance
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    have : Nonempty V := Set.nonempty_coe_sort.mpr (Set.ne_empty_iff_nonempty.mp
      fun eq ↦ emp (SetLike.ext' eq))
    have := functionField_isFractionRing_of_isAffineOpen Y V hV
    have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hV
    have eq := f.germToFunctionField_functionFieldMap V
    have inj := X.germToFunctionField_injective (f ⁻¹ᵁ V)
    have bij := bijective f
    refine ⟨fun a b he ↦ Y.germToFunctionField_injective V (bij.1 ?_), fun b ↦ ?_⟩
    · rw [show f.functionFieldMap.hom (Y.germToFunctionField V a) =
          X.germToFunctionField _ (f.app V a) from congr($eq a),
        show f.functionFieldMap.hom (Y.germToFunctionField V b) =
          X.germToFunctionField _ (f.app V b) from congr($eq b), he]
    obtain ⟨z, hz⟩ := bij.2 (X.germToFunctionField _ b)
    obtain ⟨p, monic, root⟩ := f.isIntegral_app_of_universallyClosed hV b
    have int : _root_.IsIntegral Γ(Y, V) z := by
      refine ⟨p, monic, bij.1 ?_⟩
      rw [map_zero, Polynomial.hom_eval₂, hz]
      change p.eval₂ (Y.germToFunctionField V ≫ f.functionFieldMap).hom _ = 0
      rw [eq]
      change p.eval₂ ((X.germToFunctionField _).hom.comp (f.app V).hom) _ = 0
      rw [← Polynomial.hom_eval₂, root, map_zero]
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
    refine ⟨a, inj ?_⟩
    exact (congr($eq a)).symm.trans ((congrArg f.functionFieldMap.hom ha).trans hz)

/-- A right factor of a modification through a contraction is a modification
as soon as it is proper. -/
theorem right_factor (f : X ⟶ Y) (g : Y ⟶ Z) [IsContraction f] [IsProper g]
    [IsModification (f ≫ g)] : IsModification g := by
  obtain ⟨U, dense, pre, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := f ≫ g)
  refine ⟨⟨U, dense, ?_, ?_⟩⟩
  · rw [Scheme.Hom.comp_preimage] at pre
    exact (f.surjective.denseRange.dense_image f.continuous pre).mono
      (Set.image_preimage_subset _ _)
  rw [morphismRestrict_comp] at iso
  let a := f ∣_ g ⁻¹ᵁ U
  let b := g ∣_ U
  have : IsIso (a ≫ b) := iso
  let split : SplitEpi b := ⟨inv (a ≫ b) ≫ a, by simp [Category.assoc]⟩
  have : Epi split.section_ := inferInstanceAs (Epi (inv (a ≫ b) ≫ a))
  exact IsIso.of_epi_section' split

/-- Any map from the resolution that is constant on the fibres of a
modification to a normal surface descends uniquely. -/
theorem descend [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y]
    (f : X ⟶ Y) [IsModification f] (σ : X ⟶ Z) (constant : Function.FactorsThrough σ f) :
    ∃! g : Y ⟶ Z, f ≫ g = σ := by
  have := contraction f
  exact f.existsUnique_comp_eq_of_universallyClosed (fun _ ↦ inferInstance) σ constant

end Surfaces.Red.Modification

namespace Surfaces.Red.Desingularization

open RegularSurface

universe u

variable {k : Type u} [Field k] {Z Y : Scheme.{u}} {base : Z ⟶ Spec (.of k)}
  {A : Desingularization base} [Y.Over (Spec (.of k))]

/-- Relative minimality excludes every absolute modification to a regular
projective surface whose fibres are contracted by the resolution map. -/
theorem Minimal.isIso_of_constant (minimal : A.Minimal)
    (h : RegularSurface k Y) (f : A.Y ⟶ Y) [IsModification f] [f.IsOver (Spec (.of k))]
    (constant : Function.FactorsThrough A.σ f) : IsIso f := by
  have := A.regular.integral
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := Modification.contraction f
  obtain ⟨g, comm, _⟩ := Modification.descend f A.σ constant
  have over : g ≫ base = Y ↘ Spec (.of k) := by
    rw [← cancel_epi f, ← Category.assoc, comm, A.comm, HomIsOver.comp_over]
    rfl
  have : IsProper (g ≫ base) := by rw [over]; infer_instance
  have : IsModification (f ≫ g) := by rw [comm]; infer_instance
  have := IsSeparated.of_comp g base
  have := locallyOfFiniteType_of_comp g base
  have := UniversallyClosed.of_comp_surjective f g
  have : IsProper g := ⟨⟩
  have := Modification.right_factor f g
  exact minimal ⟨Y, inferInstance, h, g, inferInstance, over⟩ f comm

/-- A contraction identifying only points on an exceptional prime cannot
occur on a relatively minimal resolution. -/
theorem Minimal.no_contraction (minimal : A.Minimal)
    (i : CodimensionOnePoint A.Y) (cl : IsClosed {A.σ (i : A.Y)})
    (h : RegularSurface k Y) (f : A.Y ⟶ Y) [IsModification f] [f.IsOver (Spec (.of k))]
    (point : IsClosed {f (i : A.Y)})
    (fibres : ∀ x y : A.Y, f x = f y → x ≠ y → (i : A.Y) ⤳ x) : False := by
  have constant : Function.FactorsThrough A.σ f := by
    intro x y eq
    by_cases e : x = y
    · rw [e]
    have a : A.σ x = A.σ (i : A.Y) :=
      ((fibres x y eq e).map A.σ.continuous).mem_closed cl rfl
    have b : A.σ y = A.σ (i : A.Y) :=
      ((fibres y x eq.symm (Ne.symm e)).map A.σ.continuous).mem_closed cl rfl
    exact a.trans b.symm
  have := minimal.isIso_of_constant h f constant
  apply A.regular.prime_not_closed i
  have pre : f ⁻¹' {f (i : A.Y)} = {(i : A.Y)} := by
    ext x
    exact f.homeomorph.injective.eq_iff
  rw [← pre]
  exact point.preimage f.continuous

end Surfaces.Red.Desingularization
