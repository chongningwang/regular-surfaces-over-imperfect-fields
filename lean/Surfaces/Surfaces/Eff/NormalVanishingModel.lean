/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DefectComparison

/-! # Affine vanishing on arbitrary further normal modifications -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open AlgebraicGeometry.Scheme.IdealSheafData TauCeti.SymmetricAlgebra

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y Z W : Scheme.{u}}

theorem projective_normal_domination [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (q : Z ⟶ X),
      IsModification q ∧ HasAmpleLine Z := by
  obtain ⟨Y, over, p, modif, sur, proj, eq⟩ := exists_projectiveModification f
  have : IrreducibleSpace Y := (IsModification.birational p).irreducibleSpace
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds Y)
  have : IsIntegral I.subscheme :=
    isIntegral_subscheme_vanishingIdeal (IrreducibleSpace.isIrreducible_univ _)
  have : Surjective I.subschemeι := by
    constructor
    rw [← Set.range_eq_univ, I.range_subschemeι, coe_support_vanishingIdeal]
    rfl
  let m := I.subschemeι ≫ p
  have : IsModification m := Stein.reduce_comp p I.subschemeι
  let j := I.subscheme.fromSpecStalk (genericPoint I.subscheme)
  have := isNoetherian_of_finiteType (m ≫ f)
  have : IsFinite j.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (m ≫ f)
  have : IsModification j.fromNormalization := by unfold j; infer_instance
  obtain ⟨n, i, _, _⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi (X := Y) (R := k)
  refine ⟨j.normalization, inferInstance,
    isNormalScheme_normalization_of_field (K := I.subscheme.functionField) j,
    j.fromNormalization ≫ m, inferInstance, ?_⟩
  exact ⟨_, LinearSystem.ample_inverse (j.fromNormalization ≫ I.subschemeι ≫ i)
    (isAmple_twistingSheaf k (Fin (n + 2) → k) one_pos)⟩

theorem dominated_open_h1 (f : X ⟶ Y) [IsContraction f] (U : Y.Opens)
    (van : Subsingleton (cohomologyOn (unit X) 1 (f ⁻¹ᵁ U))) :
    Subsingleton (cohomologyOn (unit Y) 1 U) := by
  have cmp {A : Scheme.{u}} (V : A.Opens) :
      Subsingleton (cohomologyOn (unit A) 1 V) ↔
        Subsingleton (Cohomology (unit V.toScheme) 1) := by
    let e := cohomologyOnOpensRangeIso V.ι (unit A) 1 ≪≫
      (cohomologyFunctor _ 1).mapIso (restrictUnitIso V.ι)
    rw [Scheme.Opens.opensRange_ι] at e
    exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
  have := (cmp _).mp van
  let e := contractionUnitIso (f ∣_ U)
  have v := (ProperExcision.edge_one (f ∣_ U) (unit _)).subsingleton
  exact (cmp U).mpr (@Equiv.subsingleton _ _
    ((cohomologyFunctor _ 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv v)

theorem HeightCover.vanishing_model [X.Over (Spec (.of k))]
    {p : ℕ} [Fact p.Prime] [CharP k p] (b : HeightCover k X p) (r : RegularSurface k X) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (π : Z ⟶ b.Y),
      IsModification π ∧ HasAmpleLine Z ∧
      ∀ {D : Scheme.{u}} [IsIntegral D] [IsNormalScheme D] (g : D ⟶ Z)
        [IsModification g], ∀ U : Z.Opens, IsAffineOpen U →
          Subsingleton (cohomologyOn (unit D) 1 (g ⁻¹ᵁ U)) := by
  obtain ⟨Z, i, n, π, m, amp, van⟩ := b.projective_vanishing_model r
  refine ⟨Z, i, n, π, m, amp, ?_⟩
  intro D _ _ g _ U aff
  obtain ⟨W, _, _, q, _, a⟩ := projective_normal_domination (g ≫ π ≫ b.Y ↘ Spec (.of b.F))
  have := Modification.contraction q
  exact dominated_open_h1 q _ (van (q ≫ g) a U aff)

end Surfaces.Eff
