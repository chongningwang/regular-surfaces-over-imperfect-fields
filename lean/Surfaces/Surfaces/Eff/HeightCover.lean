/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteWitness
public import Surfaces.Eff.Constants

/-! # Finite height-one changes with exact constants

The intermediate field used to detect failure of normality need not be
the full field of constants of the normalization. We place the latter
on the model before making any choices of resolutions or rulings.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ}

structure HeightCover (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) where
  F : Type u
  field : Field F
  v : let _ := field; Spec (.of F) ⟶ Spec (.of k)
  finiteBase : let _ := field; IsFinite v
  Y : Scheme.{u}
  over : let _ := field; Y.Over (Spec (.of F))
  integral : IsIntegral Y
  normal : IsNormalScheme Y
  proper : let _ := field; let _ := over; IsProper (Y ↘ Spec (.of F))
  constants : let _ := field; let _ := over; Function.Bijective (baseRingToGlobalSections F Y)
  f : Y ⟶ X
  finite : IsFinite f
  universal : IsUniversalHomeomorphism f
  height : ∀ y, Frobenius.HeightOne p (f.stalkMap y).hom
  comm : let _ := field; let _ := over; f ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of F)) ≫ v

namespace HeightCover

variable (b : HeightCover k X p)

instance : Field b.F := b.field
instance : IsFinite b.v := b.finiteBase
instance : b.Y.Over (Spec (.of b.F)) := b.over
instance : IsIntegral b.Y := b.integral
instance : IsNormalScheme b.Y := b.normal
instance : IsProper (b.Y ↘ Spec (.of b.F)) := b.proper
instance : IsNoetherian b.Y := isNoetherian_of_finiteType (b.Y ↘ Spec (.of b.F))
instance : IsFinite b.f := b.finite
instance : IsUniversalHomeomorphism b.f := b.universal

theorem characteristic [CharP k p] : CharP b.F p :=
  charP_of_injective_ringHom (Spec.preimage b.v).hom.injective p

theorem generic [IsIntegral X] : Frobenius.HeightOne p b.f.functionFieldMap.hom :=
  height_generic b.f b.height

variable (h : RegularSurface k X)
include h

theorem dimension : topologicalKrullDim b.Y = 2 :=
  (IsUniversalHomeomorphism.isHomeomorph b.f).topologicalKrullDim_eq.trans h.dimension

theorem ample : ∃ a : LineBundleClass b.Y, a.IsAmple := by
  obtain ⟨a, ha⟩ := h.ample
  exact ⟨_, LinearSystem.ample_inverse b.f ha⟩

theorem pull {L : LineBundleClass X} (num : NumTrivial k X L) :
    NumTrivial b.F b.Y (pullback b.f L) := by
  have := h.proper
  exact num.pull b.f b.v b.comm

theorem descend {L : LineBundleClass X} (t : pullback b.f L = 1) : L ^ p = 1 := by
  have := h.integral
  have := h.regularScheme
  exact height_descent b.f b.generic t

theorem trivial_iff [Fact p.Prime] [CharP k p] :
    TrivialAlbanese b.F b.Y ↔ TrivialAlbanese k X := by
  have := h.integral
  have := h.regularScheme
  obtain ⟨g, -, -, gh, -⟩ := root_factor b.f
    (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Eff.characteristic k p)) b.generic
  obtain ⟨a, ha⟩ := factor_affine h.constants (g ≫ (b.Y ↘ Spec (.of b.F)))
    (isAffineOpen_top _) fun _ ↦ trivial
  exact ⟨fun t ↦ t.descend h.constants b.f b.v b.comm,
    fun t ↦ t.descend b.constants g a ha.symm⟩

end HeightCover

/-- The two kinds of boundary information used after passing to the
normalization. The moving part is asserted in the nonreduced case. -/
structure CoverFormula (h : RegularSurface k X) (b : HeightCover k X p) (L : LineBundleClass X)
    (C : SchemeWeilDivisor b.Y) : Prop where
  boundary : BoundaryFormula b.F p (pullback b.f L) C
  determinant : let _ := h.integral; Ramification p b.f C
  moving : ¬ GeometricallyReduced (X ↘ Spec (.of k)) → MovingBoundary C

theorem BoundaryFormula.over {F : Type u} [Field F] [Algebra k F] [FiniteDimensional k F]
    [X.Over (Spec (.of F))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    {C : SchemeWeilDivisor X} {L : LineBundleClass X} (b : BoundaryFormula k p L C)
    (comm : (X ↘ Spec (.of F)) ≫ Spec.algebraMap k F = X ↘ Spec (.of k)) :
    BoundaryFormula F p L C := by
  obtain ⟨pos, ne, D, Q, dual, eq, rep⟩ := b
  exact ⟨pos, ne, D, Q, dual.over comm, eq, rep⟩

open CategoryTheory.Limits in
theorem Witness.cover [Fact p.Prime] [CharP k p] {K : Type u} [Field K] [Algebra k K]
    {h : RegularSurface k X} (w : Witness h p K)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) :
    ∃ (b : HeightCover k X p) (C : SchemeWeilDivisor b.Y),
      CoverFormula h b (LineBundleClass.mk ω) C := by
  have hp := Fact.out (p := p.Prime)
  let N := h.normalizedChange K (Spec.algebraMap k K)
  let f := N.π ≫ Extend.fst k K X
  have := h.integral
  have := h.regularScheme
  have := w.finite
  have := N.normal
  have := N.integral
  have := N.finite
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨dom, ht⟩ := Frobenius.extension_height h w.height N
  have : IsDominant f := dom
  have : IsFinite f := by unfold f Extend.fst; infer_instance
  obtain ⟨-, -, -, -, uni⟩ := root_factor f
    (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p)) (height_generic f ht)
  let _ : N.Y.Over (Spec (.of K)) := ⟨N.π ≫ Extend.base k K X⟩
  have : IsProper (N.Y ↘ Spec (.of K)) := N.proper
  have := isNoetherian_of_finiteType (N.Y ↘ Spec (.of K))
  obtain ⟨C, formula, det, moves⟩ := w.formula N can hp.one_lt
  obtain ⟨F, field', alg', over, fin, proper, const, eq⟩ := exact_field K N.Y
  have : IsFinite (Spec.algebraMap K F) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let v := Spec.algebraMap K F ≫ Spec.algebraMap k K
  have comm : f ≫ (X ↘ Spec (.of k)) = (N.Y ↘ Spec (.of F)) ≫ v := by
    unfold v f
    rw [← Category.assoc, eq, Category.assoc, (Extend.square k K X).w]
    exact (Category.assoc _ _ _).symm
  let b : HeightCover k X p :=
    ⟨F, field', v, inferInstance, N.Y, over, N.integral, N.normal, proper, const,
      f, inferInstance, uni, ht, comm⟩
  exact ⟨b, C, formula.over eq, det, moves⟩

theorem finite_cover [Fact p.Prime] [CharP k p]
    (test : RootNormality k p) (h : RegularSurface k X)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (nn : ¬ GeomNormal k X) :
    ∃ (b : HeightCover k X p) (C : SchemeWeilDivisor b.Y), CoverFormula h b (mk ω) C := by
  obtain ⟨K, field, alg, w⟩ := exists_witness test (Fact.out (p := p.Prime)).one_lt h nn
  exact w.cover can

end Surfaces.Eff
