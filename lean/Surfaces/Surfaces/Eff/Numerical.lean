/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Spread
public import Surfaces.Eff.Powers
public import Surfaces.Red.Intersection.Image

/-! # Numerical tests after algebraic extension

First descend the test curve and its given morphism to a finite subfield.
On that curve the degree is multiplied by the finite field degree. Degree
is invariant under the remaining scalar extension by flat base change.
Neither geometric integrality of the original surface nor smoothness of
the curve is needed.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k K : Type u} [Field k] [Field K] {X Y C : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {L : LineBundleClass X}

@[expose] def NumNonpos (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (L : LineBundleClass X) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
    C ↘ Spec (.of k) = i ≫ (X ↘ Spec (.of k)) → topologicalKrullDim C = 1 →
      intersectionNumber k i L ≤ 0

theorem numNonpos_mk (ω : InvertibleSheaf X) :
    NumNonpos k X (mk ω) ↔ TestDegrees k X ω (· ≤ 0) :=
  (testDegrees_iff_intersection k ω (· ≤ 0)).symm

theorem NumTrivial.nonpos (h : NumTrivial k X L) : NumNonpos k X L := by
  intro C _ _ i _ over dim
  exact (h C i over dim).le

theorem numTrivial_iff [IsProper (X ↘ Spec (.of k))] :
    NumTrivial k X L ↔ NumNonpos k X L ∧ NumNonpos k X L⁻¹ := by
  refine ⟨fun h ↦ ⟨h.nonpos, h.inv.nonpos⟩, ?_⟩
  rintro ⟨h, g⟩ C _ _ i _ over dim
  have a := h C i over dim
  have b := g C i over dim
  rw [intersectionNumber_inv_of_isClosedImmersion k i over dim] at b
  exact le_antisymm a (neg_nonpos.mp b)

variable [IsProper (X ↘ Spec (.of k))]

theorem NumNonpos.curve (h : NumNonpos k X L) [C.Over (Spec (.of k))] [C.IsCurveOver k]
    (a : C ⟶ X) (e : a ≫ (X ↘ Spec (.of k)) = C ↘ Spec (.of k)) :
    intersectionNumber k a L ≤ 0 := by
  have : a.IsOver (Spec (.of k)) := ⟨e⟩
  rcases Curve.projection k a with c | ⟨D, over, curve, i, _, base, g, _, _, _, eq⟩
  · exact (c L).le
  rw [eq]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
    (h D i (Scheme.Hom.isOver_iff _ |>.mp base).symm
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k))

theorem NumNonpos.finite (h : NumNonpos k X L) [Algebra k K] [FiniteDimensional k K]
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    (a : C ⟶ X) (e : a ≫ (X ↘ Spec (.of k)) = (C ↘ Spec (.of K)) ≫ Spec.algebraMap k K) :
    intersectionNumber K a L ≤ 0 := by
  let _ : C.Over (Spec (.of k)) := ⟨a ≫ (X ↘ Spec (.of k))⟩
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsProper (C ↘ Spec (.of k)) := by
    change IsProper (a ≫ _)
    rw [e]
    infer_instance
  have : C.IsCurveOver k := ⟨Scheme.IsCurveOver.topologicalKrullDim_eq_one K⟩
  have bound := h.curve a rfl
  rw [intersectionNumber_eq_finrank_mul a
    (show (C ↘ Spec (.of K)) ≫ Spec.algebraMap k K = C ↘ Spec (.of k) from e.symm)] at bound
  exact nonpos_of_mul_nonpos_right bound (by exact_mod_cast Module.finrank_pos (R := k) (M := K))

omit [IsProper (X ↘ Spec (.of k))] in
theorem dimension_eq [Algebra k K] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {g : Y ⟶ X} (sq : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K)) : topologicalKrullDim Y = topologicalKrullDim X :=
  sq.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    (topologicalKrullDim_pullback_Spec_map_of_field (L := K) _)

theorem NumNonpos.algebraic (h : NumNonpos k X L) [Algebra k K] [Algebra.IsAlgebraic k K]
    [C.Over (Spec (.of K))] [C.IsCurveOver K]
    (a : C ⟶ X) (e : a ≫ (X ↘ Spec (.of k)) = (C ↘ Spec (.of K)) ≫ Spec.algebraMap k K) :
    intersectionNumber K a L ≤ 0 := by
  have sq := Extend.square k K X
  let m := sq.lift a _ e
  have := isNoetherian_of_finiteType (Extend.base k K X)
  have : IsProper (m ≫ Extend.base k K X) := by
    rw [sq.lift_snd]
    infer_instance
  have := IsProper.of_comp m (Extend.base k K X)
  obtain ⟨s, S, B, v, g, μ, b, x, gx, t, bg, mv⟩ :=
    FieldLimit.exists_stage _ sq m
  let F := FieldLimit.stage k K s
  have : Surjective g := MorphismProperty.of_isPullback bg.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback bg.flip inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback bg.flip inferInstance
  have : IsProper μ := MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) mv.flip ⟨⟨inferInstance, inferInstance⟩,
      inferInstance⟩ inferInstance
  have : IsProper b := MorphismProperty.of_isPullback t inferInstance
  have := FieldLimit.pull_integral mv
  let _ : S.Over (Spec (.of F)) := ⟨μ ≫ b⟩
  have : IsProper (S ↘ Spec (.of F)) := inferInstanceAs (IsProper (μ ≫ b))
  have w : IsPullback v (C ↘ Spec (.of K)) (S ↘ Spec (.of F)) (Spec.algebraMap F K) := by
    have q := mv.paste_vert bg
    rw [sq.lift_snd] at q
    exact q
  have : S.IsCurveOver F :=
    ⟨(dimension_eq w).symm.trans (Scheme.IsCurveOver.topologicalKrullDim_eq_one K)⟩
  have comm : (μ ≫ x) ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ Spec.algebraMap k F := by
    rw [Category.assoc, t.w, ← Category.assoc]
    rfl
  have rel : v ≫ μ ≫ x = a := by
    rw [← Category.assoc, mv.w, Category.assoc, gx, sq.lift_fst]
  have := Scheme.IsCurveOver.isNoetherian F S
  have below := h.finite (μ ≫ x) comm
  rw [intersectionNumber_def, ← eulerDegree_pullback w, pullback_comp, rel] at below
  rwa [intersectionNumber_def]

theorem NumNonpos.pull [IsProper (Y ↘ Spec (.of K))] (h : NumNonpos k X L)
    (f : Y ⟶ X) (i : Spec (.of K) ⟶ Spec (.of k)) [IsIntegralHom i]
    (he : f ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of K)) ≫ i) :
    NumNonpos K Y (pullback f L) := by
  let _ := (Spec.preimage i).hom.toAlgebra
  have eq : Spec.algebraMap k K = i := Spec.map_preimage i
  have : IsIntegralHom (Spec.algebraMap k K) := eq.symm ▸ ‹IsIntegralHom i›
  have : Algebra.IsIntegral k K := algebraMap_isIntegral_iff.mp
    (IsIntegralHom.SpecMap_iff.mp this)
  intro C _ _ j _ hj d
  have : IsProper (C ↘ Spec (.of K)) := by rw [hj]; infer_instance
  have : C.IsCurveOver K := ⟨d⟩
  rw [intersectionNumber_pullback]
  exact h.algebraic (j ≫ f) (by rw [Category.assoc, he, hj, Category.assoc, eq])

theorem NumTrivial.pull [IsProper (Y ↘ Spec (.of K))] (h : NumTrivial k X L)
    (f : Y ⟶ X) (i : Spec (.of K) ⟶ Spec (.of k)) [IsIntegralHom i]
    (he : f ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of K)) ≫ i) :
    NumTrivial K Y (pullback f L) := by
  rw [numTrivial_iff, ← pullback_inv]
  exact ⟨h.nonpos.pull f i he, h.inv.nonpos.pull f i he⟩

theorem NumTrivial.curve (h : NumTrivial k X L) [C.Over (Spec (.of k))] [C.IsCurveOver k]
    (a : C ⟶ X) (e : a ≫ (X ↘ Spec (.of k)) = C ↘ Spec (.of k)) :
    intersectionNumber k a L = 0 := by
  have : a.IsOver (Spec (.of k)) := ⟨e⟩
  obtain ⟨ω, rfl⟩ := mk_surjective L
  exact Curve.pullback_zero k a ((numTrivial_mk ω).mp h)

theorem NumTrivial.over [IsProper (Y ↘ Spec (.of K))] [Algebra k K] [Algebra.IsAlgebraic k K]
    (h : NumTrivial k X L) (f : Y ⟶ X)
    (he : f ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of K)) ≫ Spec.algebraMap k K) :
    NumTrivial K Y (pullback f L) := by
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  exact h.pull f _ he

theorem NumTrivial.map [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (h : NumTrivial k X L) (f : C ⟶ X) (he : f ≫ (X ↘ Spec (.of k)) = C ↘ Spec (.of k)) :
    NumTrivial k C (pullback f L) :=
  h.pull f (𝟙 _) (he.trans (Category.comp_id _).symm)

omit [IsProper (X ↘ Spec (.of k))] in
theorem Root.pull {p : ℕ} [Fact p.Prime] [CharP k p] (N : Root k X p)
    (r : RegularSurface k X) (h : NumTrivial k X L) :
    let _ := N.over
    NumTrivial k N.Y (pullback N.map L) := by
  intro _
  have := r.proper
  have : IsProper (N.Y ↘ Spec (.of k)) := N.proper
  exact h.pull _ _ N.comm

end Surfaces.Eff
