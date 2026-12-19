/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ParameterSurface
public import Surfaces.Eff.MinimalSurface
public import Surfaces.Eff.ProductAmple
public import Surfaces.Eff.DenseGraph

/-! # Resolving the graph of a birational selfmap

Take the finite normalization of the graph, then its regular resolution.
The two projections contract the same curves over a surface with
numerically trivial canonical class.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X G : Scheme.{u}} [X.Over (Spec (.of k))]
  (th : ResolutionTheory k) (h : RegularSurface k X)

include th h

theorem resolve_modification [IsIntegral G] (amp : ∃ a : LineBundleClass G, a.IsAmple)
    (p : G ⟶ X) [IsModification p] :
    ∃ (A : Model k) (μ : A.X ⟶ G), CanonicalModel A ∧ IsModification μ ∧
      (μ ≫ p).IsOver (Spec (.of k)) := by
  have := h.integral
  have := h.proper
  have := h.regularScheme
  let j := G.fromSpecStalk (genericPoint G)
  let N := j.normalization
  let ν : N ⟶ G := j.fromNormalization
  have := isNoetherian_of_finiteType (p ≫ X ↘ Spec (.of k))
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (p ≫ X ↘ Spec (.of k))
  have : IsIntegral N := inferInstanceAs (IsIntegral j.normalization)
  have : IsNormalScheme N := isNormalScheme_normalization_of_field (K := G.functionField) j
  have : IsModification ν := by unfold ν j; infer_instance
  let _ : N.Over (Spec (.of k)) := ⟨(ν ≫ p) ≫ X ↘ Spec (.of k)⟩
  have : IsProper (N ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper ((ν ≫ p) ≫ X ↘ Spec (.of k)))
  have dim := ((IsModification.birational (ν ≫ p)).topologicalKrullDim_eq_of_locallyOfFiniteType
    (N ↘ Spec (.of k)) (X ↘ Spec (.of k))).trans h.dimension
  have := Modification.contraction (ν ≫ p)
  have iso : IsIso (N ↘ Spec (.of k)).appTop := by
    have := iso_of_exact h.constants
    have : IsIso (ν ≫ p).appTop := IsContraction.isIso_app (f := ν ≫ p) ⊤
    change IsIso ((ν ≫ p) ≫ X ↘ Spec (.of k)).appTop
    rw [Scheme.Hom.comp_appTop]; infer_instance
  obtain ⟨L, ample⟩ := amp
  obtain ⟨R⟩ := th.resolve dim ⟨_, LinearSystem.ample_inverse ν ample⟩ (exact_of_iso iso)
  obtain ⟨Ω, can⟩ := th.canonical R.regular
  obtain ⟨K, eq⟩ := R.regular.line_surjective (mk Ω)
  let A : Model k := ⟨_, R.over, R.regular, K, R.regular.serreTheory can eq⟩
  refine ⟨A, R.σ ≫ ν, ⟨Ω, can, eq⟩, inferInstanceAs (IsModification (R.σ ≫ ν)), ⟨?_⟩⟩
  simpa only [Category.assoc] using! (show R.σ ≫ (ν ≫ p) ≫ X ↘ Spec (.of k) = _ from R.comm)

theorem compare_graph (first : FirstBlowup k)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    [IsIntegral G] (amp : ∃ a : LineBundleClass G, a.IsAmple) (p q : G ⟶ X)
    [IsModification p] [IsModification q] (base : p ≫ X ↘ Spec (.of k) = q ≫ X ↘ Spec (.of k)) :
    ∃ f : X ⟶ X, p ≫ f = q ∧ f ≫ X ↘ Spec (.of k) = X ↘ Spec (.of k) := by
  obtain ⟨A, μ, src, m, o⟩ := resolve_modification th h amp p
  have : (μ ≫ q).IsOver (Spec (.of k)) :=
    ⟨by rw [Category.assoc, ← base, ← Category.assoc, HomIsOver.comp_over]⟩
  obtain ⟨f, e, w⟩ := MinimalMap.comparison th first h can num src (μ ≫ p) (μ ≫ q)
  have := h.proper
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  exact ⟨f, ext_of_isDominant μ ((Category.assoc μ p f).symm.trans e), w⟩

omit h in
theorem minimal_maps (first : FirstBlowup k) : MinimalMaps k := by
  intro Y V _ _ hy ω can num i _ _ _ σ w
  have := hy.integral
  have := hy.proper
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨G, _, m, _, d, p, q, l, r⟩ := dense_graph (Y ↘ Spec (.of k))
    (Y ↘ Spec (.of k)) i (σ.hom ≫ i) (by rw [Category.assoc, w])
  obtain ⟨A, amp⟩ := product_ample (Y ↘ Spec (.of k)) (Y ↘ Spec (.of k)) hy.ample hy.ample
  obtain ⟨f, eq, over⟩ := compare_graph th hy first can num ⟨_, LinearSystem.ample_inverse m amp⟩
    (m ≫ Limits.pullback.fst _ _) (m ≫ Limits.pullback.snd _ _)
    (by rw [Category.assoc, Category.assoc, Limits.pullback.condition])
  refine ⟨f, ?_, over⟩
  exact (congrArg (· ≫ f) l.symm).trans <| (Category.assoc ..).trans <|
    (congrArg (d ≫ ·) eq).trans r

end Surfaces.Eff
