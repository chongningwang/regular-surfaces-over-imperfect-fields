/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinEuler
public import Surfaces.Eff.GenusOneAbel

/-! # The Albanese fibration after splitting by an elliptic isogeny

A genus-one Stein curve mapping nonconstantly to a para-abelian
variety is smooth. Its own para-abelian structure then forces the
finite part of the Albanese morphism to be an isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k : Type u} [Field k] {X E B W C : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : E ⟶ Spec (.of k)} {a : X ⟶ E}

/-- A smooth proper genus-one curve with exact constants is a torsor
under its Jacobian. Only a group law after algebraic closure is needed. -/
@[expose] def GenusOneTorsors (k : Type u) [Field k] : Prop :=
  ∀ {B : Scheme.{u}} [B.Over (Spec (.of k))] [B.IsCurveOver k],
    Function.Bijective (baseRingToGlobalSections k B) → Scheme.genus k B = 1 →
    Smooth (B ↘ Spec (.of k)) → ParaAbelian k (B ↘ Spec (.of k))

theorem genusOneTorsors (k : Type u) [Field k] : GenusOneTorsors k :=
  fun c gen sm ↦ genus_one_para c gen sm

theorem Albanese.factor_iso (A : Albanese k X π a)
    {β : B ⟶ Spec (.of k)} (h : ParaAbelian k β)
    (f : X ⟶ B) [Epi f] (g : B ⟶ E)
    (base : f ≫ β = X ↘ Spec (.of k)) (fac : f ≫ g = a) : IsIso g := by
  obtain ⟨s, ⟨hs, eq⟩, -⟩ := A.universal _ h f base
  have over : g ≫ π = β := by rw [← cancel_epi f, ← Category.assoc, fac, A.overBase, base]
  refine ⟨s, (cancel_epi f).mp ?_, A.ext A.target ?_ (Category.id_comp _) ?_⟩
  · rw [← Category.assoc, fac, eq, Category.comp_id]
  · rw [Category.assoc, over, hs]
  · rw [← Category.assoc, eq, fac, Category.comp_id]

theorem Albanese.factor_contraction (A : Albanese k X π a)
    {β : B ⟶ Spec (.of k)} (h : ParaAbelian k β)
    (f : X ⟶ B) [IsContraction f] (g : B ⟶ E)
    (base : f ≫ β = X ↘ Spec (.of k)) (fac : f ≫ g = a) : IsContraction a := by
  have := A.factor_iso h f g base fac
  rw [← fac]
  infer_instance

variable [E.Over (Spec (.of k))] [E.IsCurveOver k] [Smooth (E ↘ Spec (.of k))]

theorem Albanese.split_fibration (A : Albanese k X (E ↘ Spec (.of k)) a)
    (stein : SteinCurve k) (h : RegularSurface k X)
    (gen : Scheme.genus k E = 1) (v : E ⟶ E) [v.IsOver (Spec (.of k))] [IsFinite v] [Flat v]
    [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [Module.Finite k (Cohomology (unit C) 0)] {q : W ⟶ X} {b : W ⟶ E} {r : W ⟶ C}
    (s : IsPullback q b a v) (t : IsPullback r b (C ↘ Spec (.of k)) (E ↘ Spec (.of k))) :
    IsContraction a := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : a.IsOver (Spec (.of k)) := ⟨A.overBase⟩
  have dim := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := E) k
  have nc : ¬ (Set.range a).Subsingleton := by
    intro sub
    have e := (A.dim_zero_iff h.constants).mpr ((A.constant_iff h.constants).mpr sub)
    rw [dim] at e
    contradiction
  obtain ⟨B, ov, f, g, curve, _, -, base, contract, -, fac⟩ :=
    stein a (by rw [dim]; norm_num) nc
  have gb := stein_genus h base A.overBase nc fac gen v s t
  have c := descend_constants f base h.constants
  have over : g ≫ E ↘ Spec (.of k) = B ↘ Spec (.of k) := by
    rw [← cancel_epi f, ← Category.assoc, fac, A.overBase, base]
  have n : ¬ (Set.range g).Subsingleton := fun sub ↦ nc (by
    rw [← fac]
    exact sub.anti (Set.range_comp_subset_range (⇑f) (⇑g)))
  have sm := A.target.genus_one_smooth (𝟙 _) (a := g)
    (over.trans (Category.comp_id _).symm) n gb c
  exact A.factor_contraction (genus_one_para c gb sm) f g base fac

end Surfaces.Eff
