/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.EulerIsogeny
public import Surfaces.Eff.SteinRuling
public import Surfaces.Eff.HorizontalGenus

/-! # The Stein curve of a family split by an elliptic isogeny

The proof uses the actual pullback of the structure sheaf under the
finite map of curves. All cohomology and degree calculations are over
the original field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k : Type u} [Field k] {E B X C W : Scheme.{u}} [X.Over (Spec (.of k))]
  [E.Over (Spec (.of k))] [B.Over (Spec (.of k))]

theorem structure_euler [B.IsCurveOver k]
    (c : Function.Bijective (baseRingToGlobalSections k B)) :
    eulerCharBelow k B (unit B) 2 = 1 - Scheme.genus k B := by
  exact (eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit B) 2).symm.trans
    (eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k c.2)

omit [X.Over (Spec (.of k))] in
theorem dominant_to_curve [IsIntegral X] [E.IsCurveOver k] {a : X ⟶ E}
    (nc : ¬ (Set.range a).Subsingleton) : IsDominant a := by
  by_contra sub
  have cl : IsClosed {a (genericPoint X)} :=
    Scheme.isClosed_singleton_of_ne_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
      (mt isDominant_iff_genericPoint_eq.mpr sub)
  have eq (x : X) : a x = a (genericPoint X) :=
    ((genericPoint_specializes x).map a.continuous).mem_closed cl rfl
  apply nc
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact (eq x).trans (eq y).symm

theorem closed_finite [C.Over (Spec (.of k))] (h : RegularSurface k X) (i : C ⟶ X)
    [IsClosedImmersion i] (e : i ≫ X ↘ Spec (.of k) = C ↘ Spec (.of k)) :
    Module.Finite k (Cohomology (unit C) 0) := by
  have : i.IsOver (Spec (.of k)) := ⟨e⟩
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  exact (i.moduleFinite_cohomology_pushforward_iff_of_isAffineHom k (unit C) 0).mp
    (h.coherent_finite _ _)

variable [B.IsCurveOver k] [E.IsCurveOver k] [Smooth (E ↘ Spec (.of k))]
  {f : X ⟶ B} [IsContraction f] {g : B ⟶ E} {a : X ⟶ E}

theorem stein_genus (h : RegularSurface k X)
    (base : f ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
    (over : a ≫ E ↘ Spec (.of k) = X ↘ Spec (.of k))
    (nc : ¬ (Set.range a).Subsingleton) (fac : f ≫ g = a)
    (gen : Scheme.genus k E = 1)
    (v : E ⟶ E) [v.IsOver (Spec (.of k))] [IsFinite v] [Flat v]
    [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [Module.Finite k (Cohomology (unit C) 0)] {q : W ⟶ X} {b : W ⟶ E} {r : W ⟶ C}
    (s : IsPullback q b a v) (t : IsPullback r b (C ↘ Spec (.of k)) (E ↘ Spec (.of k))) :
    Scheme.genus k B = 1 := by
  have := h.integral
  have := h.proper
  have : IsProper (a ≫ E ↘ Spec (.of k)) := by rw [over]; infer_instance
  have := IsProper.of_comp a (E ↘ Spec (.of k))
  have := dominant_to_curve (k := k) nc
  have : IsDominant g := by
    have : IsDominant (f ≫ g) := fac.symm ▸ ‹IsDominant a›
    exact .of_comp f g
  have bg : g ≫ E ↘ Spec (.of k) = B ↘ Spec (.of k) := by
    rw [← cancel_epi f, ← Category.assoc, fac, over, base]
  have : g.IsOver (Spec (.of k)) := ⟨bg⟩
  have := over_curve_finite g bg
  have := isNoetherian_of_finiteType (E ↘ Spec (.of k))
  have : TauCeti.AlgebraicGeometry.IsRegular E :=
    ⟨isRegularLocalRing_stalk_of_smooth (E ↘ Spec (.of k))⟩
  have rel : RelativeDimensionLE 1 (E ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by
      rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k]; simp)
  have := g.flat_of_isDominant_of_smooth (E ↘ Spec (.of k))
  let _ : ∀ y : CodimensionOnePoint E, IsDiscreteValuationRing (E.presheaf.stalk (y : E)) :=
    fun y ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
  have χ : eulerCharBelow k E (unit E) 2 = 0 := by
    rw [structure_euler (descend_constants a over h.constants), gen, Nat.cast_one, sub_self]
  obtain ⟨I, fin, ⟨e⟩⟩ := change_to_product s t
  have l : Nonempty ((pushforward a).obj (unit X) ≅ (pushforward g).obj (unit B)) := by
    rw [← fac]
    exact contraction_pushforward f g
  obtain ⟨u⟩ := l
  have z := euler_isogeny k v χ ((pushforward g).obj (unit B))
    (isFiniteLocallyFree_pushforward_unit g) (by
      rw [eulerCharBelow_congr k (((Scheme.Modules.pullback v).mapIso u.symm) ≪≫ e),
        eulerCharBelow_free]
      exact mul_eq_zero_of_right _ χ)
  rw [affine_euler k g] at z
  have eq := structure_euler (descend_constants f base h.constants)
  change eulerCharBelow k B (unit B) 2 = 0 at z
  omega

end Surfaces.Eff
