/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartValue

/-! # Exact constants of a binary cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial CategoryTheory.Limits

noncomputable section

namespace Binary

variable {k : Type u} [Field k] (D : Binary k) (i : Fin 2)
open Scheme.Modules

theorem values (a : Γ(D.curve, ⊤)) :
    ∃ c : k, ∀ i, chartValue (D.ι i) a = algebraMap k _ c := by
  have rel (i : Fin 2) :
      D.inc i (chartValue (D.ι i) a) = chartValue (D.j i ≫ D.ι i) a :=
    (chartValue_map (D.ι i) (D.inc i).toRingHom a).symm
  obtain ⟨c, e, f⟩ := D.chart_constants (chartValue (D.ι 0) a) (chartValue (D.ι 1) a)
    (by rw [rel, rel, D.glue.w])
  refine ⟨c, fun i ↦ ?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact e
  · exact f

theorem constants : Function.Bijective (baseRingToGlobalSections k D.curve) := by
  have : Nontrivial Γ(D.curve, ⊤) := (chartValue (D.ι 0)).domain_nontrivial
  refine ⟨(baseRingToGlobalSections k D.curve).injective, fun a ↦ ?_⟩
  obtain ⟨c, e⟩ := D.values a
  refine ⟨c, appTop_ext D.ι D.covered fun i ↦ chartValue_ext (D.ι i) ?_⟩
  exact (chartValue_constant (D.ι i) (D.ι_over i) c).trans (e i).symm

instance constants_iso : IsIso (D.curve ↘ Spec (.of k)).appTop := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)).mp
  convert D.constants using 1
  ext c
  exact (baseRingToGlobalSections_apply k D.curve c).symm

end Binary

end

end Surfaces.Eff
