/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.AffineKilling
public import Surfaces.Red.Duality.Twisting

/-! # From multiplication on an affine cover to vanishing -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.Serre

universe u

variable {X : Scheme.{u}}

open Ample

variable (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (P : InvertibleSheaf X → Prop)
  (step : ∀ F, P F → P (product F L) ∧ Onto (Trace.multiply F L s))

include step in
theorem onto_power (F : InvertibleSheaf X) (hf : P F) (n : ℕ) :
    Onto (twist F L s n) := by
  induction n generalizing F with
  | zero =>
    rw [twist_zero]
    exact onto_iso _
  | succ n ih =>
    rw [twist_succ]
    obtain ⟨next, sur⟩ := step F hf
    exact sur.comp ((ih _ next).comp (onto_iso _))

variable [IsIntegral X] [CompactSpace X]
  (nv : Nonempty (L.obj.nonvanishingLocus s)) (aff : IsAffineOpen (L.obj.nonvanishingLocus s))
  (closed : ∀ F, P F → ∀ n, P (product F (power L n)))

include step nv aff closed in
/-- Starting with the affine nonvanishing locus, add one affine at a time.
Each step kills a given class on the larger open and is onto globally. -/
theorem kill_cover (F : InvertibleSheaf X) (hf : P F) (x : cohomologyOn F.obj 1 ⊤) :
    ∃ G : InvertibleSheaf X, P G ∧ ∃ f : F.obj ⟶ G.obj,
      Onto f ∧ cohomologyOnMap f 1 ⊤ x = 0 := by
  let V := L.obj.nonvanishingLocus s
  let Q (W : X.Opens) := ∃ G : InvertibleSheaf X, P G ∧ ∃ f : F.obj ⟶ G.obj,
    Onto f ∧ cohomologyOnRes G.obj 1 (le_top : W ≤ ⊤) (cohomologyOnMap f 1 ⊤ x) = 0
  have aux : Q (⊤ ⊔ V) := by
    refine compact_open_induction_on (P := fun W ↦ Q (W ⊔ V)) ⊤ isCompact_univ ?_ ?_
    · rw [bot_sup_eq]
      have := subsingleton_cohomologyOn_succ_of_isAffineOpen F.obj aff 0
      exact ⟨F, hf, 𝟙 _, onto_iso _, Subsingleton.elim _ _⟩
    rintro W _ ⟨U, hu⟩ prev
    change Q (W ⊔ U ⊔ V)
    rw [sup_comm W, sup_assoc]
    by_cases empty : U = ⊥
    · rwa [empty, bot_sup_eq]
    have : Nonempty U := Set.nonempty_coe_sort.mpr (Set.ne_empty_iff_nonempty.mp
      fun eq ↦ empty (SetLike.ext' eq))
    obtain ⟨G, hg, f, sur, eq⟩ := prev
    let y := cohomologyOnMap f 1 ⊤ x
    let z := cohomologyOnRes G.obj 1 (le_top : U ⊔ (W ⊔ V) ≤ ⊤) y
    have hz : cohomologyOnRes G.obj 1 le_sup_right z = 0 := by
      unfold z
      rw [cohomologyOnRes_comp_apply]
      exact eq
    obtain ⟨n, kill⟩ := kill_boundary G L s hu nv rfl le_sup_right z hz
    refine ⟨product G (power L n), closed G hg n, f ≫ twist G L s n,
      sur.comp (onto_power L s P step G hg n), ?_⟩
    rw [cohomologyOnMap_comp, ConcreteCategory.comp_apply, ← cohomologyOnMap_cohomologyOnRes]
    exact kill
  rw [top_sup_eq] at aux
  obtain ⟨G, hg, f, sur, eq⟩ := aux
  rw [cohomologyOnRes_refl] at eq
  exact ⟨G, hg, f, sur, eq⟩

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

include step nv aff closed in
/-- At the smallest dimension in a family of twists, every surjection is
injective. The affine cover then forces each class to vanish. -/
theorem vanish_min (h : RegularSurface k X) (F : InvertibleSheaf X) (hf : P F)
    (small : ∀ G : InvertibleSheaf X, P G →
      Module.finrank k (Cohomology F.obj 1) ≤ Module.finrank k (Cohomology G.obj 1)) :
    Subsingleton (Cohomology F.obj 1) := by
  have := h.coherent_finite F.obj 1
  suffices ∀ y : Cohomology F.obj 1, y = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro y
  obtain ⟨x, rfl⟩ := (cohomologyOnTopLinearEquiv F.obj 1).surjective y
  obtain ⟨G, hg, f, sur, killed⟩ := kill_cover L s P step nv aff closed F hf x
  have := h.coherent_finite G.obj 1
  have sur' : Function.Surjective (cohomologyMapBaseLinear k X f 1) := by
    intro z
    obtain ⟨w, hw⟩ := sur z
    exact ⟨w, by rwa [cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply]⟩
  have eq := le_antisymm (small G hg) (LinearMap.finrank_le_finrank_of_surjective sur')
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur'
  rw [map_zero, cohomologyMapBaseLinear_apply, cohomologyOnTopLinearEquiv_apply,
    ← cohomologyOnTopIso_hom_cohomologyOnMap, killed, map_zero]

end Surfaces.Red.Serre
