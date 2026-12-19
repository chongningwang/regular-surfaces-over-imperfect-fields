/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.FirstOrder

/-! # Extending first cohomology classes from a nonvanishing locus -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open Ample Serre

variable (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) {F G H : InvertibleSheaf X}

/-- A twist that changes neither the sections nor their restrictions
inside the chosen chart. -/
structure Shift (F G : InvertibleSheaf X) (f : F.obj ⟶ G.obj) : Prop where
  degree : ∃ n : ℕ, mk G = mk F * mk L ^ n
  bij : ∀ U : X.Opens, U ≤ L.obj.nonvanishingLocus s → Function.Bijective (f.app U)

theorem identity_shift (F : InvertibleSheaf X) : Shift L s F F (𝟙 _) :=
  ⟨⟨0, by rw [pow_zero, mul_one]⟩, fun U _ ↦ by rw [Hom.id_app]; exact Function.bijective_id⟩

theorem shift (F : InvertibleSheaf X) (n : ℕ) :
    Shift L s F (product F (power L n)) (twist F L s n) := by
  refine ⟨⟨n, by rw [product_mk, power_mk]⟩, fun U le ↦ ?_⟩
  have gen : U ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map U.leTop.op s) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl le
  have bij := bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus F.obj _ gen n
  have eq : ⇑((twist F L s n).app U) =
      ⇑(tmulRight F.obj (tensorPowSection (L.obj.presheaf.map U.leTop.op s) n)) := by
    funext t
    rw [Trace.multiply_app]
    change tmulRight F.obj ((TauCeti.tensorPow L.obj n).presheaf.map _
      (tensorPowSection s n)) t = _
    rw [map_tensorPowSection]
  rw [eq]
  exact bij

theorem Shift.comp {L : InvertibleSheaf X} {s : Γ(L.obj, ⊤)}
    {f : F.obj ⟶ G.obj} {g : G.obj ⟶ H.obj}
    (a : Shift L s F G f) (b : Shift L s G H g) : Shift L s F H (f ≫ g) := by
  obtain ⟨i, hi⟩ := a.degree
  obtain ⟨j, hj⟩ := b.degree
  exact ⟨⟨i + j, by rw [hj, hi, mul_assoc, pow_add]⟩, fun U le ↦
    (b.bij U le).comp (a.bij U le)⟩

variable {U V W : X.Opens}

/-- Glue two compatible degree-one classes. -/
theorem glue (M : X.Modules) (x : cohomologyOn M 1 U) (y : cohomologyOn M 1 W)
    (eq : cohomologyOnRes M 1 (inf_le_left : U ⊓ W ≤ U) x =
      cohomologyOnRes M 1 inf_le_right y) :
    ∃ z : cohomologyOn M 1 (U ⊔ W), cohomologyOnRes M 1 le_sup_left z = x ∧
      cohomologyOnRes M 1 le_sup_right z = y := by
  obtain ⟨z, hz⟩ := (exact_mayerVietorisToProdLinear_mayerVietorisFromProdLinear M U W 1
    (x, y)).mp (by rw [mayerVietorisFromProdLinear_apply]; exact sub_eq_zero.mpr eq)
  rw [mayerVietorisToProdLinear_apply, Prod.mk.injEq] at hz
  exact ⟨z, hz⟩

variable [IsIntegral X] [IsNoetherian X] (nv : Nonempty V) (loc : L.obj.nonvanishingLocus s = V)

include nv loc in
/-- Kill a class supported outside V by adding affine opens to V. -/
theorem supported (F : InvertibleSheaf X) (le : V ≤ W) (x : cohomologyOn F.obj 1 W)
    (zero : cohomologyOnRes F.obj 1 le x = 0) :
    ∃ (G : InvertibleSheaf X) (f : F.obj ⟶ G.obj),
      Shift L s F G f ∧ cohomologyOnMap f 1 W x = 0 := by
  let Q (T : X.Opens) := ∀ a : T ≤ W, ∃ (G : InvertibleSheaf X) (f : F.obj ⟶ G.obj),
    Shift L s F G f ∧ cohomologyOnRes G.obj 1 a (cohomologyOnMap f 1 W x) = 0
  have aux : Q (W ⊔ V) := by
    refine compact_open_induction_on (P := fun T ↦ Q (T ⊔ V)) W
      (TopologicalSpace.NoetherianSpace.isCompact _) ?_ ?_
    · rw [bot_sup_eq]
      intro _
      exact ⟨F, 𝟙 _, identity_shift L s F, by rw [cohomologyOnMap_id]; exact zero⟩
    rintro T _ ⟨A, ha⟩ prev
    change Q (T ⊔ A ⊔ V)
    rw [sup_comm T, sup_assoc]
    by_cases empty : A = ⊥
    · rwa [empty, bot_sup_eq]
    have : Nonempty A := Set.nonempty_coe_sort.mpr (Set.ne_empty_iff_nonempty.mp
      fun eq ↦ empty (SetLike.ext' eq))
    intro a
    obtain ⟨G, f, hf, hz⟩ := prev (le_sup_right.trans a)
    let z := cohomologyOnRes G.obj 1 a (cohomologyOnMap f 1 W x)
    have van : cohomologyOnRes G.obj 1 le_sup_right z = 0 := by
      unfold z
      rw [cohomologyOnRes_comp_apply]
      exact hz
    obtain ⟨n, hn⟩ := kill_boundary G L s ha nv loc le_sup_right z van
    refine ⟨_, _, hf.comp (shift L s G n), ?_⟩
    rw [cohomologyOnMap_comp, ConcreteCategory.comp_apply, ← cohomologyOnMap_cohomologyOnRes]
    exact hn
  rw [sup_eq_left.mpr le] at aux
  obtain ⟨G, f, hf, hz⟩ := aux le_rfl
  rw [cohomologyOnRes_refl] at hz
  exact ⟨G, f, hf, hz⟩

include nv loc in
/-- The obstruction to extending across U vanishes on the affine U ∩ V.
Glue it to zero on V, then kill the result by a twist. -/
theorem obstruction (F : InvertibleSheaf X) (aff : IsAffineOpen U) (le : V ≤ W)
    (x : cohomologyOn F.obj 1 W) :
    ∃ (G : InvertibleSheaf X) (f : F.obj ⟶ G.obj), Shift L s F G f ∧
      ∃ z : cohomologyOn G.obj 1 (U ⊔ W),
        cohomologyOnRes G.obj 1 le_sup_right z = cohomologyOnMap f 1 W x := by
  have ha := aff.nonvanishingLocus (L.obj.presheaf.map U.leTop.op s)
  rw [nonvanishingLocus_map, loc] at ha
  have hb : IsAffineOpen (U ⊓ W ⊓ V) := by rwa [inf_assoc, inf_eq_right.mpr le]
  have := subsingleton_cohomologyOn_succ_of_isAffineOpen F.obj hb 0
  let y := cohomologyOnRes F.obj 1 (inf_le_right : U ⊓ W ≤ W) x
  obtain ⟨w, hw, hw'⟩ := glue F.obj y (0 : cohomologyOn F.obj 1 V) (Subsingleton.elim _ _)
  obtain ⟨G, f, hf, kill⟩ := supported L s nv loc F le_sup_right w hw'
  refine ⟨G, f, hf, ?_⟩
  have zero : cohomologyOnRes G.obj 1 (inf_le_right : U ⊓ W ≤ W)
      (cohomologyOnMap f 1 W x) = 0 := by
    rw [← cohomologyOnMap_cohomologyOnRes]
    change cohomologyOnMap f 1 _ y = 0
    rw [← hw, cohomologyOnMap_cohomologyOnRes, kill, map_zero]
  obtain ⟨z, _, hz⟩ := glue G.obj (0 : cohomologyOn G.obj 1 U)
    (cohomologyOnMap f 1 W x) (by rw [zero, map_zero])
  exact ⟨z, hz⟩

include nv loc in
/-- Extend any class on V to the whole surface, changing the bundle only
by twists which are trivialized on V. -/
theorem extend_class (F : InvertibleSheaf X) (x : cohomologyOn F.obj 1 V) :
    ∃ (G : InvertibleSheaf X) (f : F.obj ⟶ G.obj), Shift L s F G f ∧
      ∃ z : cohomologyOn G.obj 1 ⊤,
        cohomologyOnRes G.obj 1 le_top z = cohomologyOnMap f 1 V x := by
  let Q (T : X.Opens) := ∀ a : V ≤ T, ∃ (G : InvertibleSheaf X) (f : F.obj ⟶ G.obj),
    Shift L s F G f ∧ ∃ z : cohomologyOn G.obj 1 T,
      cohomologyOnRes G.obj 1 a z = cohomologyOnMap f 1 V x
  have aux : Q (⊤ ⊔ V) := by
    refine compact_open_induction_on (P := fun T ↦ Q (T ⊔ V)) ⊤ isCompact_univ ?_ ?_
    · rw [bot_sup_eq]
      intro _
      exact ⟨F, 𝟙 _, identity_shift L s F, x, by rw [cohomologyOnRes_refl, cohomologyOnMap_id]⟩
    rintro T _ ⟨A, ha⟩ prev
    change Q (T ⊔ A ⊔ V)
    rw [sup_comm T, sup_assoc]
    intro _
    obtain ⟨G, f, hf, z, hz⟩ := prev le_sup_right
    obtain ⟨H, g, hg, w, hw⟩ := obstruction L s nv loc G ha le_sup_right z
    refine ⟨H, _, hf.comp hg, w, ?_⟩
    rw [← cohomologyOnRes_comp_apply _ _ (le_sup_right : V ≤ T ⊔ V) le_sup_right,
      hw, ← cohomologyOnMap_cohomologyOnRes, hz, cohomologyOnMap_comp,
      ConcreteCategory.comp_apply]
  rw [top_sup_eq] at aux
  exact aux le_top

end Surfaces.Red.LinearSystem
