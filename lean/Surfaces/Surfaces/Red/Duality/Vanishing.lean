/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Trace
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear

/-! # Killing first cohomology using an affine nonvanishing locus -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules Filter

namespace Surfaces.Red.Ample

universe u

variable {X : Scheme.{u}} (F L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
  {U V : X.Opens}

abbrev twist (n : ℕ) :=
  Trace.multiply F (power L n) (tensorPowSection s n)

theorem extend (hU : IsAffineOpen U) {W : X.Opens} (le : W ≤ U)
    (eq : W = U ⊓ L.obj.nonvanishingLocus s) (t : Γ(F.obj, W)) :
    ∀ᶠ n in atTop, ∃ z : Γ(F.obj ⊗ TauCeti.tensorPow L.obj n, U),
      (F.obj ⊗ TauCeti.tensorPow L.obj n).presheaf.map (homOfLE le).op z =
        (twist F L s n).app W t := by
  let e := L.obj.presheaf.map U.leTop.op s
  have he : W = L.obj.nonvanishingLocus e := eq.trans (nonvanishingLocus_map _ _).symm
  clear eq
  subst W
  filter_upwards [eventually_exists_map_eq_tmulRight_tensorPowSection F.obj
    hU.isCompact hU.isQuasiSeparated e t] with n hn
  obtain ⟨z, hz⟩ := hn
  refine ⟨z, ?_⟩
  rw [Trace.multiply_app]
  change _ = tmulRight F.obj
    ((TauCeti.tensorPow L.obj n).presheaf.map _ (tensorPowSection s n)) t
  rw [map_tensorPowSection]
  rw [hz]
  unfold e
  rw [← Functor.map_comp_apply]
  congr 4

variable (hU : IsAffineOpen U) (hV : IsAffineOpen V) (cover : U ⊔ V = ⊤)
  (loc : L.obj.nonvanishingLocus s = V)

include hU hV cover loc in
theorem killed (x : Cohomology F.obj 1) :
    ∀ᶠ n in atTop, cohomologyMapLinear (twist F L s n) 1 x = 0 := by
  obtain ⟨t, rfl⟩ := mayerVietorisBoundaryLinear_surjective F.obj U V cover
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ hU 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ hV 0) x
  filter_upwards [extend F L s hU (W := U ⊓ V) inf_le_left (by rw [loc]) t] with n hn
  obtain ⟨z, hz⟩ := hn
  rw [mayerVietorisBoundaryLinear_naturality, ← LinearMap.mem_ker,
    ker_mayerVietorisBoundaryLinear, range_mayerVietorisSectionsDifferenceLinear]
  exact Submodule.mem_sup_left ⟨z, (sectionsRestrictionLinear_apply _ _ _).trans hz⟩

include hU hV cover loc in
theorem onto (n : ℕ) : Function.Surjective (cohomologyMapLinear (twist F L s n) 1) := by
  have : (F.obj ⊗ (power L n).obj).IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj
      ⟨_, (SheafOfModules.isInvertible X).prop_of_iso (F.tensorProductObjIso (power L n))
        (F.tensorProduct (power L n)).property⟩
  intro x
  obtain ⟨z, rfl⟩ := mayerVietorisBoundaryLinear_surjective (F.obj ⊗ (power L n).obj) U V cover
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ hU 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen _ hV 0) x
  let W := U ⊓ V
  have gen : W ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map W.leTop.op s) := by
    rw [nonvanishingLocus_map, loc]
    exact le_inf le_rfl inf_le_right
  obtain ⟨t, ht⟩ := (bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus
    F.obj _ gen n).2 z
  refine ⟨mayerVietorisBoundaryLinear F.obj U V cover t, ?_⟩
  rw [mayerVietorisBoundaryLinear_naturality, Trace.multiply_app]
  congr 1
  change tmulRight F.obj ((TauCeti.tensorPow L.obj n).presheaf.map _
    (tensorPowSection s n)) t = z
  rw [map_tensorPowSection]
  exact ht

include hU hV cover loc in
theorem acyclic_twist (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [FiniteDimensional k (Cohomology F.obj 1)] :
    ∃ n : ℕ, Subsingleton (Cohomology (F.obj ⊗ (power L n).obj) 1) := by
  let b := Module.finBasis k (Cohomology F.obj 1)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr fun i ↦
    killed F L s hU hV cover loc (b i)).exists
  have hz : cohomologyMapBaseLinear k X (twist F L s n) 1 = 0 :=
    b.ext fun i ↦ by
      simpa only [cohomologyMapBaseLinear_apply, cohomologyMapLinear_apply,
        LinearMap.zero_apply] using hn i
  refine ⟨n, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := onto F L s hU hV cover loc n x
  obtain ⟨c, rfl⟩ := onto F L s hU hV cover loc n y
  rw [cohomologyMapLinear_apply, cohomologyMapLinear_apply,
    ← cohomologyMapBaseLinear_apply k, ← cohomologyMapBaseLinear_apply k, hz,
    LinearMap.zero_apply, LinearMap.zero_apply]

end Surfaces.Red.Ample
