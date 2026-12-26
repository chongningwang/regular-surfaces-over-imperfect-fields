/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResolutionDimension
public import Surfaces.Red.Models.Local.ChartExtension
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections

/-! # Killing first cohomology by shifts over an affine base -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules Surfaces.Red Surfaces.Red.LinearSystem Surfaces.Red.Ample Surfaces.Red.Serre
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.RelativeSerreVanishing

universe u

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsIntegral X] [IsNoetherian X] (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
  (aff : IsAffineOpen (L.obj.nonvanishingLocus s)) (nv : Nonempty (L.obj.nonvanishingLocus s))
  (F : InvertibleSheaf X)

include aff nv in
theorem kill_finite (S : Finset (Cohomology F.obj 1)) :
    ∃ (G : InvertibleSheaf X) (f : F.obj ⟶ G.obj), Shift L s F G f ∧
      ∀ x ∈ S, cohomologyMapBaseLinear R X f 1 x = 0 := by
  let _ : DecidableEq (Cohomology F.obj 1) := Classical.typeDecidableEq _
  induction S using Finset.induction_on with
  | empty => exact ⟨_, _, identity_shift L s F, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert x S _ ih =>
    obtain ⟨G, f, hf, kill⟩ := ih
    have := subsingleton_cohomologyOn_succ_of_isAffineOpen G.obj aff 0
    obtain ⟨y, hy⟩ := (cohomologyOnTopLinearEquiv G.obj 1).surjective
      (cohomologyMapBaseLinear R X f 1 x)
    obtain ⟨H, g, hg, zero⟩ := supported L s nv rfl G le_top y (Subsingleton.elim _ _)
    refine ⟨H, f ≫ g, hf.comp hg, fun z hz ↦ ?_⟩
    rw [cohomologyMapBaseLinear_comp, LinearMap.comp_apply]
    rcases Finset.mem_insert.mp hz with rfl | h
    · rw [← hy, cohomologyMapBaseLinear_apply, cohomologyOnTopLinearEquiv_apply,
        ← cohomologyOnTopIso_hom_cohomologyOnMap, zero, map_zero]
    · rw [kill z h, map_zero]

include aff nv in
theorem eventually_zero [Module.Finite R (Cohomology F.obj 1)] :
    ∀ᶠ n : ℕ in atTop, ∀ G : InvertibleSheaf X, mk G = mk F * mk L ^ n →
      ∃ f : F.obj ⟶ G.obj, Function.Surjective (f.app (L.obj.nonvanishingLocus s)) ∧
        cohomologyMapBaseLinear R X f 1 = 0 := by
  obtain ⟨S, span⟩ := (Module.Finite.fg_top (R := R) (M := Cohomology F.obj 1))
  obtain ⟨H, f, hf, kill⟩ := kill_finite R L s aff nv F S
  have zero : cohomologyMapBaseLinear R X f 1 = 0 := by
    apply LinearMap.ext
    intro x
    apply (LinearMap.mem_ker.mp (show x ∈ LinearMap.ker (cohomologyMapBaseLinear R X f 1) from
      (Submodule.span_le.mpr (fun y hy ↦ LinearMap.mem_ker.mpr (kill y hy)) :
        Submodule.span R (↑S : Set (Cohomology F.obj 1)) ≤ _) (span.symm ▸ Submodule.mem_top)))
  obtain ⟨a, ha⟩ := hf.degree
  filter_upwards [eventually_ge_atTop a] with n hn G eq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk (product H (power L m)) = mk G by
    rw [product_mk, power_mk, ha, eq, pow_add, mul_assoc])
  refine ⟨(f ≫ twist H L s m) ≫ e.hom, ?_, ?_⟩
  · rw [Hom.comp_app]
    exact ((ConcreteCategory.isIso_iff_bijective _).mp
      (show IsIso (e.hom.app _) by infer_instance)).2.comp
        ((hf.comp (shift L s H m)).bij _ le_rfl).2
  · rw [cohomologyMapBaseLinear_comp, cohomologyMapBaseLinear_comp, zero,
      LinearMap.comp_zero, LinearMap.comp_zero]

end Surfaces.Eff.RelativeSerreVanishing
