/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SerreShift

/-! # Vanishing for powers on a scheme of cohomological dimension one -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules Surfaces.Red Surfaces.Red.LinearSystem Surfaces.Red.Ample Surfaces.Red.Serre
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.RelativeSerreVanishing

universe u


variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsNoetherian X]
  (cd : ∀ K : X.Modules, K.IsFinitePresentation → Subsingleton (Cohomology K 2))

include cd in
theorem onto {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (q : M ⟶ N) [Epi q] : Function.Surjective (cohomologyMapBaseLinear R X q 1) := by
  have a : (ShortComplex.kernelSequence q).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  have sur : Function.Surjective (cohomologyMap q 1) :=
    cohomologyMap_surjective a 1 2 rfl (cd _ (isFinitePresentation_kernel q))
  intro x
  obtain ⟨y, hy⟩ := sur x
  exact ⟨y, by rw [cohomologyMapBaseLinear_apply, cohomologyFunctor_map]; exact hy⟩

include cd in
theorem sum_vanish {ι : Type u} [Finite ι] {M N : X.Modules} [N.IsFinitePresentation]
    [HasBiproduct (fun _ : ι ↦ M)] [(⨁ fun _ : ι ↦ M).IsFinitePresentation]
    (f : ι → (M ⟶ N)) (epi : Epi (biproduct.desc f))
    (kill : ∀ i, cohomologyMapBaseLinear R X (f i) 1 = 0) :
    Subsingleton (Cohomology N 1) := by
  let _ := Fintype.ofFinite ι
  suffices ∀ x : Cohomology N 1, x = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  obtain ⟨y, rfl⟩ := onto R cd (biproduct.desc f) x
  obtain ⟨v, rfl⟩ := (cohomologyBiproductLinearEquiv R (fun _ : ι ↦ M) 1).symm.surjective y
  rw [cohomologyBiproductLinearEquiv_symm_apply, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, biproduct.ι_desc, kill]
  rfl

include cd in
theorem powers [IsIntegral X] (L : InvertibleSheaf X)
    (fin : Module.Finite R (Cohomology (power L 0).obj 1))
    {ι : Type u} [Finite ι] (s : ι → Γ(L.obj, ⊤))
    (cov : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤)
    (aff : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i))) :
    ∀ᶠ n : ℕ in atTop, Subsingleton (Cohomology (power L n).obj 1) := by
  classical
  let _ := Fintype.ofFinite ι
  let V (i : ι) := L.obj.nonvanishingLocus (s i)
  let I := {i : ι // Nonempty (V i)}
  have cover : (⨆ i : I, V i.val) = ⊤ := by
    refine top_unique fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge hx)
    exact (le_iSup (fun j : I ↦ V j.val) ⟨i, ⟨⟨x, hi⟩⟩⟩) hi
  let F := power L 0
  filter_upwards [eventually_all.mpr fun i : I ↦
    eventually_zero R L (s i.val) (aff _) i.property F] with n hn
  let G := power L n
  choose f sur kill using fun i : I ↦ hn i G (by
    rw [show mk G = mk L ^ n from power_mk L n, show mk F = mk L ^ 0 from power_mk L 0,
      pow_zero, one_mul])
  have bp : HasBiproduct (C := X.Modules) fun _ : I ↦ F.obj := HasBiproduct.of_hasCoproduct _
  let e : (⨁ fun _ : I ↦ F.obj) ≅ (SheafOfModules.free I : X.Modules) :=
    TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) I
  have fp : (⨁ fun _ : I ↦ F.obj).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e.symm inferInstance
  have fg : G.obj.IsFinitePresentation := InvertibleSheaf.isFinitePresentation_obj G
  have epi : Epi (biproduct.desc f) := by
    refine @Hom.epi_of_forall_surjective_app X _ G.obj (InvertibleSheaf.isQuasicoherent_obj G)
      (biproduct.desc f) I (fun i ↦ V i.val) (fun i ↦ aff i.val) cover ?_
    intro i x
    obtain ⟨y, rfl⟩ := sur i x
    refine ⟨(biproduct.ι (fun _ : I ↦ F.obj) i).app _ y, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, biproduct.ι_desc]
  exact @sum_vanish R _ X _ _ cd I _ F.obj G.obj fg bp fp f epi kill

end Surfaces.Eff.RelativeSerreVanishing
