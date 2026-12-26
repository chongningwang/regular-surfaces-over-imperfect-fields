/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SerrePowers

/-! # From powers to coherent twists -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules Surfaces.Red Surfaces.Red.LinearSystem Surfaces.Red.Ample Surfaces.Red.Serre
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.RelativeSerreVanishing

universe u

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsNoetherian X]
  (cd : ∀ K : X.Modules, K.IsFinitePresentation → Subsingleton (Cohomology K 2))

include R cd in
theorem generated (M : X.Modules) [M.IsFinitePresentation]
    (σ : SheafOfModules.GeneratingSections.{u} M) [hs : σ.IsFiniteType]
    (N : X.Modules) [N.IsFinitePresentation]
    (van : Subsingleton (Cohomology N 1)) : Subsingleton (Cohomology (M ⊗ N) 1) := by
  have : Finite σ.I := hs.finite
  let _ := Fintype.ofFinite σ.I
  let P : X.Modules := SheafOfModules.free σ.I
  let p : P ⟶ M := σ.π
  have : Epi p := σ.epi
  have : Epi (p ▷ N) := (tensorRight _).map_epi p
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have : HasBiproduct (C := X.Modules) fun _ : σ.I ↦ N := HasBiproduct.of_hasCoproduct _
  have : HasBiproduct (C := X.Modules) fun _ : σ.I ↦ 𝟙_ X.Modules := HasBiproduct.of_hasCoproduct _
  let e₀ : P ≅ (⨁ fun _ : σ.I ↦ 𝟙_ X.Modules) :=
    (TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) σ.I).symm
  let e : P ⊗ N ≅ (⨁ fun _ : σ.I ↦ N) :=
    whiskerRightIso e₀ N ≪≫ (tensorRight N).mapBiproduct _ ≪≫ biproduct.mapIso fun _ ↦ λ_ N
  have : (P ⊗ N).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have : (M ⊗ N).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have vs : Subsingleton (Cohomology (⨁ fun _ : σ.I ↦ N) 1) :=
    (cohomologyBiproductLinearEquiv R (fun _ : σ.I ↦ N) 1).toEquiv.subsingleton
  have : Subsingleton (Cohomology (P ⊗ N) 1) :=
    (cohomologyBaseLinearEquivOfIso R e 1).injective.subsingleton
  exact (onto R cd (p ▷ N)).subsingleton

include cd in
theorem coherent [IsIntegral X] (L : InvertibleSheaf X)
    (fin : Module.Finite R (Cohomology (power L 0).obj 1))
    {ι : Type u} [Finite ι] (s : ι → Γ(L.obj, ⊤))
    (cov : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤)
    (aff : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (M : X.Modules) [M.IsFinitePresentation] :
    ∀ᶠ n : ℕ in atTop, Subsingleton (Cohomology (M ⊗ (power L n).obj) 1) := by
  have gen (x : X) : ∃ t : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus t ∧
      IsAffineOpen (L.obj.nonvanishingLocus t) := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show x ∈ ⊤ from trivial))
    exact ⟨_, hi, aff i⟩
  obtain ⟨a, σ, hs⟩ := (eventually_exists_generatingSections_tensor_tensorPow M gen).exists
  obtain ⟨b, hb⟩ := eventually_atTop.mp (powers R cd L fin s cov aff)
  filter_upwards [eventually_ge_atTop (a + b)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ n by omega)
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk (power L (a + m)) =
      mk (product (power L a) (power L m)) by
    rw [product_mk, power_mk, power_mk, power_mk, pow_add])
  let d := whiskerLeftIso M e ≪≫ (α_ M (power L a).obj (power L m).obj).symm
  have fpa := InvertibleSheaf.isFinitePresentation_obj (power L a)
  have fpm := InvertibleSheaf.isFinitePresentation_obj (power L m)
  have : (M ⊗ (power L a).obj).IsFinitePresentation :=
    @TauCeti.SheafOfModules.isFinitePresentation_tensorObj _ _ _ _ X.sheaf _ _ inferInstance fpa
  have := generated R cd (M ⊗ (power L a).obj) σ (power L m).obj (hb m (by omega))
  exact (cohomologyBaseLinearEquivOfIso R d 1).injective.subsingleton

end Surfaces.Eff.RelativeSerreVanishing
