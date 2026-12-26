/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Red.Duality.TopTrace

/-! # Extending a trace pairing from the inverse powers of one line

This variant of Red's TopTrace.of_lines only tests the twists used in
coherent presentations. On a product those twists can all be exterior.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red Scheme.Modules

namespace Surfaces.Eff.TraceExtension

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}
  {R : X.Modules} (tr : Cohomology R n →ₗ[k] k) (L : InvertibleSheaf X) [IsNoetherian X]
  (hL : ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
    IsAffineOpen (L.obj.nonvanishingLocus s))
  (cofinal : ∀ b : ℕ, ∃ i ≥ b, Function.Bijective
    (fun b : (Ample.power L i).dual.obj ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n)))

include hL cofinal

private theorem perfect_cover (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (P : X.Modules) (_ : P.IsFinitePresentation) (q : P ⟶ M), Epi q ∧
      Function.Bijective (fun b : P ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n)) := by
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1
    (eventually_exists_generatingSections_tensor_tensorPow M hL)
  obtain ⟨n, hn, bij⟩ := cofinal b
  obtain ⟨σ, hs⟩ := hb n hn
  let W := Ample.power L n
  let N := W.dual.obj
  let P : X.Modules := SheafOfModules.free σ.I
  let p : P ⟶ M ⊗ W.obj := σ.π
  have : Epi p := σ.epi
  have : Epi (p ▷ N) := (tensorRight _).map_epi p
  let d : (M ⊗ W.obj) ⊗ N ≅ M :=
    α_ M W.obj N ≪≫ whiskerLeftIso M W.evaluationDualIso ≪≫ ρ_ M
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have : HasBiproduct (C := X.Modules) fun _ : σ.I ↦ N := HasBiproduct.of_hasCoproduct _
  have : HasBiproduct (C := X.Modules) fun _ : σ.I ↦ 𝟙_ X.Modules := HasBiproduct.of_hasCoproduct _
  let e₀ : P ≅ (⨁ fun _ : σ.I ↦ 𝟙_ X.Modules) :=
    (TauCeti.SheafOfModules.biproductIsoFree (R := X.sheaf) σ.I).symm
  let e : P ⊗ N ≅ (⨁ fun _ : σ.I ↦ N) :=
    whiskerRightIso e₀ N ≪≫ (tensorRight N).mapBiproduct _ ≪≫ biproduct.mapIso fun _ ↦ λ_ N
  have fp : (P ⊗ N).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  exact ⟨_, (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e fp,
    e.inv ≫ p ▷ N ≫ d.hom, inferInstance, TopTrace.perfect_sum tr _ (fun _ ↦ bij)⟩

/-- A perfect pairing on the cover detects morphisms out of its quotient. -/
private theorem pairing_injective (M : X.Modules) [M.IsFinitePresentation] :
    Function.Injective (fun b : M ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n)) := by
  obtain ⟨P, fp, q, epi, bij⟩ := perfect_cover tr L hL cofinal M
  intro b c eq
  apply (cancel_epi q).mp
  apply bij.1
  change tr.comp (cohomologyMapBaseLinear k X b n) = _ at eq
  simp only [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, eq]

/-- Arbitrarily large exponents suffice since each coherent presentation
can be chosen beyond any prescribed bound. -/
theorem of_cofinal_powers
    (onto : ∀ {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
      (q : M ⟶ N) [Epi q], Function.Surjective (cohomologyMap q n)) :
    TraceDuality k X n R := by
  refine ⟨tr, fun M fp ↦ ⟨pairing_injective tr L hL cofinal M, fun φ ↦ ?_⟩⟩
  obtain ⟨P, fin, q, epi, bij⟩ := perfect_cover tr L hL cofinal M
  obtain ⟨g, hg⟩ := bij.2 (φ.comp (cohomologyMapBaseLinear k X q n))
  change tr.comp (cohomologyMapBaseLinear k X g n) = _ at hg
  have hz : kernel.ι q ≫ g = 0 := by
    apply pairing_injective tr L hL cofinal (kernel q)
    simp only [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, hg,
      cohomologyMapBaseLinear_zero, LinearMap.comp_zero]
    rw [LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp, kernel.condition,
      cohomologyMapBaseLinear_zero, LinearMap.comp_zero]
  refine ⟨Abelian.epiDesc q g hz, ?_⟩
  have surj : Function.Surjective (cohomologyMapBaseLinear k X q n) := by
    rw [coe_cohomologyMapBaseLinear]
    exact onto q
  ext x
  obtain ⟨y, rfl⟩ := surj x
  rw [← Abelian.comp_epiDesc q g hz, cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc] at hg
  exact DFunLike.congr_fun hg y

omit cofinal
/-- Right exactness in top degree extends the pairing from negative powers
of one line to every coherent module. -/
theorem of_powers
    (perf : ∀ i : ℕ, Function.Bijective
      (fun b : (Ample.power L i).dual.obj ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n)))
    (onto : ∀ {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
      (q : M ⟶ N) [Epi q], Function.Surjective (cohomologyMap q n)) :
    TraceDuality k X n R :=
  of_cofinal_powers tr L hL (fun b ↦ ⟨b, le_rfl, perf b⟩) onto

end Surfaces.Eff.TraceExtension
