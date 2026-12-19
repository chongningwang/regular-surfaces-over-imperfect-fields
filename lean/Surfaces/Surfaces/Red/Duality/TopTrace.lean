/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Trace
public import Surfaces.Red.Duality.Powers
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
public import TauCeti.AlgebraicGeometry.Cohomology.DimensionShifting

/-! # Extending a trace pairing from invertible sheaves to coherent sheaves -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.TopTrace

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {n : ℕ}

/-- A nonzero map between invertible sheaves surjects on top cohomology
when restrictions to proper Cartier subschemes vanish in that degree. -/
theorem surjective (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] {n : ℕ} (L W : InvertibleSheaf X)
    (van : ∀ (I : X.IdealSheafData), I.IsEffectiveCartier → I.support ≠ ⊤ →
      Subsingleton (Cohomology (W.obj ⊗ I.pushforwardSubscheme) n))
    (f : L.obj ⟶ W.obj) (ne : f ≠ 0) :
    Function.Surjective (cohomologyMapBaseLinear k X f n) := by
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have : (tensorRight W.obj).IsEquivalence := by
    rw [← W.tensorRightDualEquivalence_inverse]
    infer_instance
  have : (tensorLeft W.obj).IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight W.obj).symm
  obtain ⟨N, rep⟩ := mk_surjective ((mk W)⁻¹ * mk L)
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk (W.tensorProduct N) = mk L by
    rw [mk_tensorProduct, rep, mul_inv_cancel_left])
  let i := (W.tensorProductObjIso N).symm ≪≫ e
  obtain ⟨a, ha⟩ := (tensorLeft W.obj).map_surjective
    (X := N.obj) (Y := 𝟙_ X.Modules) (i.hom ≫ f ≫ (ρ_ W.obj).inv)
  have na : a ≠ 0 := by
    intro z
    rw [z, Functor.map_zero] at ha
    exact ne ((Limits.comp_eq_zero_iff_of_mono _).mp
      ((Limits.comp_eq_zero_iff_of_epi _).mp ha.symm))
  have := N.mono_of_ne_zero_to_unit a na
  let I := a.imageIdealSheaf
  have eff : I.IsEffectiveCartier := N.isEffectiveCartier_imageIdealSheaf a
  have vanish := van I eff (by
    obtain ⟨x, hx⟩ := a.nonempty_compl_support_imageIdealSheaf na
    intro eq
    exact hx (show x ∈ I.support by rw [eq]; trivial))
  have surj : Function.Surjective (cohomologyMapBaseLinear k X (W.obj ◁ I.sheafι) n) := by
    rw [coe_cohomologyMapBaseLinear]
    exact fun y ↦ (exact_cohomologyMap_cohomologyMap
      (I.shortExact_tensor_toPushforwardSubscheme W.obj) n y).mp (@Subsingleton.elim _ vanish _ _)
  let j := i.symm ≪≫ whiskerLeftIso W.obj a.imageIdealSheafIso
  have fac : f = j.hom ≫ W.obj ◁ I.sheafι ≫ (ρ_ W.obj).hom := by
    change W.obj ◁ a = _ at ha
    dsimp only [j, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, I]
    change f = (i.inv ≫ W.obj ◁ a.imageIdealSheafIso.hom) ≫ _ ≫ _
    erw [Category.assoc, ← Category.assoc (W.obj ◁ _), ← MonoidalCategory.whiskerLeft_comp,
      a.imageIdealSheafIso_hom_ι, ha]
    simp
  rw [fac, cohomologyMapBaseLinear_comp, cohomologyMapBaseLinear_comp]
  intro x
  obtain ⟨y, rfl⟩ := (cohomologyBaseLinearEquivOfIso k (ρ_ W.obj) n).surjective x
  rw [cohomologyBaseLinearEquivOfIso_apply]
  obtain ⟨z, rfl⟩ := surj y
  obtain ⟨w, rfl⟩ := (cohomologyBaseLinearEquivOfIso k j n).surjective z
  exact ⟨w, by simp only [LinearMap.comp_apply, cohomologyBaseLinearEquivOfIso_apply]⟩

open Trace

theorem perfect_line (L M W : InvertibleSheaf X) (tr : Cohomology W.obj n →ₗ[k] k)
    (ne : tr ≠ 0) (eq : mk L * mk M = mk W)
    [FiniteDimensional k (Cohomology L.obj n)] [FiniteDimensional k (Cohomology M.obj 0)]
    (surj : ∀ f : L.obj ⟶ W.obj, f ≠ 0 →
      Function.Surjective (cohomologyMapBaseLinear k X f n))
    (dim : Module.finrank k (Cohomology L.obj n) = Module.finrank k (Cohomology M.obj 0)) :
    Function.Bijective (fun f : L.obj ⟶ W.obj ↦ tr.comp (cohomologyMapBaseLinear k X f n)) := by
  obtain ⟨e⟩ := mk_eq_mk_iff.mp ((mk_tensorProduct L M).trans eq)
  let i := (InvertibleSheaf.tensorProductObjIso L M).symm ≪≫ e
  let F : Γ(M.obj, ⊤) →ₗ[k] Module.Dual k (Cohomology L.obj n) :=
    { toFun := fun s ↦ tr.comp (cohomologyMapBaseLinear k X (multiply L M s ≫ i.hom) n)
      map_add' := fun s t ↦ by
        rw [multiply_add, Preadditive.add_comp, cohomologyMapBaseLinear_add, LinearMap.comp_add]
      map_smul' := fun r s ↦ by
        rw [base_smul_globalSections, multiply_smul, Category.assoc, cohomologyMapBaseLinear_comp]
        ext z
        simp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
        rw [← LinearMap.map_smul, ← LinearMap.map_smul, base_smul_cohomology, cohomology_smul]
        simp only [cohomologyMapBaseLinear_apply] }
  let g := fun s : Γ(M.obj, ⊤) ↦ multiply L M s ≫ i.hom
  have bij : Function.Bijective g :=
    (Iso.homCongr (Iso.refl L.obj) i).bijective.comp (multiply_bijective L M)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro s hs
    by_cases zero : g s = 0
    · apply bij.1
      rw [zero]
      apply add_left_cancel (a := g 0)
      unfold g
      rw [add_zero, ← Preadditive.add_comp, ← multiply_add, add_zero]
    · apply (ne _).elim
      ext x
      obtain ⟨y, rfl⟩ := surj (g s) zero x
      exact DFunLike.congr_fun hs y
  have := Module.Finite.of_surjective (cohomologyZeroBaseLinearEquiv k X M.obj).toLinearMap
    (cohomologyZeroBaseLinearEquiv k X M.obj).surjective
  have rank :
      Module.finrank k Γ(M.obj, ⊤) = Module.finrank k (Module.Dual k (Cohomology L.obj n)) := by
    rw [Subspace.dual_finrank_eq, dim, finrank_cohomology_zero_eq_finrank_globalSections]
  apply (Function.Bijective.of_comp_iff _ bij).mp
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj⟩

variable {R : X.Modules} (tr : Cohomology R n →ₗ[k] k)

/-- Pairing with a fixed trace commutes with finite direct sums. -/
theorem perfect_sum {I : Type u} [Finite I] (f : I → X.Modules) [HasBiproduct f]
    (perf : ∀ i, Function.Bijective
      (fun b : f i ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n))) :
    Function.Bijective (fun b : (⨁ f) ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n)) := by
  have : Fintype I := .ofFinite I
  constructor
  · intro b c eq
    apply biproduct.hom_ext'
    intro i
    apply (perf i).1
    change tr.comp (cohomologyMapBaseLinear k X b n) = _ at eq
    simp only [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, eq]
  · intro φ
    choose g hg using fun i ↦ (perf i).2
      (φ.comp (cohomologyMapBaseLinear k X (biproduct.ι f i) n))
    refine ⟨biproduct.desc g, ?_⟩
    ext x
    obtain ⟨v, rfl⟩ := (cohomologyBiproductLinearEquiv k f n).symm.surjective x
    rw [cohomologyBiproductLinearEquiv_symm_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : (tr.comp (cohomologyMapBaseLinear k X (biproduct.desc g) n)).comp
        (cohomologyMapBaseLinear k X (biproduct.ι f i) n) =
        φ.comp (cohomologyMapBaseLinear k X (biproduct.ι f i) n) := by
      rw [LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp, biproduct.ι_desc]
      exact hg i
    exact DFunLike.congr_fun h (v i)

variable {a : LineBundleClass X} (amp : a.IsAmple)
    (perf : ∀ L : InvertibleSheaf X, Function.Bijective
      (fun b : L.obj ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n)))

include amp perf in
/-- Twist until globally generated, then untwist the free cover. -/
theorem perfect_cover (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (P : X.Modules) (_ : P.IsFinitePresentation) (q : P ⟶ M), Epi q ∧
      Function.Bijective (fun b : P ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n)) := by
  obtain ⟨L, ι, fin, s, cov, aff⟩ := Ample.common amp
  have := amp.compactSpace
  have hL : ∀ x : X, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
      IsAffineOpen (L.obj.nonvanishingLocus s) := by
    intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show x ∈ ⊤ from trivial))
    exact ⟨s i, hi, aff i⟩
  obtain ⟨n, σ, hs⟩ := (eventually_exists_generatingSections_tensor_tensorPow M hL).exists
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
    e.inv ≫ p ▷ N ≫ d.hom, inferInstance, perfect_sum tr _ (fun _ ↦ perf W.dual)⟩

include amp perf in
/-- A map is detected on a cover, hence by its functional on first cohomology. -/
theorem pairing_injective (M : X.Modules) [M.IsFinitePresentation] :
    Function.Injective (fun b : M ⟶ R ↦ tr.comp (cohomologyMapBaseLinear k X b n)) := by
  obtain ⟨P, fp, q, epi, bij⟩ := perfect_cover tr amp perf M
  intro b c eq
  apply (cancel_epi q).mp
  apply bij.1
  change tr.comp (cohomologyMapBaseLinear k X b n) = _ at eq
  simp only [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, eq]

variable [IsNoetherian X]

include amp perf in
/-- Top cohomology is right exact, so a functional lifts to a map on a
presentation by invertible sheaves and the map descends through its kernel. -/
theorem of_lines
    (onto : ∀ {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
      (q : M ⟶ N) [Epi q], Function.Surjective (cohomologyMap q n)) :
    TraceDuality k X n R := by
  refine ⟨tr, fun M fp ↦ ⟨pairing_injective tr amp perf M, fun φ ↦ ?_⟩⟩
  obtain ⟨P, fin, q, epi, bij⟩ := perfect_cover tr amp perf M
  obtain ⟨g, hg⟩ := bij.2 (φ.comp (cohomologyMapBaseLinear k X q n))
  change tr.comp (cohomologyMapBaseLinear k X g n) = _ at hg
  have hz : kernel.ι q ≫ g = 0 := by
    apply pairing_injective tr amp perf (kernel q)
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

end Surfaces.Red.TopTrace
