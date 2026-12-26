/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SerreGeneration
public import Surfaces.Eff.CoherentImage

/-! # Relative Serre vanishing over a fixed affine chart -/

public section

open CategoryTheory Functor.LaxMonoidal MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry Filter
open Scheme.Modules Surfaces.Red Surfaces.Red.Ample Surfaces.Red.Serre
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.RelativeSerreVanishing

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  [IsNormalScheme Y] [IsIntegral Y] [IsNoetherian Y] [IsProper (Y ↘ Spec (.of k))]
  (A : Desingularization (Y ↘ Spec (.of k)))

theorem chart (U : Y.Opens) (hu : IsAffineOpen U) (ne : Nonempty U)
    (L : InvertibleSheaf A.Y) {ι : Type u} [Finite ι] (s : ι → Γ(L.obj, ⊤))
    (cov : (⨆ i, L.obj.nonvanishingLocus (s i)) = ⊤)
    (aff : ∀ i, IsAffineOpen (L.obj.nonvanishingLocus (s i)))
    (G : A.Y.Modules) [G.IsFinitePresentation] :
    ∀ᶠ n : ℕ in atTop,
      Subsingleton (Cohomology ((G ⊗ (power L n).obj).restrict (A.σ ⁻¹ᵁ U).ι) 1) := by
  have := A.regular.integral
  have := A.regular.proper
  have := isNoetherian_of_finiteType (A.Y ↘ Spec (.of k))
  let W := A.σ ⁻¹ᵁ U
  let j := W.ι
  have : Nonempty W.toScheme := by
    obtain ⟨y, hy, hi⟩ := (IsModification.dense_isoLocus A.σ).inter_open_nonempty
      U U.isOpen (Set.nonempty_coe_sort.mp ne)
    have := A.σ.le_isoLocus_iff.mp (le_refl A.σ.isoLocus)
    obtain ⟨x, hx⟩ := (A.σ ∣_ A.σ.isoLocus).homeomorph.surjective ⟨y, hi⟩
    have eq : A.σ x.val = y := (morphismRestrict_base_coe A.σ _ x).symm.trans
      (congrArg Subtype.val hx)
    exact ⟨⟨x.val, show A.σ x.val ∈ U from eq.symm ▸ hy⟩⟩
  have := isIntegral_of_isOpenImmersion j
  have := isNoetherian_of_finiteType j
  have : IsAffine U.toScheme := hu
  have : IsAffineHom U.ι := IsAffineHom.of_comp U.ι (Y ↘ Spec (.of k))
  have : IsAffineHom j := MorphismProperty.of_isPullback (isPullback_morphismRestrict A.σ U)
    inferInstance
  let R := Γ(Y, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hu⟩
  obtain ⟨φ, eq⟩ := Spec.map_surjective (hu.fromSpec ≫ Y ↘ Spec (.of k))
  algebraize [φ.hom]
  let _ : W.toScheme.Over (Spec R) := ⟨(A.σ ∣_ U) ≫ hu.isoSpec.hom⟩
  have : IsProper (W.toScheme ↘ Spec R) :=
    inferInstanceAs (IsProper ((A.σ ∣_ U) ≫ hu.isoSpec.hom))
  have w : j ≫ A.Y ↘ Spec (.of k) = (W.toScheme ↘ Spec R) ≫ Spec.algebraMap k R := by
    change W.ι ≫ _ = ((A.σ ∣_ U) ≫ hu.isoSpec.hom) ≫ Spec.map φ
    have comm : A.σ ≫ Y ↘ Spec (.of k) = A.Y ↘ Spec (.of k) := A.comm
    rw [← comm, ← Category.assoc, ← morphismRestrict_ι, eq, Category.assoc,
      Category.assoc, ← Category.assoc hu.isoSpec.hom, hu.isoSpec_hom_fromSpec]
  let P := (InvertibleSheaf.pullback j).obj L
  let t (i : ι) : Γ(P.obj, ⊤) := j.pullbackSections L.obj ⊤ (s i)
  have loc (i : ι) : P.obj.nonvanishingLocus (t i) = j ⁻¹ᵁ L.obj.nonvanishingLocus (s i) :=
    Ample.locus j L.obj (s i) (aff i)
  have cover : (⨆ i, P.obj.nonvanishingLocus (t i)) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show j x ∈ ⊤ from trivial))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, by rw [loc]; exact hi⟩
  have fin := finite_over_affine A.regular j w (power P 0).obj 1
  filter_upwards [coherent R (resolutionDimensionOne k A U hu) P fin t cover
    (fun i ↦ (loc i).symm ▸ (aff i).preimage j) (G.restrict j)] with n van
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk ((InvertibleSheaf.pullback j).obj (power L n)) =
      mk (power P n) by rw [← pullback_mk, power_mk, pullback_pow, pullback_mk, power_mk])
  let d : ((power L n).obj.restrict j) ≅ (power P n).obj :=
    (restrictFunctorIsoPullback j).app _ ≪≫ e
  let a := (asIso (μ (restrictFunctor j) G (power L n).obj)).symm ≪≫
    whiskerLeftIso (G.restrict j) d
  exact (cohomologyBaseLinearEquivOfIso R a 1).injective.subsingleton

end Surfaces.Eff.RelativeSerreVanishing
