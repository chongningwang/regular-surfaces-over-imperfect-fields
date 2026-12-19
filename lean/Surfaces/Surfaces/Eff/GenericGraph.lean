/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DirectImage
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic

/-! # Extending a generic isomorphism on a curve

Take the closure of the graph as a quasi-coherent submodule of the
direct sum. The two projections are isomorphisms off a finite set.
The graph itself need not be a vector bundle for this argument.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Limits

variable {X : Scheme.{u}} {M N : X.Modules}

theorem finite_presentation_subobject [IsLocallyNoetherian X] [M.IsQuasicoherent]
    [N.IsFinitePresentation] (f : M ⟶ N) [Mono f] : M.IsFinitePresentation := by
  have := isQuasicoherent_cokernel f
  have h := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f)
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    ((kernelIsKernel (cokernel.π f)).conePointUniqueUpToIso
      h)
    (isFinitePresentation_kernel (cokernel.π f))

theorem generic_graph [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [N.IsFinitePresentation] {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (e : M.restrict j ≅ N.restrict j) :
    ∃ (P : X.Modules) (_ : P.IsFinitePresentation) (f : P ⟶ M) (g : P ⟶ N),
      IsIso ((restrictFunctor j).map f) ∧ IsIso ((restrictFunctor j).map g) := by
  let R := restrictFunctor j
  let i : M.restrict j ⟶ (M ⊞ N).restrict j :=
    R.map biprod.inl + e.hom ≫ R.map biprod.inr
  have l : i ≫ R.map biprod.fst = 𝟙 _ := by
    simp only [i, Preadditive.add_comp, Category.assoc, ← R.map_comp,
      biprod.inl_fst, biprod.inr_fst, R.map_id, R.map_zero, comp_zero, add_zero]
    rfl
  have r : i ≫ R.map biprod.snd = e.hom := by
    simp only [i, Preadditive.add_comp, Category.assoc, ← R.map_comp,
      biprod.inl_snd, biprod.inr_snd, R.map_id, R.map_zero, zero_add]
    exact Category.comp_id _
  have : Mono i := mono_of_mono_fac l
  obtain ⟨P, qc, a, mono, u, h, -⟩ := exists_mono_restrict_iso_of_isQuasicoherent j i
  refine ⟨P, finite_presentation_subobject a, a ≫ biprod.fst, a ≫ biprod.snd, ?_, ?_⟩
  · rw [Functor.map_comp, h, Category.assoc, l, Category.comp_id]
    infer_instance
  · rw [Functor.map_comp, h, Category.assoc, r]
    infer_instance

theorem zero_stalk_on_open {U : X.Opens} (z : IsZero (M.restrict U.ι))
    {x : X} (hx : x ∈ U) : Subsingleton (M.presheaf.stalk x) := by
  suffices ∀ s : M.presheaf.stalk x, s = 0 from
    ⟨fun s t ↦ (this s).trans (this t).symm⟩
  intro s
  obtain ⟨V, hv, a, rfl⟩ := M.presheaf.exists_germ_eq s
  let W := U.ι ⁻¹ᵁ V
  have hm : x ∈ U.ι ''ᵁ W := ⟨⟨x, hx⟩, hv, rfl⟩
  let i := homOfLE (U.ι.image_preimage_le V)
  have sub (b : Γ(M, U.ι ''ᵁ W)) : b = 0 := by
    let e := M.restrictAppIso U.ι W
    have h : e.inv b = 0 := by
      simpa using ConcreteCategory.congr_hom
        congr(Hom.app $(z.eq_of_src (𝟙 _) 0) W) (e.inv b)
    rw [← Iso.inv_hom_id_apply e b, h, map_zero]
  rw [← M.presheaf.germ_res_apply i x hm a, sub (M.presheaf.map i.op a), map_zero]

theorem finite_support_of_open {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [X.IsCurveOver k] [M.IsFinitePresentation] {U : X.Opens} [Nonempty U]
    (z : IsZero (M.restrict U.ι)) : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  exact finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint M
    (fun V ↦ finite_sections_of_isAffineOpen M V.val V.property)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
    (zero_stalk_on_open z (Scheme.genericPoint_mem U))

end Surfaces.Eff
