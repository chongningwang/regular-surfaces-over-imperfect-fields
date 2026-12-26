/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.WeilInjection
public import Surfaces.Eff.StrictOrders
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque

/-! # Cohomology of sheaves supported off the common open -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules Surfaces.Red

namespace Surfaces.Eff.ProperExcision

universe u

variable {Y : Scheme.{u}} {U : Y.Opens}

/-- Removing any subset of the exceptional image leaves an open set. -/
theorem closed_subset {k : Type u} [Field k] [Y.Over (Spec (.of k))]
    [IsNormalScheme Y] [IsIntegral Y] [IsNoetherian Y] [IsProper (Y ↘ Spec (.of k))]
    (A : Desingularization (Y ↘ Spec (.of k))) (S : Set Y)
    (sub : S ⊆ (A.σ.isoLocus : Set Y)ᶜ) : IsClosed S := by
  have := A.regular.integral
  have sur : Function.Surjective A.σ := by
    rw [← Set.range_eq_univ, ← A.σ.isClosedMap.isClosed_range.closure_eq]
    exact (IsDominant.denseRange (f := A.σ)).closure_range
  have dim : topologicalKrullDim Y ≤ 2 :=
    (A.σ.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective sur).trans
      A.regular.dimension.le
  have cl (x : Y) (hx : x ∉ A.σ.isoLocus) : IsClosed {x} := by
    have ng : x ≠ genericPoint Y := by
      obtain ⟨y, hy⟩ := (IsModification.dense_isoLocus A.σ).nonempty
      exact fun eq ↦ hx (eq.symm ▸ (genericPoint_specializes y).mem_open A.σ.isoLocus.isOpen hy)
    by_contra nc
    have one : Order.coheight x = 1 := by
      by_cases h : topologicalKrullDim Y = 2
      · exact prime_of_dimension_two k h ng nc
      have le : topologicalKrullDim Y ≤ 1 := by
        have lt := lt_of_le_of_ne dim h
        have nm : ¬ IsMax (1 : WithBot ℕ∞) :=
          not_isMax_of_lt (show (1 : WithBot ℕ∞) < 2 by norm_num)
        exact (Order.lt_succ_iff_of_not_isMax nm).mp lt
      exact (Scheme.coheight_eq_one_iff_ne_genericPoint le).mpr ng
    exact hx (OpenComparison.strict_mem A.σ ⟨x, one⟩)
  have fin : (A.σ.isoLocus : Set Y)ᶜ.Finite := by
    obtain ⟨T, ft, closed, irr, eq⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
        A.σ.isoLocus.isOpen.isClosed_compl
    rw [eq]
    apply ft.sUnion
    intro t ht
    have g := (irr t ht).isGenericPoint_genericPoint (closed t ht)
    have c := cl _ (show _ ∈ (A.σ.isoLocus : Set Y)ᶜ by
      rw [eq]; exact Set.mem_sUnion_of_mem g.mem ht)
    rw [← show closure _ = t from g, c.closure_eq]
    exact Set.finite_singleton _
  rw [← Set.biUnion_of_singleton S]
  exact (fin.subset sub).isClosed_biUnion fun x hx ↦ cl x (sub hx)

/-- Glue the section on the smaller open to zero off its support. -/
theorem flasque {M : Y.Modules} (z : IsZero (M.restrict U.ι))
    (closed : ∀ S : Set Y, S ⊆ (U : Set Y)ᶜ → IsClosed S) : M.presheaf.IsFlasque := by
  have zero (V : Y.Opens) (le : V ≤ U) (s : Γ(M, V)) : s = 0 := by
    let a := (restrictAdjunction U.ι).unit.app M
    have := isIso_restrictAdjunction_unit_app_app U.ι M (V := V) (by simpa using le)
    have h : a = 0 := (Functor.map_isZero (pushforward U.ι) z).eq_of_tgt _ _
    apply (ConcreteCategory.bijective_of_isIso (a.app V)).injective
    rw [h]
    rfl
  constructor
  intro W V i
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro s
  let P : Y.Opens := ⟨((V.unop : Set Y) \ U)ᶜ, (closed _ (Set.sdiff_subset_compl _ _)).isOpen_compl⟩
  let C : Bool → Y.Opens := fun b ↦ if b then V.unop else W.unop ⊓ P
  have le (b) : C b ≤ W.unop := by
    cases b
    · exact inf_le_left
    · exact leOfHom i.unop
  have cov : W.unop ≤ iSup C := by
    intro x hx
    by_cases h : x ∈ V.unop
    · exact (le_iSup C true) h
    exact (le_iSup C false) (show x ∈ W.unop ⊓ P from ⟨hx, fun a ↦ h a.1⟩)
  let t : ∀ b, Γ(M, C b) := fun b ↦ match b with
    | true => s
    | false => 0
  have dis : V.unop ⊓ (W.unop ⊓ P) ≤ U := by
    intro x hx
    exact by_contra fun h ↦ hx.2.2 ⟨hx.1, h⟩
  let F : TopCat.Sheaf AddCommGrpCat Y := ⟨M.presheaf, M.isSheaf⟩
  obtain ⟨a, ha, -⟩ := F.existsUnique_gluing' C W.unop (fun b ↦ homOfLE (le b)) cov t (by
    intro b c
    cases b <;> cases c
    · rfl
    · exact (zero _ ((inf_comm _ _).le.trans dis) _).trans
        (zero _ ((inf_comm _ _).le.trans dis) _).symm
    · exact (zero _ dis _).trans (zero _ dis _).symm
    · rfl)
  exact ⟨a, ha true⟩

/-- A morphism invertible off a finite set of closed points induces an
injection in degree two. -/
theorem injective_two {M N : Y.Modules} (f : M ⟶ N)
    (iso : IsIso ((restrictFunctor U.ι).map f))
    (closed : ∀ S : Set Y, S ⊆ (U : Set Y)ᶜ → IsClosed S) :
    Function.Injective (cohomologyMap f 2) := by
  let p := Abelian.factorThruImage f
  let i := Abelian.image.ι f
  let R := restrictFunctor U.ι
  have fac : R.map p ≫ R.map i = R.map f := by rw [← R.map_comp, Abelian.image.fac]
  have : Mono (R.map p) := mono_of_mono_fac fac
  have : Epi (R.map i) := epi_of_epi_fac fac
  have kzero : IsZero ((kernel p).restrict U.ι) :=
    (isZero_kernel_of_mono (R.map p)).of_iso (PreservesKernel.iso R p)
  have czero : IsZero ((cokernel i).restrict U.ι) :=
    (isZero_cokernel_of_epi (R.map i)).of_iso (PreservesCokernel.iso R i)
  have := flasque kzero closed
  have := flasque czero closed
  have a : (ShortComplex.kernelSequence p).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  have b : (ShortComplex.cokernelSequence i).ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hx' : cohomologyMap i 2 (cohomologyMap p 2 x) = 0 := by
    rw [← coe_cohomologyMapLinear, ← coe_cohomologyMapLinear, ← LinearMap.comp_apply,
      ← cohomologyMapLinear_comp, Abelian.image.fac, coe_cohomologyMapLinear]
    exact hx
  obtain ⟨z, hz⟩ := (exact_cohomologyδ_cohomologyMap b 1 2 rfl _).mp hx'
  have : Subsingleton (Cohomology (ShortComplex.cokernelSequence i).X₃ 1) :=
    subsingleton_cohomology_succ_of_isFlasque (cokernel i) 0
  rw [Subsingleton.elim z 0, map_zero] at hz
  obtain ⟨w, hw⟩ := (exact_cohomologyMap_cohomologyMap a 2 x).mp hz.symm
  have : Subsingleton (Cohomology (ShortComplex.kernelSequence p).X₁ 2) :=
    subsingleton_cohomology_succ_of_isFlasque (kernel p) 1
  rw [← hw, Subsingleton.elim w 0, map_zero]
  rfl

/-- The unit has no kernel in degree two for resolutions of normal surfaces. -/
theorem unit_injective {k : Type u} [Field k] [Y.Over (Spec (.of k))]
    [IsNormalScheme Y] [IsIntegral Y] [IsNoetherian Y] [IsProper (Y ↘ Spec (.of k))]
    (A : Desingularization (Y ↘ Spec (.of k))) (M : Y.Modules) :
    Function.Injective (cohomologyMap ((pullbackPushforwardAdjunction A.σ).unit.app M) 2) := by
  apply injective_two _ _ (closed_subset A)
  apply isIso_restrictFunctor_map_of_isIso_app
  intro V hv
  have := A.σ.le_isoLocus_iff.mp hv
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have eq := Modification.bijective_sections A.σ M V
  simpa only [Function.Bijective, Function.Injective, Function.Surjective,
    Scheme.Hom.pullbackSections_apply] using! eq

end Surfaces.Eff.ProperExcision
