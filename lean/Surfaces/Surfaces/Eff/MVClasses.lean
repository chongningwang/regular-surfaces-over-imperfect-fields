/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVRestriction

/-! # Representatives for first cohomology on two affine opens -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u

structure PairCover (X : Scheme.{u}) where
  U : X.Opens
  V : X.Opens
  cover : U ⊔ V = ⊤

variable {X Y : Scheme.{u}} (M : X.Modules)

def restrict {U V : X.Opens} (h : U ≤ V) : Γ(M, V) →+ Γ(M, U) :=
  (M.presheaf.map (homOfLE h).op).hom

theorem restrict_comp {U V W : X.Opens} (i : U ≤ V) (j : V ≤ W) (s : Γ(M, W)) :
    restrict M i (restrict M j s) = restrict M (i.trans j) s := by
  change M.presheaf.map _ (M.presheaf.map _ s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

def localClass (U V W : X.Opens) (h : W ≤ U ⊔ V) :
    Γ(M, U ⊓ V) →+ cohomologyOn M 1 W :=
  (cut M U V W h 0).comp (cohomologyOnZeroEquiv M _).symm.toAddMonoidHom

theorem localClass_kill (U V W : X.Opens) (h : W ≤ U ⊔ V) (s : Γ(M, U)) (t : Γ(M, V)) :
    localClass M U V W h (restrict M inf_le_left s - restrict M inf_le_right t) = 0 := by
  let z := (cohomologyOnZeroEquiv M U).symm s
  let y := (cohomologyOnZeroEquiv M V).symm t
  have eq : (cohomologyOnZeroEquiv M (U ⊓ V)).symm
      (restrict M inf_le_left s - restrict M inf_le_right t) =
      cohomologyOnRes M 0 inf_le_left z - cohomologyOnRes M 0 inf_le_right y := by
    apply (cohomologyOnZeroEquiv M _).injective
    rw [AddEquiv.apply_symm_apply, map_sub, cohomologyOnZeroEquiv_cohomologyOnRes,
      cohomologyOnZeroEquiv_cohomologyOnRes, show _ = s from AddEquiv.apply_symm_apply _ s,
      show _ = t from AddEquiv.apply_symm_apply _ t]
    rfl
  exact (congrArg (cut M U V W h 0) eq).trans (cut_kill M U V W h 0 z y)

namespace PairCover

variable (C : PairCover X)

abbrev both := C.U ⊓ C.V

def Affine : Prop := IsAffineOpen C.U ∧ IsAffineOpen C.V

def pre (f : Y ⟶ X) : PairCover Y :=
  ⟨f ⁻¹ᵁ C.U, f ⁻¹ᵁ C.V, congrArg (fun W ↦ f ⁻¹ᵁ W) C.cover⟩

def finish (n : ℕ) : cohomologyOn M n (C.U ⊔ C.V) →+ Cohomology M n :=
  (cohomologyOnTopIso M n).hom.hom.comp (cohomologyOnRes M n C.cover.ge).hom

theorem finish_bijective (n : ℕ) : Function.Bijective (C.finish M n) := by
  have aux {W : X.Opens} (e : W = ⊤) : Function.Bijective (cohomologyOnRes M n e.ge) := by
    subst W
    rw [cohomologyOnRes_refl]
    exact Function.bijective_id
  exact (ConcreteCategory.bijective_of_isIso (cohomologyOnTopIso M n).hom).comp (aux C.cover)

def first : Γ(M, C.both) →+ Cohomology M 1 :=
  (C.finish M 1).comp ((mayerVietorisδ M C.U C.V 0 1 rfl).hom.comp
    (cohomologyOnZeroEquiv M _).symm.toAddMonoidHom)

theorem first_surjective [M.IsQuasicoherent] (aff : C.Affine) :
    Function.Surjective (C.first M) :=
  (C.finish_bijective M 1).surjective.comp
    (((AddCommGrpCat.epi_iff_surjective _).mp (epi_mayerVietorisδ M C.U C.V 0
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M aff.1 0)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen M aff.2 0))).comp
      (cohomologyOnZeroEquiv M _).symm.surjective)

theorem first_kernel (s : Γ(M, C.both)) (hs : C.first M s = 0) :
    ∃ (u : Γ(M, C.U)) (v : Γ(M, C.V)),
      s = restrict M inf_le_left u - restrict M inf_le_right v := by
  let z := (cohomologyOnZeroEquiv M C.both).symm s
  have hz : mayerVietorisδLinear M C.U C.V 0 1 rfl z = 0 :=
    by
      rw [mayerVietorisδLinear_apply]
      exact (C.finish_bijective M 1).injective (hs.trans (map_zero (C.finish M 1)).symm)
  obtain ⟨⟨x, y⟩, eq⟩ :=
    (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear M C.U C.V 0 z).mp hz
  refine ⟨cohomologyOnZeroEquiv M _ x, cohomologyOnZeroEquiv M _ y, ?_⟩
  have e := congrArg (cohomologyOnZeroEquiv M C.both) eq
  rw [mayerVietorisFromProdLinear_apply, map_sub, cohomologyOnZeroEquiv_cohomologyOnRes,
    cohomologyOnZeroEquiv_cohomologyOnRes, show _ = s from AddEquiv.apply_symm_apply _ s] at e
  exact e.symm

theorem first_smul (r : Γ(X, ⊤)) (s : Γ(M, C.both)) :
    C.first M (X.presheaf.map C.both.leTop.op r • s) = r • C.first M s := by
  let z := (cohomologyOnZeroEquiv M C.both).symm s
  have eq : (cohomologyOnZeroEquiv M C.both).symm
      (X.presheaf.map C.both.leTop.op r • s) = r • z := by
    apply (cohomologyOnZeroEquiv M _).injective
    rw [cohomologyOnZeroEquiv_smul, AddEquiv.apply_symm_apply,
      show _ = s from AddEquiv.apply_symm_apply _ s]
  have aux (a : cohomologyOn M 0 C.both) :
      (cohomologyOnTopLinearEquiv M 1) (cohomologyOnResLinear M 1 C.cover.ge
        (mayerVietorisδLinear M C.U C.V 0 1 rfl a)) =
      C.finish M 1 (mayerVietorisδ M C.U C.V 0 1 rfl a) := by
    rw [cohomologyOnTopLinearEquiv_apply, cohomologyOnResLinear_apply, mayerVietorisδLinear_apply]
    rfl
  change C.finish M 1 (mayerVietorisδ M C.U C.V 0 1 rfl
    ((cohomologyOnZeroEquiv M _).symm _)) = r • C.finish M 1 (mayerVietorisδ M C.U C.V 0 1 rfl z)
  rw [eq, ← aux, ← aux, LinearMap.map_smul, LinearMap.map_smul, LinearEquiv.map_smul]

end PairCover
end Surfaces.Eff.ProductTrace
