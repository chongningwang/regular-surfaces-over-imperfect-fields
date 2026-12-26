/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.Finite
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import Surfaces.Eff.AffineCohomology

/-! # Euler characteristic in a family of lines on a two-affine cover

The finite projective Čech model has just two terms. Their ranks are constant
on a connected base, even though the individual cohomology ranks may jump.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Module Scheme.Modules Opposite

namespace Surfaces.Eff.Family

universe u

variable {R K : Type u} [CommRing R] [Field K]

private theorem rank_eq [PreconnectedSpace (PrimeSpectrum R)] (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M] (p : PrimeSpectrum R) [Algebra R K] :
    finrank K ((ModuleCat.extendScalars (algebraMap R K)).obj M) = rankAtStalk M p := by
  have := Module.finitePresentation_of_projective R M
  let q := IsLocalRing.closedPoint K
  rw [(ModuleCat.extendScalarsAlgebraMapIso (S := K) M).toLinearEquiv.finrank_eq,
    (isLocallyConstant_rankAtStalk (R := R) (M := M)).apply_eq_of_preconnectedSpace p
      (q.comap (algebraMap R K)), ← rankAtStalk_baseChange, rankAtStalk_eq_finrank_of_free]
  rfl

private theorem euler_eq [PreconnectedSpace (PrimeSpectrum R)]
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    [P.IsStrictlyGE 0] [P.IsStrictlyLE 1]
    (fin : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i))
    (p : PrimeSpectrum R) [Algebra R K] :
    let L := ((ModuleCat.extendScalars (algebraMap R K)).mapHomologicalComplex (.up ℤ)).obj P
    (finrank K (L.homology 0) : ℤ) - finrank K (L.homology 1) =
      (rankAtStalk (P.X 0) p : ℤ) - rankAtStalk (P.X 1) p := by
  intro L
  have finite (i : ℤ) : Module.Finite K (L.X i) := by
    have := (fin i).1
    exact Module.Finite.equiv (ModuleCat.extendScalarsAlgebraMapIso (P.X i)).toLinearEquiv.symm
  have rank (i : ℤ) : finrank K (L.X i) = rankAtStalk (P.X i) p := by
    obtain ⟨_, _⟩ := fin i
    exact rank_eq (K := K) (P.X i) p
  have eq := CochainComplex.eulerChar_eq_homologyEulerChar L finite 0 1
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset L (Finset.Icc 0 1)
        (HomologicalComplex.finrankSupport_X_subset_Icc L 0 1),
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset L (Finset.Icc 0 1)
        (HomologicalComplex.finrankSupport_homology_subset_Icc L 0 1),
    show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide] at eq
  simpa [ComplexShape.eulerCharSignsUpInt_χ, rank, sub_eq_add_neg] using eq.symm

variable {Y : Scheme.{u}} [Y.Over (Spec (.of R))]

attribute [local instance] Scheme.Modules.sectionsBaseModule in
theorem flat_line (R : Type u) [CommRing R] {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
    [Flat (Z ↘ Spec (.of R))] (L : InvertibleSheaf Z) (x : Z) :
    Module.Flat R (L.obj.presheaf.stalk x) := by
  obtain ⟨U, aff, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : Z.Opens) from trivial)
  let _ : Algebra R Γ(Z, U) := ((Z.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have : Module.Flat R Γ(Z, U) := by
    change ((Z.baseRingToStructurePresheaf R).app (op U)).hom.Flat
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of R)).inv)).comp
      ((Z ↘ Spec (.of R)).flat_appLE (isAffineOpen_top _) aff le_top)
  have := ((isFiniteLocallyFree_iff_forall_isAffineOpen L.obj).mp
    ⟨inferInstance, inferInstance⟩ U aff).2
  have : IsScalarTower R Γ(Z, U) Γ(L.obj, U) := IsScalarTower.of_compHom _ _ _
  have := Module.Flat.trans R Γ(Z, U) Γ(L.obj, U)
  exact flat_stalk_of_flat_sections R L.obj aff ⟨x, hx⟩

open LineBundleClass in
theorem constant [IsNoetherianRing R] [ConnectedSpace (PrimeSpectrum R)]
    [IsProper (Y ↘ Spec (.of R))] [Flat (Y ↘ Spec (.of R))]
    (cover : ∃ U V : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤)
    (fin : ∀ (M : Y.Modules) [M.IsFinitePresentation] (n : ℕ), Module.Finite R (Cohomology M n))
    (A : LineBundleClass Y) :
    ∃ c : ℤ, ∀ {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
      {s : Spec (.of K) ⟶ Spec (.of R)} {a : C ⟶ Y},
      IsPullback a (C ↘ Spec (.of K)) (Y ↘ Spec (.of R)) s →
      LineBundleClass.eulerCharBelow K (LineBundleClass.pullback a A) 2 = c := by
  obtain ⟨L, rfl⟩ := mk_surjective A
  obtain ⟨U, V, hu, hv, top⟩ := cover
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (Y ↘ Spec (.of R))]
    infer_instance
  let W (i : ULift.{u} (Fin 2)) := if i.down = 0 then U else V
  have aff (i) : IsAffineOpen (W i) := by unfold W; split <;> assumption
  have cov : ⨆ i, W i = ⊤ := by
    apply top_unique
    rw [← top]
    exact sup_le (le_iSup W ⟨0⟩) (le_iSup W ⟨1⟩)
  obtain ⟨P, _, ge, le, hP, -, -, iso⟩ := exists_finite_projective_complex_cohomology_pullback
    W L.obj (fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ aff i)
    cov (flat_line R L) (fin L.obj)
  have : P.IsStrictlyLE 1 := by simpa [Nat.card_eq_fintype_card] using le
  let p := Classical.arbitrary (PrimeSpectrum R)
  refine ⟨(rankAtStalk (P.X 0) p : ℤ) - rankAtStalk (P.X 1) p, ?_⟩
  intro K _ C _ s a sq
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  let _ : Algebra R K := φ.hom.toAlgebra
  obtain ⟨e₀⟩ := iso K C a sq 0
  obtain ⟨e₁⟩ := iso K C a sq 1
  rw [LineBundleClass.pullback_mk, eulerCharBelow_mk, InvertibleSheaf.pullback_obj_obj,
    Scheme.Modules.eulerCharBelow_two, ← e₀.finrank_eq, ← e₁.finrank_eq]
  exact euler_eq (K := K) P hP p

end Surfaces.Eff.Family
