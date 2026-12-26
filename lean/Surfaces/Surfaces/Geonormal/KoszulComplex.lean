/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.QuadraticCount
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.Modules.Sections
import all TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! # The Koszul comparison for the local genus bound in Theorem 8.3 -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Geonormal.Taylor

universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

section Linear

variable {V H T : Type*} [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]
  [AddCommGroup T] [Module K T]

/-- Only the image of the connecting map needs to be finite-dimensional. -/
theorem image_bound (δ : V →ₗ[K] H) (q : V →ₗ[K] T) (le : δ.ker ≤ q.ker)
    [Module.Finite K δ.range] :
    Module.Finite K q.range ∧ Module.finrank K q.range ≤ Module.finrank K δ.range := by
  let F := δ.ker.liftQ q le
  have := Module.Finite.of_surjective δ.quotKerEquivRange.symm.toLinearMap
    δ.quotKerEquivRange.symm.surjective
  rw [← Submodule.range_liftQ δ.ker q le, ← δ.quotKerEquivRange.finrank_eq]
  exact ⟨Module.Finite.of_surjective F.rangeRestrict F.surjective_rangeRestrict,
    LinearMap.finrank_le_finrank_of_surjective F.surjective_rangeRestrict⟩

/-- Compare images of I modulo two ideals by their kernels on I. -/
theorem layer_bound (I P U : Ideal R) (le : P ⊓ I ≤ U)
    [Module.Finite K (layer K I P)] :
    Module.Finite K (layer K I U) ∧
    Module.finrank K (layer K I U) ≤ Module.finrank K (layer K I P) := by
  let reduce (J : Ideal R) :=
    (Ideal.Quotient.mkₐ K J).toLinearMap.domRestrict (I.restrictScalars K)
  have eq (J : Ideal R) : (reduce J).range = layer K I J := by
    ext x
    rw [in_layer]
    exact ⟨fun ⟨a, e⟩ ↦ ⟨_, a.property, e⟩, fun ⟨a, h, e⟩ ↦ ⟨⟨a, h⟩, e⟩⟩
  have h : (reduce P).ker ≤ (reduce U).ker := by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (le (show a.val ∈ P ⊓ I from ⟨Ideal.Quotient.eq_zero_iff_mem.mp ha, a.property⟩))
  have : Module.Finite K (reduce P).range := by rw [eq]; infer_instance
  rw [← eq U, ← eq P]
  exact image_bound (reduce P) (reduce U) h

end Linear

variable {W : Scheme.{u}} [W.Over (Spec (.of K))]

open Scheme.IdealSheafData

theorem section_product (L : W.IdealSheafData) {U : W.Opens} {x y : Γ(W, U)}
    (hx : x ∈ L.sections U) (hy : y ∈ L.sections U) :
    x * y ∈ (L ^ 2).sections U := by
  apply mem_sections_of_forall_affineOpens
  intro V i
  rw [map_mul, ideal_pow, Pi.pow_apply, sq]
  exact Ideal.mul_mem_mul (map_mem_ideal hx V i) (map_mem_ideal hy V i)

/-- Multiplication by a global section of L, with target the square ideal. -/
def mulSection (L : W.IdealSheafData) (a : Γ(W, ⊤)) (ha : a ∈ L.sections ⊤) :
    L.sheaf ⟶ (L ^ 2).sheaf :=
  (L ^ 2).sheafLift (L.sheafι ≫ (unit W).globalSectionsSmul a) fun U x ↦ by
    exact section_product L (L.map_mem_sections U.leTop ha) (L.sheafι_app_mem U x)

def koszulMap (L : W.IdealSheafData) (a b : Γ(W, ⊤))
    (ha : a ∈ L.sections ⊤) (hb : b ∈ L.sections ⊤) :
    L.sheaf ⊞ L.sheaf ⟶ (L ^ 2).sheaf :=
  biprod.desc (mulSection L a ha) (mulSection L b hb)

variable (L : W.IdealSheafData) (a b : Γ(W, ⊤))
  (ha : a ∈ L.sections ⊤) (hb : b ∈ L.sections ⊤)

def sectionMap : unit W ⟶ L.sheaf := L.sheaf.unitHomEquivTop.symm (L.sectionMk a ha)

def koszulIn : unit W ⟶ L.sheaf ⊞ L.sheaf :=
  biprod.lift (-sectionMap L b hb) (sectionMap L a ha)

theorem koszul_zero : koszulIn L a b ha hb ≫ koszulMap L a b ha hb = 0 := by
  unfold koszulIn koszulMap
  rw [biprod.lift_desc, Preadditive.neg_comp, neg_add_eq_zero]
  apply (cancel_mono ((L ^ 2).sheafι : (L ^ 2).sheaf ⟶ unit W)).mp
  unfold mulSection
  erw [Category.assoc, Category.assoc, sheafLift_ι, sheafLift_ι]
  apply (unit W).unitHomEquivTop.injective
  erw [unitHomEquivTop_comp, unitHomEquivTop_comp]
  simp only [sectionMap, Equiv.apply_symm_apply]
  erw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    sheafι_app_sectionMk, sheafι_app_sectionMk, globalSectionsSmul_app_top_apply,
    globalSectionsSmul_app_top_apply]
  exact mul_comm a b

def koszul : ShortComplex W.Modules :=
  ShortComplex.mk _ _ (koszul_zero L a b ha hb)

def value (x : Γ(L.sheaf, ⊤)) : Γ(W, ⊤) := L.sheafι.app ⊤ x

theorem mulSection_top (x : Γ(L.sheaf, ⊤)) :
    (L ^ 2).sheafι.app ⊤ ((mulSection L a ha).app ⊤ x) =
      a * value L x := by
  unfold mulSection
  erw [← ConcreteCategory.comp_apply, ← Hom.comp_app, sheafLift_ι, Hom.comp_app,
    ConcreteCategory.comp_apply, globalSectionsSmul_app_top_apply]
  rfl

/-- On the resolution all global functions descend to the local ring. -/
structure GlobalFunctions (K R : Type u) [Field K] [CommRing R] [Algebra K R]
    (W : Scheme.{u}) [W.Over (Spec (.of K))] where
  e : Γ(W, ⊤) ≃+* R
  base : ∀ k, e (baseRingToGlobalSections K W k) = algebraMap K R k

variable (G : GlobalFunctions K R W)

/-- Include the global sections of an ideal sheaf into R. -/
def readSection : Γ(L.sheaf, ⊤) →ₗ[K] R where
  toFun x := G.e (L.sheafι.app ⊤ x)
  map_add' x y := by
    rw [map_add]
    exact G.e.map_add _ _
  map_smul' k x := by
    rw [base_smul_globalSections, RingHom.id_apply, Algebra.smul_def, ← G.base]
    refine Eq.trans ?_ (G.e.map_mul (baseRingToGlobalSections K W k) (value L x))
    exact congrArg G.e (L.sheafι.app_smul _ _)

def readH0 : Cohomology L.sheaf 0 →ₗ[K] R :=
  (readSection L G).comp (cohomologyZeroBaseLinearEquiv K W L.sheaf).toLinearMap

theorem mem_readH0 {x : R} (hx : G.e.symm x ∈ L.sections ⊤) :
    x ∈ (readH0 L G).range := by
  refine ⟨(cohomologyZeroBaseLinearEquiv K W L.sheaf).symm (L.sectionMk _ hx), ?_⟩
  rw [readH0, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  change G.e (L.sheafι.app ⊤ (L.sectionMk _ hx)) = x
  rw [sheafι_app_sectionMk, RingEquiv.apply_symm_apply]

theorem square_sections {J : Ideal R} (lift : ∀ x ∈ J, G.e.symm x ∈ L.sections ⊤)
    (z : R) (hz : z ∈ J ^ 2) : G.e.symm z ∈ (L ^ 2).sections ⊤ := by
  rw [sq] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    rw [map_mul]
    exact section_product L (lift x hx) (lift y hy)
  · intro x y hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy

theorem koszul_top (x : Γ(L.sheaf ⊞ L.sheaf, ⊤)) :
    readSection (L ^ 2) G ((koszulMap L a b ha hb).app ⊤ x) ∈ Ideal.span {G.e a, G.e b} := by
  rw [koszulMap, biprod.desc_eq, Hom.add_app, Hom.comp_app, Hom.comp_app]
  let y := (Hom.app (biprod.fst : L.sheaf ⊞ L.sheaf ⟶ L.sheaf) ⊤) x
  let z := (Hom.app (biprod.snd : L.sheaf ⊞ L.sheaf ⟶ L.sheaf) ⊤) x
  change readSection (L ^ 2) G ((mulSection L a ha).app ⊤ y + (mulSection L b hb).app ⊤ z) ∈ _
  rw [map_add]
  have prod (r : Γ(W, ⊤)) (hr : r ∈ L.sections ⊤) (v : Γ(L.sheaf, ⊤)) :
      readSection (L ^ 2) G ((mulSection L r hr).app ⊤ v) = G.e r * readSection L G v := by
    exact (congrArg G.e (mulSection_top L r hr v)).trans (G.e.map_mul _ _)
  rw [prod, prod]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

end Surfaces.Geonormal.Taylor
