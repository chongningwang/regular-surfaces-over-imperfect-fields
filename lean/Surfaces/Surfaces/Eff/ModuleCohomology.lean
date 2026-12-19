/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Frames
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Flasque

/-! # Comparing Ext of module sheaves with ordinary sheaf cohomology

Forget the module structure on an extension of the structure sheaf
and precompose with the section one. In degree zero this just evaluates
a morphism at one. In positive degrees dimension shifting applies since
injective module sheaves are flasque.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory CategoryTheory.Abelian CategoryTheory.Limits

namespace ModuleComparison

noncomputable section

local instance (X : Scheme.{u}) : HasExt.{u} X.Modules := hasExt_of_enoughInjectives X.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- The section one, as a degree-zero extension of abelian sheaves. -/
def one (X : Scheme.{u}) : Cohomology (𝟙_ X.Modules) 0 :=
  (cohomologyZeroEquiv _).symm (1 : Γ(X, ⊤))

def compare (M : X.Modules) (n : ℕ) :
    Ext.{u} (𝟙_ X.Modules) M n →+ Cohomology M n :=
  ((one X).precomp _ (zero_add n)).comp ((toSheaf X).mapExtAddHom _ _ n)

theorem comparison_comp {a b c : ℕ} (x : Ext.{u} (𝟙_ X.Modules) M a)
    (y : Ext.{u} M N b) (h : a + b = c) :
    (compare M a x).comp (y.mapExactFunctor (toSheaf X)) h =
      compare N c (x.comp y h) := by
  change ((one X).comp (x.mapExactFunctor (toSheaf X)) (zero_add a)).comp
    (y.mapExactFunctor (toSheaf X)) h = (one X).comp
      ((x.comp y h).mapExactFunctor (toSheaf X)) (zero_add c)
  rw [Ext.mapExactFunctor_comp]
  exact Ext.comp_assoc _ _ _ (zero_add a) h (by omega)

theorem comparison_map (f : M ⟶ N) (n : ℕ) (x : Ext.{u} (𝟙_ X.Modules) M n) :
    cohomologyMap f n (compare M n x) =
      compare N n (x.comp (Ext.mk₀ f) (add_zero n)) := by
  rw [← comparison_comp, Ext.mapExactFunctor_mk₀, cohomologyMap_eq]
  exact CategoryTheory.Sheaf.H.map_apply _ _

theorem comparison_zero (f : 𝟙_ X.Modules ⟶ M) :
    cohomologyZeroEquiv _ (compare M 0 (Ext.mk₀ f)) = M.unitHomEquivTop f := by
  have e : compare M 0 (Ext.mk₀ f) = cohomologyMap f 0 (one X) := by
    change (one X).comp ((Ext.mk₀ f).mapExactFunctor (toSheaf X)) (zero_add 0) = _
    rw [Ext.mapExactFunctor_mk₀, cohomologyMap_eq]
    exact (CategoryTheory.Sheaf.H.map_apply _ _).symm
  rw [e, cohomologyZeroEquiv_cohomologyMap]
  exact (congrArg (f.app ⊤) ((cohomologyZeroEquiv (𝟙_ X.Modules)).apply_symm_apply
    (1 : Γ(X, ⊤)))).trans (M.unitHomEquivTop_apply f).symm

attribute [local instance] Ext.subsingleton_of_injective in
theorem comparison_bijective (M : X.Modules) (n : ℕ) :
    Function.Bijective (compare M n) := by
  induction n generalizing M with
  | zero =>
    apply (Function.Bijective.of_comp_iff (compare M 0)
      (Ext.mk₀_bijective.{u} (𝟙_ X.Modules) M)).mp
    apply (Function.Bijective.of_comp_iff' (cohomologyZeroEquiv M).bijective _).mp
    have e : (cohomologyZeroEquiv M) ∘ (compare M 0) ∘ Ext.mk₀.{u} =
        ⇑M.unitHomEquivTop := funext comparison_zero
    rw [e]
    exact M.unitHomEquivTop.bijective
  | succ n ih =>
    let I : InjectivePresentation M := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    have : S.X₂.presheaf.IsFlasque := isFlasque_of_injective _
    refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ S.g).postcomp (𝟙_ X.Modules) (add_zero n))
      (hS.extClass.postcomp (𝟙_ X.Modules) (show n + 1 = n + 1 from rfl))
      (cohomologyMap S.g n) (cohomologyδ hS n (n + 1) rfl)
      (compare S.X₂ n) (compare S.X₃ n) (compare S.X₁ (n + 1)) ?_ ?_
      ((ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hS n (n + 1) rfl))
      (exact_cohomologyMap_cohomologyδ hS n (n + 1) rfl)
      (ih _).surjective (ih _)
      (fun x ↦ Ext.covariant_sequence_exact₁ _ hS x (by subsingleton) rfl)
      (cohomologyδ_surjective_of_isFlasque hS n (n + 1) rfl)
    · exact AddMonoidHom.ext (comparison_map S.g n)
    · rw [cohomologyδ_eq]
      ext x
      have eq := comparison_comp x hS.extClass (show n + 1 = n + 1 from rfl)
      rw [Ext.mapExactFunctor_extClass] at eq
      exact eq

end

end ModuleComparison

end Surfaces.Eff
