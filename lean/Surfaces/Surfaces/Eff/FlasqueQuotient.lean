/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalMultiple
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque

/-! # Computing first cohomology with a flasque overmodule
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Limits ShortComplex Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

theorem cokernel_exact (f : M ⟶ N) [Mono f] (U : X.Opens) :
    Function.Exact (f.app U) ((cokernel.π f).app U) := by
  let T : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (Opposite.op U)
  have : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf _))
  have : T.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  refine fun x ↦ ⟨?_, ?_⟩
  · exact (ShortComplex.moduleCat_exact_iff _).mp
      ((exact_cokernel f).map_of_mono_of_preservesKernel T (inferInstanceAs (Mono f))
        inferInstance) x
  · rintro ⟨s, rfl⟩
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, cokernel.condition, Hom.zero_app]
    simp

theorem flasque_quotient (f : M ⟶ N) [Mono f] [N.presheaf.IsFlasque] :
    Subsingleton (Cohomology M 1) ↔ Function.Surjective ⇑((cokernel.π f).app ⊤) := by
  let S : ShortComplex X.Modules := .mk f (cokernel.π f) (cokernel.condition f)
  have ex : S.ShortExact :=
    @ShortExact.mk _ _ _ S (exact_cokernel f)
      (inferInstanceAs (Mono f)) (inferInstanceAs (Epi (cokernel.π f)))
  constructor
  · intro van t
    obtain ⟨s, eq⟩ := (exact_cohomologyMap_cohomologyδ ex 0 1 rfl
      ((cohomologyZeroEquiv S.X₃).symm t)).mp (Subsingleton.elim (α := Cohomology M 1) _ _)
    exact ⟨cohomologyZeroEquiv S.X₂ s, by
      change S.g.app ⊤ _ = _
      rw [← cohomologyZeroEquiv_cohomologyMap, eq, AddEquiv.apply_symm_apply]⟩
  · intro sur
    have : S.X₂.presheaf.IsFlasque := inferInstanceAs N.presheaf.IsFlasque
    suffices z : ∀ x : Cohomology S.X₁ 1, x = 0 from ⟨fun x y ↦ (z x).trans (z y).symm⟩
    intro x
    obtain ⟨s, rfl⟩ := cohomologyδ_surjective_of_isFlasque ex 0 1 rfl x
    apply (exact_cohomologyMap_cohomologyδ ex 0 1 rfl s).mpr
    obtain ⟨t, ht⟩ := sur (cohomologyZeroEquiv S.X₃ s)
    refine ⟨(cohomologyZeroEquiv S.X₂).symm t, (cohomologyZeroEquiv S.X₃).injective ?_⟩
    rw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply]
    exact ht

theorem local_lifts (f : M ⟶ N) [Epi f] (t : Γ(N, ⊤)) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(M, U), f.app U s = N.presheaf.map U.leTop.op t := by
  let φ := (toSheaf X).map f
  have : Epi φ := inferInstanceAs (Epi ((toSheaf X).map f))
  have sur := (TopCat.Sheaf.isLocallySurjective_iff_epi (X := X.toTopCat) φ).mpr inferInstance
  obtain ⟨V, _, hV, hx⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp sur ⊤ t x trivial
  exact ⟨V, hx, hV⟩

theorem res_app (f : M ⟶ N) {U V : X.Opens} (i : U ⟶ V) (s : Γ(M, V)) :
    N.presheaf.map i.op (f.app V s) = f.app U (M.presheaf.map i.op s) :=
  (ConcreteCategory.congr_hom (((toSheaf X).map f).hom.naturality i.op) s).symm

end Surfaces.Eff
