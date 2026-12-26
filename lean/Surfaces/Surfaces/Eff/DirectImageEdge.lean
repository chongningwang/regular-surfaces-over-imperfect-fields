/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import all TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Exact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-! # The direct image comparison and connecting maps -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TopologicalSpace

namespace Surfaces.Eff.ProperExcision

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Compare the cohomology of the direct image to the original cohomology. -/
def edge (M : X.Modules) (n : ℕ) :
    Cohomology ((pushforward f).obj M) n →+ Cohomology M n :=
  (cohomologyMap ((pullbackPushforwardAdjunction f).counit.app M) n).comp
    (f.cohomologyPullback ((pushforward f).obj M) n)

theorem edge_sections (M : X.Modules) (x : Cohomology ((pushforward f).obj M) 0) :
    cohomologyZeroEquiv M (edge f M 0 x) = cohomologyZeroEquiv ((pushforward f).obj M) x := by
  erw [edge, AddMonoidHom.comp_apply, cohomologyZeroEquiv_cohomologyMap,
    Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback, Scheme.Hom.pullbackSections_apply]
  let adj := pullbackPushforwardAdjunction f
  have eq := adj.right_triangle_components M
  exact ConcreteCategory.congr_hom (congr(Hom.app $eq ⊤))
    (cohomologyZeroEquiv ((pushforward f).obj M) x)

theorem edge_zero_bijective (M : X.Modules) : Function.Bijective (edge f M 0) := by
  have h : ⇑(edge f M 0) = fun x ↦ (cohomologyZeroEquiv M).symm
      (cohomologyZeroEquiv ((pushforward f).obj M) x) :=
    funext fun x ↦ (cohomologyZeroEquiv M).eq_symm_apply.mpr (edge_sections f M x)
  rw [h]
  exact (cohomologyZeroEquiv M).symm.bijective.comp
    (cohomologyZeroEquiv ((pushforward f).obj M)).bijective

theorem edge_natural {M N : X.Modules} (a : M ⟶ N) (n : ℕ)
    (x : Cohomology ((pushforward f).obj M) n) :
    edge f N n (cohomologyMap ((pushforward f).map a) n x) =
      cohomologyMap a n (edge f M n x) := by
  simp only [edge, AddMonoidHom.comp_apply, f.cohomologyPullback_cohomologyMap]
  simp only [← coe_cohomologyMapLinear, ← LinearMap.comp_apply,
    ← cohomologyMapLinear_comp]
  rw [← Functor.comp_map, (pullbackPushforwardAdjunction f).counit.naturality]
  rfl

private def compare : pushforward f ⋙ toSheaf Y ⋙
    (Opens.map f.base).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) ⟶ toSheaf X :=
  Functor.whiskerLeft (pushforward f) f.toSheafPullbackComparison ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (pullbackPushforwardAdjunction f).counit (toSheaf X) ≫
    (Functor.leftUnitor _).hom

private theorem edge_apply (M : X.Modules) (n : ℕ)
    (x : Cohomology ((pushforward f).obj M) n) :
    edge f M n x = CategoryTheory.Sheaf.H.map ((compare f).app M) n
      (f.base.cohomologyPullback ((toSheaf Y).obj ((pushforward f).obj M)) n x) := by
  rw [edge, AddMonoidHom.comp_apply, Scheme.Hom.cohomologyPullback_apply,
    cohomologyMap_eq]
  erw [← CategoryTheory.Sheaf.H.map_comp_apply]
  simp [compare]
  rfl

private theorem edge_map {N : Y.Modules} {M : X.Modules} (a : N ⟶ (pushforward f).obj M)
    (n : ℕ) (x : Cohomology N n) :
    edge f M n (cohomologyMap a n x) =
      CategoryTheory.Sheaf.H.map (((Opens.map f.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).map
        ((toSheaf Y).map a) ≫ (compare f).app M) n
        (f.base.cohomologyPullback ((toSheaf Y).obj N) n x) := by
  rw [edge_apply, cohomologyMap_eq, CategoryTheory.Sheaf.H.map_comp_apply]
  exact congrArg _ (f.base.cohomologyPullback_map ((toSheaf Y).map a) x)

theorem edge_delta {S : ShortComplex X.Modules} {T : ShortComplex Y.Modules}
    (hs : S.ShortExact) (ht : T.ShortExact) (a : T ⟶ S.map (pushforward f))
    (n : ℕ) (x : Cohomology T.X₃ n) :
    edge f S.X₁ (n + 1) (cohomologyMap a.τ₁ (n + 1) (cohomologyδ ht n _ rfl x)) =
      cohomologyδ hs n _ rfl (edge f S.X₃ n (cohomologyMap a.τ₃ n x)) := by
  let F := (Opens.map f.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let G := toSheaf Y ⋙ F
  let ψ : ((T.map (toSheaf Y)).map F) ⟶ S.map (toSheaf X) :=
    G.mapShortComplex.map a ≫ S.mapNatTrans (compare f)
  erw [edge_map f (M := S.X₁) a.τ₁, edge_map f (M := S.X₃) a.τ₃,
    cohomologyδ_eq, cohomologyδ_eq]
  exact (congrArg (CategoryTheory.Sheaf.H.map ψ.τ₁ (n + 1))
    (f.base.cohomologyPullback_δ (shortExact_map_toSheaf ht) rfl x)).trans
    (CategoryTheory.Sheaf.H.δ_naturality n _ rfl
    ((shortExact_map_toSheaf ht).map_of_exact F) (shortExact_map_toSheaf hs) ψ _).symm

end Surfaces.Eff.ProperExcision
