/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Units

/-! # Reading a units cocycle from local frames -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red.Kummer

universe u

variable {S : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
  (c : OneCocycle (scalars S).obj (fun i ↦ Over.mk (f i)))

/-- A line bundle together with local frames inducing the prescribed transition functions. -/
@[expose] def Realized : Prop :=
  ∃ (L : InvertibleSheaf S) (x : ∀ i, Frame L (op (Over.mk (f i)))),
    transition (frameTorsor L.obj etale_le_fpqc zariskiTopology_le_etaleTopology)
      (U := fun i ↦ Over.mk (f i)) x = c

private theorem ratio_eq {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {G : Sheaf J GrpCat} (P : Sheaf.Torsor G) {U : Cᵒᵖ}
    (x y : P.sheaf.obj.obj U) (g : G.obj.obj U) (h : x = g • y) : ratio P x y = g :=
  P.smul_left_injective y ((ratio_smul P x y).trans h)

private theorem cocycle_ext {d : OneCocycle (scalars S).obj (fun i ↦ Over.mk (f i))}
    (h : d.ev = c.ev) : d = c := by
  cases d
  cases c
  exact (OneCocycle.mk.injEq _ _ _ _).mpr (OneCochain.ext h)

theorem realized_of_compatible (L : InvertibleSheaf S)
    (x : ∀ i, (pullback (f i)).obj (𝟙_ S.Modules) ≅ (pullback (f i)).obj L.obj)
    (h : ∀ (T : Over S) (i j : I) (a : T ⟶ Over.mk (f i)) (b : T ⟶ Over.mk (f j)),
      pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ S.Modules) (M₂ := L.obj)
        (f₁ := f i) (f₂ := f i) (x i).hom a.left T.hom T.hom (Over.w a) (Over.w a) =
      globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules))
        ↑((GmGrpObjEquiv (hJ := etale_le_fpqc) T).symm (c.ev i j a b))⁻¹ ≫
      pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ S.Modules) (M₂ := L.obj)
        (f₁ := f j) (f₂ := f j) (x j).hom b.left T.hom T.hom (Over.w b) (Over.w b)) :
    Realized f c := by
  let s : ∀ i, Frame L (op (Over.mk (f i))) :=
    fun i ↦ (frameSheafObjEquiv L.obj (Over.mk (f i))).symm (x i)
  refine ⟨L, s, ?_⟩
  suffices ∀ (i j : I) (T : Over S) (a : T ⟶ Over.mk (f i)) (b : T ⟶ Over.mk (f j)),
      (frameSheaf L.obj etale_le_fpqc).obj.map a.op (s i) =
        c.ev i j a b • (frameSheaf L.obj etale_le_fpqc).obj.map b.op (s j) by
    apply cocycle_ext
    funext i j T a b
    exact ratio_eq (frameTorsor L.obj etale_le_fpqc zariskiTopology_le_etaleTopology)
      _ _ _ (this i j T a b)
  intro i j T a b
  apply (frameSheafObjEquiv _ T).injective
  apply Iso.ext
  rw [frameSheafObjEquiv_smul _ (op T)]
  simp only [frameSheafObjEquiv_map_hom, Iso.trans_hom, asIso_hom, s, Equiv.apply_symm_apply]
  exact h T i j a b

end Surfaces.Red.Kummer
