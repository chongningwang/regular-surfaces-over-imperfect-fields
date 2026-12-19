/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Frames
public import Surfaces.Eff.DegreeZero

/-! # Dual sections in local frames

A collection of regular scalars transforming by the dth power of
the transition functions is a section of the inverse dth power.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory

variable {X : Scheme.{u}} {ι : Type*} {L P : InvertibleSheaf X}

theorem Generates.tensor_bijective {U : X.Opens} {s : Γ(L.obj, U)} (hs : Generates L s)
    (P : InvertibleSheaf X) (d : ℕ) :
    Function.Bijective (tmulRight P.obj (tensorPowSection s d)) :=
  bijective_tmulRight_tensorPowSection _ _ (by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff _ (𝟙 U)).mp hs) _

theorem dual_section (d : ℕ) (rep : mk P = (mk L ^ d)⁻¹)
    (U : ι → X.Opens) (cover : ⊤ ≤ iSup U)
    (s : ∀ i, Γ(L.obj, U i)) (gen : ∀ i, Generates L (s i))
    (a : ∀ i, Γ(X, U i)) (ne : ∃ i, a i ≠ 0)
    (compat : ∀ (i j) (r : Γ(X, U i ⊓ U j)),
      r • L.obj.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
        L.obj.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j) →
      r ^ d * X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i) =
        X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (a j)) :
    ∃ t : Γ(P.obj, ⊤), t ≠ 0 := by
  have eq : mk (P.tensorProduct (Ample.power L d)) = 1 := by
    rw [mk_tensorProduct, rep, Ample.power_mk, inv_mul_cancel]
  obtain ⟨e⟩ := mk_eq_one_iff.mp eq
  let f : (𝟙_ X.Modules) ≅ P.obj ⊗ TauCeti.tensorPow L.obj d :=
    e.symm ≪≫ P.tensorProductObjIso (Ample.power L d)
  choose t ht using fun i ↦ ((gen i).tensor_bijective P d).2 (f.hom.app (U i) (a i))
  have restrict (i : ι) {V : X.Opens} (j : V ⟶ U i) :
      tmulRight P.obj (tensorPowSection (L.obj.presheaf.map j.op (s i)) d)
          (P.obj.presheaf.map j.op (t i)) =
        f.hom.app V (X.presheaf.map j.op (a i)) := by
    rw [← map_tmulRight_tensorPowSection, ht]
    exact (PresheafOfModules.naturality_apply f.hom.val j.op _).symm
  let M : TopCat.Sheaf AddCommGrpCat X := ⟨P.obj.presheaf, P.obj.isSheaf⟩
  obtain ⟨u, hu, -⟩ := M.existsUnique_gluing' U ⊤ (fun i ↦ (U i).leTop) cover t (by
    intro i j
    let l : U i ⊓ U j ⟶ U i := homOfLE inf_le_left
    let r : U i ⊓ U j ⟶ U j := homOfLE inf_le_right
    obtain ⟨b, hb, -⟩ := ((gen i).restrict l).coeff (L.obj.presheaf.map r.op (s j))
    apply (((gen j).restrict r).tensor_bijective P d).1
    change tmulRight P.obj _ (P.obj.presheaf.map l.op (t i)) =
      tmulRight P.obj _ (P.obj.presheaf.map r.op (t j))
    rw [restrict j r, ← hb, tmulRight_tensorPowSection_smul, LinearMap.map_smul, restrict i l]
    exact (Hom.app_smul f.hom (b ^ d) (X.presheaf.map l.op (a i))).symm.trans
      (congrArg (fun y : Γ(X, U i ⊓ U j) ↦ f.hom.app _ y) (compat i j b hb)))
  refine ⟨u, fun zero ↦ ?_⟩
  obtain ⟨i, hi⟩ := ne
  have z : P.obj.presheaf.map (U i).leTop.op u = t i := hu i
  rw [zero, map_zero] at z
  have q := ht i
  rw [← z, map_zero] at q
  exact hi ((ConcreteCategory.bijective_of_isIso (f.hom.app (U i))).1
    (q.symm.trans (map_zero (f.hom.app (U i)).hom).symm))

end Surfaces.Eff
