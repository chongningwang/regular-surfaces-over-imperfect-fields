/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExteriorFrames

/-! # Detecting a torsor character on top cohomology -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules

namespace Surfaces.Eff

universe u

namespace LineFrame

variable {X Y U : Scheme.{u}} {q : Y ⟶ X} {L : InvertibleSheaf X} {n : ℕ}

private theorem linear_apply {M N : X.Modules} (f : M ⟶ N) (i : ℕ) (x : Cohomology M i) :
    cohomologyMapLinear f i x = cohomologyMap f i x := by
  rw [cohomologyMapLinear_apply, cohomologyFunctor_map]
  rfl

/-- Pull back a class along a test map, identifying the composite with w. -/
def testClass (a : U ⟶ Y) {w : U ⟶ X} (h : a ≫ q = w) {N : X.Modules}
    (z : Cohomology ((pullback q).obj N) n) : Cohomology ((pullback w).obj N) n :=
  cohomologyMapLinear ((pullbackComp a q).hom.app N ≫
    eqToHom (by rw [h])) n (a.cohomologyPullback _ n z)

theorem testClass_frame (e : LineFrame L q) (a : U ⟶ Y) {w : U ⟶ X} (h : a ≫ q = w)
    (z : Cohomology ((pullback q).obj (𝟙_ X.Modules)) n) :
    testClass a h (cohomologyMapLinear (iso e).hom n z) =
      cohomologyMapLinear (iso (e.res a h)).hom n (testClass a h z) := by
  subst w
  simp only [testClass, eqToHom_refl, Category.comp_id]
  have eq := a.cohomologyPullback_cohomologyMap (iso e).hom n z
  rw [← linear_apply, ← linear_apply] at eq
  rw [eq, ← LinearMap.comp_apply, ← cohomologyMapLinear_comp, ← comp_res,
    cohomologyMapLinear_comp, LinearMap.comp_apply]

theorem scale_class (e : LineFrame L q) (u : Γ(Y, ⊤)ˣ)
    (z : Cohomology ((pullback q).obj (𝟙_ X.Modules)) n) :
    cohomologyMapLinear (iso (scale u e)).hom n z =
      cohomologyMapLinear (iso e).hom n (u.val • z) := by
  rw [iso_scale, cohomologyMapLinear_comp, LinearMap.comp_apply]
  rw [linear_apply (globalSectionsSmul _ _)]
  exact congrArg (cohomologyMapLinear (iso e).hom n)
    (cohomologyMap_globalSectionsSmul_apply _ n u.val z)

theorem class_injective (e : LineFrame L q) (n : ℕ) :
    Function.Injective (cohomologyMapLinear (iso e).hom n) := by
  apply Function.LeftInverse.injective (g := cohomologyMapLinear (iso e).inv n)
  intro z
  rw [← LinearMap.comp_apply, ← cohomologyMapLinear_comp, Iso.hom_inv_id,
    cohomologyMapLinear_id, LinearMap.id_apply]

end LineFrame

open LineFrame

variable {k : Type u} [Field k] {H X Y : Over (Spec (.of k))} [GrpObj H]
  {q : Y ⟶ X} {d : PointAction H Y} {L : InvertibleSheaf X.left} {n : ℕ}

namespace FiniteTorsor

variable (h : FiniteTorsor d q)

/-- Only cohomology of the structure sheaf, independent of the canonical line. -/
def StructureWeight (n : ℕ) (v : Γ(H.left, ⊤)ˣ) : Prop :=
  let s := fst H Y
  let x := snd H Y
  ∀ z : Cohomology ((pullback q.left).obj (𝟙_ X.left.Modules)) n,
    testClass (d.act s x).left (h.left s x) z =
      (unitMap s.left v).val • testClass x.left rfl z

/-- One invariant class with faithful restriction over the full group scheme. -/
def InvariantClass (L : InvertibleSheaf X.left) (n : ℕ) : Prop :=
  let s := fst H Y
  let x := snd H Y
  ∃ z : Cohomology ((pullback q.left).obj L.obj) n,
    testClass (d.act s x).left (h.left s x) z = testClass x.left rfl z ∧
    Function.Injective (fun u : Γ(H.left, ⊤)ˣ ↦
      (unitMap s.left u).val • testClass x.left rfl z)

theorem weight_of_class [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [IsIso Y.hom.appTop]
    (e : LineFrame L q.left) {v : Γ(H.left, ⊤)ˣ}
    (hv : h.StructureWeight n v) (hi : h.InvariantClass L n) : FrameWeight d e v⁻¹ := by
  obtain ⟨χ, hc⟩ := FrameWeight.exists_weight h e
  obtain ⟨z, hz, inj⟩ := hi
  let s := fst H Y
  let x := snd H Y
  let t := cohomologyMapLinear (iso e).inv n z
  have ht : cohomologyMapLinear (iso e).hom n t = z := by
    unfold t
    rw [← LinearMap.comp_apply, ← cohomologyMapLinear_comp, Iso.inv_hom_id,
      cohomologyMapLinear_id, LinearMap.id_apply]
  have eq : χ * v = 1 := by
    apply inj
    change (unitMap s.left (χ * v)).val • testClass x.left rfl z =
      (unitMap s.left 1).val • testClass x.left rfl z
    rw [map_one, Units.val_one, one_smul]
    refine Eq.trans ?_ hz
    rw [← ht, testClass_frame e x.left, testClass_frame e (d.act s x).left,
      hc s x (h.left s x) rfl, scale_class, hv t, map_mul, Units.val_mul, mul_smul,
      LinearMap.map_smul, LinearMap.map_smul]
  rw [← eq_inv_of_mul_eq_one_left eq]
  exact fun {_} a b _ ha hb ↦ hc a b ha hb

end FiniteTorsor

end Surfaces.Eff
