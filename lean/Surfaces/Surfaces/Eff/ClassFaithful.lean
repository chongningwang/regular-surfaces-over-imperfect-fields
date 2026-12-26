/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CohomologyWeight
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! # A nonzero invariant class detects infinitesimal characters -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped TensorProduct CategoryTheory.MonObj

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

private theorem cancel_tmul {V : Type u} [AddCommGroup V] [Module k V]
    {v : V} (hv : v ≠ 0) {a b : R} (e : a ⊗ₜ[k] v = b ⊗ₜ[k] v) : a = b := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  simpa [hf] using congrArg (fun z ↦ TensorProduct.rid k R (f.lTensor R z)) e

open LineFrame

variable {X Y : Over (Spec (.of k))} {q : Y ⟶ X} {n m : ℕ}

theorem class_faithful [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
    {L : InvertibleSheaf X.left} {z : Cohomology ((pullback q.left).obj L.obj) m}
    (hz : z ≠ 0) :
    let s := fst (SpecOver k R) Y
    let x := snd (SpecOver k R) Y
    Function.Injective (fun u : Γ(Spec (.of R), ⊤)ˣ ↦
      (unitMap s.left u).val • testClass x.left rfl z) := by
  intro s x u v e
  let _ : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  let _ : (SpecOver k R ⊗ Y).left.Over (Spec (.of R)) := ⟨s.left⟩
  have sq : IsPullback x.left ((SpecOver k R ⊗ Y).left ↘ Spec (.of R))
      (Y.left ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    (IsPullback.of_hasPullback (SpecOver k R).hom Y.hom).flip
  let N := (pullback q.left).obj L.obj
  let B := cohomologyBaseChangeLinearEquiv sq N m
  let j := (pullbackComp x.left q.left).app L.obj
  have val (a : Γ(Spec (.of R), ⊤)ˣ) :
      cohomologyMapLinear j.hom m (B ((specUnit R a).val ⊗ₜ[k] z)) =
        (unitMap s.left a).val • testClass x.left rfl z := by
    have eq : baseRingToGlobalSections R (SpecOver k R ⊗ Y).left (specUnit R a).val =
        (unitMap s.left a).val := by
      rw [baseRingToGlobalSections_apply, specUnit_apply]
      change ((Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv ≫
        s.left.appTop) a.val = s.left.appTop a.val
      exact ConcreteCategory.congr_hom ((Scheme.ΓSpecIso (.of R)).hom_inv_id_assoc
        s.left.appTop) a.val
    rw [show B _ = _ from cohomologyBaseChangeLinearEquiv_tmul sq N m _ z,
      base_smul_cohomology, eq, LinearMap.map_smul]
    simp only [testClass, eqToHom_refl, Category.comp_id]
    rfl
  have inj : Function.Injective (cohomologyMapLinear j.hom m) := by
    apply Function.LeftInverse.injective (g := cohomologyMapLinear j.inv m)
    intro a
    rw [← LinearMap.comp_apply, ← cohomologyMapLinear_comp, Iso.hom_inv_id,
      cohomologyMapLinear_id, LinearMap.id_apply]
  apply (specUnit R).injective
  apply Units.ext
  apply cancel_tmul (k := k) (R := R) hz
  exact B.injective (inj ((val u).trans (e.trans (val v).symm)))

/-- Flat base change supplies faithfulness, including for nonreduced μₙ. -/
theorem FiniteTorsor.invariant_of_nonzero [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
    {d : PointAction (Mu.group k n) Y} (h : FiniteTorsor (H := Mu.group k n) d q)
    {L : InvertibleSheaf X.left}
    {z : Cohomology ((pullback q.left).obj L.obj) m} (hz : z ≠ 0)
    (fixed : let s := fst (Mu.group k n) Y
             let x := snd (Mu.group k n) Y
             testClass (d.act s x).left (h.left s x) z = testClass x.left rfl z) :
    h.InvariantClass L m :=
  ⟨z, fixed, class_faithful (R := Mu.Ring k n) (L := L) hz⟩

end Surfaces.Eff
