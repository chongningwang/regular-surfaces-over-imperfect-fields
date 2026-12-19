/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineLine
public import TauCeti.RingTheory.Spectrum.Prime.Topology

/-! # A para-abelian variety admits only constant maps from affine space

Join the origin and the geometric generic point by a line, then cancel
the dominant geometric generic point using separatedness.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MvPolynomial

variable {k E F : Type u} [Field k] [Field E] [Field F] [Algebra k E]
  {P : Scheme.{u}} {π : P ⟶ Spec (.of k)} {σ : Type u}

/-- A line through the origin, parameterized over the field of the second point. -/
theorem affine_path (r : MvPolynomial σ E →+* F) :
    ∃ l : MvPolynomial σ E →+* Polynomial F,
      (Polynomial.evalRingHom 1).comp l = r ∧
      (Polynomial.evalRingHom 0).comp l = r.comp (C.comp (eval fun _ ↦ 0)) ∧
      l.comp (algebraMap k (MvPolynomial σ E)) =
        Polynomial.C.comp (r.comp (algebraMap k (MvPolynomial σ E))) := by
  let l := eval₂Hom (Polynomial.C.comp (r.comp C)) (fun i ↦ Polynomial.X * Polynomial.C (r (X i)))
  refine ⟨l, ?_, ?_, ?_⟩
  · apply MvPolynomial.ringHom_ext <;> intro i <;> simp [l]
  · apply MvPolynomial.ringHom_ext <;> intro i <;> simp [l]
  · ext a
    rw [IsScalarTower.algebraMap_eq k E (MvPolynomial σ E), MvPolynomial.algebraMap_eq]
    simp [l]

theorem ParaAbelian.affine_space (h : ParaAbelian k π)
    (g : Spec (.of (MvPolynomial σ E)) ⟶ P)
    (w : g ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ E)))) :
    ∃ c : Spec (.of E) ⟶ P, g =
      Spec.map (CommRingCat.ofHom (C : E →+* MvPolynomial σ E)) ≫ c := by
  let R := MvPolynomial σ E
  let u : R →+* E := eval fun _ ↦ 0
  let K := AlgebraicClosure (FractionRing R)
  let r : R →+* K := (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  have inj : Function.Injective r :=
    (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R (FractionRing R))
  let j := Spec.map (CommRingCat.ofHom r)
  have : IsDominant j := ⟨RingHom.denseRange_comap_of_injective r inj⟩
  have := h.1
  refine ⟨Spec.map (CommRingCat.ofHom u) ≫ g, ext_of_isDominant_of_isSeparated π ?_ j ?_⟩
  · rw [Category.assoc, Category.assoc, w, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    refine RingHom.ext fun a ↦ ?_
    change algebraMap k (MvPolynomial σ E) a = C (u (algebraMap k (MvPolynomial σ E) a))
    rw [IsScalarTower.algebraMap_eq k E (MvPolynomial σ E), MvPolynomial.algebraMap_eq,
      RingHom.comp_apply]
    exact congrArg C (MvPolynomial.eval_C (f := fun _ : σ ↦ (0 : E)) _).symm
  · obtain ⟨l, t, z, c⟩ := affine_path (k := k) r
    let v := Spec.map (CommRingCat.ofHom (r.comp (algebraMap k R)))
    let b := Spec.map (CommRingCat.ofHom l)
    have eq : (b ≫ g) ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) ≫ v := by
      unfold b v
      rw [Category.assoc, w, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext c)
    have a := h.endpoints v eq 1 0
    unfold b at a
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, t, z] at a
    unfold j
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact a

end Surfaces.Eff
