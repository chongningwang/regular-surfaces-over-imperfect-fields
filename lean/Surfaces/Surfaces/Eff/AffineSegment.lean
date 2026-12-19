/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineLine

/-! # Straight lines in a dense affine chart

Two rational points on an open of affine space have the same image in
a para-abelian variety. Complete the line joining them before applying
rigidity.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k : Type u} [Field k] {σ : Type}

/-- The affine line through a pair of rational points, with named endpoints. -/
theorem affine_segment (x y : Spec (.of k) ⟶ Spec (.of (MvPolynomial σ k)))
    (hx : x ≫ Spec.algebraMap k (MvPolynomial σ k) = 𝟙 _)
    (hy : y ≫ Spec.algebraMap k (MvPolynomial σ k) = 𝟙 _) :
    ∃ l : Spec (.of (Polynomial k)) ⟶ Spec (.of (MvPolynomial σ k)),
      l ≫ Spec.algebraMap k (MvPolynomial σ k) = Spec.algebraMap k (Polynomial k) ∧
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫ l = x ∧
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 1)) ≫ l = y := by
  have base (z : Spec (.of k) ⟶ Spec (.of (MvPolynomial σ k)))
      (hz : z ≫ Spec.algebraMap k (MvPolynomial σ k) = 𝟙 _) (a : k) :
      (Spec.preimage z).hom (MvPolynomial.C a) = a := by
    have e : CommRingCat.ofHom (algebraMap k (MvPolynomial σ k)) ≫
        Spec.preimage z = 𝟙 (CommRingCat.of k) := by
      rw [← Spec.map_inj, Spec.map_comp, Spec.map_preimage, Spec.map_id]
      exact hz
    exact congrArg (fun m : CommRingCat.of k ⟶ CommRingCat.of k ↦ m.hom a) e
  let r := MvPolynomial.eval₂Hom (Polynomial.C : k →+* Polynomial k)
    (fun i ↦ (1 - Polynomial.X) * Polynomial.C ((Spec.preimage x).hom (MvPolynomial.X i)) +
      Polynomial.X * Polynomial.C ((Spec.preimage y).hom (MvPolynomial.X i)))
  refine ⟨Spec.map (CommRingCat.ofHom r), ?_, ?_, ?_⟩
  · rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a ↦ by
      change r (MvPolynomial.C a) = Polynomial.C a
      simp [r]
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine (congrArg Spec.map (CommRingCat.hom_ext ?_)).trans (Spec.map_preimage x)
    change (Polynomial.evalRingHom 0).comp r = (Spec.preimage x).hom
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [r, base x hx]
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine (congrArg Spec.map (CommRingCat.hom_ext ?_)).trans (Spec.map_preimage y)
    change (Polynomial.evalRingHom 1).comp r = (Spec.preimage y).hom
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [r, base y hy]

variable {U P : Scheme.{u}} {π : P ⟶ Spec (.of k)}

/-- Equality still holds if the generic line has finitely many missing points. -/
theorem ParaAbelian.segment [IsAlgClosed k] (pa : ParaAbelian k π)
    (j : U ⟶ Spec (.of (MvPolynomial σ k))) [IsOpenImmersion j] (b : U ⟶ P)
    (hb : b ≫ π = j ≫ Spec.algebraMap k (MvPolynomial σ k))
    (x y : Spec (.of k) ⟶ U)
    (hx : (x ≫ j) ≫ Spec.algebraMap k (MvPolynomial σ k) = 𝟙 _)
    (hy : (y ≫ j) ≫ Spec.algebraMap k (MvPolynomial σ k) = 𝟙 _) :
    x ≫ b = y ≫ b := by
  obtain ⟨l, hl, lx, ly⟩ := affine_segment _ _ hx hy
  let sq := IsPullback.of_hasPullback l j
  let i := pullback.fst l j
  let g := pullback.snd l j
  let s := sq.lift _ _ lx
  let t := sq.lift _ _ ly
  have sx : s ≫ g = x := sq.lift_snd ..
  have ty : t ≫ g = y := sq.lift_snd ..
  have : Nonempty ↥(pullback l j) := ⟨s default⟩
  let r := projectiveLine.polynomialChartι k 0
  have : IsDominant (i ≫ r) :=
    ⟨(i ≫ r).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := Scheme.IsCurveOver.isNoetherian k (projectiveLine k)
  have : TauCeti.AlgebraicGeometry.IsRegular (projectiveLine k) := ⟨fun _ ↦ inferInstance⟩
  have := pa.1
  have w : (g ≫ b) ≫ π = (i ≫ r) ≫ projectiveLine k ↘ Spec (.of k) := by
    rw [Category.assoc, hb, ← Category.assoc, ← sq.w, Category.assoc, hl, Category.assoc,
      projectiveLine.polynomialChartι_over]
  obtain ⟨a, ha, eq⟩ := extend_curve (i ≫ r) (g ≫ b) w
  obtain ⟨c, rfl⟩ := pa.projective_line ha
  have fac : g ≫ b = (g ≫ j ≫ Spec.algebraMap k (MvPolynomial σ k)) ≫ c := by
    rw [← eq, ← Category.assoc, ← w, Category.assoc g b π, hb]
  have val (z : Spec (.of k) ⟶ U) (hz : (z ≫ j) ≫ Spec.algebraMap k (MvPolynomial σ k) = 𝟙 _)
      (u : Spec (.of k) ⟶ pullback l j) (hu : u ≫ g = z) : z ≫ b = c := by
    rw [← hu, Category.assoc, fac, ← Category.assoc, ← Category.assoc u g,
      hu, ← Category.assoc, hz, Category.id_comp]
  exact (val x hx s sx).trans (val y hy t ty).symm

end Surfaces.Eff
