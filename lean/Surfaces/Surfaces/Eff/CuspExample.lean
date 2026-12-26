/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CuspAlbanese
public import Surfaces.Eff.ProductDuality
public import Surfaces.Eff.Exponents

/-! # The Picard examples in characteristics two and three
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

variable {k : Type u} [Field k]

/-- The product carries a trivial canonical line and a line of exact order p. -/
@[expose] def PicardWitness (Z : Over (Spec (.of k))) (p : ℕ) : Prop :=
  let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
  RegularSurface k Z.left ∧ IsCanonical k Z.left (InvertibleSheaf.trivial Z.left) ∧
    TrivialAlbanese k Z.left ∧
    ∃ L : LineBundleClass Z.left, NumTrivial k Z.left L ∧ orderOf L = p

variable {p : ℕ} [CharP k p]

theorem PicardWitness.example_of {Z : Over (Spec (.of k))} (e : PicardWitness Z p) :
    PicardExample.{u} p p := by
  let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
  obtain ⟨r, c, t, L, n, h⟩ := e
  refine ⟨k, inferInstance, inferInstance, Z.left, inferInstance, _, L, r, c, ?_, t, n, h⟩
  rw [mk_trivial]
  exact numTrivial_one

open Binary

theorem cusp_example_of_top [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    {a b : k}
    (ha : (cusp a).Parameters)
    (top : TopLine 2 ((cusp a).obj ⊗ (cusp b).obj)
      (exterior (cusp a).obj (cusp b).obj
        (InvertibleSheaf.trivial (cusp a).curve) (InvertibleSheaf.trivial (cusp b).curve)))
    (r : SurfaceOver ((cusp a).obj ⊗ (cusp b).obj))
    (s t : k) (e : t ^ 2 = s ^ 3 + a) :
    PicardWitness ((cusp a).obj ⊗ (cusp b).obj) p := by
  let A := (cusp a).obj
  let B := (cusp b).obj
  obtain ⟨iso⟩ := mk_eq_one_iff.mp (exterior_trivial A B)
  refine ⟨r, ?_, cusp_albanese hp a b r, product_order b hp ha s t e⟩
  exact top.2.2.iso (InvertibleSheaf.trivialObjIsoUnit _ ≪≫ iso.symm)

theorem cusp_example [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    (prod : ProductDuality k) {a b : k}
    (ha : (cusp a).Parameters) (hb : (cusp b).Parameters)
    (r : SurfaceOver ((cusp a).obj ⊗ (cusp b).obj))
    (s t : k) (e : t ^ 2 = s ^ 3 + a) :
    PicardWitness ((cusp a).obj ⊗ (cusp b).obj) p := by
  let A := (cusp a).obj
  let B := (cusp b).obj
  have : IsIntegral A.left := ha.curve.toIsIntegral
  have : IsIntegral B.left := hb.curve.toIsIntegral
  have top := prod ha.top hb.top
  exact cusp_example_of_top hp ha top r s t e

end

namespace Parameters

open Binary MonoidalCategory

/-- The example over a given presentation of the rational function field. -/
theorem picard {F K : Type u} [Field F] [Field K] {σ : Type u}
    [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p = 2 ∨ p = 3)
    (prod : ProductDuality K)
    {i j l : σ} (h : i ≠ j) (hi : l ≠ i) (hj : l ≠ j) :
    PicardWitness ((marked F K i j).obj ⊗ (cusp (var F K l)).obj) p := by
  exact cusp_example hp prod (marked_regular F K h) (cusp_regular F K l)
    (surface F K h hi hj) (var F K i) (var F K j) (by ring)

abbrev Three (p : ℕ) [Fact p.Prime] := FieldOf (ZMod p) (Fin 3)

/-- The two factors 2 and 3 needed for the uniform Picard exponent. -/
theorem picard_example {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    (prod : ProductDuality (Three p)) :
    PicardExample.{0} p p := by
  exact (picard (F := ZMod p) (σ := Fin 3) hp prod (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide)).example_of

end Parameters

end Surfaces.Eff
