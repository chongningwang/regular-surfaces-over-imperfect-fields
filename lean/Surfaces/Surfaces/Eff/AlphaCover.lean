/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalizeCover
public import Mathlib.FieldTheory.KummerPolynomial

/-! # Normalizing the generic equation of an additive torsor
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem height_single {E L : Type*} [Field E] [Field L] [Algebra E L] [CharP L p]
    {t : L} (gen : Algebra.adjoin E ({t} : Set L) = ⊤)
    (pow : ∃ a : E, algebraMap E L a = t ^ p) : Frobenius.HeightOne p (algebraMap E L) := by
  intro z
  have mem : z ∈ Algebra.adjoin E ({t} : Set L) := by rw [gen]; trivial
  induction mem using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact pow
  | algebraMap r => exact ⟨r ^ p, map_pow _ _ _⟩
  | add x y _ _ a b =>
    obtain ⟨s, hs⟩ := a
    obtain ⟨u, hu⟩ := b
    exact ⟨s + u, by rw [add_pow_char, map_add, hs, hu]⟩
  | mul x y _ _ a b =>
    obtain ⟨s, hs⟩ := a
    obtain ⟨u, hu⟩ := b
    exact ⟨s * u, by rw [mul_pow, map_mul, hs, hu]⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [X.Over (Spec (.of k))] {H : SchemeWeilDivisor X}

/-- The finite cover is already equipped with its exact field of constants.
The displayed generator is a root in the actual function field upstairs. -/
structure AlphaCover (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [X.Over (Spec (.of k))] (p : ℕ) (H : SchemeWeilDivisor X) where
  b : HeightCover k X p
  a : X.functionField
  cls : AlphaClass p H a
  basis : let _ := b.f.functionFieldMap.hom.toAlgebra
          PowerBasis X.functionField b.Y.functionField
  dim : let _ := b.f.functionFieldMap.hom.toAlgebra; basis.dim = p
  eq : let _ := b.f.functionFieldMap.hom.toAlgebra; b.f.functionFieldMap.hom a = basis.gen ^ p

variable [CharP k p]

theorem AlphaClass.normalize (h : RegularSurface k X) {a : X.functionField}
    (c : AlphaClass p H a) : Nonempty (AlphaCover k p H) := by
  let P := Polynomial.X ^ p - C a
  have irr : Irreducible P := irreducible_X_pow_sub_C_of_prime Fact.out
    (fun b ↦ (c.nonpower b).symm)
  let _ : Fact (Irreducible P) := ⟨irr⟩
  let B := AdjoinRoot.powerBasis irr.ne_zero
  have dim : B.dim = p := (AdjoinRoot.powerBasis_dim _).trans (natDegree_X_pow_sub_C _)
  have pow : algebraMap X.functionField (AdjoinRoot P) a = B.gen ^ p :=
    (root_X_pow_sub_C_pow p a).symm
  have := charP_of_injective_ringHom (algebraMap k X.functionField).injective p
  have := charP_of_injective_ringHom (algebraMap X.functionField (AdjoinRoot P)).injective p
  have := Module.finite_of_finrank_pos (R := X.functionField) (M := AdjoinRoot P)
    (by rw [B.finrank, dim]; exact (Fact.out : p.Prime).pos)
  obtain ⟨b, e, comm⟩ := normalize_cover h (AdjoinRoot P)
    (height_single B.adjoin_gen_eq_top ⟨a, pow⟩)
  let _ := b.f.functionFieldMap.hom.toAlgebra
  let j : b.Y.functionField ≃ₐ[X.functionField] AdjoinRoot P :=
    AlgEquiv.ofRingEquiv (f := e) comm
  refine ⟨b, a, c, B.map j.symm, dim, ?_⟩
  change algebraMap X.functionField b.Y.functionField a = (j.symm B.gen) ^ p
  rw [← map_pow, ← pow, j.symm.commutes]

theorem LastTwist.cover {h : RegularSurface k X} {m : ℕ} (last : LastTwist h H m) :
    Nonempty (AlphaCover k p (m • H)) := by
  obtain ⟨a, c⟩ := last.alpha (p := p)
  exact c.normalize h

end Surfaces.Eff
