/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlphaGenerators

/-! # Canonical divisor of the normalized root cover

In additive notation the corrected canonical class upstairs is the
pullback of K - (p - 1) H. When the correction vanishes, every local
equation yields generators in codimension one.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical Scheme.CartierDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [X.Over (Spec (.of k))] {p : ℕ} {H K : SchemeWeilDivisor X}

omit [AlgebraicGeometry.IsNoetherian X] in
theorem cartier_nsmul (Q : Scheme.CartierDivisor X) (m : ℕ) :
    (m • Q).toLineBundleClass = Q.toLineBundleClass ^ m := by
  apply Additive.ofMul.injective
  rw [← toLineBundleClassHom_apply, map_nsmul, toLineBundleClassHom_apply]
  rfl

theorem AlphaCover.formula [Fact p.Prime] [CharP k p] (c : AlphaCover k p H)
    (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (rep : h.line K = LineBundleClass.mk ω) :
    ∃ C, WeilBoundary c.b.F p (pullback c.b.f (h.line (K - (p - 1) • H))) C ∧
      (C = 0 → c.Primitive) := by
  have := h.regularScheme
  obtain ⟨Q, eq, line⟩ := cartier_line h H
  obtain ⟨P, lp, coeff⟩ := dominant_pullback c.b.f Q
  obtain ⟨D, C, u, dual, pos, corr, prim⟩ := c.conductor Q eq P coeff
  obtain ⟨R, hr⟩ := toLineBundleClass_surjective (pullback c.b.f (LineBundleClass.mk ω))
  let _ : c.b.Y.Over (Spec (.of k)) := ⟨c.b.f ≫ (X ↘ Spec (.of k))⟩
  have : c.b.f.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ := (Spec.preimage c.b.v).hom.toAlgebra
  have e : Spec.algebraMap k c.b.F = c.b.v := Spec.map_preimage c.b.v
  have : IsFinite (Spec.algebraMap k c.b.F) := e.symm ▸ c.b.finiteBase
  have : Module.Finite k c.b.F := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp this)
  have comm : (c.b.Y ↘ Spec (.of c.b.F)) ≫ Spec.algebraMap k c.b.F = c.b.Y ↘ Spec (.of k) :=
    (congrArg ((c.b.Y ↘ Spec (.of c.b.F)) ≫ ·) e).trans c.b.comm.symm
  have hp := (Fact.out : p.Prime).pos
  refine ⟨C, ⟨pos, D + R.toWeilDivisor, Scheme.principalCartierDivisor c.b.Y u.toMul +
    R + -((p - 1) • P), (canonical_divisor c.b.f hp c.b.height can D R hr dual).over comm,
      ?_, ?_⟩, prim⟩
  · rw [← toWeilDivisorHom_apply, map_add, map_add, map_neg, map_nsmul, toWeilDivisorHom_apply,
      toWeilDivisorHom_apply, toWeilDivisorHom_apply, toWeilDivisor_principalCartierDivisor,
      ← corr, smul_add]
    abel
  rw [toLineBundleClass_add, toLineBundleClass_add, toLineBundleClass_neg,
    toLineBundleClass_principalCartierDivisor, one_mul, cartier_nsmul, lp, line, hr, line_sub,
    line_nsmul, rep, div_eq_mul_inv, pullback_mul, pullback_inv, pullback_pow]

end Surfaces.Eff
