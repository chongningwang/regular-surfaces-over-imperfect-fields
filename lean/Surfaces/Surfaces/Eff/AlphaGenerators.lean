/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ShiftedCorrection

/-! # Generators at primes with zero conductor
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical Scheme.CartierDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [X.Over (Spec (.of k))] {p : ℕ} {H : SchemeWeilDivisor X}

namespace AlphaCover

variable (c : AlphaCover k p H)

/-- At every prime above i, every regular local presentation of the
torsor gives a generator for the normalization. -/
@[expose] def Primitive : Prop :=
  let _ := c.b.f.functionFieldMap.hom.toAlgebra
  ∀ (Q : Scheme.CartierDivisor X), Q.toWeilDivisor = H →
    ∀ (t : CodimensionOnePoint c.b.Y) (i : CodimensionOnePoint X),
      c.b.f (t : c.b.Y) = (i : X) → ∀ (u : X.functionFieldˣ), Q.IsLocalEquationAt (i : X) u →
      ∀ b : X.functionField, (p : ℤ) * H i ≤ Scheme.ord (c.a - b ^ p) (i : X) →
        ∃ v ∈ localRing t, c.root = c.b.f.functionFieldMap.hom u * v +
          c.b.f.functionFieldMap.hom b ∧ Canonical.Generates X.functionField (localRing t)
            (fun _ : Fin 1 ↦ v)

variable [Fact p.Prime] [CharP k p] [IsNormalScheme X]

theorem tuple {Q : Scheme.CartierDivisor X} (hq : Q.toWeilDivisor = H)
    {P : Scheme.CartierDivisor c.b.Y}
    (coeff : ∀ t : CodimensionOnePoint c.b.Y, ∀ u : X.functionFieldˣ,
      Q.IsLocalEquationAt (c.b.f (t : c.b.Y)) u →
      P.toWeilDivisor t = Scheme.ord (c.b.f.functionFieldMap.hom u) (t : c.b.Y))
    (t : CodimensionOnePoint c.b.Y) (i : CodimensionOnePoint X)
    (hi : c.b.f (t : c.b.Y) = (i : X))
    (u : X.functionFieldˣ) (hu : Q.IsLocalEquationAt (i : X) u)
    (b : X.functionField) (hb : (p : ℤ) * H i ≤ Scheme.ord (c.a - b ^ p) (i : X)) :
    let _ := c.b.f.functionFieldMap.hom.toAlgebra
    ∃ v, c.root = c.b.f.functionFieldMap.hom u * v + c.b.f.functionFieldMap.hom b ∧
      LocalTuple X.functionField p (fun _ : Fin 1 ↦ c.root)
        P.toWeilDivisor t (fun _ ↦ v) := by
  intro alg
  obtain ⟨v, hv, eq⟩ := c.local_form t i hi (hq ▸ local_equation_ord Q i hu) b hb
  refine ⟨v, eq, fun _ ↦ hv, adjoin_affine eq c.basis.adjoin_gen_eq_top,
    c.b.f.functionFieldMap.hom u, ?_, (coeff t u (hi.symm ▸ hu)).symm, ?_⟩
  · exact (map_ne_zero_iff _ c.b.f.functionFieldMap.hom.injective).mpr u.ne_zero
  rw [eq]
  exact top_affine p b u v

theorem conductor (Q : Scheme.CartierDivisor X) (hq : Q.toWeilDivisor = H)
    (P : Scheme.CartierDivisor c.b.Y)
    (coeff : ∀ t : CodimensionOnePoint c.b.Y, ∀ u : X.functionFieldˣ,
      Q.IsLocalEquationAt (c.b.f (t : c.b.Y)) u →
      P.toWeilDivisor t = Scheme.ord (c.b.f.functionFieldMap.hom u) (t : c.b.Y)) :
    let _ := c.b.f.functionFieldMap.hom.toAlgebra
    ∃ (D C : SchemeWeilDivisor c.b.Y) (u : Additive c.b.Y.functionFieldˣ),
      FiniteDuality X.functionField D ∧ 0 ≤ C ∧
      D + (p - 1) • (C + P.toWeilDivisor) = (orders c.b.Y).principalDivisor u ∧
      (C = 0 → c.Primitive) := by
  intro alg
  have hp := (Fact.out : p.Prime).one_lt
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  have := expChar_of_injective_algebraMap
    (algebraMap X.functionField c.b.Y.functionField).injective p
  have gen : Algebra.adjoin X.functionField (Set.range (fun _ : Fin 1 ↦ c.root)) = ⊤ := by
    rw [Set.range_const]
    exact c.basis.adjoin_gen_eq_top
  have dim : Module.finrank X.functionField c.b.Y.functionField = p ^ 1 := by
    rw [c.basis.finrank, pow_one]
    exact c.dim
  have := Module.finite_of_finrank_pos (R := X.functionField) (M := c.b.Y.functionField)
    (by rw [dim, pow_one]; omega)
  have bases := local_bases c.b.f hp c.b.height dim
  obtain ⟨D, dual⟩ := exists_duality c.b.f hp c.b.height
  have ht : Frobenius.HeightOne p (algebraMap X.functionField c.b.Y.functionField) := c.b.generic
  obtain ⟨C, u, pos, eq, prim⟩ := shifted_correction hp ht bases dual _ gen
    (fun _ ↦ top_ne hp ht dim) P.toWeilDivisor (by
      intro t
      let i : CodimensionOnePoint X :=
        ⟨c.b.f (t : c.b.Y), (c.b.f.coheight_apply_eq_coheight _).trans t.property⟩
      obtain ⟨a, ha⟩ := exists_isLocalEquationAt Q (i : X)
      obtain ⟨U, mem, b, hb⟩ := c.cls.bound (i : X)
      obtain ⟨v, -, form⟩ := c.tuple hq coeff t i rfl a ha b (by
        simpa only [Finsupp.smul_apply, nsmul_eq_mul] using
          hb (sub_ne_zero.mpr (c.cls.nonpower b)) i mem)
      exact ⟨_, form⟩)
  refine ⟨D, C, u, dual, pos, eq, fun zero Q' eq' t i hi a ha b hb ↦ ?_⟩
  obtain rfl := toWeilDivisor_injective (eq'.trans hq.symm)
  obtain ⟨v, rel, form⟩ := c.tuple hq coeff t i hi a ha b hb
  exact ⟨v, form.regular 0, rel, prim t (by rw [zero]; rfl) _ form⟩

end AlphaCover

end Surfaces.Eff
