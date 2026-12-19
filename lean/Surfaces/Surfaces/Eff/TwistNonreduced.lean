/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistSplit
public import Surfaces.Eff.CyclicNonreduced
public import Surfaces.Eff.RootConstants

/-! # Geometric non-reducedness of the twisted cover

An equation that splits up to a scalar over an algebraic extension
splits after adjoining the new constants and a root of the parameter.
The obstruction at the generic point then applies.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped TensorProduct

namespace Twist

theorem tensor_root {k K E H F : Type*} [Field k] [Field K] [Field E] [Field H] [Field F]
    [Algebra k K] [Algebra K E] [Algebra k H] [Algebra k F] [Algebra.IsAlgebraic k F]
    (g : H →+* E)
    (comm : ∀ a, g (algebraMap k H a) = algebraMap K E (algebraMap k K a))
    {p : ℕ} (pos : 0 < p) (t : K) {a : H} {w : H ⊗[k] F} {u : F}
    (eq : a ⊗ₜ[k] (1 : F) = (1 ⊗ₜ[k] u) * w ^ p) :
    ∃ z : E ⊗[K] AlgebraicClosure K,
      z ^ p = (algebraMap K E t * g a) ⊗ₜ[K] 1 := by
  let Ω := AlgebraicClosure K
  let _ := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K E := .of_algebraMap_eq' rfl
  have : IsScalarTower k K (E ⊗[K] Ω) := inferInstance
  let i : E →ₐ[K] E ⊗[K] Ω := Algebra.TensorProduct.includeLeft
  let j : Ω →ₐ[K] E ⊗[K] Ω := Algebra.TensorProduct.includeRight
  let x : H →ₐ[k] E := ⟨g, comm⟩
  let y : F →ₐ[k] Ω := IsAlgClosed.lift
  let r := Algebra.TensorProduct.productMap ((i.restrictScalars k).comp x)
    ((j.restrictScalars k).comp y)
  have h : i (g a) = j (y u) * r w ^ p := by
    have e := congrArg r eq
    rw [map_mul, map_pow, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, map_one, one_mul] at e
    exact e
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω t * y u) pos
  refine ⟨j v * r w, ?_⟩
  change _ = i (algebraMap K E t * g a)
  rw [mul_pow, ← map_pow, hv, map_mul, map_mul, h, ← mul_assoc, i.commutes, j.commutes]

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {X S Z : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [IsIntegral S]
  [S.Over (Spec (.of (RatFunc k)))] {g : S ⟶ X} [IsDominant g]
  {p : ℕ} [Fact p.Prime] [CharP k p] {L : LineBundleClass X} {d : Datum p L}

theorem nonreduced (q : IsPullback g (S ↘ Spec (.of (RatFunc k))) (X ↘ Spec (.of k))
    (Spec.algebraMap k (RatFunc k))) (c : CyclicCover p (coefficient k d g))
    (h : RegularVariety k X) (geom : GeometricallyIntegral (X ↘ Spec (.of k)))
    [IsIntegral Z] [IsNormalScheme Z] [Z.Over (Spec (.of F))] [IsProper (Z ↘ Spec (.of F))]
    (π : Z ⟶ Extend k F X) [IsDominant (π ≫ Extend.fst k F X)]
    (ov : π ≫ Extend.base k F X = Z ↘ Spec (.of F))
    (mono : Mono (Z.fromSpecStalk (genericPoint Z) ≫ π))
    (triv : pullback (π ≫ Extend.fst k F X) L = 1) :
    let _ := c.over (RatFunc k)
    ¬ GeometricallyReduced (c.Y ↘ Spec (.of (RatFunc k))) := by
  obtain ⟨w, u, eq⟩ := split π ov mono geom h d triv
  have comm (a : k) : g.functionFieldMap.hom (algebraMap k X.functionField a) =
      algebraMap (RatFunc k) S.functionField (algebraMap k (RatFunc k) a) := by
    have e := pull_constant g _ q.w a
    rw [Spec.algebraMap, Spec.preimage_map] at e
    exact e
  obtain ⟨z, hz⟩ := tensor_root g.functionFieldMap.hom comm (Fact.out : p.Prime).pos RatFunc.X eq
  have := charP_of_injective_ringHom (algebraMap k (RatFunc k)).injective p
  exact c.nonreduced hz

end Twist

end Surfaces.Eff
