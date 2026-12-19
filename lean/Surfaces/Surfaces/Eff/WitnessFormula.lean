/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MovingBoundary
public import Surfaces.Eff.BoundaryResolution
public import Surfaces.Red.Models.Bounds.NumericalFiniteness

/-! # The canonical divisor formula on a finite witness

The correction cannot vanish. In the reduced case it would make the
base change normal. In the other case even its moving part is nonzero.
The determinant data are retained in addition to the canonical equality.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits Surfaces.Red.Canonical Scheme.CartierDivisor
open scoped TensorProduct

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ}

structure Witness (h : RegularSurface k X) (p : ℕ) (K : Type u) [Field K] [Algebra k K] :
    Prop where
  finite : FiniteDimensional k K
  height : Frobenius.HeightOne p (algebraMap k K)
  reduced : GeometricallyReduced (X ↘ Spec (.of k)) →
    ¬ IsNormalScheme (pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K))
  nonreduced : let _ := h.integral
               ¬ GeometricallyReduced (X ↘ Spec (.of k)) →
                 ¬ _root_.IsReduced (K ⊗[k] X.functionField)

/-- A rational p-basis regular along the primes, with the indicated
determinant valuation at each one. -/
@[expose] def Ramification [IsIntegral X] [IsIntegral Y] [IsNoetherian Y]
    (p : ℕ) (f : Y ⟶ X) [IsDominant f] (C : SchemeWeilDivisor Y) : Prop :=
  let _ := f.functionFieldMap.hom.toAlgebra
  ∃ (n : ℕ) (x : Fin n → Y.functionField), DeterminantDivisor X.functionField p x C

variable [ExpChar k p] {h : RegularSurface k X} (w : Witness h p K)
  (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k)))

include w in
theorem Witness.formula {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (hp : 1 < p) :
    let _ := h.integral
    let _ := N.integral
    let _ := N.normal
    let _ := N.proper
    let _ : N.Y.Over (Spec (.of K)) :=
      ⟨N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K)⟩
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
    let _ := (Frobenius.extension_height h w.height N).1
    ∃ C, BoundaryFormula K p (LineBundleClass.pullback f (LineBundleClass.mk ω)) C ∧
      Ramification p f C ∧
      (¬ GeometricallyReduced (X ↘ Spec (.of k)) → MovingBoundary C) := by
  intro ix iy norm pr over no f dom
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := exact_constants h.constants
  have := N.finite
  have := N.surjective h
  have := w.finite
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsProper (N.Y ↘ Spec (.of K)) := pr
  have height : ∀ z, Frobenius.HeightOne p (f.stalkMap z).hom :=
    (Frobenius.extension_height h w.height N).2
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := ((algebraMap K N.Y.functionField).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K N.Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have := base_tower N.π rfl dom
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  obtain ⟨fin, ht⟩ := height_at f (by omega) (genericPoint N.Y) height
  have := inseparable ht
  obtain ⟨n, dim⟩ := IsPurelyInseparable.finrank_eq_pow X.functionField N.Y.functionField p
  have bases := local_bases f hp height dim
  have := expChar_of_injective_algebraMap (algebraMap X.functionField N.Y.functionField).injective p
  obtain ⟨D, dual⟩ := exists_duality f hp height
  have gen := compositum N.π rfl (generic_mono N)
  obtain ⟨C, u, x, pos, eq, cx, det, mov⟩ := determinant_correction (k := k)
    hp ht dim bases gen dual
  have moves := fun bad ↦ mov (w.nonreduced bad)
  have ne : C ≠ 0 := by
    intro zero
    by_cases red : GeometricallyReduced (X ↘ Spec (.of k))
    · have := pullback_of_geometrically red.geometrically_isReduced K (Spec.algebraMap k K)
      apply w.reduced red
      exact normal_of_generated f rfl height hp ht N.π _ rfl (pullback.snd _ _) rfl
        cx det.generate (top_ne hp ht dim det.generate)
        (fun t ↦ det.generates hp ht bases dual t (by rw [zero]; rfl))
    · exact (moves red).ne zero
  refine ⟨C, ?_, ⟨n, x, det⟩, moves⟩
  obtain ⟨P, rep⟩ := toLineBundleClass_surjective
    (LineBundleClass.pullback f (LineBundleClass.mk ω))
  let Q := Scheme.principalCartierDivisor N.Y u.toMul + P
  let _ : N.Y.Over (Spec (.of k)) := ⟨f ≫ (X ↘ Spec (.of k))⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have comm : (N.Y ↘ Spec (.of K)) ≫ Spec.algebraMap k K = N.Y ↘ Spec (.of k) := by
    change (N.π ≫ pullback.snd _ _) ≫ _ = f ≫ _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  refine ⟨pos, ne, D + P.toWeilDivisor, Q,
    (canonical_divisor f (by omega : 0 < p) height can D P rep dual).over comm, ?_, ?_⟩
  · rw [← toWeilDivisorHom_apply, show Q = _ from rfl, map_add,
      toWeilDivisorHom_apply, toWeilDivisorHom_apply, toWeilDivisor_principalCartierDivisor,
      ← eq, add_right_comm]
  rw [show Q = _ from rfl, toLineBundleClass_add, toLineBundleClass_principalCartierDivisor,
    one_mul, rep]

end Surfaces.Eff
