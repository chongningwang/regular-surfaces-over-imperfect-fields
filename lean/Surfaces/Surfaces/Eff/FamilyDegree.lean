/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlgebraicEquivalence
public import Surfaces.Eff.Geometric
public import Surfaces.Red.Intersection.Theory
import all Surfaces.Red.Intersection.CartierPairing

/-! # Degree tests vanish on classes algebraically equivalent to zero

An affine map back to the original regular surface gives cohomological
finiteness over the parameter ring. The test scheme can be nonreduced.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass
open CategoryTheory.Limits hiding pullback

namespace Surfaces.Eff.Family

universe u

variable {k K : Type u} [Field k] [Field K] {X P C : Scheme.{u}}
  [X.Over (Spec (.of k))] [C.Over (Spec (.of K))]

variable {π : P ⟶ Spec (.of K)} (i : C ⟶ P) (hi : i ≫ π = C ↘ Spec (.of K))

include hi in
theorem restrict_family {B : Scheme.{u}} (q : B ⟶ Spec (.of K))
    (L : LineBundleClass (Limits.pullback π q)) :
    ∃ M : LineBundleClass (Limits.pullback (C ↘ Spec (.of K)) q),
      ∀ {s : Spec (.of K) ⟶ B} (hs : s ≫ q = 𝟙 _),
        pullback (slice (C ↘ Spec (.of K)) hs) M = pullback i (pullback (slice π hs) L) := by
  let j := pullback.lift (pullback.fst (C ↘ Spec (.of K)) q ≫ i)
    (pullback.snd (C ↘ Spec (.of K)) q)
    (by rw [Category.assoc, hi, pullback.condition])
  refine ⟨pullback j L, fun {s} hs ↦ ?_⟩
  rw [pullback_comp, pullback_comp]
  apply congrArg (fun f ↦ pullback f L)
  apply pullback.hom_ext <;> simp [slice, j, ← Category.assoc i π, hi]

variable [Algebra k K]

include hi in
theorem degree_zero (h : RegularSurface k X) [IsProper (C ↘ Spec (.of K))]
    (a : C ⟶ X) [IsAffineHom a]
    (w : a ≫ X ↘ Spec (.of k) = (C ↘ Spec (.of K)) ≫ Spec.algebraMap k K)
    (cover : ∃ U V : C.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤)
    {D : Additive (LineBundleClass P)} (hd : D ∈ algebraic π) :
    eulerDegree K (pullback i D.toMul) = 0 := by
  rw [eulerDegree_eq_eulerCharBelow_sub, sub_eq_zero, ← pullback_one i]
  apply invariant (π := π) (fun A ↦ eulerCharBelow K (pullback i A) 2) _ hd
  intro R _ _ _ _ L s t hs ht
  let q := Spec.algebraMap K R
  let Y := Limits.pullback (C ↘ Spec (.of K)) q
  let b : Y ⟶ C := pullback.fst _ _
  let _ : Y.Over (Spec (.of R)) := ⟨pullback.snd _ _⟩
  have sq : IsPullback b (Y ↘ Spec (.of R)) (C ↘ Spec (.of K)) q :=
    IsPullback.of_hasPullback _ _
  have : IsProper (Y ↘ Spec (.of R)) := MorphismProperty.of_isPullback sq inferInstance
  have : Flat (Y ↘ Spec (.of R)) := MorphismProperty.of_isPullback sq inferInstance
  have : IsAffineHom b := MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  let _ : Algebra k R := ((algebraMap K R).comp (algebraMap k K)).toAlgebra
  have eq : q ≫ Spec.algebraMap k K = Spec.algebraMap k R := by
    unfold q Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  have comm : (b ≫ a) ≫ X ↘ Spec (.of k) = (Y ↘ Spec (.of R)) ≫ Spec.algebraMap k R := by
    rw [Category.assoc, w, ← Category.assoc, sq.w, Category.assoc, eq]
  obtain ⟨U, V, hu, hv, top⟩ := cover
  obtain ⟨M, hm⟩ := restrict_family i hi q L
  obtain ⟨c, hc⟩ := constant (Y := Y) (R := R)
    ⟨_, _, hu.preimage b, hv.preimage b, by
      rw [← Scheme.Hom.preimage_sup, top, Scheme.Hom.preimage_top]⟩
    (fun N _ n ↦ finite_over_affine h (b ≫ a) comm N n) M
  rw [← hm hs, ← hm ht]
  exact (hc (square _ hs)).trans (hc (square _ ht)).symm

open RegularSurface

/-- Each prime curve gives a degree test on the geometric Picard group.
The pullback of the whole prime curve is used, with all its multiplicities. -/
theorem prime_zero (h : RegularSurface k X) (t : CodimensionOnePoint X)
    (L : LineBundleClass X)
    (hd : Additive.ofMul (pullback (Extend.fst k K X) L) ∈ algebraic (Extend.base k K X)) :
    let _ := curveOver k t
    intersectionNumber k (prime t).subschemeι L = 0 := by
  intro over
  let B := (prime t).subscheme
  let j := (prime t).subschemeι
  have := h.prime_curve t
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace (B ↘ Spec (.of k))
  have : QuasiSeparatedSpace B := quasiSeparatedSpace_of_quasiSeparated (B ↘ Spec (.of k))
  let _ := Extend.over k K B
  let b := Extend.fst k K B
  have sq : IsPullback b (Extend k K B ↘ Spec (.of K)) (B ↘ Spec (.of k))
      (Spec.algebraMap k K) := Extend.square k K B
  have : IsProper (Extend k K B ↘ Spec (.of K)) := MorphismProperty.of_isPullback sq inferInstance
  have : IsAffineHom b := MorphismProperty.of_isPullback sq.flip inferInstance
  have w : (b ≫ j) ≫ X ↘ Spec (.of k) = (Extend k K B ↘ Spec (.of K)) ≫ Spec.algebraMap k K := by
    rw [Category.assoc]
    exact sq.w
  obtain ⟨U, V, hu, hv, top⟩ := two_affines t h
  have s := Extend.square k K X
  let i := s.lift (b ≫ j) _ w
  have z := degree_zero i (s.lift_snd _ _ w) h (b ≫ j) w
    ⟨_, _, hu.preimage b, hv.preimage b, by
      rw [← Scheme.Hom.preimage_sup, top, Scheme.Hom.preimage_top]⟩ hd
  change eulerDegree K (pullback i (pullback (Extend.fst k K X) L)) = 0 at z
  rw [pullback_comp, show i ≫ Extend.fst k K X = b ≫ j from s.lift_fst ..,
    ← pullback_comp, eulerDegree_pullback sq] at z
  rw [intersectionNumber_def]
  exact z

theorem pairing_zero (h : RegularSurface k X) (D : SchemeWeilDivisor X)
    (hd : Additive.ofMul (pullback (Extend.fst k K X) (h.line D)) ∈
      algebraic (Extend.base k K X)) : h.pairing D = 0 := by
  ext t
  change h.pairing D (Finsupp.single t 1) = 0
  rw [h.pairing_comm]
  exact (h.pairing_eq_degree t D).trans (prime_zero h t _ hd)

end Surfaces.Eff.Family
