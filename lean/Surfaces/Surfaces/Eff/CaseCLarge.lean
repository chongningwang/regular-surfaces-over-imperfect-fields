/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LargeNormalization
public import Surfaces.Eff.TwistedCover
public import Surfaces.Eff.Separable

/-! # Case C from characteristic seven on

Apply geometric integrality once to the original surface and once to
the regular twisted cover. The canonical line on the cover has trivial
p-th power. This avoids a numerical pullback claim for a transcendental
extension. Neither the argument nor the conclusion needs an Albanese
hypothesis.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Twist

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p] {ω : InvertibleSheaf X} {L : LineBundleClass X}

theorem Twist.surface_integral (hp : 7 ≤ p) (geom : SurfaceGeometryIn.{u} p)
    (change : CanonicalBaseChange k (RatFunc k))
    (sep : CanonicalBaseChange (RatFunc k) (SeparableClosure (RatFunc k)))
    (h : RegularSurface k X) (can : IsCanonical k X ω) (pow : mk ω ^ p = 1)
    (ord : orderOf L = p) :
    let _ := h.integral
    let _ := Extend.over k (RatFunc k) X
    let g := Extend.fst k (RatFunc k) X
    let _ := (surface (Extend.square k (RatFunc k) X) h).integral
    ∀ [IsDominant g] {d : Datum p L} (c : CyclicCover p (coefficient k d g)),
      let _ := c.over (RatFunc k)
      GeometricallyIntegral (c.Y ↘ Spec (.of (RatFunc k))) := by
  intro _ _ g _ _ d c _
  let K := RatFunc k
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have q := Extend.square k K X
  have s := surface q h
  have v := regular_variety h
  have t := Twist.projective q c v ord
  have := t.proper
  have dim : topologicalKrullDim c.Y = 2 :=
    (IsUniversalHomeomorphism.isHomeomorph c.f).topologicalKrullDim_eq.trans s.dimension
  have r : RegularSurface K c.Y :=
    ⟨t.integral, dim, t.regular.isRegularLocalRing_stalk, t.proper, t.ample, t.constants⟩
  let η := (InvertibleSheaf.pullback g).obj ω
  let Ω := (InvertibleSheaf.pullback c.f).obj η
  have dual : IsCanonical K c.Y Ω :=
    Twist.canonical q c v (n := 2) (ω := η) (change h ω can)
  apply large_integral hp geom sep r dual
  apply torsion_numTrivial (n := p) (by omega)
  change mk ((InvertibleSheaf.pullback c.f).obj ((InvertibleSheaf.pullback g).obj ω)) ^ p = 1
  rw [← pullback_mk, ← pullback_mk, ← pullback_pow, ← pullback_pow, pow,
    pullback_one, pullback_one]

/-- Every numerically trivial line is trivial in large characteristic
on a geometrically nonnormal surface with numerically trivial canonical class. -/
theorem caseC_large (hp : 7 ≤ p) (geom : SurfaceGeometryIn.{u} p) (test : RootNormality k p)
    (change : ∀ (F K : Type u) [Field F] [Field K] [CharP F p] [Algebra F K],
      CanonicalBaseChange F K)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (line : NumTrivial k X L) : L = 1 := by
  by_contra ne
  have := h.integral
  have pos := (Fact.out : p.Prime).one_lt
  have int := large_integral hp geom (change _ _) h can num
  have pow := caseC_large_power (by omega) test geom h can num nn line
  have ord := orderOf_eq_prime pow ne
  obtain ⟨F, field, alg, w⟩ := exists_witness test pos h nn
  have := w.finite
  let N := h.normalizedChange F (Spec.algebraMap k F)
  have := N.integral
  have := N.normal
  let _ : N.Y.Over (Spec (.of F)) := ⟨N.π ≫ Extend.base k F X⟩
  have : IsProper (N.Y ↘ Spec (.of F)) := N.proper
  have := (Frobenius.extension_height h w.height N).1
  have triv := large_normalized (by omega) geom h can num int line w N
  let K := RatFunc k
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  let _ := Extend.over k K X
  have q := Extend.square k K X
  have : Surjective (Extend.fst k K X) := MorphismProperty.of_isPullback q.flip inferInstance
  have := (surface q h).integral
  obtain ⟨d⟩ := datum pow
  obtain ⟨c⟩ := exists_cover (regular_variety h) d ne q
  let _ := c.over K
  have bad := Twist.nonreduced q c (regular_variety h) int N.π rfl (Canonical.generic_mono N) triv
  have powK := caseC_large_power (by omega) test geom h can num nn num
  have : GeometricallyIntegral (c.Y ↘ Spec (.of K)) :=
    surface_integral hp geom (change _ _) (change _ _) h can powK ord c
  exact bad inferInstance

end Surfaces.Eff
