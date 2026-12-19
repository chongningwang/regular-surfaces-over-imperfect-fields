/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CommonCover

/-! # Descending through both covers with one power of the characteristic
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {p : ℕ} [Fact p.Prime]

theorem height_adjoin {E K L : Type*} [Field E] [Field K] [Field L] [Algebra K L] [CharP L p]
    {t : L} (gen : Algebra.adjoin K ({t} : Set L) = ⊤) (f : E →+* L)
    (basis : ∀ z : K, ∃ a, f a = (algebraMap K L z) ^ p)
    (root : ∃ a, f a = t ^ p) : Frobenius.HeightOne p f := by
  intro z
  have mem : z ∈ Algebra.adjoin K ({t} : Set L) := by rw [gen]; trivial
  induction mem using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact root
  | algebraMap r => exact basis r
  | add x y _ _ a b =>
    obtain ⟨s, hs⟩ := a
    obtain ⟨u, hu⟩ := b
    exact ⟨s + u, by rw [add_pow_char, map_add, hs, hu]⟩
  | mul x y _ _ a b =>
    obtain ⟨s, hs⟩ := a
    obtain ⟨u, hu⟩ := b
    exact ⟨s * u, by rw [mul_pow, map_mul, hs, hu]⟩

variable {F : Type u} [Field F] [CharP F p] {S Z X : Scheme.{u}} [IsIntegral S]
  [IsIntegral Z] [S.Over (Spec (.of F))] [Z.Over (Spec (.of F))] [IsLocallyNoetherian Z]
  [IsIntegral X] {H : SchemeWeilDivisor Z}

theorem AlphaCover.composite_height (c : AlphaCover F p H) (q : S ⟶ X) [IsDominant q]
    (ht : Frobenius.HeightOne p q.functionFieldMap.hom) (g : S ⟶ Z) [IsModification g]
    (base : ∃ a, q.functionFieldMap.hom a = g.functionFieldMap.hom c.a)
    (b : HeightCover F S p) (e : b.Y.functionField ≃+* c.b.Y.functionField)
    (comm : ∀ x, e (b.f.functionFieldMap.hom (g.functionFieldMap.hom x)) =
      c.b.f.functionFieldMap.hom x) :
    Frobenius.HeightOne p (b.f ≫ q).functionFieldMap.hom := by
  have := charP_of_injective_ringHom (algebraMap F Z.functionField).injective p
  have := charP_of_injective_ringHom c.b.f.functionFieldMap.hom.injective p
  let _ := c.b.f.functionFieldMap.hom.toAlgebra
  let v := e.toRingHom.comp (b.f ≫ q).functionFieldMap.hom
  have eq (x) : v x = e (b.f.functionFieldMap.hom (q.functionFieldMap.hom x)) := by
    unfold v
    rw [Scheme.Hom.functionFieldMap_comp]
    rfl
  have all : Frobenius.HeightOne p v := by
    apply height_adjoin c.basis.adjoin_gen_eq_top
    · intro z
      obtain ⟨a, ha⟩ := ht (g.functionFieldMap.hom z)
      refine ⟨a, ?_⟩
      rw [eq, ha, map_pow, map_pow, comm]
      rfl
    obtain ⟨a, ha⟩ := base
    refine ⟨a, ?_⟩
    rw [eq, ha, comm]
    exact c.eq
  intro x
  obtain ⟨r, hr⟩ := all (e x)
  exact ⟨r, e.injective (hr.trans (map_pow e x p).symm)⟩

theorem AlphaCover.descend [IsNormalScheme X] (c : AlphaCover F p H)
    (s : RegularSurface F S) (q : S ⟶ X) [IsDominant q] [UniversallyClosed q]
    (ht : Frobenius.HeightOne p q.functionFieldMap.hom) (g : S ⟶ Z) [IsModification g]
    (base : ∃ a, q.functionFieldMap.hom a = g.functionFieldMap.hom c.a)
    {L : LineBundleClass X} {M : LineBundleClass Z}
    (line : pullback q L = pullback g M) (triv : pullback c.b.f M = 1) : L ^ p = 1 := by
  let _ := c.b.f.functionFieldMap.hom.toAlgebra
  obtain ⟨b, d, e, lift, comm⟩ := common_cover s g c.b.f c.basis.finite c.b.generic
  apply height_descent (b.f ≫ q) (c.composite_height q ht g base b e comm)
  rw [← pullback_comp, line, pullback_comp, lift, ← pullback_comp, triv, pullback_one]

end Surfaces.Eff
