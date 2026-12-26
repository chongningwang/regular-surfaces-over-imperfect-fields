/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Cartier
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Germ
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-! # Comparing divisor sheaves on a common open

An isomorphism on an open acts on sections over all smaller opens.
For a Weil divisor, the least order of a nonzero local section at a prime
is the negative of its coefficient, even when the divisor is not Cartier.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open SchemeWeilDivisor Surfaces.Red.Canonical

namespace Surfaces.Eff.OpenComparison

universe u

variable {Y : Scheme.{u}} {M N : Y.Modules} {U : Y.Opens}

private theorem unit_bijective (M : Y.Modules) {V : Y.Opens} (h : V ≤ U) :
    Function.Bijective (((restrictAdjunction U.ι).unit.app M).app V) := by
  have := isIso_restrictAdjunction_unit_app_app U.ι M (V := V) (by simpa using h)
  exact ConcreteCategory.bijective_of_isIso _

structure Comparison (M N : Y.Modules) (U : Y.Opens) where
  app : ∀ (V : Y.Opens), V ≤ U → (Γ(M, V) → Γ(N, V))
  bij : ∀ V h, Function.Bijective (app V h)
  smul : ∀ V h (r : Γ(Y, V)) (s : Γ(M, V)), app V h (r • s) = r • app V h s
  res : ∀ V h W (i : W ⟶ V) (s : Γ(M, V)),
    app W ((leOfHom i).trans h) (M.presheaf.map i.op s) = N.presheaf.map i.op (app V h s)

private theorem of_common {P : Y.Modules} (b : M ⟶ P) (c : N ⟶ P)
    (hb : ∀ V : Y.Opens, V ≤ U → Function.Bijective (b.app V))
    (hc : ∀ V : Y.Opens, V ≤ U → Function.Bijective (c.app V)) :
    Nonempty (Comparison M N U) := by
  let a (V : Y.Opens) (h : V ≤ U) (s : Γ(M, V)) :=
    (Equiv.ofBijective (c.app V) (hc V h)).symm (b.app V s)
  have eq (V : Y.Opens) (h : V ≤ U) (s : Γ(M, V)) : c.app V (a V h s) = b.app V s :=
    (Equiv.ofBijective (c.app V) (hc V h)).apply_symm_apply _
  refine ⟨a, fun V h ↦ (Equiv.ofBijective (c.app V) (hc V h)).symm.bijective.comp
    (hb V h), ?_, ?_⟩
  · intro V h r s
    apply (hc V h).1
    rw [eq V h, Hom.app_smul, Hom.app_smul, eq V h]
  intro V h W i s
  apply (hc W ((leOfHom i).trans h)).1
  rw [eq W ((leOfHom i).trans h), natural, natural, eq V h]

/-- Restrict a single sheaf isomorphism compatibly to every subopen. -/
theorem sections (e : M.restrict U.ι ≅ N.restrict U.ι) :
    Nonempty (Comparison M N U) := by
  let g : (restrictFunctor U.ι).obj M ≅ (restrictFunctor U.ι).obj N := e
  let b := (pushforward U.ι).mapIso g
  refine of_common ((restrictAdjunction U.ι).unit.app M ≫ b.hom)
    ((restrictAdjunction U.ι).unit.app N) ?_ (fun _ h ↦ unit_bijective N h)
  intro V h
  rw [Hom.comp_app]
  exact (ConcreteCategory.bijective_of_isIso (b.hom.app V)).comp (unit_bijective M h)

variable [IsIntegral Y] [IsNoetherian Y]
  [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]

theorem sharp (D : SchemeWeilDivisor Y) (j : CodimensionOnePoint Y) (hj : (j : Y) ∈ U) :
    ∃ (V : Y.Opens) (_ : V ≤ U) (m : (j : Y) ∈ V) (s : Γ(D.sheaf, V)),
      let _ : Nonempty V := ⟨⟨_, m⟩⟩
      value D.sheafι V s ≠ 0 ∧ Y.ord (value D.sheafι V s) (j : Y) = -D j := by
  have : Nonempty U := ⟨⟨_, hj⟩⟩
  obtain ⟨g, hg⟩ := exists_orderAt_eq j (-D j)
  let z : Y.functionField := g.toMul
  let t := (Scheme.rationalFunctionsEquiv U).symm z
  have ht : Scheme.rationalFunctionsEquiv U t = z := LinearEquiv.apply_symm_apply _ _
  have ord : Y.ord z (j : Y) = -D j := by rw [orderAt_apply] at hg; exact hg
  obtain ⟨V, i, m, mem⟩ := (exists_map_mem_sections_iff_codimensionOne D j hj t).mpr
    (.inr (by rw [ht, ord]; exact le_rfl))
  have : Nonempty V := ⟨⟨_, m⟩⟩
  let w := (Scheme.rationalFunctions Y).presheaf.map i.op t
  have eq : value D.sheafι V (sectionMk w mem) = z := by
    change Scheme.rationalFunctionsEquiv V (D.sheafι.app V _) = _
    rw [sheafι_app_sectionMk, Scheme.rationalFunctionsEquiv_map, ht]
  refine ⟨V, leOfHom i, m, sectionMk w mem, ?_⟩
  dsimp only
  rw [eq]
  exact ⟨g.toMul.ne_zero, ord⟩

end Surfaces.Eff.OpenComparison
