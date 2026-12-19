/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistProjection
public import Surfaces.Eff.DualizingAt

/-! # Duality for the twisted cover in every dimension

Use the adjunction of Red with the zero relative divisor. The trace
construction works in every degree, and in degree two the definition
agrees with the project's surface duality predicate.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical Scheme.Modules MonoidalCategory

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] {n : ℕ}

omit [Y.Over (Spec (.of k))] in
theorem zero_divisor_iso [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [∀ i : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (i : Y))] :
    Nonempty ((0 : SchemeWeilDivisor Y).sheaf ≅ 𝟙_ Y.Modules) := by
  have e := Scheme.CartierDivisor.toLineBundleClass_zero (X := Y)
  obtain ⟨v⟩ := (Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff
    (L := InvertibleSheaf.trivial Y)).mp (e.trans mk_trivial.symm)
  have z := Normal.sheafIsoToWeilDivisor (0 : Scheme.CartierDivisor Y)
  rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_zero] at z
  obtain ⟨u⟩ := mk_eq_one_iff.mp (mk_trivial (X := Y))
  exact ⟨z.symm ≪≫ v ≪≫ u⟩

variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
  {p : ℕ} [Fact p.Prime] [CharP k p] {b : X.functionField} {c : CyclicCover p b}
  [IsNoetherian c.Y]

theorem CyclicCover.Graded.canonical (h : c.Graded) {ω : InvertibleSheaf X}
    (can : DualizingAt k X n ω.obj) :
    let _ := c.over k
    DualizingAt k c.Y n ((InvertibleSheaf.pullback c.f).obj ω).obj := by
  intro _
  let _ := c.f.functionFieldMap.hom.toAlgebra
  let _ : ∀ i : CodimensionOnePoint c.Y, IsDiscreteValuationRing (c.Y.presheaf.stalk (i : c.Y)) :=
    fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  have : c.f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have homeo := IsUniversalHomeomorphism.isHomeomorph c.f
  obtain ⟨tr, bij⟩ := relative_adjunction c.f homeo (Fact.out : p.Prime).pos
    (c.height k) rfl (Graded.duality c h)
  obtain ⟨t, ht⟩ := twisted_adjunction c.f ω tr bij
  obtain ⟨e⟩ := zero_divisor_iso (Y := c.Y)
  rw [InvertibleSheaf.pullback_obj_obj]
  exact (DualizingAt.adjunction c.f homeo can t ht).iso
    ((λ_ _).symm ≪≫ (e.symm ⊗ᵢ Iso.refl _))

end Surfaces.Eff
