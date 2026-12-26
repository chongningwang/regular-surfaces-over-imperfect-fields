/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.ReadRational

/-! # The four-chart grid downstairs -/

open Red61 Red61.Fields Red61.Charts Red61.Contraction Red61.AffineGluing
open Red61.LocalCoordinates Eff SurfaceLib.LineBundle
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.OrderFive.Weight

noncomputable section
set_option backward.isDefEq.respectTransparency false


open Residue ProductTrace

local instance (i : Fin 4) : IsOpenImmersion (yAtlas.chartInclusion i) :=
  yAtlas.chartInclusion_open i

abbrev chart (i : Fin 4) := (yAtlas.chartInclusion i).opensRange

theorem pre_chart (i : Fin 4) : rho ⁻¹ᵁ chart i = Residue.U i := by
  apply le_antisymm
  · rintro x ⟨q, eq⟩
    obtain ⟨p, rfl⟩ := above i q
    exact ⟨p, rho_homeomorph.injective ((point_eq i p).trans eq)⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, (point_eq i p).symm⟩

theorem reflect {V W : Y.Opens} (h : rho ⁻¹ᵁ V = rho ⁻¹ᵁ W) : V = W := by
  ext y
  obtain ⟨x, rfl⟩ := rho_homeomorph.surjective y
  change x ∈ rho ⁻¹ᵁ V ↔ x ∈ rho ⁻¹ᵁ W
  rw [h]

def down (a b c d : Fin 4) (h : (Residue.U a ⊔ Residue.U b) ⊔
    (Residue.U c ⊔ Residue.U d) = ⊤) : PairCover Y where
  U := chart a ⊔ chart b
  V := chart c ⊔ chart d
  cover := by
    apply reflect
    simp only [Scheme.Hom.preimage_sup, pre_chart, Scheme.Hom.preimage_top]
    exact h

def row := down 0 1 2 3 rows.cover
def col := down 0 3 1 2 cols.cover

theorem c0 : row.U ⊓ col.U = chart 0 := by
  apply reflect
  simp only [row, col, down, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_sup, pre_chart]
  exact cell0

theorem c1 : row.U ⊓ col.V = chart 1 := by
  apply reflect
  simp only [row, col, down, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_sup, pre_chart]
  exact cell1

theorem c2 : row.V ⊓ col.V = chart 2 := by
  apply reflect
  simp only [row, col, down, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_sup, pre_chart]
  exact cell2

theorem c3 : row.V ⊓ col.U = chart 3 := by
  apply reflect
  simp only [row, col, down, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_sup, pre_chart]
  exact cell3

abbrev torus := col.cell row.both

theorem pre_torus : rho ⁻¹ᵁ torus = center := by
  simp only [torus, PairCover.cell, PairCover.both, row, col, down, Scheme.Hom.preimage_inf,
    Scheme.Hom.preimage_sup, pre_chart]
  rfl

instance : Nonempty torus := by
  obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty center)
  exact ⟨⟨rho x, show x ∈ rho ⁻¹ᵁ torus by rwa [pre_torus]⟩⟩

theorem aff (i : Fin 4) : IsAffineOpen (chart i) :=
  isAffineOpen_opensRange (yAtlas.chartInclusion i)

end
end Surfaces.Eff.OrderFive.Weight
