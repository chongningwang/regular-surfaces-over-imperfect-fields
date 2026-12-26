/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoubleExact

/-! # Descent through the double boundary by vanishing on the four sides -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


namespace PairCover

variable {X : Scheme.{u}} (M : X.Modules) (C D : PairCover X)

theorem twice_onto (u : Subsingleton (cohomologyOn M 2 C.U))
    (v : Subsingleton (cohomologyOn M 2 C.V))
    (a : Function.Surjective (D.inside M C.both)) :
    Function.Surjective (C.twice M D) :=
  (C.finish_bijective M 2).surjective.comp
    (((AddCommGrpCat.epi_iff_surjective _).mp (epi_mayerVietorisδ M C.U C.V 1 u v)).comp a)

/-- Subtract lifts of the outer coboundary before using exactness on the inner row. -/
theorem twice_kernel {T : Type u} [AddCommGroup T] (F : Γ(M, D.cell C.both) →+ T)
    (u : Function.Surjective (D.inside M C.U)) (v : Function.Surjective (D.inside M C.V))
    (left : ∀ (W : X.Opens) (i : C.both ≤ W), W = C.U ∨ W = C.V →
      ∀ x : Γ(M, D.cell W), F (restrict M (inf_le_inf (inf_le_inf_right D.U i)
        (inf_le_inf_right D.V i)) x) = 0)
    (right : ∀ (W : X.Opens) (i : D.cell C.both ≤ C.both ⊓ W), W = D.U ∨ W = D.V →
      ∀ x : Γ(M, C.both ⊓ W), F (restrict M i x) = 0)
    (s : Γ(M, D.cell C.both)) (h : C.twice M D s = 0) : F s = 0 := by
  obtain ⟨x, y, eq⟩ := C.outer_kernel M (D.inside M C.both s) h
  obtain ⟨a, rfl⟩ := u x
  obtain ⟨b, rfl⟩ := v y
  let i : C.both ≤ C.U := inf_le_left
  let j : C.both ≤ C.V := inf_le_right
  let r := restrict M (inf_le_inf (inf_le_inf_right D.U i) (inf_le_inf_right D.V i)) a
  let t := restrict M (inf_le_inf (inf_le_inf_right D.U j) (inf_le_inf_right D.V j)) b
  have z : D.inside M C.both (s - (r - t)) = 0 := by
    unfold r t
    rw [map_sub, map_sub, D.inside_res M i a, D.inside_res M j b, eq, sub_self]
  obtain ⟨l, m, e⟩ := D.inside_kernel M _ z
  have hz := congrArg F e
  have fr : F r = 0 := left _ i (.inl rfl) a
  have ft : F t = 0 := left _ j (.inr rfl) b
  rw [map_sub, map_sub, fr, ft, map_sub, right _ _ (.inl rfl), right _ _ (.inr rfl),
    sub_zero, sub_zero] at hz
  exact hz

end PairCover
end Surfaces.Eff.ProductTrace
