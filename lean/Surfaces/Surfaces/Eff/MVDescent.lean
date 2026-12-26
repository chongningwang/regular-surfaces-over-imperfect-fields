/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVClasses

/-! # Descent of biadditive maps along two surjections -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


section

variable {G H V W T : Type u} [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
  (f : G →+ V) (g : H →+ W) (hf : Function.Surjective f) (hg : Function.Surjective g)
  (B : G →+ H →+ T)
  (l : ∀ x, f x = 0 → ∀ y, B x y = 0)
  (r : ∀ y, g y = 0 → ∀ x, B x y = 0)

def descent : V →+ W →+ T := by
  let b : V →+ H →+ T := f.liftOfSurjective hf ⟨B, fun x hx ↦ AddMonoidHom.ext (l x hx)⟩
  have eq (x : G) : b (f x) = B x := by
    unfold b
    rw [AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
  refine (g.liftOfSurjective hg ⟨b.flip, ?_⟩).flip
  intro y hy
  apply AddMonoidHom.ext
  intro v
  obtain ⟨x, rfl⟩ := hf v
  change b (f x) y = 0
  rw [eq, r y hy]

theorem descent_apply (x : G) (y : H) :
    descent f g hf hg B l r (f x) (g y) = B x y := by
  simp only [descent, AddMonoidHom.flip_apply, AddMonoidHom.liftOfSurjective,
    AddMonoidHom.liftOfRightInverse_comp_apply]

end

end Surfaces.Eff.ProductTrace
