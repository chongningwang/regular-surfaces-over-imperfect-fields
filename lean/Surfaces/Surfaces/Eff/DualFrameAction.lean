/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FrameScalar

/-! # Linearizing a trivial line by duality with a rank-one representation -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff.LineFrame

universe u

variable {k : Type u} [Field k] {H T Y : Over (Spec (.of k))} [GrpObj H]
  {d : PointAction H Y} {K : InvertibleSheaf Y.left}
  (c : LineFrame K (𝟙 Y.left))

def unitsAt (x : T ⟶ Y) : Γ(T.left, ⊤)ˣ ≃ LineFrame K x.left :=
  Equiv.ofBijective (fun u ↦ scale u (c.atPoint x))
    ⟨fun _ _ h ↦ scale_inj h, fun b ↦ (exists_scale (c.atPoint x) b).exists⟩

def rebase (x y : T ⟶ Y) (v : Γ(T.left, ⊤)ˣ) : LineFrame K y.left ≃ LineFrame K x.left :=
  (unitsAt c y).symm.trans ((Equiv.mulLeft v).trans (unitsAt c x))

theorem rebase_apply (x y : T ⟶ Y) (u v : Γ(T.left, ⊤)ˣ) :
    rebase c x y v (scale u (c.atPoint y)) = scale (v * u) (c.atPoint x) := by
  change rebase c x y v (unitsAt c y u) = _
  rw [rebase, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Transport the inverse of the multiplier on the dual representation. -/
def dualAction (d : PointAction H Y)
    (weight : ∀ {T : Over (Spec (.of k))}, (T ⟶ H) → Γ(T.left, ⊤)ˣ)
    (one : ∀ {T}, weight (1 : T ⟶ H) = 1)
    (mul : ∀ {T} (s t : T ⟶ H), weight (s * t) = weight s * weight t)
    (nat : ∀ {T W} (a : W ⟶ T) (s : T ⟶ H), weight (a ≫ s) = unitMap a.left (weight s)) :
    FrameAction d K where
  pull := fun {_} s x {y} _ ↦ rebase c x y (weight s)⁻¹
  scale := by
    intro T s x y e u b
    obtain ⟨v, rfl, -⟩ := exists_scale (c.atPoint y) b
    rw [← scale_mul, rebase_apply, rebase_apply, ← scale_mul, mul_left_comm]
  one := by
    intro T x b
    obtain ⟨u, rfl, -⟩ := exists_scale (c.atPoint x) b
    rw [rebase_apply, one, inv_one, one_mul]
  mul := by
    intro T s t x b
    obtain ⟨u, rfl, -⟩ := exists_scale (c.atPoint (d.act s (d.act t x))) b
    rw [rebase_apply, rebase_apply, rebase_apply, mul, mul_inv, mul_assoc, mul_left_comm]
  natural := by
    intro T W a s x y e b
    obtain ⟨u, rfl, -⟩ := exists_scale (c.atPoint y) b
    rw [rebase_apply, res_scale, res_scale, atPoint_res c x a rfl, atPoint_res c y a rfl,
      rebase_apply, map_mul, map_inv, nat]

end Surfaces.Eff.LineFrame
