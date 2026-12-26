/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FrameTensorMap
public import Surfaces.Eff.FrameDescent

/-! # Tensor powers of local generators -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme MonoidalCategory

noncomputable section

variable {X Y T : Scheme.{u}} {L : InvertibleSheaf X} {q : Y ⟶ X} {t : T ⟶ X}

/-- A representative of the tensor power, retaining the underlying sheaf. -/
@[expose] def tensorPower (L : InvertibleSheaf X) : ℕ → InvertibleSheaf X
  | 0 => InvertibleSheaf.trivial X
  | n + 1 => (tensorPower L n).tensorProduct L

theorem mk_tensorPower (L : InvertibleSheaf X) (n : ℕ) :
    mk (tensorPower L n) = mk L ^ n := by
  induction n with
  | zero => rw [tensorPower, mk_trivial, pow_zero]
  | succ n ih => rw [tensorPower, mk_tensorProduct, ih, pow_succ]

namespace LineFrame

@[expose] def pow (e : LineFrame L q) : (n : ℕ) → LineFrame (tensorPower L n) q
  | 0 => ((nonempty_iff _).mpr (mk_trivial (X := X))).some.res q (Category.comp_id _)
  | n + 1 => (e.pow n).tensor e

theorem pow_scale (u : Γ(Y, ⊤)ˣ) (e : LineFrame L q) (n : ℕ) :
    (scale u e).pow n = scale (u ^ n) (e.pow n) := by
  induction n with
  | zero => rw [pow_zero, scale_one]; rfl
  | succ n ih =>
    rw [pow, ih, tensor_scale, pow_succ, pow]
    rfl

theorem res_pow (e : LineFrame L q) (n : ℕ) (s : T ⟶ Y) (w : s ≫ q = t) :
    (e.pow n).res s w = (e.res s w).pow n := by
  induction n with
  | zero =>
    subst t
    exact res_res ((nonempty_iff _).mpr (mk_trivial (X := X))).some q (Category.comp_id _) s rfl
  | succ n ih =>
    refine (res_tensor (e.pow n) e s w).trans ?_
    rw [ih]
    rfl

end LineFrame

end

end Surfaces.Eff
