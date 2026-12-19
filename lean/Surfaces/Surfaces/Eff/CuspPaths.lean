/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CuspParametrization

/-! # Polynomial paths in the finite chart of a cusp
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial

noncomputable section

namespace Binary

variable {k : Type u} [Field k]

variable {p : ℕ} [CharP k p] (b : k)

theorem cusp_paths (hp : p = 2 ∨ p = 3) : PolynomialPaths k ((cusp b).Chart 0) := by
  intro F _ _ _ a d
  have := charP_of_injective_algebraMap (algebraMap k F).injective p
  let D := cusp b
  obtain ⟨s, t, st, hs, ht⟩ := cusp_point hp (algebraMap k F b)
  have parametrized (g : D.Chart 0 →ₐ[k] F) :
      ∃ r : F, s + r ^ 2 = g (D.x 0) ∧ t + r ^ 3 = g (D.y 0) := by
    have rel := D.relation 0 g
    rw [D.zero, show D.a = 1 from rfl, map_one, one_mul] at rel
    exact cusp_parameter st hs ht rel
  obtain ⟨u, ux, uy⟩ := parametrized a
  obtain ⟨v, vx, vy⟩ := parametrized d
  let w := C u + X * C (v - u)
  let x := C s + w ^ 2
  let y := C t + w ^ 3
  have rel : y ^ D.r = aeval x (D.branch 0) := by
    rw [D.zero, show D.a = 1 from rfl, map_one, one_mul,
      IsScalarTower.algebraMap_apply k F F[X], algebraMap_eq]
    change (C t + w ^ 3) ^ 2 = (C s + w ^ 2) ^ 3 + C (algebraMap k F b)
    rw [ht.poly, hs.poly, ← map_pow, st, map_add, map_pow]
    ring
  let h := D.point 0 x y rel
  have endpoint (g : D.Chart 0 →ₐ[k] F) (z : F)
      (hx : s + eval z w ^ 2 = g (D.x 0)) (hy : t + eval z w ^ 3 = g (D.y 0)) :
      ∀ r, eval z (h r) = g r := by
    suffices eq : ((aeval z).restrictScalars k).comp h = g from DFunLike.congr_fun eq
    apply D.point_ext 0
    · change eval z (D.point 0 x y rel (D.x 0)) = _
      rw [point_x]
      simpa [x] using hx
    · change eval z (D.point 0 x y rel (D.y 0)) = _
      rw [point_y]
      simpa [y] using hy
  have start := endpoint a 0 (by simpa [w] using ux) (by simpa [w] using uy)
  have finish := endpoint d 1 (by simpa [w] using vx) (by simpa [w] using vy)
  exact ⟨h, fun r ↦ ⟨start r, finish r⟩⟩

theorem cusp_geom_point (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] :
    Nonempty ((cusp b).Chart 0 →ₐ[k] F) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k F b) (by decide : 0 < 2)
  exact ⟨(cusp b).point 0 0 t (by simpa [cusp] using ht)⟩

end Binary

end

end Surfaces.Eff
