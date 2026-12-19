/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DominantPullback

/-! # Local normal forms of a degree-p generator
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical Scheme.CartierDivisor
open scoped TensorProduct

variable {p : ℕ}

theorem top_affine {E L : Type*} [Field E] [Field L] [Algebra E L] (p : ℕ)
    (b u : E) (v : L) :
    top E p (fun _ : Fin 1 ↦ algebraMap E L u * v + algebraMap E L b) =
      algebraMap E L u ^ (p - 1) • top E p (fun _ : Fin 1 ↦ v) := by
  have b' : (1 : L) ⊗ₜ[E] algebraMap E L b = algebraMap E L b ⊗ₜ[E] (1 : L) := by
    simpa [Algebra.smul_def] using (TensorProduct.smul_tmul b (1 : L) (1 : L)).symm
  have u' : (1 : L) ⊗ₜ[E] (algebraMap E L u * v) =
      algebraMap E L u ⊗ₜ[E] v := by
    simpa [Algebra.smul_def] using (TensorProduct.smul_tmul u (1 : L) v).symm
  simp only [top, volume, Fin.prod_univ_one, Function.comp_apply, ← smul_pow, diff,
    TensorProduct.tmul_add, TensorProduct.add_tmul, b', add_sub_add_right_eq_sub,
    smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, u']

theorem adjoin_affine {E L : Type*} [Field E] [Field L] [Algebra E L]
    {z v : L} {b u : E} (eq : z = algebraMap E L u * v + algebraMap E L b)
    (gen : Algebra.adjoin E ({z} : Set L) = ⊤) :
    Algebra.adjoin E (Set.range (fun _ : Fin 1 ↦ v)) = ⊤ := by
  rw [Set.range_const, eq_top_iff, ← gen, Algebra.adjoin_le_iff]
  let S := Algebra.adjoin E ({v} : Set L)
  rw [Set.singleton_subset_iff, eq]
  exact S.add_mem (S.mul_mem (S.algebraMap_mem _) (Algebra.subset_adjoin (Set.mem_singleton _)))
    (S.algebraMap_mem _)

variable {X : Scheme.{u}} [IsIntegral X]

theorem local_power [IsNoetherian X] [IsNormalScheme X]
    {t : CodimensionOnePoint X} {v : X.functionField}
    (hp : 0 < p) (pow : v ^ p ∈ localRing t) : v ∈ localRing t := by
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  have lo := regular_order t pow
  rw [Scheme.ord_pow] at lo
  exact Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
    (nonneg_of_mul_nonneg_right lo (by exact_mod_cast hp))

theorem local_equation_ord [IsNoetherian X] (Q : Scheme.CartierDivisor X)
    (i : CodimensionOnePoint X) {u : X.functionFieldˣ}
    (hu : Q.IsLocalEquationAt (i : X) u) :
    Q.toWeilDivisor i = Scheme.ord (u : X.functionField) (i : X) := by
  obtain ⟨U, mem, eq⟩ := isLocalEquationAt_iff.mp hu
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  exact coeff_toWeilDivisor_eq_ord Q i mem u eq

variable [IsLocallyNoetherian X] {k : Type u} [Field k] [X.Over (Spec (.of k))]
  {H : SchemeWeilDivisor X}
  [Fact p.Prime] [CharP k p] (c : AlphaCover k p H)

namespace AlphaCover

@[expose] noncomputable def root : c.b.Y.functionField :=
  let _ := c.b.f.functionFieldMap.hom.toAlgebra
  c.basis.gen

theorem local_form [IsNormalScheme X] (t : CodimensionOnePoint c.b.Y)
    (i : CodimensionOnePoint X) (hi : c.b.f (t : c.b.Y) = (i : X))
    {u : X.functionFieldˣ} (hu : H i = Scheme.ord (u : X.functionField) (i : X))
    (b : X.functionField) (hb : (p : ℤ) * H i ≤ Scheme.ord (c.a - b ^ p) (i : X)) :
    ∃ v ∈ localRing t, c.root = c.b.f.functionFieldMap.hom u * v +
      c.b.f.functionFieldMap.hom b := by
  have := charP_of_injective_ringHom (algebraMap k X.functionField).injective p
  let f := c.b.f.functionFieldMap.hom
  have := charP_of_injective_ringHom f.injective p
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  have hp := (Fact.out : p.Prime).pos
  let a := (c.a - b ^ p) / (u : X.functionField) ^ p
  have ha : a ∈ localRing i := by
    apply Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
    rw [show a = _ from rfl, Scheme.ord_div _ (sub_ne_zero.mpr (c.cls.nonpower b))
      (pow_ne_zero _ u.ne_zero), Scheme.ord_pow, ← hu]
    exact sub_nonneg.mpr hb
  let v := (c.root - f b) / f u
  have nz := (map_ne_zero_iff f f.injective).mpr u.ne_zero
  refine ⟨v, local_power hp ?_, by
    change c.root = f u * ((c.root - f b) / f u) + f b
    rw [mul_div_cancel₀ _ nz, sub_add_cancel]⟩
  have eq : f c.a = c.root ^ p := c.eq
  have hv : v ^ p = f a := by
    unfold v a
    rw [div_pow, sub_pow_char, ← eq, map_div₀, map_pow, map_sub, map_pow]
  rw [hv]
  let _ := f.toAlgebra
  apply (preimage_stalk c.b.f rfl hp c.b.height (t : c.b.Y) a).mpr
  rw [hi]
  exact ha

end AlphaCover

end Surfaces.Eff
