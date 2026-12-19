/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DerivativeOrder

/-! # Local presentations after pulling back a root equation

The center of a prime can have codimension two. An order bound on a
neighborhood gives a regular function in the whole local ring at the
center by normality.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Surfaces.Red.Canonical Scheme.CartierDivisor

variable {X S : Scheme.{u}} [IsIntegral X] [IsNoetherian X] {p : ℕ}
  {H : SchemeWeilDivisor X} {a : X.functionField}

@[expose] def RootPresentation (p : ℕ) (H : SchemeWeilDivisor X)
    (a : X.functionField) : Prop :=
  ∀ i : CodimensionOnePoint X, ∃ u v w : X.functionField, u ≠ 0 ∧
    X.ord u (i : X) = H i ∧ v ∈ localRing i ∧ a = u ^ p * v + w ^ p

theorem AlphaClass.stalk [IsNormalScheme X] (c : AlphaClass p H a)
    (Q : Scheme.CartierDivisor X) (eq : Q.toWeilDivisor = H) (x : X) :
    ∃ (u : X.functionFieldˣ) (v : X.presheaf.stalk x) (w : X.functionField),
      Q.IsLocalEquationAt x u ∧
      a = (u : X.functionField) ^ p * algebraMap _ X.functionField v + w ^ p := by
  obtain ⟨u, hu⟩ := exists_isLocalEquationAt Q x
  obtain ⟨U, hx, w, hw⟩ := c.bound x
  let z := (a - w ^ p) / (u : X.functionField) ^ p
  have nz := pow_ne_zero p u.ne_zero
  have reg : ∃ v : X.presheaf.stalk x, algebraMap _ X.functionField v = z := by
    apply Scheme.exists_algebraMap_stalk_eq_of_forall_ord_nonneg
    intro i sp
    have hi := sp.mem_open U.isOpen hx
    have h := hw (sub_ne_zero.mpr (c.nonpower w)) i hi
    have loc : Q.IsLocalEquationAt (i : X) u := by
      obtain ⟨W, mem, e⟩ := isLocalEquationAt_iff.mp hu
      have : Nonempty W := ⟨⟨_, mem⟩⟩
      exact isLocalEquationAt_of_rationalUnitClass_eq e (sp.mem_open W.isOpen mem)
    rw [Finsupp.smul_apply, nsmul_eq_mul, ← eq, local_equation_ord Q i loc] at h
    rw [show z = _ from rfl, Scheme.ord_div _ (sub_ne_zero.mpr (c.nonpower w)) nz,
      Scheme.ord_pow]
    exact sub_nonneg.mpr h
  obtain ⟨v, hv⟩ := reg
  refine ⟨u, v, w, hu, ?_⟩
  rw [hv, show z = _ from rfl, mul_div_cancel₀ _ nz, sub_add_cancel]

variable {k F : Type u} [Field k] [Field F] [X.Over (Spec (.of k))] [S.Over (Spec (.of F))]

theorem AlphaClass.transform (c : AlphaClass p H a)
    (h : RegularSurface k X) (s : RegularSurface F S) (f : S ⟶ X) [IsDominant f] :
    let _ := s.integral
    let _ := s.proper
    let _ := isNoetherian_of_finiteType (S ↘ Spec (.of F))
    ∃ B, s.line B = pullback f (h.line H) ∧ RootPresentation p B (f.functionFieldMap.hom a) := by
  intro _ _ _
  have := s.regularScheme
  have := s.factorial
  have := h.regularScheme
  obtain ⟨Q, eq, line⟩ := cartier_line h H
  obtain ⟨P, rep, coeff⟩ := dominant_pullback f Q
  refine ⟨P.toWeilDivisor, Additive.ofMul.injective ?_, fun i ↦ ?_⟩
  · rw [← s.line_compat, weilToLineBundleClassHom_toWeilDivisor, rep, line]
  obtain ⟨u, v, w, loc, e⟩ := c.stalk Q eq (f i)
  refine ⟨f.functionFieldMap.hom u, f.functionFieldMap.hom (algebraMap _ X.functionField v),
    f.functionFieldMap.hom w, (map_ne_zero_iff _ f.functionFieldMap.hom.injective).mpr u.ne_zero,
    (coeff i u loc).symm, ⟨f.stalkMap i v, (f.functionFieldMap_algebraMap_stalk i v).symm⟩, ?_⟩
  rw [e, map_add, map_mul, map_pow, map_pow]

end Surfaces.Eff
