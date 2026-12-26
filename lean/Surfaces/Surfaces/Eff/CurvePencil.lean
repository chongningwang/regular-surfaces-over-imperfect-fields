/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveDivisor
public import Surfaces.Eff.CurveMultiple
public import Surfaces.Eff.ProjAmple

/-! # An ample line from a finite pencil on a proper integral curve -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.CurveAmple

universe u


open LinearSystem Coordinates TauCeti.SymmetricAlgebra

/-- A section vanishing exactly on the support of the divisor. -/
theorem cutting {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData)
    (eff : I.IsEffectiveCartier) (n : ℕ) (L : InvertibleSheaf X)
    (eq : mk L = (mk eff.toInvertibleSheaf)⁻¹ ^ (n + 1)) :
    ∃ t : Γ(L.obj, ⊤), L.obj.nonvanishingLocus t = outside I := by
  induction n generalizing L with
  | zero =>
    have one : mk (L.tensorProduct eff.toInvertibleSheaf) = 1 := by
      rw [mk_tensorProduct, eq, pow_one, inv_mul_cancel]
    obtain ⟨s, gen, -⟩ := global_frame one
    obtain ⟨s, e⟩ := cut_open I L eff (V := ⊤) ⟨s, top_unique gen⟩
    exact ⟨s, e.trans (top_inf_eq _)⟩
  | succ n ih =>
    have rep : mk (L.tensorProduct eff.toInvertibleSheaf) =
        (mk eff.toInvertibleSheaf)⁻¹ ^ (n + 1) := by
      rw [mk_tensorProduct, eq, pow_succ, inv_mul_cancel_right]
    obtain ⟨s, e⟩ := ih _ rep
    obtain ⟨t, a⟩ := cut_open I L eff ⟨s, e⟩
    exact ⟨t, a.trans (inf_idem _)⟩

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]

include k in
/-- The two sections give a nonconstant map to a projective line, hence a finite map. -/
theorem ample : ∃ L : LineBundleClass X, L.IsAmple := by
  have := Scheme.IsCurveOver.isNoetherian k X
  obtain ⟨I, eff, ⟨x, hx⟩, ng⟩ := divisor k X
  have fin := Scheme.finite_of_isClosed_of_genericPoint_notMem
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le I.support.isClosed ng
  obtain ⟨n, L, s, eq, gen⟩ := moving k I eff fin
  obtain ⟨t, e⟩ := cutting I eff n L eq
  let J := Option PUnit.{u+1}
  let a : J → Γ(L.obj, ⊤) := fun j ↦ j.elim t (fun _ ↦ s)
  have cover : (⨆ j, L.obj.nonvanishingLocus (a j)) = ⊤ := by
    apply top_unique
    intro z _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    by_cases hz : z ∈ I.support
    · exact ⟨some PUnit.unit, gen hz⟩
    exact ⟨none, show z ∈ L.obj.nonvanishingLocus t from e.symm ▸ hz⟩
  obtain ⟨R⟩ := ratios L a
  obtain ⟨f, over, pre⟩ := R.charts (k := k) cover
  have : IsProper (space k J ↘ Spec (.of k)) := by rw [over_eq_projToSpec]; infer_instance
  have : IsProper (f ≫ space k J ↘ Spec (.of k)) := by
    rw [HomIsOver.comp_over]
    infer_instance
  have := IsProper.of_comp f (space k J ↘ Spec (.of k))
  have nc : ¬ IsClosed {f (genericPoint X)} := by
    intro cl
    have h : f x = f (genericPoint X) := by
      have w := ((genericPoint_specializes x).map f.continuous).mem_closure
      rwa [cl.closure_eq, Set.mem_singleton_iff] at w
    let V := Proj.basicOpen (grading k J) (coord k none)
    have pull : f ⁻¹ᵁ V = outside I := (pre none).trans e
    have mem : f (genericPoint X) ∈ V := show genericPoint X ∈ f ⁻¹ᵁ V from pull.symm ▸ ng
    have m : x ∈ f ⁻¹ᵁ V := show f x ∈ V from h.symm ▸ mem
    exact (show x ∈ outside I from pull ▸ m) hx
  have := Curve.finite_of_not_closed k f nc
  have := QuasiCompact.compactSpace_of_compactSpace (space k J ↘ Spec (.of k))
  obtain ⟨A, ha⟩ := ample_of_proj (grading k J) (Iso.refl (space k J))
  exact ⟨_, ample_inverse f ha⟩

end Surfaces.Eff.CurveAmple
