/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ScalingGap
public import Surfaces.Eff.DualFrameAction
public import Surfaces.Eff.FiberDifferential

/-! # Comparison with the action dual to the Čech generator -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.Binary

universe u
open SpecPoint LineFrame Polynomial
open scoped CategoryTheory.MonObj

attribute [local instance] SpecPoint.algebra

variable {k : Type u} [Field k] {D : Binary k} {H T : Over (Spec (.of k))} [GrpObj H]
  {K : InvertibleSheaf D.obj.left} {d : PointAction H D.obj} {s : T ⟶ H}
  {x : T ⟶ SpecOver k (D.Chart 0)} {a b : Γ(T.left, ⊤)ˣ} {n : ℕ}

namespace Scaling

variable (w : D.Scaling n) (c : LineFrame K (𝟙 D.obj.left))

theorem gap_value (s : T ⟶ Mu.group k n) : (w.gap (Mu.value s))⁻¹ = Mu.value s :=
  (w.gap_inv _ (Mu.pow s)).trans (w.determinant _)

def gapAction : FrameAction (H := Mu.group k n) w.action K :=
  dualAction (H := Mu.group k n) c w.action (fun s ↦ w.gap (Mu.value s))
    (by intro T; rw [← inv_inj, gap_value, Mu.one, inv_one])
    (by intro T s t; rw [← inv_inj, mul_inv, gap_value, gap_value, gap_value, Mu.mul])
    (by intro T W a s; rw [← inv_inj, ← map_inv, gap_value, gap_value, Mu.comp])

theorem gapAction_eigen :
    FrameEigen (H := Mu.group k n) (w.gapAction c) c (Mu.tautological k n) := by
  intro T s x
  change rebase c x (w.action.act s x) (w.gap (Mu.value s))⁻¹
    (c.atPoint _) = scale (Mu.value s) (c.atPoint x)
  rw [gap_value]
  simpa only [scale_one, mul_one] using rebase_apply c x (w.action.act s x) 1 (Mu.value s)


open Scheme.Modules OpenSections
open scoped MonoidalCategory TensorProduct

private theorem cancel_class {V : Type u} [AddCommGroup V] [Module k V]
    {v : V} (hv : v ≠ 0) {R : Type u} [CommRing R] [Algebra k R] {a b : R}
    (e : a ⊗ₜ[k] v = b ⊗ₜ[k] v) : a = b := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  simpa [hf] using congrArg (fun z ↦ TensorProduct.rid k R (f.lTensor R z)) e

variable {R : Type u} [CommRing R] [Algebra k R]

def gapBoundary (D : Binary k) (R : Type u) [CommRing R] [Algebra k R] :
    R ⊗[k] D.Overlap →ₗ[R] R ⊗[k] Cohomology (𝟙_ D.curve.Modules) 1 :=
  (boundary (D.j 0 ≫ D.ι 0) D.overlap_range D.two_charts D.overlap_range_over).baseChange R

/-- The inverse weight is characterized by preservation of the pairing with
the boundary of the substituted overlap cocycle, after any scalar extension. -/
theorem trace_iff (s : Rˣ) (h : s ^ n = 1) (u : Rˣ) :
    let a := Units.map (algebraMap R (R ⊗[k] D.Overlap)).toMonoidHom s
    let ha : a ^ n = 1 := by rw [← map_pow, h, map_one]
    let f : D.Overlap →ₐ[k] R ⊗[k] D.Overlap := Algebra.TensorProduct.includeRight
    (∃ g : D.Overlap →ₐ[k] R ⊗[k] D.Overlap,
      (∀ i, g.comp (D.inc i) = w.move i a ha (f.comp (D.inc i))) ∧
      u.val • gapBoundary D R (g D.generator) = (1 : R) ⊗ₜ[k] D.gapClass) ↔
      u = (w.gap s)⁻¹ := by
  intro a ha f
  obtain ⟨g, hg, he⟩ := w.gap_transition a ha f
  have eq : (w.gap a).val = algebraMap R (R ⊗[k] D.Overlap) (w.gap s).val := by
    change _ = (Units.map (algebraMap R (R ⊗[k] D.Overlap)).toMonoidHom (w.gap s)).val
    simp only [gap, α, β, ite_true, map_mul, map_pow, map_inv, a]
  have step : u.val • gapBoundary D R (g D.generator) =
      (u * w.gap s).val ⊗ₜ[k] D.gapClass := by
    rw [he, eq, ← Algebra.smul_def, LinearMap.map_smul, smul_smul]
    change _ • gapBoundary D R ((1 : R) ⊗ₜ[k] D.generator) = _
    rw [gapBoundary, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  constructor
  · rintro ⟨g', hg', ht⟩
    have ee : g' = g := by
      have e := (hg' 0).trans (hg 0).symm
      apply D.overlap_ext
      · simpa only [AlgHom.comp_apply, inc_x_zero] using DFunLike.congr_fun e (D.x 0)
      · simpa only [AlgHom.comp_apply, inc_y_zero] using DFunLike.congr_fun e (D.y 0)
    rw [ee, step] at ht
    exact eq_inv_of_mul_eq_one_left (Units.ext (cancel_class D.gapClass_ne ht))
  · intro h
    exact ⟨g, hg, by rw [step, h, inv_mul_cancel, Units.val_one]⟩

end Scaling

/-- The frame and both laws of FiberComparison restricted to one action. -/
structure ActionComparison (x : T ⟶ SpecOver k (D.Chart 0)) (ρ : FrameAction d K) where
  frame : ∀ (φ : FiberForm x), Perfect x φ → LineFrame K (x ≫ D.incl 0).left
  scalar : ∀ (φ : FiberForm x) (h : Perfect x φ) (u : Γ(T.left, ⊤)ˣ),
    frame (u.val • φ) (perfect_scale x h u) = scale u (frame φ h)
  change : ∀ (g : T ⟶ H) (e : d.act g (x ≫ D.incl 0) = x ≫ D.incl 0)
    (p : Polynomial Γ(T.left, ⊤)) (σ : FiberRing x →ₐ[Γ(T.left, ⊤)] FiberRing x),
    FiberLift x d g p σ →
    ∀ (φ ψ : FiberForm x) (hφ : Perfect x φ) (hψ : Perfect x ψ),
      (∀ z, ψ (σ z) = p.derivative.eval (coords x (D.x 0)) * φ z) →
      ρ.pull g _ e (frame φ hφ) = frame ψ hψ

def FiberComparison.restrict {δ : FiniteFrameDuality k} {top : TopLine 1 D.obj K}
    (F : FiberComparison x δ top) (act : PointAction H D.obj) :
    ActionComparison x (δ.action act top) :=
  ⟨F.frame, F.scalar, F.change act⟩

def Scaling.comparison [IsAffine T.left] (w : D.Scaling n) (c : LineFrame K (𝟙 D.obj.left))
    (x : T ⟶ SpecOver k (D.Chart 0)) :
    ActionComparison (H := Mu.group k n) x (w.gapAction c) where
  frame := fun _ hf ↦ scale (multiplier x hf) (c.atPoint (x ≫ D.incl 0))
  scalar := by
    intro φ hf u
    rw [multiplier_scale, scale_mul]
  change := by
    intro s e p σ lift φ ψ hf hg tr
    have h := lift.multiplier_transport (w.chartScaling s) e hf hg
      (by simpa only [dx_eq] using tr)
    rw [w.determinant] at h
    rw [FrameEigen.fixed (H := Mu.group k n) (w.gapAction_eigen c) s _ e, h, scale_mul]
    rfl

end Surfaces.Eff.Binary
