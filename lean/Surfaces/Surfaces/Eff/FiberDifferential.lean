/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberLiftTest
public import Surfaces.Eff.ChartRatio
public import Mathlib.RingTheory.Kaehler.Polynomial

/-! # Moving-base transport of perfect forms at a marked fiber -/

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

section

variable {R : Type u} [CommRing R] {m : ℕ} (r : R) {v : Rˣ} (hv : v ^ m = 1)

theorem dilate_surjective : ∀ h : v ^ m = 1, Function.Surjective (RootAlgebra.dilate r h) := by
  intro h
  let g := RootAlgebra.dilate r (show v⁻¹ ^ m = 1 by rw [inv_pow, h, inv_one])
  have e : (RootAlgebra.dilate r h).comp g = AlgHom.id R _ := by
    apply RootAlgebra.hom_ext
    · intro c
      rw [AlgHom.commutes, AlgHom.commutes]
    · rw [AlgHom.comp_apply, show g _ = _ from RootAlgebra.dilate_gen _ _, map_mul,
        AlgHom.commutes, RootAlgebra.dilate_gen, ← mul_assoc, ← map_mul, Units.inv_mul,
        map_one, one_mul]
      rfl
  exact fun z ↦ ⟨g z, DFunLike.congr_fun e z⟩

/-- Coefficient of the pulled-back differential in the basis dx. -/
def dx (p : R[X]) (x : R) : R :=
  ((KaehlerDifferential.polynomialEquiv R) (KaehlerDifferential.D R R[X] p)).eval x

theorem dx_eq (p : R[X]) (x : R) : dx p x = p.derivative.eval x := by simp [dx]

end

variable (x)

def marked : FiberRing x →ₐ[Γ(T.left, ⊤)] Γ(T.left, ⊤) :=
  RootAlgebra.lift (AlgHom.id _ _) (coords x (D.y 0)) (D.relation 0 (coords x))

abbrev lastForm : FiberForm x := RootAlgebra.residue (fiberParameter x) D.pos

theorem lastPerfect : FixedDual.Perfect (lastForm x) := RootAlgebra.residue_perfect _ _

def coefficient {φ : FiberForm x} (hf : Perfect x φ) : (FiberRing x)ˣ :=
  (AffineTest.ratio_exists (lastPerfect x) hf (AlgEquiv.refl)).choose

theorem coefficient_eq {φ : FiberForm x} (hf : Perfect x φ) (z : FiberRing x) :
    lastForm x (z * (coefficient x hf).val) = φ z :=
  (AffineTest.ratio_exists (lastPerfect x) hf (AlgEquiv.refl)).choose_spec z

/-- Specialize the unit relating a dual generator to the residue at the marked section. -/
def multiplier {φ : FiberForm x} (hf : Perfect x φ) : Γ(T.left, ⊤)ˣ :=
  Units.map (marked x).toMonoidHom (coefficient x hf)

theorem multiplier_scale {φ : FiberForm x} (hf : Perfect x φ) (u : Γ(T.left, ⊤)ˣ) :
    multiplier x (perfect_scale x hf u) = u * multiplier x hf := by
  have e : (coefficient x (perfect_scale x hf u)).val =
      algebraMap Γ(T.left, ⊤) _ u.val * (coefficient x hf).val := by
    apply AffineTest.detect (lastPerfect x)
    intro z
    rw [coefficient_eq, mul_left_comm, ← Algebra.smul_def, map_smul, coefficient_eq]
    rfl
  apply Units.ext
  change marked x (coefficient x _).val = u.val * marked x (coefficient x hf).val
  rw [e, map_mul, AlgHom.commutes]
  rfl

variable {x}

theorem ChartScaling.marked_dilate (sc : ChartScaling d s a b)
    (e : d.act s (x ≫ D.incl 0) = x ≫ D.incl 0) (z : FiberRing x) :
    marked x (RootAlgebra.dilate (fiberParameter x) sc.ypower z) = marked x z := by
  obtain ⟨w, hw, _, hy⟩ := sc.lift (𝟙 T) x
  rw [Category.id_comp, e] at hw
  have h : x = w := Over.OverMorphism.ext
    ((cancel_mono (D.incl 0).left).mp (congrArg Over.Hom.left hw))
  subst w
  rw [Over.id_left, unitMap_id] at hy
  have eq : (marked x).comp (RootAlgebra.dilate (fiberParameter x) sc.ypower) = marked x := by
    apply RootAlgebra.hom_ext
    · intro c
      rw [AlgHom.commutes, AlgHom.commutes]
    · rw [AlgHom.comp_apply, RootAlgebra.dilate_gen, map_mul, AlgHom.commutes]
      have hg : marked x (RootAlgebra.gen D.r (fiberParameter x)) = coords x (D.y 0) :=
        RootAlgebra.lift_gen _ _ _
      rw [hg]
      exact hy.symm
  exact DFunLike.congr_fun eq z


theorem ChartScaling.multiplier_transport (sc : ChartScaling d s a b)
    (e : d.act s (x ≫ D.incl 0) = x ≫ D.incl 0) {φ ψ : FiberForm x}
    (hf : Perfect x φ) (hg : Perfect x ψ)
    (tr : ∀ z, ψ (RootAlgebra.dilate (fiberParameter x) sc.ypower z) = a.val * φ z) :
    multiplier x hg = (a * b) * multiplier x hf := by
  have h : (coefficient x hg).val = algebraMap Γ(T.left, ⊤) _ (a * b).val *
      RootAlgebra.dilate (fiberParameter x) sc.ypower (coefficient x hf).val := by
    apply AffineTest.detect (lastPerfect x)
    intro z
    obtain ⟨z, rfl⟩ := dilate_surjective (fiberParameter x) sc.ypower z
    rw [coefficient_eq, tr, mul_left_comm, ← map_mul, ← Algebra.smul_def, map_smul,
      ← coefficient_eq x hf z]
    exact (RootAlgebra.residue_transport (fiberParameter x) D.pos sc.ypower a
      (z * (coefficient x hf).val)).symm
  apply Units.ext
  change marked x (coefficient x hg).val = (a * b).val * marked x (coefficient x hf).val
  rw [h, map_mul, AlgHom.commutes, sc.marked_dilate e]
  rfl

theorem FiberLift.multiplier_transport [IsAffine T.left] {p : Γ(T.left, ⊤)[X]}
    {σ : FiberRing x →ₐ[Γ(T.left, ⊤)] FiberRing x}
    (lift : FiberLift x d s p σ) (sc : ChartScaling d s a b)
    (e : d.act s (x ≫ D.incl 0) = x ≫ D.incl 0) {φ ψ : FiberForm x}
    (hf : Perfect x φ) (hg : Perfect x ψ)
    (tr : ∀ z, ψ (σ z) = dx p (coords x (D.x 0)) * φ z) :
    multiplier x hg = (a * b) * multiplier x hf := by
  apply sc.multiplier_transport e hf hg
  simpa only [dx_eq, lift.polynomial sc, lift.substitution sc, derivative_C_mul,
    derivative_X, mul_one, eval_C] using tr

end Surfaces.Eff.Binary
