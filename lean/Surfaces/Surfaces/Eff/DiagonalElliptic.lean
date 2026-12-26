/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.EllipticKernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-! # The finite-field Weierstrass models in Example 8.4 -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Elliptic

variable {p : ℕ} [Fact p.Prime]

/-- The affine solutions of the Weierstrass equation plus the point at infinity. -/
@[expose] def pointCount (W : WeierstrassCurve (ZMod p)) : ℕ :=
  1 + (Finset.univ.filter (fun t : ZMod p × ZMod p ↦
    t.2 ^ 2 + W.a₁ * t.1 * t.2 + W.a₃ * t.2 =
      t.1 ^ 3 + W.a₂ * t.1 ^ 2 + W.a₄ * t.1 + W.a₆)).card

@[expose] def four : WeierstrassCurve (ZMod 2) := ⟨1, 0, 0, 0, 1⟩
@[expose] def three : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
@[expose] def six : WeierstrassCurve (ZMod 3) := ⟨0, 1, 0, 0, 1⟩

instance : four.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩
instance : three.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩
instance : six.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩

theorem count_four : pointCount four = 4 := by decide +kernel
theorem count_three : pointCount three = 3 := by decide +kernel
theorem count_six : pointCount six = 6 := by decide +kernel

/-- Extend the specified projective cubic to the parameter field. -/
noncomputable abbrev extend (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (k : Type) [Field k] [CharP k p] : EllipticCurveGeom (Spec (.of k)) :=
  (W.map (ZMod.castHom (dvd_refl p) k)).toEllipticCurveGeom

/-- A finite flat isogeny with a specified group-scheme kernel. -/
@[expose] def HasKernel {k : Type} [Field k] (E : EllipticCurveGeom (Spec (.of k))) (n : ℕ) :
    Prop :=
  ∃ (F : EllipticCurveGeom (Spec (.of k)))
    (i : Mu.group k n ⟶ E.toCommGrp.X) (_ : IsMonHom i)
    (v : E.toCommGrp.X ⟶ F.toCommGrp.X) (_ : IsMonHom v),
    IsPullback i (toUnit _) v η[F.toCommGrp.X] ∧ IsFinite v.left ∧ Flat v.left ∧ Surjective v.left

/-- Classical elliptic input. For p-powers use the connected kernel dual
to the rational étale subgroup. Away from p use the cyclotomic eigenspace
when the Frobenius roots are distinct, or rational two-torsion at n = 2. -/
@[expose] def CyclotomicIsogenies : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]
    (n : ℕ) [NeZero n], n ∣ pointCount W →
    ((∃ r : ℕ, n = p ^ r) ∨ (n.Prime ∧ (n = 2 ∨ ¬ n ∣ p - 1))) →
    ∀ (k : Type) [Field k] [CharP k p], HasKernel (extend W k) n

end Elliptic

end Surfaces.Eff
