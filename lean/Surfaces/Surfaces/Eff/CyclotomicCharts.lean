/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CubicKernel
public import Surfaces.Eff.CubicFrobenius

/-! # Coordinates of the cyclotomic subgroups on the three elliptic cubics -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


namespace Elliptic

variable {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

open WeierstrassCurve

variable {W : WeierstrassCurve k} {a b : SpecOver k R ⟶ model W} {P Q : Fin 3 → R}

theorem At.same (ha : At a P) (hb : At a Q) (i : Fin 3) (e : P i = 1) (e' : Q i = 1) :
    P = Q := by
  obtain ⟨u, h⟩ := (ha.eq hb).mp rfl
  have w : (u : R) = 1 := by simpa [Units.smul_def, e, e'] using (congrFun h i).symm
  simpa [Units.smul_def, w] using h

theorem At.rescale (ha : At a P) {u : R} (hu : IsUnit u) (e : P = u • Q) : At a Q := by
  have hq := ((coeff W R).equation_smul Q hu).mp (e ▸ ha.equation)
  obtain ⟨_, i, hi, _⟩ := (show At a P from ha)
  rw [e, Pi.smul_apply, smul_eq_mul] at hi
  obtain ⟨b, hb⟩ := At.exists_point hq (isUnit_of_mul_isUnit_right hi)
  exact ((ha.eq hb).mpr ⟨hu.unit, e⟩).symm ▸ hb

theorem At.add_scaled [W.IsElliptic] (ha : At a P) (hb : At b Q) (T : Fin 3 → R)
    {u : R} (hu : IsUnit u) (ht : T 1 = 1)
    (e : (coeff W R).dblAddXYZ P Q = u • T) : At (a * b) T := by
  have hi : IsUnit ((coeff W R).dblAddXYZ P Q 1) := by
    rw [e, Pi.smul_apply, smul_eq_mul, ht, mul_one]
    exact hu
  exact (ha.add hb hi).rescale hu e

theorem At.zero_iff [Nontrivial R] [W.IsElliptic] (ha : At a P) :
    a = 1 ↔ P 0 = 0 ∧ P 2 = 0 := by
  rw [ha.eq At.one]
  constructor
  · rintro ⟨u, rfl⟩
    simp
  · rintro ⟨x,z⟩
    obtain ⟨_, i, hi, _⟩ := ha
    have h : IsUnit (P 1) := by
      fin_cases i
      · exact (hi.ne_zero x).elim
      · exact hi
      · exact (hi.ne_zero z).elim
    refine ⟨h.unit, ?_⟩
    funext j
    fin_cases j <;> simp [Units.smul_def, x, z]

/-- A parameter on the identity chart for the connected order-four subgroup. -/
@[expose] def muFour (k : Type) [Field k] : Param k where
  point t := ![t - 1, 1, (t - 1) ^ 3]
  natural f t := by funext i; fin_cases i <;> simp

/-- The anti-fixed points of Frobenius in characteristic two. -/
@[expose] def muThree (k : Type) [Field k] : Param k where
  point t := ![t - 1, 1, t - 1]
  natural f t := by funext i; fin_cases i <;> simp

/-- The identity and the point (1,0) in characteristic three. -/
@[expose] def muTwo (k : Type) [Field k] : Param k where
  point t := ![t - 1, 1 - (t - 1), t - 1]
  natural f t := by funext i; fin_cases i <;> simp

/-- A Cayley parameter for the connected order-three subgroup. -/
@[expose] def muInf (k : Type) [Field k] : Param k where
  point t := ![t - t ^ 2, 1, 0]
  natural f t := by funext i; fin_cases i <;> simp

noncomputable abbrev base {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    (k : Type) [Field k] [CharP k p] := W.map (ZMod.castHom (dvd_refl p) k)

end Elliptic

end Surfaces.Eff
