/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CyclotomicCharts

/-! # The group law on the identity charts of the cyclotomic kernels

The second homogeneous addition formula applies even to pairs of
infinitesimal points with the same reduction.
-/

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

theorem addFour [CharP k 2] [CharP R 2] (s t : R) (hs : s ^ 4 = 1) (ht : t ^ 4 = 1) :
    (coeff (base four k) R).dblAddXYZ ((muFour k).point s) ((muFour k).point t) =
      t • (muFour k).point (s * t) := by
  funext i
  fin_cases i <;>
    simp [coeff, base, four, muFour, Projective.dblAddX, Projective.dblAddY,
      Projective.dblAddZ] <;> grind only

theorem addThree [CharP k 2] [CharP R 2] (s t : R) :
    (coeff (base three k) R).dblAddXYZ ((muThree k).point s) ((muThree k).point t) =
      t • (muThree k).point (s * t) := by
  funext i
  fin_cases i <;>
    simp [coeff, base, three, muThree, Projective.dblAddX, Projective.dblAddY,
      Projective.dblAddZ] <;> grind only

theorem addInf [CharP k 3] [CharP R 3] (s t : R) (hs : s ^ 3 = 1) (ht : t ^ 3 = 1) :
    (coeff (base six k) R).dblAddXYZ ((muInf k).point s) ((muInf k).point t) =
      (1 - (s - s ^ 2) ^ 2 * (t - t ^ 2) ^ 2) • (muInf k).point (s * t) := by
  funext i
  fin_cases i <;>
    simp [coeff, base, six, muInf, Projective.dblAddX, Projective.dblAddY,
      Projective.dblAddZ] <;> grind only

end Elliptic

end Surfaces.Eff
