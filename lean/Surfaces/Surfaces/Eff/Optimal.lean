/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Exponents

/-! # Least uniform exponents from independent witnesses

Each equivalence separates the upper bound from the examples testing it.
The two characteristic-specific case B bounds require neither the normal
classification nor the case C inputs.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {n : ℕ}

/-- The smallest positive member of any family characterized by divisibility. -/
theorem least_positive {P : ℕ → Prop} {m : ℕ} (pos : 0 < m)
    (h : ∀ t, P t ↔ m ∣ t) : IsLeast {t : ℕ | 0 < t ∧ P t} m :=
  ⟨⟨pos, (h _).mpr dvd_rfl⟩, fun t ht ↦ Nat.le_of_dvd ht.1 ((h t).mp ht.2)⟩

theorem caseB_two (th : SurfaceInputs.{u} 2) : CaseBExponent.{u} 2 12 := by
  intro k _ _ X _ h ω c t nn nt
  exact (caseB th h c t nn nt).resolve_right (by simp) |>.2

theorem caseB_three (th : SurfaceInputs.{u} 3) : CaseBExponent.{u} 3 6 := by
  intro k _ _ X _ h ω c t nn nt
  exact (caseB th h c t nn nt).resolve_left (by simp) |>.2

theorem caseB_two_iff (th : SurfaceInputs.{u} 2) (e4 : ExampleB.{u} 2 4)
    (e3 : ExampleB.{u} 2 3) : CaseBExponent.{u} 2 n ↔ 12 ∣ n :=
  ⟨fun h ↦ Nat.lcm_dvd (e4.lower h) (e3.lower h), (caseB_two th).multiple⟩

theorem caseB_three_iff (th : SurfaceInputs.{u} 3) (e2 : ExampleB.{u} 3 2)
    (e3 : ExampleB.{u} 3 3) : CaseBExponent.{u} 3 n ↔ 6 ∣ n :=
  ⟨fun h ↦ Nat.lcm_dvd (e2.lower h) (e3.lower h), (caseB_three th).multiple⟩

theorem canonical_away_iff (th : UniformInputs.{u}) (e4 : ExampleB.{u} 2 4)
    (e3 : ExampleB.{u} 2 3) : CanonicalExponent.{u} (· ≠ 5) n ↔ 12 ∣ n :=
  ⟨fun h ↦ Nat.lcm_dvd (e4.canonical (by decide : 2 ≠ 5) h)
    (e3.canonical (by decide : 2 ≠ 5) h), th.canonical.2.multiple⟩

theorem canonical_exponent_iff (th : UniformInputs.{u}) (e4 : ExampleB.{u} 2 4)
    (e3 : ExampleB.{u} 2 3) {k : Type u} [Field k] [CharP k 5] (e5 : ExampleC k 5) :
    CanonicalExponent.{u} (fun _ ↦ True) n ↔ 60 ∣ n :=
  ⟨fun h ↦ canonical_lower (e4.canonical trivial h) (e3.canonical trivial h)
    (e5.canonical (p := 5) trivial h), th.canonical.1.multiple⟩

theorem picard_exponent_iff (th : UniformInputs.{u})
    (formula : ∀ k : Type u, ∀ [Field k], NoetherFormula (AlgebraicClosure k))
    (change : ∀ k : Type u, ∀ [Field k], AlbaneseChange k (AlgebraicClosure k))
    (e2 : PicardExample.{u} 2 2) (e3 : PicardExample.{u} 3 3) {k : Type u}
    [Field k] [CharP k 5] (e5 : ExampleC k 5) : PicardExponent.{u} n ↔ 30 ∣ n :=
  ⟨fun h ↦ picard_lower (e2.lower h) (e3.lower h) ((e5.picard (p := 5)).lower h),
    (th.picard formula change).multiple⟩

end Surfaces.Eff
