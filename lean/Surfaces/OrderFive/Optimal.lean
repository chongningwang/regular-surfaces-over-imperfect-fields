import OrderFive
import Surfaces.Eff.CuspExample
import Surfaces.Eff.Optimal

/-! # Optimality over the class of fields in universe zero

The lower bounds use the explicit surfaces independently of the inputs
for classification. The upper bounds apply to all surfaces in the class.
-/

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open SurfaceLib.Canonical

namespace Surfaces.Eff

/-- Only the duality statements used in the three examples. -/
structure PicardExampleInputs : Prop where
  curves : ∀ (p : ℕ) [Fact p.Prime], p = 2 ∨ p = 3 → CurveDuality (Parameters.Three p)
  products : ∀ (p : ℕ) [Fact p.Prime], p = 2 ∨ p = 3 → ProductDuality (Parameters.Three p)
  adjunction : ClassicalAdjunction

theorem PicardExampleInputs.small (e : PicardExampleInputs)
    (p : ℕ) [Fact p.Prime] (h : p = 2 ∨ p = 3) : PicardExample.{0} p p :=
  Parameters.picard_example h (e.curves p h) (e.products p h)

theorem picard_necessary (e : PicardExampleInputs) {n : ℕ} (h : PicardExponent.{0} n) :
    30 ∣ n :=
  picard_lower ((e.small 2 (Or.inl rfl)).lower h) ((e.small 3 (Or.inr rfl)).lower h)
    (((order_five e.adjunction).picard (p := 5)).lower h)

variable (th : UniformInputs.{0})
  (formula : ∀ k : Type, ∀ [Field k], NoetherFormula (AlgebraicClosure k))
  (change : ∀ k : Type, ∀ [Field k], AlbaneseChange k (AlgebraicClosure k))
  (e : PicardExampleInputs)

include th formula change e

theorem picard_optimal {n : ℕ} : PicardExponent.{0} n ↔ 30 ∣ n :=
  ⟨picard_necessary e, (th.picard formula change).multiple⟩

/-- The least uniform positive exponent for numerically trivial lines
on the surfaces with trivial Albanese. -/
theorem picard_least : IsLeast {n : ℕ | 0 < n ∧ PicardExponent.{0} n} 30 :=
  least_positive (by decide) fun _ ↦ picard_optimal th formula change e

end Surfaces.Eff
