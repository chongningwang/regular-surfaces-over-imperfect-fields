import OrderFive
import Surfaces.Eff.DiagonalCanonical
import Surfaces.Eff.DiagonalExample
import Surfaces.Eff.Optimal

/-! # Optimality over the class of fields in universe zero

The lower bounds use the explicit surfaces independently of the inputs
for classification. The upper bounds apply to all surfaces in the class.
-/

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open SurfaceLib.Canonical

namespace Surfaces.Eff

/-- The order-four and order-three diagonal quotients together with the
order-five example force the uniform canonical exponent. -/
theorem canonical_necessary_of_duality (dual : OrderFive.YDuality)
    {n : ℕ} (h : CanonicalExponent.{0} (fun _ ↦ True) n) : 60 ∣ n := by
  obtain ⟨a, b, _⟩ := diagonal_witnesses_unconditional
  exact canonical_lower (a.canonical trivial h) (b.canonical trivial h)
    ((order_five_of_duality dual).canonical (p := 5) trivial h)

theorem canonical_necessary_unconditional {n : ℕ}
    (h : CanonicalExponent.{0} (fun _ ↦ True) n) : 60 ∣ n :=
  canonical_necessary_of_duality OrderFive.yDuality h

theorem canonical_least_of_upper (th : UniformInputs.{0}) :
    IsLeast {n : ℕ | 0 < n ∧ CanonicalExponent.{0} (fun _ ↦ True) n} 60 :=
  least_positive (by decide) fun _ ↦
    ⟨canonical_necessary_unconditional, th.canonical.1.multiple⟩

theorem canonical_necessary_of_adjunction (adj : ClassicalAdjunction)
    {n : ℕ} (h : CanonicalExponent.{0} (fun _ ↦ True) n) : 60 ∣ n :=
  canonical_necessary_of_duality (OrderFive.of_adjunction adj) h

theorem canonical_optimal_of_adjunction (th : UniformInputs.{0})
    (adj : ClassicalAdjunction) {n : ℕ} :
    CanonicalExponent.{0} (fun _ ↦ True) n ↔ 60 ∣ n :=
  ⟨canonical_necessary_of_adjunction adj, th.canonical.1.multiple⟩

theorem canonical_least_of_adjunction (th : UniformInputs.{0})
    (adj : ClassicalAdjunction) :
    IsLeast {n : ℕ | 0 < n ∧ CanonicalExponent.{0} (fun _ ↦ True) n} 60 :=
  least_positive (by decide) fun _ ↦ canonical_optimal_of_adjunction th adj

/-- The order-four and order-three diagonal quotients together with the
order-five example force the uniform canonical exponent. -/
theorem canonical_necessary (e : DiagonalInputs) (adj : ClassicalAdjunction)
    {n : ℕ} (h : CanonicalExponent.{0} (fun _ ↦ True) n) : 60 ∣ n := by
  obtain ⟨a, b, _⟩ := diagonal_witnesses e
  exact canonical_lower (a.canonical trivial h) (b.canonical trivial h)
    ((order_five adj).canonical (p := 5) trivial h)

theorem canonical_optimal (th : UniformInputs.{0}) (e : DiagonalInputs)
    (adj : ClassicalAdjunction) {n : ℕ} :
    CanonicalExponent.{0} (fun _ ↦ True) n ↔ 60 ∣ n :=
  ⟨canonical_necessary e adj, th.canonical.1.multiple⟩

theorem canonical_least (th : UniformInputs.{0}) (e : DiagonalInputs)
    (adj : ClassicalAdjunction) :
    IsLeast {n : ℕ | 0 < n ∧ CanonicalExponent.{0} (fun _ ↦ True) n} 60 :=
  least_positive (by decide) fun _ ↦ canonical_optimal th e adj

/-- Only the duality statements used in the three examples. -/
structure PicardExampleInputs : Prop where
  products : ∀ (p : ℕ) [Fact p.Prime], p = 2 ∨ p = 3 → ProductDuality (Parameters.Three p)
  adjunction : ClassicalAdjunction

/-- Product duality supplies both small-characteristic inputs. -/
theorem PicardExampleInputs.of_adjunction (adj : ClassicalAdjunction) : PicardExampleInputs :=
  ⟨fun p _ _ ↦ productDuality (Parameters.Three p), adj⟩

theorem PicardExampleInputs.small (e : PicardExampleInputs)
    (p : ℕ) [Fact p.Prime] (h : p = 2 ∨ p = 3) : PicardExample.{0} p p :=
  Parameters.picard_example h (e.products p h)

/-- The two small-characteristic examples use the proved product formula. -/
theorem picard_necessary_of_duality (dual : OrderFive.YDuality)
    {n : ℕ} (h : PicardExponent.{0} n) : 30 ∣ n :=
  picard_lower ((Parameters.picard_example_unconditional (p := 2) (.inl rfl)).lower h)
    ((Parameters.picard_example_unconditional (p := 3) (.inr rfl)).lower h)
    (((order_five_of_duality dual).picard (p := 5)).lower h)

theorem picard_necessary_unconditional {n : ℕ} (h : PicardExponent.{0} n) : 30 ∣ n :=
  picard_necessary_of_duality OrderFive.yDuality h

theorem picard_necessary_of_adjunction (adj : ClassicalAdjunction)
    {n : ℕ} (h : PicardExponent.{0} n) : 30 ∣ n :=
  picard_necessary_of_duality (OrderFive.of_adjunction adj) h

theorem picard_necessary (e : PicardExampleInputs) {n : ℕ} (h : PicardExponent.{0} n) :
    30 ∣ n :=
  picard_necessary_of_adjunction e.adjunction h

variable (th : UniformInputs.{0})
  (formula : ∀ k : Type, ∀ [Field k], NoetherFormula (AlgebraicClosure k))
  (change : ∀ k : Type, ∀ [Field k], AlbaneseChange k (AlgebraicClosure k))
  (e : PicardExampleInputs)

include th formula change e

omit e in
theorem picard_least_of_upper : IsLeast {n : ℕ | 0 < n ∧ PicardExponent.{0} n} 30 :=
  least_positive (by decide) fun _ ↦
    ⟨picard_necessary_unconditional, (th.picard formula change).multiple⟩

theorem picard_optimal {n : ℕ} : PicardExponent.{0} n ↔ 30 ∣ n :=
  ⟨picard_necessary e, (th.picard formula change).multiple⟩

/-- The least uniform positive exponent for numerically trivial lines
on the surfaces with trivial Albanese. -/
theorem picard_least : IsLeast {n : ℕ | 0 < n ∧ PicardExponent.{0} n} 30 :=
  least_positive (by decide) fun _ ↦ picard_optimal th formula change e

omit e in
theorem picard_optimal_of_adjunction (adj : ClassicalAdjunction) {n : ℕ} :
    PicardExponent.{0} n ↔ 30 ∣ n :=
  picard_optimal th formula change (.of_adjunction adj)

omit e in
theorem picard_least_of_adjunction (adj : ClassicalAdjunction) :
    IsLeast {n : ℕ | 0 < n ∧ PicardExponent.{0} n} 30 :=
  picard_least th formula change (.of_adjunction adj)

end Surfaces.Eff
