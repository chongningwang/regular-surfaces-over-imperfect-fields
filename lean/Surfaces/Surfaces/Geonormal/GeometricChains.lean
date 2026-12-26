/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ExceptionalRanks
public import Surfaces.Geonormal.RankOneSetup
public import TauCeti.AlgebraicGeometry.K3Surface.Basic

/-! # Exceptional chains on the geometric minimal resolution -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ}

/-- Strong F-regularity in the splitting formulation for a local domain
of characteristic p. The additive map is linear for the Frobenius twist. -/
def StrongFRegular (p : ℕ) (R : Type u) [CommRing R] : Prop :=
  ∀ c : R, c ≠ 0 → ∃ e : ℕ, 0 < e ∧ ∃ φ : R →+ R, φ c = 1 ∧
    ∀ a b : R, φ (a ^ (p ^ e) * b) = a * φ b

def Singular {V : Scheme.{u}} (y : V) : Prop := ¬ IsRegularLocalRing (V.presheaf.stalk y)

variable {V : Scheme.{u}} {v : V ⟶ Spec (.of k)} (T : Desingularization v)

def centre (i : Exceptional.Vertex T.σ) : V := T.σ (i.val : T.Y)

/-- Type A expressed by the full intersection graph over the point on
the minimal resolution. The vertices are rational curves of square −2. -/
def TypeA (y : V) (n : ℕ) : Prop :=
  ∃ f : Fin n ↪ Exceptional.Vertex T.σ,
    (∀ i, centre T (f i) = y) ∧
    (∀ j, centre T j = y → j ∈ Set.range f) ∧
    (∀ i, curveGenus k (f i).val = 0) ∧
    ∀ i j, T.regular.entry (f i).val (f j).val =
      if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

theorem chainRank (s : Finset V) (n : V → ℕ) (chains : ∀ y ∈ s, TypeA T y (n y)) :
    ∑ y ∈ s, n y ≤ Nat.card (Exceptional.Vertex T.σ) := by
  classical
  have := T.modification
  let : Fintype (Exceptional.Vertex T.σ) := (finite_exceptional T.regular T.σ).fintype
  choose f hf using fun y : s ↦ chains y.val y.property
  let a : (Σ y : s, Fin (n y.val)) → Exceptional.Vertex T.σ := fun z ↦ f z.1 z.2
  have inj : Function.Injective a := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    change f x i = f y j at eq
    have h : x = y := Subtype.ext (((hf x).1 i).symm.trans
      ((congrArg (centre T) eq).trans ((hf y).1 j)))
    subst y
    rw [(f x).injective eq]
  have le := Fintype.card_le_of_injective a inj
  rw [Fintype.card_sigma] at le
  rw [← Finset.sum_attach s n, Finset.attach_eq_univ, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using le

/-- Numerical triviality forces the effective zero divisor of a canonical
section to vanish. -/
theorem trivialCanonical (h : RegularSurface k X) (num : NumTrivial k X (mk ω))
    (sectionExists : ∃ s : Γ(ω.obj, ⊤), s ≠ 0) : mk ω = 1 := by
  obtain ⟨s, ne⟩ := sectionExists
  obtain ⟨D, eff, eq⟩ := h.divisor_of_nonzero ω s ne
  rw [← eq, effective_zero h eff (eq.symm ▸ num), h.line_zero]

end Surfaces.Geonormal
