/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.PowerClasses
public import Surfaces.Red.Intersection.FinitePullback

/-! # A common finiteness criterion for the surface and its witness resolutions -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

/-- Representatives for the quotient of a commutative group by nth powers. -/
theorem power_representatives {G : Type*} [CommGroup G] (n : ℕ)
    (fin : Finite (G ⧸ (powMonoidHom (α := G) n).range)) :
    ∃ S : Set G, S.Finite ∧ ∀ x, ∃ a ∈ S, ∃ y, x = a * y ^ n := by
  let H := (powMonoidHom (α := G) n).range
  let f : G ⧸ H → G := Quotient.out
  refine ⟨Set.range f, Set.finite_range f, fun x ↦ ⟨f x, ⟨x, rfl⟩, ?_⟩⟩
  have eq : (↑(f x) : G ⧸ H) = ↑x := Quotient.out_eq _
  obtain ⟨y, hy⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp eq)
  change y ^ n = (f x)⁻¹ * x at hy
  exact ⟨y, by rw [hy, mul_inv_cancel_left]⟩

/-- Finiteness of the Picard group modulo squares on the normalization
of the reduced geometric surface. -/
@[expose] def GeometricSquares (h : RegularSurface k X) : Prop :=
  let K := AlgebraicClosure k
  let N := h.normalizedChange K (Spec.algebraMap k K)
  let G := LineBundleClass N.Y
  Finite (G ⧸ (powMonoidHom (α := G) 2).range)

include h in
/-- The finite map from the normalization of the reduced base change is surjective. -/
theorem NormalizedChange.surjective {L : Type u} [Field L] {g : Spec (.of L) ⟶ Spec (.of k)}
    (N : NormalizedChange L g (X ↘ Spec (.of k))) : Surjective N.π := by
  let f := X ↘ Spec (.of k)
  have := h.proper
  have := N.finite
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds (pullback f g : Scheme))
  have : Surjective I.subschemeι := by
    constructor
    rw [← Set.range_eq_univ, I.range_subschemeι, coe_support_vanishingIdeal]
    rfl
  obtain ⟨int, e, eq⟩ := N.presentation
  let ν := I.subscheme.fromSpecStalk (genericPoint I.subscheme)
  have : IsFinite ν.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (I.subschemeι ≫ pullback.snd f g)
  have : IsIntegral ν.normalization := inferInstance
  have : IsDominant N.π := by
    rw [eq]
    change IsDominant (e.hom ≫ ν.fromNormalization ≫ I.subschemeι)
    infer_instance
  exact surjective_of_isDominant_of_isClosed_range N.π N.π.isClosedMap.isClosed_range

/-- Pull back to the normalization after extending to the algebraic closure,
where it is enough to control one quotient of the Picard group. -/
theorem RegularSurface.finite_of_geometric_squares (squares : GeometricSquares h) :
    Module.Finite ℤ h.pairing.range := by
  let K := AlgebraicClosure k
  let f := X ↘ Spec (.of k)
  let g := Spec.algebraMap k K
  let N := h.normalizedChange K g
  have := h.proper
  have := N.finite
  have := N.surjective h
  exact h.finite_of_power_classes K N.π (by decide : 1 < 2)
    (power_representatives 2 squares)

variable {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K]
  {p : ℕ} [ExpChar k p]

/-- No independent numerical finiteness assumption is needed on a
desingularization of the normalized height-one change. -/
theorem RegularSurface.finite_witness_resolution
    (fg : Module.Finite ℤ h.pairing.range)
    (height : Frobenius.HeightOne p (algebraMap k K))
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    {l : Type u} [Field l] {base : N.Y ⟶ Spec (.of l)} (A : Desingularization base) :
    Module.Finite ℤ A.regular.pairing.range := by
  have := h.integral
  have := h.regularScheme
  have := N.normal
  have := N.integral
  have := N.proper
  have := isNoetherian_of_finiteType
    (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
  have := N.finite
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
  obtain ⟨dom, stalk⟩ := Frobenius.extension_height h height N
  have homeo := Canonical.height_homeomorph f (expChar_pos k p) stalk
  exact h.finite_resolution A.regular f homeo A.σ fg

end Surfaces.Red
