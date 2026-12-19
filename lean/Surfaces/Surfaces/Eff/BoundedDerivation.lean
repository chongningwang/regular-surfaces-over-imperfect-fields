/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootDerivative
public import Surfaces.Eff.SectionSquare
public import Surfaces.Eff.PoleDegree

/-! # Bounded derivations on the resolution

A coordinate of the differential in a p-basis detects a specified
nonconstant element. The codimension-one comparison transports its
pole bound to every nonexceptional prime of the resolution.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Canonical Modification

variable {E L : Type u} [Field E] [Field L]

noncomputable def transportDerivation (e : E ≃+* L) (d : Derivation ℤ E E) :
    Derivation ℤ L L :=
  Derivation.mk' (AddMonoidHom.mk' (fun z ↦ e (d (e.symm z)))
    (fun a b ↦ by simp only [map_add])).toIntLinearMap (fun a b ↦ by
      change e (d (e.symm (a * b))) = a • e (d (e.symm b)) + b • e (d (e.symm a))
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply])

theorem transport_value (e : E ≃+* L) (d : Derivation ℤ E E) (z : E) :
    transportDerivation e d (e z) = e (d z) := by
  change e (d (e.symm (e z))) = _
  rw [e.symm_apply_apply]

variable {k : Type u} [Field k] {S Y X : Scheme.{u}} {p : ℕ}

@[expose] def BoundedAt [IsIntegral S] [IsNoetherian S] (μ : S ⟶ Y)
    (D : SchemeWeilDivisor S) (d : Derivation ℤ S.functionField S.functionField) : Prop :=
  ∀ i : CodimensionOnePoint S, ¬ IsClosed {μ (i : S)} →
    ∀ x ∈ localRing i, d x ≠ 0 → 0 ≤ S.ord (d x) (i : S) + D i

section

variable [IsIntegral S] [IsNoetherian S] [IsIntegral Y] [IsNormalScheme Y]
  [IsNoetherian Y] (μ : S ⟶ Y) [IsModification μ] [S.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [μ.IsOver (Spec (.of k))]

theorem lift_derivation (s : RegularSurface k S) {D : SchemeWeilDivisor Y}
    {d : Derivation ℤ Y.functionField Y.functionField}
    (bound : ∀ (i : CodimensionOnePoint Y) (v : Y.functionField), v ∈ localRing i → d v ≠ 0 →
      0 ≤ Y.ord (d v) (i : Y) + D i)
    {a : k} (ne : d (algebraMap k Y.functionField a) ≠ 0) :
    ∃ δ : Derivation ℤ S.functionField S.functionField, δ (algebraMap k S.functionField a) ≠ 0 ∧
      BoundedAt μ (strict μ D) δ := by
  let e := RingEquiv.ofBijective μ.functionFieldMap.hom (Modification.bijective μ)
  refine ⟨transportDerivation e d, ?_, fun i nc x hx nz ↦ ?_⟩
  · rw [← μ.functionFieldMap_algebraMap k]
    change transportDerivation e d (e _) ≠ 0
    rw [transport_value]
    exact fun h ↦ ne (e.injective (h.trans (map_zero e).symm))
  obtain ⟨t, rfl⟩ := of_not_not (mt (closed_of_not_strict μ (Y ↘ Spec (.of k)) s.dimension i) nc)
  obtain ⟨v, rfl⟩ := e.surjective x
  rw [transport_value] at nz ⊢
  have reg : v ∈ localRing t := by
    rw [mem_localRing_iff, ← order_strict μ]
    exact regular_order _ hx
  rw [strict_coeff, show S.ord (e (d v)) (strictPrime μ t : S) = _ from order_strict μ t (d v)]
  exact bound t v reg (fun h ↦ nz (by rw [h, map_zero]))

end

variable [X.Over (Spec (.of k))] {h : RegularSurface k X} {ω : InvertibleSheaf X}

/-- The constant field upstairs has all the p-th roots needed below. -/
@[expose] def FullRoots (b : HeightCover k X p) : Prop :=
  (∀ a : k, ∃ c : b.F, c ^ p = (Spec.preimage b.v).hom a)

theorem ResolvedChange.bound_derivation [Fact p.Prime] [CharP k p]
    (m : ResolvedChange h p ω) (a : m.b.F) (out : let _ := h.integral
      algebraMap m.b.F m.b.Y.functionField a ∉ Set.range m.b.f.functionFieldMap.hom) :
    let _ := m.A.regular.integral
    let _ := m.A.regular.proper
    let _ := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
    ∃ δ : Derivation ℤ m.A.Y.functionField m.A.Y.functionField,
      δ (algebraMap m.b.F m.A.Y.functionField a) ≠ 0 ∧ BoundedAt m.A.σ m.delta δ := by
  intro _ _ _
  have hp := (Fact.out (p := p.Prime)).one_lt
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := m.A.regular.regularScheme
  have : m.A.σ.IsOver (Spec (.of m.b.F)) := ⟨m.A.comm⟩
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  let _ := m.b.f.functionFieldMap.hom.toAlgebra
  have := expChar_of_injective_algebraMap
    (algebraMap X.functionField m.b.Y.functionField).injective p
  obtain ⟨n, x, det⟩ := m.formula.determinant
  obtain ⟨d, ne, bounds⟩ := det.derivation hp m.b.generic
    (local_bases _ hp m.b.height det.dimension) (z := algebraMap m.b.F m.b.Y.functionField a) out
  obtain ⟨δ, nz, bound⟩ := lift_derivation m.A.σ m.A.regular (d := d.restrictScalars ℤ)
    bounds (a := a) ne
  refine ⟨δ, nz, fun i nc y hy ny ↦ (bound i nc y hy ny).trans (add_le_add le_rfl ?_)⟩
  rw [delta, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (m.cycle.strict.effective i)
    (by omega)) (m.cycle.effective i)

end Surfaces.Eff
