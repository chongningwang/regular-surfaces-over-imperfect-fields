/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PolynomialOrder
public import Surfaces.Eff.CurveSpace

/-! # Matching a principal part up to a simple pole

On the genus-one base a positive divisor kills first cohomology.
Match an arbitrary rational function at a single closed point
modulo a simple pole, with no other poles.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Scheme.CartierDivisor

variable {k : Type u} [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))] [B.IsCurveOver k]
  [IsNoetherian B] [IsNormalScheme B]

theorem curve_parts (const : Function.Bijective (baseRingToGlobalSections k B))
    {W : SchemeWeilDivisor B} (high : 2 * (Scheme.genus k B : ℤ) - 2 < baseDegree k W) :
    PartsVanish (-W) := by
  let _ : ∀ t : CodimensionOnePoint B, IsDiscreteValuationRing (B.presheaf.stalk (t : B)) :=
    fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨Q, rfl, rep⟩ := curve_cartier k W
  obtain ⟨P, eq⟩ := mk_surjective Q.toLineBundleClass
  obtain ⟨iso⟩ := toLineBundleClass_eq_mk_iff.mp eq.symm
  let a := cohomologyBaseLinearEquivOfIso k (iso.symm ≪≫ Canonical.Normal.sheafIsoToWeilDivisor Q) 1
  rw [← rep, ← eq, eulerDegree_mk, Scheme.genus_def] at high
  have := InvertibleSheaf.subsingleton_cohomology_one_of_two_mul_genus_sub_two_lt_eulerDegree
    (Scheme.IsCurveOver.coheight_le_one (k := k)) (Scheme.IsCurveOver.isFunctionField (k := k))
    (exact_constants const) P high
  exact (parts_iff _).mp a.symm.toEquiv.subsingleton

theorem interpolate (const : Function.Bijective (baseRingToGlobalSections k B))
    (one : Scheme.genus k B = 1) (j : CodimensionOnePoint B) (w : B.functionField) :
    ∃ z : B.functionField, OrderGe j (-1) (z - w) ∧
      ∀ t : CodimensionOnePoint B, t ≠ j → OrderGe t 0 z := by
  classical
  have van := curve_parts const (W := primeDiv j) (by have := base_point_pos k j; omega)
  obtain ⟨P, ord⟩ := function_divisor w
  let s := P.support.erase j
  let Z := ⋃ t : s, ({(t.val : B)} : Set B)
  have closed : IsClosed Z := isClosed_iUnion_of_finite fun t ↦ codim_closed k t.val
  let U : B.Opens := ⟨Zᶜ, closed.isOpen_compl⟩
  let V : B.Opens := ⟨{(j : B)}ᶜ, (codim_closed k j).isOpen_compl⟩
  have mem : (j : B) ∈ U := by
    intro h
    obtain ⟨t, e⟩ := Set.mem_iUnion.mp h
    exact (Finset.mem_erase.mp t.property).1 (Subtype.ext (Eq.symm e))
  have good (t : CodimensionOnePoint B) (hu : (t : B) ∈ U) (hv : (t : B) ∈ V) :
      (-primeDiv j) t ≤ B.ord w (t : B) := by
    have ne : t ≠ j := fun e ↦ hv (congrArg Subtype.val e)
    have z : P t = 0 := Finsupp.notMem_support_iff.mp (fun ht ↦
      hu (Set.mem_iUnion.mpr ⟨⟨t, Finset.mem_erase.mpr ⟨ne, ht⟩⟩, rfl⟩))
    rw [Finsupp.neg_apply, primeDiv, Finsupp.single_eq_of_ne ne, neg_zero, ← ord, z]
  let A (x : B) := if x = j then U else V
  let a (x : B) := if x = j then w else 0
  have incl (x : B) : x ∈ A x := by
    by_cases e : x = j
    · subst x
      simpa only [A, ite_eq_left rfl] using mem
    simp only [A, ite_eq_right e]
    exact e
  have compat (x y) : HasOrder (A x ⊓ A y) (-primeDiv j) (a x - a y) := by
    by_cases hx : x = j <;> by_cases hy : y = j <;>
      simp only [A, a, hx, hy, ite_true, ite_false, sub_zero, zero_sub, sub_self, HasOrder]
    · exact fun h ↦ (h rfl).elim
    · exact fun _ t h ↦ good t h.1 h.2
    · exact fun _ t h ↦ by rw [Scheme.ord_neg]; exact good t h.2 h.1
    exact fun h ↦ (h rfl).elim
  obtain ⟨z, hz⟩ := van A incl a compat
  refine ⟨z, fun ne ↦ ?_, fun t nt nz ↦ ?_⟩
  · have e := hz j
    simp only [A, a, ite_eq_left rfl] at e
    simpa [primeDiv] using e ne j mem
  have e := hz t
  have nt' : (t : B) ≠ j := fun h ↦ nt (Subtype.ext h)
  simp only [A, a, ite_eq_right nt', sub_zero] at e
  simpa only [Finsupp.neg_apply, primeDiv, Finsupp.single_eq_of_ne nt, neg_zero]
    using e nz t nt'

end Surfaces.Eff
