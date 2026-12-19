/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberAlbanese
public import Surfaces.Eff.FiberCanonical

/-! # Numerical and Albanese consequences of a negative ruling
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

/-- A fibration over a projective regular curve with negative canonical
degree on the general fiber. The degree, line bundle descent, and the
behavior of maps to para-abelian varieties are consequences. -/
structure NegativeRuling (k : Type u) [Field k] (S : Scheme.{u}) [S.Over (Spec (.of k))]
    (K : SchemeWeilDivisor S) where
  B : Scheme.{u}
  over : B.Over (Spec (.of k))
  curve : let _ := over; B.IsCurveOver k
  normal : IsNormalScheme B
  ample : ∃ L : LineBundleClass B, L.IsAmple
  g : S ⟶ B
  base : let _ := over; g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k)
  contraction : IsContraction g
  connected : ∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b})
  negative : let _ := over; let _ := curve; fiberDegree g K < 0

namespace NegativeRuling

variable {k l : Type u} [Field k] [Field l] {S P : Scheme.{u}} [S.Over (Spec (.of k))]
  {h : RegularSurface k S} {K : SchemeWeilDivisor S} (r : NegativeRuling k S K)
  (th : h.SerreTheory K)

instance : r.B.Over (Spec (.of k)) := r.over
instance : r.B.IsCurveOver k := r.curve
instance : IsNormalScheme r.B := r.normal
instance : IsContraction r.g := r.contraction

include th

theorem degree : fiberDegree r.g K = -2 :=
  canonical_fiber_degree h r.base th r.negative r.connected

theorem descent {L : LineBundleClass S} (num : NumTrivial k S L) :
    ∃ M, L = pullback r.g M :=
  conic_descent h r.base th (r.degree th) r.connected r.ample num

variable {a : S ⟶ P} [UniversallyClosed a] {π : P ⟶ Spec (.of l)}
  (pa : ParaAbelian l π) (v : Spec (.of k) ⟶ Spec (.of l))
  (comm : a ≫ π = (S ↘ Spec (.of k)) ≫ v)

include pa comm

theorem image {i : CodimensionOnePoint S} (dom : IsDominant (onPrime r.g i)) :
    Set.range (onPrime a i) = Set.range a :=
  horizontal_range r.base th r.negative pa v comm r.connected dom

include r in
theorem image_dimension (nc : ¬ (Set.range a).Subsingleton) :
    topologicalKrullDim (Set.range a) = 1 := by
  have := h.integral
  have : IrreducibleSpace (Set.range a) :=
    isIrreducible_iff_irreducibleSpace.mp (by
      simpa only [Set.image_univ] using
        (IrreducibleSpace.isIrreducible_univ S).image a a.continuous.continuousOn)
  have : Nonempty (TopologicalSpace.IrreducibleCloseds (Set.range a)) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  have ne : topologicalKrullDim (Set.range a) ≠ 0 := by
    rw [Ne, TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton, Set.subsingleton_coe]
    exact nc
  refine le_antisymm ?_ ((WithBot.one_le_iff_pos _).mpr
    ((show 0 ≤ topologicalKrullDim (Set.range a) from Order.krullDim_nonneg).lt_of_ne ne.symm))
  have ex : ∃ i : CodimensionOnePoint S, IsDominant (onPrime r.g i) := by
    by_contra! nothing
    exact r.negative.ne (fiberDegree_vertical r.g fun i _ ↦ nothing i)
  obtain ⟨i, hi⟩ := ex
  rw [← r.image th pa v comm hi]
  let q := onPrime a i
  have : QuasiSober (Set.range q) :=
    q.isClosedMap.isClosed_range.isClosedEmbedding_subtypeVal.quasiSober
  have cl := q.isClosedMap.codRestrict (s := Set.range q) (fun x ↦ Set.mem_range_self x)
  have surj : Function.Surjective
      (Set.codRestrict q (Set.range q) (fun x ↦ Set.mem_range_self x)) :=
    fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  exact (cl.specializingMap.topologicalKrullDim_le_of_surjective surj).trans (h.curveDim i).le

end NegativeRuling

end Surfaces.Eff
