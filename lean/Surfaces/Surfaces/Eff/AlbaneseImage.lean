/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NegativeAlternative

/-! # The characteristic restriction and the dimension of the Albanese image

Only the existence of a negative ruling is used here. Neither
the normal-bundle argument nor the classification of torsion is needed.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X P : Scheme.{u}} [X.Over (Spec (.of k))] {p : ℕ}
  [Fact p.Prime] [CharP k p] {ω : InvertibleSheaf X} (th : SurfaceInputs.{u} p)
  (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))

include th h can num

theorem caseB_characteristic (nn : ¬ GeomNormal k X) (nt : ¬ TrivialAlbanese k X) :
    p = 2 ∨ p = 3 := by
  obtain ⟨m⟩ := resolved_change (th.normality k) th.resolution h can num nn
  have := m.b.characteristic
  have := m.A.regular.integral
  have hp := (Fact.out (p := p.Prime)).one_lt
  obtain ⟨r⟩ := m.ruling (th.alternative _) hp nt
  exact r.positive_char h m.b.v m.square nt m.cycle hp

theorem caseB_exclusion (nn : ¬ GeomNormal k X) (large : 5 ≤ p) :
    TrivialAlbanese k X := by
  by_contra nt
  have := caseB_characteristic th h can num nn nt
  omega

theorem caseB_image (nn : ¬ GeomNormal k X) {π : P ⟶ Spec (.of k)} {a : X ⟶ P}
    (pa : ParaAbelian k π) (over : a ≫ π = X ↘ Spec (.of k))
    (nc : ¬ (Set.range a).Subsingleton) : topologicalKrullDim (Set.range a) = 1 := by
  obtain ⟨m⟩ := resolved_change (th.normality k) th.resolution h can num nn
  have := m.b.characteristic
  have := m.A.regular.integral
  have hp := (Fact.out (p := p.Prime)).one_lt
  obtain ⟨r⟩ := m.ruling (th.alternative _) hp (fun t ↦ nc (t.constant pa over))
  exact (r.images h m.b.v m.square m.cycle.theory pa over nc).1

theorem normal_of_maximal_image {π : P ⟶ Spec (.of k)} {a : X ⟶ P}
    (pa : ParaAbelian k π) (over : a ≫ π = X ↘ Spec (.of k))
    (two : topologicalKrullDim (Set.range a) = 2) : GeomNormal k X := by
  by_contra nn
  have nc : ¬ (Set.range a).Subsingleton := by
    intro sub
    have := h.integral
    have : IrreducibleSpace (Set.range a) :=
      isIrreducible_iff_irreducibleSpace.mp (by
        simpa only [Set.image_univ] using
          (IrreducibleSpace.isIrreducible_univ X).image a a.continuous.continuousOn)
    have : Nonempty (TopologicalSpace.IrreducibleCloseds (Set.range a)) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
    have : topologicalKrullDim (Set.range a) = 0 := by
      rw [TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton, Set.subsingleton_coe]
      exact sub
    rw [two] at this
    norm_num at this
  rw [caseB_image th h can num nn pa over nc] at two
  norm_num at two

end Surfaces.Eff
