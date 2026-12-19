/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootConstants

/-! # The full first root field when Frobenius is finite

Use the ground field itself with scalar map Frobenius. Its reverse
height-one map gives exact constants on the normalized change.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p] {ω : InvertibleSheaf X}

theorem full_cover (fin : (frobenius k p).Finite) (test : RootNormality k p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (nn : ¬ GeomNormal k X) :
    ∃ (b : HeightCover k X p) (C : SchemeWeilDivisor b.Y),
      CoverFormula h b (mk ω) C ∧ FullRoots b ∧ Nonempty (b.F ≃+* k) := by
  have hp := (Fact.out : p.Prime).one_lt
  have := h.integral
  have := h.proper
  let N : Root k X p := h.normalizedChange k (frobeniusBase k p)
  have := N.integral
  have := N.normal
  have := N.finite
  have := N.universal h
  let _ := N.over
  have : IsProper N.base := N.proper
  have : IsFinite (frobeniusBase k p) := (IsFinite.SpecMap_iff _).mpr fin
  have : IsFinite N.map := by unfold Root.map; infer_instance
  have := isNoetherian_of_finiteType N.base
  have comm : N.map ≫ (X ↘ Spec (.of k)) = N.base ≫ frobeniusBase k p := by
    exact N.comm.trans (congrArg (N.base ≫ ·) Root.frobenius_spec.symm)
  let b : HeightCover k X p :=
    ⟨k, inferInstance, frobeniusBase k p, inferInstance, N.Y, N.over, N.integral, N.normal,
      N.proper, N.constants h, N.map, inferInstance, inferInstance,
      (Frobenius.normalized_height h N (by omega)).2, comm⟩
  have full : FullRoots b := by
    intro a
    refine ⟨a, ?_⟩
    change a ^ p = (Spec.preimage (Spec.map (CommRingCat.ofHom (frobenius k p)))).hom a
    rw [Spec.preimage_map]
    rfl
  let _ : Algebra k k := (frobenius k p).toAlgebra
  have w : Witness h p k := by
    refine ⟨RingHom.finite_algebraMap.mp fin, fun z ↦ ⟨z, rfl⟩,
      fun _ n ↦ nn (test hp _ n), fun bad red ↦ bad ?_⟩
    exact (frobenius_test hp _).mpr (extend_reduced_iff.mpr red)
  obtain ⟨C, form, det, mov⟩ := w.formula N can hp
  exact ⟨b, C, ⟨form, det, mov⟩, full, ⟨RingEquiv.refl k⟩⟩

theorem full_resolution (fin : (frobenius k p).Finite) (test : RootNormality k p)
    (th : ∀ (F : Type u) [Field F] [CharP F p], ResolutionTheory F)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) :
    ∃ m : ResolvedChange h p ω, FullRoots m.b ∧ Nonempty (m.b.F ≃+* k) := by
  obtain ⟨b, D, formula, full, e⟩ := full_cover fin test h can nn
  have := b.characteristic
  obtain ⟨A, Ω, K, E, min, canS, rep, c⟩ := formula.boundary.resolve (th b.F)
    (b.dimension h) (b.ample h) b.constants (b.pull h num)
  exact ⟨⟨b, D, formula, A, min, Ω, canS, K, rep, E, c⟩, full, e⟩

end Surfaces.Eff
