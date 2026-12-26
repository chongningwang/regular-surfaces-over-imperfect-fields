/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupRegular

/-! # Counting points where a colength bound still needs to drop -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Eff.QuadraticTransform

universe u

variable {Y : Scheme.{u}}

/-- The remaining base points. -/
@[expose] def badSet (I : Y.IdealSheafData) : Set Y :=
  {y | ¬ (I.stalkIdeal y).IsPrincipal}

/-- Those base points where the bound n has not yet been attained. -/
@[expose] def pending (I : Y.IdealSheafData) (n : ℕ) : Set Y :=
  {y | y ∈ badSet I ∧ ¬ Bound (I.stalkIdeal y) n}

structure Stage (I : Y.IdealSheafData) (n : ℕ) : Prop where
  finite : (badSet I).Finite
  closed : ∀ y ∈ badSet I, IsClosed {y}
  regular : ∀ y ∈ badSet I, IsRegularLocalRing (Y.presheaf.stalk y)
  dim : ∀ y ∈ badSet I, ringKrullDim (Y.presheaf.stalk y) = 2
  bound : ∀ y ∈ badSet I, Bound (I.stalkIdeal y) n

variable {I : Y.IdealSheafData} {n : ℕ}

theorem Stage.lower (s : Stage I (n + 1)) (empty : ¬ (pending I n).Nonempty) :
    Stage I n :=
  ⟨s.finite, s.closed, s.regular, s.dim,
    fun y hy ↦ Classical.byContradiction fun h ↦ empty ⟨y, hy, h⟩⟩

private theorem bad_image {X : Scheme.{u}} (g : X ⟶ Y) {w : X}
    (h : w ∈ badSet (I.comap g)) : g w ∈ badSet I := by
  intro pr
  apply h
  rw [Scheme.IdealSheafData.stalkIdeal_comap]
  infer_instance

/-- Blow up one pending point. All new base points already satisfy the
lower bound, and all other points are unchanged. -/
theorem Stage.advance (s : Stage I (n + 1)) {y : Y} (hy : y ∈ pending I n) :
    let g := (Y.fromSpecResidueField y).ker.blowupToBase
    Stage (I.comap g) (n + 1) ∧ (pending (I.comap g) n).ncard < (pending I n).ncard := by
  intro g
  have cl := s.closed y hy.1
  have := s.regular y hy.1
  have dim := s.dim y hy.1
  obtain ⟨fin, drop⟩ := point_drop y cl dim (s.bound y hy.1) hy.1
  obtain ⟨inj, iso⟩ := off_center y cl
  have outside (w) (hw : g w ≠ y) :
      Function.Bijective (g.stalkMap w).hom := by
    have := iso w hw
    exact ConcreteCategory.bijective_of_isIso (g.stalkMap w)
  have less (w) (hw : w ∈ pending (I.comap g) n) : g w ≠ y :=
    fun e ↦ hw.2 (drop w ⟨e, hw.1⟩).2
  have maps (w) (hw : w ∈ pending (I.comap g) n) : g w ∈ pending I n \ {y} := by
    refine ⟨⟨bad_image g hw.1, fun h ↦ hw.2 ?_⟩, less w hw⟩
    rw [Scheme.IdealSheafData.stalkIdeal_comap]
    exact h.map_bijective _ (outside w (less w hw))
  have f : (pending I n).Finite := s.finite.subset (fun _ h ↦ h.1)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, lt_of_le_of_lt
    (Set.ncard_le_ncard_of_injOn g maps (inj.mono (fun w hw ↦ less w hw)) f.sdiff)
    (Set.ncard_sdiff_singleton_lt_of_mem hy f)⟩
  · have other : {w | w ∈ badSet (I.comap g) ∧ g w ≠ y}.Finite :=
      Set.Finite.of_injOn (f := g) (fun _ h ↦ bad_image g h.1)
        (inj.mono fun _ h ↦ h.2) s.finite
    apply (fin.union other).subset
    intro w h
    by_cases e : g w = y
    · exact Or.inl ⟨e, h⟩
    exact Or.inr ⟨h, e⟩
  · intro w hw
    by_cases e : g w = y
    · exact (drop w ⟨e, hw⟩).1
    have eq : g ⁻¹' {g w} = ({w} : Set _) := by
      ext v
      exact ⟨fun h ↦ inj (show g v ≠ y from fun a ↦ e ((show g v = g w from h).symm.trans a))
        e h, by rintro rfl; rfl⟩
    rw [← eq]
    exact (s.closed _ (bad_image g hw)).preimage g.continuous
  · intro w hw
    by_cases e : g w = y
    · exact (fibre_center y cl dim I w ⟨e, hw⟩).1
    have := s.regular _ (bad_image g hw)
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective _ (outside w e))
  · intro w hw
    by_cases e : g w = y
    · exact (fibre_center y cl dim I w ⟨e, hw⟩).2
    exact (RingEquiv.ofBijective _ (outside w e)).ringKrullDim.symm.trans
      (s.dim _ (bad_image g hw))
  · intro w hw
    by_cases e : g w = y
    · obtain ⟨a, J, eq, bound⟩ := (drop w ⟨e, hw⟩).2
      exact ⟨a, J, eq, bound.trans (by exact_mod_cast Nat.le_succ n)⟩
    rw [Scheme.IdealSheafData.stalkIdeal_comap]
    exact (s.bound _ (bad_image g hw)).map_bijective _ (outside w e)

end Surfaces.Eff.QuadraticTransform
