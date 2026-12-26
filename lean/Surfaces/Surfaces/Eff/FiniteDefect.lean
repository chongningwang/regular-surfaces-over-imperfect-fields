/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GlobalBound
public import Surfaces.Eff.IsolatedSections
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine

/-! # Removing the twist from the global bound on normal modifications -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y W : Scheme.{u}}

include k in
theorem noniso_finite [Y.Over (Spec (.of k))] [IsNoetherian Y]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsIntegral Y] [IsNormalScheme Y] [IsIntegral W]
    (π : W ⟶ Y) [IsModification π] (dim : topologicalKrullDim Y = 2) :
    (π.isoLocus : Set Y)ᶜ.Finite ∧ ∀ y ∉ π.isoLocus, IsClosed ({y} : Set Y) := by
  have pts (y : Y) (out : y ∉ π.isoLocus) : IsClosed ({y} : Set Y) := by
    have ng : y ≠ genericPoint Y := by
      obtain ⟨V, dense, _, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
      have : Nonempty V := dense.nonempty.to_subtype
      exact fun e ↦ out ((π.le_isoLocus_iff.mpr iso) (e.symm ▸ Scheme.genericPoint_mem V))
    by_contra nc
    have := IsNormalScheme.isDiscreteValuationRing_stalk y (prime_of_dimension_two k dim ng nc)
    obtain ⟨V, mem, iso⟩ := Modification.iso_near π y
    exact out ((π.le_isoLocus_iff.mpr iso) mem)
  refine ⟨?_, pts⟩
  obtain ⟨T, fin, closed, irr, cover⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      π.isoLocus.isOpen.isClosed_compl
  rw [cover]
  apply fin.sUnion
  intro t ht
  have g := (irr t ht).isGenericPoint_genericPoint (closed t ht)
  have c := pts _ (show _ ∈ (π.isoLocus : Set Y)ᶜ by
    rw [cover]; exact Set.mem_sUnion_of_mem g.mem ht)
  rw [← show closure _ = t from g, c.closure_eq]
  exact Set.finite_singleton _

theorem zero_on_iso (π : W ⟶ Y) (M : W.Modules) [M.IsQuasicoherent] :
    Limits.IsZero (((π.higherDirectImage 1).obj M).restrict π.isoLocus.ι) := by
  have := π.le_isoLocus_iff.mp (le_refl π.isoLocus)
  exact ((π.higherDirectImageRestrictIso π.isoLocus 1).app M).isZero_iff.mpr
    ((π ∣_ π.isoLocus).isZero_higherDirectImage_succ_of_isAffineHom
      (M.restrict (π ⁻¹ᵁ π.isoLocus).ι) 0)

theorem defect_untwist [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [IsIntegral Y] [IsNormalScheme Y] [IsIntegral W]
    (π : W ⟶ Y) [IsModification π] (dim : topologicalKrullDim Y = 2)
    (L : InvertibleSheaf Y) :
    Nonempty (Γ((π.higherDirectImage 1).obj (unit W), ⊤) ≃ₗ[k]
      Γ((π.higherDirectImage 1).obj ((pullback π).obj L.obj), ⊤)) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨fin, pts⟩ := noniso_finite (k := k) π dim
  refine isolated_comparison k _ fin pts (zero_on_iso π _) (zero_on_iso π _) ?_
  intro y _
  obtain ⟨ι, V, cov, triv⟩ := SheafOfModules.isInvertible_iff_exists_isOpenCover.mp L.property
  have m : y ∈ ⨆ i, V i := by rw [show iSup V = ⊤ from cov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp m
  refine ⟨V i, hi, fun A le ↦ ?_⟩
  let U := π ⁻¹ᵁ A
  have h : U ≤ π ⁻¹ᵁ V i := fun _ hx ↦ le hx
  let g := π.resLE _ _ h
  let a := (restrictPullbackIso π _ _ h).app L.obj ≪≫
    (pullback g).mapIso (triv i).some.symm ≪≫ pullbackObjUnitIso g ≪≫
    (restrictUnitIso U.ι).symm
  let e := π.higherDirectImageRestrictIso A 1
  exact ⟨e.app _ ≪≫ ((π ∣_ A).higherDirectImage 1).mapIso a.symm ≪≫ (e.app _).symm⟩

/-- A uniform bound for the dimension of global sections of the untwisted
first higher direct image, independent of the normal modification. -/
theorem HeightCover.global_bound [X.Over (Spec (.of k))] {p : ℕ} [Fact p.Prime] [CharP k p]
    (b : HeightCover k X p) (r : RegularSurface k X) :
    ∃ N : ℕ, ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z] (π : Z ⟶ b.Y)
      [IsModification π], let M := (π.higherDirectImage 1).obj (unit Z)
      FiniteDimensional b.F Γ(M, ⊤) ∧ Module.finrank b.F Γ(M, ⊤) ≤ N := by
  obtain ⟨L, bound⟩ := b.twisted_bound r
  refine ⟨Module.finrank b.F (Cohomology L.obj 2), ?_⟩
  intro Z _ _ π _ M
  obtain ⟨fin, le⟩ := bound π
  obtain ⟨e⟩ := defect_untwist (k := b.F) π (b.dimension r) L
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.le.trans le⟩

end Surfaces.Eff
