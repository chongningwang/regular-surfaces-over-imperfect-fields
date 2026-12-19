/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Cocycle
public import Surfaces.Red.Kummer.Picard.Homomorphism

/-! # Reducing the Picard comparison to descent of rank-one transition functions -/

public section
noncomputable section

open CategoryTheory Opposite CategoryTheory.Sheaf PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti.AlgebraicGeometry

namespace Surfaces.Red

universe u

namespace Kummer

variable {S : Scheme.{u}}

/-- Members of an étale covering family as objects of the big site. -/
abbrev chart (𝒰 : S.Cover.{u} (precoverage @Etale)) (i : 𝒰.I₀) : Over S :=
  Over.mk (𝒰.f i)

theorem charts_cover (𝒰 : S.Cover.{u} (precoverage @Etale)) :
    (etaleTopology.over S).CoversTop (chart 𝒰) := by
  rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ _ Over.mkIdTerminal,
    GrothendieckTopology.mem_over_iff]
  apply (mem_grothendieckTopology_iff (P := @Etale)).mpr
  refine ⟨𝒰, ?_⟩
  rintro _ _ ⟨i⟩
  rw [Sieve.overEquiv_iff]
  exact ⟨i, ⟨Over.homMk (𝟙 _) (by simp [chart])⟩⟩

/-- Every units torsor admits local sections over an étale cover by affines. -/
theorem affine_sections (P : Torsor (scalars S)) :
    ∃ 𝒰 : S.Cover.{u} (precoverage @Etale), (∀ i, IsAffine (𝒰.X i)) ∧
      ∀ i, Nonempty (P.sheaf.obj.obj (op (chart 𝒰 i))) := by
  have h := P.coversTop (Over.mk (𝟙 S))
  rw [GrothendieckTopology.mem_over_iff] at h
  obtain ⟨𝒱, h𝒱⟩ := (mem_grothendieckTopology_iff (P := @Etale)).mp h
  let 𝒰 : S.Cover.{u} (precoverage @Etale) := Cover.mkOfCovers
    (Σ i, (𝒱.X i).affineCover.I₀)
    (fun ij ↦ (𝒱.X ij.1).affineCover.X ij.2)
    (fun ij ↦ (𝒱.X ij.1).affineCover.f ij.2 ≫ 𝒱.f ij.1)
    (fun x ↦ by
      obtain ⟨i, y, rfl⟩ := ((presieve₀_mem_precoverage_iff (P := @Etale) _).mp 𝒱.mem₀).1 x
      obtain ⟨j, z, rfl⟩ := (𝒱.X i).affineCover.exists_eq y
      exact ⟨⟨i, j⟩, z, rfl⟩) (fun _ ↦ inferInstance)
  refine ⟨𝒰, fun ⟨i, j⟩ ↦ inferInstanceAs (IsAffine ((𝒱.X i).affineCover.X j)), ?_⟩
  rintro ⟨i, j⟩
  have hi := h𝒱 _ _ ⟨i⟩
  rw [Sieve.overEquiv_iff] at hi
  obtain ⟨⟨V, ⟨x⟩⟩, ⟨a⟩⟩ := hi
  let b : chart 𝒰 ⟨i, j⟩ ⟶ Over.mk (𝒱.f i ≫ 𝟙 S) :=
    Over.homMk ((𝒱.X i).affineCover.f j) (by
      exact congrArg ((𝒱.X i).affineCover.f j ≫ ·) (Category.comp_id (𝒱.f i)))
  exact ⟨P.sheaf.obj.map (b ≫ a).op x⟩

variable (S)

/-- Effectivity of rank-one transition functions on étale covers by affines.
The local frames are required to induce the given cocycle on all overlaps. -/
@[expose] def EffectiveUnits : Prop :=
  ∀ (𝒰 : S.Cover.{u} (precoverage @Etale)), (∀ i, IsAffine (𝒰.X i)) →
    ∀ c : OneCocycle (scalars S).obj (chart 𝒰),
      ∃ (L : InvertibleSheaf S) (x : ∀ i, Frame L (op (chart 𝒰 i))),
        transition (Modules.frameTorsor L.obj etale_le_fpqc zariskiTopology_le_etaleTopology)
          (U := chart 𝒰) x = c

theorem frameDescent_of_effective (h : EffectiveUnits S) : FrameDescent S := by
  intro P
  obtain ⟨𝒰, aff, sec⟩ := affine_sections P
  let p := fun i ↦ (sec i).some
  obtain ⟨L, x, eq⟩ := h 𝒰 aff (transition P (U := chart 𝒰) p)
  exact ⟨L, iso_of_transition _ x P p eq (charts_cover 𝒰)⟩

end Kummer

open Kummer

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [CharP k p]

/-- Étale inputs for the numerical part of the regular surface theorem. -/
theorem geometric_squares_of_effective_units
    (eff : ∀ (S : Scheme.{u}) [IsIntegral S] [IsNormalScheme S]
      (f : S ⟶ Spec (.of (AlgebraicClosure k))) [IsProper f], EffectiveUnits S)
    (fin : ∀ (S : Scheme.{u}) [IsIntegral S] [IsNormalScheme S]
      (f : S ⟶ Spec (.of (AlgebraicClosure k))) [IsProper f],
      IsUnit (2 : Γ(S, ⊤)) → Finite (H2 S)) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h :=
  geometric_squares_of_etale
    (fun S _ _ f _ ↦ ⟨picardComparison S (frameDescent_of_effective S (eff S f))⟩) fin

end Surfaces.Red
