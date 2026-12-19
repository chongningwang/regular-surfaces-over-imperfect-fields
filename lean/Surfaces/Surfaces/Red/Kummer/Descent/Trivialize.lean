/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Realize
public import Surfaces.Red.Kummer.Descent.Restriction

/-! # From effective cocycles to local sections on Zariski covers -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red.Kummer

universe u


open CategoryTheory.Sheaf

variable {S : Scheme.{u}} (P : Torsor (scalars S))

/-- Covering families on a scheme cover the terminal object of the big site. -/
theorem covers_terminal {I : Type u} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (h : Sieve.ofArrows X f ∈ etaleTopology S) :
    (etaleTopology.over S).CoversTop (fun i ↦ Over.mk (f i)) := by
  rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ _ Over.mkIdTerminal,
    GrothendieckTopology.mem_over_iff]
  apply etaleTopology.superset_covering _ h
  rintro Y _ ⟨Z, a, _, ⟨i⟩, rfl⟩
  rw [Sieve.overEquiv_iff]
  exact ⟨i, ⟨Over.homMk a (Category.comp_id _).symm⟩⟩

/-- On a cover supporting local sections, realizing their cocycle suffices. -/
theorem frames_of_cover {I : Type u} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (h : Sieve.ofArrows X f ∈ etaleTopology S)
    (sec : ∀ i, Nonempty (P.sheaf.obj.obj (op (Over.mk (f i)))))
    (eff : ∀ c, Realized f c) :
    ∃ L : InvertibleSheaf S,
      Nonempty (frameTorsor L.obj etale_le_fpqc zariskiTopology_le_etaleTopology ≅ P) := by
  let p := fun i ↦ (sec i).some
  obtain ⟨L, x, eq⟩ := eff (transition P (U := fun i ↦ Over.mk (f i)) p)
  exact ⟨L, iso_of_transition _ x P p eq (covers_terminal f h)⟩

/-- The frames of a line bundle admit Zariski local sections. -/
theorem open_sections_of_frames (L : InvertibleSheaf S)
    (e : frameTorsor L.obj etale_le_fpqc zariskiTopology_le_etaleTopology ≅ P) :
    ∃ 𝒰 : S.OpenCover.{u}, ∀ i, Nonempty (P.sheaf.obj.obj (op (Over.mk (𝒰.f i)))) := by
  obtain ⟨ι, W, hW, he⟩ := SheafOfModules.isInvertible_iff_exists_isOpenCover.mp L.property
  refine ⟨S.openCoverOfIsOpenCover W hW, fun i ↦ ?_⟩
  let T := Over.mk (W i).ι
  have h : Nonempty ((frameSheaf L.obj etale_le_fpqc).obj.obj (op T)) :=
    (nonempty_frameSheaf_obj_iff L.obj T).mpr
      ⟨(he i).some ≪≫ (restrictFunctorIsoPullback (W i).ι).app L.obj⟩
  exact h.map (e.hom.hom.hom.app (op T))

/-- Zariski local sections on affine charts give Zariski local sections on the base. -/
theorem open_sections_of_affine
    (h : ∀ (R : CommRingCat.{u}) (Q : Torsor (scalars (Spec R))),
      ∃ 𝒰 : (Spec R).OpenCover.{u}, ∀ i, Nonempty (Q.sheaf.obj.obj (op (Over.mk (𝒰.f i))))) :
    ∃ 𝒰 : S.OpenCover.{u}, ∀ i, Nonempty (P.sheaf.obj.obj (op (Over.mk (𝒰.f i)))) := by
  let 𝒱 := S.affineOpenCover
  choose 𝒲 sec using fun i ↦ h (𝒱.X i) (restrictTorsor P (𝒱.f i))
  refine ⟨𝒱.openCover.bind 𝒲, ?_⟩
  rintro ⟨i, j⟩
  exact (restrict_sections P (𝒱.f i) (Over.mk ((𝒲 i).f j))).mp (sec i j)

theorem singleton_cover {T : Scheme.{u}} (g : T ⟶ S) [Etale g] [Surjective g] :
    Sieve.ofArrows _ (fun _ : PUnit.{u + 1} ↦ g) ∈ etaleTopology S := by
  let 𝒰 : S.Cover.{u} (precoverage @Etale) :=
    Cover.mkOfCovers PUnit (fun _ ↦ T) (fun _ ↦ g)
      (fun x ↦ ⟨PUnit.unit, g.surjective x⟩) (fun _ ↦ inferInstance)
  exact 𝒰.mem_grothendieckTopology

end Surfaces.Red.Kummer
