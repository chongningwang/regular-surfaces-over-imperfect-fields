/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Local
public import Surfaces.Red.Kummer.Descent.Trivialize
public import Surfaces.Red.Kummer.Descent.Sigma

/-! # The Picard group computes degree-one étale cohomology of the units -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red

universe u

namespace Kummer

open CategoryTheory.Sheaf

/-- A units torsor over an affine scheme has Zariski local sections, by faithfully
flat descent from a single affine étale cover. -/
theorem spec_open_sections (R : CommRingCat.{u}) (P : Torsor (scalars (Spec R))) :
    ∃ 𝒰 : (Spec R).OpenCover.{u}, ∀ i, Nonempty (P.sheaf.obj.obj (op (Over.mk (𝒰.f i)))) := by
  obtain ⟨B, φ, he, hs, s⟩ := spec_section P
  obtain ⟨L, ⟨e⟩⟩ := frames_of_cover P (fun _ : PUnit.{u + 1} ↦ Spec.map φ)
    (singleton_cover (Spec.map φ)) (fun _ ↦ s) (realized_spec φ)
  exact open_sections_of_frames P L e

variable (S : Scheme.{u})

/-- Every étale units torsor is the frame torsor of a line bundle. -/
theorem frameDescent : FrameDescent S := by
  intro P
  obtain ⟨𝒰, sec⟩ := open_sections_of_affine P spec_open_sections
  exact frames_of_cover P 𝒰.f (zariskiTopology_le_etaleTopology _
    𝒰.mem_grothendieckTopology) sec (realized_openCover 𝒰)

/-- The Picard group of a scheme is H¹ of the units on its big étale site. -/
def etalePicard : PicardComparison S := picardComparison S (frameDescent S)

@[simp] theorem etalePicard_apply (x : LineBundleClass S) :
    etalePicard S x = picardHom S x := by
  unfold etalePicard
  rfl

theorem picardHom_surjective : Function.Surjective (picardHom S) :=
  picardHom_surjective_of_descent S (frameDescent S)

end Kummer

open Kummer

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [CharP k p]

/-- The Kummer reduction for numerical finiteness now requires only H² finiteness. -/
theorem geometric_squares_of_finite_H2
    (fin : ∀ (S : Scheme.{u}) [IsIntegral S] [IsNormalScheme S]
      (f : S ⟶ Spec (.of (AlgebraicClosure k))) [IsProper f],
      IsUnit (2 : Γ(S, ⊤)) → Finite (H2 S)) :
    7 ≤ p → ∀ h : RegularSurface k X, GeometricSquares h :=
  geometric_squares_of_etale (fun S _ _ _ _ ↦ ⟨etalePicard S⟩) fin

end Surfaces.Red
