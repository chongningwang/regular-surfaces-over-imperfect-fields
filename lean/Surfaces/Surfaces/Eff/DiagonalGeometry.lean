/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DiagonalFiber
public import Surfaces.Eff.Albanese

/-! # The two geometric conditions of Case B for the diagonal quotient -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {A B Z : Over (Spec (.of k))}

private theorem field_square (K : Type u) [Field K] [Algebra k K] (Z : Over (Spec (.of k))) :
    IsPullback (snd (SpecOver k K) Z).left (fst (SpecOver k K) Z).left
      Z.hom (Spec.algebraMap k K) := (IsPullback.of_hasPullback _ _).flip

private theorem field_dimension (K : Type u) [Field K] [Algebra k K] (Z : Over (Spec (.of k)))
    [IsProper Z.hom] :
    topologicalKrullDim (SpecOver k K ⊗ Z).left = topologicalKrullDim Z.left :=
  (field_square K Z).isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    (topologicalKrullDim_pullback_Spec_map_of_field (L := K) _)

namespace Binary.Model

variable {n : ℕ} {M : Model k n} {v : A ⟶ B} {d : PointAction (Mu.group k n) A}
  {q : A ⊗ M.data.obj ⟶ Z} {f : Z ⟶ B}

/-- A fixed singular point rules out geometric normality even when the
acting group has infinitesimal stabilizers. -/
theorem nonnormal (h : FiniteTorsor (H := Mu.group k n) d v)
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) d M.weights.action) q)
    (sq : IsPullback q.left (fst A M.data.obj).left f.left v.left)
    [IsProper B.hom] [Smooth B.hom] [GeometricallyIntegral B.hom]
    (db : topologicalKrullDim B.left = 1) (hz : SurfaceOver Z) :
    ¬ geometrically IsNormalScheme Z.hom := by
  let K := AlgebraicClosure k
  let P := SpecOver k K
  let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
  change RegularSurface k Z.left at hz
  have : IsProper Z.hom := hz.proper
  let _ : (P ⊗ B).left.Over (Spec (.of K)) := ⟨(fst P B).left⟩
  let _ : (P ⊗ Z).left.Over (Spec (.of K)) := ⟨(fst P Z).left⟩
  have py : IsProper ((P ⊗ Z).left ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (field_square K Z) inferInstance
  have pb : IsProper ((P ⊗ B).left ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (field_square K B) inferInstance
  have sm : Smooth (fst P B).left :=
    MorphismProperty.of_isPullback (field_square K B) inferInstance
  have : TauCeti.AlgebraicGeometry.IsRegular P.left := isRegular_Spec (.of K)
  have := TauCeti.AlgebraicGeometry.IsRegular.of_smooth (fst P B).left
  have : IrreducibleSpace (P ⊗ Z).left :=
    hz.irreducible.geometrically_irreducibleSpace _ _ _ (field_square K Z)
  have : IsIntegral (P ⊗ B).left :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (field_square K B)
  have := LocallyOfFiniteType.isLocallyNoetherian ((P ⊗ B).left ↘ Spec (.of K))
  have pc : IsProper ((P ◁ f).left ≫ (fst P B).left) := by
    rw [← Over.comp_left, whiskerLeft_fst]
    exact py
  have : IsProper (fst P B).left := pb
  have := IsProper.of_comp (P ◁ f).left (fst P B).left
  obtain ⟨σ, hs, split⟩ := singular_section h g sq
  obtain ⟨F, T, _, a, p, b, w, z, ez, bad⟩ := split (genericPoint (P ⊗ B).left)
  intro normal
  have := normal _ _ _ (field_square K Z)
  exact nonnormal_of_singular_section K ((field_dimension K Z).trans hz.dimension)
    ((field_dimension K B).trans db) (congrArg Over.Hom.left hs) w z ez bad this

theorem projection_surjective (h : FiniteTorsor (H := Mu.group k n) d v)
    (sq : IsPullback q.left (fst A M.data.obj).left f.left v.left) :
    Surjective f.left := by
  have : Nonempty M.data.obj.left := by
    have := M.regular.curve
    exact inferInstanceAs (Nonempty M.data.curve)
  have : Surjective M.data.obj.hom := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective (fst A M.data.obj).left := by rw [Over.fst_left]; infer_instance
  have := h.surjective
  have sur : Surjective (q.left ≫ f.left) := by rw [sq.w]; infer_instance
  exact Surjective.of_comp q.left _

/-- Projection onto the elliptic quotient detects the nontrivial Albanese. -/
theorem nontrivial (sur : Surjective f.left)
    (t : ParaAbelian k B.hom) (db : topologicalKrullDim B.left = 1) :
    let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
    ¬ TrivialAlbanese k Z.left := by
  intro inst tr
  have sub := tr.constant t (Over.w f)
  have : Subsingleton B.left := by
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := f.left.surjective x
    obtain ⟨b, rfl⟩ := f.left.surjective y
    exact sub ⟨a, rfl⟩ ⟨b, rfl⟩
  have := t.irreducible
  have z : topologicalKrullDim B.left = 0 :=
    TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr inferInstance
  rw [db] at z
  exact one_ne_zero z

end Binary.Model

end Surfaces.Eff
