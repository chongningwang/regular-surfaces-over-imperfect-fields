/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ModelSurface
public import Surfaces.Eff.SectionNormal

/-! # Splitting the quotient family above a geometric section -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {A B C Z T P : Over S}
  {q : A ⊗ C ⟶ Z} {f : Z ⟶ B} {v : A ⟶ B}

/-- After adjoining a lift of the base point to A, the fiber is a copy of C. -/
theorem diagonal_fiber (sq : IsPullback q.left (fst A C).left f.left v.left)
    (a : T ⟶ P) (b : T ⟶ A) :
    IsPullback (lift (fst T C ≫ a) ((b ▷ C) ≫ q)).left (fst T C).left
      (P ◁ f).left (lift a (b ≫ v)).left := by
  apply IsPullback.of_right _ _ (Family.left_square P f).flip
  · rw [← Over.comp_left, lift_snd, ← Over.comp_left, lift_snd, Over.comp_left, Over.comp_left]
    exact (Family.right_square b C).paste_horiz sq
  · rw [← Over.comp_left, ← Over.comp_left]
    apply congrArg Over.Hom.left
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · have w : q ≫ f = fst A C ≫ v := Over.OverMorphism.ext sq.w
      simp only [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc, w,
        whiskerRight_fst_assoc]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {U V : Over (Spec (.of k))}

/-- A field-valued point above any chosen point of the base. -/
theorem lift_field_point (t : U ⟶ V) [Surjective t.left] (x : V.left) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (y : SpecOver k L ⟶ U)
      (p : Spec (.of L)), (y ≫ t).left p = x := by
  obtain ⟨z, rfl⟩ := t.left.surjective x
  let L := U.left.residueField z
  let r := U.left.fromSpecResidueField z
  let _ := (Spec.preimage (r ≫ U.hom)).hom.toAlgebra
  let y : SpecOver k L ⟶ U := Over.homMk r (Spec.map_preimage (r ≫ U.hom)).symm
  refine ⟨L, inferInstance, inferInstance, y, IsLocalRing.closedPoint L, ?_⟩
  change t.left (U.left.fromSpecResidueField z _) = _
  exact congrArg t.left (U.left.fromSpecResidueField_apply z _)

theorem specOver_map {L : Type u} [Field L] [Algebra k L]
    (a : SpecOver k L ⟶ SpecOver k K) : ∃ g : K →ₐ[k] L, specMap g = a := by
  have w : CommRingCat.ofHom (algebraMap k K) ≫ Spec.preimage a.left =
      CommRingCat.ofHom (algebraMap k L) := by
    erw [← Spec.map_inj, Spec.map_comp, Spec.map_preimage]
    exact Over.w a
  let g : K →ₐ[k] L :=
    { (Spec.preimage a.left).hom with commutes' := fun x ↦ ConcreteCategory.congr_hom w x }
  exact ⟨g, Over.OverMorphism.ext (Spec.map_preimage a.left)⟩

namespace Binary.Model

variable {n : ℕ} {M : Model k n}
  {A B Z : Over (Spec (.of k))} {v : A ⟶ B} {d : PointAction (Mu.group k n) A}
  {q : A ⊗ M.data.obj ⟶ Z} {f : Z ⟶ B}

/-- The descended section contains a singular point on a split geometric
fiber over every point of the base, in particular the generic point. -/
theorem singular_section (h : FiniteTorsor (H := Mu.group k n) d v)
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) d M.weights.action) q)
    (sq : IsPullback q.left (fst A M.data.obj).left f.left v.left) :
    let P := SpecOver k (AlgebraicClosure k)
    ∃ σ : P ⊗ B ⟶ P ⊗ Z, σ ≫ P ◁ f = 𝟙 _ ∧
      ∀ x : (P ⊗ B).left, ∃ (F T : Scheme.{u}) (_ : TauCeti.AlgebraicGeometry.IsRegular T)
        (a : F ⟶ (P ⊗ Z).left) (p : F ⟶ T) (b : T ⟶ (P ⊗ B).left),
        IsPullback a p (P ◁ f).left b ∧
          ∃ z : F, a z = σ.left x ∧ ¬ IsRegularLocalRing (F.presheaf.stalk z) := by
  intro P
  obtain ⟨c, hc⟩ := M.center
  obtain ⟨σ, hs, eq⟩ := FiniteTorsor.fixed_section (H := Mu.group k n) h g
    (Over.OverMorphism.ext sq.w)
    (M.data.atChart 0 c) (fun s a ↦ hc.fixed s a)
  refine ⟨σ, hs, ?_⟩
  intro x
  have := (h.prod_left P).surjective
  obtain ⟨L, _, _, y, p, hy⟩ := lift_field_point (P ◁ v) x
  let T := SpecOver k L
  let a := y ≫ fst P A
  let b := y ≫ snd P A
  have w : lift a (b ≫ v) = y ≫ P ◁ v := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [a, b]
  obtain ⟨i, hi⟩ := specOver_map a
  let z := lift (𝟙 T) (specMap i ≫ M.data.atChart 0 c)
  refine ⟨_, T.left, isRegular_Spec (.of L), _, _, _, diagonal_fiber sq a b,
    z.left p, ?_, hc.singular i p⟩
  have e : z ≫ lift (fst T M.data.obj ≫ a) ((b ▷ M.data.obj) ≫ q) = (y ≫ P ◁ v) ≫ σ := by
    rw [← w, eq a b, comp_lift]
    have j : z ≫ b ▷ M.data.obj = lift b (a ≫ M.data.atChart 0 c) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [z, hi]
    rw [← Category.assoc z, ← Category.assoc z, j]
    simp [z]
  exact (congrArg (fun r ↦ r.left p) e).trans (congrArg σ.left hy)

end Binary.Model

end Surfaces.Eff
