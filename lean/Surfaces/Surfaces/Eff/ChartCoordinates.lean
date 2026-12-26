/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineTest

/-! # Coordinate changes between two marked charts over an affine test -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open Algebra.TensorProduct

namespace Surfaces.Eff.AffineTest

universe u

variable {k A R S : Type u} [Field k] [CommRing A] [Algebra k A]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {X Y T W H : Over (Spec (.of k))} {q : Y ⟶ X} {x : T ⟶ Y} {z z' : T ⟶ SpecOver k A}

abbrev base (k R A : Type u) [Field k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A] :=
  specMap (includeLeft : R →ₐ[k] R ⊗[k] A)

abbrev variablePoint (k R A : Type u) [Field k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] := specMap (includeRight : A →ₐ[k] R ⊗[k] A)

abbrev coord (C : SplitChart q x z) (a : SpecOver k R ⟶ T) :=
  C.send (base k R A ≫ a) (variablePoint k R A)

theorem coord_ext (C : SplitChart q x z) (a : SpecOver k R ⟶ T)
    {f g : R ⊗[k] A →ₐ[k] S} (hb : f.comp includeLeft = g.comp includeLeft)
    (h : specMap f ≫ coord C a = specMap g ≫ coord C a) : f = g := by
  have e : specMap f ≫ base k R A = specMap g ≫ base k R A := by
    rw [base, specMap_comp, specMap_comp, hb]
  rw [coord, C.natural, C.natural, ← Category.assoc, ← Category.assoc (specMap g), e] at h
  have eq := (C.complete _ _ (C.over _ _)).unique h rfl
  rw [variablePoint, specMap_comp, specMap_comp] at eq
  exact Algebra.TensorProduct.ext hb (faithful eq)

abbrev ringMap (g : R ⊗[k] A →ₐ[R] R ⊗[k] A) := g.restrictScalars k

theorem left (g : R ⊗[k] A →ₐ[R] R ⊗[k] A) :
    (ringMap g).comp includeLeft = includeLeft := AlgHom.ext g.commutes

theorem over_base (g : R ⊗[k] A →ₐ[R] R ⊗[k] A) :
    specMap (ringMap g) ≫ base k R A = base k R A := by
  rw [base, specMap_comp, left]

theorem on_point (g : R ⊗[k] A →ₐ[R] R ⊗[k] A) (p : A →ₐ[k] R ⊗[k] A)
    (e : ∀ v, g (1 ⊗ₜ[k] v) = p v) :
    specMap (ringMap g) ≫ variablePoint k R A = specMap p := by
  rw [variablePoint, specMap_comp]
  exact congrArg specMap (AlgHom.ext e)

theorem substitution (C : SplitChart q x z) (a : SpecOver k R ⟶ T)
    (g : R ⊗[k] A →ₐ[R] R ⊗[k] A) (p : A →ₐ[k] R ⊗[k] A) (e : ∀ v, g (1 ⊗ₜ[k] v) = p v) :
    specMap (ringMap g) ≫ coord C a = C.send (base k R A ≫ a) (specMap p) := by
  rw [coord, C.natural, ← Category.assoc, over_base, on_point g p e]

theorem exists_change (C : SplitChart q x z) (D : SplitChart q x z') (a : SpecOver k R ⟶ T) :
    ∃ g : R ⊗[k] A →ₐ[R] R ⊗[k] A, specMap (ringMap g) ≫ coord C a = coord D a := by
  obtain ⟨b, hb, -⟩ := C.complete (base k R A ≫ a) (coord D a) (D.over _ _)
  obtain ⟨p, rfl⟩ := full b
  let g : R ⊗[k] A →ₐ[R] R ⊗[k] A :=
    Algebra.TensorProduct.lift (Algebra.ofId R _) p fun _ _ ↦ Commute.all _ _
  exact ⟨g, (substitution C a g p (fun v ↦ one_mul (p v))).trans hb⟩

theorem inverse (C : SplitChart q x z) (D : SplitChart q x z') (a : SpecOver k R ⟶ T)
    (g h : R ⊗[k] A →ₐ[R] R ⊗[k] A)
    (eg : specMap (ringMap g) ≫ coord C a = coord D a)
    (eh : specMap (ringMap h) ≫ coord D a = coord C a) : Function.LeftInverse h g := by
  have e : (ringMap h).comp (ringMap g) = AlgHom.id k (R ⊗[k] A) := by
    apply coord_ext C a
    · exact AlgHom.ext fun r ↦ (congrArg h (g.commutes r)).trans (h.commutes r)
    · have hi : specMap (AlgHom.id k (R ⊗[k] A)) = 𝟙 _ :=
        Over.OverMorphism.ext (Spec.map_id _)
      rw [← specMap_comp, Category.assoc, eg, eh, hi, Category.id_comp]
  exact fun v ↦ DFunLike.congr_fun e v

theorem exists_equiv (C : SplitChart q x z) (D : SplitChart q x z') (a : SpecOver k R ⟶ T) :
    ∃ g : R ⊗[k] A ≃ₐ[R] R ⊗[k] A, specMap (ringMap g.toAlgHom) ≫ coord C a = coord D a := by
  obtain ⟨g, eg⟩ := exists_change C D a
  obtain ⟨h, eh⟩ := exists_change D C a
  exact ⟨AlgEquiv.ofBijective g ⟨(inverse C D a g h eg eh).injective,
    (inverse D C a h g eh eg).surjective⟩, eg⟩

abbrev extend (A : Type u) [CommRing A] [Algebra k A] (g : R →ₐ[k] S) :=
  Algebra.TensorProduct.map g (AlgHom.id k A)

theorem coord_map (C : SplitChart q x z) (a : SpecOver k R ⟶ T) (g : R →ₐ[k] S) :
    specMap (extend A g) ≫ coord C a = coord C (specMap g ≫ a) := by
  have e : (extend A g).comp includeLeft = includeLeft.comp g := by
    apply AlgHom.ext
    intro r
    simp [extend]
  have v : (extend A g).comp includeRight = includeRight := by
    apply AlgHom.ext
    intro r
    simp [extend]
  rw [coord, C.natural, ← Category.assoc, base, variablePoint, specMap_comp, specMap_comp,
    e, v, ← specMap_comp, Category.assoc]

theorem exists_mark (C : SplitChart q x z) (a : SpecOver k R ⟶ T) :
    ∃ m : R ⊗[k] A →ₐ[k] R, m.comp includeLeft = AlgHom.id k R ∧
      specMap m ≫ coord C a = a ≫ x := by
  obtain ⟨p, hp⟩ := full (a ≫ z)
  let m := Algebra.TensorProduct.lift (AlgHom.id k R) p (fun _ _ ↦ Commute.all _ _)
  have l : m.comp includeLeft = AlgHom.id k R := AlgHom.ext fun r ↦ by simp [m]
  have r : m.comp includeRight = p := AlgHom.ext fun v ↦ by simp [m]
  have hi : specMap (AlgHom.id k R) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)
  refine ⟨m, l, ?_⟩
  rw [coord, C.natural, ← Category.assoc, base, variablePoint, specMap_comp, specMap_comp,
    l, r, hp, hi, Category.id_comp]
  simpa only [C.marked, Category.comp_id] using (C.natural a (𝟙 T) z).symm

end Surfaces.Eff.AffineTest
