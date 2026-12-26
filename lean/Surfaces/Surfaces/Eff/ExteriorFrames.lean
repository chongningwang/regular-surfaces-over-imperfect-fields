/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DiagonalTrace

/-! # Exterior products of frames on test schemes -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory

namespace Surfaces.Eff.LineFrame

universe u

section

variable {X Y T W : Scheme.{u}} (f : Y ⟶ X) {K : InvertibleSheaf X}

def baseLink (K : InvertibleSheaf X) : Link ((InvertibleSheaf.pullback f).obj K) f K :=
  (Scheme.Modules.pullbackId Y).app _

def project (x : T ⟶ Y) :
    LineFrame K (x ≫ f) ≃ LineFrame ((InvertibleSheaf.pullback f).obj K) x :=
  (along (baseLink f K) x rfl).symm

theorem project_scale (x : T ⟶ Y) (u : Γ(T, ⊤)ˣ) (b : LineFrame K (x ≫ f)) :
    project f x (scale u b) = scale u (project f x b) := by
  apply (along (baseLink f K) x rfl).injective
  rw [along_scale, project, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem project_res (x : T ⟶ Y) (a : W ⟶ T) (b : LineFrame K (x ≫ f)) :
    (project f x b).res a rfl = project f (a ≫ x) (b.res a (Category.assoc _ _ _).symm) := by
  apply (along (baseLink f K) (a ≫ x) rfl).injective
  rw [← along_res (baseLink f K) x rfl a rfl (Category.assoc _ _ _).symm,
    project, project, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end

variable {k : Type u} [Field k] {A C T W : Over (Spec (.of k))}
  {K : InvertibleSheaf A.left} {L : InvertibleSheaf C.left}

def box (z : T ⟶ A ⊗ C) (b : LineFrame K (z ≫ fst A C).left)
    (e : LineFrame L (z ≫ snd A C).left) : LineFrame (exterior A C K L) z.left :=
  tensor (project (fst A C).left z.left b) (project (snd A C).left z.left e)

theorem box_scale (z : T ⟶ A ⊗ C) (b : LineFrame K (z ≫ fst A C).left)
    (e : LineFrame L (z ≫ snd A C).left) (u v : Γ(T.left, ⊤)ˣ) :
    box z (scale u b) (scale v e) = scale (u * v) (box z b e) := by
  unfold box
  rw [project_scale, project_scale, tensor_scale]
  rfl

theorem box_res (z : T ⟶ A ⊗ C) (b : LineFrame K (z ≫ fst A C).left)
    (e : LineFrame L (z ≫ snd A C).left) (a : W ⟶ T) :
    (box z b e).res a.left rfl = box (a ≫ z)
      (b.res a.left (Category.assoc _ _ _).symm)
      (e.res a.left (Category.assoc _ _ _).symm) := by
  unfold box
  unfold exterior
  rw [res_tensor, project_res, project_res]
  rfl

variable (b : LineFrame K (𝟙 A.left)) (e : LineFrame L (𝟙 C.left))

def globalBox : LineFrame (exterior A C K L) (𝟙 (A ⊗ C).left) :=
  box (𝟙 (A ⊗ C)) (b.atPoint _) (e.atPoint _)

theorem globalBox_at (z : T ⟶ A ⊗ C) :
    (globalBox b e).atPoint z = box z (b.atPoint _) (e.atPoint _) := by
  have h := box_res (𝟙 (A ⊗ C)) (b.atPoint _) (e.atPoint _) z
  rw [atPoint_res b _ z (Category.assoc _ _ _).symm,
    atPoint_res e _ z (Category.assoc _ _ _).symm] at h
  have aux (y : T ⟶ A ⊗ C) (hy : z ≫ 𝟙 (A ⊗ C) = y) :
      (globalBox b e).res z.left (congrArg Over.Hom.left hy) =
        box y (b.atPoint _) (e.atPoint _) := by
    subst y
    exact h
  exact aux z (Category.comp_id _)

end Surfaces.Eff.LineFrame
