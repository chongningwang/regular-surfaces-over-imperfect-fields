/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MuDescent

/-! # The Reynolds retraction for every quasi-coherent module on a μₙ quotient -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff.Mu

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {n : ℕ} [NeZero n]
variable {Y : Over (Spec (.of k))} {q : Y ⟶ X} {d : PointAction (group k n) Y}
  (h : FiniteTorsor (H := group k n) d q) {T W : Over X.left}

variable [IsNoetherian Y.left] (M : X.left.Modules) [M.IsQuasicoherent]

theorem retract_add (U : X.left.Opens) (v w : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    retract h M U (v + w) = retract h M U v + retract h M U w := by
  symm
  apply (unique_mean h M U (v + w)).choose_spec.2
  rw [map_add, retract_spec, retract_spec, mean_add]

theorem retract_smul (U : X.left.Opens) (r : Γ(X.left, U))
    (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    retract h M U (q.left.app U r • v) = r • retract h M U v := by
  symm
  apply (unique_mean h M U _).choose_spec.2
  dsimp only
  rw [map_smulₛₗ, retract_spec, mean_smul]

theorem retract_res {V U : X.left.Opens} (i : V ⟶ U)
    (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    retract h M V (((pullback q.left).obj M).presheaf.map
      (homOfLE (q.left.preimage_mono i.le)).op v) = M.presheaf.map i.op (retract h M U v) := by
  symm
  apply (unique_mean h M V _).choose_spec.2
  dsimp only
  let f : patch q V ⟶ patch q U := Over.homMk
    (Y.left.homOfLE (q.left.preimage_mono i.le)) (by
      change _ ≫ (q.left ⁻¹ᵁ U).ι ≫ q.left = (q.left ⁻¹ᵁ V).ι ≫ q.left
      rw [← Category.assoc, Scheme.homOfLE_ι])
  have a := (inside q V).trans ((patch q V).hom.preimage_mono i.le)
  have e := congrArg (bigSectionsRestrict M f) (retract_spec h M U v)
  erw [bigSectionsRestrict_pullbackSectionsLE M f U _ a, mean_map h M f _ (incl q V) _ a] at e
  erw [Scheme.Hom.pullbackSectionsLE_map _ M U _ a i, mean_res h M _ i a]
  exact e

def retractionMap : ((pushforward q.left).obj ((pullback q.left).obj M)).presheaf ⟶
    M.presheaf where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (retract h M U.unop) (retract_add h M U.unop))
  naturality _ _ i := by
    ext s
    exact retract_res h M i.unop s

def retraction : (pushforward q.left).obj ((pullback q.left).obj M) ⟶ M :=
  ⟨PresheafOfModules.homMk (retractionMap h M) fun U r s ↦ retract_smul h M U.unop r s⟩

theorem retraction_apply (U : X.left.Opens)
    (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    (retraction h M).app U v = retract h M U v := rfl

theorem retraction_unit :
    (pullbackPushforwardAdjunction q.left).unit.app M ≫ retraction h M = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext v
  let a := (retraction h M).app U
  refine (congrArg a (q.left.pullbackSections_apply M U v).symm).trans ?_
  refine (retraction_apply h M U _).trans (Eq.symm ?_)
  exact (unique_mean h M U (q.left.pullbackSections M U v)).choose_spec.2 _
    (mean_pull h M (incl q U) (inside q U) v).symm

include h in
theorem splitOn (L : InvertibleSheaf X.left) : SplitOn q L :=
  ⟨retraction h L.obj, retraction_unit h L.obj⟩

end Surfaces.Eff.Mu
