/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MuOrbit

/-! # Descent of the constant coefficient on each open -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff.Mu

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {n : ℕ} [NeZero n]
variable {Y : Over (Spec (.of k))} {q : Y ⟶ X} {d : PointAction (group k n) Y}
  (h : FiniteTorsor (H := group k n) d q) {T W : Over X.left}

open Scheme

private theorem descent {S : Scheme.{u}} (L : S.Modules) [L.IsQuasicoherent]
    {A B : Over S} (f : A ⟶ B) [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (v : Sec L A)
    (e : ∀ {Z : Over S} (p r : Z ⟶ A), p ≫ f = r ≫ f →
      bigSectionsRestrict L p v = bigSectionsRestrict L r v) :
    ∃! w : Sec L B, bigSectionsRestrict L f w = v := by
  have cover : Sieve.generate (.singleton f) ∈ (fpqcTopology.over S) B := by
    rw [← Presieve.ofArrows_pUnit.{0}, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_pUnit]
    exact f.left.singleton_mem_fpqcPrecoverage
  have sh := isSheaf_bigPresheaf_comp_forget_fpqcTopology L
  have g := Presieve.isSheafFor_singleton.mp (sh.isSheafFor _ cover) v
    (fun {_} p r eq ↦ by
      erw [bigPresheaf_presheaf_comp_forget_map_apply,
        bigPresheaf_presheaf_comp_forget_map_apply]
      exact e p r eq)
  simp only [bigPresheaf_presheaf_comp_forget_map_apply] at g
  exact g

abbrev patch (q : Y ⟶ X) (U : X.left.Opens) : Over X.left :=
  Over.mk ((q.left ⁻¹ᵁ U).ι ≫ q.left)

abbrev incl (q : Y ⟶ X) (U : X.left.Opens) : patch q U ⟶ Over.mk q.left :=
  Over.homMk (q.left ⁻¹ᵁ U).ι rfl

theorem inside (q : Y ⟶ X) (U : X.left.Opens) : ⊤ ≤ (patch q U).hom ⁻¹ᵁ U := by
  change ⊤ ≤ ((q.left ⁻¹ᵁ U).ι ≫ q.left) ⁻¹ᵁ U
  rw [Scheme.Hom.comp_preimage]
  simp

variable [IsNoetherian Y.left] (M : X.left.Modules) [M.IsQuasicoherent]

instance patch_noetherian (q : Y ⟶ X) (U : X.left.Opens) : IsNoetherian (patch q U).left :=
  isNoetherian_of_finiteType (q.left ⁻¹ᵁ U).ι

theorem mean_equal (U : X.left.Opens) (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U))
    (p r : T ⟶ patch q U) :
    bigSectionsRestrict M p (mean h M (incl q U) (inside q U) v) =
      bigSectionsRestrict M r (mean h M (incl q U) (inside q U) v) := by
  let Z := Limits.pullback (patch q U).hom (patch q U).hom
  let a : Z ⟶ (patch q U).left := Limits.pullback.fst _ _
  let b : Z ⟶ (patch q U).left := Limits.pullback.snd _ _
  let D := Over.mk (a ≫ (patch q U).hom)
  let i : D ⟶ patch q U := Over.homMk a rfl
  let j : D ⟶ patch q U := Over.homMk b (Limits.pullback.condition.symm)
  let l : T.left ⟶ Z := Limits.pullback.lift p.left r.left ((Over.w p).trans (Over.w r).symm)
  have el : l ≫ a = p.left := Limits.pullback.lift_fst _ _ _
  let t : T ⟶ D := Over.homMk l (by
    change l ≫ a ≫ (patch q U).hom = T.hom
    rw [← Category.assoc, el, Over.w])
  have hi : t ≫ i = p := Over.OverMorphism.ext el
  have hj : t ≫ j = r := Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _)
  have : IsFinite q.left := h.finite
  have : LocallyOfFiniteType (patch q U).hom := by
    change LocallyOfFiniteType ((q.left ⁻¹ᵁ U).ι ≫ q.left)
    infer_instance
  have : QuasiCompact (patch q U).hom := by infer_instance
  have : IsNoetherian D.left := isNoetherian_of_finiteType a
  have hh : ⊤ ≤ D.hom ⁻¹ᵁ U := by
    rw [← Over.w i, Scheme.Hom.comp_preimage, top_unique (inside q U)]
    simp
  rw [← hi, ← hj, bigSectionsRestrict_comp, bigSectionsRestrict_comp,
    mean_map h M i _ (i ≫ incl q U) _ hh, mean_map h M j _ (i ≫ incl q U) _ hh]

abbrev down (q : Y ⟶ X) (U : X.left.Opens) : patch q U ⟶ Over.mk U.ι :=
  Over.homMk (q.left ∣_ U) (morphismRestrict_ι _ _)

theorem unique_mean (U : X.left.Opens) (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    ∃! w : Γ(M, U), (patch q U).hom.pullbackSectionsLE M U ⊤ (inside q U) w =
      mean h M (incl q U) (inside q U) v := by
  have sq := isPullback_morphismRestrict q.left U
  have : Flat (down q U).left := MorphismProperty.of_isPullback sq.flip h.flat
  have : Surjective (down q U).left := MorphismProperty.of_isPullback sq.flip h.surjective
  have : IsFinite (down q U).left := MorphismProperty.of_isPullback sq.flip h.finite
  have e := descent M (down q U) (mean h M (incl q U) (inside q U) v)
    (fun p r _ ↦ mean_equal h M U v p r)
  have b := bijective_pullbackSectionsLE_ι M U ⊤ rfl
  obtain ⟨w, hw⟩ := b.surjective e.choose
  have test (t : Γ(M, U)) :
      bigSectionsRestrict M (down q U) (U.ι.pullbackSectionsLE M U ⊤ (by simp) t) =
        (patch q U).hom.pullbackSectionsLE M U ⊤ (inside q U) t :=
    bigSectionsRestrict_pullbackSectionsLE M (down q U) U (by simp) (inside q U) t
  refine ⟨w, ?_, ?_⟩
  · exact (test w).symm.trans ((congrArg (bigSectionsRestrict M (down q U)) hw).trans
      e.choose_spec.1)
  · intro t ht
    apply b.injective
    rw [hw]
    exact e.choose_spec.2 _ ((test t).trans ht)

def retract (U : X.left.Opens) (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) : Γ(M, U) :=
  (unique_mean h M U v).choose

theorem retract_spec (U : X.left.Opens) (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    (patch q U).hom.pullbackSectionsLE M U ⊤ (inside q U) (retract h M U v) =
      mean h M (incl q U) (inside q U) v :=
  (unique_mean h M U v).choose_spec.1

end Surfaces.Eff.Mu
