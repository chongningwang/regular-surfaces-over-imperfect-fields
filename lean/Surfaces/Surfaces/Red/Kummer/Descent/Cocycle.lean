/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor
public import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1

/-! # Classifying a torsor by its transition functions on a fixed cover -/

public section
noncomputable section

open CategoryTheory Opposite CategoryTheory.Sheaf PresheafOfGroups

namespace Surfaces.Red.Kummer

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} (P : Torsor G)

/-- Unique scalar carrying the second section to the first. -/
def ratio {T : Cᵒᵖ} (x y : P.sheaf.obj.obj T) : G.obj.obj T :=
  (MulAction.exists_smul_eq (M := G.obj.obj T) y x).choose

@[simp] theorem ratio_smul {T : Cᵒᵖ} (x y : P.sheaf.obj.obj T) :
    ratio P x y • y = x :=
  (MulAction.exists_smul_eq (M := G.obj.obj T) y x).choose_spec

theorem ratio_map {U V : Cᵒᵖ} (f : U ⟶ V) (x y : P.sheaf.obj.obj U) :
    G.obj.map f (ratio P x y) = ratio P (P.sheaf.obj.map f x) (P.sheaf.obj.map f y) := by
  apply P.smul_left_injective (P.sheaf.obj.map f y)
  dsimp only
  rw [← P.map_smul, ratio_smul, ratio_smul]

theorem ratio_mul {T : Cᵒᵖ} (x y z : P.sheaf.obj.obj T) :
    ratio P x y * ratio P y z = ratio P x z := by
  apply P.smul_left_injective z
  dsimp only
  rw [mul_smul, ratio_smul, ratio_smul, ratio_smul]

variable {I : Type*} {U : I → C} (p : ∀ i, P.sheaf.obj.obj (op (U i)))

/-- The Čech cocycle of a chosen family of sections. -/
@[expose] def transition : OneCocycle G.obj U where
  ev i j _ a b := ratio P (P.sheaf.obj.map a.op (p i)) (P.sheaf.obj.map b.op (p j))
  ev_precomp i j _ _ f a b := by simp [ratio_map]
  ev_trans _ _ _ _ _ _ _ := ratio_mul P _ _ _

variable (Q : Torsor G) (q : ∀ i, Q.sheaf.obj.obj (op (U i)))
  (eq : transition P p = transition Q q)

private def localMap {T : C} (i : I) (a : T ⟶ U i) (x : P.sheaf.obj.obj (op T)) :=
  ratio P x (P.sheaf.obj.map a.op (p i)) • Q.sheaf.obj.map a.op (q i)

include eq in
private theorem independent {T : C} (i j : I) (a : T ⟶ U i) (b : T ⟶ U j)
    (x : P.sheaf.obj.obj (op T)) :
    localMap P p Q q i a x = localMap P p Q q j b x := by
  have h := congrArg (fun c : OneCocycle G.obj U ↦ c.ev i j a b) eq
  change ratio P _ _ = ratio Q _ _ at h
  unfold localMap
  rw [← ratio_mul P x (P.sheaf.obj.map a.op (p i)) (P.sheaf.obj.map b.op (p j)),
    h, mul_smul, ratio_smul]

private theorem localMap_res {T T' : C} (i : I) (a : T ⟶ U i) (f : T' ⟶ T)
    (x : P.sheaf.obj.obj (op T)) :
    Q.sheaf.obj.map f.op (localMap P p Q q i a x) =
      localMap P p Q q i (f ≫ a) (P.sheaf.obj.map f.op x) := by
  simp [localMap, Q.map_smul, ratio_map]

variable (cover : J.CoversTop U)

include eq cover in
private theorem exists_image {T : C} (x : P.sheaf.obj.obj (op T)) :
    ∃ y : Q.sheaf.obj.obj (op T), ∀ {Z : C} (f : Z ⟶ T) (i : I) (a : Z ⟶ U i),
      Q.sheaf.obj.map f.op y = localMap P p Q q i a (P.sheaf.obj.map f.op x) := by
  let d : Presieve.FamilyOfElements Q.sheaf.obj (Sieve.ofObjects U T).arrows :=
    fun _ f hf ↦ localMap P p Q q hf.choose hf.choose_spec.some (P.sheaf.obj.map f.op x)
  have hd : d.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ comm
    unfold d
    rw [localMap_res, localMap_res, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, ← op_comp, comm]
    exact independent P p Q q eq _ _ _ _ _
  have hQ := (isSheaf_iff_isSheaf_of_type _ _).mp Q.sheaf.property _ (cover T)
  refine ⟨hQ.amalgamate _ hd, fun f i a ↦ ?_⟩
  exact (hQ.valid_glue hd f ⟨i, ⟨a⟩⟩).trans (independent P p Q q eq _ _ _ _ _)

include eq cover in
/-- Matching transition functions on a cover give isomorphic torsors. -/
theorem iso_of_transition : Nonempty (P ≅ Q) := by
  choose m hm using fun {T} x ↦ exists_image P p Q q eq cover (T := T) x
  have hQ := (isSheaf_iff_isSheaf_of_type _ _).mp Q.sheaf.property
  suffices Nonempty (P ⟶ Q) from this.map (fun f ↦ asIso f)
  refine ⟨{ hom := ⟨{ app := fun U ↦ ↾m, naturality := ?_ }⟩, map_smul := ?_ }⟩
  · rintro ⟨T⟩ ⟨Z⟩ ⟨f : Z ⟶ T⟩
    ext x
    change m (P.sheaf.obj.map f.op x) = Q.sheaf.obj.map f.op (m x)
    apply (hQ.isSeparated _ (cover Z)).ext
    rintro W g ⟨i, ⟨a⟩⟩
    rw [hm _ g i a, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
      hm _ (g ≫ f) i a]
  · rintro ⟨T⟩ g x
    change m (g • x) = g • m x
    apply (hQ.isSeparated _ (cover T)).ext
    rintro Z f ⟨i, ⟨a⟩⟩
    have hr (u : G.obj.obj (op Z)) (y z : P.sheaf.obj.obj (op Z)) :
        ratio P (u • y) z = u * ratio P y z := by
      apply P.smul_left_injective z
      simp only [ratio_smul, mul_smul]
    rw [hm _ f i a, Q.map_smul, hm _ f i a, P.map_smul]
    simp only [localMap, hr, mul_smul]

end Surfaces.Red.Kummer
