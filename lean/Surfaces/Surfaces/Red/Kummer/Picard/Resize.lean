/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor

/-! # Changing the universe of sections of a torsor -/

public section
noncomputable section

open CategoryTheory Opposite CategoryTheory.Sheaf

namespace Surfaces.Red.Kummer

universe u v w t

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Resize

variable {G : Sheaf J GrpCat.{w}} {H : Sheaf J GrpCat.{t}}

/-- A sectionwise identification of the acting groups across universes. -/
structure Coeff (G : Sheaf J GrpCat.{w}) (H : Sheaf J GrpCat.{t}) where
  app (U : Cᵒᵖ) : G.obj.obj U ≃* H.obj.obj U
  natural {U V : Cᵒᵖ} (f : U ⟶ V) (x : G.obj.obj U) :
    app V (G.obj.map f x) = H.obj.map f (app U x)

def Coeff.symm (e : Coeff G H) : Coeff H G where
  app U := (e.app U).symm
  natural {U V} f x := by
    apply (e.app V).injective
    simp only [MulEquiv.apply_symm_apply, e.natural]

variable (P : Torsor G) (B : Cᵒᵖ → Type t) (b : ∀ U, B U ≃ P.sheaf.obj.obj U)

/-- The sheaf obtained by transporting restriction maps across the chosen equivalences. -/
@[expose] def copySheaf : Sheaf J (Type t) where
  obj :=
    { obj := B
      map := fun {U V} f ↦ ↾fun x ↦ (b V).symm (P.sheaf.obj.map f (b U x))
      map_id := by intro U; ext x; simp
      map_comp := by intro U V W f g; ext x; simp }
  property := by
    apply (isSheaf_iff_isSheaf_of_type _ _).2
    refine Presieve.isSheaf_of_nat_equiv (P₁ := P.sheaf.obj) (fun X ↦ (b (op X)).symm)
      ?_ ((isSheaf_iff_isSheaf_of_type _ _).1 P.sheaf.property)
    intro X Y f x
    simp

variable (e : Coeff G H)

/-- Transport the simply transitive action at each object. -/
@[expose, implicit_reducible] def copyAction (U : Cᵒᵖ) : MulAction (H.obj.obj U) (B U) where
  smul g x := (b U).symm ((e.app U).symm g • b U x)
  one_smul x := by
    change (b U).symm ((e.app U).symm 1 • b U x) = x
    simp
  mul_smul g h x := by
    change (b U).symm ((e.app U).symm (g * h) • b U x) =
      (b U).symm ((e.app U).symm g • b U ((b U).symm ((e.app U).symm h • b U x)))
    simp [mul_smul]

/-- Transport the torsor along the identification of coefficients. -/
@[expose] def copy : Torsor H where
  sheaf := copySheaf P B b
  mulAction := copyAction P B b e
  map_smul {U V} f g p := by
    change (b V).symm (P.sheaf.obj.map f (b U ((b U).symm _))) =
      (b V).symm ((e.app V).symm (H.obj.map f g) • b V ((b V).symm _))
    simp only [Equiv.apply_symm_apply, P.map_smul]
    rw [show (e.app V).symm (H.obj.map f g) = _ from e.symm.natural f g]
    rfl
  coversTop X := by
    apply J.superset_covering _ (P.coversTop X)
    rintro U f ⟨⟨V, ⟨x⟩⟩, h⟩
    exact ⟨⟨V, ⟨(b (op V)).symm x⟩⟩, h⟩
  bijective U := by
    let a := (e.app U).symm.toEquiv.prodCongr (b U)
    let c := (b U).symm.prodCongr (b U).symm
    have h := c.bijective.comp ((P.bijective U).comp a.bijective)
    convert h using 1 <;> try rfl
    apply heq_of_eq
    funext ⟨g, x⟩
    exact Prod.ext rfl ((b U).symm_apply_apply x).symm

end Resize

namespace Resize

variable {G : Sheaf J GrpCat.{w}} {H : Sheaf J GrpCat.{max w t}} (e : Coeff G H)

/-- Lift sections into a larger universe. -/
@[expose] def up (P : Torsor G) : Torsor H :=
  copy P (fun U ↦ ULift.{t} (P.sheaf.obj.obj U)) (fun _ ↦ Equiv.ulift) e

variable {P Q : Torsor G}

def upHom (f : P ⟶ Q) : up e P ⟶ up e Q where
  hom := ⟨{
    app := fun U ↦ ↾fun x ↦ ULift.up (f.hom.hom.app U x.down)
    naturality := by
      intro U V a
      ext x
      exact congrArg ULift.up (ConcreteCategory.congr_hom (f.hom.hom.naturality a) x.down) }⟩
  map_smul U g p := congrArg ULift.up (f.map_smul U ((e.app U).symm g) p.down)

def downHom (f : up e P ⟶ up e Q) : P ⟶ Q where
  hom := ⟨{
    app := fun U ↦ ↾fun x ↦ (f.hom.hom.app U (ULift.up x)).down
    naturality := by
      intro U V a
      ext x
      let z : (up e P).sheaf.obj.obj U := ULift.up x
      have h := ConcreteCategory.congr_hom (f.hom.hom.naturality a) z
      exact congrArg ULift.down h }⟩
  map_smul U g p := by
    have eq := congrArg ULift.down (f.map_smul U (e.app U g) (ULift.up p))
    change (f.hom.hom.app U (ULift.up ((e.app U).symm (e.app U g) • p))).down =
      (e.app U).symm (e.app U g) • (f.hom.hom.app U (ULift.up p)).down at eq
    rw [MulEquiv.symm_apply_apply] at eq
    exact eq

include e in
/-- A torsor under a small group has small fibers, including where it has no sections. -/
theorem small_sections (R : Torsor H) (U : Cᵒᵖ) :
    Small.{w} (R.sheaf.obj.obj U) := by
  classical
  cases isEmpty_or_nonempty (R.sheaf.obj.obj U) with
  | inl h => infer_instance
  | inr h =>
    let x := h.some
    refine small_of_surjective (f := fun g : G.obj.obj U ↦ e.app U g • x) (fun y ↦ ?_)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (M := H.obj.obj U) x y
    exact ⟨(e.app U).symm g, by simpa using hg⟩

theorem up_surjective (R : Torsor H) : ∃ P : Torsor G, NonabelianH1.mk (up e P) =
    NonabelianH1.mk R := by
  let := small_sections e R
  let B := fun U ↦ Shrink.{w} (R.sheaf.obj.obj U)
  let b : ∀ U, B U ≃ R.sheaf.obj.obj U := fun U ↦ (equivShrink _).symm
  let P := copy R B b e.symm
  refine ⟨P, NonabelianH1.mk_eq_mk_of_hom ?_⟩
  refine { hom := ⟨{ app := fun U ↦ ↾fun x ↦ b U x.down, naturality := ?_ }⟩,
           map_smul := ?_ }
  · intro U V a
    ext x
    exact (b V).apply_symm_apply _
  · intro U g x
    change b U ((b U).symm (e.app U ((e.app U).symm g) • b U x.down)) = _
    rw [Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl

/-- Torsor classes are unchanged by enlarging the universe of the fibers. -/
def classes : NonabelianH1 G ≃ NonabelianH1 H :=
  Equiv.ofBijective (NonabelianH1.lift (fun P ↦ NonabelianH1.mk (up e P))
    (fun _ _ f ↦ NonabelianH1.mk_eq_mk_of_hom (upHom e f))) (by
      constructor
      · intro x y hxy
        obtain ⟨P, rfl⟩ := NonabelianH1.mk_surjective x
        obtain ⟨Q, rfl⟩ := NonabelianH1.mk_surjective y
        rw [NonabelianH1.lift_mk, NonabelianH1.lift_mk] at hxy
        obtain ⟨i⟩ := NonabelianH1.mk_eq_mk_iff.mp hxy
        exact NonabelianH1.mk_eq_mk_of_hom (downHom e i.hom)
      · intro x
        obtain ⟨R, rfl⟩ := NonabelianH1.mk_surjective x
        obtain ⟨P, hp⟩ := up_surjective e R
        exact ⟨NonabelianH1.mk P, (NonabelianH1.lift_mk _ _ P).trans hp⟩)

@[simp] theorem classes_mk (P : Torsor G) :
    classes e (NonabelianH1.mk P) = NonabelianH1.mk (up e P) :=
  NonabelianH1.lift_mk _ _ P

@[simp] theorem classes_one : classes e 1 = 1 := by
  rw [NonabelianH1.one_def, classes_mk, NonabelianH1.mk_eq_one_iff]
  obtain ⟨x, hx⟩ := (NonabelianH1.mk_eq_one_iff (Torsor.trivial G)).mp
    NonabelianH1.mk_trivial
  exact ⟨fun U ↦ ULift.up (x U), fun {U V} f ↦ congrArg ULift.up (hx f)⟩

end Resize

end Surfaces.Red.Kummer
