/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Cocycle
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.PreTorsor

/-! # Recovering a torsor with prescribed local sections from a Čech cocycle -/

public section
noncomputable section

open CategoryTheory Opposite CategoryTheory.Sheaf PresheafOfGroups

namespace Surfaces.Red.Kummer

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{u + 1}} {I : Type u} {U : I → C} (c : OneCocycle G.obj U)

namespace Symbols

private abbrev Rep (G : Sheaf J GrpCat.{u + 1}) (U : I → C) (T : Cᵒᵖ) :=
  Σ i, (T.unop ⟶ U i) × G.obj.obj T

/-- A symbol represents a translate of the distinguished section on one chart. -/
private def rel (T : Cᵒᵖ) : Setoid (Rep G U T) where
  r x y := x.2.2 * c.ev x.1 y.1 x.2.1 y.2.1 = y.2.2
  iseqv := by
    constructor
    · intro x
      simp
    · intro x y h
      rw [← h, mul_assoc, c.ev_trans, c.ev_refl, mul_one]
    · intro x y z h k
      rw [← k, ← h, mul_assoc, c.ev_trans]

private abbrev Sections (T : Cᵒᵖ) := Quotient (rel c T)

private def res {T V : Cᵒᵖ} (f : T ⟶ V) : Sections c T → Sections c V :=
  Quotient.map (fun x ↦ ⟨x.1, f.unop ≫ x.2.1, G.obj.map f x.2.2⟩) (by
    intro x y h
    change _ * c.ev _ _ _ _ = y.2.2 at h
    change G.obj.map f x.2.2 * c.ev _ _ _ _ = G.obj.map f y.2.2
    rw [← h, map_mul, ← c.ev_precomp]
    rfl)

private abbrev presheaf : Cᵒᵖ ⥤ Type (u + 1) where
  obj := Sections c
  map f := ↾(res c f)
  map_id T := by
    ext x
    induction x using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk (rel c T) ⟨x.1, (𝟙 T).unop ≫ x.2.1, G.obj.map (𝟙 T) x.2.2⟩ =
        Quotient.mk _ x
      simp
  map_comp {T V W} f g := by
    ext x
    induction x using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk (rel c W)
        ⟨x.1, (f ≫ g).unop ≫ x.2.1, G.obj.map (f ≫ g) x.2.2⟩ =
        Quotient.mk _ ⟨x.1, g.unop ≫ f.unop ≫ x.2.1, G.obj.map g (G.obj.map f x.2.2)⟩
      simp

private instance action (T : Cᵒᵖ) : MulAction (G.obj.obj T) (Sections c T) where
  smul g := Quotient.map (fun x ↦ ⟨x.1, x.2.1, g * x.2.2⟩) (by
    intro x y h
    change _ * c.ev _ _ _ _ = y.2.2 at h
    change g * x.2.2 * c.ev x.1 y.1 x.2.1 y.2.1 = g * y.2.2
    rw [mul_assoc, h])
  one_smul x := by
    induction x using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk (rel c T) ⟨x.1, x.2.1, 1 * x.2.2⟩ = Quotient.mk _ x
      rw [one_mul]
  mul_smul g h x := by
    induction x using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk (rel c T) ⟨x.1, x.2.1, g * h * x.2.2⟩ =
        Quotient.mk _ ⟨x.1, x.2.1, g * (h * x.2.2)⟩
      rw [mul_assoc]

private theorem free {T : Cᵒᵖ} (x : Sections c T) {g h : G.obj.obj T}
    (eq : g • x = h • x) : g = h := by
  induction x using Quotient.inductionOn with
  | _ x =>
    have e : g * x.2.2 * c.ev x.1 x.1 x.2.1 x.2.1 = h * x.2.2 :=
      Quotient.exact (s := rel c T)
        (a := ⟨x.1, x.2.1, g * x.2.2⟩) (b := ⟨x.1, x.2.1, h * x.2.2⟩) eq
    simpa using e

private theorem transitive {T : Cᵒᵖ} (x y : Sections c T) :
    ∃ g : G.obj.obj T, g • x = y := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      let g := y.2.2 * (x.2.2 * c.ev x.1 y.1 x.2.1 y.2.1)⁻¹
      refine ⟨g, Quotient.sound (s := rel c T) (a := ⟨x.1, x.2.1, g * x.2.2⟩) (b := y) ?_⟩
      change g * x.2.2 * c.ev x.1 y.1 x.2.1 y.2.1 = y.2.2
      rw [mul_assoc]
      exact inv_mul_cancel_right _ _

private def origin (i : I) : Sections c (op (U i)) :=
  Quotient.mk _ ⟨i, 𝟙 _, 1⟩

private def pre (h : J.CoversTop U) : PreTorsor G where
  presheaf := presheaf c
  mulAction := action c
  map_smul {T V} f g x := by
    change res c f (g • (x : Sections c T)) = G.obj.map f g • res c f x
    induction x using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk (rel c V) ⟨x.1, f.unop ≫ x.2.1, G.obj.map f (g * x.2.2)⟩ =
        Quotient.mk _ ⟨x.1, f.unop ≫ x.2.1, G.obj.map f g * G.obj.map f x.2.2⟩
      rw [map_mul]
  coversTop X := by
    apply J.superset_covering _ (h X)
    rintro T f ⟨i, a⟩
    exact ⟨⟨U i, ⟨origin c i⟩⟩, a⟩
  bijective T := by
    constructor
    · rintro ⟨g, x⟩ ⟨k, y⟩ eq
      obtain ⟨e, rfl⟩ := Prod.mk.inj eq
      exact Prod.ext (free c x e) rfl
    · rintro ⟨x, y⟩
      obtain ⟨g, e⟩ := transitive c y x
      exact ⟨⟨g, y⟩, Prod.ext e rfl⟩

private theorem origin_eq (i j : I) {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    res c a.op (origin c i) = c.ev i j a b • res c b.op (origin c j) := by
  apply Quotient.sound (s := rel c (op T))
    (a := ⟨i, a ≫ 𝟙 _, G.obj.map a.op 1⟩)
    (b := ⟨j, b ≫ 𝟙 _, c.ev i j a b * G.obj.map b.op 1⟩)
  change G.obj.map a.op 1 * c.ev i j (a ≫ 𝟙 _) (b ≫ 𝟙 _) = c.ev i j a b * G.obj.map b.op 1
  simp

/-- Sheafifying the formal translates preserves the prescribed transition functions. -/
theorem exists_torsor [HasWeakSheafify J (Type (u + 1))]
    [J.WEqualsLocallyBijective (Type (u + 1))] (h : J.CoversTop U) :
    ∃ (P : Torsor G) (x : ∀ i, P.sheaf.obj.obj (op (U i))),
      ∀ (i j : I) {T : C} (a : T ⟶ U i) (b : T ⟶ U j),
        P.sheaf.obj.map a.op (x i) = c.ev i j a b • P.sheaf.obj.map b.op (x j) := by
  let F := pre c h
  refine ⟨F.sheafify, fun i ↦ F.toSheafify.app _ (origin c i), ?_⟩
  intro i j T a b
  have aux (i : I) (a : T ⟶ U i) :
      F.sheafify.sheaf.obj.map a.op (F.toSheafify.app _ (origin c i)) =
        F.toSheafify.app _ (F.presheaf.map a.op (origin c i)) :=
    (ConcreteCategory.congr_hom (F.toSheafify.naturality a.op) (origin c i)).symm
  dsimp only
  rw [aux, aux, ← F.toSheafify_smul]
  exact congrArg (F.toSheafify.app _) (origin_eq c i j a b)

end Symbols

end Surfaces.Red.Kummer
