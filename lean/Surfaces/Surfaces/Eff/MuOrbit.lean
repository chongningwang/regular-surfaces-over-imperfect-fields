/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MuAverage

/-! # Independence of the marked point in a μₙ-torsor average -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff.Mu

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {n : ℕ} [NeZero n]
variable {Y : Over (Spec (.of k))} {q : Y ⟶ X} {d : PointAction (group k n) Y}
  (h : FiniteTorsor (H := group k n) d q) {T W : Over X.left}

def point (y : T ⟶ Over.mk q.left) : ground X T ⟶ Y :=
  Over.homMk y.left (by
    change y.left ≫ Y.hom = T.hom ≫ X.hom
    rw [← Over.w q, ← Category.assoc]
    exact congrArg (· ≫ X.hom) (Over.w y))

def orbit (h : FiniteTorsor (H := group k n) d q) (y : T ⟶ Over.mk q.left) :
    family X n T ⟶ Over.mk q.left :=
  Over.homMk (d.act (fst _ _) (snd _ _ ≫ point y)).left (by
    change _ ≫ q.left = (snd (group k n) (ground X T)).left ≫ T.hom
    rw [h.left, Over.comp_left, Category.assoc]
    exact congrArg ((snd (group k n) (ground X T)).left ≫ ·) (Over.w y))

omit [NeZero n] in
theorem orbit_change (f : W ⟶ T) (y : T ⟶ Over.mk q.left) (z : W ⟶ Over.mk q.left) :
    ∃ (g : family X n W ⟶ family X n T) (u : Γ(W.left, ⊤)ˣ),
      g ≫ proj X n T = proj X n W ≫ f ∧
      unitMap g.left (root X n T) = root X n W * unitMap (proj X n W).left u ∧
      g ≫ orbit h y = orbit h z := by
  let a : ground X W ⟶ ground X T := Over.homMk f.left
    (by change f.left ≫ T.hom ≫ X.hom = W.hom ≫ X.hom; rw [← Category.assoc, Over.w])
  have eq : (a ≫ point y) ≫ q = point z ≫ q := by
    apply Over.OverMorphism.ext
    change (f.left ≫ y.left) ≫ q.left = z.left ≫ q.left
    rw [Category.assoc, show y.left ≫ q.left = T.hom from Over.w y,
      show z.left ≫ q.left = W.hom from Over.w z, Over.w]
  obtain ⟨s, hs, -⟩ := h.relation _ _ eq
  let p := fst (group k n) (ground X W)
  let t := snd (group k n) (ground X W)
  let b := lift (p * (t ≫ s)) (t ≫ a)
  have hb : b.left ≫ (snd (group k n) (ground X T)).left = t.left ≫ f.left :=
    congrArg Over.Hom.left (lift_snd _ _)
  let g : family X n W ⟶ family X n T := Over.homMk b.left (by
    change b.left ≫ (snd (group k n) (ground X T)).left ≫ T.hom = t.left ≫ W.hom
    rw [← Category.assoc, hb, Category.assoc, Over.w])
  refine ⟨g, value s, Over.OverMorphism.ext hb, ?_, ?_⟩
  · change unitMap b.left (value (fst _ _)) = value p * unitMap t.left (value s)
    rw [← Mu.comp, show b ≫ fst _ _ = _ from lift_fst _ _, Mu.mul, Mu.comp]
  · apply Over.OverMorphism.ext
    apply congrArg Over.Hom.left (show b ≫ d.act (fst _ _) (snd _ _ ≫ point y) =
      d.act p (t ≫ point z) from ?_)
    rw [d.natural, show b ≫ fst _ _ = _ from lift_fst _ _,
      ← Category.assoc b, show b ≫ snd _ _ = _ from lift_snd _ _, d.mul,
      Category.assoc, ← d.natural t s, hs]

variable (M : X.left.Modules) {U : X.left.Opens}

def readAt (y : T ⟶ Over.mk q.left) (a : ⊤ ≤ T.hom ⁻¹ᵁ U)
    (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) : Sec M T :=
  bigSectionsRestrictLE M y.left (Over.w y) _ ⊤ (by
    rw [← Scheme.Hom.comp_preimage, show y.left ≫ q.left = T.hom from Over.w y]
    exact a) v

theorem readAt_map (f : W ⟶ T) (y : T ⟶ Over.mk q.left)
    (a : ⊤ ≤ T.hom ⁻¹ᵁ U) (b : ⊤ ≤ W.hom ⁻¹ᵁ U)
    (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    bigSectionsRestrict M f (readAt M y a v) = readAt M (f ≫ y) b v := by
  rw [bigSectionsRestrict_eq_bigSectionsRestrictLE, readAt, bigSectionsRestrictLE_comp]
  rfl

omit [NeZero n] in
theorem over_family (a : ⊤ ≤ T.hom ⁻¹ᵁ U) :
    ⊤ ≤ (family X n T).hom ⁻¹ᵁ U := by
  rw [← Over.w (proj X n T), Scheme.Hom.comp_preimage, top_unique a]
  simp

variable [M.IsQuasicoherent] [CompactSpace T.left] [QuasiSeparatedSpace T.left]

def mean (y : T ⟶ Over.mk q.left) (a : ⊤ ≤ T.hom ⁻¹ᵁ U)
    (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) : Sec M T :=
  avg X n M T (readAt M (orbit h y) (over_family a) v)

theorem mean_map [CompactSpace W.left] [QuasiSeparatedSpace W.left]
    (f : W ⟶ T) (y : T ⟶ Over.mk q.left) (z : W ⟶ Over.mk q.left)
    (a : ⊤ ≤ T.hom ⁻¹ᵁ U) (b : ⊤ ≤ W.hom ⁻¹ᵁ U)
    (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    bigSectionsRestrict M f (mean h M y a v) = mean h M z b v := by
  obtain ⟨g, u, p, r, e⟩ := orbit_change h f y z
  rw [mean, ← avg_map M f g p u r, readAt_map M g _ _ (over_family b), e]
  rfl

theorem mean_pull (y : T ⟶ Over.mk q.left) (a : ⊤ ≤ T.hom ⁻¹ᵁ U) (v : Γ(M, U)) :
    mean h M y a (q.left.pullbackSections M U v) = T.hom.pullbackSectionsLE M U ⊤ a v := by
  erw [mean, readAt, ← Scheme.Hom.pullbackSectionsLE_self,
    bigSectionsRestrictLE_pullbackSectionsLE _ _ _ _ _ _ _ _ (over_family a),
    ← bigSectionsRestrict_pullbackSectionsLE M (proj X n T) U a (over_family a), avg_proj]

theorem mean_add (y : T ⟶ Over.mk q.left) (a : ⊤ ≤ T.hom ⁻¹ᵁ U)
    (v w : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    mean h M y a (v + w) = mean h M y a v + mean h M y a w := by
  unfold mean readAt
  simp only [bigSectionsRestrictLE_apply, map_add, avg_add]

private theorem scalars {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ D) (p : A ⟶ C)
    (t : C ⟶ D) (eq : f ≫ g = p ≫ t) (V : D.Opens) (b : ⊤ ≤ t ⁻¹ᵁ V)
    (a : ⊤ ≤ f ⁻¹ᵁ (g ⁻¹ᵁ V)) :
    g.app V ≫ f.appLE _ ⊤ a = t.appLE V ⊤ b ≫ p.appTop := by
  have aux {r s : A ⟶ D} (e : r = s) (h : ⊤ ≤ r ⁻¹ᵁ V) (j : ⊤ ≤ s ⁻¹ᵁ V) :
      r.appLE V ⊤ h = s.appLE V ⊤ j := by subst s; rfl
  refine (Scheme.Hom.comp_appLE f g V ⊤ a).symm.trans ?_
  have e := Scheme.Hom.appLE_comp_appLE p t V ⊤ ⊤ b (by simp)
  refine (aux eq _ _).trans (e.symm.trans ?_)
  exact congrArg (t.appLE V ⊤ b ≫ ·) p.app_eq_appLE.symm

theorem mean_smul (y : T ⟶ Over.mk q.left) (a : ⊤ ≤ T.hom ⁻¹ᵁ U)
    (r : Γ(X.left, U)) (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    mean h M y a (q.left.app U r • v) =
      T.hom.appLE U ⊤ a r • mean h M y a v := by
  unfold mean readAt
  rw [bigSectionsRestrictLE_apply, bigSectionsRestrictLE_apply, map_smulₛₗ, Hom.app_smul]
  rw [← avg_smul]
  have eq : (orbit h y).left ≫ q.left = (proj X n T).left ≫ T.hom :=
    (Over.w (orbit h y)).trans (Over.w (proj X n T)).symm
  apply congrArg (avg X n M T)
  apply congrArg (· • _)
  exact ConcreteCategory.congr_hom (scalars _ _ _ _ eq U a _) r

theorem mean_res (y : T ⟶ Over.mk q.left) {V : X.left.Opens} (i : V ⟶ U)
    (a : ⊤ ≤ T.hom ⁻¹ᵁ U) (b : ⊤ ≤ T.hom ⁻¹ᵁ V)
    (v : Γ((pullback q.left).obj M, q.left ⁻¹ᵁ U)) :
    mean h M y b (((pullback q.left).obj M).presheaf.map
      (homOfLE (q.left.preimage_mono i.le)).op v) = mean h M y a v := by
  unfold mean readAt
  erw [bigSectionsRestrictLE_map M _ _ (homOfLE (q.left.preimage_mono i.le))]

end Surfaces.Eff.Mu
