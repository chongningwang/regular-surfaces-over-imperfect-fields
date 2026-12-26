/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FrameTransport
public import Surfaces.Eff.CanonicalCharacter

/-! # The character on a tensor power of a linearized line -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory LineFrame
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {H T W X Y : Over (Spec (.of k))}
  {q : Y ⟶ X} [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left}
  {L : InvertibleSheaf X.left} {ρ : FrameAction d K} {n : ℕ} {χ ψ : Γ(H.left, ⊤)ˣ}

/-- Compute pullback locally in any frame c of the original line.
The tensor power can be globally trivial even when the line is not. -/
@[expose] def TensorEigen (ρ : FrameAction d K) (n : ℕ)
    (b : LineFrame (tensorPower K n) (𝟙 Y.left)) (χ : Γ(H.left, ⊤)ˣ) : Prop :=
  ∀ {T} (s : T ⟶ H) (x : T ⟶ Y) (c : LineFrame K (d.act s x).left) (u : Γ(T.left, ⊤)ˣ),
    b.atPoint (d.act s x) = scale u (c.pow n) →
    scale u ((ρ.pull s x rfl c).pow n) = scale (unitMap s.left χ) (b.atPoint x)

theorem TensorEigen.unique [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [IsIso Y.hom.appTop]
    {b : LineFrame (tensorPower K n) (𝟙 Y.left)} (a : TensorEigen ρ n b χ)
    (e : TensorEigen ρ n b ψ) : χ = ψ := by
  let s := fst H Y
  let x := snd H Y
  apply (unitMap_fst H Y).injective
  apply scale_inj (e := b.atPoint x)
  apply ext_local K (d.act s x).left
  intro U f c
  let t : Over.mk (f ≫ (H ⊗ Y).hom) ⟶ H ⊗ Y := Over.homMk f rfl
  have hc : LineFrame K (d.act (t ≫ s) (t ≫ x)).left := by
    rw [← d.natural]
    exact c
  obtain ⟨u, hu, -⟩ := exists_scale (hc.pow n) (b.atPoint (d.act (t ≫ s) (t ≫ x)))
  rw [res_scale, res_scale, ← unitMap_comp, ← unitMap_comp]
  have eq := (a _ _ hc u hu.symm).symm.trans (e _ _ hc u hu.symm)
  rw [← atPoint_res b x t rfl] at eq
  exact eq

namespace FiniteTorsor

variable (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
  (D : SplitDuality q L ρ I.form)

/-- Compare frames of the canonical lines on all schemes over Y. -/
@[expose] noncomputable def frameComparison : FrameComparison K q.left L where
  map := fun {_} a {_} ha ↦
    D.frame (h.chart M (Over.homMk a rfl : Over.mk (a ≫ Y.hom) ⟶ Y)) ha
  scalar := by
    intro T a w ha u c
    exact D.scale _ _ _ _
  natural := by
    intro T W a s w v ha hb hs c
    let x : Over.mk (a ≫ Y.hom) ⟶ Y := Over.homMk a rfl
    let y : Over.mk ((s ≫ a) ≫ Y.hom) ⟶ Y := Over.homMk (s ≫ a) rfl
    let t : Over.mk ((s ≫ a) ≫ Y.hom) ⟶ Over.mk (a ≫ Y.hom) :=
      Over.homMk s (Category.assoc _ _ _).symm
    have eq : t ≫ x = y := by ext; rfl
    exact D.restrict (h.chart M x) t (h.chart M y) eq (MonObj.comp_one t)
      (fun r g ↦ by simp only [chart, ← eq, Category.assoc]) ha hb hs c

theorem frameComparison_map (x : T ⟶ Y) {w : T.left ⟶ X.left}
    (hx : x.left ≫ q.left = w) (c : LineFrame K x.left) :
    (h.frameComparison M I D).map x.left hx c = D.frame (h.chart M x) hx c := by
  let y : Over.mk (x.left ≫ Y.hom) ⟶ Y := Over.homMk x.left rfl
  let t : T ⟶ Over.mk (x.left ≫ Y.hom) :=
    Over.homMk (𝟙 T.left) ((Category.id_comp _).trans (Over.w x))
  have eq : t ≫ y = x := by ext; exact Category.id_comp _
  have r := D.restrict (h.chart M y) t (h.chart M x) eq (MonObj.comp_one t)
    (fun a g ↦ by simp only [chart, ← eq, Category.assoc]) hx hx (Category.id_comp _) c
  change ((h.frameComparison M I D).map x.left hx c).res (𝟙 T.left) (Category.id_comp _) =
    D.frame (h.chart M x) hx (c.res (𝟙 T.left) (Category.id_comp _)) at r
  rwa [res_id, res_id] at r

/-- Match every local expression of a global tensor generator with the
corresponding expression on the pullback from the quotient. -/
theorem power_frame (b : LineFrame (tensorPower K n) (𝟙 Y.left)) :
    ∃ e : LineFrame (tensorPower L n) q.left, ∀ {T} (x : T ⟶ Y)
      {w : T.left ⟶ X.left} (hx : x.left ≫ q.left = w) (c : LineFrame K x.left)
      (u : Γ(T.left, ⊤)ˣ), b.atPoint x = scale u (c.pow n) →
      e.res x.left hx = scale u ((D.frame (h.chart M x) hx c).pow n) := by
  obtain ⟨e, he⟩ := (FrameComparison.refl K).transport (h.frameComparison M I D) n b
  refine ⟨e, ?_⟩
  intro T x w hx c u hu
  rw [← h.frameComparison_map M I D x hx]
  apply he x.left (Category.comp_id _) hx c u
  simpa only [FrameComparison.refl, res_id, atPoint] using hu

include h M I D in
theorem power_trivial (m : ℕ) (hm : LineBundleClass.mk L ^ m = 1) :
    LineBundleClass.mk K ^ m = 1 := by
  rw [← mk_tensorPower, ← nonempty_iff] at hm ⊢
  obtain ⟨b⟩ := hm
  obtain ⟨e, -⟩ := (h.frameComparison M I D).transport (FrameComparison.refl K) m
    (b.res q.left (Category.comp_id _))
  exact ⟨e⟩

end FiniteTorsor

end Surfaces.Eff
