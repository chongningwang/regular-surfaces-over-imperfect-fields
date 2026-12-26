/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FramePower
public import Surfaces.Eff.LocalFrames

/-! # Transport of tensor powers through a comparison on local frames

The same scalar relates corresponding frames on both sides. Local
expressions therefore glue even if the original line has no global frame.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

open LineFrame

variable {X Y Z : Scheme.{u}} {K : InvertibleSheaf Y} {L : InvertibleSheaf X}
  {N : InvertibleSheaf Z} {q : Y ⟶ X} {p : Y ⟶ Z}

/-- A scalar-equivariant comparison on test schemes over Y. -/
structure FrameComparison (K : InvertibleSheaf Y) (q : Y ⟶ X) (L : InvertibleSheaf X) where
  map : ∀ {T : Scheme.{u}} (a : T ⟶ Y) {w : T ⟶ X}, a ≫ q = w →
    LineFrame K a → LineFrame L w
  scalar : ∀ {T : Scheme.{u}} (a : T ⟶ Y) {w : T ⟶ X} (ha : a ≫ q = w)
    (u : Γ(T, ⊤)ˣ) (c : LineFrame K a), map a ha (scale u c) = scale u (map a ha c)
  natural : ∀ {T W : Scheme.{u}} (a : T ⟶ Y) (s : W ⟶ T)
    {w : T ⟶ X} {v : W ⟶ X} (ha : a ≫ q = w) (hb : (s ≫ a) ≫ q = v)
    (hs : s ≫ w = v) (c : LineFrame K a),
    (map a ha c).res s hs = map (s ≫ a) hb (c.res s rfl)

namespace FrameComparison

@[expose] noncomputable def refl (K : InvertibleSheaf Y) : FrameComparison K (𝟙 Y) K where
  map := fun {_} a {_} ha c ↦ c.res (𝟙 _) (by rw [Category.id_comp, ← ha, Category.comp_id])
  scalar := fun {_} a {_} ha u c ↦ by rw [res_scale, unitMap_id]
  natural := fun {_ _} a s {_ _} ha hb hs c ↦ by rw [res_res, res_res]; simp

variable (P : FrameComparison K p N) (Q : FrameComparison K q L) (n : ℕ)
  (b : LineFrame (tensorPower N n) p)

private noncomputable def coord {T : Scheme.{u}} (a : T ⟶ Y) (c : LineFrame K a) :
    Γ(T, ⊤)ˣ :=
  (exists_scale ((P.map a rfl c).pow n) (b.res a rfl)).choose

private theorem coord_eq {T : Scheme.{u}} (a : T ⟶ Y) (c : LineFrame K a) :
    scale (P.coord n b a c) ((P.map a rfl c).pow n) = b.res a rfl :=
  (exists_scale _ _).choose_spec.1

/-- Transfer a frame of a tensor power using two local comparisons.
The conclusion specifies its coordinates in every local frame. -/
theorem transport :
    ∃ e : LineFrame (tensorPower L n) q, ∀ {T : Scheme.{u}} (a : T ⟶ Y)
      {v : T ⟶ Z} {w : T ⟶ X} (hp : a ≫ p = v) (hq : a ≫ q = w)
      (c : LineFrame K a) (u : Γ(T, ⊤)ˣ),
      b.res a hp = scale u ((P.map a hp c).pow n) →
      e.res a hq = scale u ((Q.map a hq c).pow n) := by
  let F := fun {T : Scheme.{u}} (a : T ⟶ Y) {w : T ⟶ X} (ha : a ≫ q = w)
    (c : LineFrame K a) ↦ scale (P.coord n b a c) ((Q.map a ha c).pow n)
  have glue := LineFrame.glue K q (L := tensorPower L n) F
  suffices ∃ e : LineFrame (tensorPower L n) q, ∀ {T : Scheme.{u}} (a : T ⟶ Y)
      {w : T ⟶ X} (ha : a ≫ q = w) (c : LineFrame K a), e.res a ha = F a ha c by
    obtain ⟨e, he⟩ := this
    refine ⟨e, ?_⟩
    intro T a v w hp hq c u hu
    subst v
    rw [he a hq c]
    exact congrArg (fun z ↦ scale z ((Q.map a hq c).pow n))
      (scale_inj ((P.coord_eq n b a c).trans hu))
  apply glue
  intro T W a s w v t ht ha hb hs c c'
  subst t
  obtain ⟨u, rfl, -⟩ := exists_scale (c.res s rfl) c'
  have hr := congrArg (fun e : LineFrame (tensorPower N n) (a ≫ p) ↦
    e.res s (Category.assoc s a p).symm) (P.coord_eq n b a c)
  rw [res_scale, res_pow, P.natural a s rfl rfl _ c, res_res,
    ← P.coord_eq n b (s ≫ a) (scale u (c.res s rfl)), P.scalar, pow_scale,
    ← scale_mul] at hr
  dsimp only [F]
  rw [res_scale, res_pow, Q.natural a s ha hb hs, Q.scalar, pow_scale,
    ← scale_mul, scale_inj hr]

end FrameComparison

end Surfaces.Eff
