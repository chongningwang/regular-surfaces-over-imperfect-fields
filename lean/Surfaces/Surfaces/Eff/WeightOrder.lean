/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FrameWeight

/-! # The order of a line trivialized by a torsor

A weighted frame gives a character by associativity. Its tensor powers
descend precisely when the corresponding character powers are trivial.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {H X Y T : Over (Spec (.of k))}
  [GrpObj H] {d : PointAction H Y} {q : Y ⟶ X} {L M : InvertibleSheaf X.left}
  {e : LineFrame L q.left} {f : LineFrame M q.left} {χ ψ : Γ(H.left, ⊤)ˣ}

namespace FrameWeight

theorem with_point (h : FiniteTorsor d q) (a : FrameWeight d e χ)
    (s t : T ⟶ H) (x : T ⟶ Y) :
    unitMap (s * t).left χ = unitMap s.left χ * unitMap t.left χ := by
  have m := a (s * t) x (h.left _ _) rfl
  have n := a s (d.act t x) ((h.left _ _).trans (h.left _ _)) (h.left t x)
  rw [a t x (h.left _ _) rfl, ← LineFrame.scale_mul] at n
  apply LineFrame.scale_inj (e := e.res x.left rfl)
  exact m.symm.trans (by simpa only [d.mul] using n)

theorem trivial_of_one (h : FiniteTorsor d q) (a : FrameWeight d e 1) : mk L = 1 := by
  have := h.flat
  have := h.finite
  have := h.surjective
  apply e.of_compatible
  intro W w y x hy hx
  let T := Over.mk (x ≫ Y.hom)
  let f : T ⟶ Y := Over.homMk x rfl
  let g : T ⟶ Y := Over.homMk y (by
    change y ≫ Y.hom = x ≫ Y.hom
    rw [← Over.w q, ← Category.assoc, ← Category.assoc, hy, hx])
  obtain ⟨s, eq, -⟩ := h.relation f g (Over.OverMorphism.ext (hx.trans hy.symm))
  have r := a s f (w := w) (by rw [eq]; exact hy) hx
  simpa only [eq, map_one, LineFrame.scale_one] using! r

variable [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [IsIso Y.hom.appTop]

theorem character (h : FiniteTorsor d q) (a : FrameWeight d e χ) : IsCharacter H χ := by
  intro T s t
  apply (unitMap_fst T Y).injective
  rw [map_mul, ← unitMap_comp, ← unitMap_comp, ← unitMap_comp, ← Over.comp_left,
    ← Over.comp_left, ← Over.comp_left, MonObj.comp_mul]
  exact with_point h a _ _ (snd T Y)

omit [QuasiCompact Y.hom] [QuasiSeparated Y.hom] in
theorem of_trivial (l : mk L = 1) (e : LineFrame L q.left) : FrameWeight d e 1 := by
  obtain ⟨r⟩ := (LineFrame.nonempty_iff L).mpr l
  obtain ⟨v, rfl, -⟩ := LineFrame.exists_scale (r.res q.left (Category.comp_id _)) e
  obtain ⟨u, rfl⟩ := (unitMap_bijective Y.hom).surjective v
  intro T s x w ha hx
  rw [map_one, LineFrame.scale_one, LineFrame.res_scale, LineFrame.res_scale,
    ← unitMap_comp, ← unitMap_comp, Over.w, Over.w, LineFrame.res_res, LineFrame.res_res]
  simp only [ha, hx]

theorem trivial_iff (h : FiniteTorsor d q) (a : FrameWeight d e χ) :
    mk L = 1 ↔ χ = 1 :=
  ⟨fun l ↦ unique h a (of_trivial l e), fun r ↦ trivial_of_one h (r ▸ a)⟩

omit [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [IsIso Y.hom.appTop] in
theorem power (a : FrameWeight d e χ) (n : ℕ) :
    ∃ (N : InvertibleSheaf X.left) (g : LineFrame N q.left),
      mk N = mk L ^ (n + 1) ∧ FrameWeight d g (χ ^ (n + 1)) := by
  induction n with
  | zero => exact ⟨L, e, by simp, by rw [zero_add, pow_one]; exact a⟩
  | succ n ih =>
    obtain ⟨N, g, m, w⟩ := ih
    refine ⟨N.tensorProduct L, g.tensor e, ?_, ?_⟩
    · rw [pow_succ _ (n + 1), ← m]
      exact mk_tensorProduct _ _
    · rw [pow_succ _ (n + 1)]
      exact w.tensor a

theorem pow_iff (h : FiniteTorsor d q) (a : FrameWeight d e χ) (n : ℕ) :
    mk L ^ n = 1 ↔ χ ^ n = 1 := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨N, g, m, w⟩ := a.power n
    rw [← m]
    exact trivial_iff h w

theorem order (h : FiniteTorsor d q) (a : FrameWeight d e χ) :
    orderOf (mk L) = orderOf χ := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((pow_iff h a _).mpr (pow_orderOf_eq_one _))
  · exact orderOf_dvd_of_pow_eq_one ((pow_iff h a _).mp (pow_orderOf_eq_one _))

end FrameWeight

end Surfaces.Eff
