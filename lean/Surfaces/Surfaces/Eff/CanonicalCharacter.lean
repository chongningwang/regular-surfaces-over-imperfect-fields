/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TorsorDuality

/-! # Canonical character descent

This is Lemma canonical-character-descent of eff. Finite duality enters
in split charts only. The invariant generator, the coordinate change,
descent of tensor powers and finiteness of the character are proved here.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {P H T W X Y : Over (Spec (.of k))}
  {q : Y ⟶ X} {x : T ⟶ Y} {z : T ⟶ P}
  [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left} {L : InvertibleSheaf X.left}
  {χ : Γ(H.left, ⊤)ˣ}

theorem FrameWeight.change [IsIso Y.hom.appTop] {e : LineFrame L q.left}
    (a : FrameWeight d e χ) (e' : LineFrame L q.left) : FrameWeight d e' χ := by
  obtain ⟨u, rfl, -⟩ := LineFrame.exists_scale e e'
  obtain ⟨v, rfl⟩ := (unitMap_bijective Y.hom).surjective u
  intro T s x w ha hx
  rw [LineFrame.res_scale, LineFrame.res_scale, ← unitMap_comp, ← unitMap_comp, Over.w,
    Over.w, a s x ha hx, ← LineFrame.scale_mul, ← LineFrame.scale_mul, mul_comm]

/-- All canonical generators have the same character and it detects every
trivial tensor power downstairs. -/
structure CanonicalCharacter (ρ : FrameAction d K) (L : InvertibleSheaf X.left)
    (χ : Γ(H.left, ⊤)ˣ) : Prop where
  character : IsCharacter H χ
  action : ∀ b : LineFrame K (𝟙 Y.left), FrameEigen ρ b χ
  positive : 0 < orderOf χ
  order : orderOf (mk L) = orderOf χ
  powers : ∀ n : ℕ, mk L ^ n = 1 ↔ χ ^ n = 1

variable [IsFinite H.hom] [IsIso Y.hom.appTop] {n : ℕ}

/-- The canonical order equals the order of the character on the generators
upstairs. This uses actual finite group schemes, including nonreduced ones. -/
theorem canonical_character_descent (duality : FiniteFrameDuality k)
    (h : FiniteTorsor d q) (cases : CharacterCases H)
    (hy : TopLine n Y K) (hx : TopLine n X L) (trivial : mk K = 1) :
    ∃! χ, CanonicalCharacter (duality.action d hy) L χ := by
  have : IsProper Y.hom := hy.1
  obtain ⟨M⟩ := hopfModel H
  have := M.finite
  obtain ⟨I⟩ := M.integral cases
  let D := duality.comparison d q h.finite h.flat (fun s x ↦ h.invariant s x)
    hy hx I.form I.generates
  obtain ⟨b⟩ := (LineFrame.nonempty_iff K).mpr trivial
  obtain ⟨χ, a⟩ := FrameWeight.exists_weight h (h.inducedFrame M I D b)
  have c : IsCharacter H χ := a.character h
  refine ⟨χ, ⟨c, ?_, c.finite.orderOf_pos, a.order h, a.pow_iff h⟩, ?_⟩
  · intro b'
    exact (h.action_iff_weight M I D b' χ).mpr (a.change _)
  · intro ψ g
    exact FrameWeight.unique h ((h.action_iff_weight M I D b ψ).mp (g.action b)) a

theorem canonical_order_of_eigen (duality : FiniteFrameDuality k)
    (h : FiniteTorsor d q) (cases : CharacterCases H)
    (hy : TopLine n Y K) (hx : TopLine n X L)
    (b : LineFrame K (𝟙 Y.left)) (a : FrameEigen (duality.action d hy) b χ) :
    orderOf (mk L) = orderOf χ := by
  have : IsProper Y.hom := hy.1
  obtain ⟨M⟩ := hopfModel H
  have := M.finite
  obtain ⟨I⟩ := M.integral cases
  let D := duality.comparison d q h.finite h.flat (fun s x ↦ h.invariant s x)
    hy hx I.form I.generates
  exact FrameWeight.order h ((h.action_iff_weight M I D b χ).mp a)

end Surfaces.Eff
