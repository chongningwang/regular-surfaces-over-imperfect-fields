/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PairingFrames
public import Surfaces.Eff.TensorEigen

/-! # Canonical character descent for arbitrary finite canonical order

Lemma 8.1 of eff. We use the invariant comparison locally, then descend
powers of the resulting frame. Finiteness of the character gives finiteness
of the order downstairs without a separate norm argument.
-/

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

open Scheme.Modules

/-- The weight of the frame on the pullback is the eigencharacter upstairs. -/
theorem tensorEigen_of_weight {b : LineFrame (tensorPower K n) (𝟙 Y.left)}
    {e : LineFrame (tensorPower L n) q.left} (h : FiniteTorsor d q)
    (M : HopfModel H) (I : BiIntegral k M.A) (D : SplitDuality q L ρ I.form)
    (matchFrame : ∀ {T} (x : T ⟶ Y) {w : T.left ⟶ X.left} (hx : x.left ≫ q.left = w)
      (c : LineFrame K x.left) (u : Γ(T.left, ⊤)ˣ), b.atPoint x = scale u (c.pow n) →
      e.res x.left hx = scale u ((D.frame (h.chart M x) hx c).pow n))
    (a : FrameWeight d e χ) : TensorEigen ρ n b χ := by
  intro T s x c u hu
  obtain ⟨v, hv, -⟩ := exists_scale ((ρ.pull s x rfl c).pow n) (b.atPoint x)
  have eq := a s x (h.left s x) rfl
  rw [matchFrame _ _ c u hu, matchFrame _ _ _ v hv.symm, h.compare M I D s x rfl (h.left s x),
    ← scale_mul] at eq
  rw [← hv, ← scale_mul, scale_inj eq]

/-- A trivial line on a scheme with exact constants has a one-dimensional
space of sections. -/
theorem finrank_sections_of_trivial [IsIso Y.hom.appTop] (trivial : mk K = 1) :
    let _ : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
    Module.finrank k Γ(K.obj, ⊤) = 1 := by
  intro instY
  have bij : Function.Bijective (baseRingToGlobalSections k Y.left) := by
    rw [show ⇑(baseRingToGlobalSections k Y.left) =
      Y.hom.appTop ∘ (Scheme.ΓSpecIso (.of k)).inv from
        funext (baseRingToGlobalSections_apply k Y.left)]
    exact (ConcreteCategory.bijective_of_isIso Y.hom.appTop).comp
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)
  have : Nonempty Y.left := by
    by_contra! empty
    exact zero_ne_one (bij.1 (Subsingleton.elim _ _))
  rw [← mk_trivial, mk_eq_mk_iff] at trivial
  rw [← finrank_cohomology_zero_eq_finrank_globalSections,
    finrank_cohomology_congr k trivial.some 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_surjective k bij.2

/-- The character of the first trivial canonical power upstairs and its
relation to all trivial powers downstairs. -/
structure FiniteCanonicalCharacter (ρ : FrameAction d K) (L : InvertibleSheaf X.left)
    (χ : Γ(H.left, ⊤)ˣ) : Prop where
  character : IsCharacter H χ
  dimension :
    let _ : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
    Module.finrank k Γ((tensorPower K (orderOf (mk K))).obj, ⊤) = 1
  generator : Nonempty (LineFrame (tensorPower K (orderOf (mk K))) (𝟙 Y.left))
  action : ∀ b, TensorEigen ρ (orderOf (mk K)) b χ
  positive : 0 < orderOf χ
  downstairs : 0 < orderOf (mk L)
  order : orderOf (mk L) = orderOf (mk K) * orderOf χ
  divides : ∀ m : ℕ, mk L ^ m = 1 → orderOf (mk K) ∣ m
  powers : ∀ r : ℕ, mk L ^ (orderOf (mk K) * r) = 1 ↔ χ ^ r = 1

/-- Descent only needs a comparison for the chosen torsor and integral. -/
theorem canonical_character_descent_of_split [IsFinite H.hom] [IsIso Y.hom.appTop]
    [IsProper Y.hom] (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
    (D : SplitDuality q L ρ I.form) (finite : IsOfFinOrder (mk K)) :
    ∃! χ, FiniteCanonicalCharacter ρ L χ := by
  have := M.finite
  let n := orderOf (mk K)
  have triv : mk (tensorPower K n) = 1 := by rw [mk_tensorPower, pow_orderOf_eq_one]
  obtain ⟨b⟩ := (nonempty_iff _).mpr triv
  obtain ⟨e, he⟩ := h.power_frame M I D b
  obtain ⟨χ, a⟩ := FrameWeight.exists_weight h e
  have c : IsCharacter H χ := a.character h
  have div (m : ℕ) (hm : mk L ^ m = 1) : n ∣ m :=
    orderOf_dvd_of_pow_eq_one (h.power_trivial M I D m hm)
  have powers (r : ℕ) : mk L ^ (n * r) = 1 ↔ χ ^ r = 1 := by
    rw [pow_mul, ← mk_tensorPower]
    exact a.pow_iff h r
  have ord : orderOf (mk L) = n * orderOf χ := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one ((powers _).mpr (pow_orderOf_eq_one _))
    · obtain ⟨r, hr⟩ := div _ (pow_orderOf_eq_one _)
      rw [hr]
      apply (Nat.mul_dvd_mul_iff_left finite.orderOf_pos).mpr
      apply orderOf_dvd_of_pow_eq_one
      rw [← powers, ← hr, pow_orderOf_eq_one]
  refine ⟨χ, ⟨c, finrank_sections_of_trivial (Y := Y) triv, ⟨b⟩, ?_,
    c.finite.orderOf_pos, ?_, ord, div, powers⟩, ?_⟩
  · intro b'
    obtain ⟨e', he'⟩ := h.power_frame M I D b'
    exact tensorEigen_of_weight h M I D he' (a.change e')
  · rw [ord]
    exact Nat.mul_pos finite.orderOf_pos c.finite.orderOf_pos
  · intro ψ g
    exact TensorEigen.unique (g.action b) (tensorEigen_of_weight h M I D he a)

/-- Lemma 8.1 from affine transport on this torsor. No invariant chart law
or comparison for unrelated finite flat maps is required. -/
theorem canonical_character_descent_of_pairing [IsFinite H.hom] [IsIso Y.hom.appTop]
    [IsProper Y.hom] (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
    (D : PairingFrames q L ρ I.form) (finite : IsOfFinOrder (mk K)) :
    ∃! χ, FiniteCanonicalCharacter ρ L χ := by
  have := M.finite
  exact canonical_character_descent_of_split h M I (D.toSplitDuality I.generates) finite

/-- Lemma 8.1, with the finite duality comparison as an explicit input.
For a commutative group take the first alternative of CharacterCases. -/
theorem canonical_character_descent_of_finite_order [IsFinite H.hom] [IsIso Y.hom.appTop]
    (duality : FiniteFrameDuality k) (h : FiniteTorsor d q) (cases : CharacterCases H)
    {dim : ℕ} (hy : TopLine dim Y K) (hx : TopLine dim X L) (finite : IsOfFinOrder (mk K)) :
    ∃! χ, FiniteCanonicalCharacter (duality.action d hy) L χ := by
  have : IsProper Y.hom := hy.1
  obtain ⟨M⟩ := hopfModel H
  have := M.finite
  obtain ⟨I⟩ := M.integral cases
  let D := duality.comparison d q h.finite h.flat (fun s x ↦ h.invariant s x)
    hy hx I.form I.generates
  exact canonical_character_descent_of_split h M I D finite

end Surfaces.Eff
