/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TorsorIndependence

/-! # Agreement with every split comparison -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open LineFrame Scheme.Modules MonoidalCategory
open scoped CategoryTheory.MonObj

section

variable {U V : Scheme.{u}} {q : V ⟶ U} {K : InvertibleSheaf V} {L : InvertibleSheaf U}

/-- The ratio of two comparisons of frames descends to a global unit,
even when neither line has a global generator. -/
theorem FrameComparison.differ (P Q : FrameComparison K q L) :
    ∃ u : Γ(V, ⊤)ˣ, ∀ {W : Scheme.{u}} (a : W ⟶ V) {w} (h : a ≫ q = w) (b : LineFrame K a),
      Q.map a h b = scale (unitMap a u) (P.map a h b) := by
  let r {W : Scheme.{u}} (a : W ⟶ V) (b : LineFrame K a) :=
    (exists_scale (P.map a rfl b) (Q.map a rfl b)).choose
  have hr {W : Scheme.{u}} (a : W ⟶ V) (b : LineFrame K a) :
      scale (r a b) (P.map a rfl b) = Q.map a rfl b := (exists_scale _ _).choose_spec.1
  obtain ⟨c⟩ := (nonempty_iff (tensorPower K 0)).mpr (by rw [mk_tensorPower, pow_zero])
  let F {W : Scheme.{u}} (a : W ⟶ V) {w} (e : a ≫ 𝟙 V = w) (b : LineFrame K a) :=
    scale (r a b) (c.res a e)
  obtain ⟨l, hl⟩ := LineFrame.glue K (𝟙 V) F (by
    intro T W a s w v b e ha hb hs t t'
    subst b
    obtain ⟨u, rfl, -⟩ := exists_scale (t.res s rfl) t'
    have eq := congrArg (fun x : LineFrame L (a ≫ q) ↦ x.res s (Category.assoc s a q).symm)
      (hr a t)
    rw [res_scale, P.natural a s rfl rfl _ t, Q.natural a s rfl rfl _ t] at eq
    have eq' := hr (s ≫ a) (scale u (t.res s rfl))
    rw [P.scalar, Q.scalar, ← eq, ← scale_mul, ← scale_mul, mul_comm u] at eq'
    dsimp only [F]
    rw [res_scale, res_res, mul_right_cancel (scale_inj eq')])
  obtain ⟨u, rfl, -⟩ := exists_scale c l
  refine ⟨u, ?_⟩
  intro W a w h b
  subst w
  have eq := hl a rfl b
  dsimp only [F] at eq
  rw [res_scale] at eq
  rw [scale_inj eq, hr]

end

variable {k : Type u} [Field k] {H X Y : Over (Spec (.of k))}
  {q : Y ⟶ X} [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left}
  {L : InvertibleSheaf X.left} {n : ℕ}

/-- Any linearization admitting the split comparison agrees with the one
constructed from finite duality, including on infinitesimal points. -/
theorem FiniteTorsor.action_unique [IsIso Y.hom.appTop] (h : FiniteTorsor d q)
    (M : HopfModel H) (I : BiIntegral k M.A) (hy : TopLine n Y K) (hx : TopLine n X L)
    {ρ : FrameAction d K} (D : SplitDuality q L ρ I.form) :
    ρ = h.canonicalAction M I hy hx := by
  have := M.finite
  let E := (h.canonicalPairing M I hy hx).toSplitDuality I.generates
  obtain ⟨u, hu⟩ := (h.frameComparison M I D).differ (h.frameComparison M I E)
  obtain ⟨v, rfl⟩ := (unitMap_bijective Y.hom).surjective u
  apply FrameAction.ext_pull
  intro T s x y e b
  subst y
  apply (E.frame (h.chart M x) rfl).injective
  rw [h.compare M I E s x rfl (h.left s x), ← h.frameComparison_map M I E x,
    ← h.frameComparison_map M I E (d.act s x), hu, hu, h.frameComparison_map M I D x,
    h.frameComparison_map M I D (d.act s x), h.compare M I D s x rfl (h.left s x),
    ← unitMap_comp, ← unitMap_comp, Over.w, Over.w]

/-- The older interface gives the same action whenever it is available. -/
theorem FiniteTorsor.action_eq_of_duality [IsIso Y.hom.appTop] (h : FiniteTorsor d q)
    (M : HopfModel H) (I : BiIntegral k M.A) (hy : TopLine n Y K) (hx : TopLine n X L)
    (δ : FiniteFrameDuality k) : δ.action d hy = h.canonicalAction M I hy hx := by
  have := M.finite
  exact h.action_unique M I hy hx (δ.comparison d q h.finite h.flat
    (fun s x ↦ h.invariant s x) hy hx I.form I.generates)

/-- The numerical conclusion of Lemma 8.1 without any choice of linearization. -/
theorem canonical_order_of_torsor [IsFinite H.hom] [IsIso Y.hom.appTop]
    (h : FiniteTorsor d q) (cases : CharacterCases H)
    (hy : TopLine n Y K) (hx : TopLine n X L) (finite : IsOfFinOrder (mk K)) :
    ∃ χ : Γ(H.left, ⊤)ˣ, IsCharacter H χ ∧ 0 < orderOf χ ∧
      orderOf (mk L) = orderOf (mk K) * orderOf χ ∧
      ∀ r : ℕ, mk L ^ (orderOf (mk K) * r) = 1 ↔ χ ^ r = 1 := by
  obtain ⟨M, I, χ, a, -⟩ := canonical_character_descent_of_torsor h cases hy hx finite
  exact ⟨χ, a.character, a.positive, a.order, a.powers⟩

end Surfaces.Eff
