/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootFactor
public import Surfaces.Eff.CartierFrobenius
public import Surfaces.Eff.HeightCover
public import Surfaces.Eff.Modification
public import Surfaces.Eff.SteinModification
public import TauCeti.AlgebraicGeometry.Normalization.Modification

/-! # Absolute Frobenius via a normal modification of the base -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Eff

universe u

variable {X Y W : Scheme.{u}}

private theorem normalize_lift [IsIntegral W] [IsNormalScheme W] [IsIntegral Y]
    (d : W ⟶ Y) [IsDominant d] :
    let j := Y.fromSpecStalk (genericPoint Y)
    ∃ c : W ⟶ j.normalization, c ≫ j.fromNormalization = d := by
  intro j
  let i := W.fromSpecStalk (genericPoint W)
  let ν := j.fromNormalization
  let v := pullback.lift i (Spec.map d.functionFieldMap ≫ j.toNormalization)
    (show i ≫ d = _ ≫ ν by
      rw [Category.assoc, show j.toNormalization ≫ ν = j from j.toNormalization_fromNormalization]
      exact d.SpecMap_functionFieldMap_fromSpecStalk.symm)
  obtain ⟨s, hs, -⟩ := extend_generic (𝟙 W) (pullback.fst d ν) v (by
    rw [Category.comp_id, show v ≫ _ = _ from pullback.lift_fst ..])
  refine ⟨s ≫ pullback.snd d ν, ?_⟩
  change (_ ≫ _) ≫ ν = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]

/-- The reduced pullback remains birational even when the reverse map is nonflat. -/
private theorem graph_modification [IsIntegral W] [IsIntegral X] [IsIntegral Y]
    (π : W ⟶ Y) [IsModification π] (g : X ⟶ Y) [IsUniversalHomeomorphism g] :
    IsModification (pullback.snd π g) := by
  let v := pullback.fst π g
  let m := pullback.snd π g
  have sq := IsPullback.of_hasPullback π g
  have : IrreducibleSpace (pullback π g : Scheme) :=
    (IsUniversalHomeomorphism.isHomeomorph v).homeomorph.symm.surjective.irreducibleSpace
      (IsUniversalHomeomorphism.isHomeomorph v).homeomorph.symm.continuous
  obtain ⟨U, hu, -, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := π)
  obtain ⟨_, t⟩ := FieldLimit.restrict_square sq U
  have h := hu.nonempty.preimage g.surjective
  exact ⟨⟨g ⁻¹ᵁ U, (g ⁻¹ᵁ U).isOpen.dense h, (m ⁻¹ᵁ g ⁻¹ᵁ U).isOpen.dense
    (h.preimage m.surjective), t.isIso_fst_of_isIso⟩⟩

/-- Factor Frobenius on a modification through a normal modification of the base. -/
theorem integral_frobenius_graph {k : Type u} [Field k] [IsIntegral X] [IsIntegral W] [IsIntegral Y]
    [IsNormalScheme W] (x : X ⟶ Spec (.of k)) [IsProper x]
    (π : W ⟶ Y) [IsModification π] (f : Y ⟶ X) [IsFinite f]
    (g : X ⟶ Y) [IsUniversalHomeomorphism g] {p : ℕ} [Fact p.Prime]
    (hy : (p : Γ(Y, ⊤)) = 0) (fg : f ≫ g = Y.frobenius p hy) :
    ∃ (Q : Scheme.{u}) (_ : IsIntegral Q) (_ : IsNormalScheme Q)
      (a : Q ⟶ X) (b : Q ⟶ W) (c : W ⟶ Q), IsModification a ∧ IsIntegralHom b ∧ b ≫ π = a ≫ g ∧
        c ≫ b = W.frobenius p (Scheme.natCast_eq_zero_of_hom π hy) := by
  let F := W.frobenius p (Scheme.natCast_eq_zero_of_hom π hy)
  let d := pullback.lift F (π ≫ f) (show F ≫ π = _ ≫ g by
    rw [Category.assoc, fg, Scheme.frobenius_naturality])
  have : Surjective d := by
    have : Surjective (d ≫ pullback.fst π g) := by
      rw [show d ≫ _ = F from pullback.lift_fst ..]
      unfold F
      infer_instance
    exact ⟨fun z ↦ let ⟨w, hw⟩ := (d ≫ pullback.fst π g).surjective (pullback.fst π g z);
                    ⟨w, (IsUniversalHomeomorphism.isHomeomorph (pullback.fst π g)).injective hw⟩⟩
  have := isNoetherian_of_finiteType (π ≫ f ≫ x)
  have : Surjective d.imageι := by
    have : Surjective (d.toImage ≫ d.imageι) := by rw [d.toImage_imageι]; infer_instance
    exact ⟨fun z ↦ let ⟨w, hw⟩ := (d.toImage ≫ d.imageι).surjective z; ⟨d.toImage w, hw⟩⟩
  have := graph_modification π g
  let m := d.imageι ≫ pullback.snd π g
  have : IsModification m := Stein.reduce_comp _ _
  let j := d.image.fromSpecStalk (genericPoint d.image)
  have := isNoetherian_of_finiteType (m ≫ x)
  have : IsFinite j.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType (m ≫ x)
  have : IsModification j.fromNormalization := by unfold j; infer_instance
  obtain ⟨c, hc⟩ := normalize_lift d.toImage
  refine ⟨j.normalization, inferInstance,
    isNormalScheme_normalization_of_field (K := d.image.functionField) j,
    j.fromNormalization ≫ m, j.fromNormalization ≫ d.imageι ≫ pullback.fst π g,
    c, inferInstance, inferInstance, ?_, ?_⟩
  · simp only [m, Category.assoc, pullback.condition]
  · rw [← Category.assoc, hc, ← Category.assoc, d.toImage_imageι]
    exact pullback.lift_fst ..

theorem frobenius_graph {k : Type u} [Field k] [IsIntegral X] [IsIntegral W] [IsIntegral Y]
    [IsNormalScheme W] (x : X ⟶ Spec (.of k)) [IsProper x]
    (π : W ⟶ Y) [IsModification π] (f : Y ⟶ X) [IsFinite f]
    (g : X ⟶ Y) [IsUniversalHomeomorphism g] {p : ℕ} [Fact p.Prime]
    (hy : (p : Γ(Y, ⊤)) = 0) (fg : f ≫ g = Y.frobenius p hy) :
    ∃ (Q : Scheme.{u}) (_ : IsIntegral Q) (_ : IsNormalScheme Q)
      (a : Q ⟶ X) (b : Q ⟶ W) (c : W ⟶ Q), IsModification a ∧ b ≫ π = a ≫ g ∧
        c ≫ b = W.frobenius p (Scheme.natCast_eq_zero_of_hom π hy) := by
  obtain ⟨Q, i, n, a, b, c, m, _, sq, fac⟩ :=
    integral_frobenius_graph x π f g hy fg
  exact ⟨Q, i, n, a, b, c, m, sq, fac⟩

open Surfaces.Red TauCeti.AlgebraicGeometry.LineBundleClass Scheme.IdealSheafData

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] {p : ℕ} [Fact p.Prime]

private theorem frobenius_ideal {I : X.IdealSheafData} (e : I.IsEffectiveCartier)
    (hx : (p : Γ(X, ⊤)) = 0) :
    LineBundleClass.pullback (X.frobenius p hx) (mk e.toInvertibleSheaf) =
      mk e.toInvertibleSheaf ^ p := by
  have c : (I.comap (X.frobenius p hx)).IsEffectiveCartier := by
    rw [frobenius_cartier e hx]
    exact TauCeti.isEffectiveCartier_pow e p
  rw [e.pullback_mk_toInvertibleSheaf c]
  generalize he : I.comap (X.frobenius p hx) = J at c ⊢
  -- Transport the Cartier proof along the equality of ideals.
  have eq : J = I ^ p := he.symm.trans (frobenius_cartier e hx)
  clear he
  subst J
  exact mk_toInvertibleSheaf_pow e p

/-- Frobenius raises every line class on a regular surface to its p-th power. -/
theorem frobenius_line (h : RegularSurface k X) (hx : (p : Γ(X, ⊤)) = 0)
    (H : LineBundleClass X) : LineBundleClass.pullback (X.frobenius p hx) H = H ^ p := by
  obtain ⟨D, rfl⟩ := h.line_surjective H
  induction D using Finsupp.induction_linear with
  | zero => rw [h.line_zero, pullback_one, one_pow]
  | add A B ih jh => rw [h.line_add, pullback_mul, ih, jh, mul_pow]
  | single i n =>
    have e : h.line (Finsupp.single i n) = (mk (h.cartier i).toInvertibleSheaf)⁻¹ ^ n := by
      by_cases hn : n = 0 <;> simp [RegularSurface.line, hn]
    rw [e, pullback_zpow, pullback_inv, frobenius_ideal _ hx, ← inv_pow]
    simp only [← zpow_natCast, ← zpow_mul, mul_comm]

/-- The same graph works for every twist, with no field-linearity required of Frobenius. -/
theorem HeightCover.integral_frobenius_graph [CharP k p] (b : HeightCover k X p)
    (h : RegularSurface k X) [IsIntegral W] [IsNormalScheme W]
    (π : W ⟶ b.Y) [IsModification π] :
    ∃ (Q : Scheme.{u}) (_ : IsIntegral Q) (_ : IsNormalScheme Q)
      (a : Q ⟶ X) (u : Q ⟶ W) (c : W ⟶ Q), IsModification a ∧ IsIntegralHom u ∧
      c ≫ u = W.frobenius p (Scheme.natCast_eq_zero_of_hom
        (π ≫ b.f ≫ X ↘ Spec (.of k)) (Eff.characteristic k p)) ∧
      ∀ H : LineBundleClass X, LineBundleClass.pullback u
        (LineBundleClass.pullback π (LineBundleClass.pullback b.f H)) =
        LineBundleClass.pullback a (H ^ p) := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (Eff.characteristic k p)
  obtain ⟨g, gf, fg, gh, -⟩ := root_factor b.f hx b.generic
  obtain ⟨Q, i, n, a, u, c, modif, integral, sq, fac⟩ :=
    Eff.integral_frobenius_graph (X ↘ Spec (.of k)) π b.f g _ fg
  refine ⟨Q, i, n, a, u, c, modif, integral, fac, fun H ↦ ?_⟩
  rw [pullback_comp, sq, ← pullback_comp, pullback_comp g, gf, frobenius_line h]

theorem HeightCover.frobenius_graph [CharP k p] (b : HeightCover k X p)
    (h : RegularSurface k X) [IsIntegral W] [IsNormalScheme W]
    (π : W ⟶ b.Y) [IsModification π] :
    ∃ (Q : Scheme.{u}) (_ : IsIntegral Q) (_ : IsNormalScheme Q)
      (a : Q ⟶ X) (u : Q ⟶ W) (c : W ⟶ Q), IsModification a ∧
      c ≫ u = W.frobenius p (Scheme.natCast_eq_zero_of_hom
        (π ≫ b.f ≫ X ↘ Spec (.of k)) (Eff.characteristic k p)) ∧
      ∀ H : LineBundleClass X, LineBundleClass.pullback u
        (LineBundleClass.pullback π (LineBundleClass.pullback b.f H)) =
        LineBundleClass.pullback a (H ^ p) := by
  obtain ⟨Q, i, n, a, u, c, m, _, fac, line⟩ := b.integral_frobenius_graph h π
  exact ⟨Q, i, n, a, u, c, m, fac, line⟩

end Surfaces.Eff
