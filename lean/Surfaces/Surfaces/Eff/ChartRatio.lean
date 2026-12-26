/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartCoordinates

/-! # The unit comparing two generators of the relative dual -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
open Algebra.TensorProduct

namespace Surfaces.Eff.AffineTest

universe u

variable {k A R S : Type u} [Field k] [CommRing A] [Algebra k A]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {X Y T W H : Over (Spec (.of k))} {q : Y ⟶ X} {x : T ⟶ Y} {z z' : T ⟶ SpecOver k A}

open FixedDual

section
variable {B : Type u} [CommRing B] [Algebra R B] {φ ψ : B →ₗ[R] R}

theorem detect (h : Perfect φ) {u v : B} (e : ∀ b, φ (b * u) = φ (b * v)) : u = v := by
  apply h.generator.injective
  ext b
  exact e b

theorem multiple (h : Perfect φ) (ψ : B →ₗ[R] R) (g : B ≃ₐ[R] B) :
    ∃ u : B, ∀ b, φ (b * u) = ψ (g b) := by
  obtain ⟨u, hu⟩ := h.generator.surjective (ψ.comp g.toLinearMap)
  exact ⟨u, fun b ↦ DFunLike.congr_fun hu b⟩

theorem ratio_exists (h : Perfect φ) (l : Perfect ψ) (g : B ≃ₐ[R] B) :
    ∃ u : Bˣ, ∀ b, φ (b * u.val) = ψ (g b) := by
  obtain ⟨u, hu⟩ := multiple h ψ g
  obtain ⟨v, hv⟩ := multiple l φ g.symm
  have eq : g.symm v * u = 1 := by
    apply detect h
    intro b
    rw [← mul_assoc, hu, map_mul g, AlgEquiv.apply_symm_apply, hv,
      AlgEquiv.symm_apply_apply, mul_one]
  exact ⟨⟨u, g.symm v, (mul_comm _ _).trans eq, eq⟩, hu⟩

end

theorem form_map (f : A →ₗ[k] k) (g : R →ₐ[k] S) (b : R ⊗[k] A) :
    form S f (extend A g b) = g (form R f b) := by
  induction b using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul r a =>
    change extendForm S f (extend A g _) = g (extendForm R f _)
    simp [extend]

variable [GrpObj H] {d : PointAction H Y} (h : FiniteTorsor d q) (M : HopfModel H)
  (I : BiIntegral k M.A) {v : T ⟶ SpecOver k M.A}

def transition (C : SplitChart q x v) (a : SpecOver k R ⟶ T) :=
  (exists_equiv C (h.chart M x) a).choose

theorem transition_spec (C : SplitChart q x v) (a : SpecOver k R ⟶ T) :
    specMap (ringMap (transition h M C a).toAlgHom) ≫ coord C a = coord (h.chart M x) a :=
  (exists_equiv C (h.chart M x) a).choose_spec

def mark (C : SplitChart q x z) (a : SpecOver k R ⟶ T) := (exists_mark C a).choose

theorem mark_left (C : SplitChart q x z) (a : SpecOver k R ⟶ T) :
    (mark C a).comp includeLeft = AlgHom.id k R := (exists_mark C a).choose_spec.1

theorem mark_spec (C : SplitChart q x z) (a : SpecOver k R ⟶ T) :
    specMap (mark C a) ≫ coord C a = a ≫ x := (exists_mark C a).choose_spec.2

theorem integral_perfect (R : Type u) [CommRing R] [Algebra k R] :
    Perfect (form R I.form) := by
  have := M.finite
  exact perfect_form R I.generates

def ratio (C : SplitChart q x v) (a : SpecOver k R ⟶ T)
    {φ : R ⊗[k] M.A →ₗ[R] R} (hp : Perfect φ) :=
  (ratio_exists hp (integral_perfect M I R) (transition h M C a)).choose

theorem ratio_spec (C : SplitChart q x v) (a : SpecOver k R ⟶ T)
    {φ : R ⊗[k] M.A →ₗ[R] R} (hp : Perfect φ) (b : R ⊗[k] M.A) :
    φ (b * (ratio h M I C a hp).val) = form R I.form (transition h M C a b) :=
  (ratio_exists hp (integral_perfect M I R) (transition h M C a)).choose_spec b

def value (C : SplitChart q x v) (a : SpecOver k R ⟶ T)
    {φ : R ⊗[k] M.A →ₗ[R] R} (hp : Perfect φ) : Rˣ :=
  Units.map (mark C a).toMonoidHom (ratio h M I C a hp)

variable {y : W ⟶ Y} {w : W ⟶ SpecOver k M.A}

theorem value_natural (C : SplitChart q x v) (D : SplitChart q y w)
    (a : SpecOver k R ⟶ T) (b : SpecOver k S ⟶ W) (g : R →ₐ[k] S)
    (ex : specMap g ≫ a ≫ x = b ≫ y)
    (ec : specMap (extend M.A g) ≫ coord C a = coord D b) :
    value h M I D b (integral_perfect M I S) =
      Units.map g.toMonoidHom (value h M I C a (integral_perfect M I R)) := by
  have el : (extend M.A g).comp includeLeft = includeLeft.comp g :=
    AlgHom.ext fun r ↦ by simp [extend]
  have em : (mark D b).comp (extend M.A g) = g.comp (mark C a) := by
    apply coord_ext C a
    · rw [AlgHom.comp_assoc, el, ← AlgHom.comp_assoc, mark_left, AlgHom.comp_assoc, mark_left]
      rfl
    · rw [← specMap_comp, ← specMap_comp, Category.assoc, ec, mark_spec, Category.assoc,
        mark_spec, ex]
  let u := transition h M C a
  let t := transition h M D b
  have et : (ringMap t.toAlgHom).comp (extend M.A g) =
      (extend M.A g).comp (ringMap u.toAlgHom) := by
    apply coord_ext C a
    · rw [AlgHom.comp_assoc, el, ← AlgHom.comp_assoc, left, AlgHom.comp_assoc, left, el]
    · rw [← specMap_comp, ← specMap_comp, Category.assoc, ec, Category.assoc]
      rw [show specMap (ringMap t.toAlgHom) ≫ coord D b = _ from transition_spec h M D b,
        show specMap (ringMap u.toAlgHom) ≫ coord C a = _ from transition_spec h M C a, coord_map]
      simp only [coord, FiniteTorsor.chart, Category.assoc, ex]
  let c := ratio h M I C a (integral_perfect M I R)
  have er : (ratio h M I D b (integral_perfect M I S)).val = extend M.A g c.val := by
    apply detect (integral_perfect M I S)
    intro p
    rw [ratio_spec]
    have ee (r : R ⊗[k] M.A) :
        form S I.form (t (extend M.A g r)) =
          form S I.form (extend M.A g r * extend M.A g c.val) := by
      rw [show t (extend M.A g r) = extend M.A g (u r) from DFunLike.congr_fun et r,
        ← map_mul, form_map, form_map]
      exact congrArg g (ratio_spec h M I C a _ r).symm
    let m := (form S I.form).comp t.toLinearMap
    let n := (form S I.form).comp (LinearMap.mulRight S (extend M.A g c.val))
    have en : m = n := by
      refine TensorProduct.AlgebraTensorModule.ext fun s v ↦ ?_
      have e : m (1 ⊗ₜ[k] v) = n (1 ⊗ₜ[k] v) := by
        have r : extend M.A g (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by simp [extend]
        rw [← r]
        exact ee _
      rw [show s ⊗ₜ[k] v = s • ((1 : S) ⊗ₜ[k] v) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, e]
    exact DFunLike.congr_fun en p
  apply Units.ext
  change mark D b (ratio h M I D b _).val = g (mark C a c.val)
  rw [er]
  exact DFunLike.congr_fun em c.val

theorem exists_scalar (C : SplitChart q x v) :
    ∃ u : Γ(T.left, ⊤)ˣ, ∀ {R : Type u} [CommRing R] [Algebra k R] (a : SpecOver k R ⟶ T),
      unitMap a.left u = unit k R (value h M I C a (integral_perfect M I R)) := by
  apply glue_unit (fun a ↦ value h M I C a (integral_perfect M I _))
  intro R S _ _ _ _ a g
  exact value_natural h M I C C a _ g (Category.assoc _ _ _).symm (coord_map C a g)

def scalar (C : SplitChart q x v) := (exists_scalar h M I C).choose

theorem scalar_spec (C : SplitChart q x v) (a : SpecOver k R ⟶ T) :
    unitMap a.left (scalar h M I C) =
      unit k R (value h M I C a (integral_perfect M I R)) := (exists_scalar h M I C).choose_spec a

theorem scalar_res (C : SplitChart q x v) (D : SplitChart q y w) (s : W ⟶ T) (e : s ≫ x = y)
    (hc : ∀ {U} (t : U ⟶ W) (g : U ⟶ SpecOver k M.A), D.send t g = C.send (t ≫ s) g)
    {L : InvertibleSheaf X.left} {p : W.left ⟶ X.left} (l : LineFrame L p) :
    LineFrame.scale (unitMap s.left (scalar h M I C)) l = LineFrame.scale (scalar h M I D) l := by
  apply LineFrame.ext_affine
  intro R _ _ a
  rw [LineFrame.res_scale, LineFrame.res_scale, ← unitMap_comp, ← Over.comp_left, scalar_spec,
    scalar_spec]
  have hi : specMap (AlgHom.id k R) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)
  have hi' : specMap (extend M.A (AlgHom.id k R)) = 𝟙 _ := by
    have ht : extend M.A (AlgHom.id k R) = AlgHom.id k (R ⊗[k] M.A) := by
      ext <;> simp [extend]
    rw [ht]
    exact Over.OverMorphism.ext (Spec.map_id _)
  have ev := value_natural h M I C D (a ≫ s) a (AlgHom.id k R)
    (by rw [hi, Category.id_comp, Category.assoc, e])
    (by rw [hi', Category.id_comp, coord, coord, hc, Category.assoc])
  rw [ev]
  rfl

end Surfaces.Eff.AffineTest
