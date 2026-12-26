/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CommonCover
public import Surfaces.Eff.DenseGraph
public import Surfaces.Eff.RulingObstruction

/-! # Resolution of height-one covers by successive degree-p extensions

We work in the actual function field of the reduced cover. At each step we normalize
in one simple subextension, resolve, and continue over the new exact constants.
The final normal model maps to the original finite cover by integral extension.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Module IntermediateField

namespace Surfaces.Eff

universe u

/-- Resolution only for finite height-one covers of regular surfaces. -/
@[expose] def HeightOneResolution (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [IsSepClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))], RegularSurface k X →
      ∀ b : HeightCover k X p, Nonempty (Desingularization (b.Y ↘ Spec (.of b.F)))

/-- The same problem restricted to covers of generic degree exactly p. -/
@[expose] def DegreePResolution (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [IsSepClosed k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X], RegularSurface k X →
      ∀ b : HeightCover k X p, (let _ := b.f.functionFieldMap.hom.toAlgebra
                                finrank X.functionField b.Y.functionField = p) →
        Nonempty (Desingularization (b.Y ↘ Spec (.of b.F)))

namespace HeightResolution

variable {p : ℕ} [Fact p.Prime]

open Polynomial in
theorem first_root {E L : Type u} [Field E] [Field L] [Algebra E L] [CharP L p]
    [FiniteDimensional E L] (ht : Frobenius.HeightOne p (algebraMap E L))
    (ns : ¬ Function.Surjective (algebraMap E L)) :
    ∃ B : IntermediateField E L, finrank E B = p ∧
      Frobenius.HeightOne p (algebraMap E B) ∧ finrank B L < finrank E L := by
  obtain ⟨x, hx⟩ := not_forall.mp ns
  obtain ⟨a, ha⟩ := ht x
  have irr : Irreducible (X ^ p - C a) := by
    apply irreducible_X_pow_sub_C_of_prime Fact.out
    intro b hb
    apply hx
    refine ⟨b, frobenius_inj L p ?_⟩
    change (algebraMap E L b) ^ p = x ^ p
    rw [← map_pow, hb, ha]
  have eq : X ^ p - C a = minpoly E x :=
    minpoly.eq_of_irreducible_of_monic irr
      (by simp [ha]) (monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero)
  let B := E⟮x⟯
  have dim : finrank E B = p := by
    rw [show B = E⟮x⟯ from rfl, adjoin.finrank (Algebra.IsIntegral.isIntegral x), ← eq,
      natDegree_X_pow_sub_C]
  refine ⟨B, dim, ?_, ?_⟩
  · intro b
    obtain ⟨r, hr⟩ := ht b.val
    exact ⟨r, Subtype.ext hr⟩
  · rw [← finrank_mul_finrank E B L, dim]
    exact lt_mul_of_one_lt_left finrank_pos (Fact.out : p.Prime).one_lt

/-- A regular model with a specified embedding of the original function field. -/
def ModelIn {X : Scheme.{u}} [IsIntegral X] (L : Type u) [Field L]
    [Algebra X.functionField L] : Prop :=
  ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (g : Z ⟶ X) (_ : IsDominant g),
    IsProper g ∧ (∀ z : Z, IsRegularLocalRing (Z.presheaf.stalk z)) ∧
    (∃ a : LineBundleClass Z, a.IsAmple) ∧ topologicalKrullDim Z = 2 ∧
    ∃ e : Z.functionField ≃+* L, ∀ x, e (g.functionFieldMap.hom x) = algebraMap X.functionField L x

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]

omit [Fact p.Prime] in
theorem trivial_model (h : RegularSurface k X) (L : Type u) [Field L]
    [Algebra X.functionField L] (sur : Function.Surjective (algebraMap X.functionField L)) :
    ModelIn (X := X) L := by
  let e := RingEquiv.ofBijective _ ⟨(algebraMap X.functionField L).injective, sur⟩
  refine ⟨X, inferInstance, 𝟙 X, inferInstance, inferInstance, h.regular, h.ample, h.dimension,
    e, fun x ↦ ?_⟩
  rw [Scheme.Hom.functionFieldMap_id]
  rfl

variable [CharP k p] [IsSepClosed k]

theorem tower (resolve : DegreePResolution.{u} p) (n : ℕ)
    (h : RegularSurface k X) (L : Type u) [Field L] [Algebra X.functionField L]
    [FiniteDimensional X.functionField L]
    (ht : Frobenius.HeightOne p (algebraMap X.functionField L))
    (le : finrank X.functionField L ≤ n) : ModelIn (X := X) L := by
  induction n generalizing k X L with
  | zero => exact (not_lt_of_ge le finrank_pos).elim
  | succ n ih =>
    by_cases sur : Function.Surjective (algebraMap X.functionField L)
    · exact trivial_model h L sur
    have := charP_of_injective_ringHom (algebraMap k X.functionField).injective p
    have := charP_of_injective_ringHom (algebraMap X.functionField L).injective p
    obtain ⟨B, degree, height, lt⟩ := first_root ht sur
    obtain ⟨b, e, comm⟩ := normalize_cover h B height
    have rank : let _ := b.f.functionFieldMap.hom.toAlgebra
                finrank X.functionField b.Y.functionField = p := by
      intro alg
      let j : b.Y.functionField ≃ₐ[X.functionField] B := AlgEquiv.ofRingEquiv (f := e) comm
      exact j.toLinearEquiv.finrank_eq.trans degree
    obtain ⟨R⟩ := resolve k h b rank
    have := R.regular.integral
    have := b.characteristic
    have := b.separably_closed
    let q := R.σ ≫ b.f
    let j := RingEquiv.ofBijective R.σ.functionFieldMap.hom (Modification.bijective R.σ)
    let u := j.symm.trans e
    let φ := (algebraMap B L).comp u.toRingHom
    let _ := φ.toAlgebra
    have eq (x) : algebraMap R.Y.functionField L (q.functionFieldMap.hom x) =
        algebraMap X.functionField L x := by
      unfold q
      rw [Scheme.Hom.functionFieldMap_comp]
      change algebraMap B L (e (j.symm (j (b.f.functionFieldMap.hom x)))) = _
      rw [j.symm_apply_apply, comm, ← IsScalarTower.algebraMap_apply]
    have dim : finrank R.Y.functionField L = finrank B L :=
      Algebra.finrank_eq_of_equiv_equiv u (RingEquiv.refl L) rfl
    have := Module.finite_of_finrank_pos (R := R.Y.functionField) (M := L)
      (dim.symm ▸ (finrank_pos (R := B) (M := L)))
    have next : Frobenius.HeightOne p (algebraMap R.Y.functionField L) := by
      intro y
      obtain ⟨x, hx⟩ := ht y
      exact ⟨_, (eq x).trans hx⟩
    obtain ⟨Z, int, g, dom, proper, reg, amp, d, v, hv⟩ :=
      ih R.regular L next (by rw [dim]; omega)
    refine ⟨Z, int, g ≫ q, inferInstance, inferInstance, reg, amp, d, v, fun x ↦ ?_⟩
    rw [Scheme.Hom.functionFieldMap_comp]
    exact (hv _).trans (eq x)

open CategoryTheory.Limits in
omit [CharP k p] [IsSepClosed k] [Fact p.Prime] in
private theorem lift_model {Z Y : Scheme.{u}} [IsIntegral Z] [IsIntegral Y]
    [IsNormalScheme Z] [Z.IsSeparated] [Y.IsSeparated]
    (g : Z ⟶ X) [IsDominant g] [IsProper g] (q : Y ⟶ X) [IsDominant q] [IsFinite q]
    (e : Z.functionField ≃+* Y.functionField)
    (eq : ∀ x, e (g.functionFieldMap.hom x) = q.functionFieldMap.hom x) :
    ∃ t : Z ⟶ Y, IsModification t := by
  let i := Z.fromSpecStalk (genericPoint Z)
  let j := Y.fromSpecStalk (genericPoint Y)
  let a := CommRingCat.ofHom e.symm.toRingHom
  have : IsIso a := e.symm.toCommRingCatIso.isIso_hom
  have comp : q.functionFieldMap ≫ a = g.functionFieldMap :=
    CommRingCat.hom_ext (RingHom.ext fun x ↦
      (congrArg e.symm (eq x).symm).trans (e.symm_apply_apply _))
  have square : i ≫ g = (Spec.map a ≫ j) ≫ q := by
    unfold i j
    rw [Category.assoc, ← q.SpecMap_functionFieldMap_fromSpecStalk,
      ← Spec.map_comp_assoc, comp, g.SpecMap_functionFieldMap_fromSpecStalk]
  let v := pullback.lift i (Spec.map a ≫ j) square
  obtain ⟨s, hs, gen⟩ := extend_generic (𝟙 Z) (pullback.fst g q) v (by
    rw [Category.comp_id, show v ≫ _ = _ from pullback.lift_fst ..])
  let t := s ≫ pullback.snd g q
  have : IsProper (t ≫ q) := by
    rw [show t = _ from rfl, Category.assoc, ← pullback.condition, ← Category.assoc, hs,
      Category.id_comp]
    infer_instance
  have := IsProper.of_comp t q
  have := generic_residue Y
  let r := Spec.map (Y.residue (genericPoint Y))
  have : IsIso r := inferInstanceAs (IsIso (Spec.map (Y.residue (genericPoint Y))))
  have : Flat (r ≫ j) := flat_generic Y
  have : Flat j := by
    rw [← IsIso.inv_hom_id_assoc r j]
    infer_instance
  refine ⟨t, modification_of_dense_section t i (Spec.map a ≫ j) ?_⟩
  unfold t i
  rw [← Category.assoc, gen]
  exact pullback.lift_snd ..

omit [CharP k p] [IsSepClosed k] [Fact p.Prime] in
theorem resolve_model (h : RegularSurface k X) (b : HeightCover k X p)
    (m : let _ := b.f.functionFieldMap.hom.toAlgebra
         ModelIn (X := X) b.Y.functionField) :
    Nonempty (Desingularization (b.Y ↘ Spec (.of b.F))) := by
  obtain ⟨Z, int, g, dom, prop, reg, amp, dim, e, eq⟩ := m
  have := b.proper
  have := Scheme.IsSeparated.of_isSeparated (b.Y ↘ Spec (.of b.F))
  have := h.proper
  have := Scheme.IsSeparated.of_isSeparated (g ≫ X ↘ Spec (.of k))
  have := isNoetherian_of_finiteType (g ≫ X ↘ Spec (.of k))
  have : TauCeti.AlgebraicGeometry.IsRegular Z := ⟨reg⟩
  obtain ⟨t, modif⟩ := lift_model g b.f e eq
  let _ : Z.Over (Spec (.of b.F)) := ⟨t ≫ b.Y ↘ Spec (.of b.F)⟩
  have := Modification.contraction t
  have iso : IsIso (Z ↘ Spec (.of b.F)).appTop := by
    have := iso_of_exact b.constants
    have : IsIso t.appTop := IsContraction.isIso_app (f := t) ⊤
    change IsIso (t ≫ b.Y ↘ Spec (.of b.F)).appTop
    rw [Scheme.Hom.comp_appTop]
    infer_instance
  exact ⟨⟨Z, inferInstance, ⟨int, dim, reg, inferInstanceAs (IsProper (t ≫ b.Y ↘ Spec (.of b.F))),
    amp, exact_of_iso iso⟩, t, modif, rfl⟩⟩

end HeightResolution

theorem DegreePResolution.heightOne {p : ℕ} [Fact p.Prime] (resolve : DegreePResolution.{u} p) :
    HeightOneResolution.{u} p := by
  intro k _ _ _ X _ h b
  have := h.integral
  let _ := b.f.functionFieldMap.hom.toAlgebra
  obtain ⟨fin, ht⟩ := Canonical.height_at b.f (Fact.out : p.Prime).pos (genericPoint b.Y) b.height
  exact HeightResolution.resolve_model h b (HeightResolution.tower resolve _ h _ ht le_rfl)

end Surfaces.Eff
