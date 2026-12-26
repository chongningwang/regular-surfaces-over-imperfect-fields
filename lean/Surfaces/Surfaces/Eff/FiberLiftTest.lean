/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MonogenicComparison

/-! # Detecting a polynomial lift on an affine test scheme -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.Binary

universe u
open SpecPoint LineFrame Polynomial
open scoped CategoryTheory.MonObj

attribute [local instance] SpecPoint.algebra

variable {k : Type u} [Field k] {D : Binary k} {H T : Over (Spec (.of k))} [GrpObj H]
  {K : InvertibleSheaf D.obj.left} {d : PointAction H D.obj} {s : T ⟶ H}
  {x : T ⟶ SpecOver k (D.Chart 0)} {a b : Γ(T.left, ⊤)ˣ} {n : ℕ}

section

variable {S : Type u} [CommRing S] [Algebra k S]

/-- Realize an algebra extension by a test point without replacing its coefficients
by field-valued points. -/
theorem extension_test [IsAffine T.left] (g : Γ(T.left, ⊤) →ₐ[k] S) :
    ∃ (U : Over (Spec (.of k))) (t : U ⟶ T) (i : S →ₐ[k] Γ(U.left, ⊤)),
      Function.Injective i ∧ SpecPoint.res t = i.comp g := by
  let u := ofCoords (AlgHom.id k Γ(T.left, ⊤))
  have eq : u.left = T.left.toSpecΓ := by
    apply ext_to_Spec
    change (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv ≫ u.left.appTop =
      (Scheme.ΓSpecIso Γ(T.left, ⊤)).inv ≫ T.left.toSpecΓ.appTop
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    exact congrArg (fun v ↦ CommRingCat.ofHom (AlgHom.toRingHom v))
      (coords_ofCoords (AlgHom.id k Γ(T.left, ⊤)))
  have : IsIso ((Over.forget _).map u) := by
    change IsIso u.left
    rw [eq]
    exact IsAffine.affine
  have : IsIso u := isIso_of_reflects_iso u (Over.forget _)
  let t := specMap g ≫ inv u
  let i := coords (𝟙 (SpecOver k S))
  refine ⟨_, t, i, ?_, ?_⟩
  · intro v w e
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).inv).1
    let V := Spec (.of S)
    change ((Scheme.ΓSpecIso (.of S)).inv ≫ (𝟙 V : V ⟶ V).appTop) v =
      ((Scheme.ΓSpecIso (.of S)).inv ≫ (𝟙 V : V ⟶ V).appTop) w at e
    simpa [V] using e
  · have h := pre t u
    rw [show t ≫ u = specMap g by simp [t], show coords u = _ from coords_ofCoords _] at h
    have l := post (𝟙 (SpecOver k S)) g
    rw [Category.id_comp] at l
    exact h.symm.trans l

end

variable {p : Polynomial Γ(T.left, ⊤)} {σ : FiberRing x →ₐ[Γ(T.left, ⊤)] FiberRing x}

theorem FiberLift.coords_eq (lift : FiberLift x d s p σ) (sc : ChartScaling d s a b)
    {U} (t : U ⟶ T) (z : U ⟶ SpecOver k (D.Chart 0)) :
    p.eval₂ (SpecPoint.res t).toRingHom (coords z (D.x 0)) =
      SpecPoint.res t a.val * coords z (D.x 0) ∧
    ∀ h : coords z (D.x 0) = SpecPoint.res t (coords x (D.x 0)),
      evalFiber x t z h (σ (RootAlgebra.gen D.r (fiberParameter x))) =
        SpecPoint.res t b.val * coords z (D.y 0) := by
  obtain ⟨w, hw, hx, hy⟩ := lift t z
  obtain ⟨v, hv, ex, ey⟩ := sc.lift t z
  have e : v = w := Over.OverMorphism.ext
    ((cancel_mono (D.incl 0).left).mp (congrArg Over.Hom.left (hv.symm.trans hw)))
  subst v
  exact ⟨hx.symm.trans ex, fun h ↦ (hy h).symm.trans ey⟩

/-- Adjoin a root above a free base coordinate. Monicity keeps the
polynomial ring embedded, even when the test ring has nilpotents. -/
theorem chart_extension (D : Binary k) {S : Type u} [CommRing S] [Algebra k S] (v : S) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (j : S →ₐ[k] B) (w : B),
      Function.Injective j ∧ w ^ D.r = aeval (j v) (D.branch 0) := by
  by_cases h : Subsingleton S
  · exact ⟨S, inferInstance, inferInstance, AlgHom.id _ _, 0, Function.injective_id,
      Subsingleton.elim _ _⟩
  have := not_subsingleton_iff_nontrivial.mp h
  let r := aeval v (D.branch 0)
  let j := IsScalarTower.toAlgHom k S (RootAlgebra D.r r)
  refine ⟨_, _, _, j, RootAlgebra.gen D.r r, ?_, ?_⟩
  · exact AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C r D.pos.ne')
      (by rw [degree_X_pow_sub_C D.pos]; exact_mod_cast D.pos)
  · rw [aeval_algHom_apply, RootAlgebra.gen_pow]
    rfl

theorem FiberLift.polynomial [IsAffine T.left] (lift : FiberLift x d s p σ)
    (sc : ChartScaling d s a b) : p = C a.val * X := by
  obtain ⟨B, _, _, j, w, hj, hw⟩ := D.chart_extension (X : Polynomial Γ(T.left, ⊤))
  let g := j.comp (IsScalarTower.toAlgHom k Γ(T.left, ⊤) (Polynomial Γ(T.left, ⊤)))
  obtain ⟨U, t, i, hi, ht⟩ := extension_test (T := T) g
  let z := ofCoords (i.comp (D.point 0 _ _ hw))
  have e := (lift.coords_eq sc t z).1
  simp only [z, coords_ofCoords, AlgHom.comp_apply, point_x] at e
  have eq : eval₂RingHom (SpecPoint.res t).toRingHom (i (j X)) = (i.comp j).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [coe_eval₂RingHom, eval₂_C, ht]
      rfl
    · rw [coe_eval₂RingHom, eval₂_X]
      rfl
  apply hi.comp hj
  have ep := DFunLike.congr_fun eq p
  rw [coe_eval₂RingHom, e, ht] at ep
  change i (j p) = i (j (C a.val * X))
  rw [map_mul, map_mul]
  exact ep.symm

theorem FiberLift.substitution [IsAffine T.left] (lift : FiberLift x d s p σ)
    (sc : ChartScaling d s a b) : σ = RootAlgebra.dilate (fiberParameter x) sc.ypower := by
  let g := IsScalarTower.toAlgHom k Γ(T.left, ⊤) (FiberRing x)
  let y := RootAlgebra.gen D.r (fiberParameter x)
  have hy : y ^ D.r = aeval (g (coords x (D.x 0))) (D.branch 0) := by
    rw [aeval_algHom_apply, RootAlgebra.gen_pow]
    rfl
  obtain ⟨U, t, i, hi, ht⟩ := extension_test (T := T) g
  let z := ofCoords (i.comp (D.point 0 _ _ hy))
  have hx : coords z (D.x 0) = SpecPoint.res t (coords x (D.x 0)) := by
    simp [z, ht]
  have he : evalFiber x t z hx = i := by
    apply RootAlgebra.hom_ext
    · intro c
      rw [evalFiber, RootAlgebra.lift_base, ht]
      rfl
    · rw [evalFiber, RootAlgebra.lift_gen]
      simp [z, y]
  have e := (lift.coords_eq sc t z).2 hx
  rw [he, ht] at e
  simp only [z, coords_ofCoords, AlgHom.comp_apply, point_y] at e
  apply RootAlgebra.hom_ext
  · intro c
    rw [AlgHom.commutes, AlgHom.commutes]
  · apply hi
    rw [RootAlgebra.dilate_gen, map_mul]
    exact e

end Surfaces.Eff.Binary
