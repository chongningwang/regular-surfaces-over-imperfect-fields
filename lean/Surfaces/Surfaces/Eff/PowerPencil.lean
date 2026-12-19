/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SpreadMorphism
public import Surfaces.Eff.PowerReverse
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-! # Descent of a pencil through a purely inseparable extension

Spread to a finite intermediate field and reverse scalar extension by a
power of Frobenius. The last step uses base change of the projective
line for a twisted algebra structure on the ground field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k K : Type u} [Field k] [Field K] {p : ℕ} [Fact p.Prime] [CharP k p]
  {X Y : Scheme.{u}} {x : X ⟶ Spec (.of k)} {y : Y ⟶ X} {s : Y ⟶ Spec (.of K)}

theorem power_line {n : ℕ} (q : X ⟶ projectiveLine k)
    (eq : q ≫ projectiveLine k ↘ Spec (.of k) = x ≫ absolutePower _ p (characteristic k p) n) :
    ∃ g : X ⟶ projectiveLine k, g ≫ projectiveLine k ↘ Spec (.of k) = x ∧
      ∀ z : X, IsClosed {q z} → IsClosed {g z} ∧
        ∀ w : X, g w = g z → q w = q z := by
  let _ : Algebra k k := (iterateFrobenius k p n).toAlgebra
  let v := absolutePower _ p (characteristic k p) n
  let f := projectiveLine.baseChangeProjection k k
  let b := projectiveLine k ↘ Spec (.of k)
  have sq : IsPullback f b b v := by
    unfold v
    rw [← absolutePower_spec]
    exact projectiveLine.isPullback_baseChangeProjection k k
  have inj : Function.Injective f := by
    obtain ⟨r, -, -, fr⟩ := reverse_square sq (𝟙 _) (Category.id_comp _)
      (Category.comp_id _)
    exact Function.LeftInverse.injective (g := r) fr
  let g := sq.lift q x eq
  have fac : g ≫ f = q := sq.lift_fst ..
  refine ⟨g, sq.lift_snd .., fun z closed ↦ ⟨?_, ?_⟩⟩
  · rw [← fac, Scheme.Hom.comp_apply] at closed
    rw [show {g z} = f ⁻¹' {f (g z)} from Set.ext fun _ ↦ inj.eq_iff.symm]
    exact closed.preimage f.continuous
  · intro w h
    rw [← fac, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]

variable [IsSepClosed k] [Algebra k K] [Algebra.IsAlgebraic k K]

include p in
theorem descend_line [QuasiCompact x] [QuasiSeparated x]
    (sq : IsPullback y s x (Spec.algebraMap k K)) (a : Y ⟶ projectiveLine k)
    (w : a ≫ projectiveLine k ↘ Spec (.of k) = y ≫ x)
    (z : Y) (closed : IsClosed {a z}) (nc : ¬ (Set.range a).Subsingleton) :
    ∃ g : X ⟶ projectiveLine k, g ≫ projectiveLine k ↘ Spec (.of k) = x ∧
      IsClosed {g (y z)} ∧ ¬ (Set.range g).Subsingleton := by
  obtain ⟨i, V, t, b, j, h, u, jt, jh, hb⟩ := FieldLimit.spread_map sq a w
  let F := FieldLimit.stage k K i
  have : FiniteDimensional k F :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ ↦ Algebra.IsIntegral.isIntegral _)
  have : CharP F p := charP_of_injective_ringHom (algebraMap k F).injective p
  obtain ⟨l, n, lv, vl⟩ := reverse_field (k := k) (F := F) (p := p)
  obtain ⟨r, rb, -, tr⟩ := reverse_square u l lv vl
  have eq : (r ≫ h) ≫ projectiveLine k ↘ Spec (.of k) =
      x ≫ absolutePower _ p (characteristic k p) n := by
    rw [Category.assoc, hb, u.w, ← Category.assoc, rb, Category.assoc, lv]
  have desc (d : Y) : (r ≫ h) (y d) = a d := by
    rw [← jt, ← jh, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, tr]
  obtain ⟨g, hg, test⟩ := power_line _ eq
  obtain ⟨cl, rk⟩ := test (y z) (by rw [desc]; exact closed)
  refine ⟨g, hg, cl, fun sub ↦ nc ?_⟩
  have same (d : Y) : a d = a z := by
    rw [← desc, ← desc z]
    exact rk _ (sub (Set.mem_range_self _) (Set.mem_range_self _))
  rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
  exact (same d).trans (same e).symm

end Surfaces.Eff
