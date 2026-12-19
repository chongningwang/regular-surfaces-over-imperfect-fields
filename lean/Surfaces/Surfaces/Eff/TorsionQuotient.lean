/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteTorsor
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic

/-! # Quotient by the full n-torsion of an abelian variety

The conclusion exhibits the action on the scheme-theoretic fiber, the
action on the product and a finite flat quotient map. The group is the
kernel of multiplication, including the infinitesimal part.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory TauCeti.GroupScheme
open scoped CategoryTheory.MonObj

variable {S : Scheme.{u}} {E : CommGrp (Over S)} {X : Over S}
  {a : X ⟶ E.X} {n : ℕ}

/-- Multiplication on the group scheme, in the notation for the torsion API. -/
noncomputable abbrev multiply (E : CommGrp (Over S)) (n : ℕ) : E.X ⟶ E.X :=
  𝟙 E.X ^ (n : ℤ)

theorem multiply_hom (E : CommGrp (Over S)) (n : ℕ) : IsMonHom (multiply E n) := by
  unfold multiply
  rw [← CommGrp.intCast_hom_hom_hom]
  infer_instance

theorem multiply_apply {T : Over S} (s : T ⟶ E.X) :
    s ≫ multiply E n = s ^ n := by
  rw [multiply, GrpObj.comp_zpow, Category.comp_id, zpow_natCast]

/-- The standard finite faithfully flat multiplication theorem. -/
@[expose] def MultiplicationIsogeny (E : CommGrp (Over S)) : Prop :=
  ∀ n : ℕ, 0 < n → IsFinite (multiply E n).left ∧ Flat (multiply E n).left ∧
    Surjective (multiply E n).left

/-- A diagonal presentation over E. The projection to X is the quotient
in the sense of the torsor relation and hence also a categorical quotient
by `FiniteTorsor.descend`. -/
@[expose] def DiagonalQuotient (E : CommGrp (Over S)) {X : Over S} (a : X ⟶ E.X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsFinite (torsion E n).X.hom ∧ Flat (torsion E n).X.hom ∧
    ∃ (b : PointAction (torsion E n).X (OriginFiber a))
      (d : PointAction (torsion E n).X (E.X ⊗ OriginFiber a))
      (q : E.X ⊗ OriginFiber a ⟶ X),
    IsPullback q (fst _ _) a (multiply E n) ∧ FiniteTorsor d q ∧
    ∀ {T : Over S} (s : T ⟶ (torsion E n).X) (t : T ⟶ E.X) (z : T ⟶ OriginFiber a),
      d.act s (lift t z) = lift ((s ≫ torsionι E n) * t) (b.act s z)

/-- The diagonal quotient in Eff, Lemma `lemm:sur-second-fibration`, from
the translation formula. No separability of multiplication is used. -/
theorem Translation.presentation (d : Translation a (multiply E n))
    (m : MultiplicationIsogeny E) (pos : 0 < n) : DiagonalQuotient E a := by
  have := multiply_hom E n
  have ker : IsPullback (torsionι E n) (toUnit _) (multiply E n) η[E.X] :=
    isPullback_torsionι E n
  obtain ⟨fin, fl, cover⟩ := m n pos
  obtain ⟨hf, hl⟩ := Translation.finite_kernel ker fin fl
  refine ⟨n, pos, hf, hl, d.fiberAction ker, d.diagonal ker, d.quotient, d.product,
    d.torsor ker fin fl cover, ?_⟩
  intro T s t z
  exact d.diagonal_pair ker s t z

end Surfaces.Eff
