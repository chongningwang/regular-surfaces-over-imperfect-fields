/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProductFibration
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual

/-! # Translation through a dual isogeny

For a dominant homomorphism between elliptic curves use the rank of
the scheme-theoretic kernel. TauCeti's dual works for inseparable
isogenies as well.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open TauCeti.GroupScheme

variable {k : Type u} [Field k] {J E : CommGrp (Over (Spec (.of k)))}

theorem dominant_isogeny (cj : EllipticBase k J) (ce : EllipticBase k E) (f : J ⟶ E)
    (dom : IsDominant f.hom.hom.hom.left) : IsIsogeny f.hom := by
  let _ : J.X.left.Over (Spec (.of k)) := ⟨J.X.hom⟩
  let _ : E.X.left.Over (Spec (.of k)) := ⟨E.X.hom⟩
  obtain ⟨_, _, _⟩ := cj
  obtain ⟨_, sm, _⟩ := ce
  let g : J.X.left ⟶ E.X.left := f.hom.hom.hom.left
  have base : g ≫ E.X.left ↘ Spec (.of k) = J.X.left ↘ Spec (.of k) := Over.w _
  have : IsDominant g := dom
  have : Smooth (E.X.left ↘ Spec (.of k)) := sm
  have := over_curve_finite g base
  have : RelativeDimensionLE 1 (E.X.left ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by
      rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k]; simp)
  have := g.flat_of_isDominant_of_smooth (E.X.left ↘ Spec (.of k))
  exact (isIsogeny_iff _).mpr ⟨‹IsFinite g›, ‹Flat g›,
    surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range⟩

theorem dual_translation (ce : EllipticBase k E) (f : J ⟶ E) (iso : IsIsogeny f.hom) :
    ∃ (n : ℕ) (_ : 0 < n) (g : E.X ⟶ J.X), IsMonHom g ∧
      g ≫ f.hom.hom.hom = multiply E n := by
  have := iso.isFinite
  have := iso.flat
  let _ : E.X.left.Over (Spec (.of k)) := ⟨E.X.hom⟩
  obtain ⟨_, _, _⟩ := ce
  have := Scheme.IsCurveOver.isNoetherian k E.X.left
  let z := genericPoint (Spec (.of k))
  let n := TauCeti.GroupScheme.degree f.hom z
  have hf : IsogenyOfDegree f.hom n :=
    ⟨iso, fun s ↦ congrArg _ (Subsingleton.elim s z)⟩
  let g := factorisationDual f hf
  have e := congrArg (fun u ↦ u.hom.hom.hom) (factorisationDual_comp f hf)
  rw [CommGrp.comp_hom, Grp.comp_hom_hom, CommGrp.natCast_hom_hom_hom] at e
  refine ⟨n, TauCeti.GroupScheme.degree_pos f.hom z, g.hom.hom.hom, inferInstance, ?_⟩
  rw [multiply, zpow_natCast]
  exact e

variable {C : Over (Spec (.of k))}

noncomputable def PointAction.restrictHom (d : PointAction J.X C) (g : E.X ⟶ J.X)
    [IsMonHom g] : PointAction E.X C where
  act t x := d.act (t ≫ g) x
  natural := by intros; rw [d.natural, Category.assoc]
  one := by intros; rw [MonObj.one_comp, d.one]
  mul := by intros; rw [MonObj.mul_comp, d.mul]

theorem PointAction.through_dual (d : PointAction J.X C) (ce : EllipticBase k E)
    (a : C ⟶ E.X) (f : J ⟶ E) (iso : IsIsogeny f.hom)
    (hf : ∀ {T : Over (Spec (.of k))} (t : T ⟶ J.X) (x : T ⟶ C),
      d.act t x ≫ a = (t ≫ f.hom.hom.hom) * (x ≫ a)) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Translation a (multiply E n)) := by
  obtain ⟨n, pos, g, mon, e⟩ := dual_translation ce f iso
  refine ⟨n, pos, ⟨d.restrictHom g, ?_⟩⟩
  intro T t x
  exact (hf (t ≫ g) x).trans (by rw [Category.assoc, e])

end Surfaces.Eff
