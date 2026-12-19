/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProductFibration
public import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-! # The homomorphism induced by a map from a torsor

Rigidity on C × J shows that a(t + x) − a(x) is independent of x.
No choice of a rational basepoint on the torsor C is required.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {C : Over (Spec (.of k))}
  {J E : CommGrp (Over (Spec (.of k)))}

/-- Simple transitivity includes test schemes with nilpotents. -/
@[expose] def SimplyTransitive (d : PointAction J.X C) : Prop :=
  ∀ {T : Over (Spec (.of k))} (x y : T ⟶ C), ∃! t : T ⟶ J.X, d.act t x = y

namespace PointAction

theorem hom_of_rigidity [IsProper C.hom] [GeometricallyIntegral C.hom]
    [IsProper J.X.hom] [GeometricallyIntegral J.X.hom] [IsProper E.X.hom]
    (d : PointAction J.X C) (a : C ⟶ E.X) :
    ∃ f : J ⟶ E, ∀ {T : Over (Spec (.of k))} (t : T ⟶ J.X) (x : T ⟶ C),
      d.act t x ≫ a = (t ≫ f.hom.hom.hom) * (x ≫ a) := by
  let b := (d.act (snd C J.X) (fst C J.X) ≫ a) * (fst C J.X ≫ a)⁻¹
  have h : lift (𝟙 C) (toUnit C ≫ η[J.X]) ≫ b = toUnit C ≫ η[E.X] := by
    rw [show b = _ from rfl, MonObj.comp_mul, ← Category.assoc, d.natural, lift_snd,
      lift_fst, ← Hom.one_def, d.one, GrpObj.comp_inv, lift_fst_assoc, Category.id_comp,
      mul_inv_cancel, Hom.one_def]
  obtain ⟨f, eq, -⟩ := existsUnique_snd_comp_eq b η[J.X] η[E.X] h
  have one : η[J.X] ≫ f = η[E.X] := by
    have := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
    have : Epi (toUnit C).left := structure_epi C.hom
    have : Epi (toUnit C) := Over.epi_of_epi_left _
    apply (cancel_epi (toUnit C)).mp
    rw [← eq, lift_snd_assoc] at h
    exact h
  have := isMonHom_of_one_hom f one
  refine ⟨InducedCategory.homMk (Grp.homMk f), ?_⟩
  intro T t x
  change d.act t x ≫ a = (t ≫ f) * (x ≫ a)
  have w := congrArg (lift x t ≫ ·) eq
  rw [lift_snd_assoc, show b = _ from rfl, MonObj.comp_mul, ← Category.assoc,
    d.natural, lift_fst, lift_snd, GrpObj.comp_inv, lift_fst_assoc] at w
  rw [w, inv_mul_cancel_right]

theorem dominant_of_transitive [IsProper J.X.hom] [GeometricallyIntegral J.X.hom]
    (d : PointAction J.X C) (trans : SimplyTransitive d)
    (a : C ⟶ E.X) (nc : ¬ (Set.range a.left).Subsingleton)
    (f : J ⟶ E) (hf : ∀ {T : Over (Spec (.of k))} (t : T ⟶ J.X) (x : T ⟶ C),
      d.act t x ≫ a = (t ≫ f.hom.hom.hom) * (x ≫ a))
    [IsIntegral E.X.left] (dim : topologicalKrullDim E.X.left = 1) :
    IsDominant f.hom.hom.hom.left := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.X.hom
  let u := f.hom.hom.hom
  let _ : J.X.left.Over (Spec (.of k)) := ⟨J.X.hom⟩
  have co := exact_of_iso (k := k) (Y := J.X.left)
    (J.X.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤)
  by_contra nd
  have cl : IsClosed {u.left (genericPoint J.X.left)} :=
    Scheme.isClosed_singleton_of_ne_genericPoint dim.le (mt isDominant_iff_genericPoint_eq.mpr nd)
  obtain ⟨U, aff, mem, -⟩ := exists_isAffineOpen_mem_and_subset
    (show u.left (genericPoint J.X.left) ∈ (⊤ : E.X.left.Opens) from trivial)
  obtain ⟨s, fact⟩ := factor_affine co u.left aff fun x ↦
    (show u.left x = u.left (genericPoint J.X.left) from
      ((genericPoint_specializes x).map u.left.continuous).mem_closed cl rfl).symm ▸ mem
  have e : s = η[E.X].left := by
    have sec : η[J.X].left ≫ J.X.hom = 𝟙 _ := Over.w _
    change J.X.hom ≫ s = u.left at fact
    calc
      s = (η[J.X].left ≫ J.X.hom) ≫ s := by rw [sec, Category.id_comp]
      _ = η[E.X].left := by
        rw [Category.assoc, fact]
        exact congrArg Over.Hom.left (IsMonHom.one_hom u)
  have unit : u = 1 := by
    rw [e] at fact
    exact Over.OverMorphism.ext fact.symm
  obtain ⟨t, ht, -⟩ := trans (fst C C) (snd C C)
  have eq := hf t (fst C C)
  change _ = (t ≫ u) * _ at eq
  rw [ht, unit, MonObj.comp_one, one_mul] at eq
  apply nc
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨z, l, r⟩ := Scheme.Pullback.exists_preimage_pullback (f := C.hom) (g := C.hom)
    x y (Subsingleton.elim _ _)
  have w : (Limits.pullback.fst C.hom C.hom ≫ a.left) z =
      (Limits.pullback.snd C.hom C.hom ≫ a.left) z :=
    congrArg (fun p ↦ p z) (congrArg Over.Hom.left eq.symm)
  rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, l, r] at w

end PointAction

end Surfaces.Eff
