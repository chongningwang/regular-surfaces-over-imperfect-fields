/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FamilyDescent
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-! # A smooth cover of a group by products of elements in an open

If U is a nonempty open of a smooth geometrically irreducible group G,
the map U × U → G given by multiplication is smooth and surjective. The
argument works over each residue field and uses no rational point on U.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Family

variable {S : Scheme.{u}} {E A T : Over S} [GrpObj E]

/-- Restricted multiplication on two copies of a parameter space. -/
noncomputable abbrev productMap (j : A ⟶ E) : A ⊗ A ⟶ E :=
  (fst A A ≫ j) * (snd A A ≫ j)

theorem smooth_mul (E : Over S) [GrpObj E] [Smooth E.hom] :
    Smooth (fst E E * snd E E).left := by
  let q : E ⊗ E ⟶ E ⊗ E := lift (fst E E * snd E E) (snd E E)
  let r : E ⊗ E ⟶ E ⊗ E := lift (fst E E * (snd E E)⁻¹) (snd E E)
  have : IsIso q := by
    refine ⟨r, ?_, ?_⟩ <;> apply CartesianMonoidalCategory.hom_ext <;>
      simp [q, r, MonObj.comp_mul, GrpObj.comp_inv]
  have : IsIso q.left := (Over.forget S).map_isIso q
  have : Smooth (fst E E).left := by rw [Over.fst_left]; infer_instance
  have w : fst E E * snd E E = q ≫ fst E E := (lift_fst _ _).symm
  rw [w, Over.comp_left]
  infer_instance

theorem smooth_productMap (j : A ⟶ E) [Smooth E.hom] [Smooth j.left] :
    Smooth (productMap j).left := by
  have : Smooth (j ▷ A).left := MorphismProperty.of_isPullback (right_square j A).flip
    inferInstance
  have : Smooth (E ◁ j).left := MorphismProperty.of_isPullback (left_square E j).flip
    inferInstance
  have := smooth_mul E
  have w : productMap j = j ▷ A ≫ E ◁ j ≫ (fst E E * snd E E) := by
    simp [productMap, MonObj.comp_mul]
  rw [w, Over.comp_left, Over.comp_left]
  infer_instance

omit [GrpObj E] in
theorem point_lift (j : A ⟶ E) [IsOpenImmersion j.left] (p : T ⟶ E)
    (z : T.left) (mem : p.left z ∈ Set.range j.left) :
    let t := T.left.fromSpecResidueField z
    let R := Over.mk (t ≫ T.hom)
    let w : R ⟶ T := Over.homMk t rfl
    ∃ b : R ⟶ A, b ≫ j = w ≫ p := by
  intro t R w
  have sub : Set.range (w ≫ p).left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    change p.left (T.left.fromSpecResidueField z x) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]
  let b := IsOpenImmersion.lift j.left (w ≫ p).left sub
  have hb : b ≫ j.left = (w ≫ p).left := IsOpenImmersion.lift_fac _ _ _
  have base : b ≫ A.hom = R.hom := by rw [← j.w, ← Category.assoc, hb, Over.w]
  exact ⟨Over.homMk b base, Over.OverMorphism.ext hb⟩

theorem surjective_productMap {k : Type u} [Field k]
    {G U : Over (Spec (.of k))} [GrpObj G] [GeometricallyIrreducible G.hom]
    (j : U ⟶ G) [IsOpenImmersion j.left] [Nonempty U.left] :
    Surjective (productMap j).left := by
  constructor
  intro x
  let K := G.left.residueField x
  let t := G.left.fromSpecResidueField x
  let R := Over.mk (t ≫ G.hom)
  let w : R ⟶ G := Over.homMk t rfl
  have : Surjective R.hom := ⟨fun y ↦ ⟨Classical.arbitrary (Spec K),
    Subsingleton.elim (α := PrimeSpectrum k) _ y⟩⟩
  have : IrreducibleSpace (G ⊗ R).left :=
    pullback_of_geometrically GeometricallyIrreducible.geometrically_irreducibleSpace
      (↥K) R.hom
  let a := fst G R
  let b := a⁻¹ * (snd G R ≫ w)
  have sa : Surjective a.left := by
    unfold a
    rw [Over.fst_left]
    infer_instance
  let l := lift ((snd G R ≫ w) * a⁻¹) (snd G R)
  have la : l ≫ b = a := by simp [l, b, a, MonObj.comp_mul, GrpObj.comp_inv]
  have sb : Surjective b.left := by
    constructor
    intro y
    obtain ⟨z, hz⟩ := a.left.surjective y
    exact ⟨l.left z, (congrArg (fun f : G ⊗ R ⟶ G ↦ f.left z) la).trans hz⟩
  have op := j.left.isOpenEmbedding.isOpen_range
  have ne := Set.range_nonempty j.left
  obtain ⟨z, hz, hz'⟩ := nonempty_preirreducible_inter
    (op.preimage a.left.continuous) (op.preimage b.left.continuous)
    (ne.preimage a.left.surjective) (ne.preimage b.left.surjective)
  let p := (G ⊗ R).left.fromSpecResidueField z
  let V := Over.mk (p ≫ (G ⊗ R).hom)
  let c : V ⟶ G ⊗ R := Over.homMk p rfl
  obtain ⟨u, hu⟩ := point_lift j a z hz
  obtain ⟨v, hv⟩ := point_lift j b z hz'
  have eq : lift u v ≫ productMap j = c ≫ snd G R ≫ w := by
    rw [productMap, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, hu, hv,
      ← MonObj.comp_mul, show a * b = snd G R ≫ w from mul_inv_cancel_left _ _]
  let y := Classical.arbitrary (Spec ((G ⊗ R).left.residueField z))
  refine ⟨(lift u v).left y, (congrArg (fun f : V ⟶ G ↦ f.left y) eq).trans ?_⟩
  exact Scheme.fromSpecResidueField_apply x ((c ≫ snd G R).left y)

end Family

end Surfaces.Eff
