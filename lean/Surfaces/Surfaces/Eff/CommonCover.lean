/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalRoot

/-! # A common normal model for a modification and a finite height-one cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {S Z W N : Scheme.{u}} [IsIntegral S] [IsIntegral Z] [IsIntegral W] [IsIntegral N]

theorem lift_integral_generic [IsNormalScheme N] (f : N ⟶ S) [IsIntegralHom f]
    [IsDominant f] (g : S ⟶ Z) [IsDominant g] (q : W ⟶ Z) [IsFinite q] [IsDominant q]
    (e : W.functionField ⟶ N.functionField)
    (comm : g.functionFieldMap ≫ f.functionFieldMap = q.functionFieldMap ≫ e) :
    ∃ h : N ⟶ W, f ≫ g = h ≫ q := by
  let i := N.fromSpecStalk (genericPoint N)
  let j := Spec.map e ≫ W.fromSpecStalk (genericPoint W)
  have eq : (i ≫ f) ≫ g = j ≫ q := by
    unfold i j
    rw [Category.assoc, Category.assoc, ← q.SpecMap_functionFieldMap_fromSpecStalk,
      ← Spec.map_comp_assoc, ← comm, ← (f ≫ g).SpecMap_functionFieldMap_fromSpecStalk,
      Scheme.Hom.functionFieldMap_comp]
  let a := pullback.lift (i ≫ f) j eq
  have : IsFinite (pullback.fst g q) := by infer_instance
  obtain ⟨t, ht, -⟩ := extend_generic f (pullback.fst g q) a (pullback.lift_fst ..).symm
  exact ⟨t ≫ pullback.snd g q, by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ht]⟩

variable {F : Type u} [Field F] [S.Over (Spec (.of F))] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem common_cover (s : RegularSurface F S) (g : S ⟶ Z) [IsModification g]
    (q : W ⟶ Z) [IsFinite q] [IsDominant q]
    (fin : let _ := q.functionFieldMap.hom.toAlgebra
           FiniteDimensional Z.functionField W.functionField)
    (ht : Frobenius.HeightOne p q.functionFieldMap.hom) :
    ∃ (b : HeightCover F S p) (h : b.Y ⟶ W) (e : b.Y.functionField ≃+* W.functionField),
      b.f ≫ g = h ≫ q ∧ ∀ x, e (b.f.functionFieldMap.hom (g.functionFieldMap.hom x)) =
        q.functionFieldMap.hom x := by
  let u := RingEquiv.ofBijective g.functionFieldMap.hom (Modification.bijective g)
  let φ := q.functionFieldMap.hom.comp u.symm.toRingHom
  let _ := φ.toAlgebra
  let _ := g.functionFieldMap.hom.toAlgebra
  let _ := q.functionFieldMap.hom.toAlgebra
  have comp (x) : φ (g.functionFieldMap.hom x) = q.functionFieldMap.hom x :=
    congrArg q.functionFieldMap.hom (u.symm_apply_apply x)
  have : IsScalarTower Z.functionField S.functionField W.functionField :=
    .of_algebraMap_eq (fun x ↦ (comp x).symm)
  have : Module.Finite Z.functionField W.functionField := fin
  have := Module.Finite.of_restrictScalars_finite Z.functionField S.functionField W.functionField
  have height : Frobenius.HeightOne p (algebraMap S.functionField W.functionField) := by
    intro w
    obtain ⟨x, hx⟩ := ht w
    exact ⟨g.functionFieldMap.hom x, (comp x).trans hx⟩
  obtain ⟨b, e, comm⟩ := normalize_cover s W.functionField height
  have he (x) := (comm (g.functionFieldMap.hom x)).trans (comp x)
  obtain ⟨h, lift⟩ := lift_integral_generic b.f g q (CommRingCat.ofHom e.symm.toRingHom)
    (CommRingCat.hom_ext (RingHom.ext (fun x ↦ e.injective
      ((he x).trans (e.apply_symm_apply _).symm))))
  exact ⟨b, h, e, lift, he⟩

end Surfaces.Eff
