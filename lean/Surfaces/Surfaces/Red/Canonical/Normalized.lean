/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Generic
public import Surfaces.Red.Canonical.Dual

/-! # The canonical formula on the normalization of the reduced Frobenius base change -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red.Canonical

universe u

variable {k K : Type u} [Field k] [Field K] {X Y : Scheme.{u}} {p : ℕ}

theorem height_at [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    [LocallyOfFiniteType f] (hp : 0 < p)
    (t : Y) (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom) :
    let _ := f.functionFieldMap.hom.toAlgebra
    FiniteDimensional X.functionField Y.functionField ∧
      Frobenius.HeightOne p (algebraMap X.functionField Y.functionField) := by
  intro alg
  let A := X.presheaf.stalk (f t)
  let B := Y.presheaf.stalk t
  let _ := (f.stalkMap t).hom.toAlgebra
  have : IsLocalHom (algebraMap A B) := f.toLRSHom.prop _
  have : Algebra.EssFiniteType A B :=
    RingHom.essFiniteType_algebraMap.mp (LocallyOfFiniteType.stalkMap f t)
  have ht : Frobenius.HeightOne p (algebraMap A B) := height t
  have := finite hp ht
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (f.stalkMap_injective_of_isDominant t)
  let _ := ((algebraMap B Y.functionField).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A X.functionField Y.functionField :=
    .of_algebraMap_eq fun a ↦ (f.functionFieldMap_algebraMap_stalk t a).symm
  constructor
  · apply Module.finite_of_finrank_pos
    rw [IsFractionRing.finrank_eq A X.functionField B Y.functionField]
    exact Module.finrank_pos
  exact Frobenius.fraction (IsScalarTower.toAlgHom A X.functionField Y.functionField) ht

variable [X.Over (Spec (.of k))] [ExpChar k p]

omit [ExpChar k p] in
theorem base_tower [Algebra k K] [IsIntegral X] [IsIntegral Y] [Y.Over (Spec (.of K))]
    (π : Y ⟶ pullback (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    (over : π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K) = Y ↘ Spec (.of K)) :
    let f := π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
    ∀ (_ : IsDominant f),
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := ((algebraMap K Y.functionField).comp (algebraMap k K)).toAlgebra
    IsScalarTower k X.functionField Y.functionField := by
  intro f dom alg base
  have eq : CommRingCat.ofHom (algebraMap k K) ≫
      CommRingCat.ofHom (algebraMap K Y.functionField) =
      CommRingCat.ofHom (algebraMap k X.functionField) ≫ f.functionFieldMap := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp,
      ← Scheme.fromSpecStalk_genericPoint_comp_over,
      ← Scheme.fromSpecStalk_genericPoint_comp_over, ← Category.assoc,
      f.SpecMap_functionFieldMap_fromSpecStalk]
    rw [← over]
    simp only [f, Category.assoc, pullback.condition]
  exact .of_algebraMap_eq fun a ↦ congrArg (fun v ↦ v.hom a) eq

theorem normalized_aux [Algebra k K] [IsIntegral X] [IsNormalScheme X]
    [IsNoetherian X] [IsIntegrallyClosedIn k X.functionField]
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    (hp : 1 < p) (roots : ∀ c : k, ∃ b : K, b ^ p = algebraMap k K c)
    (base : Frobenius.HeightOne p (algebraMap k K)) [IsFinite (Spec.algebraMap k K)]
    (pull KY : SchemeWeilDivisor N.Y) :
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
    ∀ (_ : IsDominant f), (∀ t, Frobenius.HeightOne p (f.stalkMap t).hom) →
      let _ := f.functionFieldMap.hom.toAlgebra
      FiniteDuality X.functionField (KY - pull) →
        Conclusion p pull KY (¬ GeometricallyReduced (X ↘ Spec (.of k))) := by
  intro iy pr no f dom height alg dual
  have := N.normal
  have := N.finite
  let _ : N.Y.Over (Spec (.of K)) :=
    ⟨N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K)⟩
  have : IsProper (N.Y ↘ Spec (.of K)) := pr
  let _ : Algebra k N.Y.functionField :=
    ((algebraMap K N.Y.functionField).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K N.Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have tower := base_tower N.π rfl dom
  have := base.integral (by omega)
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  obtain ⟨fin, ht⟩ := height_at f (by omega) (genericPoint N.Y) height
  have := inseparable ht
  obtain ⟨n, dim⟩ := IsPurelyInseparable.finrank_eq_pow X.functionField N.Y.functionField p
  have gen := compositum N.π rfl (generic_mono N)
  have bases := local_bases f hp height dim
  have := expChar_of_injective_algebraMap (algebraMap X.functionField N.Y.functionField).injective p
  have rel := relative_of_duality hp ht bases (fun _ h ↦ top_ne hp ht dim h) dual
  obtain ⟨M, F, mov, fixed, eq, ne⟩ := formula hp ht roots dim bases gen rel
  refine ⟨M, F, mov, fixed, eq, fun bad ↦ ne fun red ↦ bad ?_⟩
  rw [geometricallyReduced_iff_functionField, Algebra.isGeometricallyReduced_field_iff]
  exact Frobenius.reduced_extension hp roots red _

/-- The finite Frobenius case of the formula used in §4 of red. The comparison
of the chosen canonical divisors with finite duality is isolated in `FiniteDuality`. -/
theorem normalizedFormula (h : RegularSurface k X)
    (N : NormalizedChange k (frobeniusBase k p) (X ↘ Spec (.of k)))
    (hp : 1 < p) [IsFinite (frobeniusBase k p)] (pull KY : SchemeWeilDivisor N.Y) :
    let _ := h.integral
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p))
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (frobeniusBase k p)
    let _ : IsDominant f := (Frobenius.normalized_height h N (by omega)).1
    let _ := f.functionFieldMap.hom.toAlgebra
    FiniteDuality X.functionField (KY - pull) →
      Conclusion p pull KY (¬ GeometricallyReduced (X ↘ Spec (.of k))) := by
  intro ix iy pr no f dom alg dual
  let _ : Algebra k k := (frobenius k p).toAlgebra
  have : IsFinite (Spec.algebraMap k k) := inferInstanceAs (IsFinite (frobeniusBase k p))
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := exact_constants h.constants
  exact normalized_aux (K := k) N hp (fun c ↦ ⟨c, rfl⟩) (fun z ↦ ⟨z, rfl⟩) pull KY dom
    (Frobenius.normalized_height h N (by omega)).2 dual

open Scheme.CartierDivisor

omit [ExpChar k p] [X.Over (Spec (.of k))] in
theorem cartier_power [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme Y]
    (A B C P : Scheme.CartierDivisor Y)
    {D M F : SchemeWeilDivisor Y} (ha : A.toWeilDivisor = p • D)
    (hb : B.toWeilDivisor = p • M) (hc : C.toWeilDivisor = p • F)
    (eq : D + (p - 1) • (M + F) = P.toWeilDivisor) :
    A.toLineBundleClass * (B.toLineBundleClass * C.toLineBundleClass) ^ (p - 1) =
      P.toLineBundleClass ^ p := by
  have h : A + (p - 1) • (B + C) = p • P := by
    apply toWeilDivisorHom_injective
    rw [map_add, map_nsmul, map_add, map_nsmul]
    simp only [toWeilDivisorHom_apply, ha, hb, hc, ← eq, smul_add]
    rw [smul_comm p (p - 1) M, smul_comm p (p - 1) F]
  have e := congrArg toLineBundleClassHom h
  rw [map_add, map_nsmul, map_add, map_nsmul] at e
  simp only [toLineBundleClassHom_apply] at e
  exact congrArg Additive.toMul e

/-- For a relative dualizing divisor D and a bundle ω downstairs, twist by
the actual pullback of ω. The corrected divisor is Cartier. Its class after
clearing denominators uses exactly the multiples in the resolution argument. -/
theorem pullbackFormula (h : RegularSurface k X)
    (N : NormalizedChange k (frobeniusBase k p) (X ↘ Spec (.of k)))
    (hp : 1 < p) [IsFinite (frobeniusBase k p)] (ω : InvertibleSheaf X)
    (D : SchemeWeilDivisor N.Y)
    (bad : ¬ IsReduced (pullback (X ↘ Spec (.of k)) (frobeniusBase k p))) :
    let _ := h.integral
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p))
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (frobeniusBase k p)
    let _ : IsDominant f := (Frobenius.normalized_height h N (by omega)).1
    let _ := f.functionFieldMap.hom.toAlgebra
    let L := LineBundleClass.pullback f (LineBundleClass.mk ω)
    let m := Frobenius.multiple h N
    FiniteDuality X.functionField D →
      ∃ (P Q : Scheme.CartierDivisor N.Y) (M F : SchemeWeilDivisor N.Y),
        P.toLineBundleClass = L ∧ Movable M ∧ M ≠ 0 ∧ Fixed (M + F) F ∧
        Q.toWeilDivisor = D + P.toWeilDivisor + (p - 1) • (M + F) ∧
        Q.toLineBundleClass = L ∧
        m (D + P.toWeilDivisor) * (m M * m F) ^ (p - 1) = L ^ p := by
  intro ix iy pr no f dom alg L m dual
  have := N.normal
  obtain ⟨P, rep⟩ := toLineBundleClass_surjective L
  let KY := D + P.toWeilDivisor
  obtain ⟨M, F, mov, fixed, eq, ne⟩ := normalizedFormula h N hp P.toWeilDivisor KY
    (by rwa [show KY - P.toWeilDivisor = D from add_sub_cancel_right _ _])
  obtain ⟨u, hu⟩ := (orders N.Y).linearlyEquivalent_iff_exists_principalDivisor.mp eq
  let Q := Scheme.principalCartierDivisor N.Y u.toMul + P
  have cycle : Q.toWeilDivisor = KY + (p - 1) • (M + F) := by
    rw [← toWeilDivisorHom_apply, show Q = _ from rfl, map_add,
      toWeilDivisorHom_apply, toWeilDivisorHom_apply, toWeilDivisor_principalCartierDivisor,
      hu, sub_add_cancel]
  have bundle : Q.toLineBundleClass = L := by
    rw [show Q = _ from rfl, toLineBundleClass_add, toLineBundleClass_principalCartierDivisor,
      one_mul, rep]
  refine ⟨P, Q, M, F, rep, mov, ne (fun red ↦ bad ((frobenius_test hp _).mp red)),
    fixed, cycle, bundle, ?_⟩
  obtain ⟨A, ha, ea⟩ := Frobenius.multiple_rep h N KY
  obtain ⟨B, hb, eb⟩ := Frobenius.multiple_rep h N M
  obtain ⟨C, hc, ec⟩ := Frobenius.multiple_rep h N F
  have e := cartier_power A B C Q ha hb hc cycle.symm
  rw [ea, eb, ec, bundle] at e
  exact e

end Surfaces.Red.Canonical
