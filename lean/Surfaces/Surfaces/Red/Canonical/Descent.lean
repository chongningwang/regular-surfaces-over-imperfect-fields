/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.FiniteWitness
public import Surfaces.Red.Frobenius.Extension

/-! # A moving canonical correction over a finite witness for arbitrary ground fields -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red.Canonical

universe u

variable {k K E : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y]
  [IsNoetherian Y] [IsProper (Y ↘ Spec (.of K))]
  [Algebra k Y.functionField] [IsScalarTower k K Y.functionField] [Algebra.IsIntegral k K]

include K in
/-- A finite witness may introduce additional constants. Take all the algebraic
constants in the new function field before applying the variation argument. -/
theorem constant_criterion (a : Y.functionField) :
    a ∈ algebraicClosure k Y.functionField ↔
      ∀ t : CodimensionOnePoint Y, a ∈ localRing t := by
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  let _ : Algebra K Γ(Y, ⊤) := (Scheme.Modules.baseRingToGlobalSections K Y).toAlgebra
  have : IsScalarTower K Γ(Y, ⊤) Y.functionField :=
    .of_algebraMap_eq (Scheme.baseRingToFunctionField_apply K Y)
  rw [mem_algebraicClosure_iff']
  constructor
  · intro ha t
    have := Y.isIntegrallyClosedIn_functionField ⊤ (fun _ _ ↦ inferInstance)
    have h : _root_.IsIntegral K a := ha.tower_top
    obtain ⟨b, hb⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
      (h.tower_top : _root_.IsIntegral Γ(Y, ⊤) a)
    exact ⟨_, (Y.algebraMap_germ_eq_germToFunctionField
      (show (t : Y) ∈ (⊤ : Y.Opens) from trivial) b).trans hb⟩
  intro h
  obtain ⟨b, hb⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (X := Y) (U := ⊤) (fun _ _ ↦ inferInstance) (fun t _ ↦ regular_order t (h t))
  have hi : _root_.IsIntegral K b := Scheme.Modules.isIntegral_baseRingToGlobalSections Y K b
  rw [← hb]
  exact isIntegral_trans _ (hi.map (IsScalarTower.toAlgHom K Γ(Y, ⊤) Y.functionField))

variable [Algebra E Y.functionField] [IsScalarTower k E Y.functionField]
  [IsIntegrallyClosedIn k E] {p n : ℕ} [ExpChar E p]

theorem witness_formula (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (dim : Module.finrank E Y.functionField = p ^ n) (bases : LocalBases E Y (Fin n))
    (gen : IntermediateField.adjoin E (Set.range (algebraMap K Y.functionField)) = ⊤)
    {pull KY : SchemeWeilDivisor Y} (dual : Relative E (KY - pull))
    (bad : ¬ _root_.IsReduced (K ⊗[k] E)) : Conclusion p pull KY True := by
  let F := algebraicClosure k Y.functionField
  let j : K →ₐ[k] F := (IsScalarTower.toAlgHom k K Y.functionField).codRestrict F.toSubalgebra
    (fun x ↦ mem_algebraicClosure_iff'.mpr
      ((Algebra.IsIntegral.isIntegral x).map (IsScalarTower.toAlgHom k K Y.functionField)))
  have big : IntermediateField.adjoin E (Set.range (algebraMap F Y.functionField)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨j x, rfl⟩
  have reg {z} (hz : z ∈ Set.range (algebraMap F Y.functionField)) (t : CodimensionOnePoint Y) :
      z ∈ localRing t := by
    obtain ⟨x, rfl⟩ := hz
    exact (constant_criterion (k := k) (K := K) _).mp x.property t
  have poles (z : Y.functionField) (hz : z ∉ Set.range (algebraMap F Y.functionField)) :
      ∃ t : CodimensionOnePoint Y, Y.ord z (t : Y) < 0 := by
    by_contra! h
    have mem : z ∈ F := by
      apply (constant_criterion (k := k) (K := K) z).mpr
      intro t
      have := IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
      exact Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (h t)
    exact hz ⟨⟨z, mem⟩, rfl⟩
  obtain ⟨M, G, mov, fix, eq, ne⟩ :=
    formula_from_constants (k := k) hp ht dim bases big reg poles dual
  refine ⟨M, G, mov, fix, eq, fun _ ↦ ne fun red ↦ bad ?_⟩
  let i := (Algebra.TensorProduct.map j (AlgHom.id k E)).toRingHom
  exact isReduced_of_injective i
    (Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap j.injective)

section Surface

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [ExpChar k p]

/-- A finite normalized model bearing the moving correction. The relative
divisor D is characterized by the local dual modules. -/
@[expose] def Corrected (h : RegularSurface k X) (ω : InvertibleSheaf X)
    (base : Frobenius.HeightOne p (algebraMap k K))
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k))) : Prop :=
  let _ := h.integral
  let _ := N.integral
  let _ := N.proper
  let _ := isNoetherian_of_finiteType
    (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
  let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
  let _ : IsDominant f := (Frobenius.extension_height h base N).1
  let _ := f.functionFieldMap.hom.toAlgebra
  let L := LineBundleClass.pullback f (LineBundleClass.mk ω)
  (∀ B : SchemeWeilDivisor N.Y, ∃! C : Scheme.CartierDivisor N.Y,
    C.toWeilDivisor = p • B) ∧
  ∃ (D : SchemeWeilDivisor N.Y) (P Q : Scheme.CartierDivisor N.Y)
    (M F : SchemeWeilDivisor N.Y), FiniteDuality X.functionField D ∧
    P.toLineBundleClass = L ∧ Movable M ∧ M ≠ 0 ∧ Fixed (M + F) F ∧
    Q.toWeilDivisor = D + P.toWeilDivisor + (p - 1) • (M + F) ∧ Q.toLineBundleClass = L

/-- The finite witness gives a relative dualizing divisor and a nonzero moving
correction in every dimension. The twist P can be chosen after normalization. -/
theorem normalized_correction [IsIntegral X] [IsNormalScheme X] [IsProper (X ↘ Spec (.of k))]
    [IsIntegrallyClosedIn k X.functionField] (hp : 1 < p) [FiniteDimensional k K]
    (base : Frobenius.HeightOne p (algebraMap k K))
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    (bad : ¬ _root_.IsReduced (K ⊗[k] X.functionField)) (P : SchemeWeilDivisor N.Y) :
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
    let _ : IsDominant f := (Frobenius.normal_extension_height base N).1
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ D : SchemeWeilDivisor N.Y, FiniteDuality X.functionField D ∧
      Conclusion p P (D + P) True := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := N.normal
  have := N.integral
  have := N.proper
  have := N.finite
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
  let _ : N.Y.Over (Spec (.of K)) :=
    ⟨N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K)⟩
  have : IsProper (N.Y ↘ Spec (.of K)) := N.proper
  have := isNoetherian_of_finiteType (N.Y ↘ Spec (.of K))
  obtain ⟨dom, height⟩ := Frobenius.normal_extension_height base N
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := ((algebraMap K N.Y.functionField).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K N.Y.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have := base_tower N.π rfl dom
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  obtain ⟨fin, ht⟩ := height_at f (by omega) (genericPoint N.Y) height
  have := inseparable ht
  obtain ⟨n, dim⟩ := IsPurelyInseparable.finrank_eq_pow X.functionField N.Y.functionField p
  have bases := local_bases f hp height dim
  have := expChar_of_injective_algebraMap (algebraMap X.functionField N.Y.functionField).injective p
  obtain ⟨D, dual⟩ := exists_duality f hp height
  have rel := relative_of_duality hp ht bases (fun _ h ↦ top_ne hp ht dim h) dual
  have gen := compositum N.π rfl (generic_mono N)
  refine ⟨D, dual, witness_formula hp ht dim bases gen ?_ bad⟩
  rwa [add_sub_cancel_right]

open Scheme.CartierDivisor in
theorem corrected_model (h : RegularSurface k X) (ω : InvertibleSheaf X) (hp : 1 < p)
    [FiniteDimensional k K] (base : Frobenius.HeightOne p (algebraMap k K))
    (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k)))
    (bad : let _ := h.integral; ¬ _root_.IsReduced (K ⊗[k] X.functionField)) :
    Corrected h ω base N := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := exact_constants h.constants
  have := N.normal
  have := N.integral
  have := N.proper
  have := N.finite
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (Spec.algebraMap k K)
  let _ : N.Y.Over (Spec (.of K)) :=
    ⟨N.π ≫ pullback.snd (X ↘ Spec (.of k)) (Spec.algebraMap k K)⟩
  have : IsProper (N.Y ↘ Spec (.of K)) := N.proper
  have := isNoetherian_of_finiteType (N.Y ↘ Spec (.of K))
  obtain ⟨dom, height⟩ := Frobenius.extension_height h base N
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨P, rep⟩ := toLineBundleClass_surjective
    (LineBundleClass.pullback f (LineBundleClass.mk ω))
  obtain ⟨D, dual, M, F, mov, fixed, eq, ne⟩ :=
    normalized_correction hp base N bad P.toWeilDivisor
  obtain ⟨u, hu⟩ := (orders N.Y).linearlyEquivalent_iff_exists_principalDivisor.mp eq
  let Q := Scheme.principalCartierDivisor N.Y u.toMul + P
  refine ⟨Frobenius.p_cartier h f (by omega) height, D, P, Q, M, F, dual, rep, mov,
    ne trivial, fixed, ?_, ?_⟩
  · rw [← toWeilDivisorHom_apply, show Q = _ from rfl, map_add,
      toWeilDivisorHom_apply, toWeilDivisorHom_apply, toWeilDivisor_principalCartierDivisor,
      hu, sub_add_cancel]
  rw [show Q = _ from rfl, toLineBundleClass_add, toLineBundleClass_principalCartierDivisor,
    one_mul, rep]

/-- Even if Frobenius is infinite, nonreducedness produces a finite normalized
base change with a nonzero moving part and p-Cartier Weil divisors. -/
theorem finite_model (h : RegularSurface k X) (ω : InvertibleSheaf X) (hp : 1 < p)
    (bad : ¬ GeometricallyReduced (X ↘ Spec (.of k))) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : FiniteDimensional k F)
      (base : Frobenius.HeightOne p (algebraMap k F)),
      Corrected h ω base (h.normalizedChange F (Spec.algebraMap k F)) := by
  have := h.integral
  obtain ⟨F, field, alg, fin, ht, nr⟩ := finite_obstruction hp bad
  exact ⟨F, field, alg, fin, ht, corrected_model h ω hp ht _ nr⟩

end Surface

end Surfaces.Red.Canonical
