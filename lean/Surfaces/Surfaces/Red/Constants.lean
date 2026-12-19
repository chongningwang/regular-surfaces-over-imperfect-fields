/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Surface
public import TauCeti.AlgebraicGeometry.Scheme.GlobalFunctions
public import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! # Constants and geometric irreducibility, §2 of red -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k]

/-- Geometric irreducibility can be checked after passing to a separable closure.
For an arbitrary extension L compare both fibers over the algebraic closure of L. -/
theorem irreducible_descent {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (K : Type u) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (h : GeometricallyIrreducible (pullback.snd f (Spec.algebraMap k K))) :
    GeometricallyIrreducible f := by
  rw [geometricallyIrreducible_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let Ω := AlgebraicClosure L
  let e : K →ₐ[k] Ω := IsAlgClosed.lift
  let a := Spec.map (CommRingCat.ofHom e.toRingHom)
  let b := Spec.algebraMap L Ω
  let g := Spec.algebraMap k K
  let u := Spec.algebraMap k L
  have comm : a ≫ g = b ≫ u := by
    simp only [a, g, b, u, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    ext x
    exact (e.commutes x).trans (IsScalarTower.algebraMap_apply k L Ω x)
  let iso := pullbackLeftPullbackSndIso f g a ≪≫ pullback.congrHom rfl comm ≪≫
    (pullbackLeftPullbackSndIso f u b).symm
  have : IrreducibleSpace (pullback (pullback.snd f g) a : Scheme) :=
    pullback_of_geometrically h.geometrically_irreducibleSpace Ω a
  have : IrreducibleSpace (pullback (pullback.snd f u) b : Scheme) :=
    iso.hom.homeomorph.irreducibleSpace_iff.mp this
  let j := pullback.fst (pullback.snd f u) b
  exact j.surjective.irreducibleSpace j.continuous

/-- For exact constants the tensor product with a separable closure is a domain. -/
theorem field_irreducible {F : Type u} [Field F] [Algebra k F]
    (exactConstants : IsIntegrallyClosedIn k F) :
    GeometricallyIrreducible (Spec.algebraMap k F) := by
  let K := SeparableClosure k
  have := TauCeti.isDomain_tensorProduct_of_isIntegrallyClosedIn exactConstants K
  let e := pullbackSpecIso k F K
  apply irreducible_descent _ K
  exact GeometricallyIrreducible.of_comp_of_surjective e.inv _

variable {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Every rational function algebraic over k is regular on a normal integral scheme. -/
theorem exact_constants [IsIntegral X] [IsNormalScheme X]
    (const : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    IsIntegrallyClosedIn k X.functionField := by
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let _ : Algebra k Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections k X).toAlgebra
  have := X.isIntegrallyClosedIn_functionField ⊤ (fun _ _ ↦ inferInstance)
  have : IsScalarTower k Γ(X, ⊤) X.functionField :=
    .of_algebraMap_eq (Scheme.baseRingToFunctionField_apply k X)
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k X.functionField).injective, ?_⟩
  intro x hx
  obtain ⟨s, hs⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (hx.tower_top : _root_.IsIntegral Γ(X, ⊤) x)
  obtain ⟨c, hc⟩ := const.2 s
  exact ⟨c, (Scheme.baseRingToFunctionField_apply k X c).trans
    ((congrArg (X.germToFunctionField ⊤).hom hc).trans hs)⟩

theorem RegularSurface.irreducible (h : RegularSurface k X) :
    GeometricallyIrreducible (X ↘ Spec (.of k)) := by
  have := h.integral
  have := h.regularScheme
  have : GeometricallyIrreducible (X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of k))) := by
    rw [Scheme.fromSpecStalk_genericPoint_comp_over]
    exact field_irreducible (exact_constants h.constants)
  exact GeometricallyIrreducible.of_comp_isDominant (X.fromSpecStalk (genericPoint X)) _

theorem RegularSurface.integral_iff_reduced (h : RegularSurface k X) :
    GeometricallyIntegral (X ↘ Spec (.of k)) ↔ GeometricallyReduced (X ↘ Spec (.of k)) := by
  have := h.irreducible
  exact ⟨fun _ ↦ inferInstance, fun _ ↦
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _⟩

end Surfaces.Red
