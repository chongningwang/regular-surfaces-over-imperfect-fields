/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TwistRegular
public import Surfaces.Red.Canonical.Normalized
public import TauCeti.AlgebraicGeometry.Geometrically.FunctionField

/-! # Reading the torsion equation on a normalized field extension

For a geometrically integral variety the algebraic extension of its
function field by constants is a tensor product. Its full constants
are the chosen field. This also works over an algebraic closure.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped TensorProduct
open Canonical

namespace Twist

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {X Z : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [IsIntegral Z]
  [Z.Over (Spec (.of F))] [IsProper (Z ↘ Spec (.of F))]
  (π : Z ⟶ Extend k F X) [IsDominant (π ≫ Extend.fst k F X)]
  (ov : π ≫ Extend.base k F X = Z ↘ Spec (.of F))
  (mono : Mono (Z.fromSpecStalk (genericPoint Z) ≫ π))
  (geom : GeometricallyIntegral (X ↘ Spec (.of k)))

include ov mono geom

theorem constants : Function.Bijective (Scheme.Modules.baseRingToGlobalSections F Z) := by
  let f := π ≫ Extend.fst k F X
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := ((algebraMap F Z.functionField).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Z.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have := base_tower π ov (inferInstanceAs (IsDominant f))
  have h : TauCeti.constantCompositum X.functionField F Z.functionField = ⊤ := by
    rw [TauCeti.constantCompositum_def]
    exact compositum π ov mono
  exact Z.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn F
    (isIntegrallyClosedIn_of_constantCompositum_eq_top (k := k) h)

theorem split (h : RegularVariety k X) [IsNormalScheme Z] {p : ℕ} {L : LineBundleClass X}
    (d : Datum p L) (triv : pullback (π ≫ Extend.fst k F X) L = 1) :
    ∃ (w : X.functionField ⊗[k] F) (u : F),
      (d.a : X.functionField) ⊗ₜ[k] (1 : F) = (1 ⊗ₜ[k] u) * w ^ p := by
  have := h.proper
  have := h.regular
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := isNoetherian_of_finiteType (Z ↘ Spec (.of F))
  let f := π ≫ Extend.fst k F X
  obtain ⟨z, u, eq⟩ := d.root_of_trivial f (constants π ov mono geom) triv
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := ((algebraMap F Z.functionField).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Z.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have := base_tower π ov (inferInstanceAs (IsDominant f))
  have gen : TauCeti.constantCompositum X.functionField F Z.functionField = ⊤ := by
    rw [TauCeti.constantCompositum_def]
    exact compositum π ov mono
  have bij := TauCeti.productMap_bijective_of_constantCompositum_eq_top (k := k) gen
  obtain ⟨w, hw⟩ := bij.2 z
  refine ⟨w, u, bij.1 ?_⟩
  rw [map_mul, map_pow, hw, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, map_one, one_mul]
  exact eq

end Twist

end Surfaces.Eff
