/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Image
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-! # Numerical triviality on a resolution with its own field of constants -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red

open RegularSurface

universe u

variable {k l : Type u} [Field k] [Field l] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of l))]

omit [X.Over (Spec (.of k))] in
/-- The structure map over k factors through the exact constants of Y.
Properness over k ensures that this is a finite extension. -/
theorem RegularSurface.factor_base (h : RegularSurface l Y)
    (q : Y ⟶ Spec (.of k)) [IsProper q] :
    ∃ (_ : Algebra k l), FiniteDimensional k l ∧
      (Y ↘ Spec (.of l)) ≫ Spec.algebraMap k l = q := by
  let _ : Y.Over (Spec (.of k)) := ⟨q⟩
  have := h.integral
  have : IsProper (Y ↘ Spec (.of k)) := ‹IsProper q›
  let e := RingEquiv.ofBijective (Scheme.Modules.baseRingToGlobalSections l Y) h.constants
  let a := e.symm.toRingHom.comp (Scheme.Modules.baseRingToGlobalSections k Y)
  let _ := a.toAlgebra
  refine ⟨a.toAlgebra, RingHom.finite_algebraMap.mp ?_, ?_⟩
  · exact (RingHom.Finite.of_surjective e.symm.toRingHom e.symm.surjective).comp
      (Scheme.Modules.finite_baseRingToGlobalSections Y k)
  apply ext_to_Spec
  change (Scheme.ΓSpecIso _).inv ≫ ((Y ↘ Spec (.of l)) ≫ Spec.map _).appTop =
    (Scheme.ΓSpecIso _).inv ≫ q.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  ext x
  have he : Scheme.Modules.baseRingToGlobalSections l Y (algebraMap k l x) =
      Scheme.Modules.baseRingToGlobalSections k Y x := e.apply_symm_apply _
  rw [Scheme.Modules.baseRingToGlobalSections_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    at he
  exact he

/-- Pulling a numerically trivial line bundle along a proper morphism to X
gives degree zero on every prime curve over the constants of the source. -/
theorem RegularSurface.degree_zero (h : RegularSurface k X) (r : RegularSurface l Y)
    (f : Y ⟶ X) [IsProper f] {ω : InvertibleSheaf X} (zero : TestDegrees k X ω (· = 0))
    (i : CodimensionOnePoint Y) :
    let _ := curveOver l i
    intersectionNumber l (prime i).subschemeι (pullback f (LineBundleClass.mk ω)) = 0 := by
  let _ := curveOver l i
  have := h.proper
  have := r.prime_curve i
  obtain ⟨alg, fin, eq⟩ := r.factor_base (f ≫ X ↘ Spec (.of k))
  let C := (prime i).subscheme
  let g := (prime i).subschemeι ≫ f
  let _ : C.Over (Spec (.of k)) := ⟨g ≫ X ↘ Spec (.of k)⟩
  have : g.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper (g ≫ X ↘ Spec (.of k)))
  have : C.IsCurveOver k := by
    constructor
    exact r.curveDim i
  have comp : (C ↘ Spec (.of l)) ≫ Spec.algebraMap k l = C ↘ Spec (.of k) := by
    change ((prime i).subschemeι ≫ Y ↘ Spec (.of l)) ≫ _ = (_ ≫ f) ≫ _
    rw [Category.assoc, eq, Category.assoc]
  have deg := Curve.pullback_zero k g zero
  rw [intersectionNumber_eq_finrank_mul g comp] at deg
  dsimp only
  rw [intersectionNumber_pullback]
  exact (mul_eq_zero.mp deg).resolve_left (by exact_mod_cast (Module.finrank_pos (R := k)
    (M := l)).ne')

/-- The resolution and the finite projection together preserve numerical triviality. -/
theorem RegularSurface.resolution_degree (h : RegularSurface k X) (r : RegularSurface l Y)
    (π : Z ⟶ X) [IsFinite π] (σ : Y ⟶ Z) [IsModification σ]
    {ω : InvertibleSheaf X} (zero : TestDegrees k X ω (· = 0)) (i : CodimensionOnePoint Y) :
    let _ := curveOver l i
    intersectionNumber l (prime i).subschemeι
      (pullback σ (pullback π (LineBundleClass.mk ω))) = 0 := by
  let _ := curveOver l i
  rw [pullback_comp]
  exact h.degree_zero r (σ ≫ π) zero i

end Surfaces.Red
