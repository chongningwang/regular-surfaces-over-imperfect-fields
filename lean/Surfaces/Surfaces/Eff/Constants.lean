/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Powers
public import Surfaces.Red.Canonical.Scalars
public import Surfaces.Red.Intersection.Resolution

/-! # The finite, possibly inseparable, field of constants

Rather than taking the field trace (which can vanish), we use the dual-frame
construction in Red to change coefficients in the duality pairing.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The exact field of constants of any proper integral scheme. -/
theorem exact_field (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : X.Over (Spec (.of F))),
      FiniteDimensional k F ∧ IsProper (X ↘ Spec (.of F)) ∧
      Function.Bijective (baseRingToGlobalSections F X) ∧
      (X ↘ Spec (.of F)) ≫ Spec.algebraMap k F = X ↘ Spec (.of k) := by
  let F := ↥Γ(X, ⊤)
  let _ : Field F := (isField_of_universallyClosed k (X ↘ Spec (.of k))).toField
  let _ : X.Over (Spec (.of F)) := ⟨X.toSpecΓ⟩
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop
  have comp : X.toSpecΓ ≫ Spec.map f = X ↘ Spec (.of k) := by
    rw [show f = _ from rfl, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      ← SpecMap_ΓSpecIso_hom, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id, Category.comp_id]
  have : IsProper (X.toSpecΓ ≫ Spec.map f) := by rw [comp]; infer_instance
  have prop : IsProper (X ↘ Spec (.of F)) := IsProper.of_comp X.toSpecΓ (Spec.map f)
  have ident (x : F) : baseRingToGlobalSections F X x = x := by
    rw [baseRingToGlobalSections_apply]
    change ((Scheme.ΓSpecIso Γ(X, ⊤)).inv ≫ X.toSpecΓ.appTop).hom x = x
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    rfl
  let _ : Algebra k F := f.hom.toAlgebra
  have fe : algebraMap k F = baseRingToGlobalSections k X :=
    RingHom.ext fun x ↦ (baseRingToGlobalSections_apply k X x).symm
  exact ⟨F, inferInstance, inferInstance, inferInstance,
    RingHom.finite_algebraMap.mp (fe.symm ▸ finite_baseRingToGlobalSections X k), prop,
    ⟨fun x y eq ↦ (ident x).symm.trans (eq.trans (ident y)), fun x ↦ ⟨x, ident x⟩⟩, comp⟩

/-- Make the exact field of constants the ground field without changing the scheme. -/
theorem ProjectiveSurface.constants (h : ProjectiveSurface k X) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : X.Over (Spec (.of F))),
      FiniteDimensional k F ∧ RegularSurface F X ∧
      (X ↘ Spec (.of F)) ≫ Spec.algebraMap k F = X ↘ Spec (.of k) := by
  have := h.integral
  have := h.proper
  obtain ⟨F, field, alg, over, fin, prop, c, eq⟩ := exact_field k X
  exact ⟨F, field, alg, over, fin, ⟨h.integral, h.dimension, h.regular, prop, h.ample, c⟩, eq⟩

section Tower

variable [X.Over (Spec (.of K))] [Algebra k K] [FiniteDimensional k K]
  (comp : (X ↘ Spec (.of K)) ≫ Spec.algebraMap k K = X ↘ Spec (.of k))

include comp

theorem canonical_over_constants {ω : InvertibleSheaf X} (h : IsCanonical k X ω) :
    IsCanonical K X ω :=
  Canonical.TopDual.over (R := ω.obj) h comp

/-- On a fixed integral closed curve the two degrees differ by the field degree. -/
theorem numTrivial_over_constants {L : LineBundleClass X} (h : NumTrivial k X L) :
    NumTrivial K X L := by
  intro C int over i closed hi dim
  let _ : C.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
  have tower : (C ↘ Spec (.of K)) ≫ Spec.algebraMap k K = C ↘ Spec (.of k) := by
    rw [hi, Category.assoc, comp]
    rfl
  have zero := h C i rfl dim
  rw [intersectionNumber_eq_finrank_mul i tower] at zero
  exact (mul_eq_zero.mp zero).resolve_left
    (Int.natCast_ne_zero.mpr (Module.finrank_pos (R := k) (M := K)).ne')

end Tower

/-- Reduction of the uniform bound to surfaces with exact constants, over all
finite extensions of the given ground field. -/
theorem uniform_of_exact {p : ℕ} [CharP k p]
    (bound : ∀ (F : Type u) [Field F] [Algebra k F] [FiniteDimensional k F]
      [X.Over (Spec (.of F))] [CharP F p], RegularSurface F X →
      ∀ ω : InvertibleSheaf X, IsCanonical F X ω → NumTrivial F X (mk ω) →
        mk ω ^ 60 = 1 ∧ (p ≠ 5 → mk ω ^ 12 = 1)) : UniformBound k X p := by
  intro h ω can zero
  obtain ⟨F, field, alg, over, fin, reg, comp⟩ := h.constants
  have := charP_of_injective_algebraMap (algebraMap k F).injective p
  exact bound F reg ω (canonical_over_constants comp can)
    (numTrivial_over_constants comp ((numTrivial_mk ω).mpr zero))

/-- Characteristic zero and the three positive-characteristic branches suffice. -/
theorem uniform_of_main {p : ℕ} [CharP k p]
    (pos : 0 < p → ∀ (F : Type u) [Field F] [Algebra k F] [FiniteDimensional k F]
      [X.Over (Spec (.of F))] [CharP F p], MainTheorem F X p)
    (zero : p = 0 → ∀ (F : Type u) [Field F] [Algebra k F] [FiniteDimensional k F]
      [X.Over (Spec (.of F))] [CharP F p], RegularSurface F X → ∀ ω : InvertibleSheaf X,
      IsCanonical F X ω → NumTrivial F X (mk ω) → mk ω ^ 12 = 1) : UniformBound k X p := by
  apply uniform_of_exact
  intro F _ _ _ _ _ reg ω can num
  rcases p.eq_zero_or_pos with hp | hp
  · have h := zero hp F reg ω can num
    exact ⟨pow_multiple h (by decide), fun _ ↦ h⟩
  exact uniform_exact hp (pos hp F) reg ω can ((numTrivial_mk ω).mp num)

end Surfaces.Eff
