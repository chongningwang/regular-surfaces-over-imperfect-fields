/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CaseB
public import Surfaces.Eff.AlbaneseCurve

/-! # The Albanese fibration in the geometrically non-normal case
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {a : X ⟶ P} {ω : InvertibleSheaf X} {p : ℕ}

/-- The fibration, dimension-two isomorphism and dimension-one quotient of
the Albanese structure theorem. The quotient uses the scheme kernel of
multiplication and the scheme fiber over the identity. -/
structure AlbaneseStructure (k : Type u) [Field k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
    (π : P ⟶ Spec (.of k)) (a : X ⟶ P) : Prop where
  fibration : IsContraction a
  surface : topologicalKrullDim P = 2 → IsIso a
  curve : topologicalKrullDim P = 1 → AlbaneseQuotient k π a

theorem AlbaneseStructure.surjective (s : AlbaneseStructure k π a) : Surjective a := by
  have := s.fibration
  infer_instance

theorem Albanese.structure_of_trivial (A : Albanese k X π a)
    (h : RegularSurface k X) (t : TrivialAlbanese k X) : AlbaneseStructure k π a := by
  have := h.integral
  have := h.proper
  have := iso_of_exact h.constants
  have := A.trivial_iff.mp t
  have : IsContraction (X ↘ Spec (.of k)) :=
    ⟨fun U ↦ (X ↘ Spec (.of k)).isIso_app_of_isIso_appTop U⟩
  have dim := (A.dim_zero_iff h.constants).mpr t
  refine ⟨?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · have eq : a = (X ↘ Spec (.of k)) ≫ inv π := by rw [← A.overBase, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]
    rw [eq]
    infer_instance
  · rw [dim] at e
    norm_num at e
  · rw [dim] at e
    norm_num at e

theorem AlbaneseStructure.of_iso (h : RegularSurface k X) (iso : IsIso a) :
    AlbaneseStructure k π a := by
  refine ⟨inferInstance, fun _ ↦ iso, fun e ↦ ?_⟩
  rw [← a.homeomorph.isHomeomorph.topologicalKrullDim_eq, h.dimension] at e
  norm_num at e

theorem AlbaneseStructure.of_quotient (dim : topologicalKrullDim P = 1)
    (q : IsContraction a ∧ AlbaneseQuotient k π a) : AlbaneseStructure k π a := by
  refine ⟨q.1, fun e ↦ ?_, fun _ ↦ q.2⟩
  rw [dim] at e
  norm_num at e

theorem caseB_structure [IsSepClosed k] [Fact p.Prime] [CharP k p]
    (th : SurfaceInputs.{u} p) (ab : AlbaneseInputs.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (A : Albanese k X π a) (nt : ¬ TrivialAlbanese k X) :
    topologicalKrullDim P = 1 ∧ AlbaneseStructure k π a := by
  obtain ⟨-, dim, r, fib⟩ := caseB_second_fibration th ab.images h can num nn A nt
  have tor : mk ω ^ 12 = 1 := by
    rcases caseB th h can num nn nt with b | b
    · exact b.2
    rw [show 12 = 6 * 2 from rfl, pow_mul, b.2, one_pow]
  exact ⟨dim, .of_quotient dim (pencil_quotient ab th h can (by decide : 0 < 12) tor A dim fib)⟩

end Surfaces.Eff
