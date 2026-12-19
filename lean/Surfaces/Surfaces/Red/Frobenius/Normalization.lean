/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Birational
public import Surfaces.Red.Frobenius.HeightOne
public import TauCeti.AlgebraicGeometry.Normalization.Regular
public import TauCeti.AlgebraicGeometry.Normalization.Finite

/-! # The normalized reduced base change in Theorem 4.1 -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Red

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The scheme and maps obtained by reducing and normalizing after base change. -/
structure NormalizedChange (K : Type u) [Field K] (g : Spec (.of K) ⟶ Spec (.of k))
    (f : X ⟶ Spec (.of k)) where
  Y : Scheme.{u}
  π : Y ⟶ pullback f g
  integral : IsIntegral Y
  normal : IsNormalScheme Y
  finite : IsFinite π
  proper : IsProper (π ≫ pullback.snd f g)
  presentation :
    let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds (pullback f g : Scheme))
    ∃ (_ : IsIntegral I.subscheme)
      (e : Y ≅ (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).normalization),
      π = e.hom ≫ (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization ≫
        I.subschemeι

/-- Normalize the reduction after a field extension in any dimension. -/
def NormalizedChange.ofProper [IsProper (X ↘ Spec (.of k))]
    [GeometricallyIrreducible (X ↘ Spec (.of k))]
    (K : Type u) [Field K] (g : Spec (.of K) ⟶ Spec (.of k)) :
    NormalizedChange K g (X ↘ Spec (.of k)) := by
  let f := X ↘ Spec (.of k)
  have irr : GeometricallyIrreducible f := inferInstance
  have : IrreducibleSpace (pullback f g : Scheme) :=
    pullback_of_geometrically irr.geometrically_irreducibleSpace K g
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds (pullback f g : Scheme))
  have : IsIntegral I.subscheme :=
    isIntegral_subscheme_vanishingIdeal (IrreducibleSpace.isIrreducible_univ _)
  let j := I.subscheme.fromSpecStalk (genericPoint I.subscheme)
  have : IsFinite j.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (I.subschemeι ≫ pullback.snd f g)
  refine ⟨j.normalization, j.fromNormalization ≫ I.subschemeι, inferInstance, ?_,
    inferInstance, inferInstance, inferInstance, Iso.refl _, ?_⟩
  · exact isNormalScheme_normalization_of_field (K := I.subscheme.functionField) j
  · simp [j, I]

/-- The normalization in the function field of the reduction is finite and normal,
even when the original field extension is infinite. -/
def RegularSurface.normalizedChange (h : RegularSurface k X)
    (K : Type u) [Field K] (g : Spec (.of K) ⟶ Spec (.of k)) :
    NormalizedChange K g (X ↘ Spec (.of k)) := by
  have := h.proper
  have := h.irreducible
  exact NormalizedChange.ofProper K g

/-- Use the original field with the Frobenius structure map, avoiding a choice of roots. -/
@[expose] def frobeniusBase (k : Type u) [Field k] (p : ℕ) [ExpChar k p] :
    Spec (.of k) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (frobenius k p))

omit [X.Over (Spec (.of k))] in
theorem frobenius_test {p : ℕ} [ExpChar k p] (hp : 1 < p) (f : X ⟶ Spec (.of k)) :
    GeometricallyReduced f ↔ IsReduced (pullback f (frobeniusBase k p)) := by
  let _ : Algebra k k := (frobenius k p).toAlgebra
  exact Frobenius.geometricallyReduced_iff (K := k) hp (fun c ↦ ⟨c, rfl⟩) f

end Surfaces.Red
