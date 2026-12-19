/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Global
public import Surfaces.Red.Canonical.CartierTwist
public import Surfaces.Red.Canonical.Descent

/-! # The canonical representative on a finite normalized change -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Red.Canonical

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [Y.Over (Spec (.of k))]

theorem TopDual.iso {R S : Y.Modules} (h : TopDual k Y R) (e : S ≅ R) :
    TopDual k Y S := by
  exact TraceDuality.iso (i := 2) h e

variable [X.Over (Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
  [IsFinite f] [IsDominant f] [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
  [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y] {p : ℕ}

/-- Finite duality for the twisted divisor, in any cohomological degree. -/
theorem trace_divisor {i : ℕ} (hp : 0 < p)
    (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom)
    {ω : InvertibleSheaf X} (can : TraceDuality k X i ω.obj)
    (D : SchemeWeilDivisor Y) (P : Scheme.CartierDivisor Y)
    (rep : P.toLineBundleClass = LineBundleClass.pullback f (LineBundleClass.mk ω)) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    FiniteDuality X.functionField D → TraceDuality k Y i (D + P.toWeilDivisor).sheaf := by
  intro alg dvr dual
  rw [LineBundleClass.pullback_mk, Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj] at rep
  obtain ⟨e⟩ := rep
  have m : D.sheaf ⊗ P.toWeilDivisor.sheaf ≅ (D + P.toWeilDivisor).sheaf :=
    D.sheaf.tensorUnderlyingIso P.toWeilDivisor.sheaf ≪≫
      (TauCeti.SheafOfModules.tensorProductIso Y.sheaf D.sheaf P.toWeilDivisor.sheaf).symm ≪≫
      Normal.tensorProductSheafIso D _ P.isLocallyPrincipal_toWeilDivisor
  exact (trace_duality f hp height can D dual).iso
    (m.symm ≪≫ (Iso.refl D.sheaf ⊗ᵢ ((Normal.sheafIsoToWeilDivisor P).symm ≪≫ e)))

/-- The divisor D + P in the canonical correction formula represents the dual
of top cohomology, for any Cartier representative P of the pullback. -/
theorem canonical_divisor (hp : 0 < p)
    (height : ∀ t, Frobenius.HeightOne p (f.stalkMap t).hom)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (D : SchemeWeilDivisor Y) (P : Scheme.CartierDivisor Y)
    (rep : P.toLineBundleClass = LineBundleClass.pullback f (LineBundleClass.mk ω)) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
      fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
    FiniteDuality X.functionField D → TopDual k Y (D + P.toWeilDivisor).sheaf := by
  exact trace_divisor f (i := 2) hp height can D P rep

end Surfaces.Red.Canonical
