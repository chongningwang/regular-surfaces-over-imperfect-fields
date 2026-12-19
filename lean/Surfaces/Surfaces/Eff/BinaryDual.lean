/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryRegular
public import Surfaces.Eff.CurveTrace
public import Surfaces.Eff.Linearization
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk

/-! # Integral binary covers and the dualizing line
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules
open scoped MonoidalCategory

noncomputable section

variable {k : Type u} [Field k]

theorem regular_integral {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [TauCeti.AlgebraicGeometry.IsRegular X]
    (h : Function.Bijective (baseRingToGlobalSections k X)) : IsIntegral X := by
  have : IsLocalRing Γ(X, ⊤) := (RingEquiv.ofBijective (baseRingToGlobalSections k X) h).isLocalRing
  have := Scheme.connectedSpace_of_isLocalRing_Γ X
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk X

namespace Binary

variable {D : Binary k}

abbrev obj (D : Binary k) : Over (Spec (.of k)) := D.curve.asOver (Spec (.of k))

theorem Parameters.regular (h : D.Parameters) : TauCeti.AlgebraicGeometry.IsRegular D.curve := by
  apply (isRegular_iff_openCover D.cover).mpr
  intro i
  exact (isRegular_Spec_iff (.of (D.Chart i))).mpr (h.chart i)

theorem Parameters.curve (h : D.Parameters) : D.curve.IsCurveOver k := by
  have := h.regular
  have := regular_integral D.constants
  exact ⟨D.dimension⟩

theorem Parameters.dual (h : D.Parameters) (dual : CurveDuality k) :
    DualizingAt k D.curve 1 (𝟙_ D.curve.Modules) := by
  have := h.regular
  have := h.curve
  exact genus_one_dual dual D.constants D.genus_one

theorem Parameters.top (h : D.Parameters) (dual : CurveDuality k) :
    TopLine 1 D.obj (InvertibleSheaf.trivial D.curve) :=
  ⟨D.proper, D.dimension, (h.dual dual).iso (InvertibleSheaf.trivialObjIsoUnit _)⟩

end Binary

end

end Surfaces.Eff
