/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ParaCurve
public import Surfaces.Eff.WeierstrassBase
public import Surfaces.Eff.PencilTranslation

/-! # The elliptic Albanese target
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] [IsSepClosed k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {a : X ⟶ P} {ω : InvertibleSheaf X} {p : ℕ}

theorem WeierstrassModels.torsors (we : WeierstrassModels k) : GenusOneTorsors k := by
  intro C _ _ _ gen sm
  obtain ⟨z, hz⟩ := smooth_point (C ↘ Spec (.of k))
  exact weierstrass_para ⟨C, _, z, we z hz gen⟩

/-- Classical curve and group results used for the Albanese fibration. -/
structure AlbaneseInputs (p : ℕ) : Prop extends TranslationInputs.{u} p where
  dimension : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], JacobianDimension F
  models : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], WeierstrassModels F
  quotients : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], AbelianImageQuotients F

theorem AlbaneseInputs.images (ab : AlbaneseInputs.{u} p) : EllipticImages.{u} p :=
  ⟨fun F _ _ _ ↦ WeierstrassModels.torsors (ab.models F), ab.quotients⟩

theorem pencil_quotient [Fact p.Prime] [CharP k p] (ab : AlbaneseInputs.{u} p)
    (th : SurfaceInputs.{u} p) (h : RegularSurface k X) (can : IsCanonical k X ω)
    {m : ℕ} (pos : 0 < m) (tor : mk ω ^ m = 1) (A : Albanese k X π a)
    (dim : topologicalKrullDim P = 1) {r : TransversePencil k a} (fib : EllipticPencil r) :
    IsContraction a ∧ AlbaneseQuotient k π a := by
  let _ : P.Over (Spec (.of k)) := ⟨π⟩
  obtain ⟨curve, z, hz, gen⟩ := A.target.curve (ab.dimension k) dim
  have : Smooth (P ↘ Spec (.of k)) := A.target.smooth
  let E : EllipticCurveGeom (Spec (.of k)) := ⟨P, π, z, ab.models k z hz gen⟩
  let u : X.asOver (Spec (.of k)) ⟶ E.toCommGrp.X := Over.homMk a A.overBase
  have : GeometricallyIntegral E.toCommGrp.X.hom := E.geometricallyIntegral_structureMap
  have ell : EllipticBase k E.toCommGrp := ⟨curve, A.target.smooth, gen⟩
  exact pencil_fibration (E := E.toCommGrp) (a := u) (r := r) ab.toTranslationInputs th
    (WeierstrassModels.torsors (ab.models k)) h can pos tor A ell (elliptic_multiplication E) fib

end Surfaces.Eff
