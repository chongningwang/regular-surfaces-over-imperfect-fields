/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericBound
public import Surfaces.Eff.EulerFiber
public import Surfaces.Eff.CaseBImage

/-! # The generic curve of a transverse pencil has genus one

A nonconstant map to a para-abelian variety excludes genus zero.
The Euler characteristic of the closed fibers gives the other bound,
without any hypothesis of geometric reducedness of the surface.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {a : X ⟶ P} {ω : InvertibleSheaf X}

/-- The properties of the generic fiber needed for the Jacobian action. -/
structure EllipticPencil (r : TransversePencil k a) : Prop where
  curve : let _ := r.fiberOver; r.fiber.IsCurveOver r.field
  genus : let _ := r.fiberOver; Scheme.genus r.field r.fiber = 1
  smooth : let _ := r.fiberOver; Smooth (r.fiber ↘ Spec r.field)
  horizontal : ¬ (Set.range (r.incl ≫ a)).Subsingleton

theorem TransversePencil.elliptic (r : TransversePencil k a)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (LineBundleClass.mk ω))
    (pa : ParaAbelian k π) (ha : a ≫ π = X ↘ Spec (.of k)) :
    EllipticPencil r := by
  have := pa.1
  let _ := r.fiberOver
  have curve := r.curve_generic h ha
  have nc := r.generic_transverse h ha
  obtain ⟨K, rep⟩ := h.line_surjective (LineBundleClass.mk ω)
  have th := h.serreTheory can rep
  rw [← rep] at num
  have ub : Scheme.genus r.field r.fiber ≤ 1 := by
    rw [Scheme.genus_def]
    exact generic_bound h r.base (r.toCurveBase.fiber_chi h th num)
  have nz : Scheme.genus r.field r.fiber ≠ 0 :=
    fun z ↦ nc (pa.genus_zero (F := ↥r.field) r.scalars (r.triangle ha) z)
  have one : Scheme.genus r.field r.fiber = 1 := by omega
  exact ⟨curve, one, pa.genus_one_smooth (F := ↥r.field) r.scalars (r.triangle ha)
    nc one r.constants, nc⟩

/-- Case B supplies both the image statement and a smooth genus-one
generic fiber, with no group-action extension assumption. -/
theorem caseB_second_fibration {p : ℕ} [Fact p.Prime] [CharP k p] [IsSepClosed k]
    (th : SurfaceInputs.{u} p) (ab : EllipticImages.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (LineBundleClass.mk ω))
    (nn : ¬ GeomNormal k X) (A : Albanese k X π a) (nt : ¬ TrivialAlbanese k X) :
    Surjective a ∧ topologicalKrullDim P = 1 ∧ ∃ r : TransversePencil k a, EllipticPencil r := by
  have := h.integral
  have nc := mt (A.constant_iff h.constants).mpr nt
  obtain ⟨r⟩ := caseB_pencil th h can num nn A.target A.overBase nc
  obtain ⟨sur, dim⟩ := caseB_albanese th ab h can num nn A nt
  exact ⟨sur, dim, r, r.elliptic h can num A.target A.overBase⟩

end Surfaces.Eff
