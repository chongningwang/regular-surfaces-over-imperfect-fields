/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalChange
public import Surfaces.Eff.NeronSeveri
public import Surfaces.Eff.SteinFactorization
public import Surfaces.Eff.SurfaceProgram

/-! # The geometric integrality theorem in large characteristic

This specializes the large-characteristic theorem to numerically
trivial canonical class. The two endpoint contradictions use the
actual moving divisor, without a hypothesis on the configuration
of a resolution.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface
open CategoryTheory.Limits

/-- Surface theory used uniformly on finite extensions of the constant
field. Restriction for a Cartier dualizing sheaf follows from the Weil case. -/
structure SurfaceGeometry (k : Type u) [Field k] : Prop extends ResolutionTheory k where
  factorization : SteinFactorization k
  bounded : BoundedBlowdowns k

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] {ω : InvertibleSheaf X} {p : ℕ}

/-- Recover the normal projective ruling curve from the classical factorization. -/
theorem SurfaceGeometry.stein (g : SurfaceGeometry k) : SteinCurve k :=
  SteinFactorization.curve g.factorization

/-- Geometric finite generation remains a sufficient classical input. -/
theorem NeronSeveriFinite.bounded (ns : NeronSeveriFinite k) : BoundedBlowdowns k :=
  fun A ↦ ⟨_, shortChains_of_pairing A (ns.pairing A.regular)⟩

theorem SurfaceGeometry.program (g : SurfaceGeometry k) : SurfaceTheory k :=
  ⟨g.canonical, WeilRestriction.cartier g.restrict, g.stein, g.bounded⟩

variable [Fact p.Prime] [CharP k p]

theorem large_integral_sep [IsSepClosed k] (hp : 7 ≤ p)
    (geom : ∀ (F : Type u) [Field F] [CharP F p], SurfaceGeometry F)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  apply h.integral_iff_reduced.mpr
  by_contra bad
  obtain ⟨m⟩ := resolved_nonreduced (p := p) (fun F _ _ ↦ (geom F).toResolutionTheory)
    h can num bad
  have := m.b.characteristic
  rcases m.program (geom _).program (by omega) with ruled | ⟨Z, run, pt⟩
  · exact m.exclude_ruling bad hp ruled.some
  exact m.exclude_positive bad (by omega) run.reaches pt.2.1

variable (K) [Algebra k K]

theorem reduced_of_extension (hp : 1 < p) (red : GeometricallyReduced (Extend.base k K X)) :
    GeometricallyReduced (X ↘ Spec (.of k)) := by
  let E := AlgebraicClosure K
  let _ := Extend.over k K X
  have sq := (Extend.square K E (Extend k K X)).paste_horiz (Extend.square k K X)
  have comp : Spec.algebraMap K E ≫ Spec.algebraMap k K = Spec.algebraMap k E := by
    rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun a ↦ (IsScalarTower.algebraMap_apply k K E a).symm)
  rw [comp] at sq
  have : IsReduced (Extend K E (Extend k K X)) :=
    pullback_of_geometrically red.geometrically_isReduced E _
  apply (Frobenius.geometricallyReduced_iff (K := E) hp
    (fun c ↦ IsAlgClosed.exists_pow_nat_eq _ (by omega)) _).mpr
  exact isReduced_of_isOpenImmersion sq.isoPullback.inv

theorem large_of_extension [Algebra.IsIntegral k K] [IsSepClosed K] (hp : 7 ≤ p)
    (geom : ∀ (F : Type u) [Field F] [CharP F p], SurfaceGeometry F)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (r : let _ := Extend.over k K X; RegularSurface K (Extend k K X)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  let _ := Extend.over k K X
  have := h.proper
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : IsProper (Extend k K X ↘ Spec (.of K)) := Extend.proper K h
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have n := num.pull (Extend.fst k K X) (Spec.algebraMap k K) (Extend.square k K X).w
  rw [pullback_mk] at n
  have g := large_integral_sep hp geom r (canonicalBaseChange k K h ω can) n
  exact h.integral_iff_reduced.mpr
    (reduced_of_extension K (by omega : 1 < p) (r.integral_iff_reduced.mp g))

end Surfaces.Eff
