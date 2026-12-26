/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AntiNefRuling
public import Surfaces.Eff.CanonicalExists
public import Surfaces.Eff.Separable
public import Surfaces.Eff.HeightResolution
import all Surfaces.Red.Statements

/-! # Red 1.2 from resolution

The corrected canonical class is anti-nef on the resolution. Only after
finding an exceptional horizontal component do we need numerical triviality.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

section

variable {k : Type u} [Field k] {S Y : Scheme.{u}} [S.Over (Spec (.of k))]
  (h : RegularSurface k S) {μ : S ⟶ Y} [IsModification μ] [IsNoetherian Y]
  {K E : SchemeWeilDivisor S} {p : ℕ} (amp : ∃ a : LineBundleClass Y, a.IsAmple)

variable [IsIntegral Y] [IsNormalScheme Y] [IsIntegral S] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] {R : SchemeWeilDivisor Y}

include amp in
theorem move_antiNef
    (eff : ∀ i, 0 ≤ E i) (strictEff : ∀ i, 0 ≤ (strict μ R) i)
    (low : ∀ j : CodimensionOnePoint S, IsClosed {μ (j : S)} → 0 ≤ row h j K)
    (rows : ∀ i, row h i (K + ((p - 1) • strict μ R + E)) ≤ 0)
    (move : MovingBoundary R) :
    ∃ P : SchemeWeilDivisor S, h.line P = 1 ∧ (∃ i, P i < 0) ∧
      (p - 1) • P⁻ ≤ (p - 1) • strict μ R + E := by
  have := h.proper
  have := h.regularScheme
  have := isNoetherian_of_finiteType (S ↘ Spec (.of k))
  obtain ⟨Q, line, ⟨j, neg⟩, pos⟩ := move.principal
  obtain ⟨U, miss, rep⟩ := exceptional_part μ h Q
  let P := strict μ Q.toWeilDivisor + U
  have coeff (a) : P (strictPrime μ a) = Q.toWeilDivisor a := by
    rw [show P = strict μ Q.toWeilDivisor + U from rfl, Finsupp.add_apply, strict_coeff, miss,
      add_zero]
  rw [line, pullback_one] at rep
  refine ⟨P, rep, ⟨strictPrime μ j, by rw [coeff]; exact neg⟩, negative_le ?_ ?_⟩
  · intro i
    rw [Finsupp.add_apply]
    exact add_nonneg (scaled_effective strictEff _ i) (eff i)
  apply effective_of_exceptional_rows h (μ := μ) amp
  · intro i hi
    obtain ⟨a, rfl⟩ : i ∈ Set.range (strictPrime μ) := by_contra (fun out ↦
      hi (closed_of_not_strict μ (Y ↘ Spec (.of k)) h.dimension i out))
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      strict_coeff, coeff, nsmul_eq_mul, nsmul_eq_mul, add_right_comm, ← mul_add]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos a)) (eff _)
  intro i hi
  have flat := (numTrivial_rows h).mp
    (show NumTrivial k S (h.line P) by rw [show h.line P = 1 from rep]; exact numTrivial_one) i
  have hk := low i hi
  have eq := rows i
  rw [map_add] at eq
  rw [map_add, map_nsmul, flat, smul_zero]
  omega

end

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ} [CharP k p]

/-- Only the normal height-one cover in the finite obstruction needs a resolution. -/
theorem antiNef_integral_sep_of_height [IsSepClosed k] [Fact p.Prime] (hp : 7 ≤ p)
    (h : RegularSurface k X)
    (resolve : ∀ b : HeightCover k X p, Nonempty (Desingularization (b.Y ↘ Spec (.of b.F))))
    (can : IsCanonical k X ω) (nef : NumNonpos k X (mk ω)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  apply h.integral_iff_reduced.mpr
  by_contra bad
  have := h.integral
  have := h.proper
  obtain ⟨U, field, alg, fin, base, no⟩ :=
    Canonical.finite_obstruction (Fact.out (p := p.Prime)).one_lt bad
  have w : Witness h p U := ⟨fin, base, fun yes ↦ (bad yes).elim, fun _ ↦ no⟩
  obtain ⟨b, D, formula⟩ := w.cover can
  have := b.characteristic
  have : IsProper (b.Y ↘ Spec (.of b.F)) := b.proper
  have amp := b.ample h
  have res : WeilRestriction b.F :=
    OpenDuality.weil (ProperExcision.openDuality (resolutionExcision b.F))
  have th : SurfaceTheory b.F :=
    ⟨CanonicalExistence.canonicalExists b.F, WeilRestriction.cartier res,
      steinCurve b.F, boundedBlowdowns b.F⟩
  obtain ⟨B⟩ := resolve b
  obtain ⟨A, -, -, min⟩ := B.exists_minimal
  obtain ⟨Ω, dual⟩ := th.dual A.regular
  have := A.regular.integral
  have := A.regular.proper
  obtain ⟨K, E, rep, exc, eff, eq⟩ := formula.boundary.lift A res amp min dual
  let C := strict A.σ D
  let Δ := (p - 1) • C + E
  let Z : Model b.F := ⟨A.Y, inferInstance, A.regular, K, A.regular.serreTheory dual rep⟩
  have anti : NumNonpos b.F A.Y (A.regular.line (K + Δ)) := by
    rw [show A.regular.line (K + Δ) = _ from eq]
    exact (nef.pull b.f b.v b.comm).pull A.σ (𝟙 _) (by rw [Category.comp_id]; exact A.comm)
  have rows := (numNonpos_rows A.regular).mp anti
  have low := minimal_rows amp min dual rep
  have sc := strict_part A formula.boundary.1
  have ne : C ≠ 0 := fun z ↦ formula.boundary.2.1 (strict_injective A.σ (z.trans (map_zero _).symm))
  have pos (i) : 0 ≤ Δ i := by
    unfold Δ
    rw [Finsupp.add_apply]
    exact add_nonneg (scaled_effective sc.effective _ i) (eff i)
  obtain ⟨P, line, ⟨i, neg⟩, le⟩ := move_antiNef A.regular amp eff sc.effective low rows
    (formula.moving bad)
  obtain ⟨H, t⟩ := test_of_antiNef pos (scaled_nonzero sc.effective ne eff
    (show 0 < p - 1 by omega)) rows
  rcases surface_program th (A := Z) ⟨Ω, dual, rep⟩ t with ruled | ⟨W, run, pt⟩
  · obtain ⟨r⟩ := ruled
    have deg := r.degree_bound Z.serre rows
    have vert := vertical_small (D := Δ) r.g (Finsupp.le_def.mp (negPart_nonneg P)) le (by omega)
    obtain ⟨F, f, sub, cl⟩ := whole_fiber r Z.serre line neg vert
    have bound := (nsmul_le_nsmul_right sub (p - 1)).trans le
    have cv := vertical_small r.g sc.effective
      (show (p - 1) • C ≤ Δ from le_add_of_nonneg_right (Finsupp.le_def.mpr eff)) (by omega)
    have num : NumTrivial b.F A.Y (A.regular.line (K + Δ)) := by
      apply trivial_of_antiNef r Z.serre f (by omega) bound rows
      intro j hor coeff
      have z := coeff_zero_of_vertical sc.effective cv hor
      change 0 < ((p - 1) • C + E) j at coeff
      rw [Finsupp.add_apply, Finsupp.smul_apply, z, smul_zero, zero_add] at coeff
      have closed := exc j (Finsupp.mem_support_iff.mpr coeff.ne')
      exact (Exceptional.contracted (σ := A.σ) ⟨j, closed⟩).zero eq
    have cycle : CanonicalCycle A.regular A.σ p K C E (pullback A.σ (pullback b.f (mk ω))) :=
      ⟨Z.serre, low, sc, ne, exc, eff, eq, eq ▸ num⟩
    let m : ResolvedChange h p ω := ⟨b, D, formula, A, min, Ω, dual, K, rep, E, cycle⟩
    exact m.exclude_ruling bad hp r
  have a : MovingAntiNef Z p := by
    refine ⟨P⁻, Δ, Finsupp.le_def.mp (negPart_nonneg P), ?_,
      principal_negative_nef A.regular line, le, rows⟩
    intro z
    have a := DFunLike.congr_fun z i
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply] at a
    omega
  exact (a.transport run.reaches).excludes (by omega) pt.2.1

theorem antiNef_integral_sep [IsSepClosed k] [Fact p.Prime] (hp : 7 ≤ p)
    (geom : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], SurfaceGeometry F)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (nef : NumNonpos k X (mk ω)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  apply antiNef_integral_sep_of_height hp h _ can nef
  intro b
  have := b.characteristic
  have := b.separably_closed
  exact (geom b.F).resolve (b.dimension h) (b.ample h) b.constants

/-- Red 1.2 from resolution for finite height-one covers over separably closed fields. -/
theorem regularCase_of_heightOne (resolve : HeightOneResolution.{u} p) : RegularCase k X p := by
  intro hp h ω can nef
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right (by omega)⟩
  let K := SeparableClosure k
  let _ := Extend.over k K X
  have := h.proper
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : IsProper (Extend k K X ↘ Spec (.of K)) := Extend.proper K h
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have r := Extend.separable K h
  have n := ((numNonpos_mk ω).mpr nef).pull (Extend.fst k K X)
    (Spec.algebraMap k K) (Extend.square k K X).w
  rw [pullback_mk] at n
  have g := antiNef_integral_sep_of_height hp r (resolve K r) (canonicalBaseChange k K h ω can) n
  exact h.integral_iff_reduced.mpr
    (reduced_of_extension K (by omega : 1 < p) (r.integral_iff_reduced.mp g))

/-- It suffices to resolve covers of generic degree p, at every stage of the tower. -/
theorem regularCase_of_degreeP (resolve : DegreePResolution.{u} p) : RegularCase k X p := by
  intro hp
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right (by omega)⟩
  exact regularCase_of_heightOne resolve.heightOne hp

/-- Red 1.2 with only resolution and termination over separably closed fields.
The same moving-boundary argument covers both numerical cases. -/
theorem regularCase_of_resolution_bounded
    (resolve : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], SurfaceResolution F)
    (bounded : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], BoundedBlowdowns F) :
    RegularCase k X p := by
  apply regularCase_of_heightOne
  intro F _ _ _ Y _ r b
  have := b.characteristic
  have := b.separably_closed
  have g := (CanonicalExistence.geometry_iff_resolution_bounded b.F).mpr
    ⟨resolve b.F, bounded b.F⟩
  exact g.resolve (b.dimension r) (b.ample r) b.constants

/-- Red 1.2 assuming only resolution over separably closed fields of characteristic p. -/
theorem regularCase_of_resolution
    (resolve : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], SurfaceResolution F) :
    RegularCase k X p :=
  regularCase_of_resolution_bounded resolve (fun F _ _ _ ↦ boundedBlowdowns F)

end Surfaces.Eff
