/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FullResolution
public import Surfaces.Eff.CurveTwist

/-! # Trivial Albanese on the resolution of the root change

Use the reverse Frobenius factor through the original regular surface
to control exceptional fibers after scalar extension. Constancy on
these fibers descends to the original base.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k K : Type u} [Field k] [Field K] {S T Y P : Scheme.{u}}
  [T.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

theorem height_factors [IsAlgClosed K] [Algebra k K] (elim : Elimination K)
    (h : ProjectiveSurface k T) [IsIntegral S] [IsIntegral Y] [IsProper (Y ↘ Spec (.of k))]
    (d : T ⟶ Y) [IsUniversalHomeomorphism d] (hd : d ≫ (Y ↘ Spec (.of k)) = T ↘ Spec (.of k))
    (μ : S ⟶ Y) [IsModification μ]
    {π : P ⟶ Spec (.of k)} (pa : ParaAbelian k π) (a : S ⟶ P)
    (ha : a ≫ π = μ ≫ Y ↘ Spec (.of k)) : Function.FactorsThrough a μ := by
  let v := Spec.algebraMap k K
  let y := Extend.fst k K Y
  let g := Extend.base k K Y
  let s := pullback.fst μ y
  let m := pullback.snd μ y
  have fc : ContractsRationally g m :=
    height_exceptional elim h d hd (Extend.square k K Y) (IsPullback.of_hasPullback μ y)
  let sq := IsPullback.of_hasPullback π v
  have comm : (s ≫ a) ≫ π = (m ≫ g) ≫ v := by
    rw [Category.assoc, ha, ← Category.assoc, show s ≫ μ = m ≫ y from pullback.condition,
      Category.assoc, show y ≫ _ = g ≫ v from (Extend.square k K Y).w, Category.assoc]
  let a' := sq.lift (s ≫ a) (m ≫ g) comm
  have fact : Function.FactorsThrough a' m :=
    fc (pullback.snd π v) (pa.baseChange sq).noRationalCurves a' (sq.lift_snd ..)
  intro x₁ x₂ eq
  have : Surjective y := MorphismProperty.of_isPullback (Extend.square k K Y).flip inferInstance
  obtain ⟨z, hz⟩ := y.surjective (μ x₁)
  obtain ⟨u, h₁, f₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := μ) (g := y) x₁ z hz.symm
  obtain ⟨w, h₂, f₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := μ) (g := y) x₂ z
    (eq.symm.trans hz.symm)
  have same : a' u = a' w := fact (f₁.trans f₂.symm)
  have e : a' ≫ pullback.fst π v = s ≫ a := sq.lift_fst ..
  rw [← show s u = x₁ from h₁, ← show s w = x₂ from h₂]
  change (s ≫ a) u = (s ≫ a) w
  rw [← e, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, same]

theorem height_albanese [IsAlgClosed K] [Algebra k K] (elim : Elimination K)
    (h : ProjectiveSurface k T) [IsIntegral Y] [IsNormalScheme Y] [IsProper (Y ↘ Spec (.of k))]
    (d : T ⟶ Y) [IsUniversalHomeomorphism d] (hd : d ≫ (Y ↘ Spec (.of k)) = T ↘ Spec (.of k))
    (A : Desingularization (Y ↘ Spec (.of k))) (tr : TrivialAlbanese k Y) :
    TrivialAlbanese k A.Y := by
  have := A.regular.integral
  apply trivialAlbanese_of_constant A.regular.constants
  intro P π pa a ha
  have hc := height_factors elim h d hd A.σ pa a (ha.trans A.comm.symm)
  obtain ⟨b, hb, -⟩ := Modification.descend A.σ a hc
  have := Modification.contraction A.σ
  have over : b ≫ π = Y ↘ Spec (.of k) := by
    apply (cancel_epi A.σ).mp
    rw [← Category.assoc, hb, ha, A.comm]
  rw [← hb, range_comp_subsingleton]
  exact tr.constant pa over

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] {h : RegularSurface k X}
  {ω : InvertibleSheaf X} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem ResolvedChange.albanese (m : ResolvedChange h p ω)
    (fin : (frobenius k p).Finite) (elim : Elimination (AlgebraicClosure m.b.F))
    (tr : TrivialAlbanese k X) : TrivialAlbanese m.b.F m.A.Y := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  obtain ⟨d, eq, -, home, -⟩ := root_factor m.b.f
    (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p)) m.b.generic
  have : IsProper d := by
    have : IsFinite (frobeniusBase k p) := (IsFinite.SpecMap_iff _).mpr fin
    have : IsProper (d ≫ m.b.f ≫ X ↘ Spec (.of k)) := by
      rw [← Category.assoc, eq, Scheme.frobenius_naturality, ← Root.frobenius_spec]
      · infer_instance
      exact characteristic k p
    exact IsProper.of_comp d (m.b.f ≫ X ↘ Spec (.of k))
  let _ : X.Over (Spec (.of m.b.F)) := ⟨d ≫ m.b.Y ↘ Spec (.of m.b.F)⟩
  have proj : ProjectiveSurface m.b.F X :=
    ⟨h.integral, h.dimension, h.regular,
      inferInstanceAs (IsProper (d ≫ m.b.Y ↘ Spec (.of m.b.F))), h.ample⟩
  exact height_albanese elim proj d rfl m.A ((m.b.trivial_iff h).mpr tr)


/-- The positive-genus part of the classical Abel map to Picard degree one. -/
@[expose] def CurveAbel (k : Type u) [Field k] : Prop :=
  ∀ {B : Scheme.{u}} [B.Over (Spec (.of k))] [B.IsCurveOver k],
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections k B) →
      0 < Scheme.genus k B → Smooth (B ↘ Spec (.of k)) →
      ∃ (P : Scheme.{u}) (π : P ⟶ Spec (.of k)) (a : B ⟶ P),
        ParaAbelian k π ∧ a ≫ π = B ↘ Spec (.of k) ∧ ¬ (Set.range a).Subsingleton

omit [Fact p.Prime] [CharP k p] in
theorem NegativeRuling.nonsmooth {D : SchemeWeilDivisor X} (r : NegativeRuling k X D)
    (h : RegularSurface k X) (abel : CurveAbel k) (tr : TrivialAlbanese k X)
    (pos : 0 < Scheme.genus k r.B) : ¬ Smooth (r.B ↘ Spec (.of k)) := by
  intro sm
  obtain ⟨P, π, a, pa, ha, nc⟩ := abel (r.base_constants h) pos sm
  apply nc
  rw [← range_comp_subsingleton r.g]
  exact tr.constant pa (by rw [Category.assoc, ha]; exact r.base)

theorem NegativeRuling.pole {D : SchemeWeilDivisor X} (r : NegativeRuling k X D)
    (h : RegularSurface k X) (th : h.SerreTheory D)
    (abel : CurveAbel k) (test : RootNormality k p) (tr : TrivialAlbanese k X)
    {L : LineBundleClass X} (num : NumTrivial k X L) (ne : L ≠ 1) :
    ∃ b : r.B, Nonempty (PoleRelation k p b) := by
  exact pole_relation test (r.base_constants h) (r.nonsmooth h abel tr (r.positive_genus th num ne))

end Surfaces.Eff
