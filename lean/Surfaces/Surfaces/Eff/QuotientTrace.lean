/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitRank
public import Surfaces.Eff.SplitTrace

/-! # Descent of a trivial dualizing line through split finite flat maps -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

open Surfaces.Red Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.QuotientTrace

universe u


open FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}} {f : Y ⟶ X} [IsFinite f] [Flat f]
  [LocallyOfFinitePresentation f] [IsIntegral X]

theorem Split.positive (s : Split f) (x : X) :
    0 < FiniteLocallyFreeSheaf.rank (⟨algebraSheaf f, isFiniteLocallyFree_pushforward_unit f⟩ :
      FiniteLocallyFreeSheaf X) x := by
  let A : FiniteLocallyFreeSheaf X := ⟨_, isFiniteLocallyFree_pushforward_unit f⟩
  apply Nat.pos_of_ne_zero
  intro hz
  have z : CategoryTheory.Limits.IsZero (algebraSheaf f) :=
    A.isZero_obj_iff_forall_rank_eq_zero.mpr fun y ↦
      (A.rank.apply_eq_of_preconnectedSpace y x).trans hz
  have e : s.map = 0 := z.eq_of_src _ _
  have w := s.one ⊤
  rw [e, Hom.zero_app] at w
  exact zero_ne_one (α := Γ(X, ⊤)) w

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [f.IsOver (Spec (.of k))] [IsNoetherian X] [X.IsSeparated] [QuasiSeparatedSpace Y]

/-- The finite dual of the descended bundle is the upstairs structure sheaf.
Pushing this isomorphism forward forces the bundle to have rank one. -/
theorem Split.line (s : Split f) {n : ℕ} (can : DualizingAt k Y n (𝟙_ Y.Modules)) :
    ∃ L : InvertibleSheaf X, DualizingAt k X n L.obj := by
  have hK : isFiniteLocallyFree Y (𝟙_ Y.Modules) :=
    (𝟙_ (FiniteLocallyFreeSheaf Y)).property
  obtain ⟨W, hW⟩ := s.descend hK can
  obtain ⟨r, hr⟩ := can
  obtain ⟨t, ht⟩ := hW
  let D := FiniteDuality.affineCover X
  let A : FiniteLocallyFreeSheaf X := ⟨_, isFiniteLocallyFree_pushforward_unit f⟩
  let e := canonicalIso f D (tr := t) (r := r) ht hr
  let c : A.obj ≅ (ihom A.obj).obj W.obj :=
    (Scheme.Modules.pushforward f).mapIso e ≪≫ pushforwardIso f D W.obj
  exact ⟨⟨W.obj, line_of_comparison A W c s.positive⟩, t, ht⟩

end Surfaces.Eff.QuotientTrace
