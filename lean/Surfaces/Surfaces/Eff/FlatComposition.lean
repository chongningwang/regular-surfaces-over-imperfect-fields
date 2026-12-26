/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitTopClass
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! # Composition of flat pullbacks on cohomology by dimension shifting -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X Y U : Scheme.{u}}

/-- Efface positive cohomology by embedding in a quasi-coherent sheaf. -/
def EffaceQC (X : Scheme.{u}) : Prop :=
  ∀ (M : X.Modules) [M.IsQuasicoherent] (n : ℕ),
    ∃ (N : X.Modules) (f : M ⟶ N), Mono f ∧ N.IsQuasicoherent ∧
      Subsingleton (Cohomology N (n + 1))

theorem pullback_twice (eff : EffaceQC X) (a : U ⟶ Y) (q : Y ⟶ X) [Flat q] [Flat a]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (x : Cohomology M n) :
    cohomologyMap ((pullbackComp a q).inv.app M) n ((a ≫ q).cohomologyPullback M n x) =
      a.cohomologyPullback _ n (q.cohomologyPullback M n x) := by
  induction n generalizing M with
  | zero =>
    apply (cohomologyZeroEquiv _).injective
    erw [cohomologyZeroEquiv_cohomologyMap, Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback,
      Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback,
      Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback]
    exact q.pullbackSections_comp M ⊤ a _
  | succ n ih =>
    obtain ⟨N, f, hf, hN, van⟩ := eff M n
    let S := ShortComplex.cokernelSequence f
    have hs : S.ShortExact := .mk' (ShortComplex.cokernelSequence_exact _) hf inferInstance
    have : S.X₁.IsQuasicoherent := inferInstanceAs M.IsQuasicoherent
    have : S.X₂.IsQuasicoherent := hN
    have : S.X₃.IsQuasicoherent := inferInstanceAs (Limits.cokernel f).IsQuasicoherent
    have hq := q.shortExact_map_pullback_of_flat S hs
    have : (S.map (pullback q)).X₁.IsQuasicoherent :=
      inferInstanceAs ((pullback q).obj M).IsQuasicoherent
    have : (S.map (pullback q)).X₂.IsQuasicoherent :=
      inferInstanceAs ((pullback q).obj N).IsQuasicoherent
    have ha := a.shortExact_map_pullback_of_flat (S.map (pullback q)) hq
    have hc := (a ≫ q).shortExact_map_pullback_of_flat S hs
    obtain ⟨z, rfl⟩ := cohomologyδ_surjective hs n _ rfl van x
    have nat := cohomologyδ_naturality hc ha (S.mapNatTrans (pullbackComp a q).inv)
      n _ rfl ((a ≫ q).cohomologyPullback S.X₃ n z)
    erw [(a ≫ q).cohomologyPullback_cohomologyδ hs hc, q.cohomologyPullback_cohomologyδ hs hq,
      a.cohomologyPullback_cohomologyδ hq ha, ← ih S.X₃ z]
    exact nat

theorem LineFrame.testClass_pull (eff : EffaceQC X) (a : U ⟶ Y) (q : Y ⟶ X)
    [Flat q] [Flat a] {w : U ⟶ X} (h : a ≫ q = w)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (x : Cohomology M n) :
    testClass a h (q.cohomologyPullback M n x) = w.cohomologyPullback M n x := by
  subst w
  simp only [testClass, eqToHom_refl, Category.comp_id]
  rw [← pullback_twice eff, ← coe_cohomologyMapLinear, ← LinearMap.comp_apply,
    ← cohomologyMapLinear_comp, Iso.inv_hom_id_app]
  erw [cohomologyMapLinear_id]
  rfl

end Surfaces.Eff
