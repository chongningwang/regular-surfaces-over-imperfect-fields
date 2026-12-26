/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TraceExcision

/-! # A fiber product criterion for degree-two excision -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules Surfaces.Red

namespace Surfaces.Eff.ProperExcision

universe u

variable {X Y : Scheme.{u}}

/-- The ambient fiber product of coherent modules is coherent. -/
theorem coherent_pullback [IsNoetherian Y] {L M P : Y.Modules}
    [L.IsFinitePresentation] [M.IsFinitePresentation] [P.IsFinitePresentation]
    (a : L ⟶ P) (b : M ⟶ P) : (Limits.pullback a b).IsFinitePresentation := by
  let g := biprod.desc a (-b)
  let e : Limits.pullback a b ≅ kernel g :=
    (Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct a b).conePointUniqueUpToIso
      (limit.isLimit (parallelPair g 0))
  exact (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso e.symm
    (inferInstanceAs (kernel g).IsFinitePresentation)

private theorem map_comp {L M P : Y.Modules} (a : L ⟶ M) (b : M ⟶ P) (x : Cohomology L 2) :
    cohomologyMap (a ≫ b) 2 x = cohomologyMap b 2 (cohomologyMap a 2 x) := by
  simp only [← coe_cohomologyMapLinear, cohomologyMapLinear_comp, LinearMap.comp_apply]

/-- The comparison in degree two is pullback followed by the counit. -/
@[expose] def EdgeInjective (f : X ⟶ Y) (B : X.Modules) : Prop :=
  Function.Injective (fun x ↦
    cohomologyMap ((pullbackPushforwardAdjunction f).counit.app B) 2
      (f.cohomologyPullback ((pushforward f).obj B) 2 x))

theorem edge_zero (f : X ⟶ Y) {B : X.Modules} (inj : EdgeInjective f B)
    {N : Y.Modules} (b : N ⟶ (pushforward f).obj B) (x : Cohomology N 2)
    (h : f.cohomologyPullback N 2 x = 0) : cohomologyMap b 2 x = 0 := by
  apply inj
  simp only [f.cohomologyPullback_cohomologyMap, h, map_zero]

/-- Pull back the direct image of the auxiliary sheaf along the unit. -/
theorem square [IsNoetherian Y] (f : X ⟶ Y) (M : Y.Modules) [M.IsFinitePresentation]
    {B : X.Modules} (e : B ⟶ (Scheme.Modules.pullback f).obj M)
    [((pushforward f).obj B).IsFinitePresentation]
    [((pushforward f).obj ((Scheme.Modules.pullback f).obj M)).IsFinitePresentation]
    (iso : IsIso ((restrictFunctor f.isoLocus.ι).map ((pushforward f).map e)))
    (inj : EdgeInjective f B)
    (unit : Function.Injective
      (cohomologyMap ((pullbackPushforwardAdjunction f).unit.app M) 2)) :
    ∃ (N : Y.Modules) (_ : N.IsFinitePresentation) (a : N ⟶ M),
      IsIso ((restrictFunctor f.isoLocus.ι).map a) ∧
      ∀ x, f.cohomologyPullback N 2 x = 0 → cohomologyMap a 2 x = 0 := by
  let u : M ⟶ (pushforward f).obj ((Scheme.Modules.pullback f).obj M) :=
    (pullbackPushforwardAdjunction f).unit.app M
  let v := (pushforward f).map e
  let a := Limits.pullback.fst u v
  let b := Limits.pullback.snd u v
  have sq : IsPullback a b u v := IsPullback.of_hasPullback _ _
  refine ⟨_, coherent_pullback u v, a, ?_, fun x hx ↦ ?_⟩
  · exact (sq.map (restrictFunctor f.isoLocus.ι)).isIso_fst_of_isIso iso
  apply unit
  change cohomologyMap u 2 (cohomologyMap a 2 x) = cohomologyMap u 2 0
  rw [← map_comp, sq.w, map_comp, edge_zero f inj b x hx, map_zero, map_zero]

end Surfaces.Eff.ProperExcision
