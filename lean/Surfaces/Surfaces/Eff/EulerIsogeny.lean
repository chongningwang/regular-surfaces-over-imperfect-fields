/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.EulerTensor
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # Euler characteristics under a finite flat endomorphism

The direct image of the structure sheaf is a positive-rank bundle.
Use the projection formula and compare any bundle with a free one
at the generic point. This avoids invoking Riemann–Roch for bundles.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory
open scoped ZeroObject

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]

theorem affine_euler [Y.Over (Spec (.of k))] (f : Y ⟶ X) [IsAffineHom f]
    [f.IsOver (Spec (.of k))] (M : Y.Modules) [M.IsQuasicoherent] :
    eulerCharBelow k X ((pushforward f).obj M) 2 = eulerCharBelow k Y M 2 := by
  rw [eulerCharBelow_two, eulerCharBelow_two,
    (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M 0).finrank_eq,
    (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M 1).finrank_eq]

omit [X.Over (Spec (.of k))] in
theorem generic_free [Nonempty X] (M : X.Modules) (fr : isFiniteLocallyFree X M) :
    ∃ (U : X.Opens) (_ : Nonempty U) (I : Type u) (_ : Fintype I),
      Nonempty (M.restrict U.ι ≅ Scheme.Modules.restrict (SheafOfModules.free I) U.ι) := by
  let E : FiniteLocallyFreeSheaf X := ⟨M, fr⟩
  obtain ⟨U, hx, σ, iso, fin⟩ := E.exists_generatingSections (Classical.arbitrary X)
  exact ⟨U, ⟨_, hx⟩, σ.I, Fintype.ofFinite _, ⟨restrictIsoFreeOfOverIsoFree M U
    (asIso σ.π).symm ≪≫ (restrictFreeIso U.ι σ.I).symm⟩⟩

variable (v : X ⟶ X) [IsFinite v] [Flat v] [LocallyOfFinitePresentation v]

theorem direct_rank [IsIntegral X] :
    ∃ (r : ℕ) (_ : 0 < r) (V : FiniteLocallyFreeSheaf.FixedRank X r),
      V.obj.obj = (pushforward v).obj (unit X) := by
  let V : FiniteLocallyFreeSheaf X := ⟨_, isFiniteLocallyFree_pushforward_unit v⟩
  let r := V.rank (genericPoint X)
  have const : ∀ x : X, V.rank x = r := fun x ↦ V.rank.apply_eq_of_preconnectedSpace _ _
  refine ⟨r, Nat.pos_of_ne_zero ?_, ⟨V, (V.isConstantRank_iff r).mpr const⟩, rfl⟩
  intro hz
  have z : Limits.IsZero ((pushforward v).obj (unit X)) :=
    V.isZero_obj_iff_forall_rank_eq_zero.mpr fun x ↦ (const x).trans hz
  have f := congrArg (fun a ↦ Hom.app a ⊤) (z.eq_of_src (𝟙 _) 0)
  rw [Hom.id_app, Hom.zero_app] at f
  exact (one_ne_zero (α := Γ(X, ⊤))) (ConcreteCategory.congr_hom f (1 : Γ(X, ⊤)))

variable [v.IsOver (Spec (.of k))]

omit [Flat v] [LocallyOfFinitePresentation v] in
theorem projection_euler (M : X.Modules) (fr : isFiniteLocallyFree X M) :
    eulerCharBelow k X ((pushforward v).obj (unit X) ⊗ M) 2 =
      eulerCharBelow k X ((Scheme.Modules.pullback v).obj M) 2 := by
  let E : FiniteLocallyFreeSheaf X := ⟨M, fr⟩
  let e : (pushforward v).obj (unit X) ⊗ M ≅
      (pushforward v).obj ((Scheme.Modules.pullback v).obj M) :=
    (β_ _ _) ≪≫ FiniteLocallyFreeSheaf.tensorPushforwardUnitIso v E ≪≫
      (pushforward v).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj v E))
  have ⟨_, _⟩ := fr
  rw [eulerCharBelow_congr k e, affine_euler k v]

variable [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- If χ(𝒪) vanishes, any bundle whose pullback has χ = 0 already has χ = 0. -/
theorem euler_isogeny (base : eulerCharBelow k X (unit X) 2 = 0)
    (M : X.Modules) (fr : isFiniteLocallyFree X M)
    (zero : eulerCharBelow k X ((Scheme.Modules.pullback v).obj M) 2 = 0) :
    eulerCharBelow k X M 2 = 0 := by
  obtain ⟨r, pos, V, eq⟩ := direct_rank v
  obtain ⟨U, ne, I, fin, ⟨e⟩⟩ := generic_free M fr
  let F : X.Modules := SheafOfModules.free I
  have hf : isFiniteLocallyFree X F := by
    rw [show F = _ from (FiniteLocallyFreeSheaf.free_obj X I).symm]
    exact (FiniteLocallyFreeSheaf.free X I).property
  have ⟨_, _⟩ := fr
  have d : EulerTensor.diff k V M = EulerTensor.diff k V F :=
    EulerTensor.congr_open k V e
  have fb : eulerCharBelow k X F 2 = 0 := by
    exact (eulerCharBelow_free X k I 2).trans (by rw [show eulerCharBelow k X
      (SheafOfModules.unit X.ringCatSheaf) 2 = 0 from base, mul_zero])
  have fe : (Scheme.Modules.pullback v).obj F ≅ F :=
    SheafOfModules.pullbackObjFreeIso v.toRingCatSheafHom I
  unfold EulerTensor.diff at d
  rw [eq, projection_euler k v M fr, projection_euler k v F hf, zero,
    eulerCharBelow_congr k fe, fb, mul_zero, sub_zero, sub_eq_zero] at d
  exact (mul_eq_zero.mp d.symm).resolve_left (by omega)

end Surfaces.Eff
