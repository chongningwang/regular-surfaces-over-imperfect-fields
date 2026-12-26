/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.EdgeVanishing
public import Surfaces.Eff.ExcisionSquare
public import Surfaces.Eff.CohomologyWeight
import all Surfaces.Eff.DirectImageEdge

/-! # Nonvanishing of top pullback for a split unit -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

theorem top_nonzero {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [Nonempty X.left] {L : InvertibleSheaf X.left} (h : TopLine 2 X L) :
    ∃ z : Cohomology L.obj 2, z ≠ 0 := by
  let _ : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  obtain ⟨tr, ht⟩ := h.2.2
  by_contra! he
  have eq : globalSectionsSmul L.obj 0 = globalSectionsSmul L.obj 1 := by
    apply (ht L.obj inferInstance).injective
    ext x
    rw [he x]
    simp only [map_zero]
  exact zero_ne_one (globalSectionsSmul_injective _ eq)

theorem pullback_ne_of_split {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]
    (N : X.Modules) [N.IsQuasicoherent]
    (r : (pushforward f).obj ((pullback f).obj N) ⟶ N)
    (split : (pullbackPushforwardAdjunction f).unit.app N ≫ r = 𝟙 N)
    {z : Cohomology N 2} (hz : z ≠ 0) : f.cohomologyPullback N 2 z ≠ 0 := by
  intro eq
  have inj : ProperExcision.EdgeInjective f ((pullback f).obj N) :=
    ProperExcision.edge_of_vanishing f ((pullback f).obj N) (fun _ h ↦
      subsingleton_cohomologyOn_succ_of_isAffineOpen _ (h.preimage f) 0)
  have he := ProperExcision.edge_zero f inj ((pullbackPushforwardAdjunction f).unit.app N)
    z eq
  apply hz
  have hh := congrArg (cohomologyMapLinear r 2) he
  rw [← coe_cohomologyMapLinear, ← LinearMap.comp_apply, ← cohomologyMapLinear_comp,
    split] at hh
  erw [cohomologyMapLinear_id N, LinearMap.id_apply, map_zero] at hh
  exact hh

end Surfaces.Eff
