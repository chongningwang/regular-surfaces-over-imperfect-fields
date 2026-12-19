/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Units
import all TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

/-! # Units torsors on base changes -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red.Kummer

universe u


open CategoryTheory.Sheaf

variable {S T : Scheme.{u}} (P : Torsor (scalars S)) (f : T ⟶ S)

/-- Restriction to the big site over a test scheme. -/
def restrictTorsor : Torsor (scalars T) where
  sheaf := ((Over.map f).sheafPushforwardContinuous (Type u)
    (etaleTopology.over T) (etaleTopology.over S)).obj P.sheaf
  mulAction U := P.mulAction ((Over.map f).op.obj U)
  map_smul _ _ g a x := P.map_smul ((Over.map f).op.map g) a x
  bijective U := P.bijective ((Over.map f).op.obj U)
  coversTop U := by
    have h := P.coversTop ((Over.map f).obj U)
    rw [GrothendieckTopology.mem_over_iff, ← Sieve.overEquiv_functorPullback_map] at h
    apply (etaleTopology.over T).superset_covering _
      ((etaleTopology.mem_over_iff _).mpr h)
    rintro V g ⟨⟨W, ⟨x⟩⟩, ⟨k⟩⟩
    exact ⟨⟨V, ⟨P.sheaf.obj.map k.op x⟩⟩, ⟨𝟙 _⟩⟩

theorem restrict_sections (U : Over T) :
    Nonempty ((restrictTorsor P f).sheaf.obj.obj (op U)) ↔
      Nonempty (P.sheaf.obj.obj (op (Over.mk (U.hom ≫ f)))) := Iff.rfl

end Surfaces.Red.Kummer
