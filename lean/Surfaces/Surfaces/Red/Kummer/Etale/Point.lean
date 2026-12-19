/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.SmallSite
public import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed

/-! # Vanishing of higher étale cohomology over a separably closed field -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace Surfaces.Red.Kummer

universe u

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]

local notation "J" => smallEtaleTopology (Spec (CommRingCat.of Ω))
local notation "K" => etaleTopology.over (Spec (CommRingCat.of Ω))

local instance : HasExt.{u + 2} (Sheaf J AddCommGrpCat.{u + 1}) := HasExt.standard _
local instance : HasExt.{u + 2} (Sheaf K AddCommGrpCat.{u + 1}) := HasExt.standard _

/-- The small site of a geometric point is local. This proof also applies to
the larger coefficient universe used to compute cohomology on the big site. -/
theorem smallH_point (F : Sheaf J AddCommGrpCat.{u + 1}) (n : ℕ) :
    Subsingleton (Sheaf.H.{u + 2} F (n + 1)) := by
  have : Projective ((constantSheaf J AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift ℤ))) :=
    (constantSheafΓAdj _ _).map_projective _ inferInstance
  exact Abelian.Ext.subsingleton_of_projective _ F n

theorem bigH_point (F : Sheaf K AddCommGrpCat.{u + 1}) (n : ℕ) :
    Subsingleton (Sheaf.H.{u + 2} F (n + 1)) := by
  have := smallH_point Ω ((restrictEtale _).obj F) n
  exact (smallSiteEquiv _ F (n + 1)).injective.subsingleton

theorem finite_H2_point : Finite (H2 (Spec (CommRingCat.of Ω))) := by
  have : Subsingleton (H2 (Spec (CommRingCat.of Ω))) := bigH_point Ω (kernel (square _)) 1
  infer_instance

end Surfaces.Red.Kummer
