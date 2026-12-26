/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RelativeSerre
public import Surfaces.Eff.LargeCharacteristic
public import Surfaces.Eff.SteinProof

/-! # Surface geometry inputs after proving excision -/

public section

namespace Surfaces.Eff

universe u

variable (k : Type u) [Field k]

/-- Excision is supplied by the resolution argument over the same field. -/
theorem resolutionTheory_iff :
    ResolutionTheory k ↔ SurfaceResolution k ∧ CanonicalExists k :=
  ⟨fun h ↦ ⟨h.resolve, h.canonical⟩, fun h ↦ ⟨h.1, h.2, resolutionExcision k⟩⟩

/-- Four inputs suffice to construct the surface geometry package. -/
theorem surfaceGeometry_iff :
    SurfaceGeometry k ↔ SurfaceResolution k ∧ CanonicalExists k ∧
      SteinFactorization k ∧ BoundedBlowdowns k :=
  ⟨fun h ↦ ⟨h.resolve, h.canonical, h.factorization, h.bounded⟩,
    fun ⟨r, c, s, n⟩ ↦ ⟨(resolutionTheory_iff k).mpr ⟨r, c⟩, s, n⟩⟩

/-- Excision and Stein factorization are both theorems over the given field. -/
theorem surfaceGeometry_iff_three :
    SurfaceGeometry k ↔ SurfaceResolution k ∧ CanonicalExists k ∧ BoundedBlowdowns k :=
  ⟨fun h ↦ ⟨h.resolve, h.canonical, h.bounded⟩,
    fun ⟨r, c, n⟩ ↦ (surfaceGeometry_iff k).mpr ⟨r, c, steinFactorization k, n⟩⟩

end Surfaces.Eff
