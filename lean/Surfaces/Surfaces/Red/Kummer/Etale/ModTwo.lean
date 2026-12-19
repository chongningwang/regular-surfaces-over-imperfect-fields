/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.Constant
public import Surfaces.Red.Kummer.Etale.Point
public import Mathlib.Algebra.Module.ZMod

/-! # The Kummer obstruction with constant coefficients on the small étale site -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace Surfaces.Red.Kummer

universe u

variable (S : Scheme.{u})

local notation "J" => smallEtaleTopology S
local notation "K" => etaleTopology.over S

local instance : HasExt.{u + 2} (Sheaf J AddCommGrpCat.{u + 1}) := HasExt.standard _
local instance : HasExt.{u + 2} (Sheaf K AddCommGrpCat.{u + 1}) := HasExt.standard _

/-- Small étale cohomology with constant coefficients ℤ/2. -/
abbrev modTwoH (n : ℕ) := Sheaf.H.{u + 2}
  ((constantSheaf J AddCommGrpCat.{u + 1}).obj ModTwo.{u}) n

/-- Compare the big étale cohomology of μ₂ to small étale cohomology with
constant coefficients. -/
def modTwoEquiv (h : IsUnit (2 : Γ(S, ⊤))) (n : ℕ) :
    Sheaf.H.{u + 2} (kernel (square S)) n ≃+ modTwoH S n :=
  (smallSiteEquiv S (kernel (square S)) n).trans
    ((Sheaf.functorH.{u + 2, u + 1} J n).mapIso (rootsIso S h)).addCommGroupIsoToAddEquiv

theorem finite_H2_iff (h : IsUnit (2 : Γ(S, ⊤))) :
    Finite (H2 S) ↔ Finite (modTwoH S 2) :=
  (modTwoEquiv S h 2).toEquiv.finite_iff

private theorem double_kernel {C : Type*} [Category* C] [Abelian C]
    (F : C ⥤ AddCommGrpCat.{u}) [F.Additive] (Y : C)
    (x : F.obj (kernel (𝟙 Y + 𝟙 Y))) : x + x = 0 := by
  let f := 𝟙 Y + 𝟙 Y
  let X := kernel f
  have eq : 𝟙 X + 𝟙 X = 0 := by
    apply (cancel_mono (kernel.ι f)).mp
    rw [Preadditive.add_comp, Category.id_comp, zero_comp]
    have e := kernel.condition f
    change kernel.ι f ≫ (𝟙 Y + 𝟙 Y) = 0 at e
    rw [Preadditive.comp_add, Category.comp_id] at e
    exact e
  have e := congrArg F.map eq
  rw [F.map_add, F.map_id, F.map_zero] at e
  exact ConcreteCategory.congr_hom e x

/-- The cohomology of the square roots of unity is killed by two in all characteristics. -/
theorem H2_double (x : H2 S) : x + x = 0 :=
  double_kernel (Sheaf.functorH.{u + 2, u + 1} K 2) (units S) x

/-- The vector space structure induced by the exponent of the coefficient sheaf. -/
abbrev H2Module : Module (ZMod 2) (H2 S) :=
  AddCommGroup.zmodModule (fun x ↦ (two_nsmul x).trans (H2_double S x))

theorem finite_H2_iff_finiteDimensional :
    letI := H2Module S
    Finite (H2 S) ↔ Module.Finite (ZMod 2) (H2 S) := by
  let := H2Module S
  exact ⟨fun _ ↦ Module.Finite.of_finite, fun _ ↦ Module.finite_of_finite (ZMod 2)⟩

end Surfaces.Red.Kummer
