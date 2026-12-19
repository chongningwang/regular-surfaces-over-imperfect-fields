/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.Classes
public import Mathlib.GroupTheory.QuotientGroup.Finite

/-! # Separating the Picard and cohomological Brauer terms in degree two -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace Surfaces.Red.Kummer

universe u

open TauCeti.AlgebraicGeometry

private theorem zero_apply {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (e : AddCommGrpCat.ofHom f ≫ AddCommGrpCat.ofHom g = 0) (x : A) :
    g (f x) = 0 := ConcreteCategory.congr_hom e x

private theorem map_zero_apply {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 2} (Sheaf J AddCommGrpCat.{u + 1})]
    {A : ShortComplex (Sheaf J AddCommGrpCat.{u + 1})} (e : A.ShortExact)
    (x : Sheaf.H A.X₃ 1) : Sheaf.H.map A.f 2 (Sheaf.H.δ e 1 2 rfl x) = 0 :=
  zero_apply (Sheaf.H.δ e 1 2 rfl) (Sheaf.H.map A.f 2)
    ((Sheaf.H.longSequence_exact e 1 2 rfl).zero 2) x

private theorem map_map_apply {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 2} (Sheaf J AddCommGrpCat.{u + 1})]
    {A : ShortComplex (Sheaf J AddCommGrpCat.{u + 1})} (e : A.ShortExact)
    (x : Sheaf.H A.X₁ 2) : Sheaf.H.map A.g 2 (Sheaf.H.map A.f 2 x) = 0 :=
  zero_apply (Sheaf.H.map A.f 2) (Sheaf.H.map A.g 2)
    ((Sheaf.H.longSequence_exact e 2 3 rfl).zero 0) x

variable (S : Scheme.{u}) (h : IsUnit (2 : Γ(S, ⊤)))

local instance : HasExt.{u + 2} (Sheaf (etaleTopology.over S) AddCommGrpCat.{u + 1}) :=
  HasExt.standard _

/-- The two-torsion subgroup of degree-two étale cohomology of the units. -/
abbrev brauerTwo := (Sheaf.H.map (square S) 2).ker

theorem mem_brauerTwo (x : Sheaf.H.{u + 2} (units S) 2) : x ∈ brauerTwo S ↔ x + x = 0 := by
  rw [brauerTwo, AddMonoidHom.mem_ker, square, Sheaf.H.map_add_apply, Sheaf.H.map_id_apply]

/-- The map from μ₂-cohomology to the cohomology of the units. -/
abbrev toUnits := Sheaf.H.map (kernel.ι (square S)) 2

theorem ker_toUnits : (toUnits S).ker = (boundary S h).range := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hx
    exact Sheaf.H.longSequence_exact₁ (shortExact S h) x hx (n₀ := 1) rfl
  · rintro ⟨y, rfl⟩
    exact map_zero_apply (shortExact S h) y

include h in
theorem range_toUnits : (toUnits S).range = brauerTwo S := by
  ext x
  rw [AddMonoidHom.mem_range, brauerTwo, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    exact map_map_apply (shortExact S h) y
  · exact Sheaf.H.longSequence_exact₂ (shortExact S h) x

/-- The Kummer image is precisely the group of line bundles modulo squares. -/
def boundaryRange (e : PicardComparison S) :
    (LineBundleClass S ⧸ (powMonoidHom (α := LineBundleClass S) 2).range) ≃
      (boundary S h).range := by
  let f := (boundary S h).toMultiplicative.comp e.toMonoidHom
  let q := (QuotientGroup.quotientMulEquivOfEq (ker_boundary S h e).symm).trans
    (QuotientGroup.quotientKerEquivRange f)
  refine q.toEquiv.trans (Equiv.subtypeEquiv Multiplicative.toAdd ?_)
  intro x
  change (∃ a, boundary S h (e a).toAdd = x.toAdd) ↔ ∃ b, boundary S h b = x.toAdd
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, ha⟩
  · rintro ⟨b, hb⟩
    refine ⟨e.symm (Multiplicative.ofAdd b), ?_⟩
    rw [e.apply_symm_apply]
    exact hb

include h in
/-- Finiteness of all of H² requires control of two separate groups. Only the
Picard term enters the numerical argument. -/
theorem finite_H2_iff_picard_brauer (e : PicardComparison S) :
    Finite (H2 S) ↔
      Finite (LineBundleClass S ⧸ (powMonoidHom (α := LineBundleClass S) 2).range) ∧
      Finite (brauerTwo S) := by
  rw [(AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := (toUnits S).ker)).finite_iff,
    Prod.finite_iff, (QuotientAddGroup.quotientKerEquivRange (toUnits S)).toEquiv.finite_iff,
    range_toUnits S h, ker_toUnits S h, (boundaryRange S h e).finite_iff, and_comm]

end Surfaces.Red.Kummer
