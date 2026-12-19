/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Kummer
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Category.Grp.Ulift

/-! # The Kummer boundary on the big étale site -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

namespace Surfaces.Red.Kummer

universe u

variable (S : Scheme.{u})

/-- Units on the big étale site, with coefficients in the universe of site objects. -/
@[expose] def units : Sheaf (etaleTopology.over S) AddCommGrpCat.{u + 1} where
  obj := (S.Gm.obj ⋙ AddCommGrpCat.uliftFunctor.{u + 1})
  property := by
    apply Presheaf.isSheaf_comp_of_isSheaf
    intro E
    exact Presieve.isSheaf_of_le _
      (fun _ _ hR ↦ (etaleTopology_le_proetaleTopology.trans
        proetaleTopology_le_fpqcTopology) _ hR) (S.Gm.property E)

/-- The square map on units, written in additive notation. -/
@[expose] def square : units S ⟶ units S := 𝟙 _ + 𝟙 _

theorem epi_square (h : IsUnit (2 : Γ(S, ⊤))) : Epi (square S) := by
  have hh : IsUnit ((2 : ℕ) : Γ(S, ⊤)) := by simpa using h
  have localSurj := S.isLocallySurjective_powHom (J := etaleTopology) le_rfl hh
  have : Sheaf.IsLocallySurjective (square S) := by
    constructor
    intro T s
    apply (etaleTopology.over S).superset_covering _
      (localSurj.imageSieve_mem (U := T) s.down)
    rintro U f ⟨v, hv⟩
    refine ⟨ULift.up v, ?_⟩
    apply ULift.ext
    change v + v = _
    refine Eq.trans ?_ hv
    let w : Γ(U.left, ⊤)ˣ := v
    exact (congrArg Additive.ofMul (pow_two w).symm).trans
      (powHom_app_apply S 2 U (Additive.ofMul w)).symm
  infer_instance

/-- The Kummer short exact sequence, with μ₂ defined by its kernel. -/
theorem shortExact (h : IsUnit (2 : Γ(S, ⊤))) :
    (ShortComplex.kernelSequence (square S)).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  epi_g := epi_square S h

local instance : HasExt.{u + 2} (Sheaf (etaleTopology.over S) AddCommGrpCat.{u + 1}) :=
  HasExt.standard _

/-- Étale cohomology of the sheaf of units in degree one. -/
abbrev H1 := Sheaf.H.{u + 2} (units S) 1

/-- Étale cohomology of the square roots of unity in degree two. -/
abbrev H2 := Sheaf.H.{u + 2} (kernel (square S)) 2

/-- The obstruction to extracting a square root of a class of degree one. -/
@[expose] def boundary (h : IsUnit (2 : Γ(S, ⊤))) : H1 S →+ H2 S :=
  Sheaf.H.δ (shortExact S h) 1 2 rfl

private theorem map_square (y : H1 S) : Sheaf.H.map (square S) 1 y = y + y :=
  (Sheaf.H.map_add_apply (𝟙 (units S)) (𝟙 _) y).trans
    (congrArg₂ (· + ·) (Sheaf.H.map_id_apply y) (Sheaf.H.map_id_apply y))

private theorem comp_zero_apply {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (zero : AddCommGrpCat.ofHom f ≫ AddCommGrpCat.ofHom g = 0) (x : A) :
    g (f x) = 0 := ConcreteCategory.congr_hom zero x

private theorem delta_map {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 2} (Sheaf J AddCommGrpCat.{u + 1})]
    {A : ShortComplex (Sheaf J AddCommGrpCat.{u + 1})} (e : A.ShortExact)
    (y : Sheaf.H A.X₂ 1) : Sheaf.H.δ e 1 2 rfl (Sheaf.H.map A.g 1 y) = 0 := by
  have zero : AddCommGrpCat.ofHom (Sheaf.H.map A.g 1) ≫
      AddCommGrpCat.ofHom (Sheaf.H.δ e 1 2 rfl) = 0 :=
    (Sheaf.H.longSequence_exact e 1 2 rfl).zero 1
  exact comp_zero_apply _ _ zero y

theorem boundary_eq_zero_iff (h : IsUnit (2 : Γ(S, ⊤))) (x : H1 S) :
    boundary S h x = 0 ↔ ∃ y : H1 S, y + y = x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₃ (shortExact S h) x rfl hx
    exact ⟨y, (map_square S y).symm.trans hy⟩
  · rintro ⟨y, rfl⟩
    rw [← map_square]
    exact delta_map (shortExact S h) y

end Surfaces.Red.Kummer
