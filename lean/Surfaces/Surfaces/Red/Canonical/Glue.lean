/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Evaluation

/-! # Gluing rational functionals with prescribed images -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules SchemeWeilDivisor Opposite

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

variable {M N : Y.Modules}

@[expose] def value (i : N ⟶ Scheme.rationalFunctions Y) (U : Y.Opens) [Nonempty U] :
    Γ(N, U) →ₗ[Γ(Y, U)] Y.functionField where
  toFun s := Scheme.rationalFunctionsEquiv U (i.app U s)
  map_add' s t := by rw [map_add (i.app U).hom, map_add]
  map_smul' a s := by rw [Hom.app_smul, _root_.map_smul, RingHom.id_apply]

theorem value_res (i : N ⟶ Scheme.rationalFunctions Y) {U V : Y.Opens}
    [Nonempty U] [Nonempty V] (j : V ⟶ U) (s : Γ(N, U)) :
    value i V (N.presheaf.map j.op s) = value i U s := by
  change Scheme.rationalFunctionsEquiv V (i.app V _) = _
  rw [natural, Scheme.rationalFunctionsEquiv_map]
  rfl

omit [IsIntegral Y] in
theorem ext_nonempty {a b : M ⟶ N} (eq : ∀ (U : Y.Opens) [Nonempty U] (s : Γ(M, U)),
    a.app U s = b.app U s) : a = b := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  by_cases h : Nonempty U
  · exact eq U s
  exact TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ U _ _
    fun x hx ↦ (h ⟨⟨x, hx⟩⟩).elim

/-- A compatible family on nonempty opens lifts to a map into any given
subsheaf of the rational functions containing those values. -/
theorem glue (i : N ⟶ Scheme.rationalFunctions Y)
    (inj : ∀ U, Function.Injective (i.app U))
    (v : ∀ (U : Y.Opens) [Nonempty U], Γ(M, U) →ₗ[Γ(Y, U)] Y.functionField)
    (res : ∀ {U V : Y.Opens} [Nonempty U] [Nonempty V] (j : V ⟶ U) (s : Γ(M, U)),
      v V (M.presheaf.map j.op s) = v U s)
    (reg : ∀ (U : Y.Opens) [Nonempty U] (s : Γ(M, U)), ∃ t, value i U t = v U s) :
    ∃ b : M ⟶ N, ∀ (U : Y.Opens) [Nonempty U] (s : Γ(M, U)), value i U (b.app U s) = v U s := by
  classical
  have mono (U : Y.Opens) [Nonempty U] : Function.Injective (value i U) :=
    (Scheme.rationalFunctionsEquiv U).injective.comp (inj U)
  choose t ht using reg
  let g (U : Y.Opens) [Nonempty U] : Γ(M, U) →ₗ[Γ(Y, U)] Γ(N, U) :=
    { toFun := t U
      map_add' := fun s u ↦ mono U (by rw [map_add, ht, ht, ht, map_add])
      map_smul' := fun r s ↦ mono U (by
        rw [RingHom.id_apply, _root_.map_smul, ht, ht, _root_.map_smul]) }
  let app (U : Y.Opens) [Nonempty U] : M.val.obj (op U) ⟶ N.val.obj (op U) :=
    ModuleCat.ofHom (g U)
  have compat {U V : Y.Opens} [Nonempty U] [Nonempty V] (j : V ⟶ U) (s : Γ(M, U)) :
      app V (M.presheaf.map j.op s) = N.presheaf.map j.op (app U s) := by
    apply mono V
    exact (ht _ _).trans ((res j s).trans ((ht U s).symm.trans (value_res i j _).symm))
  let b : M ⟶ N :=
    { val :=
      { app := fun U ↦ if h : Nonempty U.unop then app U.unop else 0
        naturality := by
          intro U V j
          ext s
          by_cases hV : Nonempty V.unop
          · have hU : Nonempty U.unop := ⟨⟨_, j.unop.le (Classical.choice hV).property⟩⟩
            simp only [dite_eq_left hV, dite_eq_left hU]
            exact compat j.unop s
          exact TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ V.unop _ _
            fun x hx ↦ (hV ⟨⟨x, hx⟩⟩).elim } }
  refine ⟨b, fun U h s ↦ ?_⟩
  simp only [b, Hom.app, dite_eq_left h]
  exact ht U s

theorem value_unit (U : Y.Opens) [Nonempty U] (s : Γ(Y, U)) :
    value (Scheme.toRationalFunctions Y) U s = Y.germToFunctionField U s :=
  Scheme.rationalFunctionsEquiv_toRationalFunctions_app U s

theorem regular_value [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U : Y.Opens) [Nonempty U] (z : Y.functionField)
    (h : ∀ t : CodimensionOnePoint Y, (t : Y) ∈ U → z ∈ localRing t) :
    ∃ s, value (Scheme.toRationalFunctions Y) U s = z := by
  obtain ⟨s, eq⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (U := U) (f := z) (fun _ _ ↦ inferInstance) (by
      intro t ht
      obtain ⟨a, ha⟩ := h t ht
      rw [← ha]
      by_cases zero : a = 0
      · simp [zero]
      exact Scheme.ord_algebraMap_nonneg zero)
  exact ⟨s, (value_unit U s).trans eq⟩

theorem divisor_value [IsLocallyNoetherian Y]
    [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
    (D : SchemeWeilDivisor Y) (U : Y.Opens) [Nonempty U] (z : Y.functionField) :
    (∃ s, value D.sheafι U s = z) ↔
      ∀ t : CodimensionOnePoint Y, (t : Y) ∈ U → z = 0 ∨ -D t ≤ Y.ord z (t : Y) := by
  constructor
  · rintro ⟨s, rfl⟩ t ht
    exact (mem_sections.mp (D.sheafι_app_mem U s)) t ht
  intro h
  let s := (Scheme.rationalFunctionsEquiv U).symm z
  have eq : Scheme.rationalFunctionsEquiv U s = z := LinearEquiv.apply_symm_apply _ _
  have mem : s ∈ D.sections U := by
    apply mem_sections.mpr
    intro t ht
    rw [eq]
    exact h t ht
  exact ⟨sectionMk s mem, (congrArg (Scheme.rationalFunctionsEquiv U)
    (sheafι_app_sectionMk s mem)).trans eq⟩

theorem value_smul (i : N ⟶ Scheme.rationalFunctions Y) (U : Y.Opens) [Nonempty U]
    (r : Γ(Y, U)) (s : Γ(N, U)) :
    value i U (r • s) = Y.germToFunctionField U r * value i U s := by
  rw [_root_.map_smul, Algebra.smul_def]
  rfl

theorem generic_linear (M : Y.Modules) (l : Space M →ₗ[Y.functionField] Y.functionField)
    (U : Y.Opens) [Nonempty U] :
    ∃ b : Γ(M, U) →ₗ[Γ(Y, U)] Y.functionField, ∀ s, b s = l (atGeneric M U s) := by
  refine ⟨{ toFun := fun s ↦ l (atGeneric M U s)
            map_add' := fun s t ↦ by rw [map_add (atGeneric M U).hom, map_add]
            map_smul' := fun a s ↦ ?_ }, fun s ↦ rfl⟩
  rw [RingHom.id_apply, atGeneric, M.germ_smul, _root_.map_smul]
  rfl

end Surfaces.Red.Canonical
