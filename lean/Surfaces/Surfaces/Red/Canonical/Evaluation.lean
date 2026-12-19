/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.FiniteMap
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Unit

/-! # Rational evaluation on the generic stalk -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules SchemeWeilDivisor Opposite

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

abbrev Space (M : Y.Modules) := M.presheaf.stalk (genericPoint Y)

abbrev atGeneric (M : Y.Modules) (V : Y.Opens) [Nonempty V] :=
  M.presheaf.germ V (genericPoint Y) (Scheme.genericPoint_mem V)

variable {M N : Y.Modules}

omit [IsIntegral Y] in
theorem natural (a : M ⟶ N) {U V : Y.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    a.app V (M.presheaf.map i.op s) = N.presheaf.map i.op (a.app U s) :=
  ConcreteCategory.congr_hom (a.val.naturality i.op) s

theorem res_generic (M : Y.Modules) {U V : Y.Opens} [Nonempty U] [Nonempty V]
    (i : V ⟶ U) (s : Γ(M, U)) :
    atGeneric M V (M.presheaf.map i.op s) = atGeneric M U s :=
  M.presheaf.germ_res_apply i _ _ s

variable (f : Y ⟶ X) [IsDominant f]

omit [IsIntegral X] in
theorem represent (hf : Topology.IsInducing f) (s : Space M) :
    ∃ (U : X.Opens) (_ : Nonempty U) (m : Γ(M, f ⁻¹ᵁ U)), atGeneric M _ m = s := by
  obtain ⟨V, hv, m, eq⟩ := M.presheaf.exists_germ_eq s
  obtain ⟨W, hw, e⟩ := hf.isOpen_iff.mp V.isOpen
  let U : X.Opens := ⟨W, hw⟩
  have h : f ⁻¹ᵁ U = V := SetLike.ext' e
  have : Nonempty U := ⟨⟨f (genericPoint Y), show genericPoint Y ∈ f ⁻¹ᵁ U by rwa [h]⟩⟩
  subst V
  exact ⟨U, this, m, eq⟩

theorem same_generic (hf : Topology.IsInducing f)
    (a : (pushforward f).obj M ⟶ unit X) {U V : X.Opens} [Nonempty U] [Nonempty V]
    (s : Γ(M, f ⁻¹ᵁ U)) (t : Γ(M, f ⁻¹ᵁ V))
    (eq : atGeneric M _ s = atGeneric M _ t) :
    X.germToFunctionField U (a.app U s) = X.germToFunctionField V (a.app V t) := by
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (f := f.base) AddCommGrpCat.{u} hf M.presheaf (genericPoint Y)
  let P := (pushforward f).obj M
  have lift : P.presheaf.germ U (f (genericPoint Y)) (Scheme.genericPoint_mem (f ⁻¹ᵁ U)) s =
      P.presheaf.germ V (f (genericPoint Y)) (Scheme.genericPoint_mem (f ⁻¹ᵁ V)) t := by
    apply (ConcreteCategory.bijective_of_isIso
      (M.presheaf.stalkPushforward AddCommGrpCat.{u} f.base (genericPoint Y))).1
    exact (ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkPushforward_germ _ f.base M.presheaf U _ _) s).trans
      (eq.trans (ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkPushforward_germ _ f.base M.presheaf V _ _) t).symm)
  obtain ⟨W, hw, i, j, e⟩ := P.presheaf.germ_eq _ _ _ _ _ lift
  have : Nonempty W := ⟨⟨_, hw⟩⟩
  have rel := congrArg (a.app W) e
  have res := (natural a i s).symm.trans (rel.trans (natural a j t))
  exact (X.presheaf.germ_res_apply i _ (Scheme.genericPoint_mem W) (a.app U s)).symm.trans
    ((congrArg (X.germToFunctionField W) res).trans
      (X.presheaf.germ_res_apply j _ (Scheme.genericPoint_mem W) (a.app V t)))

/-- A functional on the pushforward determines a functional on the generic fiber.
Its scalar compatibility is expressed through the given map of fields. -/
theorem evaluate (hf : Topology.IsInducing f) (a : (pushforward f).obj M ⟶ unit X) :
    ∃ l : Space M →+ X.functionField,
      (∀ c : X.functionField, ∀ m, l (f.functionFieldMap.hom c • m) = c * l m) ∧
      ∀ (U : X.Opens) [Nonempty U] (s : Γ(M, f ⁻¹ᵁ U)),
        l (atGeneric M _ s) = X.germToFunctionField U (a.app U s) := by
  choose V ne m rep using fun x : Space M ↦ represent f hf x
  let l (x : Space M) : X.functionField := X.germToFunctionField (V x) (a.app _ (m x))
  have ev (U : X.Opens) [Nonempty U] (s : Γ(M, f ⁻¹ᵁ U)) :
      l (atGeneric M _ s) = X.germToFunctionField U (a.app U s) :=
    same_generic f hf a _ s (rep _)
  have restr {U W : X.Opens} [Nonempty U] [Nonempty W] (i : W ⟶ U) (s : Γ(M, f ⁻¹ᵁ U)) :
      atGeneric M (f ⁻¹ᵁ W) (((pushforward f).obj M).presheaf.map i.op s) =
        atGeneric M _ s :=
    res_generic M (homOfLE (show f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U from fun _ hx ↦ i.le hx)) _
  have add (x y : Space M) : l (x + y) = l x + l y := by
    let W := V x ⊓ V y
    have : Nonempty W := ⟨⟨genericPoint X, Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩⟩
    let s := ((pushforward f).obj M).presheaf.map
      (homOfLE (show W ≤ V x from inf_le_left)).op (m x)
    let t := ((pushforward f).obj M).presheaf.map
      (homOfLE (show W ≤ V y from inf_le_right)).op (m y)
    have hs : atGeneric M (f ⁻¹ᵁ W) s = x := (restr _ _).trans (rep x)
    have ht : atGeneric M (f ⁻¹ᵁ W) t = y := (restr _ _).trans (rep y)
    erw [← hs, ← ht, ← map_add (atGeneric M (f ⁻¹ᵁ W)).hom, ev W, ev W, ev W]
    exact (congrArg (X.germToFunctionField W) (map_add (a.app W).hom
      (show Γ((pushforward f).obj M, W) from s) (show Γ((pushforward f).obj M, W) from t))).trans
      (map_add (X.germToFunctionField W).hom _ _)
  let L : Space M →+ X.functionField := AddMonoidHom.mk' l add
  refine ⟨L, ?_, ev⟩
  intro c x
  obtain ⟨U, hu, b, rfl⟩ := X.presheaf.exists_germ_eq c
  have : Nonempty U := ⟨⟨_, hu⟩⟩
  let W := V x ⊓ U
  have : Nonempty W := ⟨⟨genericPoint X, Scheme.genericPoint_mem _, hu⟩⟩
  let s := ((pushforward f).obj M).presheaf.map
    (homOfLE (show W ≤ V x from inf_le_left)).op (m x)
  let i := homOfLE (show W ≤ U from inf_le_right)
  let r := X.presheaf.map i.op b
  have hs : atGeneric M (f ⁻¹ᵁ W) s = x := (restr _ _).trans (rep x)
  have hr : X.germToFunctionField W r = X.presheaf.germ U _ hu b :=
    X.presheaf.germ_res_apply i _ (Scheme.genericPoint_mem W) b
  change l _ = _ * l _
  erw [← hs, ← hr, ev W]
  have comm : f.functionFieldMap.hom (X.germToFunctionField W r) =
      Y.germToFunctionField (f ⁻¹ᵁ W) (f.app W r) :=
    ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap W) r
  erw [comm, ← M.germ_smul, ev W]
  exact (congrArg (X.germToFunctionField W) (Hom.app_smul a r s)).trans
    (map_mul (X.germToFunctionField W).hom _ _)

end Surfaces.Red.Canonical
