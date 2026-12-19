/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Counit

/-! # Finite adjunction for the relative Weil divisor sheaf -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules SchemeWeilDivisor Opposite

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [Algebra X.functionField Y.functionField] [IsNoetherian Y]
  [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {D : SchemeWeilDivisor Y}
  {M : Y.Modules} (f : Y ⟶ X) [IsDominant f]
  (comm : algebraMap X.functionField Y.functionField = f.functionFieldMap.hom)
  (hf : Topology.IsInducing f) (T : Frame X.functionField D)
  (tr : (pushforward f).obj D.sheaf ⟶ unit X)
  (ev : ∀ (U : X.Opens) [Nonempty U] (s : Γ(D.sheaf, f ⁻¹ᵁ U)),
    X.germToFunctionField U (tr.app U s) = T.τ.symm (value D.sheafι (f ⁻¹ᵁ U) s) 1)

omit [AlgebraicGeometry.IsNoetherian Y]
  [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))] in
include hf comm in
theorem integral_evaluation (a : (pushforward f).obj M ⟶ unit X)
    (l : Space M →+ X.functionField)
    (hl : ∀ (U : X.Opens) [Nonempty U] (s : Γ(M, f ⁻¹ᵁ U)),
      l (atGeneric M _ s) = X.germToFunctionField U (a.app U s))
    (t : CodimensionOnePoint Y) (V : Y.Opens) [Nonempty V] (ht : (t : Y) ∈ V)
    (s : Γ(M, V)) (z : Y.functionField) (hz : z ∈ localRing t) :
    algebraMap X.functionField Y.functionField (l (z • atGeneric M V s)) ∈ localRing t := by
  obtain ⟨r, rfl⟩ := hz
  obtain ⟨W, hw, b, rfl⟩ := Y.presheaf.exists_germ_eq r
  have : Nonempty W := ⟨⟨_, hw⟩⟩
  obtain ⟨O, ho, eq⟩ := hf.isOpen_iff.mp (V ⊓ W).isOpen
  let U : X.Opens := ⟨O, ho⟩
  have e : f ⁻¹ᵁ U = V ⊓ W := SetLike.ext' eq
  have hu : (t : Y) ∈ f ⁻¹ᵁ U := by rw [e]; exact ⟨ht, hw⟩
  have : Nonempty U := ⟨⟨_, hu⟩⟩
  let i := homOfLE (show f ⁻¹ᵁ U ≤ V by rw [e]; exact inf_le_left)
  let j := homOfLE (show f ⁻¹ᵁ U ≤ W by rw [e]; exact inf_le_right)
  let m := Y.presheaf.map j.op b • M.presheaf.map i.op s
  have h : atGeneric M (f ⁻¹ᵁ U) m = Y.germToFunctionField W b • atGeneric M V s := by
    exact (M.germ_smul _ _ _ _ _).trans (congrArg₂ (· • ·)
      (Y.presheaf.germ_res_apply j _ (Scheme.genericPoint_mem _) b) (res_generic M i s))
  rw [Y.algebraMap_germ_eq_germToFunctionField, ← h, hl, comm]
  exact ⟨Y.presheaf.germ (f ⁻¹ᵁ U) _ hu (f.app U (a.app U m)),
    (Y.algebraMap_germ_eq_germToFunctionField hu _).trans
      (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap U) (a.app U m)).symm⟩

include comm hf ev in
theorem Frame.surj :
    Function.Surjective (fun b : M ⟶ D.sheaf ↦ (pushforward f).map b ≫ tr) := by
  intro a
  obtain ⟨l, lin, hl⟩ := evaluate f hf a
  let φ (x : Space M) : Y.functionField →ₗ[X.functionField] X.functionField :=
    { toFun := fun z ↦ l (z • x)
      map_add' := fun z w ↦ by rw [add_smul, map_add]
      map_smul' := fun c z ↦ by
        rw [Algebra.smul_def, comm, mul_smul, lin, RingHom.id_apply, smul_eq_mul] }
  let θ : Space M →ₗ[Y.functionField] Y.functionField :=
    { toFun := fun x ↦ T.τ (φ x)
      map_add' := fun x y ↦ by
        rw [← map_add]
        apply congrArg T.τ
        ext z
        exact (congrArg l (smul_add z x y)).trans (map_add l _ _)
      map_smul' := fun z x ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← T.action]
        apply congrArg T.τ
        ext w
        exact congrArg l ((mul_smul w z x).symm.trans (congrArg (· • x) (mul_comm _ _))) }
  choose v hv using fun (U : Y.Opens) [Nonempty U] ↦ generic_linear M θ U
  have res {U V : Y.Opens} [Nonempty U] [Nonempty V] (j : V ⟶ U) (s : Γ(M, U)) :
      v V (M.presheaf.map j.op s) = v U s := by rw [hv, hv, res_generic]
  have reg (V : Y.Opens) [Nonempty V] (s : Γ(M, V)) :
      ∃ t, value D.sheafι V t = v V s := by
    rw [hv, divisor_value]
    intro t ht
    exact (T.test t (φ (atGeneric M V s))).mp (integral_evaluation f comm hf a l hl t V ht s)
  obtain ⟨b, hb⟩ := glue _ D.sheafι_app_injective v res reg
  refine ⟨b, ext_nonempty (fun U _ s ↦ ?_)⟩
  apply X.germToFunctionField_injective U
  change X.germToFunctionField U (tr.app U (b.app (f ⁻¹ᵁ U) s)) = _
  erw [ev, hb, hv]
  change T.τ.symm (T.τ (φ _)) 1 = _
  rw [LinearEquiv.symm_apply_apply]
  exact (congrArg l (one_smul Y.functionField _)).trans (hl U s)

omit [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))] in
theorem Frame.multiply (z w : Y.functionField) :
    T.τ.symm (z * w) 1 = T.τ.symm w z := by
  have eq : T.τ.symm (z * w) = (T.τ.symm w).comp (LinearMap.mul X.functionField _ z) := by
    apply T.τ.injective
    rw [T.action, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [eq, LinearMap.comp_apply, LinearMap.mul_apply', mul_one]

include hf ev in
theorem Frame.inj :
    Function.Injective (fun b : M ⟶ D.sheaf ↦ (pushforward f).map b ≫ tr) := by
  intro b c eq
  apply ext_nonempty
  intro V _ s
  apply D.sheafι_app_injective
  apply (Scheme.rationalFunctionsEquiv V).injective
  apply T.τ.symm.injective
  apply LinearMap.ext
  intro z
  obtain ⟨W, hw, r, rfl⟩ := Y.presheaf.exists_germ_eq z
  have : Nonempty W := ⟨⟨_, hw⟩⟩
  obtain ⟨O, ho, e⟩ := hf.isOpen_iff.mp (V ⊓ W).isOpen
  let U : X.Opens := ⟨O, ho⟩
  have sub : f ⁻¹ᵁ U = V ⊓ W := SetLike.ext' e
  have : Nonempty U := ⟨⟨f (genericPoint Y), show genericPoint Y ∈ f ⁻¹ᵁ U by
    rw [sub]; exact ⟨Scheme.genericPoint_mem _, hw⟩⟩⟩
  let i := homOfLE (show f ⁻¹ᵁ U ≤ V by rw [sub]; exact inf_le_left)
  let j := homOfLE (show f ⁻¹ᵁ U ≤ W by rw [sub]; exact inf_le_right)
  let m := Y.presheaf.map j.op r • M.presheaf.map i.op s
  have test (d : M ⟶ D.sheaf) :
      X.germToFunctionField U (((pushforward f).map d ≫ tr).app U m) =
        T.τ.symm (value D.sheafι V (d.app V s)) (Y.germToFunctionField W r) := by
    change X.germToFunctionField U (tr.app U (d.app (f ⁻¹ᵁ U) m)) = _
    rw [ev]
    unfold m
    rw [Hom.app_smul, value_smul, natural, value_res, T.multiply]
    exact congrArg _ (Y.presheaf.germ_res_apply j _ (Scheme.genericPoint_mem _) r)
  have e' := congrArg (fun a : (pushforward f).obj M ⟶ unit X ↦
    X.germToFunctionField U (a.app U m)) eq
  exact (test b).symm.trans (e'.trans (test c))

/-- Relative finite duality as a global adjunction on all module sheaves. -/
theorem relative_adjunction [IsNormalScheme X] [IsNormalScheme Y]
    (homeo : IsHomeomorph f) {p : ℕ} (hp : 0 < p)
    (height : ∀ x, Frobenius.HeightOne p (f.stalkMap x).hom)
    (compat : algebraMap X.functionField Y.functionField = f.functionFieldMap.hom)
    (dual : FiniteDuality X.functionField D) :
    ∃ tr : (pushforward f).obj D.sheaf ⟶ unit X, ∀ M : Y.Modules,
      Function.Bijective (fun b : M ⟶ D.sheaf ↦ (pushforward f).map b ≫ tr) := by
  obtain ⟨T⟩ := frame_exists dual
  obtain ⟨tr, ev⟩ := T.counit f compat homeo.surjective hp height
  exact ⟨tr, fun _ ↦ ⟨T.inj f homeo.isInducing tr ev, T.surj f compat homeo.isInducing tr ev⟩⟩

end Surfaces.Red.Canonical
