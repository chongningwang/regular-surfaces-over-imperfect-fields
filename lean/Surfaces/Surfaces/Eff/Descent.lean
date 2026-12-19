/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Frames
public import Surfaces.Eff.Transfer
public import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension

/-! # Descent of triviality and the finite Cartier lemma

Suppose a pullback is trivial. In local frames, apply the multiplicative transfer on
function fields to the trivialization. Its values on frames are units. The transformation
rule makes the inverse units into the coordinates of a global frame of the d-th power.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section
open scoped MonoidalCategory

variable {X Y Z : Scheme.{u}} {L : LineBundleClass X}

theorem descend_power (f : Y ⟶ X) (inj : Function.Injective (pullback f))
    {n : ℕ} (h : pullback f L ^ n = 1) : L ^ n = 1 := by
  apply inj
  rw [pullback_pow, pullback_one, h]

theorem field_injective {k : Type u} [Field k] {x : X ⟶ Spec (.of k)} [IsProper x]
    [IsIntegral X] {g : Z ⟶ Spec (.of k)} [Nonempty Z] {f : Y ⟶ X} {t : Y ⟶ Z}
    (sq : IsPullback f t x g) : Function.Injective (pullback f) :=
  pullback_injective sq

variable [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]

namespace Transfer

variable {f} {d : ℕ} (N : Transfer f d)
  {M : InvertibleSheaf X} (e : ((InvertibleSheaf.pullback f).obj M).obj ≅ 𝟙_ Y.Modules)
  {U V : X.Opens} [Nonempty U] [Nonempty V]

/-- The value in the function field of a pulled-back local section. -/
@[expose] def value (s : Γ(M.obj, U)) : Y.functionField :=
  Y.germToFunctionField (f ⁻¹ᵁ U) (e.hom.app _ (f.pullbackSections M.obj U s))

omit [IsIntegral X] in
theorem value_restrict (i : V ⟶ U) (s : Γ(M.obj, U)) :
    value e (M.obj.presheaf.map i.op s) = value e s := by
  unfold value
  rw [← Scheme.Hom.pullbackSections_restrict]
  let j := (TopologicalSpace.Opens.map f.base).map i
  have eq : e.hom.app (f ⁻¹ᵁ V) (((Scheme.Modules.pullback f).obj M.obj).presheaf.map j.op
      (f.pullbackSections M.obj U s)) =
      Y.presheaf.map j.op (e.hom.app _ (f.pullbackSections M.obj U s)) :=
    PresheafOfModules.naturality_apply e.hom.val j.op _
  rw [eq]
  exact Y.presheaf.germ_res_apply j _ (Scheme.genericPoint_mem _) _

theorem value_smul (r : Γ(X, U)) (s : Γ(M.obj, U)) :
    value e (r • s) = f.functionFieldMap (X.germToFunctionField U r) * value e s := by
  unfold value
  erw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  let a : Γ(Y, f ⁻¹ᵁ U) := e.hom.app _ (f.pullbackSections M.obj U s)
  change Y.germToFunctionField _ (f.app U r * a) = _
  rw [map_mul]
  exact congrArg (· * _) (ConcreteCategory.congr_hom
    (f.germToFunctionField_functionFieldMap U).symm r)

theorem frame_value (aff : IsAffineOpen U) {s : Γ(M.obj, U)} (hs : Generates M s) :
    ∃ b : Γ(X, U)ˣ, X.germToFunctionField U b.val = N.map (value e s) :=
  N.unit aff ((hs.pull aff f).unit_image e).unit

theorem match_frames (s : Γ(M.obj, U)) (t : Γ(M.obj, V))
    (hs : Generates M s) (a : Γ(X, U)ˣ) (b : Γ(X, V)ˣ)
    (ha : X.germToFunctionField U a.val = N.map (value e s))
    (hb : X.germToFunctionField V b.val = N.map (value e t)) :
    let P := Ample.power M d
    P.obj.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op
        (a.inv • Scheme.Modules.tensorPowSection s d) =
      P.obj.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
        (b.inv • Scheme.Modules.tensorPowSection t d) := by
  intro P
  let W := U ⊓ V
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  have : Nonempty W := ⟨⟨genericPoint X, Scheme.genericPoint_mem U, Scheme.genericPoint_mem V⟩⟩
  obtain ⟨r, hr, -⟩ := (hs.restrict i).coeff (M.obj.presheaf.map j.op t)
  have eq : X.presheaf.map j.op b.val = r ^ d * X.presheaf.map i.op a.val := by
    apply X.germToFunctionField_injective W
    rw [map_mul, map_pow]
    have res {T : X.Opens} [Nonempty T] (l : W ⟶ T) (v : Γ(X, T)) :
        X.germToFunctionField W (X.presheaf.map l.op v) = X.germToFunctionField T v :=
      X.presheaf.germ_res_apply l _ (Scheme.genericPoint_mem W) v
    rw [res, res, ha, hb, ← value_restrict e j t, ← hr, value_smul, map_mul, N.on_base,
      value_restrict]
  have inv_eq : X.presheaf.map i.op a.inv = X.presheaf.map j.op b.inv * r ^ d := by
    have h : X.presheaf.map j.op b.inv * r ^ d * X.presheaf.map i.op a.val = 1 := by
      rw [mul_assoc, ← eq, ← map_mul, b.inv_val, map_one]
    calc
      _ = 1 * X.presheaf.map i.op a.inv := (one_mul _).symm
      _ = _ := by rw [← h, mul_assoc, ← map_mul, a.val_inv, map_one, mul_one]
  change (TauCeti.tensorPow M.obj d).presheaf.map i.op _ =
    (TauCeti.tensorPow M.obj d).presheaf.map j.op _
  rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, Scheme.Modules.map_tensorPowSection,
    Scheme.Modules.map_tensorPowSection, ← hr, Scheme.Modules.tensorPowSection_smul,
    inv_eq, mul_smul]

include N in
/-- The kernel of pullback is killed by any exponent with a multiplicative transfer. -/
theorem kills (h : pullback f L = 1) : L ^ d = 1 := by
  obtain ⟨M, rfl⟩ := mk_surjective L
  rw [pullback_mk, mk_eq_one_iff] at h
  obtain ⟨e⟩ := h
  choose U mem aff s gen using affine_frame M
  let parts (x : X) : Nonempty (U x) := ⟨⟨x, mem x⟩⟩
  choose a ha using fun x ↦ N.frame_value e (aff x) (gen x)
  rw [← Ample.power_mk]
  apply glue_frames U _ (fun x ↦ (a x).inv • Scheme.Modules.tensorPowSection (s x) d)
    (fun x ↦ ((gen x).power d).unit_smul (a x)⁻¹)
  · exact fun x y ↦ N.match_frames e (s x) (s y) (gen x) (a x) (a y) (ha x) (ha y)
  · exact fun x _ ↦ (le_iSup U x : U x ≤ _) (mem x)

end Transfer

variable [IsNormalScheme X]

/-- Part (1) of the finite Cartier lemma for line bundles. Proper dominant suffices. -/
theorem norm_descent [UniversallyClosed f] (h : pullback f L = 1) :
    let _ := f.functionFieldMap.hom.toAlgebra
    L ^ Module.finrank X.functionField Y.functionField = 1 :=
  (Transfer.norm f).kills h

/-- Part (2), also applicable when the height bound is established on function fields. -/
theorem height_descent [UniversallyClosed f] {d : ℕ}
    (height : Frobenius.HeightOne d f.functionFieldMap.hom) (h : pullback f L = 1) :
    L ^ d = 1 :=
  (Transfer.power f height).kills h

omit [IsDominant f] in
/-- Proper birational pullback to an integral scheme detects triviality on a normal base. -/
theorem modification_injective [IsModification f] : Function.Injective (pullback f) := by
  intro A B eq
  have bij := Modification.bijective f
  have h := height_descent (L := A * B⁻¹) f (d := 1)
    (fun a ↦ bij.2 (a ^ 1)) (by rw [pullback_mul, pullback_inv, eq, mul_inv_cancel])
  rw [pow_one] at h
  exact mul_inv_eq_one.mp h

end

end Surfaces.Eff
