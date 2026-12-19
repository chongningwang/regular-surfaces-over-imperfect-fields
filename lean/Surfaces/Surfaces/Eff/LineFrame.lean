/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteTorsor
public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor

/-! # Pulling frames back to arbitrary test schemes

A frame of a line over a scheme above the base is a point of its fpqc
sheaf of frames. We use the scalar convention in which scaling by a
unit multiplies the generating section by that unit.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme Scheme.Modules Opposite MonoidalCategory

noncomputable section

variable {X Y Z T : Scheme.{u}} {L M : InvertibleSheaf X}
  {q : Y ⟶ X} {t : T ⟶ X} {z : Z ⟶ X}

/-- Units on a test scheme, contravariantly functorial. -/
@[expose] def unitMap (f : T ⟶ Y) : Γ(Y, ⊤)ˣ →* Γ(T, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

@[simp] theorem unitMap_id (u : Γ(Y, ⊤)ˣ) : unitMap (𝟙 Y) u = u := by
  ext
  simp [unitMap]

theorem unitMap_comp (f : Z ⟶ T) (g : T ⟶ Y) (u : Γ(Y, ⊤)ˣ) :
    unitMap (f ≫ g) u = unitMap f (unitMap g u) := by
  apply Units.ext
  change (f ≫ g).appTop.hom u = f.appTop.hom (g.appTop.hom u)
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- A generator of a line after pullback. -/
abbrev LineFrame (L : InvertibleSheaf X) (q : Y ⟶ X) :=
  (frameSheaf L.obj (le_refl fpqcTopology)).obj.obj (op (Over.mk q))

namespace LineFrame

@[expose] def iso : LineFrame L q ≃
    ((Modules.pullback q).obj (𝟙_ X.Modules) ≅ (Modules.pullback q).obj L.obj) :=
  frameSheafObjEquiv L.obj (hJ := le_refl fpqcTopology) (Over.mk q)

@[expose] def res (e : LineFrame L q) (s : T ⟶ Y) (w : s ≫ q = t) : LineFrame L t :=
  (frameSheaf L.obj (le_refl fpqcTopology)).obj.map
    (Over.homMk s w : Over.mk t ⟶ Over.mk q).op e

theorem res_res (e : LineFrame L q) (s : T ⟶ Y) (w : s ≫ q = t) (r : Z ⟶ T)
    (v : r ≫ t = z) :
    (e.res s w).res r v = e.res (r ≫ s) (by rw [Category.assoc, w, v]) := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

@[simp] theorem res_id (e : LineFrame L q) :
    e.res (𝟙 Y) (Category.id_comp _) = e := by
  change (frameSheaf L.obj (le_refl fpqcTopology)).obj.map (𝟙 (op (Over.mk q))) e = e
  rw [CategoryTheory.Functor.map_id]
  rfl

@[expose] def scale (u : Γ(Y, ⊤)ˣ) (e : LineFrame L q) : LineFrame L q :=
  GmGrpObjEquiv (hJ := le_refl fpqcTopology) (Over.mk q) u⁻¹ •
    (show (frameSheaf L.obj (le_refl fpqcTopology)).obj.obj (op (Over.mk q)) from e)

@[simp] theorem scale_one (e : LineFrame L q) : scale 1 e = e := by
  unfold scale
  simp

theorem scale_mul (u v : Γ(Y, ⊤)ˣ) (e : LineFrame L q) :
    scale (u * v) e = scale u (scale v e) := by
  unfold scale
  rw [mul_inv, map_mul, mul_smul]

theorem res_scale (u : Γ(Y, ⊤)ˣ) (e : LineFrame L q) (s : T ⟶ Y) (w : s ≫ q = t) :
    (scale u e).res s w = scale (unitMap s u) (e.res s w) := by
  unfold scale res
  rw [frameSheaf_map_smul, GmGrp_map_GmGrpObjEquiv, map_inv]
  rfl

theorem exists_scale (e e' : LineFrame L q) : ∃! u, scale u e = e' := by
  obtain ⟨g, hg, unique⟩ := existsUnique_smul_eq L.obj (hJ := le_refl fpqcTopology)
    (Over.mk q) e e'
  let φ := GmGrpObjEquiv (hJ := le_refl fpqcTopology) (Over.mk q)
  refine ⟨(φ.symm g)⁻¹, ?_, fun v hv ↦ ?_⟩
  · change φ ((φ.symm g)⁻¹)⁻¹ • e = e'
    rw [inv_inv, φ.apply_symm_apply]
    exact hg
  · apply inv_injective
    rw [inv_inv]
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact unique _ hv

theorem scale_inj {u v : Γ(Y, ⊤)ˣ} {e : LineFrame L q} (h : scale u e = scale v e) : u = v :=
  (exists_scale e (scale v e)).unique h rfl

end LineFrame

end

end Surfaces.Eff
