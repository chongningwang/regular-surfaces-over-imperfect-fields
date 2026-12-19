/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryDimension
public import Surfaces.Eff.ProductAmple
public import Surfaces.Eff.Geometric

/-! # Surfaces obtained by taking a product with a binary cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

variable {k : Type u} [Field k]

/-- A regular projective surface with exact constants, in the slice category. -/
@[expose] def SurfaceOver (A : Over (Spec (.of k))) : Prop :=
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  RegularSurface k A.left

theorem product_constants (A B : Over (Spec (.of k))) [IsIso A.hom.appTop]
    [IsProper B.hom] [IsIso B.hom.appTop] : IsIso (A ⊗ B).hom.appTop := by
  have : IsIso (Limits.pullback.fst A.hom B.hom).appTop :=
    isIso_app_pullback_fst_of_isIso_appTop B.hom A.hom ⊤
  rw [Over.tensorObj_hom, Scheme.Hom.comp_appTop]
  infer_instance

namespace Binary

variable (D : Binary k)

instance proper_obj : IsProper D.obj.hom := D.proper
instance iso_obj : IsIso D.obj.hom.appTop := D.constants_iso

theorem product (A : Over (Spec (.of k))) [IsIntegral A.left] [IsProper A.hom]
    [IsIso A.hom.appTop] (dim : topologicalKrullDim A.left = 1)
    (amp : ∃ L : LineBundleClass A.left, L.IsAmple)
    (reg : TauCeti.AlgebraicGeometry.IsRegular (A ⊗ D.obj).left) :
    SurfaceOver (A ⊗ D.obj) := by
  let _ : (A ⊗ D.obj).left.Over (Spec (.of k)) := ⟨(A ⊗ D.obj).hom⟩
  have c := exact_of_iso (Y := (A ⊗ D.obj).left) (k := k) (product_constants A D.obj)
  have ir := regular_integral c
  have h : IsProper (A ⊗ D.obj).hom := by rw [Over.tensorObj_hom]; infer_instance
  exact ⟨ir, D.product_dimension A dim, reg.isRegularLocalRing_stalk, h,
    product_ample A.hom D.obj.hom amp D.ample, c⟩

theorem smooth_product {D : Binary k} (h : D.Parameters)
    (A : Over (Spec (.of k))) [IsIntegral A.left] [IsProper A.hom] [Smooth A.hom]
    [IsIso A.hom.appTop] (dim : topologicalKrullDim A.left = 1)
    (amp : ∃ L : LineBundleClass A.left, L.IsAmple) : SurfaceOver (A ⊗ D.obj) := by
  have : TauCeti.AlgebraicGeometry.IsRegular D.obj.left := h.regular
  exact D.product A dim amp (.of_smooth (Limits.pullback.snd A.hom D.obj.hom))

end Binary

end

end Surfaces.Eff
