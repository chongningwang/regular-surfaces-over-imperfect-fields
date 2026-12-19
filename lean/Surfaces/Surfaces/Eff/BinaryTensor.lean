/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryRegular

/-! # Changing the coefficients on a binary chart
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Polynomial Algebra.TensorProduct
open scoped TensorProduct

noncomputable section

namespace Binary

variable {k : Type u} [CommRing k] (D : Binary k) (i : Fin 2)
  (S : Type u) [CommRing S] [Algebra k S]

@[expose] def base : Binary S :=
  ⟨algebraMap k S D.a, algebraMap k S D.b, D.r, D.d, D.e, D.hr, D.genus, D.he⟩

theorem base_eval {B : Type u} [CommRing B] [Algebra k B] [Algebra S B] [IsScalarTower k S B]
    (x : B) : aeval x ((D.base S).branch i) = aeval x (D.branch i) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [zero, base, ← IsScalarTower.algebraMap_apply k S B]
  · simp only [infinity, base, ← IsScalarTower.algebraMap_apply k S B]

@[expose] def toBase : D.Chart i →ₐ[k] (D.base S).Chart i :=
  D.point i ((D.base S).x i) ((D.base S).y i)
    (by rw [← D.base_eval i S]; exact (D.base S).equation i)

@[expose] def toTensor : (D.base S).Chart i →ₐ[S] S ⊗[k] D.Chart i :=
  (D.base S).point i (includeRight (D.x i)) (includeRight (D.y i))
    (by rw [D.base_eval]; exact D.relation i (S := S ⊗[k] D.Chart i) includeRight)

@[expose] def fromTensor : S ⊗[k] D.Chart i →ₐ[S] (D.base S).Chart i :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (D.toBase i S) (fun _ _ ↦ Commute.all _ _)

theorem from_right (a : D.Chart i) : D.fromTensor i S (includeRight a) = D.toBase i S a :=
  DFunLike.congr_fun (lift_comp_includeRight (Algebra.ofId S _) (D.toBase i S)
    (fun _ _ ↦ Commute.all _ _)) a

/-- A chart constructed after changing parameters represents the tensor product. -/
@[expose] def chartEquiv : S ⊗[k] D.Chart i ≃ₐ[S] (D.base S).Chart i := by
  refine AlgEquiv.ofAlgHom (D.fromTensor i S) (D.toTensor i S) ?_ ?_
  · apply (D.base S).point_ext i <;>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toTensor, point_x, point_y, from_right, toBase]
  · apply Algebra.TensorProduct.ext
    · ext
    · apply D.point_ext i <;>
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply, from_right,
          toBase, point_x, point_y, toTensor]

end Binary

end

end Surfaces.Eff
