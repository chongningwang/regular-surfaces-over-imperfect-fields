/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RectTensor

/-! # Tensor products of sections on affine rectangles -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


open scoped TensorProduct

variable {X Y Z S : Scheme.{u}} {p : Z ⟶ X} {q : Z ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}
    (M : X.Modules) (N : Y.Modules) {U : X.Opens} {V : Y.Opens} {W : Z.Opens}

def tile (i : W ≤ p ⁻¹ᵁ U) (j : W ≤ q ⁻¹ᵁ V) (s : Γ(M, U)) (t : Γ(N, V)) :
    Γ(PairCover.coeff p q M N, W) :=
  tmulRight ((pullback p).obj M) (q.pullbackSectionsLE N V W j t)
    (p.pullbackSectionsLE M U W i s)

theorem rectangle_equiv [IsAffine S] [M.IsQuasicoherent] [N.IsQuasicoherent]
    (H : IsPullback p q a b) (hu : IsAffineOpen U) (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    (e : W = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) :
    let _ : Module Γ(S, ⊤) Γ(M, U) := Module.compHom _ (a.appLE ⊤ U le_top).hom
    let _ : Module Γ(S, ⊤) Γ(N, V) := Module.compHom _ (b.appLE ⊤ V le_top).hom
    ∃ d : Γ(M, U) ⊗[Γ(S, ⊤)] Γ(N, V) ≃+ Γ(PairCover.coeff p q M N, W),
      ∀ s t, d (s ⊗ₜ[Γ(S, ⊤)] t) =
        tile M N (p := p) (q := q) (e.le.trans inf_le_left) (e.le.trans inf_le_right) s t := by
  intro m n
  let i := e.le.trans inf_le_left
  let j := e.le.trans inf_le_right
  let F := (pullback p).obj M
  let : Algebra Γ(S, ⊤) Γ(Y, V) := (b.appLE ⊤ V le_top).hom.toAlgebra
  let : Algebra Γ(S, ⊤) Γ(X, U) := (a.appLE ⊤ U le_top).hom.toAlgebra
  let : Algebra Γ(Y, V) Γ(Z, W) := (q.appLE V W j).hom.toAlgebra
  let : Module Γ(Y, V) Γ(F, W) := Module.compHom _ (algebraMap Γ(Y, V) Γ(Z, W))
  let : Module Γ(S, ⊤) Γ(F, W) := Module.compHom _ (algebraMap Γ(S, ⊤) Γ(Y, V))
  have : IsScalarTower Γ(S, ⊤) Γ(X, U) Γ(M, U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, ⊤) Γ(Y, V) Γ(N, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(Y, V) Γ(Z, W) Γ(F, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower Γ(S, ⊤) Γ(Y, V) Γ(F, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  have h := Scheme.Hom.isBaseChange_pullbackSectionsLEBaseLinear p M H (isAffineOpen_top S)
    hv le_top (UX := U) le_top hu e
  obtain ⟨d, hd⟩ := cancel_tensor (M := Γ(N, V)) _ h
  obtain ⟨g, hg⟩ := second_tensor q F N hv hw j
  refine ⟨(TensorProduct.comm Γ(S, ⊤) Γ(M, U) Γ(N, V)).toAddEquiv.trans
    (d.trans ((TensorProduct.comm Γ(Y, V) Γ(N, V) Γ(F, W)).toAddEquiv.trans g)), ?_⟩
  intro s t
  have h₁ := congrArg (fun z ↦ g (TensorProduct.comm Γ(Y, V) Γ(N, V) Γ(F, W) z)) (hd t s)
  rw [TensorProduct.comm_tmul, hg] at h₁
  erw [Scheme.Hom.pullbackSectionsLEBaseLinear_apply p M H.toCommSq
    (W := ⊤) (W' := V) le_top (UX := U) le_top i j s] at h₁
  exact h₁

end Surfaces.Eff.ProductTrace
