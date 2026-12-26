/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.PureRelations

/-! # The external product of global sections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
open scoped TensorProduct

namespace Surfaces.Eff.ProductTrace

universe u


variable {k : Type u} [Field k]

private theorem expansion {V W I : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Fintype I] (b : Module.Basis I k V) (z : V ⊗[k] W) :
    ∃ t : I → W, z = ∑ i, b i ⊗ₜ[k] t i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨fun i ↦ b.repr x i • y, ?_⟩
    simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
  | add _ _ hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    exact ⟨fun i ↦ s i + t i, by simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

variable {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))] (p : Z ⟶ X) (q : Z ⟶ Y)
  (hp : p ≫ X ↘ Spec (.of k) = Z ↘ Spec (.of k))
  (hq : q ≫ Y ↘ Spec (.of k) = Z ↘ Spec (.of k))

include hp in
private theorem scalar (r : k) :
    p.appTop (baseRingToGlobalSections k X r) = baseRingToGlobalSections k Z r := by
  rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply, ← hp,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

variable (M : X.Modules) (N : Y.Modules)

def pullTop : Γ(M, ⊤) →ₗ[k] Γ((pullback p).obj M, ⊤) where
  toFun := p.pullbackSections M ⊤
  map_add' := (p.pullbackSections M ⊤).map_add
  map_smul' r s := by
    rw [base_smul_globalSections, (p.pullbackSections M ⊤).map_smulₛₗ, RingHom.id_apply]
    refine Eq.trans ?_ (base_smul_globalSections k Z ((pullback p).obj M) r _).symm
    exact congrArg (fun c : Γ(Z, ⊤) ↦ c • (show Γ((pullback p).obj M, ⊤) from
      p.pullbackSections M ⊤ s)) (scalar p hp r)

def productMap :
    Γ(M, ⊤) ⊗[k] Γ(N, ⊤) →ₗ[k] Γ((pullback p).obj M ⊗ (pullback q).obj N, ⊤) :=
  TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun t ↦ tmulRight ((pullback p).obj M) (pullTop q hq N t) (pullTop p hp M s)
          map_add' := fun t u ↦ by rw [map_add, tmulRight_add]
          map_smul' := fun r t ↦ by
            rw [LinearMap.map_smul, RingHom.id_apply, base_smul_globalSections,
              tmulRight_smul, base_smul_globalSections] }
      map_add' := fun s t ↦ by
        ext u
        dsimp
        rw [map_add, map_add]
      map_smul' := fun r s ↦ by
        ext u
        dsimp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk]
        erw [LinearMap.map_smul, base_smul_globalSections, LinearMap.map_smul,
          base_smul_globalSections] }

theorem productMap_tmul (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) :
    productMap p q hp hq M N (s ⊗ₜ[k] t) =
      tmulRight ((pullback p).obj M) (q.pullbackSections N ⊤ t) (p.pullbackSections M ⊤ s) :=
  by rw [productMap, TensorProduct.lift.tmul]; rfl

theorem productMap_injective {a : X ⟶ Spec (.of k)} {d : Y ⟶ Spec (.of k)}
    (H : IsPullback p q a d) [IsProper a] (ha : X ↘ Spec (.of k) = a)
    [M.IsQuasicoherent] [Module.Finite k Γ(M, ⊤)] (Q : InvertibleSheaf Y) :
    Function.Injective (productMap p q hp hq M Q.obj) := by
  let b := Module.Free.chooseBasis k Γ(M, ⊤)
  let _ : Fintype (Module.Free.ChooseBasisIndex k Γ(M, ⊤)) := Fintype.ofFinite _
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨t, rfl⟩ := expansion b z
  rw [map_sum] at hz
  simp only [productMap_tmul] at hz
  have h := independent_products H ha M b Q t hz
  simp only [h, TensorProduct.tmul_zero, Finset.sum_const_zero]

end Surfaces.Eff.ProductTrace
