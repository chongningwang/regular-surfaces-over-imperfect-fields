/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DiagonalCohomology
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack

/-! # Expansion of sections in the characters of μₙ -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped TensorProduct CategoryTheory.MonObj

namespace Surfaces.Eff.Mu

universe u

variable {k : Type u} [Field k] {n : ℕ} [NeZero n]

abbrev Index (n : ℕ) := Multiplicative (ZMod n)

private theorem tensor_basis {I : Type} {V : Type u} [Fintype I] [AddCommGroup V] [Module k V]
    {W : Type u} [AddCommGroup W] [Module k W] (b : Module.Basis I k W) :
    Function.Bijective (fun v : I → V ↦ ∑ i, b i ⊗ₜ[k] v i) := by
  classical
  constructor
  · intro v w e
    funext i
    have h := congrArg (fun z ↦ TensorProduct.lid k V ((b.coord i).rTensor V z)) e
    simpa [map_sum, Module.Basis.coord_apply, Finsupp.single_apply] using h
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul w v =>
      refine ⟨fun i ↦ b.repr w i • v, ?_⟩
      simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    | add a b ha hb =>
      obtain ⟨v, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      exact ⟨fun i ↦ v i + w i, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

theorem basis_pow (i : Index n) :
    (MonoidAlgebra.basis (Index n) k) i = (coord k n).val ^ i.toAdd.val := by
  change _ = (MonoidAlgebra.of k (Index n) (Multiplicative.ofAdd 1)) ^ i.toAdd.val
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val,
    MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]
  rfl

variable (T : Over (Spec (.of k)))

theorem expand [CompactSpace T.left] [QuasiSeparatedSpace T.left]
    (M : T.left.Modules) [M.IsQuasicoherent] (n : ℕ) [NeZero n] :
    let s := fst (group k n) T
    let x := snd (group k n) T
    Function.Bijective (fun v : Index n → Γ(M, ⊤) ↦
      ∑ i, (value s).val ^ i.toAdd.val •
        (show Γ((pullback x.left).obj M, ⊤) from x.left.pullbackSections M ⊤ (v i))) := by
  intro s x
  let _ : T.left.Over (Spec (.of k)) := ⟨T.hom⟩
  let _ : (group k n ⊗ T).left.Over (Spec (.of (Ring k n))) := ⟨s.left⟩
  have sq : IsPullback x.left ((group k n ⊗ T).left ↘ Spec (.of (Ring k n)))
      (T.left ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k (Ring k n)))) :=
    (IsPullback.of_hasPullback (group k n).hom T.hom).flip
  let B := cohomologyBaseChangeLinearEquiv sq M 0
  let C := cohomologyZeroLinearEquiv ((pullback x.left).obj M)
  let E := Equiv.piCongrRight (fun _ : Index n ↦ (cohomologyZeroLinearEquiv M).symm.toEquiv)
  have bij := C.bijective.comp (B.bijective.comp
    ((tensor_basis (V := Cohomology M 0) (MonoidAlgebra.basis (Index n) k)).comp E.bijective))
  have transfer {A B : Type u} {f g : A → B} (b : Function.Bijective f)
      (e : ∀ a, f a = g a) : Function.Bijective g := funext e ▸ b
  refine transfer bij ?_
  intro v
  simp only [Function.comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have eq : baseRingToGlobalSections (Ring k n) (group k n ⊗ T).left (coord k n).val =
      (value s).val := by
    have e : coord k n = specUnit (Ring k n) (tautological k n) :=
      ((specUnit (Ring k n)).apply_symm_apply _).symm
    rw [e, baseRingToGlobalSections_apply]
    exact ConcreteCategory.congr_hom ((Scheme.ΓSpecIso (.of (Ring k n))).hom_inv_id_assoc
      s.left.appTop) (tautological k n).val
  rw [basis_pow, show B _ = _ from cohomologyBaseChangeLinearEquiv_tmul sq M 0 _ (E v i),
    base_smul_cohomology, map_pow, eq, _root_.map_smul]
  have h : cohomologyZeroEquiv M (E v i) = v i := by
    rw [← cohomologyZeroLinearEquiv_apply]
    exact (cohomologyZeroLinearEquiv M).apply_symm_apply _
  rw [show C _ = _ from cohomologyZeroLinearEquiv_apply _ _,
    Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback, h]

end Surfaces.Eff.Mu
