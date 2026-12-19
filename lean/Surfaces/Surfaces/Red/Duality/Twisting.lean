/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Step
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct

/-! # Surjectivity on first cohomology after twisting -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.Serre

universe u

variable {X : Scheme.{u}} {M N P : X.Modules}

abbrev Onto (f : M ⟶ N) := Function.Surjective (cohomologyMapLinear f 1)

theorem Onto.comp {f : M ⟶ N} {g : N ⟶ P} (a : Onto f) (b : Onto g) : Onto (f ≫ g) := by
  rw [Onto, cohomologyMapLinear_comp]
  intro y
  obtain ⟨z, rfl⟩ := b y
  obtain ⟨x, rfl⟩ := a z
  exact ⟨x, rfl⟩

theorem Onto.right {f : M ⟶ N} {g : N ⟶ P} (a : Onto (f ≫ g)) : Onto g := by
  rw [Onto, cohomologyMapLinear_comp] at a
  exact Function.Surjective.of_comp a

theorem onto_iso (f : M ⟶ N) [IsIso f] : Onto f := by
  apply Onto.right (f := inv f)
  rw [IsIso.inv_hom_id, Onto, cohomologyMapLinear_id]
  exact Function.surjective_id

theorem onto_change {A B : X.Modules} (e : A ≅ B) (f : M ⟶ N) :
    Onto (A ◁ f) ↔ Onto (B ◁ f) := by
  have aux {C D : X.Modules} (i : C ≅ D) (h : Onto (C ◁ f)) : Onto (D ◁ f) := by
    have p := h.comp (onto_iso (i.hom ▷ N))
    rw [whisker_exchange] at p
    exact p.right
  exact ⟨aux e, aux e.symm⟩

theorem onto_assoc (A B : X.Modules) (f : M ⟶ N) :
    Onto ((A ⊗ B) ◁ f) ↔ Onto (A ◁ B ◁ f) := by
  constructor
  · intro h
    have p := h.comp (onto_iso (α_ A B N).hom)
    rw [associator_naturality_right] at p
    exact p.right
  · intro h
    have p := h.comp (onto_iso (α_ A B N).inv)
    rw [associator_inv_naturality_right] at p
    exact p.right

/-- Uniformity in the representative allows each prime factor of a section
to be treated in turn. The initial class b can be arbitrary. -/
@[expose] def Good (a : LineBundleClass X) (f : M ⟶ N) : Prop :=
  ∀ b : LineBundleClass X, ∀ᶠ n : ℕ in atTop, ∀ F : InvertibleSheaf X,
    LineBundleClass.mk F = b * a ^ n → Onto (F.obj ◁ f)

variable {a : LineBundleClass X} {f : M ⟶ N} {g : N ⟶ P}

theorem Good.comp (hf : Good a f) (hg : Good a g) : Good a (f ≫ g) := by
  intro b
  filter_upwards [hf b, hg b] with n p q F e
  rw [whiskerLeft_comp]
  exact (p F e).comp (q F e)

theorem Good.right (h : Good a (f ≫ g)) : Good a g := by
  intro b
  filter_upwards [h b] with n p F e
  have step := p F e
  rw [whiskerLeft_comp] at step
  exact step.right

theorem good_iso (a : LineBundleClass X) (f : M ⟶ N) [IsIso f] : Good a f :=
  fun _ ↦ Eventually.of_forall fun _ _ _ ↦ onto_iso _

theorem good_tensor (L : InvertibleSheaf X) : Good a (L.obj ◁ f) ↔ Good a f := by
  constructor
  · intro h b
    filter_upwards [h (b / mk L)] with n p F e
    obtain ⟨G, rep⟩ := mk_surjective (b / mk L * a ^ n)
    have he : mk (G.tensorProduct L) = mk F := by
      rw [mk_tensorProduct, rep, e, mul_right_comm, div_mul_cancel]
    obtain ⟨i⟩ := mk_eq_mk_iff.mp he
    apply (onto_change ((G.tensorProductObjIso L).symm ≪≫ i) f).mp
    exact (onto_assoc _ _ _).mpr (p G rep)
  · intro h b
    filter_upwards [h (b * mk L)] with n p F e
    apply (onto_assoc _ _ _).mp
    exact (onto_change (F.tensorProductObjIso L) f).mp (p _ (by
      rw [mk_tensorProduct, e, mul_right_comm]))

theorem good_mul {I J : X.IdealSheafData} (eff : I.IsEffectiveCartier)
    (hi : Good a I.sheafι) (hj : Good a J.sheafι) : Good a (I * J).sheafι := by
  have tensor : Good a (I.sheaf ◁ J.sheafι) := by
    rw [← eff.toInvertibleSheaf_obj]
    exact (good_tensor _).mpr hj
  apply Good.right (f := I.sheafMul J)
  rw [Scheme.IdealSheafData.sheafMul_sheafι]
  erw [tensorHom_def' I.sheafι J.sheafι, Category.assoc,
    unitors_equal, rightUnitor_naturality]
  exact tensor.comp ((good_iso _ _).comp hi)

end Surfaces.Red.Serre
