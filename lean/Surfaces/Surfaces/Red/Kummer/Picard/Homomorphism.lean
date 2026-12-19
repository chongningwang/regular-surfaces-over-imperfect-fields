/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Picard.Tensor
public import Surfaces.Red.Kummer.Etale.Geometric

/-! # The Picard homomorphism and its remaining descent condition -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme
open TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Kummer

universe u

variable (S : Scheme.{u})

/-- Tensor product corresponds to addition of the cohomology classes of frames. -/
theorem frameClass_mul (x y : LineBundleClass S) :
    frameClass S (x * y) = frameClass S x + frameClass S y := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective x
  obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective y
  rw [← LineBundleClass.mk_tensorProduct]
  simp only [frameClass, Function.comp_apply, LineBundleClass.frameTorsorClass_mk]
  exact torsorEquiv_pair S _ _ _ (pair L K) (pair_map L K) (pair_smul L K)

/-- The frame construction as a homomorphism into multiplicatively written H¹. -/
def picardHom : LineBundleClass S →* Multiplicative (H1 S) where
  toFun x := Multiplicative.ofAdd (frameClass S x)
  map_one' := congrArg Multiplicative.ofAdd (frameClass_one S)
  map_mul' x y := congrArg Multiplicative.ofAdd (frameClass_mul S x y)

theorem picardHom_injective : Function.Injective (picardHom S) :=
  Multiplicative.ofAdd.injective.comp (frameClass_injective S)

/-- Effectivity for the ordinary units torsors on the big étale site of `S`. -/
@[expose] def FrameDescent : Prop :=
  ∀ P : Torsor (scalars S), ∃ L : InvertibleSheaf S,
    Nonempty (Modules.frameTorsor L.obj etale_le_fpqc zariskiTopology_le_etaleTopology ≅ P)

theorem picardHom_surjective_of_descent (h : FrameDescent S) :
    Function.Surjective (picardHom S) :=
  Multiplicative.ofAdd.surjective.comp ((frameClass_surjective_iff S).mpr h)

/-- Descent of frame torsors suffices for the Picard comparison. -/
@[expose] def picardComparison (h : FrameDescent S) : PicardComparison S :=
  MulEquiv.ofBijective (picardHom S)
    ⟨picardHom_injective S, picardHom_surjective_of_descent S h⟩

end Surfaces.Red.Kummer
