/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.ClassGroups.GenericClasses
public import TauCeti.RingTheory.ClassGroup.RelNorm

/-! # Descent of the curve input through odd degree covers -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace Surfaces.Red.Kummer

universe u

/-- Odd degree extensions detect finiteness of ideal classes modulo squares.
Extension followed by norm acts by the rank, which is one modulo two. -/
theorem curve_classes_of_odd_cover (B C : Type u) [CommRing B] [CommRing C]
    [IsDedekindDomain B] [IsDedekindDomain C] [Algebra B C] [Module.Finite B C]
    [Module.IsTorsionFree B C] (odd : Odd (Module.finrank B C))
    (fin : Finite (ClassGroup C ⧸ (powMonoidHom (α := ClassGroup C) 2).range)) :
    Finite (ClassGroup B ⧸ (powMonoidHom (α := ClassGroup B) 2).range) := by
  obtain ⟨m, hm⟩ := odd.exists_bit1
  obtain ⟨s, fs, rep⟩ := power_representatives 2 fin
  let N : ClassGroup C →* ClassGroup B := ClassGroup.relNorm B
  apply finite_squares_iff.mpr
  refine ⟨(fun a ↦ Additive.ofMul (N a)) '' s, fs.image _, fun x ↦ ?_⟩
  obtain ⟨a, ha, y, eq⟩ := rep (ClassGroup.extendedHom B C x.toMul)
  have norm : x.toMul ^ Module.finrank B C = N a * N y ^ 2 := by
    rw [← ClassGroup.relNorm_extendedHom (S := C), eq, map_mul, map_pow]
  refine ⟨_, ⟨a, ha, rfl⟩, Additive.ofMul (N y / x.toMul ^ m), ?_⟩
  apply Additive.toMul.injective
  change x.toMul = N a * (N y / x.toMul ^ m) ^ 2
  rw [div_pow, ← mul_div_assoc, ← norm, hm, pow_add, pow_one, mul_comm 2 m,
    pow_mul, mul_comm, mul_div_cancel_right]

/-- An odd degree finite cover with principal ideals suffices on the generic curve. -/
theorem GoodPencil.finite_of_odd_pid_cover {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsDomain A] [IsRegularRing A]
    {t : A} (ht : GoodPencil k t) (dim : ringKrullDim A ≤ 2)
    (C : Type u) [CommRing C] [IsDomain C] [IsPrincipalIdealRing C]
    [Algebra (GenericRing k t) C] [Module.Finite (GenericRing k t) C]
    [Module.IsTorsionFree (GenericRing k t) C] (odd : Odd (Module.finrank (GenericRing k t) C)) :
    Finite (CommRing.Pic A ⧸ (powMonoidHom (α := CommRing.Pic A) 2).range) := by
  have := generic_dedekind ht.1 dim
  exact (ht.classGroup_iff dim).mpr (curve_classes_of_odd_cover _ C odd inferInstance)

end Surfaces.Red.Kummer
