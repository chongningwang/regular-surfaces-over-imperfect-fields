/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ClosedFiber
public import Surfaces.Eff.NormalResolution

/-! # An irreducible Albanese fiber cannot contain an exceptional curve

Multiplicity is allowed. The fiber cycle is a positive multiple of its
unique prime and has zero intersection with that prime.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {S B Y : Scheme.{u}} [S.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B]
  {g : S ⟶ B} [IsDominant g] {i : CodimensionOnePoint S}

theorem irreducible_square (h : RegularSurface k S) (base : g ≫ B ↘ Spec (.of k) = S ↘ Spec (.of k))
    (cl : IsClosed {g (i : S)}) (irr : IsIrreducible (g ⁻¹' {g (i : S)})) :
    h.entry i i = 0 := by
  classical
  obtain ⟨F, M, rep, -, -, supp, -, eq⟩ := closed_fiber h cl irr.isConnected.2
  have point := irr.isGenericPoint_genericPoint (cl.preimage g.continuous)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (eq ▸ point.mem :
    irr.genericPoint ∈ ⋃ j : F.support, ((prime j.val).support : Set S))
  have unique (t : CodimensionOnePoint S) (ht : t ∈ F.support) : t = j.val :=
    (prime_contains t j.val).mp ((LinearSystem.prime_mem _ _).mpr
      (((LinearSystem.prime_mem _ _).mp hj).trans (point.specializes ((supp t).mp ht))))
  have mem := (supp i).mpr rfl
  have single : F = Finsupp.single i (F i) := by
    apply Finsupp.ext
    intro t
    by_cases e : i = t
    · rw [← e, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (Ne.symm e), ← Finsupp.notMem_support_iff]
    exact fun ht ↦ e ((unique i mem).trans (unique t ht).symm)
  have z := flat_vertical h base cl rep
  rw [row, single, h.pairing_single, one_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (Finsupp.mem_support_iff.mp mem)

theorem iso_of_irreducible_fibers [IsAlgClosed k] [IsNormalScheme Y] [IsIntegral Y]
    [IsNoetherian Y] {y : Y ⟶ Spec (.of k)} [IsProper y] (amp : ∃ L : LineBundleClass Y, L.IsAmple)
    {σ : S ⟶ Y} [IsModification σ] (factor : ContractsRationally y σ)
    (h : RegularSurface k S) (w : σ ≫ y = S ↘ Spec (.of k))
    (A : Albanese k S (B ↘ Spec (.of k)) g)
    (irr : ∀ b : B, IsClosed {b} → IsIrreducible (g ⁻¹' {b})) : IsIso σ := by
  have := h.integral
  obtain ⟨b, hb, fac⟩ := factor.descend A.target.noRationalCurves g (A.overBase.trans w.symm)
  have : IsFinite σ := by
    apply finite_of_no_exceptional h
    intro j cl
    have closed : IsClosed {g (j : S)} := by
      rw [← fac, Scheme.Hom.comp_apply]
      have : IsProper (b ≫ B ↘ Spec (.of k)) := by rw [hb]; infer_instance
      have := IsProper.of_comp b (B ↘ Spec (.of k))
      simpa using b.isClosedMap _ cl
    exact (exceptional_neg h amp cl).ne (irreducible_square h A.overBase closed (irr _ closed))
  exact IsModification.isIso_of_isFinite σ

end Surfaces.Eff
