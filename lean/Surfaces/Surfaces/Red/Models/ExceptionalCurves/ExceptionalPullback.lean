/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.ExceptionalCurves.Transverse
public import Surfaces.Red.Models.Resolution.Cartier
public import Surfaces.Red.Intersection.Image

/-! # Effective exceptional parts of total transforms -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Exceptional

open RegularSurface

universe u

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {σ : X ⟶ Z}

open Modification AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable [IsModification σ]

/-- A prime with closed image factors through a one-point scheme. -/
theorem contracted (i : Vertex σ) : Contracted σ i.val := by
  let f := (prime i.val).subschemeι ≫ σ
  have cl : IsClosed {f (genericPoint (prime i.val).subscheme)} := by
    simp only [f, Scheme.Hom.comp_apply, prime,
      subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    exact i.property
  refine ⟨f.image, f.toImage, f.imageι, f.toImage_imageι.symm, f.toImage (genericPoint _), ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := f.toImage_surjective_of_isClosed_range f.isClosedMap.isClosed_range y
  have e : f x = f (genericPoint _) :=
    ((genericPoint_specializes x).map f.continuous).mem_closed cl rfl
  apply specializes_of_eq
  apply f.imageι.isClosedEmbedding.injective
  simpa only [← Scheme.Hom.comp_apply, f.toImage_imageι] using e

variable [IsIntegral X] [IsNoetherian X] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]

omit [AlgebraicGeometry.IsNoetherian X] in
/-- Effectivity follows from regularity of the local equations under pullback. -/
theorem pullback_effective {Q : Scheme.CartierDivisor Z} {P : Scheme.CartierDivisor X}
    (hp : IsCartierPullback σ Q P) (eff : 0 ≤ Q.toWeilDivisor) : P.IsEffective := by
  apply isEffective_iff_exists.mpr
  intro x
  obtain ⟨a, ha, b, hb⟩ := isEffective_iff_exists.mp
    ((isEffective_iff_toWeilDivisor_nonneg Q).mpr eff) (σ x)
  refine ⟨_, hp x a ha, σ.stalkMap x b, ?_⟩
  exact (σ.functionFieldMap_algebraMap_stalk x b).symm.trans (congrArg σ.functionFieldMap.hom hb)

variable {l : Type u} [Field l] (q : Z ⟶ Spec (.of l)) [LocallyOfFiniteType q]

include q h in
omit [AlgebraicGeometry.IsNoetherian X] in
theorem outside (i : Vertex σ) : i.val ∉ Set.range (strictPrime σ) := by
  have := h.proper
  let _ : Z.Over (Spec (.of l)) := ⟨q⟩
  have : LocallyOfFiniteType (Z ↘ Spec (.of l)) := ‹LocallyOfFiniteType q›
  have dim := ((IsModification.birational σ).topologicalKrullDim_eq_of_locallyOfFiniteType
    (σ ≫ q) q).symm.trans h.dimension
  rintro ⟨j, e⟩
  have cl := i.property
  rw [← e, strictPrime_image] at cl
  have eq := coheight_add_height_eq_topologicalKrullDim l (j : Z)
  rw [dim, j.property, Scheme.height_of_isClosed cl] at eq
  norm_num at eq

/-- Only the indicated moving prime survives away from the exceptional locus. -/
theorem exceptional_difference (a : CodimensionOnePoint Z)
    (P : Scheme.CartierDivisor X) (n : ℕ)
    (coeff : ∀ j, P.toWeilDivisor (strictPrime σ j) =
      (n • Finsupp.single a (1 : ℤ)) j)
    (eff : 0 ≤ P.toWeilDivisor) :
    let E := P.toWeilDivisor - Finsupp.single (strictPrime σ a) (n : ℤ)
    0 ≤ E ∧ ∀ j, E (strictPrime σ j) = 0 := by
  intro E
  have zero (j) : E (strictPrime σ j) = 0 := by
    by_cases e : j = a
    · subst j
      simp [E, coeff]
    simp [E, coeff, Finsupp.single_eq_of_ne e,
      Finsupp.single_eq_of_ne ((strictPrime σ).injective.ne e)]
  refine ⟨Finsupp.le_def.mpr ?_, zero⟩
  intro i
  by_cases e : i = strictPrime σ a
  · rw [e, zero, Finsupp.zero_apply]
  rw [show E = _ from rfl, Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
  exact eff i

/-- For the construction it suffices for each prime downstairs to have some
positive Cartier multiple. The normalized height-one model supplies p. -/
@[expose] def CartierMultiples (Z : Scheme.{u}) [IsIntegral Z] [IsNoetherian Z] : Prop :=
  ∀ a : CodimensionOnePoint Z, ∃ (n : ℕ) (Q : Scheme.CartierDivisor Z),
    0 < n ∧ Q.toWeilDivisor = n • Finsupp.single a 1

include q in
omit [AlgebraicGeometry.IsNoetherian X] in
/-- Pull back a multiple of the image of a prime meeting t. The exceptional
part meets t strictly negatively and every contracted prime nonpositively. -/
theorem cycle_divisor (cart : CartierMultiples Z) (t : Vertex σ) :
    ∃ E : SchemeWeilDivisor X, Supported σ E ∧ 0 ≤ E ∧
      (∀ i : Vertex σ, row h i.val E ≤ 0) ∧ row h t.val E < 0 := by
  have := h.proper
  have := h.regularScheme
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨j, nc, meet⟩ := meeting_prime h t
  have mem : j ∈ Set.range (strictPrime σ) :=
    by_contra fun out ↦ nc (closed_of_not_strict σ q h.dimension j out)
  obtain ⟨a, rfl⟩ := mem
  obtain ⟨n, Q, pos, eq⟩ := cart a
  obtain ⟨P, pull, rep, _⟩ := cartier_pullback σ Q
  have eff : 0 ≤ Q.toWeilDivisor := by
    rw [eq]
    exact smul_nonneg (Nat.zero_le _) (Finsupp.single_nonneg.mpr zero_le_one)
  have co (j) := (strict_coefficient σ pull j).trans (DFunLike.congr_fun eq j)
  have pe := (isEffective_iff_toWeilDivisor_nonneg P).mp (pullback_effective pull eff)
  obtain ⟨nonneg, miss⟩ := exceptional_difference a P n co pe
  let E := P.toWeilDivisor - Finsupp.single (strictPrime σ a) (n : ℤ)
  have supp : Supported σ E := by
    intro i hi
    apply closed_of_not_strict σ q h.dimension
    rintro ⟨b, rfl⟩
    exact Finsupp.mem_support_iff.mp hi (miss b)
  have line : h.line P.toWeilDivisor = LineBundleClass.pullback σ Q.toLineBundleClass := by
    have := h.factorial
    apply Additive.ofMul.injective
    rw [← h.line_compat, weilToLineBundleClassHom_toWeilDivisor, rep]
  have formula (i : Vertex σ) : row h i.val E = -((n : ℤ) * h.entry i.val (strictPrime σ a)) := by
    unfold E
    rw [map_sub, (contracted i).zero line, row, pairing_single, one_mul, zero_sub]
  refine ⟨E, supp, nonneg, fun i ↦ ?_, ?_⟩
  · rw [formula]
    have ne : i.val ≠ strictPrime σ a := fun e ↦ outside h q i ⟨a, e.symm⟩
    exact neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) (h.entry_facts ne).2)
  rw [formula]
  exact neg_neg_of_pos (mul_pos (by exact_mod_cast pos) meet)

end Surfaces.Red.Exceptional
