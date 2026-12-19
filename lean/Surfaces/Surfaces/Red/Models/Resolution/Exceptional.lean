/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Contractions.Run
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-! # The exceptional primes of a regular modification -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Red

open RegularSurface

universe u

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

omit [Y.Over (Spec (.of k))] in
theorem RegularSurface.prime_not_closed (h : RegularSurface k X) (i : CodimensionOnePoint X) :
    ¬ IsClosed {(i : X)} := by
  intro cl
  have := h.integral
  have := h.proper
  have eq := coheight_add_height_eq_topologicalKrullDim k (i : X)
  rw [h.dimension, i.property, Scheme.height_of_isClosed cl] at eq
  norm_num at eq

omit [Y.Over (Spec (.of k))] in
/-- A modification can send only finitely many prime divisors to closed points. -/
theorem finite_exceptional (h : RegularSurface k X) (σ : X ⟶ Z) [IsModification σ] :
    {i : CodimensionOnePoint X | IsClosed {σ (i : X)}}.Finite := by
  have := h.integral
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨U, _, dense, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := σ)
  have : Nonempty (σ ⁻¹ᵁ U) := dense.nonempty.to_subtype
  refine (CodimensionOnePoint.finite_setOfPred_notMem (σ ⁻¹ᵁ U)).subset ?_
  intro i cl mem
  change IsClosed {σ (i : X)} at cl
  apply h.prime_not_closed i
  have eq : σ ⁻¹' {σ (i : X)} = {(i : X)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun e ↦ ?_, congrArg σ⟩
    have hy : y ∈ σ ⁻¹ᵁ U := show σ y ∈ U from e.symm ▸ (show σ (i : X) ∈ U from mem)
    have eq : (σ ∣_ U) ⟨y, hy⟩ = (σ ∣_ U) ⟨i, mem⟩ := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe σ U ⟨y, hy⟩).trans
        (e.trans (morphismRestrict_base_coe σ U ⟨i, mem⟩).symm)
    exact congrArg Subtype.val ((σ ∣_ U).homeomorph.injective eq)
  exact eq ▸ cl.preimage σ.continuous

theorem PrimeImage.generic {f : X ⟶ Y} {i : CodimensionOnePoint X}
    {j : CodimensionOnePoint Y} (h : PrimeImage k f i (Finsupp.single j 1)) :
    f (i : X) = (j : Y) := by
  generalize eq : (Finsupp.single j 1 : SchemeWeilDivisor Y) = D at h
  cases h with
  | contracted c => simp at eq
  | strict t g over modif comm =>
    have e : j = t := by
      by_contra ne
      have e := DFunLike.congr_fun eq j
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ne] at e
      contradiction
    subst t
    have h := congrArg (fun l : (prime i).subscheme ⟶ Y ↦ l (genericPoint (prime i).subscheme)) comm
    simp only [Scheme.Hom.comp_apply, Scheme.Hom.genericPoint_eq_of_isDominant, prime,
      subschemeι_genericPoint_vanishingIdeal_closure_singleton] at h
    exact h

end Surfaces.Red
