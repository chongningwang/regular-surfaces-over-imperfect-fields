/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Exceptional
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Minimizing a resolution over a fixed target -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red

open RegularSurface

universe u

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]

theorem prime_of_dimension_two (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsIntegral X]
    (dim : topologicalKrullDim X = 2) {x : X} (ng : x ≠ genericPoint X)
    (nc : ¬ IsClosed {x}) : Order.coheight x = 1 := by
  have hm : ¬ IsMin x := by
    intro m
    apply nc
    have e : closure {x} = {x} := by
      refine Set.Subset.antisymm ?_ subset_closure
      intro y hy
      have le : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
      exact ((Scheme.le_iff_specializes.mp (m le)).antisymm
        (Scheme.le_iff_specializes.mp le)).eq
    exact e ▸ isClosed_closure
  have mx : ¬ IsMax x := fun m ↦ ng (Scheme.eq_genericPoint_of_isMax m)
  have hc : 1 ≤ Order.coheight x :=
    le_of_not_gt (fun lt ↦ mx (Order.coheight_eq_zero.mp (Order.lt_one_iff.mp lt)))
  have ht : 1 ≤ Order.height x :=
    le_of_not_gt (fun lt ↦ hm (Order.height_eq_zero.mp (Order.lt_one_iff.mp lt)))
  have eq := coheight_add_height_eq_topologicalKrullDim k x
  rw [dim] at eq
  have e : Order.coheight x + Order.height x = 2 := WithBot.coe_eq_coe.mp eq
  have le := (add_le_add_right ht (Order.coheight x)).trans e.le
  exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp le) hc

theorem RegularSurface.prime_of_not_closed (h : RegularSurface k X) [IsIntegral X]
    {x : X} (ng : x ≠ genericPoint X) (nc : ¬ IsClosed {x}) : Order.coheight x = 1 := by
  have := h.proper
  exact prime_of_dimension_two k h.dimension ng nc

private theorem finite_closed [IsNoetherian X] {S : Set X} (cl : IsClosed S)
    (pts : ∀ x ∈ S, IsClosed {x}) : S.Finite := by
  obtain ⟨T, fin, closed, irr, rfl⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible cl
  apply fin.sUnion
  intro t ht
  have g := (irr t ht).isGenericPoint_genericPoint (closed t ht)
  have c := pts _ (Set.mem_sUnion_of_mem g.mem ht)
  rw [← show closure _ = t from g, c.closure_eq]
  exact Set.finite_singleton _

private theorem map_closed (f : X ⟶ Y) [IsProper f] {x : X} (cl : IsClosed {x}) :
    IsClosed {f x} := by simpa using f.isClosedMap _ cl

/-- A regular surface modification without contracted primes has finite fibers. -/
theorem finite_of_no_exceptional (h : RegularSurface k X) (f : X ⟶ Y) [IsModification f]
    (none : ∀ i : CodimensionOnePoint X, ¬ IsClosed {f (i : X)}) : IsFinite f := by
  have := h.integral
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨U, _, dense, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  have : Nonempty (f ⁻¹ᵁ U) := dense.nonempty.to_subtype
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases mem : y ∈ U
  · apply Set.Subsingleton.finite
    intro a ha b hb
    change f a = y at ha
    change f b = y at hb
    have ma : a ∈ f ⁻¹ᵁ U := show f a ∈ U from ha.symm ▸ mem
    have mb : b ∈ f ⁻¹ᵁ U := show f b ∈ U from hb.symm ▸ mem
    have eq : (f ∣_ U) ⟨a, ma⟩ = (f ∣_ U) ⟨b, mb⟩ := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe f U ⟨a, ma⟩).trans
        ((ha.trans hb.symm).trans (morphismRestrict_base_coe f U ⟨b, mb⟩).symm)
    exact congrArg Subtype.val ((f ∣_ U).homeomorph.injective eq)
  have out (x : X) (e : f x = y) : x ∉ f ⁻¹ᵁ U := fun m ↦ mem (e ▸ (show f x ∈ U from m))
  have ng (x : X) (e : f x = y) : x ≠ genericPoint X :=
    fun g ↦ out x e (g.symm ▸ Scheme.genericPoint_mem (f ⁻¹ᵁ U))
  by_cases cl : IsClosed {y}
  · apply finite_closed (cl.preimage f.continuous)
    intro x hx
    by_contra nc
    apply none ⟨x, h.prime_of_not_closed (ng x hx) nc⟩
    change IsClosed {f x}
    rwa [show f x = y from hx]
  refine ((CodimensionOnePoint.finite_setOfPred_notMem (f ⁻¹ᵁ U)).image
    (fun i : CodimensionOnePoint X ↦ (i : X))).subset ?_
  intro x hx
  have nc : ¬ IsClosed {x} := fun c ↦ cl (by
    rw [← show f x = y from hx]
    exact map_closed f c)
  exact ⟨⟨x, h.prime_of_not_closed (ng x hx) nc⟩, out x hx, rfl⟩

variable [Y.Over (Spec (.of k))]

theorem exists_exceptional (h : RegularSurface k X) (h' : RegularSurface k Y)
    (f : X ⟶ Y) [IsModification f] (ne : ¬ IsIso f) :
    ∃ i : CodimensionOnePoint X, IsClosed {f (i : X)} := by
  by_contra! none
  have := h.integral
  have := h'.integral
  have := h'.regularScheme
  have := finite_of_no_exceptional h f none
  exact ne (IsModification.isIso_of_isFinite f)

/-- The exceptional curves over the original target, counted without multiplicity. -/
def exceptionalCount (σ : X ⟶ Z) : ℕ :=
  Nat.card {i : CodimensionOnePoint X // IsClosed {σ (i : X)}}

theorem exceptionalCount_lt (h : RegularSurface k X) (h' : RegularSurface k Y)
    (σ : X ⟶ Z) (τ : Y ⟶ Z) [IsModification σ] [IsModification τ]
    (f : X ⟶ Y) [IsModification f] (comm : f ≫ τ = σ) (ne : ¬ IsIso f) :
    exceptionalCount τ < exceptionalCount σ := by
  have := h.integral
  have := h'.integral
  have sur : Function.Surjective f := by
    rw [← Set.range_eq_univ, ← f.isClosedMap.isClosed_range.closure_eq]
    exact (IsDominant.denseRange (f := f)).closure_range
  let E := {i : CodimensionOnePoint X | IsClosed {σ (i : X)}}
  let F := {j : CodimensionOnePoint Y | IsClosed {τ (j : Y)}}
  have lift (j : F) : ∃ i : E, f (i.val : X) = (j.val : Y) := by
    obtain ⟨x, eq⟩ := sur (j.val : Y)
    have nc : ¬ IsClosed {x} := fun cl ↦ h'.prime_not_closed j.val (eq ▸ map_closed f cl)
    have ng : x ≠ genericPoint X := by
      intro e
      rw [e, f.genericPoint_eq_of_isDominant] at eq
      have ht := j.val.property
      rw [← eq, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at ht
      contradiction
    have cl : IsClosed {σ x} := by
      rw [← comm, Scheme.Hom.comp_apply, eq]
      exact j.property
    exact ⟨⟨⟨x, h.prime_of_not_closed ng nc⟩, cl⟩, eq⟩
  choose l hl using lift
  have : Fintype E := (finite_exceptional h σ).fintype
  have : Fintype F := (finite_exceptional h' τ).fintype
  change Nat.card F < Nat.card E
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective l
  · intro a b eq
    apply Subtype.ext
    apply Subtype.ext
    rw [← hl a, ← hl b, eq]
  intro full
  obtain ⟨i, cl⟩ := exists_exceptional h h' f ne
  have mem : i ∈ E := by
    change IsClosed {σ (i : X)}
    rw [← comm, Scheme.Hom.comp_apply]
    exact map_closed τ cl
  obtain ⟨j, eq⟩ := full ⟨i, mem⟩
  have e := hl j
  rw [eq] at e
  exact h'.prime_not_closed j.val (e ▸ cl)

/-- Every morphism between resolutions over the target is a modification. -/
theorem modification_of_triangle (f : X ⟶ Y) (τ : Y ⟶ Z)
    [a : IsModification (f ≫ τ)] [b : IsModification τ] : IsModification f := by
  have := IsProper.of_comp f τ
  constructor
  obtain ⟨U, hu, _, iu⟩ := a.exists_isIso_morphismRestrict
  obtain ⟨V, hv, _, iv⟩ := b.exists_isIso_morphismRestrict
  let W := U ⊓ V
  have hw : Dense (W : Set Z) := hu.inter_of_isOpen_left hv U.isOpen
  refine ⟨τ ⁻¹ᵁ W, b.dense_preimage hw, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_preimage]
    exact a.dense_preimage hw
  have i : IsIso ((f ≫ τ) ∣_ W) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) iu inf_le_left
  have : IsIso (τ ∣_ W) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) iv inf_le_right
  have : IsIso ((f ∣_ τ ⁻¹ᵁ W) ≫ (τ ∣_ W)) := by
    rw [← morphismRestrict_comp]
    exact i
  exact IsIso.of_isIso_comp_right _ (τ ∣_ W)

/-- A regular projective resolution with the indicated field of constants. -/
structure Desingularization (base : Z ⟶ Spec (.of k)) where
  Y : Scheme.{u}
  over : Y.Over (Spec (.of k))
  regular : letI := over; RegularSurface k Y
  σ : Y ⟶ Z
  modification : IsModification σ
  comm : letI := over; σ ≫ base = Y ↘ Spec (.of k)

namespace Desingularization

variable {base : Z ⟶ Spec (.of k)}

instance (A : Desingularization base) : A.Y.Over (Spec (.of k)) := A.over
instance (A : Desingularization base) : IsModification A.σ := A.modification

/-- Relative minimality among regular resolutions of the fixed surface. -/
@[expose] def Minimal (A : Desingularization base) : Prop :=
  ∀ (B : Desingularization base) (f : A.Y ⟶ B.Y), f ≫ B.σ = A.σ → IsIso f

theorem exists_minimal (A : Desingularization base) :
    ∃ (B : Desingularization base) (f : A.Y ⟶ B.Y), f ≫ B.σ = A.σ ∧ B.Minimal := by
  classical
  let P (n : ℕ) := ∃ (B : Desingularization base) (f : A.Y ⟶ B.Y),
    f ≫ B.σ = A.σ ∧ exceptionalCount B.σ = n
  have ex : ∃ n, P n := ⟨_, A, 𝟙 _, Category.id_comp _, rfl⟩
  obtain ⟨B, f, hf, e⟩ := Nat.find_spec ex
  refine ⟨B, f, hf, ?_⟩
  intro C g hg
  by_contra ne
  have : IsModification (g ≫ C.σ) := hg.symm ▸ B.modification
  have := modification_of_triangle g C.σ
  have lt := exceptionalCount_lt B.regular C.regular B.σ C.σ g hg ne
  rw [e] at lt
  exact Nat.find_min ex lt ⟨C, f ≫ g, by rw [Category.assoc, hg, hf], rfl⟩

end Desingularization

end Surfaces.Red
