/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Descent
public import Surfaces.Red.Models.ExceptionalCurves.FirstKind
public import Surfaces.Red.Models.Resolution.StrictLift

/-! # Absolute contraction and relative minimality -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Surfaces.Red

open RegularSurface

universe u

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Geometric data needed from a projective contraction. The target may
initially be singular at the image point. Only a bound on the number
of generators of its maximal ideal is needed there. -/
structure ContractionMap (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : CodimensionOnePoint X) where
  Y : Scheme.{u}
  over : Y.Over (Spec (.of k))
  integral : IsIntegral Y
  proper : letI := over; IsProper (Y ↘ Spec (.of k))
  ample : ∃ L : LineBundleClass Y, L.IsAmple
  f : X ⟶ Y
  comm : letI := over; f ≫ Y ↘ Spec (.of k) = X ↘ Spec (.of k)
  U : Y.Opens
  complement : (U : Set Y)ᶜ = {f (i : X)}
  fibre : ∀ x : X, f x = f (i : X) → (i : X) ⤳ x
  away : IsIso (f ∣_ U)
  generators : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f (i : X)))).spanFinrank ≤ 2

namespace ContractionMap

variable {i : CodimensionOnePoint X} (B : ContractionMap k i)

instance : B.Y.Over (Spec (.of k)) := B.over
instance : IsIntegral B.Y := B.integral
instance : IsProper (B.Y ↘ Spec (.of k)) := B.proper
instance : B.f.IsOver (Spec (.of k)) := ⟨B.comm⟩
instance : IsIso (B.f ∣_ B.U) := B.away

theorem closed : IsClosed {B.f (i : X)} := by
  rw [← B.complement]
  exact B.U.isOpen.isClosed_compl

theorem fibres (x y : X) (eq : B.f x = B.f y) (ne : x ≠ y) : (i : X) ⤳ x := by
  by_cases hx : B.f x ∈ B.U
  · have hy : B.f y ∈ B.U := eq ▸ hx
    have e : (B.f ∣_ B.U) ⟨x, hx⟩ = (B.f ∣_ B.U) ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe B.f B.U ⟨x, hx⟩).trans
        (eq.trans (morphismRestrict_base_coe B.f B.U ⟨y, hy⟩).symm)
    exact (ne (congrArg Subtype.val ((B.f ∣_ B.U).homeomorph.injective e))).elim
  exact B.fibre x (show B.f x ∈ ({B.f (i : X)} : Set B.Y) by rw [← B.complement]; exact hx)

theorem modification (h : RegularSurface k X) : IsModification B.f := by
  have := h.integral
  have := h.proper
  have : IsProper (B.f ≫ B.Y ↘ Spec (.of k)) := by
    rw [HomIsOver.comp_over]
    infer_instance
  have := IsProper.of_comp B.f (B.Y ↘ Spec (.of k))
  have mem : B.f (genericPoint X) ∈ B.U := by
    by_contra out
    have eq : B.f (genericPoint X) = B.f (i : X) :=
      show B.f (genericPoint X) ∈ ({B.f (i : X)} : Set B.Y) by rw [← B.complement]; exact out
    have e := ((B.fibre _ eq).antisymm (genericPoint_specializes _)).eq
    have one := i.property
    rw [e, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at one
    exact zero_ne_one one
  exact ⟨⟨B.U, B.U.isOpen.dense ⟨_, mem⟩,
    (B.f ⁻¹ᵁ B.U).isOpen.dense ⟨genericPoint X, mem⟩, B.away⟩⟩

theorem regular (h : RegularSurface k X) : RegularSurface k B.Y := by
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := B.modification h
  have dim : topologicalKrullDim B.Y = 2 :=
    ((IsModification.birational B.f).topologicalKrullDim_eq_of_locallyOfFiniteType
      (X ↘ Spec (.of k)) (B.Y ↘ Spec (.of k))).symm.trans h.dimension
  have := isNoetherian_of_finiteType (B.Y ↘ Spec (.of k))
  have reg (y : B.Y) : IsRegularLocalRing (B.Y.presheaf.stalk y) := by
    by_cases mem : y ∈ B.U
    · let a := (inv (B.f ∣_ B.U)) ≫ (B.f ⁻¹ᵁ B.U).ι
      have hr := (isRegularLocalRing_stalk_iff_of_isOpenImmersion a ⟨y, mem⟩).mp (h.regular _)
      exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion B.U.ι ⟨y, mem⟩).mpr hr
    have e : y = B.f (i : X) :=
      show y ∈ ({B.f (i : X)} : Set B.Y) by rw [← B.complement]; exact mem
    subst y
    have eq := coheight_add_height_eq_topologicalKrullDim k (B.f (i : X))
    rw [dim, Scheme.height_of_isClosed B.closed, WithBot.coe_zero, add_zero] at eq
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [ringKrullDim_stalk_eq_coheight, eq]
    exact_mod_cast B.generators
  have : IsRegular B.Y := ⟨reg⟩
  have := Modification.contraction B.f
  refine ⟨inferInstance, dim, reg, inferInstance, B.ample, ?_⟩
  have bij := ConcreteCategory.bijective_of_isIso (B.f.app ⊤)
  apply (bij.of_comp_iff' (baseRingToGlobalSections k B.Y)).mp
  have eq : B.f.app ⊤ ∘ baseRingToGlobalSections k B.Y = baseRingToGlobalSections k X := by
    funext x
    rw [Function.comp_apply, baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
      ← show B.f ≫ B.Y ↘ Spec (.of k) = X ↘ Spec (.of k) from HomIsOver.comp_over,
      Scheme.Hom.comp_appTop]
    rfl
  rw [eq]
  exact h.constants

end ContractionMap

/-- The absolute existence assertion for a single exceptional curve on X.
It makes no reference to any resolution or to its target. -/
@[expose] def Castelnuovo (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    Prop :=
  ∀ i : CodimensionOnePoint X, (prime i).IsExceptionalCurveOfFirstKind →
    Nonempty (ContractionMap k i)

namespace Desingularization

variable {base : Z ⟶ Spec (.of k)} {A : Desingularization base}

/-- Castelnuovo's absolute criterion suffices for the numerical minimality
condition used in the exceptional block calculation. -/
theorem Minimal.exclude_first_kind (minimal : A.Minimal) (contract : Castelnuovo k A.Y)
    (i : CodimensionOnePoint A.Y) (closed : IsClosed {A.σ (i : A.Y)}) :
    ¬ (curveGenus k i = 0 ∧ A.regular.entry i i = -weight k i) := by
  intro bad
  obtain ⟨B⟩ := contract i ((A.regular.first_kind_iff i).mpr bad)
  have := B.modification A.regular
  exact minimal.no_contraction i closed (B.regular A.regular) B.f B.closed B.fibres

variable [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]

local instance (B : Desingularization base) : IsIntegral B.Y := B.regular.integral

/-- Once absolute contraction is available, only the two strict-transform
comparisons are required to build the lift on a minimal resolution. -/
theorem Minimal.strictLift (minimal : A.Minimal) (contract : Castelnuovo k A.Y)
    {K : SchemeWeilDivisor A.Y} (serre : A.regular.SerreTheory K)
    {D M : SchemeWeilDivisor Z}
    (canonical : ∀ j, K (Modification.strictPrime A.σ j) = D j)
    (avoid : ∀ j ∈ M.support, ∃ H : SchemeWeilDivisor A.Y, (∀ i, 0 ≤ H i) ∧
      H (Modification.strictPrime A.σ j) = 0 ∧
      A.regular.pairing H = A.regular.pairing (Modification.strict A.σ M)) :
    let B : Model k := ⟨A.Y, A.over, A.regular, K, serre⟩
    Nonempty (B.StrictLift A.σ D M) :=
  ⟨⟨canonical, avoid, fun i ↦ minimal.exclude_first_kind contract i.val i.property⟩⟩

end Desingularization

end Surfaces.Red
