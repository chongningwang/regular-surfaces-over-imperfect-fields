/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RulingLift

/-! # Strict transforms and blowdowns of exceptional curves

The induced morphism on a strict transform is a modification. Over
the open where the surface morphism is an isomorphism it is a
surjective closed immersion onto a reduced curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification Scheme.IdealSheafData

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] {i : CodimensionOnePoint X} {j : CodimensionOnePoint Y}
  {f : X ⟶ Y}

theorem strict_modification (g : (prime i).subscheme ⟶ (prime j).subscheme)
    [IsProper g] [Surjective g] (fac : (prime i).subschemeι ≫ f = g ≫ (prime j).subschemeι)
    (U : Y.Opens) (mem : (j : Y) ∈ U) [IsIso (f ∣_ U)] : IsModification g := by
  let V := (prime j).subschemeι ⁻¹ᵁ U
  have nv : (V : Set (prime j).subscheme).Nonempty :=
    ⟨genericPoint _, by
      change (prime j).subschemeι (genericPoint _) ∈ U
      rw [show (prime j).subschemeι (genericPoint _) = j from
        subschemeι_genericPoint_vanishingIdeal_closure_singleton _]
      exact mem⟩
  have nw : (g ⁻¹ᵁ V : Set (prime i).subscheme).Nonempty := nv.preimage'
    (by rw [Set.range_eq_univ.mpr g.surjective]; exact Set.subset_univ _)
  refine ⟨⟨V, V.isOpen.dense nv, (g ⁻¹ᵁ V).isOpen.dense nw, ?_⟩⟩
  have : IsClosedImmersion ((g ≫ (prime j).subschemeι) ∣_ U) := by
    rw [← fac, morphismRestrict_comp]
    exact IsClosedImmersion.comp ((prime i).subschemeι ∣_ f ⁻¹ᵁ U) (f ∣_ U)
  rw [morphismRestrict_comp] at this
  have : IsClosedImmersion ((g ∣_ V) ≫ ((prime j).subschemeι ∣_ U)) := this
  have := IsClosedImmersion.of_comp_isClosedImmersion (g ∣_ V) ((prime j).subschemeι ∣_ U)
  have : Surjective (g ∣_ V) := IsZariskiLocalAtTarget.restrict ‹Surjective g› V
  exact isIso_of_isClosedImmersion_of_surjective _

theorem strict_image [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    (h : RegularSurface k X) (s : RegularSurface k Y)
    (f : X ⟶ Y) [IsModification f] [f.IsOver (Spec (.of k))]
    (j : CodimensionOnePoint Y) :
    PrimeImage k f (strictPrime f j) (primeDiv j) := by
  have := h.proper
  have := s.proper
  let i := strictPrime f j
  let _ := curveOver k i
  let _ := curveOver k j
  let p := (prime i).subschemeι ≫ f
  have gen : p (genericPoint _) = j := by
    rw [show p = _ from rfl, Scheme.Hom.comp_apply,
      show (prime i).subschemeι (genericPoint _) = i from
        subschemeι_genericPoint_vanishingIdeal_closure_singleton _]
    exact strictPrime_image f j
  have ker : (prime j).subschemeι.ker ≤ p.ker := by
    rw [ker_subschemeι]
    apply vanishingIdeal_le_ker_of_range_subset
    rintro _ ⟨x, rfl⟩
    have sp := (genericPoint_specializes x).map p.continuous
    rw [gen] at sp
    exact sp.mem_closure
  let g := IsClosedImmersion.lift (prime j).subschemeι p ker
  have fac : p = g ≫ (prime j).subschemeι := (IsClosedImmersion.lift_fac _ _ _).symm
  have over : g.IsOver (Spec (.of k)) := by
    constructor
    change g ≫ (prime j).subschemeι ≫ _ = (prime i).subschemeι ≫ _
    rw [← Category.assoc, ← fac, show p = _ from rfl, Category.assoc, HomIsOver.comp_over]
  have := h.prime_curve i
  have := s.prime_curve j
  have := over_curve_proper g (k := k) HomIsOver.comp_over
  have : IsDominant g := by
    rw [isDominant_iff_genericPoint_eq]
    apply (prime j).subschemeι.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← fac, gen]
    exact (subschemeι_genericPoint_vanishingIdeal_closure_singleton _).symm
  have := surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ j.property
  obtain ⟨U, mem, iso⟩ := iso_near f (j : Y)
  exact .strict j g over (strict_modification g fac U mem) fac

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

theorem cartier_line (h : RegularSurface k X) (D : SchemeWeilDivisor X) :
    let _ := h.integral
    let _ := h.proper
    let _ := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    ∃ Q : Scheme.CartierDivisor X, Q.toWeilDivisor = D ∧ Q.toLineBundleClass = h.line D := by
  intro _ _ _
  have := h.factorial
  obtain ⟨Q, rfl⟩ := toWeilDivisorHom_surjective D
  refine ⟨Q, (toWeilDivisorHom_apply Q).symm, Additive.ofMul.injective ?_⟩
  rw [← h.line_compat, toWeilDivisorHom_apply, weilToLineBundleClassHom_toWeilDivisor]

theorem lift_with_coeff [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    (h : RegularSurface k X) (s : RegularSurface k Y)
    (f : X ⟶ Y) [IsModification f] (D : SchemeWeilDivisor Y) :
    ∃ L, h.line L = pullback f (s.line D) ∧ ∀ j, L (strictPrime f j) = D j := by
  have := h.proper
  have := h.regularScheme
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨Q, eq, rep⟩ := cartier_line s D
  obtain ⟨E, miss, line⟩ := exceptional_part f h Q
  rw [eq, rep] at line
  refine ⟨_, line, fun j ↦ ?_⟩
  rw [Finsupp.add_apply, strict_coeff, miss, add_zero]

namespace ContractionMap

variable (h : RegularSurface k X) (c : Surfaces.Red.ContractionMap k i)

theorem cover [IsIntegral X] [IsModification c.f] [IsNormalScheme c.Y]
    [IsNoetherian c.Y] (j : CodimensionOnePoint X) :
    j = i ∨ ∃ t, strictPrime c.f t = j := by
  by_cases eq : c.f j = c.f i
  · exact .inl ((prime_contains j i).mp ((LinearSystem.prime_mem i j).mpr (c.fibre _ eq)))
  right
  have mem : c.f j ∈ c.U := by
    by_contra n
    apply eq
    change c.f j ∈ ({c.f i} : Set c.Y)
    rw [← c.complement]
    exact n
  let z : (c.f ⁻¹ᵁ c.U).toScheme := ⟨j, mem⟩
  have : IsOpenImmersion ((c.f ⁻¹ᵁ c.U).ι ≫ c.f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have hi : Order.coheight ((c.f ⁻¹ᵁ c.U).ι z) = 1 := j.property
  rw [coheight_eq_of_isOpenImmersion] at hi
  have ht : Order.coheight (c.f (j : X)) = 1 := by
    change Order.coheight (((c.f ⁻¹ᵁ c.U).ι ≫ c.f) z) = 1
    rw [coheight_eq_of_isOpenImmersion]
    exact hi
  let t : CodimensionOnePoint c.Y := ⟨_, ht⟩
  exact ⟨t, (unique_prime c.f t).unique (strictPrime_image _ _) rfl⟩

theorem supported [IsIntegral X] [IsModification c.f] [IsNormalScheme c.Y]
    [IsNoetherian c.Y] {D : SchemeWeilDivisor X}
    (miss : ∀ t, D (strictPrime c.f t) = 0) :
    D = Finsupp.single i (D i) := by
  apply Finsupp.ext
  intro j
  by_cases e : j = i
  · simp [e]
  obtain ⟨t, rfl⟩ := (cover c j).resolve_left e
  rw [miss, Finsupp.single_eq_of_ne e]

theorem blowdown (first : (prime i).IsExceptionalCurveOfFirstKind) :
    ∃ d : Blowdown h (c.regular h) c.f, d.e = i := by
  have := h.integral
  have := c.modification h
  have := (c.regular h).regularScheme
  have := isNoetherian_of_finiteType (c.Y ↘ Spec (.of k))
  refine ⟨⟨i, first, Exceptional.contracted (σ := c.f) ⟨i, c.closed⟩, strictPrime c.f,
    fun j e ↦ Exceptional.outside h (c.Y ↘ Spec (.of k)) (σ := c.f) ⟨i, c.closed⟩ ⟨j, e⟩,
    cover c, strict_image h (c.regular h) c.f, ?_⟩, rfl⟩
  intro t
  obtain ⟨L, line, coeff⟩ := lift_with_coeff h (c.regular h) c.f (primeDiv t)
  let D := L - primeDiv (strictPrime c.f t)
  have eq : D = Finsupp.single i (D i) := by
    apply supported c
    intro j
    by_cases e : j = t
    · subst j
      simp [D, coeff, primeDiv]
    simp [D, coeff, primeDiv, Finsupp.single_eq_of_ne e,
      Finsupp.single_eq_of_ne ((strictPrime c.f).injective.ne e)]
  exact ⟨D i, by rw [← eq, show primeDiv (strictPrime c.f t) + D = L from add_sub_cancel ..]
                 exact line⟩

end ContractionMap

end Surfaces.Eff
