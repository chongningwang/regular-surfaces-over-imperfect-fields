/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PositiveImage
public import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
public import Surfaces.Red.Intersection.DetectDegree

/-! # Degrees on strict transforms over integral extensions

A prime on a resolution which is not contracted dominates a prime on
the original regular surface. Its degree detects the sign of a pulled
back line, even for infinite scalar extensions.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.IdealSheafData

variable {k F : Type u} [Field k] [Field F] {X S Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [S.Over (Spec (.of F))] (h : RegularSurface k X) (s : RegularSurface F S)
  {q : S ⟶ X} {i : CodimensionOnePoint S} {j : CodimensionOnePoint X}

theorem line_neg (D : SchemeWeilDivisor X) : h.line (-D) = (h.line D)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.line_add, neg_add_cancel, h.line_zero]

theorem onPrime_generic {P : Scheme.{u}} (f : S ⟶ P) (i : CodimensionOnePoint S) :
    onPrime f i (genericPoint _) = f i := by
  rw [onPrime, Scheme.Hom.comp_apply,
    show (prime i).subschemeι (genericPoint _) = i from
      subschemeι_genericPoint_vanishingIdeal_closure_singleton _]

theorem prime_factor (q : S ⟶ X) (ij : q i = j) :
    ∃ g : (prime i).subscheme ⟶ (prime j).subscheme,
      onPrime q i = g ≫ (prime j).subschemeι ∧ g (genericPoint _) = genericPoint _ := by
  have gen := (onPrime_generic q i).trans ij
  have ker : (prime j).subschemeι.ker ≤ (onPrime q i).ker := by
    rw [ker_subschemeι]
    apply vanishingIdeal_le_ker_of_range_subset
    rintro _ ⟨x, rfl⟩
    have sp := (genericPoint_specializes x).map (onPrime q i).continuous
    rw [gen] at sp
    exact sp.mem_closure
  let g := IsClosedImmersion.lift (prime j).subschemeι (onPrime q i) ker
  have fac : onPrime q i = g ≫ (prime j).subschemeι := (IsClosedImmersion.lift_fac _ _ _).symm
  refine ⟨g, fac, ?_⟩
  apply (prime j).subschemeι.isClosedEmbedding.injective
  rw [← Scheme.Hom.comp_apply, ← fac, gen]
  exact (subschemeι_genericPoint_vanishingIdeal_closure_singleton _).symm

theorem degree_positive (D : SchemeWeilDivisor X) (E : SchemeWeilDivisor S)
    (eq : s.line E = pullback q (h.line D)) (ij : q i = j)
    [IsAffineHom (onPrime q i)] (pos : 0 < row h j D) : 0 < row s i E := by
  obtain ⟨g, fac, dom⟩ := prime_factor q ij
  have : IsAffineHom (g ≫ (prime j).subschemeι) := fac ▸ ‹IsAffineHom (onPrime q i)›
  have := IsAffineHom.of_comp g (prime j).subschemeι
  let _ := curveOver k j
  let _ := curveOver F i
  have := h.prime_curve j
  have := s.prime_curve i
  obtain ⟨a, amp⟩ := h.ample
  rw [row, h.pairing_eq_degree] at pos
  rw [row, s.pairing_eq_degree, eq, intersectionNumber_pullback]
  rw [show (prime i).subschemeι ≫ q = _ from fac]
  exact Curve.positive_over _ g dom amp pos

variable [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
  (β : Y ⟶ Spec (.of F)) [LocallyOfFiniteType β]
  {μ : S ⟶ Y} [IsModification μ] {f : Y ⟶ X} [IsIntegralHom f] [IsDominant f]

include h s β in
theorem strict_prime_over (nc : ¬ IsClosed {μ (i : S)}) :
    (∃ j : CodimensionOnePoint X, (μ ≫ f) i = j) ∧ IsIntegralHom (onPrime (μ ≫ f) i) := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let _ := curveOver F i
  have := s.prime_curve i
  have : IsProper (onPrime μ i) := inferInstanceAs (IsProper ((prime i).subschemeι ≫ μ))
  have := Curve.finite_of_not_closed F (onPrime μ i) (by rw [onPrime_generic]; exact nc)
  refine ⟨⟨⟨_, (f.coheight_apply_eq_coheight (μ i)).trans (image_codim_one s β μ nc)⟩, rfl⟩, ?_⟩
  rw [onPrime, ← Category.assoc]
  exact inferInstanceAs (IsIntegralHom (onPrime μ i ≫ f))

variable {A : Model k} {u : Y ⟶ A.X} [IsIntegralHom u] [IsDominant u]

include β in
theorem PositiveEnd.negative (pt : PositiveEnd A) (D : SchemeWeilDivisor S)
    (rep : s.line D = pullback μ (pullback u (A.regular.line A.K)))
    (nc : ¬ IsClosed {μ (i : S)}) : row s i D < 0 := by
  obtain ⟨⟨j, ij⟩, aff⟩ := strict_prime_over A.regular s β (f := u) nc
  rw [← neg_pos, ← map_neg]
  apply degree_positive A.regular s (-A.K) _ _ ij (pt.anti j)
  rw [line_neg, line_neg, rep, pullback_inv, pullback_comp]

include s β in
theorem PositiveEnd.genus (pt : PositiveEnd A) (nt : ¬ TrivialAlbanese k A.X)
    (v : Spec (.of F) ⟶ Spec (.of k))
    (comm : (μ ≫ u) ≫ (A.X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ v)
    (nc : ¬ IsClosed {μ (i : S)}) : weight F i ≤ (curveGenus F i : ℤ) := by
  have := A.regular.integral
  have := A.regular.proper
  obtain ⟨P, π, a, pa, ha, non⟩ := (nonconstant_iff A.regular.constants).mp nt
  have := pa.1
  have : IsProper (a ≫ π) := ha.symm ▸ A.regular.proper
  have := IsProper.of_comp a π
  obtain ⟨⟨j, ij⟩, aff⟩ := strict_prime_over A.regular s β (f := u) nc
  apply genus_lower s pa v (a := (μ ≫ u) ≫ a) (by rw [Category.assoc, ha]; exact comm)
  intro sub
  rw [onPrime, ← Category.assoc] at sub
  let g := onPrime (μ ≫ u) i ≫ a
  have eq : g (genericPoint _) = a j := by
    rw [show g = _ from rfl, Scheme.Hom.comp_apply, onPrime_generic, ij]
  have img : Set.range g = {a j} := Set.Subset.antisymm
    (fun _ hx ↦ sub hx ⟨_, eq⟩) (Set.singleton_subset_iff.mpr ⟨_, eq⟩)
  apply pt.nonconstant non j
  rw [← img]
  exact g.isClosedMap.isClosed_range

end Surfaces.Eff
