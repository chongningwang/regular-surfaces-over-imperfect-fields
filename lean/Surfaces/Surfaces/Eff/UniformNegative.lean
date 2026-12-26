/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RegularTwist
public import Surfaces.Eff.PartsPullback
public import Surfaces.Eff.AlphaFormula

/-! # A uniform negative twist on every normal modification of a height-one cover -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace Surfaces.Eff

universe u

namespace Parts

variable {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W] [IsNormalScheme W]
  [∀ i : CodimensionOnePoint W, IsDiscreteValuationRing (W.presheaf.stalk (i : W))]

theorem negative_equiv (P : Scheme.CartierDivisor W) (L : InvertibleSheaf W)
    (eq : LineBundleClass.mk L = P.toLineBundleClass⁻¹) :
    Subsingleton (H P.toWeilDivisor) ↔ Subsingleton (Cohomology L.obj 1) := by
  rw [← toLineBundleClass_neg] at eq
  obtain ⟨iso⟩ := toLineBundleClass_eq_mk_iff.mp eq.symm
  have a := Canonical.Normal.sheafIsoToWeilDivisor (-P)
  rw [← toWeilDivisorHom_apply, map_neg, toWeilDivisorHom_apply] at a
  let e := (cohomologyFunctor _ 1).mapIso (a.symm ≪≫ iso)
  exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

end Parts

open LineBundleClass

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Both thresholds are fixed before choosing the modification. -/
theorem HeightCover.uniform_negative (b : HeightCover k X p) (r : RegularSurface k X)
    {H : LineBundleClass X} (amp : H.IsAmple) (D : Scheme.CartierDivisor b.Y)
    (line : D.toLineBundleClass = LineBundleClass.pullback b.f H)
    (pos : 0 ≤ D.toWeilDivisor) (hit : ∃ t, 0 < D.toWeilDivisor t) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ {W : Scheme.{u}} [IsIntegral W] [IsNormalScheme W]
      (π : W ⟶ b.Y) [IsModification π] (L : InvertibleSheaf W),
      LineBundleClass.mk L = LineBundleClass.pullback π (D.toLineBundleClass ^ m)⁻¹ →
      Subsingleton (Cohomology L.obj 1) := by
  have := r.proper
  have := b.characteristic
  obtain ⟨n, van⟩ := uniform_regular_h1 r amp
  obtain ⟨l, inj⟩ := Parts.uniform_cartier (k := b.F) (b.ample r) D pos hit p
  refine ⟨max n l, ?_⟩
  intro m le W _ _ π _ L rep
  have := isNoetherian_of_finiteType π
  have := charP_of_injective_ringHom (algebraMap b.F b.Y.functionField).injective p
  have := charP_of_injective_ringHom π.functionFieldMap.hom.injective p
  have : ∀ i : CodimensionOnePoint W, IsDiscreteValuationRing (W.presheaf.stalk (i : W)) :=
    fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨P, -, hp, inject⟩ := inj m (le_trans (le_max_right _ _) le) π
  rw [cartier_nsmul] at hp
  rw [pullback_inv, ← hp] at rep
  apply (Parts.negative_equiv P L rep).mp
  obtain ⟨Q, _, _, a, u, c, _, _, fac, graph⟩ := b.integral_frobenius_graph r π
  have := isNoetherian_of_finiteType (a ≫ X ↘ Spec (.of k))
  have : IsDominant (c ≫ u) := by rw [fac]; infer_instance
  have := IsDominant.of_comp c u
  have := Parts.dominant_return u c _ fac
  have : ∀ i : CodimensionOnePoint Q, IsDiscreteValuationRing (Q.presheaf.stalk (i : Q)) :=
    fun i ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨B, pb, eq⟩ := Parts.dominant_pullback u P
  obtain ⟨M, hm⟩ := mk_surjective B.toLineBundleClass⁻¹
  have vm : Subsingleton (Parts.H B.toWeilDivisor) := by
    apply (Parts.negative_equiv B M hm).mpr
    apply van (m * p) ((le_trans (le_max_left _ _) le).trans
      (Nat.le_mul_of_pos_right m (Fact.out : p.Prime).pos)) a M
    rw [hm, eq, hp, line, ← pullback_pow, graph, ← pow_mul, pullback_inv]
  have zero := Parts.frobenius_zero u c _ fac pb vm
  exact ⟨fun x y ↦ inject (by rw [zero]; rfl)⟩

open Ample in
theorem ample_power {Y : Scheme.{u}} {H : LineBundleClass Y} (amp : H.IsAmple)
    {d : ℕ} (hd : 0 < d) : (H ^ d).IsAmple := by
  refine ⟨amp.compactSpace, fun y ↦ ?_⟩
  obtain ⟨n, hn, L, eq, s, mem, aff⟩ := amp.exists_isAffineOpen_nonvanishingLocus y
  refine ⟨n, hn, power L d, ?_, tensorPowSection s d, ?_⟩
  · rw [power_mk, eq, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have := (power L d).property
  have he : (power L d).obj.nonvanishingLocus (tensorPowSection s d) =
      L.obj.nonvanishingLocus s := power_locus L s hd
  rw [he]
  exact ⟨mem, aff⟩

open Ample in
omit [CharP k p] in
theorem HeightCover.ample_cartier (b : HeightCover k X p) (r : RegularSurface k X) :
    ∃ (H : LineBundleClass X) (_ : H.IsAmple) (D : Scheme.CartierDivisor b.Y),
      D.toLineBundleClass = LineBundleClass.pullback b.f H ∧
      0 ≤ D.toWeilDivisor ∧ ∃ t, 0 < D.toWeilDivisor t := by
  have := r.integral
  have := r.regularScheme
  have := r.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨H, amp⟩ := r.ample
  obtain ⟨d, hd, L, eq, s, mem, aff⟩ := amp.exists_isAffineOpen_nonvanishingLocus (genericPoint X)
  have hs : s ≠ 0 := by
    rintro rfl
    rw [nonvanishingLocus_zero] at mem
    exact mem
  obtain ⟨A, pos, rep⟩ := r.divisor_of_nonzero L s hs
  obtain ⟨P, hp, line⟩ := cartier_line r A
  obtain ⟨D, pull, e⟩ := Parts.dominant_pullback b.f P
  rw [line, rep] at e
  have eff : 0 ≤ D.toWeilDivisor := by
    intro i
    obtain ⟨a, ha⟩ := exists_isLocalEquationAt P (b.f i)
    obtain ⟨V, hv, he⟩ := isLocalEquationAt_iff.mp (pull _ _ ha)
    have : Nonempty V := ⟨⟨_, hv⟩⟩
    have reg : ∃ t : X.presheaf.stalk (b.f i), algebraMap _ X.functionField t = a.val := by
      apply Scheme.exists_algebraMap_stalk_eq_of_forall_ord_nonneg
      intro j hj
      obtain ⟨U, hu, eu⟩ := isLocalEquationAt_iff.mp ha
      have : Nonempty U := ⟨⟨_, hu⟩⟩
      rw [← coeff_toWeilDivisor_eq_ord P j (hj.mem_open U.isOpen hu) a eu, hp]
      exact pos j
    obtain ⟨t, ht⟩ := reg
    have bound := Scheme.ord_algebraMap_stalk_nonneg i.property (specializes_refl _)
      (b.f.stalkMap i t)
    rw [← b.f.functionFieldMap_algebraMap_stalk, ht] at bound
    exact le_trans bound (le_of_eq (coeff_toWeilDivisor_eq_ord D i hv _ he).symm)
  refine ⟨_, eq.symm ▸ ample_power amp hd, D, e, eff, ?_⟩
  by_contra! nonpos
  have zero : D.toWeilDivisor = 0 := le_antisymm (fun i ↦ nonpos i) eff
  rw [toWeilDivisor_eq_zero_iff] at zero
  rw [zero, toLineBundleClass_zero] at e
  have bad := b.descend r e.symm
  have hp := (Fact.out : p.Prime).pos
  have := (power L p).property
  have he : (power L p).obj.nonvanishingLocus (tensorPowSection s p) =
      L.obj.nonvanishingLocus s := power_locus L s hp
  apply Ample.nontrivial k (by rw [r.dimension]; decide) (power L p) (tensorPowSection s p)
    (genericPoint X) _ _ ((power_mk L p).trans bad)
  · rw [he]
    exact mem
  · rw [he]
    exact aff

/-- One fixed ample class and threshold work for all proper normal modifications. -/
theorem HeightCover.uniform_vanishing (b : HeightCover k X p) (r : RegularSurface k X) :
    ∃ (A : LineBundleClass b.Y) (_ : A.IsAmple) (n : ℕ), ∀ m : ℕ, n ≤ m →
      ∀ {W : Scheme.{u}} [IsIntegral W] [IsNormalScheme W] (π : W ⟶ b.Y) [IsModification π]
        (L : InvertibleSheaf W), LineBundleClass.mk L = LineBundleClass.pullback π (A ^ m)⁻¹ →
        Subsingleton (Cohomology L.obj 1) := by
  obtain ⟨H, amp, D, eq, pos, hit⟩ := b.ample_cartier r
  exact ⟨D.toLineBundleClass, eq.symm ▸ LinearSystem.ample_inverse b.f amp,
    b.uniform_negative r amp D eq pos hit⟩

end Surfaces.Eff
