/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NefPrime
public import Surfaces.Red.Intersection.PrimeSupport
public import Surfaces.Red.Models.Resolution.Cartier

/-! # Prime images under a modification followed by a homeomorphism
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {k F : Type u} [Field k] [Field F] {X Y S : Scheme.{u}}
  [X.Over (Spec (.of k))] [S.Over (Spec (.of F))]
  (h : RegularSurface k X) (r : RegularSurface F S)

/-- Keep the effectivity of the total transform in Red's prime support lemma. -/
theorem effective_transform (f : S ⟶ X) [IsDominant f] (j : CodimensionOnePoint X) :
    ∃ D : SchemeWeilDivisor S, r.line D = pullback f (h.line (primeDiv j)) ∧
      (∀ i, 0 ≤ D i) ∧ ∀ i : CodimensionOnePoint S, 0 < D i ↔ (j : X) ⤳ f i := by
  have := h.integral
  have := r.integral
  have := r.regularScheme
  have := r.proper
  have := r.factorial
  have := isNoetherian_of_finiteType (S ↘ Spec (.of F))
  have outside : f (genericPoint S) ∉ (prime j).support := by
    rw [f.genericPoint_eq_of_isDominant, LinearSystem.prime_mem]
    intro mem
    have eq := (mem.antisymm (genericPoint_specializes _)).eq
    have one := j.property
    rw [eq, Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at one
    contradiction
  have c := (h.cartier j).comap_of_isIntegral f outside
  have pos := (isEffective_iff_toWeilDivisor_nonneg _).mp c.isEffective_toCartierDivisor
  refine ⟨c.toCartierDivisor.toWeilDivisor, ?_, fun i ↦ pos i, fun i ↦ ?_⟩
  · apply Additive.ofMul.injective
    rw [← r.line_compat, weilToLineBundleClassHom_toWeilDivisor,
      c.toLineBundleClass_toCartierDivisor, primeDiv, h.line_prime, pullback_inv,
      (h.cartier j).pullback_mk_toInvertibleSheaf c]
  · rw [lt_iff_le_and_ne, and_iff_right (show 0 ≤ c.toCartierDivisor.toWeilDivisor i from pos i),
      ne_comm,
      r.coeff_support c, support_comap, ← LinearSystem.prime_mem]
    rfl

variable [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
  (base : Y ⟶ Spec (.of F)) [LocallyOfFiniteType base]
  (μ : S ⟶ Y) [IsModification μ] {f : Y ⟶ X} (homeo : IsHomeomorph f)

include r base in
theorem image_codim_one {i : CodimensionOnePoint S} (nc : ¬ IsClosed {μ (i : S)}) :
    Order.coheight (μ (i : S)) = 1 := by
  have := r.integral
  have mem : i ∈ Set.range (strictPrime μ) := by
    by_contra out
    exact nc (closed_of_not_strict μ base r.dimension i out)
  obtain ⟨j, rfl⟩ := mem
  rw [strictPrime_image]
  exact j.property

include r base homeo in
theorem prime_downstairs {i : CodimensionOnePoint S} (nc : ¬ IsClosed {μ (i : S)}) :
    ∃ j : CodimensionOnePoint X, (μ ≫ f) i = j := by
  let e : Y ≃o X :=
    { Equiv.ofBijective f homeo.bijective with
      map_rel_iff' := by
        intro x y
        change f x ≤ f y ↔ x ≤ y
        rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
        exact homeo.isEmbedding.isInducing.specializes_iff }
  exact ⟨⟨(μ ≫ f) i, (Order.coheight_orderIso e (μ i)).trans
    (image_codim_one r base μ nc)⟩, rfl⟩

include r base homeo in
theorem unique_above {i t : CodimensionOnePoint S} (nc : ¬ IsClosed {μ (i : S)})
    (nt : ¬ IsClosed {μ (t : S)}) (sp : (μ ≫ f) i ⤳ (μ ≫ f) t) : t = i := by
  have := r.integral
  obtain ⟨a, ha⟩ := prime_downstairs r base μ homeo nc
  obtain ⟨b, hb⟩ := prime_downstairs r base μ homeo nt
  rw [ha, hb] at sp
  have eq := (prime_contains b a).mp ((LinearSystem.prime_mem a b).mpr sp)
  let j : CodimensionOnePoint Y := ⟨_, image_codim_one r base μ nc⟩
  exact (unique_prime μ j).unique
    (homeo.bijective.1 (hb.trans ((congrArg Subtype.val eq).trans ha.symm))) rfl


include r in
omit [IsIntegral Y] [IsNormalScheme Y] [AlgebraicGeometry.IsNoetherian Y] [IsModification μ] in
theorem contracted_specialization {i t : CodimensionOnePoint S} (ne : i ≠ t)
    (cl : IsClosed {μ (t : S)}) (meet : 0 < r.entry i t) : μ i ⤳ μ t := by
  obtain ⟨x, hx⟩ := (r.entry_incidence ne).2.2.mp meet
  have hi : (i : S) ⤳ (prime i).subschemeι x := by
    rw [← LinearSystem.prime_mem]
    change _ ∈ ((prime i).support : Set S)
    rw [← range_subschemeι]
    exact Set.mem_range_self x
  have ht := (LinearSystem.prime_mem t ((prime i).subschemeι x)).mp hx
  have eq : μ ((prime i).subschemeι x) = μ t := (ht.map μ.continuous).mem_closed cl rfl
  exact eq ▸ hi.map μ.continuous

include base homeo in
/-- Pull back the downstairs prime. Every exceptional component meeting its
strict transform occurs with positive multiplicity. -/
theorem total_transform [IsDominant f]
    (a : Spec (.of F) ⟶ Spec (.of k)) [IsIntegralHom a]
    (comm : (μ ≫ f) ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ a)
    {i : CodimensionOnePoint S} (nc : ¬ IsClosed {μ (i : S)})
    {j : CodimensionOnePoint X} (eq : (μ ≫ f) i = j) (self : 0 ≤ h.entry j j) :
    Nonempty (TotalTransform r μ i) := by
  obtain ⟨D, rep, pos, supp⟩ := effective_transform h r (μ ≫ f) j
  have strict : 0 < D i := (supp i).mpr (specializes_of_eq eq.symm)
  obtain ⟨V, dec, out, eff⟩ := split_prime (Int.toNat_of_nonneg strict.le).symm pos
  rw [← natCast_zsmul, Int.toNat_of_nonneg strict.le] at dec
  have away (t : CodimensionOnePoint S) (ne : t ≠ i) : D t = V t := by
    rw [dec, Finsupp.add_apply, Finsupp.smul_apply, primeDiv, Finsupp.single_eq_of_ne ne,
      smul_zero, zero_add]
  refine ⟨⟨D i, strict, V, eff, out, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    have nz := Finsupp.mem_support_iff.mp ht
    have ne : t ≠ i := by rintro rfl; contradiction
    have gt := (eff t).lt_of_ne nz.symm
    rw [← away t ne, supp, ← eq] at gt
    by_contra nt
    exact ne (unique_above r base μ homeo nc nt gt)
  · intro t cl
    rw [← dec]
    rw [← pullback_comp] at rep
    exact (Exceptional.contracted (σ := μ) ⟨t, cl⟩).zero rep
  · rw [← dec]
    exact pullback_nef_prime h r _ a comm j rep self i
  · intro t cl meet
    have ne : i ≠ t := fun he ↦ nc (he.symm ▸ cl)
    rw [← away t ne.symm, supp, ← eq]
    exact (contracted_specialization r μ ne cl meet).map f.continuous

end Surfaces.Eff
