/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Canonical.Generators
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.EssentialFiniteness

/-! # Absolute differentials of fields of arbitrary imperfection degree -/

public section

open Module IntermediateField Polynomial KaehlerDifferential Surfaces.Red

namespace Surfaces.Eff

variable {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]

/-- Enlarge the field of powers maximally while excluding one element. -/
theorem maximal_avoiding_power {x : L} (hx : ¬ ∃ a, a ^ p = x) :
    ∃ E : Subfield L, (∀ a : L, a ^ p ∈ E) ∧ x ∉ E ∧ (↥E)⟮x⟯ = ⊤ := by
  let K := (frobenius L p).fieldRange
  obtain ⟨E, hK, hE, max⟩ := zorn_le_nonempty₀ {F : Subfield L | x ∉ F}
    (fun C sub ch F hF ↦ by
      have : Nonempty C := ⟨⟨F, hF⟩⟩
      refine ⟨⨆ i : C, i.val, ?_, fun G hG ↦ le_iSup (fun i : C ↦ i.val) ⟨G, hG⟩⟩
      intro mem
      obtain ⟨i, hi⟩ := (Subfield.mem_iSup_of_directed ch.directedOn.directed_val).mp mem
      exact sub i.property hi) K hx
  have ht (a : L) : a ^ p ∈ E := hK (show a ^ p ∈ K from ⟨a, rfl⟩)
  change x ∉ E at hE
  refine ⟨E, ht, hE, top_unique fun y _ ↦ ?_⟩
  by_cases hy : y ∈ E
  · exact ((↥E)⟮x⟯).algebraMap_mem ⟨y, hy⟩
  have deg (a : L) (ha : a ∉ E) : finrank E (↥E)⟮a⟯ = p := by
    let b : E := ⟨a ^ p, ht a⟩
    have irr : Irreducible (X ^ p - C b) := by
      apply irreducible_X_pow_sub_C_of_prime Fact.out
      intro c hc
      have eq : (c : L) = a := frobenius_inj L p (by
        change (c : L) ^ p = a ^ p
        exact congrArg Subtype.val hc)
      exact ha (eq ▸ c.property)
    have eq : X ^ p - C b = minpoly E a :=
      minpoly.eq_of_irreducible_of_monic irr
        (by simp only [aeval_sub, map_pow, aeval_X, aeval_C]; exact sub_self _)
        (monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero)
    have int : IsIntegral E a := ⟨_, monic_X_pow_sub_C b (Fact.out : p.Prime).ne_zero,
      by simp only [eval₂_sub, eval₂_X_pow, eval₂_C]; exact sub_self _⟩
    rw [adjoin.finrank int, ← eq, natDegree_X_pow_sub_C]
  have le : (↥E)⟮x⟯ ≤ (↥E)⟮y⟯ := by
    apply adjoin_simple_le_iff.mpr
    by_contra h
    have back := max (show x ∉ ((↥E)⟮y⟯).toSubfield from h)
      (show E ≤ ((↥E)⟮y⟯).toSubfield from fun z hz ↦ ((↥E)⟮y⟯).algebraMap_mem ⟨z, hz⟩)
    exact hy (back (mem_adjoin_simple_self E y))
  have := Module.finite_of_finrank_pos ((Fact.out : p.Prime).pos.trans_eq (deg y hy).symm)
  rw [eq_of_le_of_finrank_le le ((deg y hy).trans (deg x hE).symm).le]
  exact mem_adjoin_simple_self E y

/-- Absolute differentials detect precisely the elements outside the field of powers. -/
theorem absolute_D_eq_zero_iff (p : ℕ) [Fact p.Prime] [CharP L p] (x : L) :
    D ℤ L x = 0 ↔ ∃ a : L, a ^ p = x := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨E, pow, ne, gen⟩ := maximal_avoiding_power hx
    have ht : Frobenius.HeightOne p (algebraMap E L) := fun a ↦ ⟨⟨_, pow a⟩, rfl⟩
    have := Canonical.inseparable ht
    have : FiniteDimensional E L := by
      have fin := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := E) x)
      rw [gen] at fin
      apply Module.finite_of_finrank_pos
      rw [← finrank_top']
      exact finrank_pos
    obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow E L p
    have hp := (Fact.out : p.Prime).one_lt
    obtain ⟨v, -, hv⟩ := Canonical.generators hp ht hm.le Set.univ_nonempty (by simp)
    have alg : Algebra.adjoin E (Set.range v) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a), hv]
      rfl
    have zero := map_D ℤ E L L x
    rw [h, map_zero] at zero
    obtain ⟨a, ha⟩ := Canonical.constants hp ht alg (Canonical.top_ne hp ht hm alg) zero.symm
    change (a : L) = x at ha
    exact ne (ha ▸ a.property)
  · rintro ⟨a, rfl⟩
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]

open Algebra

private theorem finite_cotangent {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : Module.Finite A (H1Cotangent k A) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let P := Algebra.Presentation.ofFinitePresentation k A
  have := Algebra.Extension.Cotangent.finite P.fg_ker
  suffices Module.Finite A P.toExtension.H1Cotangent from
    .of_surjective P.equivH1Cotangent.toLinearMap P.equivH1Cotangent.surjective
  change Module.Finite A (LinearMap.ker P.toExtension.cotangentComplex)
  infer_instance

/-- Only finitely many relations between absolute differentials of constants appear
after passing to a finitely generated field extension. -/
theorem finite_absolute_relations (k L : Type*) [Field k] [Field L] [Algebra k L]
    [Algebra.EssFiniteType k L] :
    FiniteDimensional L (LinearMap.ker (KaehlerDifferential.mapBaseChange ℤ k L)) := by
  let A := EssFiniteType.subalgebra k L
  have := finite_cotangent (k := k) (A := A)
  let e := tensorH1CotangentOfIsLocalization k L (EssFiniteType.submonoid k L)
  have : Module.Finite L (H1Cotangent k L) := .of_surjective e.toLinearMap e.surjective
  rw [LinearMap.exact_iff.mp (H1Cotangent.exact_δ_mapBaseChange ℤ k L)]
  infer_instance

universe u v

/-- With a suitable basis in the target, the images of the source basis involve only
finitely many distinct coefficients, even for vector spaces of infinite dimension. -/
theorem finite_coordinate_values {ι M : Type*} {N : Type v} [AddCommGroup M] [Module L M]
    [AddCommGroup N] [Module L N] (b : Basis ι L M) (f : M →ₗ[L] N)
    [FiniteDimensional L (LinearMap.ker f)] :
    ∃ (J : Set N) (c : Basis J L N) (T : Set L), T.Finite ∧
      ∀ i j, c.coord j (f (b i)) ∈ T := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg.mp
    (inferInstance : Module.Finite L (LinearMap.ker f)))
  let S := s.biUnion fun x ↦ (b.repr x).support
  have kill (i : ι) (hi : i ∉ S) : LinearMap.ker f ≤ LinearMap.ker (b.coord i) := by
    rw [← hs, Submodule.span_le]
    intro x hx
    exact LinearMap.mem_ker.mpr (Finsupp.notMem_support_iff.mp
      (fun h ↦ hi (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)))
  let v : {i // i ∉ S} → N := fun i ↦ f (b i.val)
  have li : LinearIndependent L v := by
    apply linearIndependent_iff'.mpr
    intro t a eq i hi
    have hv : ∑ j ∈ t, a j • b j.val ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sum]
      simpa only [map_smul] using eq
    have z := LinearMap.mem_ker.mp (kill i i.property hv)
    simpa [map_sum, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
      Subtype.val_inj, hi] using z
  let c := Basis.extend li.linearIndepOn_id
  let T := ⋃ i ∈ (S : Set ι), Set.range (c.repr (f (b i)))
  have fin : T.Finite := S.finite_toSet.biUnion fun i _ ↦ Finsupp.finite_range _
  refine ⟨_, c, insert 0 (insert 1 T), (fin.insert 1).insert 0, fun i j ↦ ?_⟩
  by_cases hi : i ∈ S
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_biUnion hi (Set.mem_range_self j)))
  have mem : f (b i) ∈ Set.range c := by
    rw [show c = _ from rfl, Basis.range_extend]
    exact Basis.subset_extend _ ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨l, hl⟩ := mem
  rw [← hl, Basis.coord_apply, Basis.repr_self_apply]
  split <;> simp

/-- All coordinate derivatives of constants lie in a single finite-dimensional
k-subspace of L. This is the field-theoretic input for clearing denominators. -/
theorem bounded_constant_coordinates (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Algebra.EssFiniteType k L] :
    ∃ (J : Set Ω[L⁄ℤ]) (c : Basis J L Ω[L⁄ℤ]) (T : Set L), T.Finite ∧
      ∀ (a : k) j, c.coord j (D ℤ L (algebraMap k L a)) ∈ Submodule.span k T := by
  let b := Module.Free.chooseBasis k Ω[k⁄ℤ]
  have := finite_absolute_relations k L
  obtain ⟨J, c, T, fin, hb⟩ :=
    finite_coordinate_values (b.baseChange L) (KaehlerDifferential.mapBaseChange ℤ k L)
  refine ⟨J, c, T, fin, fun a j ↦ ?_⟩
  rw [← map_D ℤ ℤ k L]
  have mem : D ℤ k a ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
  generalize D ℤ k a = d at mem ⊢
  induction mem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    apply Submodule.subset_span
    simpa only [Basis.baseChange_apply, mapBaseChange_tmul, one_smul] using hb i j
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul L r, map_smul,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ hx

end Surfaces.Eff
