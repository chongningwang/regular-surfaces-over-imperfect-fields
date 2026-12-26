/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import OrderFive.Triple
import OrderFive.SurfaceRanks

/-! # Affine section tests for the structure sheaf of the covering surface -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Red Red61.Fields Red61.Contraction

namespace Surfaces.Eff.OrderFive

noncomputable section

namespace Triple

variable {X : Scheme.{0}} (T : Triple X) (M : X.Modules)
  (k : Type) [Field k] [X.Over (Spec (.of k))]

/-- At most n representatives generate modulo restrictions from the pairwise overlaps. -/
def Generated (n : ℕ) : Prop :=
  ∃ m ≤ n, ∃ v : Fin m → Γ(M, T.overlap), ∀ s : Γ(M, T.overlap),
    ∃ c : Fin m → k, T.Coboundary M (s - ∑ i,
      X.presheaf.map T.overlap.leTop.op (baseRingToGlobalSections k X (c i)) • v i)

variable [X.IsSeparated] [M.IsQuasicoherent]

theorem nonzero_iff :
    Nontrivial (Cohomology M 2) ↔ ∃ s, ¬ T.Coboundary M s := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : Cohomology M 2)
    obtain ⟨s,rfl⟩ := T.delta_onto M x
    exact ⟨s, fun e ↦ hx ((T.delta_zero M s).mpr e)⟩
  rintro ⟨s,hs⟩
  exact ⟨T.delta M s, 0, fun e ↦ hs ((T.delta_zero M s).mp e)⟩

omit [X.IsSeparated] [M.IsQuasicoherent] in
private theorem relation {m : ℕ} (v : Fin m → Γ(M, T.overlap)) (c : Fin m → k) :
    T.delta M (∑ i, X.presheaf.map T.overlap.leTop.op
      (baseRingToGlobalSections k X (c i)) • v i) = ∑ i, c i • T.delta M (v i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [base_smul_cohomology]
  exact T.grid.boundary_smul M _ _

theorem generated_iff [Module.Finite k (Cohomology M 2)] (n : ℕ) :
    T.Generated M k n ↔ Module.finrank k (Cohomology M 2) ≤ n := by
  constructor
  · rintro ⟨m,le,v,span⟩
    let f : (Fin m → k) →ₗ[k] Cohomology M 2 :=
      { toFun := fun c ↦ ∑ i, c i • T.delta M (v i)
        map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, mul_smul] }
    have onto : Function.Surjective f := by
      intro x
      obtain ⟨s,rfl⟩ := T.delta_onto M x
      obtain ⟨c,hc⟩ := span s
      have e := (T.delta_zero M _).mpr hc
      rw [map_sub, T.relation M k] at e
      exact ⟨c,(sub_eq_zero.mp e).symm⟩
    have bound := LinearMap.finrank_le_finrank_of_surjective onto
    rw [Module.finrank_pi, Fintype.card_fin] at bound
    exact bound.trans le
  intro le
  let b := Module.finBasis k (Cohomology M 2)
  choose v hv using fun i ↦ T.delta_onto M (b i)
  refine ⟨_,le,v,fun s ↦ ⟨fun i ↦ b.repr (T.delta M s) i, (T.delta_zero M _).mp ?_⟩⟩
  rw [map_sub, T.relation M k]
  simp only [hv, b.sum_repr, sub_self]

end Triple

private local instance : S.Over (Spec (.of ell)) := ⟨sToBase⟩

theorem affine_triple : Nonempty (Triple S) := by
  obtain ⟨U,hu,hx⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint S)) isOpen_univ
  obtain ⟨U,aff,rfl⟩ := hu
  have : Nonempty U := ⟨⟨_, hx.1⟩⟩
  obtain ⟨V,W,hv,hw,cov⟩ := regularS.two_more U
  exact ⟨U,V,W,aff,hv,hw,cov⟩

/-- All data in the test are sections, restriction maps and their dimensions. -/
def SectionTest (T : Triple S) : Prop :=
  (∃ s, ¬ T.Coboundary (InvertibleSheaf.trivial S).obj s) ∧
    ∃ L : InvertibleSheaf S,
      (∀ x : S, ∃ s : Γ(L.obj, ⊤), x ∈ L.obj.nonvanishingLocus s ∧
        IsAffineOpen (L.obj.nonvanishingLocus s)) ∧
      ∀ b : ℕ, ∃ i ≥ b, T.Generated (Ample.power L i).dual.obj ell
        (Module.finrank ell Γ((Ample.power L i).obj, ⊤))

theorem sectionTest_iff (T : Triple S) : SectionTest T ↔ SRanks := by
  have := Scheme.IsSeparated.of_isSeparated sToBase
  unfold SectionTest SRanks TwistRanks
  rw [T.nonzero_iff]
  refine and_congr_right fun _ ↦ exists_congr fun L ↦ and_congr_right fun _ ↦
    forall_congr' fun b ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  have := regularS.coherent_finite (Ample.power L i).dual.obj 2
  rw [T.generated_iff, finrank_cohomology_zero_eq_finrank_globalSections]

end
end Surfaces.Eff.OrderFive
