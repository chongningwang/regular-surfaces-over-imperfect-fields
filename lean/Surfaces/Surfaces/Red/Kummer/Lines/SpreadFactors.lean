/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Lines.BoundedFactors
public import TauCeti.Topology.Constructible.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! # Spreading irreducibility of monic bivariate polynomials -/

public section
noncomputable section

open Polynomial

namespace Surfaces.Red.Kummer

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsNoetherianRing R]

/-- A dominant finite type map hits a nonempty principal open. -/
lemma range_contains_open (f : R →+* S) (inj : Function.Injective f) (ft : f.FiniteType) :
    ∃ d : R, d ≠ 0 ∧ ∀ P : PrimeSpectrum R, d ∉ P.asIdeal →
      P ∈ Set.range (PrimeSpectrum.comap f) := by
  have dense := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
    ((RingHom.injective_iff_ker_eq_bot f |>.mp inj).trans_le bot_le)
  have con := PrimeSpectrum.isConstructible_range_comap
    (RingHom.FinitePresentation.of_finiteType.mp ft)
  obtain ⟨x, hx⟩ := (con.dense_interior dense).nonempty
  obtain ⟨_, ⟨d, rfl⟩, hd, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx isOpen_interior
  exact ⟨d, by rintro rfl; simp at hd, fun _ h ↦ interior_subset (sub h)⟩

/-- Every principal open contains a point with irreducible section over all
extensions of the residue field. -/
@[expose] def DenseIrreducible (p : R[X][X]) : Prop :=
  ∀ d : R, d ≠ 0 → ∃ P : PrimeSpectrum R, d ∉ P.asIdeal ∧
    ∀ (L : Type u) [Field L] (f : R →+* L), RingHom.ker f = P.asIdeal →
      Irreducible (p.map (mapRingHom f))

variable {p : R[X][X]}

lemma DenseIrreducible.exclude (mon : p.Monic) (dense : DenseIrreducible p)
    (k : Type u) [Field k] (n : ℕ) :
    ∃ d : R, d ≠ 0 ∧ ∀ f : R →+* k, f d ≠ 0 → ¬ FactorAt (p.map (mapRingHom f)) n := by
  classical
  by_contra! bad
  let ι := {d : R // d ≠ 0}
  have : Nonempty ι := ⟨⟨1, one_ne_zero⟩⟩
  choose f nz fac using fun d : ι ↦ bad d.val d.property
  let F : R →+* (ι → k) := RingHom.pi f
  have inj : Function.Injective F := by
    intro x y eq
    by_contra ne
    let i : ι := ⟨x - y, sub_ne_zero.mpr ne⟩
    exact nz i (show f i (x - y) = 0 by rw [map_sub, sub_eq_zero]; exact congrFun eq i)
  let := F.toAlgebra
  have packed : FactorAt (p.map (mapRingHom (algebraMap R (ι → k)))) n :=
    pack_factors mon F n fac
  obtain ⟨A, ft, hA⟩ := packed.finiteType
  have ai : Function.Injective (algebraMap R A) :=
    fun _ _ e ↦ inj (congrArg Subtype.val e)
  obtain ⟨d, hd, hit⟩ := range_contains_open _ ai (RingHom.finiteType_algebraMap.mpr ft)
  obtain ⟨P, hp, good⟩ := dense d hd
  obtain ⟨Q, rfl⟩ := hit P hp
  let j := algebraMap A Q.asIdeal.ResidueField
  have hk : RingHom.ker (j.comp (algebraMap R A)) =
      (PrimeSpectrum.comap (algebraMap R A) Q).asIdeal := by
    ext x
    exact Ideal.algebraMap_residueField_eq_zero
  have irr := good _ _ hk
  have hh := hA.map j
  rw [map_map, mapRingHom_comp] at hh
  obtain ⟨g, h, mg, mh, eq, _, ng, nh⟩ := hh
  exact nh ((((mon.map _).irreducible_iff_natDegree.mp irr).2 _ _ mg mh eq).resolve_left ng)

/-- The exceptional parameters are contained in a proper algebraic subset. -/
theorem DenseIrreducible.spread (mon : p.Monic) (pos : p.natDegree ≠ 0)
    (dense : DenseIrreducible p) (k : Type u) [Field k] :
    ∃ d : R, d ≠ 0 ∧ ∀ f : R →+* k, f d ≠ 0 → Irreducible (p.map (mapRingHom f)) := by
  choose d nd avoid using dense.exclude mon k
  let I := Finset.range (p.natDegree + 1)
  refine ⟨∏ i ∈ I, d i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ nd i), fun f hf ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hf
  refine (mon.map _).irreducible_iff_natDegree.mpr ⟨?_, ?_⟩
  · intro h
    exact pos (by rw [← mon.natDegree_map (mapRingHom f), h, natDegree_one])
  intro g h mg mh eq
  by_contra! ne
  have mem : g.natDegree ∈ I := by
    have le := mg.natDegree_mul mh
    rw [eq, mon.natDegree_map] at le
    exact Finset.mem_range.mpr (by omega)
  exact avoid _ f (hf _ mem) ⟨g, h, mg, mh, eq, rfl, ne.1, ne.2⟩

end Surfaces.Red.Kummer
