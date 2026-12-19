/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Numerical
public import Surfaces.Red.Models.Local.ChartBasic
public import Surfaces.Red.Models.ExceptionalCurves.Definiteness

/-! # Effective differences on a modification

For any line bundle M on a projective modification, some line bundle
from downstairs tensored with M has a nonzero global section. This proves
exactly the positivity needed for exceptional divisors, without any
Cartier-index assumption on the normal target.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules Ample LinearSystem Serre

variable {X Y : Scheme.{u}}

theorem ample_basis [IsNoetherian Y] (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    {V : Y.Opens} {y : Y} (hy : y ∈ V) :
    ∃ (L : InvertibleSheaf Y) (s : Γ(L.obj, ⊤)),
      y ∈ L.obj.nonvanishingLocus s ∧ L.obj.nonvanishingLocus s ≤ V ∧
      IsAffineOpen (L.obj.nonvanishingLocus s) := by
  obtain ⟨a, ha⟩ := amp
  obtain ⟨_, _, L, -, s, mem, aff⟩ := ha.exists_isAffineOpen_nonvanishingLocus y
  obtain ⟨r, le, hr⟩ := aff.exists_basicOpen_le (V := V) ⟨y, hy⟩ mem
  obtain ⟨_, M, z, -, -, eq⟩ := basic_locus L s r
  exact ⟨M, z, eq ▸ hr, eq ▸ le, eq ▸ aff.basicOpen r⟩

/-- An arbitrary pullback preserves the nonvanishing locus of a section
cutting out an affine open on the target. -/
theorem pull_locus (g : X ⟶ Y) (L : InvertibleSheaf Y) (s : Γ(L.obj, ⊤))
    (aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus (g.pullbackSections L.obj ⊤ s) =
      g ⁻¹ᵁ L.obj.nonvanishingLocus s := by
  apply le_antisymm
  · intro x hx
    obtain ⟨U, t, hy⟩ := exists_mem_trivialization L.obj (g x)
    let i : U ⟶ ⊤ := homOfLE le_top
    have gen := (nonvanishingLocus_trivializationGenerator t).ge
    obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (L.obj.presheaf.map i.op s)
    have mem : x ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
        (g.pullbackSections L.obj U (L.obj.presheaf.map i.op s)) := by
      rw [← Scheme.Hom.pullbackSections_restrict, nonvanishingLocus_map]
      exact ⟨hy, hx⟩
    rw [← hr, map_smulₛₗ, nonvanishingLocus_smul] at mem
    have basic : x ∈ X.basicOpen (g.app U r) := mem.1
    rw [← Scheme.preimage_basicOpen, basicOpen_eq_inf_nonvanishingLocus i s gen hr] at basic
    exact basic.2
  · let U := L.obj.nonvanishingLocus s
    let i : U ⟶ ⊤ := homOfLE le_top
    have gen : Generates L (L.obj.presheaf.map i.op s) := by
      unfold Generates
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl le_rfl
    have H := gen.pull aff g
    change g ⁻¹ᵁ U ≤ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
      (g.pullbackSections L.obj U (L.obj.presheaf.map i.op s)) at H
    rw [← Scheme.Hom.pullbackSections_restrict, nonvanishingLocus_map] at H
    exact H.trans inf_le_right

theorem big_locus [IsIntegral X] [IsNoetherian Y] (f : X ⟶ Y) [modif : IsModification f]
    (amp : ∃ a : LineBundleClass Y, a.IsAmple) {U : X.Opens} (hu : (U : Set X).Nonempty) :
    ∃ (L : InvertibleSheaf X) (b : LineBundleClass Y) (s : Γ(L.obj, ⊤)),
      mk L = LineBundleClass.pullback f b ∧ Nonempty (L.obj.nonvanishingLocus s) ∧
      L.obj.nonvanishingLocus s ≤ U := by
  have := f.surjective.irreducibleSpace f.continuous
  obtain ⟨V, dense, le, -⟩ :=
    modif.exists_isIso_morphismRestrict_preimage_le (U.isOpen.dense hu)
  obtain ⟨y, hy⟩ := dense.nonempty
  obtain ⟨M, t, mem, sub, aff⟩ := ample_basis amp (V := V) hy
  let L := (InvertibleSheaf.pullback f).obj M
  have loc : ∃ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s = f ⁻¹ᵁ M.obj.nonvanishingLocus t := by
    change _ ∈ Set.range (L.obj.nonvanishingLocus (U := ⊤))
    rw [range_nonvanishingLocus_eq_of_iso (eqToIso (InvertibleSheaf.pullback_obj_obj f M)) ⊤]
    exact ⟨_, pull_locus f M t aff⟩
  obtain ⟨s, hs⟩ := loc
  refine ⟨L, mk M, s, (pullback_mk f M).symm, ?_, ?_⟩
  · rw [hs]
    obtain ⟨x, rfl⟩ := f.surjective y
    exact ⟨⟨x, mem⟩⟩
  · rw [hs]
    exact (f.preimage_mono sub).trans le

/-- A section on the nonvanishing locus extends up to twisting and stays nonzero. -/
theorem twist_section [IsNoetherian X] (M L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (t : Γ(M.obj, L.obj.nonvanishingLocus s)) (ht : t ≠ 0) :
    ∃ (H : InvertibleSheaf X) (n : ℕ), mk H = mk M * mk L ^ n ∧
      ∃ z : Γ(H.obj, ⊤), z ≠ 0 := by
  let U := L.obj.nonvanishingLocus s
  let j : U ⟶ ⊤ := homOfLE (L.obj.nonvanishingLocus_le s)
  obtain ⟨n, z, eq⟩ := exists_map_eq_tmulRight_tensorPowSection M.obj isCompact_univ
    isQuasiSeparated_univ s t
  refine ⟨product M (power L n), n, by rw [product_mk, power_mk], z, ?_⟩
  have gen : U ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map j.op s) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  intro zero
  apply ht
  apply (bijective_tmulRight_tensorPowSection_of_le_nonvanishingLocus M.obj _ gen n).1
  rw [← eq, zero, map_zero, map_zero]

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

theorem effective_twist (h : RegularSurface k X) (f : X ⟶ Y) [IsModification f]
    [IsNoetherian Y] (amp : ∃ a : LineBundleClass Y, a.IsAmple) (a : LineBundleClass X) :
    ∃ (D : SchemeWeilDivisor X) (b : LineBundleClass Y), (∀ i, 0 ≤ D i) ∧
      h.line D = a * LineBundleClass.pullback f b := by
  have := h.integral
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨M, rfl⟩ := mk_surjective a
  obtain ⟨U, hu, -, e, gen⟩ := local_generator M (genericPoint X) (V := ⊤) trivial
  obtain ⟨L, b, s, rep, ne, sub⟩ := big_locus f amp (U := U) ⟨_, hu⟩
  let t := M.obj.presheaf.map (homOfLE sub).op e
  have nz : t ≠ 0 := by
    have le : L.obj.nonvanishingLocus s ≤ M.obj.nonvanishingLocus t := by
      unfold t
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl (sub.trans gen)
    rw [ne_eq]
    intro eq
    rw [eq, nonvanishingLocus_zero] at le
    exact le (Classical.arbitrary (L.obj.nonvanishingLocus s)).property
  obtain ⟨H, n, eq, z, hz⟩ := twist_section M L s t nz
  obtain ⟨D, eff, hd⟩ := h.divisor_of_nonzero H z hz
  exact ⟨D, b ^ n, eff, by rw [hd, eq, rep, pullback_pow]⟩

end Surfaces.Eff
