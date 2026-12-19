/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ChartSplitting

/-! # Principal open subsets of a supporting chart -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open Ample Serre RegularSurface

variable (F L : InvertibleSheaf X) {V : X.Opens}

theorem local_generator (x : X) (hx : x ∈ V) :
    ∃ U : X.Opens, x ∈ U ∧ U ≤ V ∧ ∃ e : Γ(F.obj, U), U ≤ F.obj.nonvanishingLocus e := by
  obtain ⟨W, t, hw⟩ := exists_mem_trivialization F.obj x
  refine ⟨W ⊓ V, ⟨hw, hx⟩, inf_le_right,
    F.obj.presheaf.map (homOfLE inf_le_left).op (F.obj.trivializationGenerator t), ?_⟩
  rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
  exact le_inf le_rfl inf_le_left

local instance inv_product : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
    (F.obj ⊗ L.obj) := (product F L).property

theorem tensor_locus (s : Γ(L.obj, V)) (t : Γ(F.obj, V)) :
    (F.obj ⊗ L.obj).nonvanishingLocus (tmulRight F.obj s t) =
      F.obj.nonvanishingLocus t ⊓ L.obj.nonvanishingLocus s := by
  apply le_antisymm
  · intro x hx
    have hv := (F.obj ⊗ L.obj).nonvanishingLocus_le _ hx
    constructor
    · obtain ⟨U, hu, i, e, he⟩ := local_generator F x hv
      let j := homOfLE i
      obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus he (F.obj.presheaf.map j.op t)
      have mem : x ∈ (F.obj ⊗ L.obj).nonvanishingLocus
          ((F.obj ⊗ L.obj).presheaf.map j.op (tmulRight F.obj s t)) := by
        rw [nonvanishingLocus_map]
        exact ⟨hu, hx⟩
      rw [map_tmulRight, ← hr, LinearMap.map_smul, nonvanishingLocus_smul,
        basicOpen_eq_inf_nonvanishingLocus j t he hr] at mem
      exact mem.1.2
    · obtain ⟨U, hu, i, e, he⟩ := local_generator L x hv
      let j := homOfLE i
      obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus he (L.obj.presheaf.map j.op s)
      have mem : x ∈ (F.obj ⊗ L.obj).nonvanishingLocus
          ((F.obj ⊗ L.obj).presheaf.map j.op (tmulRight F.obj s t)) := by
        rw [nonvanishingLocus_map]
        exact ⟨hu, hx⟩
      rw [map_tmulRight, ← hr, tmulRight_smul, nonvanishingLocus_smul,
        basicOpen_eq_inf_nonvanishingLocus j s he hr] at mem
      exact mem.1.2
  · let i := homOfLE (inf_le_left.trans (F.obj.nonvanishingLocus_le t) :
      F.obj.nonvanishingLocus t ⊓ L.obj.nonvanishingLocus s ≤ V)
    apply (le_nonvanishingLocus_iff _ i).mpr
    intro U j
    have gen := (le_nonvanishingLocus_iff t i).mp inf_le_left U j
    have bij := bijective_tmulRight F.obj (L.obj.presheaf.map (j ≫ i).op s) (fun W l ↦ by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact (le_nonvanishingLocus_iff s i).mp inf_le_right W (l ≫ j))
    convert bij.comp gen using 1
    funext r
    change r • (F.obj ⊗ L.obj).presheaf.map _ _ = tmulRight F.obj _ (r • _)
    rw [map_tmulRight, LinearMap.map_smul]

theorem basic_locus [IsNoetherian X] (s : Γ(L.obj, ⊤))
    (r : Γ(X, L.obj.nonvanishingLocus s)) :
    ∃ (n : ℕ) (M : InvertibleSheaf X) (z : Γ(M.obj, ⊤)),
      0 < n ∧ mk M = mk L ^ n ∧ X.basicOpen r = M.obj.nonvanishingLocus z := by
  let A := structureLine X
  let U := L.obj.nonvanishingLocus s
  let j : U ⟶ ⊤ := homOfLE (L.obj.nonvanishingLocus_le s)
  let t : Γ(A.obj, U) := r
  obtain ⟨n, hn, z, hz⟩ := ((eventually_gt_atTop 0).and
    (eventually_exists_map_eq_tmulRight_tensorPowSection A.obj
      isCompact_univ isQuasiSeparated_univ s t)).exists
  let B := product A (power L n)
  let M := product B L
  refine ⟨n + 1, M, tmulRight B.obj s z, Nat.succ_pos n, ?_, ?_⟩
  · have one : mk A = 1 := mk_eq_one_iff.mpr ⟨Iso.refl _⟩
    rw [product_mk, product_mk, power_mk, one, one_mul, pow_succ]
  · have := inv_pow L n
    have := B.property
    have eq : U ⊓ B.obj.nonvanishingLocus z = X.basicOpen r := by
      rw [← nonvanishingLocus_map j z]
      change (A.obj ⊗ (power L n).obj).nonvanishingLocus
        ((A.obj ⊗ TauCeti.tensorPow L.obj n).presheaf.map j.op z) = _
      rw [hz, tensor_locus A (power L n)]
      have nt : A.obj.nonvanishingLocus t = X.basicOpen r := nonvanishingLocus_unit r
      have ns : (power L n).obj.nonvanishingLocus
          (tensorPowSection (L.obj.presheaf.map j.op s) n) = U := by
        rw [← map_tensorPowSection, nonvanishingLocus_map, power_locus L s hn]
        exact inf_idem (a := U)
      rw [nt, ns, inf_eq_left.mpr (X.basicOpen_le r)]
    exact eq.symm.trans ((inf_comm _ _).trans (tensor_locus B L s z).symm)

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

theorem chart_basic (h : RegularSurface k X) {i : CodimensionOnePoint X}
    (chart : SupportingChart h i V) (r : Γ(X, V))
    (inside : ((prime i).support : Set X) ⊆ X.basicOpen r) :
    SupportingChart h i (X.basicOpen r) := by
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨H, d, m, P, s, amp, hd, md, zero, rep, rfl, _⟩ := chart
  obtain ⟨n, M, z, pos, eq, loc⟩ := basic_locus P s r
  refine ⟨H, d, n * m, M, z, amp, hd, ?_, zero, ?_, loc, inside⟩
  · rw [mul_assoc]
    exact md.trans_le (Nat.le_mul_of_pos_left _ pos)
  · rw [eq, rep, ← h.line_nsmul, smul_smul]

end Surfaces.Red.LinearSystem
