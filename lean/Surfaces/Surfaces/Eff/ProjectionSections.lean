/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import Surfaces.Red.Intersection.Ample

/-! # Three homogeneous forms covering a regular surface over any field -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Red TauCeti.SymmetricAlgebra

namespace Surfaces.Eff.CanonicalExistence

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {J : Type u} [Finite J] (f : Y ⟶ Coordinates.space k J)

omit [Y.Over (Spec (.of k))] [Finite J] in
/-- Avoid the generic points of the remaining components simultaneously. -/
theorem cut [IsNoetherian Y] (U : Y.Opens) (n : ℕ∞)
    (bound : ∀ x : Y, x ∉ U → n ≤ Order.coheight x) :
    ∃ d > 0, ∃ a ∈ Coordinates.grading k J d, ∀ x : Y,
      x ∉ U ⊔ f ⁻¹ᵁ Proj.basicOpen (Coordinates.grading k J) a →
        n + 1 ≤ Order.coheight x := by
  obtain ⟨T, ft, cl, ir, eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      U.isOpen.isClosed_compl
  let p (Z : T) := (ir Z Z.property).genericPoint
  have fin := ft.to_subtype
  obtain ⟨d, hd, a, ha, mem, _⟩ := Proj.exists_homogeneous_basicOpen_superset_le
    (𝒜 := Coordinates.grading k J) ((Set.finite_range p).image f) (W := ⊤)
    (fun _ _ ↦ TopologicalSpace.Opens.mem_top _)
  refine ⟨d, hd, a, ha, fun x hx ↦ ?_⟩
  obtain ⟨Z, hz, xz⟩ := Set.mem_sUnion.mp (eq.le (show x ∉ U from fun b ↦ hx (Or.inl b)))
  let z : T := ⟨Z, hz⟩
  have e : closure {p z} = Z :=
    (ir Z hz).isGenericPoint_genericPoint_closure.trans (cl Z hz).closure_eq
  have outside : p z ∉ U :=
    eq.ge (Set.subset_sUnion_of_mem hz (e.le (subset_closure rfl)))
  have le : x ≤ p z := specializes_iff_mem_closure.mpr (e.ge xz)
  have ne : x ≠ p z := by
    intro h
    apply hx
    right
    rw [h]
    exact mem ⟨_, Set.mem_range_self z, rfl⟩
  have lt : x < p z := lt_of_le_not_ge le fun h ↦ ne
    (Specializes.antisymm (Scheme.le_iff_specializes.mp h) (Scheme.le_iff_specializes.mp le)).eq
  exact (add_le_add (bound _ outside) le_rfl).trans (Order.coheight_add_one_le lt)

local notation "G" => Coordinates.grading k J

omit [Finite J] in
theorem three_forms_of_dim [IsProper (Y ↘ Spec (.of k))]
    (dim : topologicalKrullDim Y = 2) :
    ∃ d > 0, ∃ a : Fin 3 → G d, ∀ x : Y, ∃ i, f x ∈ Proj.basicOpen G (a i).val := by
  have bound (x : Y) : Order.coheight x ≤ 2 := by
    have hx := TauCeti.coheight_le_topologicalKrullDim x
    rw [dim] at hx
    exact WithBot.coe_le_coe.mp hx
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨l, hl, a, ha, ba⟩ := cut f ⊥ 0 (by simp)
  obtain ⟨m, hm, b, hb, bb⟩ := cut f _ _ ba
  obtain ⟨n, hn, c, hc, bc⟩ := cut f _ _ bb
  have a' : a ^ (m * n) ∈ G (l * m * n) := by
    rw [mul_assoc, mul_comm l]
    exact SetLike.pow_mem_graded _ ha
  have b' : b ^ (l * n) ∈ G (l * m * n) := by
    rw [mul_right_comm l]
    exact SetLike.pow_mem_graded _ hb
  have c' : c ^ (l * m) ∈ G (l * m * n) := SetLike.pow_mem_graded _ hc
  refine ⟨_, Nat.mul_pos (Nat.mul_pos hl hm) hn,
    ![⟨_, a'⟩, ⟨_, b'⟩, ⟨_, c'⟩], fun x ↦ ?_⟩
  by_contra! bad
  have miss (i : Fin 3) := bad i
  have ma : f x ∉ Proj.basicOpen G (a ^ (m * n)) := miss 0
  have mb : f x ∉ Proj.basicOpen G (b ^ (l * n)) := miss 1
  have mc : f x ∉ Proj.basicOpen G (c ^ (l * m)) := miss 2
  rw [Proj.basicOpen_pow _ _ _ (Nat.mul_pos hm hn)] at ma
  rw [Proj.basicOpen_pow _ _ _ (Nat.mul_pos hl hn)] at mb
  rw [Proj.basicOpen_pow _ _ _ (Nat.mul_pos hl hm)] at mc
  have e := bc x (fun t ↦ t.elim (fun s ↦ s.elim (fun r ↦ r.elim (by simp) ma) mb) mc)
  exact (by norm_num : ¬ (0 : ℕ∞) + 1 + 1 + 1 ≤ 2) (e.trans (bound x))

omit [Finite J] in
theorem three_forms (h : RegularSurface k Y) :
    ∃ d > 0, ∃ a : Fin 3 → G d, ∀ x : Y, ∃ i, f x ∈ Proj.basicOpen G (a i).val := by
  have := h.proper
  exact three_forms_of_dim f h.dimension

/-- Pull back the three forms as sections of a single invertible sheaf. -/
theorem three_sections_of_dim [IsAffineHom f] [IsProper (Y ↘ Spec (.of k))]
    (dim : topologicalKrullDim Y = 2) :
    ∃ (P : InvertibleSheaf Y) (s : Fin 3 → Γ(P.obj, ⊤)),
      (⨆ i, P.obj.nonvanishingLocus (s i)) = ⊤ ∧
        ∀ i, IsAffineOpen (P.obj.nonvanishingLocus (s i)) := by
  let _ := Fintype.ofFinite J
  obtain ⟨d, pos, a, cov⟩ := three_forms_of_dim f dim
  let L : InvertibleSheaf (Coordinates.space k J) :=
    ⟨Proj.twistingSheaf G (d : ℤ), inferInstance⟩
  let s : Fin 3 → Γ(L.obj, ⊤) := fun i ↦
    Proj.toTwistingSheaf G (j := d) (n := (d : ℤ)) rfl ⊤ (a i)
  have eq (i : Fin 3) : L.obj.nonvanishingLocus (s i) = Proj.basicOpen G (a i).val :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (Coordinates.coord k) (fun _ ↦ ι_mem_homogeneousSubmodule k _ _)
      (iSup_basicOpen_ι_eq_top k _ (Pi.basisFun k J) (Pi.basisFun k J).span_eq) d (a i)
  let P := (InvertibleSheaf.pullback f).obj L
  let t : Fin 3 → Γ(P.obj, ⊤) := fun i ↦ f.pullbackSections L.obj ⊤ (s i)
  have aff (i : Fin 3) := Proj.isAffineOpen_basicOpen G _ (a i).property pos
  have loc (i : Fin 3) : P.obj.nonvanishingLocus (t i) =
      f ⁻¹ᵁ Proj.basicOpen G (a i).val :=
    (Ample.locus f L.obj (s i) (by rw [eq]; exact aff i)).trans (congrArg _ (eq i))
  refine ⟨P, t, top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := cov x
    exact ⟨i, by rw [loc]; exact hi⟩
  · rw [loc]
    exact (aff i).preimage f

theorem three_sections [IsAffineHom f] (h : RegularSurface k Y) :
    ∃ (P : InvertibleSheaf Y) (s : Fin 3 → Γ(P.obj, ⊤)),
      (⨆ i, P.obj.nonvanishingLocus (s i)) = ⊤ ∧
        ∀ i, IsAffineOpen (P.obj.nonvanishingLocus (s i)) := by
  have := h.proper
  exact three_sections_of_dim f h.dimension

end Surfaces.Eff.CanonicalExistence
