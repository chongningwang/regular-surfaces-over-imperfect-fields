/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.Exceptional
public import Surfaces.Red.Models.Resolution.Transform

/-! # Connected components of the exceptional curves of a modification -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Exceptional

open RegularSurface

universe u

variable {k : Type u} [Field k] {X Z : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {σ : X ⟶ Z}

abbrev Vertex (σ : X ⟶ Z) := {i : CodimensionOnePoint X // IsClosed {σ (i : X)}}

@[expose] def Edge (i j : Vertex σ) : Prop := 0 < h.entry i.val j.val

instance : Std.Symm (Edge h (σ := σ)) where
  symm i j e := by
    unfold Edge at *
    rwa [h.entry_comm]

/-- The equivalence classes are the connected components of the intersection graph. -/
def partition (σ : X ⟶ Z) : Setoid (Vertex σ) where
  r := Relation.ReflTransGen (Edge h)
  iseqv := ⟨fun _ ↦ .refl, fun a ↦ Std.Symm.symm _ _ a, fun a b ↦ a.trans b⟩

abbrev Component (t : Vertex σ) :=
  {j : Vertex σ // Relation.ReflTransGen (Edge h) t j}

variable (t : Vertex σ)

instance [IsModification σ] : Fintype (Component h t) := by
  classical
  have : Fintype (Vertex σ) := (finite_exceptional h σ).fintype
  exact Fintype.ofFinite _

@[expose] def root : Component h t := ⟨t, .refl⟩

@[expose] def curve : Component h t ↪ CodimensionOnePoint X where
  toFun i := i.val.val
  inj' _ _ e := Subtype.ext (Subtype.ext e)

abbrev matrix (i j : Component h t) : ℚ := h.entry (curve h t i) (curve h t j)

/-- Paths from the root stay inside the component, including at intermediate vertices. -/
theorem connected (i : Component h t) :
    Relation.ReflTransGen (fun a b ↦ 0 < matrix h t a b) (root h t) i := by
  obtain ⟨j, path⟩ := i
  induction path with
  | refl => exact .refl
  | @tail a b p e ih =>
    refine ih.tail ?_
    change (0 : ℚ) < h.entry a.val b.val
    exact_mod_cast (show 0 < h.entry a.val b.val from e)

theorem disjoint_entry (i : Component h t) (j : CodimensionOnePoint X)
    (cl : IsClosed {σ (j : X)}) (out : j ∉ Set.range (curve h t)) :
    h.entry (curve h t i) j = 0 := by
  have ne : curve h t i ≠ j := fun eq ↦ out ⟨i, eq⟩
  refine le_antisymm (le_of_not_gt fun pos ↦ ?_) (h.entry_facts ne).2
  have tail : Edge h i.val (⟨j, cl⟩ : Vertex σ) := pos
  exact out ⟨⟨_, i.property.tail tail⟩, rfl⟩

variable [IsModification σ]

/-- The part of G on a single connected component. -/
@[expose] def part (G : SchemeWeilDivisor X) : SchemeWeilDivisor X :=
  ∑ i : Component h t, Finsupp.single (curve h t i) (G (curve h t i))

theorem part_on (G : SchemeWeilDivisor X) (i : Component h t) :
    part h t G (curve h t i) = G (curve h t i) := by
  classical
  rw [part, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro j _ ne
    exact Finsupp.single_eq_of_ne ((curve h t).injective.ne ne.symm)
  · simp

theorem part_out (G : SchemeWeilDivisor X) {j : CodimensionOnePoint X}
    (out : j ∉ Set.range (curve h t)) : part h t G j = 0 := by
  rw [part, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (fun eq ↦ out ⟨i, eq.symm⟩)

@[expose] def Supported (σ : X ⟶ Z) (G : SchemeWeilDivisor X) : Prop :=
  ∀ i ∈ G.support, IsClosed {σ (i : X)}

theorem rest_mem {G : SchemeWeilDivisor X} {j : CodimensionOnePoint X}
    (hj : j ∈ (G - part h t G).support) :
    j ∈ G.support ∧ j ∉ Set.range (curve h t) := by
  have nz := Finsupp.mem_support_iff.mp hj
  have out : j ∉ Set.range (curve h t) := by
    rintro ⟨a, rfl⟩
    exact nz (by simp [part_on])
  rw [Finsupp.sub_apply, part_out h t G out, sub_zero] at nz
  exact ⟨Finsupp.mem_support_iff.mpr nz, out⟩

theorem pairing_part (G H : SchemeWeilDivisor X) :
    h.pairing (part h t G) H =
      ∑ i, G (curve h t i) * row h (curve h t i) H := by
  rw [part, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_eq_mul, ← LinearMap.smul_apply, row, ← map_smul]
  simp

/-- The complementary exceptional divisor is orthogonal to this whole component. -/
theorem orthogonal {G : SchemeWeilDivisor X} (supp : Supported σ G) (i : Component h t) :
    row h (curve h t i) (G - part h t G) = 0 := by
  let R := G - part h t G
  have eq : R = ∑ j ∈ R.support, Finsupp.single j (R j) := (Finsupp.sum_single R).symm
  change row h _ R = 0
  rw [eq, map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨mem, out⟩ := rest_mem h t hj
  rw [row, pairing_single, disjoint_entry h t i j (supp j mem) out, mul_zero]

theorem row_eq_sum {G : SchemeWeilDivisor X} (supp : Supported σ G) (i : Component h t) :
    row h (curve h t i) G =
      ∑ j : Component h t, h.entry (curve h t i) (curve h t j) * G (curve h t j) := by
  have eq := orthogonal h t supp i
  rw [map_sub, sub_eq_zero] at eq
  rw [eq, part, map_sum]
  simp only [row, pairing_single, one_mul, mul_comm (G _)]

end Surfaces.Red.Exceptional
