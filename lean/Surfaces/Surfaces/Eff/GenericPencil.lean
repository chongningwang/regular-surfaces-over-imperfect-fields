/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericFiber
public import Surfaces.Eff.SmoothSection

/-! # Transversality on the generic fiber
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

variable {k : Type u} [Field k] {X P B : Scheme.{u}} [X.Over (Spec (.of k))]
  {a : X ⟶ P} {π : P ⟶ Spec (.of k)}

theorem extend_generic_point [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B]
    [IsProper π] (s : Spec (B.residueField (genericPoint B)) ⟶ P)
    (eq : s ≫ π = B.fromSpecResidueField (genericPoint B) ≫ B ↘ Spec (.of k)) :
    ∃ v : B ⟶ P, v ≫ π = B ↘ Spec (.of k) ∧ B.fromSpecResidueField (genericPoint B) ≫ v = s := by
  let _ : P.Over (Spec (.of k)) := ⟨π⟩
  have : IsProper (P ↘ Spec (.of k)) := ‹IsProper π›
  let j := Spec.map (B.residue (genericPoint B))
  have := generic_residue B
  have : IsIso j := inferInstanceAs (IsIso (Spec.map (B.residue (genericPoint B))))
  have w : (inv j ≫ s) ≫ P ↘ Spec (.of k) =
      B.fromSpecStalk (genericPoint B) ≫ B ↘ Spec (.of k) := by
    rw [Category.assoc, IsIso.inv_comp_eq, ← Category.assoc]
    exact eq
  refine ⟨Scheme.homOfFunctionField (valuation_stalk k B) _ w, by
    change _ ≫ P ↘ Spec (.of k) = _; rw [HomIsOver.comp_over], ?_⟩
  rw [Scheme.fromSpecResidueField, Category.assoc, Scheme.fromSpecStalk_homOfFunctionField]
  exact IsIso.hom_inv_id_assoc j s

namespace TransversePencil

variable (r : TransversePencil k a)

noncomputable abbrev field := r.B.residueField (genericPoint r.B)
noncomputable abbrev fiber := r.g.fiber (genericPoint r.B)
noncomputable abbrev incl : r.fiber ⟶ X := r.g.fiberι (genericPoint r.B)
noncomputable abbrev fiberOver := r.g.fiberOverSpecResidueField (genericPoint r.B)
noncomputable abbrev scalars : Spec r.field ⟶ Spec (.of k) :=
  r.B.fromSpecResidueField (genericPoint r.B) ≫ r.B ↘ Spec (.of k)

theorem constants :
    let _ := r.fiberOver
    Function.Bijective (baseRingToGlobalSections r.field r.fiber) :=
  generic_constants r.g

theorem triangle (ha : a ≫ π = X ↘ Spec (.of k)) :
    let _ := r.fiberOver
    (r.incl ≫ a) ≫ π = (r.fiber ↘ Spec r.field) ≫ r.scalars := by
  intro _
  rw [Category.assoc, ha, ← r.base, ← Category.assoc, incl, r.g.fiber_fac, Category.assoc]
  rfl

theorem generic_transverse (h : RegularSurface k X) [IsProper π]
    (ha : a ≫ π = X ↘ Spec (.of k)) : ¬ (Set.range (r.incl ≫ a)).Subsingleton := by
  intro sub
  have := h.integral
  obtain ⟨int, dom⟩ := generic_fiber_integral r.g
  let _ := r.fiberOver
  let x := Classical.arbitrary r.fiber
  obtain ⟨U, aff, hu, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (r.incl ≫ a) x ∈ (⊤ : P.Opens) from trivial)
  obtain ⟨s, hs⟩ := factor_affine r.constants (r.incl ≫ a) aff fun t ↦
    (sub (Set.mem_range_self t) (Set.mem_range_self x)).symm ▸ hu
  have := structure_epi (r.fiber ↘ Spec r.field)
  have eq : s ≫ π = r.scalars := by
    rw [← cancel_epi (r.fiber ↘ Spec r.field), ← Category.assoc]
    exact (congrArg (· ≫ π) hs).trans (r.triangle ha)
  obtain ⟨v, hπ, e⟩ := extend_generic_point (k := k) (B := r.B) s eq
  apply r.transverse v
  apply ext_of_isDominant_of_isSeparated π _ r.incl
  · rw [← Category.assoc, incl, r.g.fiber_fac, Category.assoc, e]
    exact hs
  · rw [Category.assoc, hπ, ha]
    exact r.base

theorem curve_generic (h : RegularSurface k X) [IsProper π]
    (ha : a ≫ π = X ↘ Spec (.of k)) :
    let _ := r.fiberOver
    r.fiber.IsCurveOver r.field := by
  intro _
  have := h.integral
  have := (generic_fiber_integral r.g).1
  have : IsProper (r.fiber ↘ Spec r.field) := inferInstanceAs
    (IsProper (Limits.pullback.snd r.g (r.B.fromSpecResidueField (genericPoint r.B))))
  have : Nonempty (TopologicalSpace.IrreducibleCloseds r.fiber) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  refine ⟨le_antisymm (surface_fiber_dimension r.g h _)
    ((WithBot.one_le_iff_pos _).mpr
      ((show 0 ≤ topologicalKrullDim r.fiber from Order.krullDim_nonneg).lt_of_ne ?_))⟩
  intro eq
  have := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp eq.symm
  exact r.generic_transverse h ha (Set.subsingleton_range _)

end TransversePencil

end Surfaces.Eff
