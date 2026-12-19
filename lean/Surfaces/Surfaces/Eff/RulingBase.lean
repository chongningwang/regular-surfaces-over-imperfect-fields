/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinRuling
public import Surfaces.Eff.RulingIndex

/-! # Stein factorization of a ruling after a map of surfaces

Use Stein factorization over the constants of the source. The base curve
on the target need only have a semilinear map from the new base.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k F : Type u} [Field k] [Field F] {X Y B : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of F))] [B.Over (Spec (.of k))]
  {K : SchemeWeilDivisor X}

structure CurveBase (F : Type u) [Field F] (Y : Scheme.{u}) [Y.Over (Spec (.of F))] where
  B : Scheme.{u}
  over : B.Over (Spec (.of F))
  curve : let _ := over; B.IsCurveOver F
  normal : IsNormalScheme B
  ample : ∃ L : LineBundleClass B, L.IsAmple
  g : Y ⟶ B
  base : let _ := over; g ≫ B ↘ Spec (.of F) = Y ↘ Spec (.of F)
  contraction : IsContraction g
  connected : ∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b})

namespace CurveBase

variable (b : CurveBase F Y)

instance : b.B.Over (Spec (.of F)) := b.over
instance : b.B.IsCurveOver F := b.curve
instance : IsNormalScheme b.B := b.normal
instance : IsContraction b.g := b.contraction

theorem full (s : RegularSurface F Y) :
    ∃ D M, s.line D = pullback b.g M ∧ D ≠ 0 ∧ FullFiber s b.g D (eulerDegree F M) := by
  have := Scheme.IsCurveOver.isNoetherian F b.B
  obtain ⟨z, _, cl⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := b.B))
  obtain ⟨D, M, rep, deg, eff, supp, -, ne⟩ := closed_fiber s cl (b.connected z cl)
  have pos : 0 < eulerDegree F M := deg.symm ▸ Int.natCast_pos.mpr
    (Nat.pos_of_ne_zero ((b.B ↘ Spec (.of F)).residueDegree_ne_zero_of_isClosed cl))
  have vert : fiberDegree b.g D = 0 := fiberDegree_vertical b.g fun i hi ↦
    vertical_prime (k := F) (((supp i).mp hi).symm ▸ cl)
  obtain ⟨y, hy⟩ := b.g.surjective z
  have mem : y ∈ b.g ⁻¹' {z} := hy
  rw [ne] at mem
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp mem
  exact ⟨D, M, rep, Finsupp.support_nonempty_iff.mp ⟨_, i.property⟩, pos, eff, vert,
    fiber_pairing s b.base rep⟩

theorem vertical (s : RegularSurface F Y) {H : SchemeWeilDivisor Y} {M : LineBundleClass b.B}
    (rep : s.line H = pullback b.g M) : fiberDegree b.g H = 0 := by
  obtain ⟨D, _, _, _, f⟩ := b.full s
  have z := f.projection H
  rw [s.pairing_comm, fiber_pairing s b.base rep, f.vertical, zero_mul] at z
  exact (mul_eq_zero.mp z.symm).resolve_right f.positive.ne'

noncomputable abbrev ruling {J : SchemeWeilDivisor Y}
    (neg : fiberDegree b.g J < 0) : NegativeRuling F Y J :=
  ⟨b.B, b.over, b.curve, b.normal, b.ample, b.g, b.base, b.contraction, b.connected, neg⟩

end CurveBase

open CategoryTheory.Limits in
theorem NegativeRuling.factor (r : NegativeRuling k X K) (s : RegularSurface F Y)
    (stein : SteinCurve F) (q : Y ⟶ X) [Surjective q] (v : Spec (.of F) ⟶ Spec (.of k))
    (comm : q ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of F)) ≫ v) :
    ∃ (b : CurveBase F Y) (j : b.B ⟶ r.B), b.g ≫ j = q ≫ r.g := by
  let _ := (Spec.preimage v).hom.toAlgebra
  have e : Spec.algebraMap k F = v := Spec.map_preimage v
  have := s.proper
  have := s.regularScheme
  have := s.integral
  let _ := Extend.over k F r.B
  let W := Extend k F r.B
  have sq : IsPullback (Extend.fst k F r.B) (W ↘ Spec (.of F))
      (r.B ↘ Spec (.of k)) (Spec.algebraMap k F) := Extend.square k F r.B
  have : IsProper (W ↘ Spec (.of F)) := MorphismProperty.of_isPullback sq inferInstance
  let f : Y ⟶ W := Limits.pullback.lift (q ≫ r.g) (Y ↘ Spec (.of F)) (by
    rw [Category.assoc, e, ← comm]
    exact congrArg (q ≫ ·) r.base)
  have fac : f ≫ Extend.fst k F r.B = q ≫ r.g := Limits.pullback.lift_fst _ _ _
  have : f.IsOver (Spec (.of F)) := ⟨Limits.pullback.lift_snd _ _ _⟩
  have dim : topologicalKrullDim W = 1 :=
    (topologicalKrullDim_pullback_Spec_map_of_field (L := F) _).trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := r.B) k)
  have non : ¬ (Set.range f).Subsingleton := by
    intro sub
    have eq (x y : Y) : (q ≫ r.g) x = (q ≫ r.g) y := by
      rw [← fac, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact congrArg (Extend.fst k F r.B) (sub (Set.mem_range_self x) (Set.mem_range_self y))
    have ss : Subsingleton r.B := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := (q ≫ r.g).surjective a
      obtain ⟨y, rfl⟩ := (q ≫ r.g).surjective b
      exact eq x y
    have := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr ss
    rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one k] at this
    contradiction
  obtain ⟨C, over, g, j, curve, normal, amp, base, ctr, conn, eq⟩ :=
    stein f (by rw [dim]; norm_num) non
  refine ⟨⟨C, over, curve, normal, amp, g, base, ctr, conn⟩, j ≫ Extend.fst k F r.B, ?_⟩
  exact (Category.assoc g j _).symm.trans ((congrArg (· ≫ Extend.fst k F r.B) eq).trans fac)

end Surfaces.Eff
