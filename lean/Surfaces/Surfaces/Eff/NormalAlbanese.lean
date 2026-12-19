/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.IrregularResolution
public import Surfaces.Eff.GeometricPencil

/-! # The two irregular alternatives over the ground field

The image of the geometric Albanese curve fills the Albanese target.
The generic point of the curve stays nonclosed under this map. This is
the only point needed to descend the transverse pencil.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k : Type u} [Field k] {X P S C : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {a : X ⟶ P} {p : ℕ}

theorem Albanese.iso_of_geometric (A : Albanese k X π a) (h : RegularSurface k X)
    {s : S ⟶ Spec (.of (AlgebraicClosure k))} {y : S ⟶ X}
    (sq : IsPullback y s (X ↘ Spec (.of k)) (Spec.algebraMap k (AlgebraicClosure k)))
    (pa : ParaAbelian (AlgebraicClosure k) s) : IsIso a := by
  obtain ⟨grp⟩ := pa.group
  have ab : ParaAbelian k (X ↘ Spec (.of k)) :=
    ⟨h.proper, Over.mk s, grp, y, pa.1, pa.geom, sq⟩
  obtain ⟨e, -, eq⟩ := ab.albanese.unique A
  rw [Category.id_comp] at eq
  rw [← eq]
  infer_instance

theorem Albanese.curve_covered [C.Over (Spec (.of (AlgebraicClosure k)))]
    [C.IsCurveOver (AlgebraicClosure k)] (A : Albanese k X π a)
    (h : RegularSurface k X) (nt : ¬ TrivialAlbanese k X)
    (b : C ⟶ P) [Surjective b] (closed : IsClosedMap b) :
    topologicalKrullDim P = 1 ∧ ¬ IsClosed {b (genericPoint C)} := by
  have := A.target.integral
  have := h.integral
  have ne : topologicalKrullDim P ≠ 0 := mt (A.dim_zero_iff h.constants).mp nt
  have : Nonempty (TopologicalSpace.IrreducibleCloseds P) :=
    ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
  have dim : topologicalKrullDim P = 1 := le_antisymm
    ((closed.specializingMap.topologicalKrullDim_le_of_surjective b.surjective).trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (AlgebraicClosure k)).le)
    ((WithBot.one_le_iff_pos _).mpr ((show 0 ≤ topologicalKrullDim P from
      Order.krullDim_nonneg).lt_of_ne ne.symm))
  refine ⟨dim, ?_⟩
  let _ : P.Over (Spec (.of k)) := ⟨π⟩
  have : IsProper (P ↘ Spec (.of k)) := A.target.1
  have : P.IsCurveOver k := ⟨dim⟩
  rw [b.genericPoint_eq_of_isDominant]
  exact curve_generic_not_closed k

variable [IsSepClosed k] [Fact p.Prime] [CharP k p]

include p in
theorem bielliptic_pencil (stein : SteinCurve k) (h : RegularSurface k X)
    (A : Albanese k X π a) (nt : ¬ TrivialAlbanese k X)
    [S.Over (Spec (.of (AlgebraicClosure k)))] {y : S ⟶ X}
    (sq : IsPullback y (S ↘ Spec (.of (AlgebraicClosure k))) (X ↘ Spec (.of k))
      (Spec.algebraMap k (AlgebraicClosure k)))
    (ell : BiellipticPencils (AlgebraicClosure k) S) :
    topologicalKrullDim P = 1 ∧ Nonempty (TransversePencil k a) := by
  have := h.proper
  have := A.target.1
  let K := AlgebraicClosure k
  let j := Spec.algebraMap k K
  let t := IsPullback.of_hasPullback π j
  let f := pullback.fst π j
  let ρ := pullback.snd π j
  have w : IsPullback y (S ↘ Spec (.of K)) (a ≫ π) j := by rw [A.overBase]; exact sq
  let g := t.lift (y ≫ a) (S ↘ Spec (.of K)) (by rw [Category.assoc]; exact w.w)
  have gf : g ≫ f = y ≫ a := t.lift_fst ..
  have gr : g ≫ ρ = S ↘ Spec (.of K) := t.lift_snd ..
  have top : IsPullback y g a f := IsPullback.of_bot (by rw [gr]; exact w) gf.symm t
  obtain ⟨C, o, c, normal, v, q, B, sur, -, qbase, qsur, z, cl, gen⟩ := ell
  obtain ⟨b, ⟨hb, fac⟩, -⟩ := B.universal ρ (A.target.baseChange t) g gr
  have := A.covered t top B.target v b hb fac
  have : Surjective y := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective (b ≫ f) := by
    have eq : v ≫ b ≫ f = y ≫ a := by rw [← Category.assoc, fac, gf]
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨s, rfl⟩ := (y ≫ a).surjective x
    exact ⟨v s, by rw [← Scheme.Hom.comp_apply, eq]⟩
  have : IsIntegralHom j :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom f := MorphismProperty.of_isPullback t.flip inferInstance
  have : IsProper ρ := (A.target.baseChange t).1
  have : IsProper (b ≫ ρ) := hb.symm ▸ B.target.1
  have := IsProper.of_comp b ρ
  obtain ⟨dim, ng⟩ := A.curve_covered h nt (b ≫ f) (b ≫ f).isClosedMap
  refine ⟨dim, geometric_pencil (p := p) stein h A sq q qbase cl ?_⟩
  rw [← Scheme.Hom.comp_apply, ← gf, ← fac, Category.assoc, Scheme.Hom.comp_apply, gen]
  exact ng

end Surfaces.Eff
