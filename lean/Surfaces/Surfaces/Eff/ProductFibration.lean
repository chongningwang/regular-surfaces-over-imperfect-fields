/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinFibration

/-! # A translation formula gives the Albanese fibration and quotient

This part of the structure theorem works over any field once a group
law and an equivariant action are given. The origin fiber is allowed
to be nonreduced or disconnected before the Stein argument.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A presentation of the original map, including a choice of origin
on its actual target. -/
@[expose] def AlbaneseQuotient (k : Type u) [Field k] {X P : Scheme.{u}}
    [X.Over (Spec (.of k))] (π : P ⟶ Spec (.of k)) (a : X ⟶ P) : Prop :=
  ∃ (_ : GrpObj (Over.mk π)) (_ : IsCommMonObj (Over.mk π))
    (w : a ≫ π = X ↘ Spec (.of k)),
    DiagonalQuotient (CommGrp.mk (Over.mk π))
      (Over.homMk a w : X.asOver (Spec (.of k)) ⟶ Over.mk π)

/-- The group scheme is an elliptic curve over k. -/
@[expose] def EllipticBase (k : Type u) [Field k] (E : CommGrp (Over (Spec (.of k)))) : Prop :=
  let _ : E.X.left.Over (Spec (.of k)) := ⟨E.X.hom⟩
  ∃ _ : E.X.left.IsCurveOver k, Smooth E.X.hom ∧ Scheme.genus k E.X.left = 1

variable {E : CommGrp (Over (Spec (.of k)))} {a : X.asOver (Spec (.of k)) ⟶ E.X}

/-- The actual fiber is a closed subscheme of X. -/
theorem origin_square :
    IsPullback (OriginFiber.incl a).left (OriginFiber a).hom a.left η[E.X].left := by
  have t : IsPullback (OriginFiber.incl a) (toUnit _) a η[E.X] := by
    rw [toUnit_unique (toUnit _) (Limits.pullback.snd a η[E.X])]
    exact IsPullback.of_hasPullback _ _
  exact IsPullback.map (Over.forget _) t

theorem product_fibration (stein : SteinCurve k) (torsors : GenusOneTorsors k)
    (h : RegularSurface k X) (A : Albanese k X E.X.hom a.left)
    (ell : EllipticBase k E) (m : MultiplicationIsogeny E)
    (quot : DiagonalQuotient E a) : IsContraction a.left := by
  let _ : E.X.left.Over (Spec (.of k)) := ⟨E.X.hom⟩
  obtain ⟨curve, sm, gen⟩ := ell
  have : Smooth (E.X.left ↘ Spec (.of k)) := sm
  have := A.target.1
  have section_eq : η[E.X].left ≫ E.X.hom = 𝟙 _ := Over.w _
  have := Scheme.Hom.isClosedImmersion_of_comp_eq_id _ section_eq
  let C := OriginFiber a
  let _ : C.left.Over (Spec (.of k)) := ⟨C.hom⟩
  let i : C.left ⟶ X := (OriginFiber.incl a).left
  have cl : IsClosedImmersion i :=
    (MorphismProperty.of_isPullback (origin_square (a := a)).flip inferInstance :
      IsClosedImmersion (OriginFiber.incl a).left)
  have := h.proper
  have over : i ≫ X ↘ Spec (.of k) = C.left ↘ Spec (.of k) :=
    Over.w _
  have : IsProper (C.left ↘ Spec (.of k)) := by rw [← over]; infer_instance
  have := closed_finite h i over
  obtain ⟨n, pos, -, -, _, _, q, sq, -⟩ := quot
  obtain ⟨fin, fl, -⟩ := m n pos
  let v := (multiply E n).left
  have : v.IsOver (Spec (.of k)) := ⟨Over.w _⟩
  have s : IsPullback q.left (fst E.X C).left a.left v := IsPullback.map (Over.forget _) sq
  have t : IsPullback (snd E.X C).left (fst E.X C).left
      (C.left ↘ Spec (.of k)) (E.X.left ↘ Spec (.of k)) :=
    (IsPullback.of_hasPullback E.X.hom C.hom).flip
  exact A.split_fibration stein torsors h gen v s t

theorem translation_fibration (stein : SteinCurve k) (torsors : GenusOneTorsors k)
    (h : RegularSurface k X) (A : Albanese k X E.X.hom a.left)
    (ell : EllipticBase k E) (m : MultiplicationIsogeny E)
    {n : ℕ} (pos : 0 < n) (d : Translation a (multiply E n)) :
    IsContraction a.left ∧ AlbaneseQuotient k E.X.hom a.left := by
  have q := d.presentation m pos
  exact ⟨product_fibration stein torsors h A ell m q,
    E.grp, E.comm, A.overBase, q⟩

end Surfaces.Eff
