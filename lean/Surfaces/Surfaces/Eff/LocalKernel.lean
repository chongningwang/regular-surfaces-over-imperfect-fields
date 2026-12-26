/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MuPoints
public import Surfaces.Eff.DiagonalElliptic
public import Surfaces.Eff.EllipticDual
public import Surfaces.Eff.DualTranslation
public import Surfaces.Eff.SteinEuler
public import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # A finite kernel on local points gives an elliptic isogeny -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


namespace LocalProbe

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]

theorem mon [IsSeparated H.hom] (i : G ⟶ H)
    (m : ∀ {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]
      (a b : SpecOver k R ⟶ G), (a * b) ≫ i = (a ≫ i) * (b ≫ i)) : IsMonHom i := by
  constructor
  · apply ext
    intro R _ _ _ a
    have e := m (R := R) 1 1
    rw [one_mul] at e
    have z : (1 : SpecOver k R ⟶ G) ≫ i = 1 := by
      exact mul_left_cancel (e.symm.trans (mul_one _).symm)
    rw [← Category.assoc, toUnit_unique a (toUnit _)]
    exact z
  · apply ext
    intro R _ _ _ a
    have e := m (a ≫ fst _ _) (a ≫ snd _ _)
    rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc,
      Hom.mul_def] at e
    rw [e, ← Category.assoc]
    apply congrArg (· ≫ μ[H])
    apply CartesianMonoidalCategory.hom_ext <;> simp

omit [GrpObj G] in
open Limits in
theorem kernel [IsSeparated H.hom] [IsFinite G.hom] (v : H ⟶ H) (i : G ⟶ H)
    (inj : ∀ {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R],
      Function.Injective (fun s : SpecOver k R ⟶ G ↦ s ≫ i))
    (image : ∀ {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]
      (x : SpecOver k R ⟶ H), x ≫ v = 1 ↔ ∃ s, s ≫ i = x) :
    IsPullback i (toUnit _) v η[H] := by
  have w : i ≫ v = toUnit _ ≫ η[H] := by
    apply ext
    intro R _ _ _ a
    rw [← Category.assoc, ← Category.assoc a (toUnit _), toUnit_unique (a ≫ _) (toUnit _)]
    exact (image _).mpr ⟨a, rfl⟩
  let j := pullback.lift i (toUnit _) w
  have sq : IsPullback (pullback.fst v η[H]).left (pullback.snd v η[H]).left v.left η[H].left :=
    IsPullback.map (Over.forget _) (IsPullback.of_hasPullback v η[H])
  have : IsClosedImmersion η[H].left :=
    isClosedImmersion_of_comp_eq_id H.hom _ (Over.w η[H])
  have : IsClosedImmersion (pullback.fst v η[H]).left :=
    MorphismProperty.of_isPullback sq.flip inferInstance
  have : IsSeparated (pullback v η[H]).hom := by
    rw [← Over.w (pullback.fst v η[H])]
    infer_instance
  have : IsIso j := by
    apply iso
    intro R _ _ _
    constructor
    · intro a b h
      apply inj (R := R)
      simpa [j] using congrArg (· ≫ pullback.fst v η[H]) h
    · intro x
      have hx : (x ≫ pullback.fst v η[H]) ≫ v = 1 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc,
          toUnit_unique (x ≫ _) (toUnit _)]
        rfl
      obtain ⟨a, ha⟩ := (image _).mp hx
      refine ⟨a, ?_⟩
      apply pullback.hom_ext
      · simpa [j] using ha
      · exact toUnit_unique _ _
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso j) (pullback.lift_fst ..) (pullback.lift_snd ..)

end LocalProbe

namespace Elliptic

theorem of_kernel {k : Type} [Field k] (E : EllipticCurveGeom (Spec (.of k)))
    {n : ℕ} [NeZero n] (v : E.toCommGrp.X ⟶ E.toCommGrp.X) [IsMonHom v]
    (i : Mu.group k n ⟶ E.toCommGrp.X) [IsMonHom i]
    (sq : IsPullback i (toUnit _) v η[E.toCommGrp.X]) : HasKernel E n := by
  let A := E.toCommGrp.X
  let _ : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : A.left.IsCurveOver k := curve E
  have : IsProper A.hom := E.proper
  have : IsDominant v.left := by
    apply dominant_to_curve (k := k)
    intro sub
    have s : IsPullback i.left (Mu.group k n).hom v.left η[A].left :=
      IsPullback.map (Over.forget _) sq
    have : Function.Surjective i.left := by
      rw [← Set.range_eq_univ, Scheme.Pullback.range_fst_of_isPullback s]
      apply Set.eq_univ_of_forall
      intro x
      let z := IsLocalRing.closedPoint k
      have e : v.left (η[A].left z) = η[A].left z :=
        congrArg (fun g : Spec (.of k) ⟶ A.left ↦ g z)
          (congrArg Over.Hom.left (IsMonHom.one_hom v))
      exact ⟨z, e.symm.trans (sub (Set.mem_range_self _) (Set.mem_range_self _))⟩
    have : IsFinite (i.left ≫ A.hom) := by rw [Over.w]; infer_instance
    have := IsFinite.of_comp i.left A.hom
    have d := (i.left.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective
      ‹Function.Surjective i.left›).trans (Mu.group k n).hom.topologicalKrullDim_le
    have z : topologicalKrullDim (Spec (.of k)) = 0 :=
      TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr inferInstance
    rw [dimension E, z] at d
    exact one_pos.not_ge d
  have base : EllipticBase k E.toCommGrp :=
    ⟨curve E, SmoothOfRelativeDimension.smooth 1 E.structureMap, genus_one E⟩
  let f : E.toCommGrp ⟶ E.toCommGrp := InducedCategory.homMk (Grp.homMk v)
  have h := dominant_isogeny base base f ‹IsDominant v.left›
  exact ⟨E, i, inferInstance, v, inferInstance, sq, h.isFinite, h.flat, h.surjective⟩

end Elliptic

end Surfaces.Eff
