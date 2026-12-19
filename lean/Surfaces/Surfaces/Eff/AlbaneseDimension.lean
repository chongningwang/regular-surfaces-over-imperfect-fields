/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Albanese
public import TauCeti.AlgebraicGeometry.Frobenius.Basic

/-! # Dimension under a factorization of Frobenius

We represent the root field by the original field with Frobenius as structure
map. Semilinear functoriality gives two maps of Albanese varieties. Both
composites are absolute Frobenius. Thus even the image dimensions agree,
without a separability or smoothness assumption on the sources.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k K : Type u} [Field k] [Field K] {X Y P Q : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
  {π : P ⟶ Spec (.of k)} {ρ : Q ⟶ Spec (.of K)} {a : X ⟶ P} {b : Y ⟶ Q}

theorem Albanese.semilinear (A : Albanese k X π a) (h : ParaAbelian K ρ)
    (i : Spec (.of k) ⟶ Spec (.of K))
    (g : X ⟶ Q) (hg : g ≫ ρ = (X ↘ Spec (.of k)) ≫ i) :
    ∃! f : P ⟶ Q, f ≫ ρ = π ≫ i ∧ a ≫ f = g := by
  have t := IsPullback.of_hasPullback ρ i
  obtain ⟨d, ⟨hd, ed⟩, un⟩ := A.universal _ (h.baseChange t) _
    (t.lift_snd g _ hg)
  refine ⟨d ≫ pullback.fst ρ i, ⟨by rw [Category.assoc, t.w, ← Category.assoc, hd],
    by rw [← Category.assoc, ed, t.lift_fst]⟩, ?_⟩
  rintro s ⟨hs, es⟩
  have e : t.lift s π hs = d := by
    apply un
    refine ⟨t.lift_snd _ _ _, t.hom_ext ?_ ?_⟩
    · rw [Category.assoc, t.lift_fst, t.lift_fst, es]
    · rw [Category.assoc, t.lift_snd, t.lift_snd, A.overBase]
  rw [← e, t.lift_fst]

theorem Albanese.semilinear_ext (A : Albanese k X π a) (h : ParaAbelian K ρ)
    (i : Spec (.of k) ⟶ Spec (.of K)) {f g : P ⟶ Q}
    (hf : f ≫ ρ = π ≫ i) (hg : g ≫ ρ = π ≫ i)
    (eq : a ≫ f = a ≫ g) : f = g :=
  (A.semilinear h i (a ≫ g) (by rw [Category.assoc, hg, ← Category.assoc, A.overBase])).unique
    ⟨hf, eq⟩ ⟨hg, rfl⟩

section Frobenius

variable {p : ℕ} [Fact p.Prime] [CharP k p]
  {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {ρ : Q ⟶ Spec (.of k)} {b : Y ⟶ Q}

theorem characteristic (k : Type u) [Field k] (p : ℕ) [CharP k p] :
    (p : Γ(Spec (.of k), ⊤)) = 0 := by
  simpa only [map_natCast, map_zero] using
    congr((Scheme.ΓSpecIso (.of k)).inv $(CharP.cast_eq_zero k p))

/-- The other composite is forced when the forward map is dominant. -/
theorem frobenius_reverse [IsReduced Y] [IsSeparated (Y ↘ Spec (.of k))]
    (g : X ⟶ Y) [IsDominant g] (hg : g ≫ (Y ↘ Spec (.of k)) = X ↘ Spec (.of k))
    (v : Y ⟶ X) (hv : v ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of k)) ≫
      (Spec (.of k)).frobenius p (characteristic k p))
    (eq : g ≫ v = X.frobenius p
      (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p))) :
    v ≫ g = Y.frobenius p
      (Scheme.natCast_eq_zero_of_hom (Y ↘ Spec (.of k)) (characteristic k p)) := by
  apply ext_of_isDominant_of_isSeparated (Y ↘ Spec (.of k)) _ g
  · rw [← Category.assoc, eq, Scheme.frobenius_naturality]
  · rw [Category.assoc, hg, hv, Scheme.frobenius_naturality]

/-- Eff, Lemma on Albanese dimensions, part (2), for any Frobenius factorization. -/
theorem Albanese.frobenius_dimension (A : Albanese k X π a) (B : Albanese k Y ρ b)
    [IsReduced Y] [IsSeparated (Y ↘ Spec (.of k))]
    (g : X ⟶ Y) [IsDominant g] (hg : g ≫ (Y ↘ Spec (.of k)) = X ↘ Spec (.of k))
    (v : Y ⟶ X) (hv : v ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of k)) ≫
      (Spec (.of k)).frobenius p (characteristic k p))
    (eq : g ≫ v = X.frobenius p
      (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p))) :
    topologicalKrullDim P = topologicalKrullDim Q ∧
      topologicalKrullDim (Set.range a) = topologicalKrullDim (Set.range b) := by
  have eq' := frobenius_reverse g hg v hv eq
  let i := (Spec (.of k)).frobenius p (characteristic k p)
  let FP := P.frobenius p (Scheme.natCast_eq_zero_of_hom π (characteristic k p))
  let FQ := Q.frobenius p (Scheme.natCast_eq_zero_of_hom ρ (characteristic k p))
  obtain ⟨d, ⟨hd, ed⟩, -⟩ := A.universal ρ B.target (g ≫ b)
    (by rw [Category.assoc, B.overBase, hg])
  obtain ⟨e, ⟨he, ee⟩, -⟩ := B.semilinear A.target i (v ≫ a)
    (by rw [Category.assoc, A.overBase, hv])
  have de : d ≫ e = FP := by
    refine A.semilinear_ext A.target i (by rw [Category.assoc, he, ← Category.assoc, hd])
      (Scheme.frobenius_naturality _ _ _) ?_
    rw [← Category.assoc, ed, Category.assoc, ee, ← Category.assoc, eq,
      Scheme.frobenius_naturality]
  have ed' : e ≫ d = FQ := by
    refine B.semilinear_ext B.target i (by rw [Category.assoc, hd, he])
      (Scheme.frobenius_naturality _ _ _) ?_
    rw [← Category.assoc, ee, Category.assoc, ed, ← Category.assoc, eq',
      Scheme.frobenius_naturality]
  let H : P ≃ₜ Q :=
    { toFun := d
      invFun := e
      left_inv := fun t ↦ (congrArg (fun l : P ⟶ P ↦ l t) de).trans (Scheme.frobenius_apply _ _)
      right_inv := fun t ↦ (congrArg (fun l : Q ⟶ Q ↦ l t) ed').trans (Scheme.frobenius_apply _ _)
      continuous_toFun := d.continuous
      continuous_invFun := e.continuous }
  have r : H '' Set.range a = Set.range b := by
    ext t
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨g x, congr($(ed.symm) x)⟩
    · rintro ⟨y, rfl⟩
      refine ⟨a (v y), ⟨_, rfl⟩, ?_⟩
      change (a ≫ d) (v y) = b y
      rw [ed]
      exact congrArg b ((congrArg (fun l : Y ⟶ Y ↦ l y) eq').trans (Scheme.frobenius_apply _ _))
  exact ⟨H.isHomeomorph.topologicalKrullDim_eq,
    ((H.image _).trans (Homeomorph.setCongr r)).isHomeomorph.topologicalKrullDim_eq⟩

end Frobenius

end Surfaces.Eff
