/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CubicPoints
public import Surfaces.Eff.LocalKernel

public import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

/-! # Certifying an isogeny by coordinates on its kernel -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


namespace Elliptic

variable {k : Type} [Field k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

variable {W : WeierstrassCurve k} [W.IsElliptic] {n : ℕ} [NeZero n]

private theorem transfer_kernel (v : model W ⟶ model W) (i : Mu.group k n ⟶ model W)
    [IsMonHom i] (sq : IsPullback i (toUnit _) v η[model W]) :
    HasKernel W.toEllipticCurveGeom n := by
  have : IsProper (model W).hom := inferInstanceAs (IsProper W.projModelOver)
  have : GeometricallyIntegral (model W).hom :=
    inferInstanceAs (GeometricallyIntegral W.projModelOver)
  have : IsMonHom v := by
    apply isMonHom_of_one_hom
    rw [← IsMonHom.one_hom i, Category.assoc, sq.w, ← Category.assoc,
      toUnit_unique (η[Mu.group k n] ≫ toUnit _) (𝟙 _), Category.id_comp, IsMonHom.one_hom]
  let e := W.toEllipticCurveGeomOverIso.symm
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom W.toEllipticCurveGeomOverIso.inv)
  have : IsMonHom e.inv := inferInstanceAs (IsMonHom W.toEllipticCurveGeomOverIso.hom)
  apply of_kernel W.toEllipticCurveGeom (e.inv ≫ v ≫ e.hom) (i ≫ e.hom)
  exact sq.of_iso (Iso.refl _) e (Iso.refl _) e (by simp) (by simp) (by simp)
    (by simp only [Iso.refl_hom, Category.id_comp, IsMonHom.one_hom])

/-- A natural homogeneous formula on roots of unity. -/
structure Param (k : Type) [Field k] where
  point : ∀ {R : Type} [CommRing R], R → Fin 3 → R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (t : R), f ∘ point t = point (f t)

/-- One scheme morphism realizes the formula on all local test rings. -/
@[expose] def Param.Realized (P : Param k) (W : WeierstrassCurve k) (n : ℕ) : Prop :=
  ∃ i : Mu.group k n ⟶ model W, ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R]
    (s : SpecOver k R ⟶ Mu.group k n), At (s ≫ i) (P.point (Mu.scalar s))

omit [W.IsElliptic] [NeZero n] in
/-- A unit coordinate on the universal point suffices for realization. -/
theorem Param.realize (P : Param k)
    (well : ∀ {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] (t : R),
      t ^ n = 1 → (coeff W R).Equation (P.point t) ∧ ∃ i, IsUnit (P.point t i)) :
    P.Realized W n := by
  obtain ⟨eq, j, hj⟩ := well _ (Mu.coord_pow k n)
  obtain ⟨i, hi⟩ := At.exists_point eq hj
  refine ⟨i, ?_⟩
  intro R _ _ _ s
  obtain ⟨f, rfl⟩ := Mu.present s
  rw [Mu.scalar_map, ← P.natural]
  exact hi.map f

/-- The formula defines a homomorphism if the group law holds on local
test rings. Exactness is checked on the same test rings. -/
theorem Param.certify (P : Param k) (v : model W ⟶ model W)
    (points : P.Realized W n)
    (add : ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R]
      {a b : SpecOver k R ⟶ model W} {s t : R}, s ^ n = 1 → t ^ n = 1 →
      At a (P.point s) → At b (P.point t) → At (a * b) (P.point (s * t)))
    (inj : ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R]
      {a : SpecOver k R ⟶ model W} {s t : R}, s ^ n = 1 → t ^ n = 1 →
      At a (P.point s) → At a (P.point t) → s = t)
    (image : ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R]
      (a : SpecOver k R ⟶ model W), a ≫ v = 1 ↔ ∃ t : R, t ^ n = 1 ∧ At a (P.point t)) :
    HasKernel W.toEllipticCurveGeom n := by
  have : IsProper (model W).hom := inferInstanceAs (IsProper W.projModelOver)
  obtain ⟨i, act⟩ := points
  have : IsMonHom i := by
    refine LocalProbe.mon (G := Mu.group k n) (H := model W) i ?_
    intro R _ _ _ s t
    have e := act (s * t)
    rw [Mu.scalar_mul] at e
    exact e.unique (add (Mu.scalar_pow _) (Mu.scalar_pow _) (act s) (act t))
  apply transfer_kernel v i
  apply LocalProbe.kernel
  · intro R _ _ _ s t e
    have h := act s
    change s ≫ i = t ≫ i at e
    rw [e] at h
    exact Mu.scalar_inj (inj (Mu.scalar_pow s) (Mu.scalar_pow t) h (act t))
  · intro R _ _ _ a
    rw [image]
    constructor
    · rintro ⟨t, ht, ha⟩
      obtain ⟨s, rfl⟩ := Mu.scalar_exists (k := k) t ht
      exact ⟨s, (act s).unique ha⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, Mu.scalar_pow s, act s⟩

end Elliptic

end Surfaces.Eff
