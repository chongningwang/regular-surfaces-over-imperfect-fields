/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RankOneExclusion
public import Surfaces.Eff.CaseCLarge

/-! # The genus-one and anisotropic cases of Theorem 7.6 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ}

open PointSequence
open scoped MonoidalCategory

/-- The fibration in Proposition 3.2(1). Smoothness concerns the generic
fibre over the residue field of the generic point. -/
def GenusOneFibration (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop :=
  ∃ (B : Scheme.{u}) (_ : B.Over (Spec (.of k))) (_ : B.IsCurveOver k)
    (_ : IsNormalScheme B) (f : X ⟶ B),
    f ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k) ∧ IsProper f ∧ IsContraction f ∧
      Smooth (f.fiberToSpecResidueField (genericPoint B)) ∧
      GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint B)) ∧
      let _ : (f.fiber (genericPoint B)).Over (Spec (B.residueField (genericPoint B))) :=
        ⟨f.fiberToSpecResidueField (genericPoint B)⟩
      Module.finrank (B.residueField (genericPoint B))
        (Scheme.Modules.Cohomology (𝟙_ (f.fiber (genericPoint B)).Modules) 1) = 1

/-- The rank, anisotropy and negative curve used in the contraction argument.
Anisotropy is tested on integral divisors after clearing denominators. -/
def AnisotropicCase (h : RegularSurface k X) : Prop :=
  Module.rank ℤ (Family.NeronSeveri (X ↘ Spec (.of k))) = 2 ∧
    (∀ D, h.pairing D D = 0 → h.pairing D = 0) ∧ ∃ i, h.entry i i < 0

/-- A negative curve and a contraction whose target is geometrically nonnormal. -/
structure BadContraction (h : RegularSurface k X) where
  i : CodimensionOnePoint X
  negative : h.entry i i < 0
  W : Scheme.{u}
  over : W.Over (Spec (.of k))
  integral : IsIntegral W
  normal : IsNormalScheme W
  noeth : IsNoetherian W
  π : X ⟶ W
  modification : IsModification π
  base : let _ := over; π ≫ W ↘ Spec (.of k) = X ↘ Spec (.of k)
  contracted : IsClosed {π (i : X)}
  bad : let _ := over; ¬ GeomNormal k W

attribute [instance] BadContraction.over BadContraction.integral BadContraction.normal
  BadContraction.noeth

/-- The geometric content still needed from 7.3 for the chosen contraction.
Y and Z model the two normalizations, over the first root field and the
algebraic closure respectively. -/
def Transported {h : RegularSurface k X} (c : BadContraction h) (p : ℕ) : Prop :=
  ∃ (Y Z : Scheme.{u}) (_ : IsIntegral Y) (_ : IsNormalScheme Y) (_ : IsNoetherian Y)
    (_ : IsIntegral Z) (_ : IsNormalScheme Z) (_ : IsNoetherian Z)
    (_ : Z.Over (Spec (.of (AlgebraicClosure k))))
    (_ : IsProper (Z ↘ Spec (.of (AlgebraicClosure k))))
    (f : Y ⟶ c.W) (_ : IsDominant f) (_ : IsFinite f)
    (g : Z ⟶ Y) (_ : IsDominant g) (_ : IsAffineHom g)
    (j : CodimensionOnePoint Z → CodimensionOnePoint Y)
    (C : SchemeWeilDivisor Y) (D : SchemeWeilDivisor Z),
    RationalSurface (AlgebraicClosure k) Z ∧ topologicalKrullDim Z = 2 ∧
    ResolutionLocalData (AlgebraicClosure k) Z p ∧
    (∀ y, Frobenius.HeightOne p (f.stalkMap y).hom) ∧
    (∀ i : CodimensionOnePoint Z, g i = j i) ∧ Function.Surjective j ∧
    (∀ W : SchemeWeilDivisor c.W,
      ∃ Q : Scheme.CartierDivisor c.W, Q.toWeilDivisor = (2 : ℤ) • W) ∧
    (∀ Q : Scheme.CartierDivisor c.W, 0 ≤ Q.toWeilDivisor → Q.toWeilDivisor ≠ 0 →
      Q.toLineBundleClass.IsAmple) ∧
    0 ≤ C ∧ C ≠ 0 ∧ ConductorComparison g j C D ∧
    (let _ : ∀ t : CodimensionOnePoint Z,
        IsDiscreteValuationRing (Z.presheaf.stalk (t : Z)) :=
        fun t ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
     Canonical.TopDual (AlgebraicClosure k) Z (-((p - 1) • D)).sheaf) ∧
    Module.rank ℤ (Family.NeronSeveri (Z ↘ Spec (.of (AlgebraicClosure k)))) = 1 ∧
    Exceptional.CartierMultiples Z

variable [CharP k p]

theorem Transported.impossible {h : RegularSurface k X} {c : BadContraction h}
    (t : Transported c p) (large : 13 ≤ p) (geometry : SurfaceGeometryIn.{u} p)
    (plane : PlaneSquare (AlgebraicClosure k)) : False := by
  obtain ⟨Y, Z, yi, yn, yt, zi, zn, zt, zo, zp, f, fd, ff, g, gd, ga, j, C, D,
    rat, dim, loc, height, image, onto, twice, positive, eff, ne, compare, dual, pic, cart⟩ := t
  exact rankOneExclusion large (geometry _).toResolutionTheory plane rat dim loc f height
    g j image onto twice positive eff ne compare dual pic cart

/-- Assumption 3.1 and the consequences already proved using Eff. -/
structure Nonnormal (h : RegularSurface k X) (ω : InvertibleSheaf X) : Prop where
  canonical : IsCanonical k X ω
  numerical : NumTrivial k X (mk ω)
  integral : GeometricallyIntegral (X ↘ Spec (.of k))
  bad : ¬ GeomNormal k X
  picard : ∀ L, NumTrivial k X L → L = 1

/-- The inputs from 3.2, 3.3(4), 5.2, 7.2 and 7.3 kept separate for
the two branches of the proof. -/
structure CaseInputs (h : RegularSurface k X) (ω : InvertibleSheaf X) (p : ℕ) : Prop where
  dichotomy : Nonnormal h ω → GenusOneFibration k X ∨ AnisotropicCase h
  vanishing : Nonnormal h ω → Module.finrank k (Scheme.Modules.Cohomology (𝟙_ X.Modules) 1) = 0
  genusOne : GeometricallyIntegral (X ↘ Spec (.of k)) → mk ω = 1 →
    Module.finrank k (Scheme.Modules.Cohomology (𝟙_ X.Modules) 1) = 0 →
    GenusOneFibration k X → GeomNormal k X
  contraction : Nonnormal h ω → AnisotropicCase h → Nonempty (BadContraction h)
  transport : Nonnormal h ω → AnisotropicCase h → ∀ c : BadContraction h, Transported c p

/-- The contradiction over the reduced ground field. -/
theorem normalOfCases (large : 13 ≤ p) (geometry : SurfaceGeometryIn.{u} p)
    (plane : PlaneSquare (AlgebraicClosure k)) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω)) (cases : CaseInputs h ω p) :
    GeomNormal k X := by
  have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le k p (by omega)⟩
  by_contra bad
  have nn : Nonnormal h ω := ⟨can, num, large_integral (by omega) geometry h can num,
    bad, fun _ n ↦ caseC_large (by omega) geometry h can num bad n⟩
  rcases cases.dichotomy nn with fibre | anisotropic
  · exact bad (cases.genusOne nn.integral (nn.picard _ num) (cases.vanishing nn) fibre)
  obtain ⟨c⟩ := cases.contraction nn anisotropic
  exact (cases.transport nn anisotropic c).impossible large geometry plane

end Surfaces.Geonormal
