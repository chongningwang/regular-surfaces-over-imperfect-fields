/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ExceptionalLattice
import all Surfaces.Geonormal.FibreIncidence
import all Surfaces.Geonormal.HirzebruchTower
import all Surfaces.Geonormal.RankCount

/-! # Proposition 7.5 after constructing the exceptional lattice -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}
variable [IsAlgClosed k] {Z : Scheme.{u}} {μ : A.X ⟶ Z} [IsModification μ]
  [Z.Over (Spec (.of k))] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  [IsProper (Z ↘ Spec (.of k))]

section
variable {s : ConductorData k Z R.p} [CharP k R.p] (d : Resolved s μ R.H)
  (large : 13 ≤ R.p) (tower : SectionTower μ t R S P)

/-- The numerical lattice is constructed on the same enumeration of fibres
as the cover calculation. Its exceptional rank is one plus the number of centres. -/
theorem latticeOfSetup (det : exceptionalDet μ = 2 * R.p ^ R.e) :
    Nonempty ((assembled (baseOfSetup d large tower) (localOfSetup d large tower)).Lattice
      (t.transforms.length + 1)) := by
  let g := baseOfSetup d large tower
  let loc := localOfSetup d large tower
  obtain ⟨h, groups⟩ := assembled_spec g loc
  obtain ⟨i, hi, eq⟩ := tower.chosen
  obtain ⟨j, single, -⟩ := rulingOfSetup d tower.canonical tower.fibre large
  have only (l : CodimensionOnePoint A.X) (cl : IsClosed {μ (l : A.X)})
      (hor : ¬ IsClosed {R.ruling.g (l : A.X)}) : R.A = primeDiv l := by
    have hl : l ∈ horizontals μ R := (mem_horizontals _).mpr ⟨cl, hor⟩
    rw [single, Finset.mem_singleton] at hi hl
    rw [hl, ← hi, eq]
  have count := rankEqualityOfPicardNumber d.over d.rep s.pic s.cart g tower.span only
  exact latticeOfTower h tower.span groups (positiveOffExceptional d.rep s.ample)
    count ⟨i, eq⟩ only det
end

variable {p : ℕ} [CharP k p] {s : ConductorData k Z p} {H : SchemeWeilDivisor A.X}
  (d : Resolved s μ H) (large : 13 ≤ p) (theory : ResolutionTheory k)
  (can : CanonicalModel A) (r : NegativeRuling k A.X A.K) (gen : Scheme.genus k r.B = 0)
  (disc : LocalDiscriminants μ p)

theorem latticeOfRuling :
    Nonempty ((modelOfRuling d large theory can r gen disc.total).Lattice
      ((chosenTower d large theory can r gen disc.total).t.transforms.length + 1)) :=
  latticeOfSetup d large (chosenTower d large theory can r gen disc.total).tower disc.determinant

theorem excludedOfLocalDiscriminants
    (double : (modelOfRuling d large theory can r gen disc.total).CoverGeometry) : False := by
  obtain ⟨L⟩ := latticeOfRuling d large theory can r gen disc
  exact excludedOfRationalRuling d large theory can r gen L double

end Surfaces.Geonormal.PointSequence
