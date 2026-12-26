/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.LiftedIntersections
import all Surfaces.Geonormal.FibreIncidence
import all Surfaces.Geonormal.HirzebruchTower
import all Surfaces.Geonormal.RankCount
import all Surfaces.Geonormal.RulingGeometry

/-! # Proposition 7.5 from local comparison on quadratic covers -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

variable [IsAlgClosed k] {Z : Scheme.{u}} {μ : A.X ⟶ Z} [IsModification μ]

/-- The remaining local input for any disjoint reduced branch locus with even
exceptional degrees. The comparison is on the normalization in the Kummer field
attached to the chosen local square root. -/
def CoverTheory (μ : A.X ⟶ Z) (z : Z) (p : ℕ) : Prop :=
  ∀ D, BranchLocus μ z D → ∃ w : RootWitness (A := A) D,
    ∀ V : QuadraticCover w.b, ∃ m, Nonempty (LiftedResolution μ w V p m)

theorem coverOfLongChain (g : TowerInputs t R S P) (span : SectionFibreSpan B S P)
    (blocks : t.Grouped R R.fibres)
    (positive : ∀ i : CodimensionOnePoint A.X, ¬ IsClosed {μ (i : A.X)} →
      0 < row A.regular i R.H)
    (count : (verticalPrimes μ R).card = t.transforms.length)
    (chosen : OverCentre μ R.A)
    (only : ∀ i : Exceptional.Vertex μ, ¬ IsClosed {R.ruling.g (i.val : A.X)} →
      R.A = primeDiv i.val)
    (h : LocalKernels μ R.p) (hp : 2 < R.p) (cover : CoverTheory μ h.special R.p) :
    R.CoverGeometry := by
  intro two f single _ ones len even
  let n := f.transforms.length - 1
  obtain ⟨k', hk⟩ := even
  have size : f.transforms.length = n + 1 := by omega
  obtain ⟨c⟩ := longFibreOfTower g span blocks two single ones size (by omega) (by omega)
  rw [singleOrder g blocks single, size] at count
  have ex := c.exhausts positive count chosen only
  have branch := LongFibre.branchLocus ex h
  obtain ⟨w, compare⟩ := cover _ branch
  obtain ⟨V⟩ := w.cover branch.nonzero
  obtain ⟨m, ⟨l⟩⟩ := compare V
  exact ⟨m, LongFibre.splitCurves g ex hp l⟩

variable [Z.Over (Spec (.of k))] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
  [IsProper (Z ↘ Spec (.of k))]

section
variable {s : ConductorData k Z R.p} [CharP k R.p] (d : Resolved s μ R.H)
  (large : 13 ≤ R.p) (tower : SectionTower μ t R S P)

theorem coverOfSetup (h : LocalKernels μ R.p) (cover : CoverTheory μ h.special R.p) :
    (assembled (baseOfSetup d large tower) (localOfSetup d large tower)).CoverGeometry := by
  let g := baseOfSetup d large tower
  let loc := localOfSetup d large tower
  obtain ⟨inputs, groups⟩ := assembled_spec g loc
  obtain ⟨i, hi, eq⟩ := tower.chosen
  obtain ⟨j, single, -⟩ := rulingOfSetup d tower.canonical tower.fibre large
  have only (l : CodimensionOnePoint A.X) (cl : IsClosed {μ (l : A.X)})
      (hor : ¬ IsClosed {R.ruling.g (l : A.X)}) : R.A = primeDiv l := by
    have hl : l ∈ horizontals μ R := (mem_horizontals _).mpr ⟨cl, hor⟩
    rw [single, Finset.mem_singleton] at hi hl
    rw [hl, ← hi, eq]
  have count := rankEqualityOfPicardNumber d.over d.rep s.pic s.cart g tower.span only
  exact coverOfLongChain inputs tower.span groups (positiveOffExceptional d.rep s.ample)
    count ⟨⟨i, ((mem_horizontals _).mp hi).1⟩, eq⟩
    (fun l hor ↦ only l.val l.property hor) h (show 2 < R.p by omega) cover
end

variable {p : ℕ} [CharP k p] {s : ConductorData k Z p} {H : SchemeWeilDivisor A.X}
  (d : Resolved s μ H) (large : 13 ≤ p) (theory : ResolutionTheory k)
  (can : CanonicalModel A) (r : NegativeRuling k A.X A.K) (gen : Scheme.genus k r.B = 0)
  (h : LocalKernels μ p) (cover : CoverTheory μ h.special p)

include cover in
theorem coverOfRuling :
    (modelOfRuling d large theory can r gen (h.discriminants (by omega)).total).CoverGeometry :=
  coverOfSetup d large
    (chosenTower d large theory can r gen (h.discriminants (by omega)).total).tower h cover

include d large theory can r gen h cover in
theorem excludedOfCoverTheory : False :=
  excludedOfLocalKernels d large theory can r gen h
    (coverOfRuling d large theory can r gen h cover)

end Surfaces.Geonormal.PointSequence
