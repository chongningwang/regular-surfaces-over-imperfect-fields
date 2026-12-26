/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SectionContraction
public import Surfaces.Eff.BlowdownBounds
public import Surfaces.Eff.PrimeFiber

/-! # Construction of the section tower from a genus-zero ruling -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Surfaces.Red.RegularSurface Surfaces.Red.Modification
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A : Model k}
  {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [IsIntegral Z] [IsNormalScheme Z]
  [IsNoetherian Z] [IsProper (Z ↘ Spec (.of k))]
  {μ : A.X ⟶ Z} [IsModification μ]

/-- The polarization and the finitely many exceptional curves detect negative
squares. This bounds blowdowns on this resolution alone. -/
theorem shortOfSetup {R : RuledModel A.regular} {s : ConductorData k Z R.p}
    (d : Resolved s μ R.H) (hp : 0 < R.p) : ∃ n, ShortChains n A := by
  classical
  let E := (finite_exceptional A.regular μ).toFinset
  let T := insert R.H (E.image primeDiv)
  let a := T.equivFin
  let test : SchemeWeilDivisor A.X →ₗ[ℤ] (Fin T.card → ℤ) :=
    LinearMap.pi fun j ↦ A.regular.pairing (a.symm j).val
  refine ⟨_, shortChains_of_tests A test ?_⟩
  intro D h
  have zero (W) (hw : W ∈ T) : A.regular.pairing W D = 0 := by
    have z := congrFun h (a ⟨W, hw⟩)
    change A.regular.pairing (a.symm (a ⟨W, hw⟩)).val D = 0 at z
    rwa [Equiv.symm_apply_apply] at z
  have rank := pullbackRankOneOfPicardNumber (R := R) d.over d.rep s.pic (d.big hp)
  suffices A.regular.pairing D D = 0 from this.ge
  apply numericalZero (Z ↘ Spec (.of k)) s.cart rank (zero _ (Finset.mem_insert_self ..)) _ D
  intro i cl
  exact zero (primeDiv i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
    (show i ∈ E from Set.Finite.mem_toFinset _ |>.mpr cl)))

variable [IsAlgClosed k] {p : ℕ} {s : ConductorData k Z p}
  {H : SchemeWeilDivisor A.X}

/-- Keep the dualizing sheaf witness when resolving the target, so that
Castelnuovo contraction applies to the resulting model. -/
theorem ConductorData.resolveCanonical (s : ConductorData k Z p) (theory : ResolutionTheory k)
    (dim : topologicalKrullDim Z = 2) :
    ∃ (A : Model k) (μ : A.X ⟶ Z) (_ : IsModification μ) (H : SchemeWeilDivisor A.X),
      CanonicalModel A ∧ Nonempty (Resolved s μ H) := by
  have constants := (Z.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace k).2
  have bij : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k Z) := by
    refine ⟨(Scheme.Modules.baseRingToGlobalSections k Z).injective, fun x ↦ ?_⟩
    obtain ⟨z, rfl⟩ := constants x
    refine ⟨(Scheme.ΓSpecIso (.of k)).hom z, ?_⟩
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    simp
  obtain ⟨T, ω, K, E, min, can, hK, cycle⟩ :=
    s.boundary.resolve theory dim ⟨_, s.ample⟩ bij numTrivial_one
  let B : Model k := ⟨T.Y, T.over, T.regular, K, T.regular.serreTheory can hK⟩
  obtain ⟨D, hD⟩ := T.regular.line_surjective (pullback T.σ s.Q.toLineBundleClass)
  refine ⟨B, T.σ, T.modification, D, ⟨ω, can, hK⟩,
    ⟨⟨T.comm, fun i ↦ min.no_first_kind i.val i.property, hD, E, ?_⟩⟩⟩
  simpa only [pullback_one] using cycle

/-- A contraction over the original base with a relatively minimal endpoint.
The exponent e remains a parameter for the exceptional determinant. -/
structure HirzebruchTower (μ : A.X ⟶ Z) [IsModification μ] (H : SchemeWeilDivisor A.X)
    (r : NegativeRuling k A.X A.K) (p e : ℕ) where
  i : CodimensionOnePoint A.X
  F : SchemeWeilDivisor A.X
  B : Model k
  t : PointSequence A B
  q : NegativeRuling k B.X B.K
  a : q.B ≅ r.B
  j : CodimensionOnePoint B.X
  P : SchemeWeilDivisor B.X
  factor : t.morphism ≫ q.g ≫ a.hom = r.g
  minimal : RelMinimal B.regular q
  sectionDegree : horizontalDegree (onPrime q.g j) = 1
  tower : SectionTower μ t ⟨A.K, r, H, primeDiv i, F, [], p, e⟩ (primeDiv j) P

variable [CharP k p] (d : Resolved s μ H) (large : 13 ≤ p)
  (theory : ResolutionTheory k) (can : CanonicalModel A)
  (r : NegativeRuling k A.X A.K) (gen : Scheme.genus k r.B = 0)

include d large theory can gen in
/-- The ruling supplies its own fibre and the unique horizontal exceptional section. -/
theorem towerOfSetup (e : ℕ) : Nonempty (HirzebruchTower μ H r p e) := by
  obtain ⟨F, fib⟩ := degreeOneFibre r
  let R : RuledModel A.regular := ⟨A.K, r, H, 0, F, [], p, e⟩
  have hp : 13 ≤ R.p := large
  obtain ⟨i, single, one, -⟩ := rulingOfSetup (R := R) d rfl fib hp
  have cl := ((mem_horizontals i).mp (show i ∈ horizontals μ R by simp [single])).1
  have bound := shortOfSetup (R := R) d (by omega)
  obtain ⟨B, t, q, a, j, P, fac, min, sec, tower⟩ :=
    towerOfRuling (H := H) (p := p) (e := e) theory can bound gen one fib cl
  exact ⟨⟨i, F, B, t, q, a, j, P, fac, min, sec, tower⟩⟩

omit [Z.Over (Spec (.of k))] [IsIntegral Z] [IsNormalScheme Z] [AlgebraicGeometry.IsNoetherian Z]
  [IsProper (Z ↘ Spec (.of k))] [CharP k p] in
/-- Every closed fibre of the endpoint is a reduced prime of genus zero. -/
theorem HirzebruchTower.fibre {e : ℕ} (w : HirzebruchTower μ H r p e)
    (b : CodimensionOnePoint w.q.B) :
    ∃ l : CodimensionOnePoint w.B.X,
      CurvePull w.B.regular w.q.g (primeDiv b) (primeDiv l) ∧ curveGenus k l = 0 := by
  obtain ⟨l, hl⟩ := w.q.above w.B.serre b
  obtain ⟨D, c⟩ := curve_pull w.B.regular w.q.g (primeDiv b)
  have eq := w.minimal.whole_prime w.B.serre hl c
  subst D
  have sq := c.projection w.q.base (primeDiv l)
  rw [c.vertical, zero_mul] at sq
  have neg := c.projection w.q.base w.B.K
  have pos := base_point_pos k b
  rw [w.q.degree w.B.serre, w.B.regular.pairing_comm] at neg
  change row w.B.regular l w.B.K = -2 * baseDegree k (primeDiv b) at neg
  change row w.B.regular l (primeDiv l) = 0 at sq
  rw [row_prime] at sq
  have adj := w.B.serre.adjunction l
  rw [weightOne, neg, sq] at adj
  exact ⟨l, c, by omega⟩

/-- Fix one of the constructed contractions for the lattice and cover calculations. -/
def chosenTower (e : ℕ) : HirzebruchTower μ H r p e :=
  Classical.choice (towerOfSetup d large theory can r gen e)

def modelOfRuling (e : ℕ) : RuledModel A.regular :=
  let w := chosenTower d large theory can r gen e
  assembled (baseOfSetup d large w.tower) (localOfSetup d large w.tower)

theorem modelOfRuling_spec (e : ℕ) :
    let w := chosenTower d large theory can r gen e
    TowerInputs w.t (modelOfRuling d large theory can r gen e) (primeDiv w.j) w.P := by
  let w := chosenTower d large theory can r gen e
  exact (assembled_spec (baseOfSetup d large w.tower) (localOfSetup d large w.tower)).1

/-- Proposition 7.5 for a genus-zero ruling, with the remaining geometric
calculations stated on the assembled model of that ruling. -/
theorem excludedOfRationalRuling {e n : ℕ}
    (lattice : (modelOfRuling d large theory can r gen e).Lattice n)
    (double : (modelOfRuling d large theory can r gen e).CoverGeometry) : False :=
  excludedOfSetup d large (chosenTower d large theory can r gen e).tower lattice double

end Surfaces.Geonormal.PointSequence
