/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenusZero
public import Surfaces.Eff.FiberProjection

/-! # Curves mapping nontrivially to para-abelian varieties
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k F : Type u} [Field k] [Field F] {X Y P : Scheme.{u}} {π : P ⟶ Spec (.of k)}

theorem range_comp_subsingleton (g : Y ⟶ X) [Surjective g] (a : X ⟶ P) :
    (Set.range (g ≫ a)).Subsingleton ↔ (Set.range a).Subsingleton := by
  have eq : Set.range (g ≫ a) = Set.range a := by
    change Set.range (a ∘ g) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr g.surjective, Set.image_univ]
  rw [eq]

theorem ParaAbelian.line_constant [IsAlgClosed F] (h : ParaAbelian k π)
    (v : Spec (.of F) ⟶ Spec (.of k)) {g : (projectiveLine.toOver F).left ⟶ P}
    (e : g ≫ π = (projectiveLine.toOver F).hom ≫ v) : (Set.range g).Subsingleton := by
  have sq := IsPullback.of_hasPullback π v
  let b := sq.lift g _ e
  have z := (h.baseChange sq).noRationalCurves b (sq.lift_snd ..)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have eq : b x = b y := z (Set.mem_range_self x) (Set.mem_range_self y)
  rw [← sq.lift_fst g _ e]
  exact congrArg (Limits.pullback.fst π v) eq

theorem ParaAbelian.genus_zero [X.Over (Spec (.of F))] [X.IsCurveOver F]
    (h : ParaAbelian k π) (v : Spec (.of F) ⟶ Spec (.of k))
    {a : X ⟶ P} (over : a ≫ π = (X ↘ Spec (.of F)) ≫ v)
    (gen : Scheme.genus F X = 0) : (Set.range a).Subsingleton := by
  obtain ⟨g, surj, hg⟩ := genus_zero_dominated (AlgebraicClosure F) gen
  rw [← range_comp_subsingleton g]
  exact h.line_constant (Spec.algebraMap F (AlgebraicClosure F) ≫ v)
    (by rw [Category.assoc, over, ← Category.assoc, hg, Category.assoc])

open RegularSurface Scheme.Modules

variable [X.Over (Spec (.of F))] (r : RegularSurface F X)

include r in
theorem genus_lower (h : ParaAbelian k π) (v : Spec (.of F) ⟶ Spec (.of k))
    {a : X ⟶ P} (over : a ≫ π = (X ↘ Spec (.of F)) ≫ v)
    {i : CodimensionOnePoint X} (nc : ¬ (Set.range (onPrime a i)).Subsingleton) :
    weight F i ≤ (curveGenus F i : ℤ) := by
  let _ := curveOver F i
  have := r.prime_curve i
  have pos : 0 < Scheme.genus F (prime i).subscheme :=
    Nat.pos_of_ne_zero fun e ↦ nc (h.genus_zero v (by
      rw [onPrime, Category.assoc, over, ← Category.assoc]; rfl) e)
  rw [Scheme.genus_def] at pos
  have div := finrank_cohomology_zero_trivial_dvd_finrank_cohomology F
    (isField_of_universallyClosed F ((prime i).subscheme ↘ Spec (.of F)))
    (InvertibleSheaf.trivial (prime i).subscheme).obj 1
  exact Int.ofNat_le.mpr (Nat.le_of_dvd pos div)

theorem nonconstant_iff [Nonempty X] (hc : Function.Bijective (baseRingToGlobalSections F X)) :
    ¬ TrivialAlbanese F X ↔ ∃ (P : Scheme.{u}) (π : P ⟶ Spec (.of F)) (a : X ⟶ P),
      ParaAbelian F π ∧ a ≫ π = X ↘ Spec (.of F) ∧ ¬ (Set.range a).Subsingleton := by
  refine ⟨fun nt ↦ ?_, ?_⟩
  · by_contra h
    apply nt
    apply trivialAlbanese_of_constant hc
    intro P π pa a comm
    by_contra nc
    exact h ⟨P, π, a, pa, comm, nc⟩
  rintro ⟨P, π, a, pa, comm, nc⟩ t
  exact nc (t.constant pa comm)

end Surfaces.Eff
