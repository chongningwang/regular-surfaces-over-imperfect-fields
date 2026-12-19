/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SurfaceProgram

/-! # Para-abelian maps under point blowdowns

Each nontrivial fiber lies in a curve of arithmetic genus zero. Such
a curve maps constantly even when its field of constants grows.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.IdealSheafData

variable {k : Type u} [Field k] {A B : Model k}

theorem ExceptionalFibers.trivial {s : Model.Step A B} (fibers : ExceptionalFibers s)
    (tr : TrivialAlbanese k B.X) : TrivialAlbanese k A.X := by
  have := A.regular.integral
  have := B.regular.integral
  have := B.regular.regularScheme
  have := s.over
  have := s.modification
  have := Modification.contraction s.f
  apply trivialAlbanese_of_constant A.regular.constants
  intro P π pa a ha
  let e := s.data.e
  let _ := curveOver k e
  have := A.regular.prime_curve e
  have sub : (Set.range (onPrime a e)).Subsingleton := by
    apply pa.genus_zero (𝟙 (Spec (.of k)))
    · rw [onPrime, Category.assoc, ha, Category.comp_id]
      rfl
    rw [Scheme.genus_def]
    exact s.data.first.finrank_cohomology_one_trivial_eq_zero k
  have mem {x : A.X} (sp : (e : A.X) ⤳ x) : a x ∈ Set.range (onPrime a e) := by
    have m : x ∈ Set.range (prime e).subschemeι := by
      rw [range_subschemeι]
      exact (LinearSystem.prime_mem e x).mpr sp
    obtain ⟨y, rfl⟩ := m
    exact Set.mem_range_self (f := onPrime a e) y
  have constant : Function.FactorsThrough a s.f := by
    intro x y eq
    by_cases same : x = y
    · exact congrArg a same
    exact sub (mem (fibers _ _ eq same)) (mem (fibers _ _ eq.symm (Ne.symm same)))
  obtain ⟨b, hb, -⟩ := Modification.descend s.f a constant
  have over : b ≫ π = B.X ↘ Spec (.of k) := by
    apply (cancel_epi s.f).mp
    rw [← Category.assoc, hb, ha, HomIsOver.comp_over]
    rfl
  rw [← hb, range_comp_subsingleton]
  exact tr.constant pa over

theorem Blowdowns.trivial (run : Blowdowns A B) (tr : TrivialAlbanese k B.X) :
    TrivialAlbanese k A.X := by
  induction run with
  | refl => exact tr
  | head _ fibers _ ih => exact fibers.trivial (ih tr)

end Surfaces.Eff
