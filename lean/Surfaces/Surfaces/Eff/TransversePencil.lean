/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MovingPrime
public import Surfaces.Eff.RulingBase
public import Surfaces.Eff.ConormalSystem
public import Surfaces.Eff.HorizontalImage

/-! # A second fibration in case B

The positive-characteristic semi-ampleness argument here only uses
surface cohomology, a square-zero prime of arithmetic genus one and
torsion of its normal bundle. The Stein factor contracts that prime,
while the original map to the para-abelian variety does not.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {i : CodimensionOnePoint X} {a : X ⟶ P}
  {π : P ⟶ Spec (.of k)} {ω : InvertibleSheaf X} {p : ℕ} [Fact p.Prime] [CharP k p]

include p in
theorem semiample_prime (sq : h.entry i i = 0) (gen : (curveGenus k i : ℤ) = weight k i)
    (tor : IsOfFinOrder (normalLine h i)) :
    ∃ (n : ℕ) (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)),
      mk L = h.line ((n + 1) • primeDiv i) ∧
        ((prime i).support : Set X) ⊆ L.obj.nonvanishingLocus s := by
  obtain ⟨_, L, rep, move⟩ := conormal_system (p := p) sq gen tor
  exact moving_prime sq L rep move

/-- A projective normal curve and a contraction through which a does not factor. -/
structure TransversePencil (k : Type u) [Field k] {X P : Scheme.{u}}
    [X.Over (Spec (.of k))] (a : X ⟶ P) extends CurveBase k X where
  transverse : ∀ v : B ⟶ P, g ≫ v ≠ a

theorem caseB_pencil (th : SurfaceInputs.{u} p) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω)) (nn : ¬ GeomNormal k X)
    (pa : ParaAbelian k π) (ha : a ≫ π = X ↘ Spec (.of k))
    (nc : ¬ (Set.range a).Subsingleton) : Nonempty (TransversePencil k a) := by
  obtain ⟨j, sq, gen, pow, nj⟩ := caseB_transverse th h can num nn pa ha nc
  have ord : IsOfFinOrder (normalLine h j) := orderOf_pos_iff.mp
    (Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one pow) (by decide))
  obtain ⟨n, L, s, line, sec⟩ := semiample_prime (p := p) sq gen ord
  obtain ⟨Y, over, f, U, proper, dim, comm, geom⟩ := pencil_of_section line sec
  obtain ⟨B, over', g, curve, normal, amp, base, contr, conn, cl⟩ :=
    stein_vertical (th.geometry k).stein h dim geom
  refine ⟨⟨⟨B, over', curve, normal, amp, g, base, contr, conn⟩, fun v eq ↦ ?_⟩⟩
  rw [← nj, ← eq] at nc
  exact not_closed_image nc cl

end Surfaces.Eff
