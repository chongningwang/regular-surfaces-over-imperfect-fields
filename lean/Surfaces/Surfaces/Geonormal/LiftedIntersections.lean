/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.QuadraticCover
import all Surfaces.Geonormal.RulingGeometry

/-! # Intersection columns on the quadratic normalization -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff Matrix
open Surfaces.Red.RegularSurface

namespace Surfaces.Geonormal.PointSequence

universe u
variable {k : Type u} [Field k] {A B : Model k} {R : RuledModel A.regular}
  {t : PointSequence A B} {S P : SchemeWeilDivisor B.X}
  {n m : ℕ}

variable {Z : Scheme.{u}} {μ : A.X ⟶ Z} {D : SchemeWeilDivisor A.X} {p : ℕ}
  {w : RootWitness (A := A) D} {V : QuadraticCover w.b}

/-- General comparison data for the exceptional primes of the local cover.
The kernel condition is the prime-to-p Kummer input on the punctured cover. -/
structure LiftedResolution (μ : A.X ⟶ Z) (w : RootWitness (A := A) D)
    (V : QuadraticCover w.b) (p m : ℕ) where
  prime : Fin m ↪ CodimensionOnePoint V.Y
  down : Fin m → SchemeWeilDivisor A.X
  above : ∀ x, ∃ i : Exceptional.Vertex μ, down x = primeDiv i.val ∧
    V.f (prime x) = w.lift i.val
  Y : Matrix (Fin m) (Fin m) ℤ
  symm : ∀ x y, Y x y = Y y x
  off : ∀ x y, x ≠ y → 0 ≤ Y x y
  σ : Equiv.Perm (Fin m)
  invol : Function.Involutive σ
  preserve : ∀ x, down (σ x) = down x
  action : ∀ x y, Y (σ x) (σ y) = Y x y
  orbit : ∀ x y, down y = down x → y = x ∨ y = σ x
  split : ∀ E, OverCentre μ E → RationalPrime A E → A.regular.pairing E D = 0 →
    ∃ x, down x = E ∧ σ x ≠ x
  fixed : ∀ x, A.regular.pairing (down x) D ≠ 0 → σ x = x
  separate : ∀ x, σ x ≠ x → Y x (σ x) = 0
  degree : Fin m → ℤ
  degreeOne : ∀ x, σ x ≠ x → degree x = 1
  projection : ∀ x, σ x ≠ x → ∀ y, Y y x + Y y (σ x) =
    degree y * A.regular.pairing (down y) (down x)
  kernel : ∀ q : ℕ, q.Prime → q ≠ p → ∀ v, reduction Y q *ᵥ v = 0 → v = 0

theorem rationalSection [IsAlgClosed k] (g : TowerInputs t R S P) (chosen : OverCentre μ R.A) :
    RationalPrime A R.A := by
  obtain ⟨i, eq⟩ := chosen
  refine ⟨_, eq, ?_⟩
  have h := (presentation g).adjunction
  rw [g.canonical, eq] at h
  change row A.regular i.val A.K + row A.regular i.val (primeDiv i.val) = -2 at h
  rw [row_prime] at h
  have adj := A.serre.adjunction i.val
  rw [weightOne] at adj
  omega

namespace LiftedResolution

variable (l : LiftedResolution μ w V p m)

theorem orient {a y : Fin m} (ha : l.σ a ≠ a) (hy : l.σ y ≠ y)
    (ne : l.down y ≠ l.down a) (meet : A.regular.pairing (l.down y) (l.down a) = 1) :
    ∃ u, l.down u = l.down y ∧ l.σ u ≠ u ∧ l.Y u a = 1 ∧ l.Y u (l.σ a) = 0 := by
  have s := l.projection a ha y
  rw [l.degreeOne y hy, meet] at s
  have := l.off y a (fun e ↦ ne (congrArg l.down e))
  have := l.off y (l.σ a) (fun e ↦ ne ((congrArg l.down e).trans (l.preserve a)))
  by_cases h : l.Y y a = 1
  · exact ⟨y, rfl, hy, h, by omega⟩
  refine ⟨l.σ y, l.preserve y, l.σ.injective.ne hy, ?_, (l.action y a).trans (by omega)⟩
  have e := l.action y (l.σ a)
  rw [l.invol a] at e
  omega

theorem columns {a u : Fin m} {b : ℕ} (hp : 2 < p)
    (ha : l.σ a ≠ a) (hu : l.σ u ≠ u) (ne : l.down a ≠ l.down u)
    (sa : A.regular.pairing (l.down a) (l.down a) = -(b : ℤ))
    (su : A.regular.pairing (l.down u) (l.down u) = -2)
    (meet : l.Y u a = 1) (cross : l.Y u (l.σ a) = 0)
    (rest : ∀ x, l.down x ≠ l.down a → l.down x ≠ l.down u →
      l.σ x = x ∧ A.regular.pairing (l.down x) (l.down a) = 0) :
    Nonempty (SplitCurves b p m) := by
  have au : a ≠ u := fun e ↦ ne (congrArg l.down e)
  have av : a ≠ l.σ u := fun e ↦ ne ((congrArg l.down e).trans (l.preserve u))
  have du : l.σ a ≠ u := fun e ↦ ne ((l.preserve a).symm.trans (congrArg l.down e))
  have dv := l.σ.injective.ne au
  have aa := l.projection a ha a
  rw [l.separate a ha, l.degreeOne a ha, sa, add_zero, one_mul] at aa
  have uu := l.projection u hu u
  rw [l.separate u hu, l.degreeOne u hu, su, add_zero, one_mul] at uu
  have va := l.action u (l.σ a)
  rw [l.invol a, cross] at va
  let δ (i : Fin m) : Fin m → ℤ := Pi.single i 1
  have entries (x : Fin m) :
      l.Y x a = -(b : ℤ) * (δ a) x + δ u x ∧
      l.Y x (l.σ a) = -(b : ℤ) * (δ (l.σ a)) x + δ (l.σ u) x ∧
      l.Y x u - l.Y x (l.σ u) =
        (δ a x - δ (l.σ a) x) -
          2 * (δ u x - δ (l.σ u) x) := by
    by_cases h : x = a
    · subst x
      simp [δ, ha.symm, au, av, aa, l.separate a ha, l.symm a u, l.symm a (l.σ u), meet, va]
    by_cases j : x = l.σ a
    · subst x
      simp [δ, ha, du, dv, l.symm (l.σ a) a, l.separate a ha, l.action, aa,
        l.symm (l.σ a) u, cross, l.symm a u, meet]
    by_cases r : x = u
    · subst x
      simp [δ, h, j, hu.symm, meet, cross, uu, l.separate u hu]
    by_cases s : x = l.σ u
    · subst x
      simp [δ, h, j, hu, va, l.action, meet, uu, l.symm (l.σ u) u, l.separate u hu]
    obtain ⟨fixed, zero⟩ := rest x (fun e ↦ (l.orbit a x e).elim h j)
      (fun e ↦ (l.orbit u x e).elim r s)
    have sum := l.projection a ha x
    rw [zero, mul_zero] at sum
    have eq := l.action x u
    rw [fixed] at eq
    have := l.off x a h
    have := l.off x _ j
    simp [δ, h, j, r, s, eq]
    omega
  exact ⟨l.Y, ordinaryDet l.Y hp l.kernel, a, l.σ a, u, l.σ u,
    ⟨ha.symm, au, av, du, dv, hu.symm⟩, funext fun x ↦ (entries x).1,
    funext fun x ↦ (entries x).2.1, funext fun x ↦ (entries x).2.2⟩

end LiftedResolution

theorem LongFibre.splitCurves [IsAlgClosed k] {c : LongFibre R n}
    (g : TowerInputs t R S P) (ex : c.Exhausts μ) (hp : 2 < R.p)
    {w : RootWitness (A := A) c.branch} {V : QuadraticCover w.b}
    (l : LiftedResolution μ w V R.p m) : Nonempty (SplitCurves R.data.b R.p m) := by
  obtain ⟨a, ea, ha⟩ := l.split _ ex.horizontal (rationalSection g ex.horizontal) c.avoidsSection
  obtain ⟨y, ey, hy⟩ := l.split _ ex.original c.original c.avoidsOriginal
  have ne : c.u ≠ R.A := by
    intro eq
    have h := c.fibre
    rw [eq, g.sectionDegree] at h
    contradiction
  obtain ⟨u, eu, hu, meet, cross⟩ := l.orient ha hy (by rwa [ey, ea])
    (by rw [ey, ea, pairing_comm, c.sectionPair])
  rw [ey] at eu
  refine l.columns hp ha hu (by rw [ea, eu]; exact ne.symm) ?_ (by rw [eu, c.square])
    meet cross ?_
  · rw [ea]
    change _ = -(((-A.regular.pairing R.A R.A).toNat : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr (presentation g).negative.le), neg_neg]
  intro x h j
  rw [ea] at h ⊢
  rw [eu] at j
  obtain ⟨i, eq, -⟩ := l.above x
  obtain ⟨r, er⟩ := ((ex.full _ ⟨i, eq⟩).resolve_left h).resolve_left j
  refine ⟨l.fixed x ?_, by rw [er, pairing_comm, c.sectionRoot]⟩
  rw [er, c.branchPair]
  split <;> decide

end Surfaces.Geonormal.PointSequence
