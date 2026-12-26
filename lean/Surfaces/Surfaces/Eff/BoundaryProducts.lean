/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CohomologyWeight
public import Surfaces.Eff.ExteriorAction

/-! # Computing the top weight from Čech products -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped TensorProduct CategoryTheory.MonObj

namespace Surfaces.Eff.Binary

universe u
open LineFrame Scaling

variable {k : Type u} [Field k] {D : Binary k} {n : ℕ}

section

variable {R : Type u} [CommRing R] [Algebra k R] {V : Type u} [AddCommGroup V] [Module R V]

/-- A product of a fixed first factor with an overlap boundary, computed
before and after coordinate substitution by the same linear map. -/
def BoundaryPair (w : D.Scaling n) (s : Rˣ) (h : s ^ n = 1) (x y : V) : Prop :=
  let a := Units.map (algebraMap R (R ⊗[k] D.Overlap)).toMonoidHom s
  let ha : a ^ n = 1 := by rw [← map_pow, h, map_one]
  let f : D.Overlap →ₐ[k] R ⊗[k] D.Overlap := Algebra.TensorProduct.includeRight
  ∃ F : R ⊗[k] Cohomology (𝟙_ D.curve.Modules) 1 →ₗ[R] V,
    x = F ((1 : R) ⊗ₜ[k] D.gapClass) ∧
    ∀ g : D.Overlap →ₐ[k] R ⊗[k] D.Overlap,
      (∀ i, g.comp (D.inc i) = w.move i a ha (f.comp (D.inc i))) →
      y = F (gapBoundary D R (g D.generator))

theorem BoundaryPair.transport {w : D.Scaling n} {s : Rˣ} {h : s ^ n = 1} {x y : V}
    (p : BoundaryPair w s h x y) : y = (s⁻¹).val • x := by
  obtain ⟨F, hx, hy⟩ := p
  obtain ⟨g, hg, he⟩ := (w.trace_iff s h s).mpr
    ((w.gap_inv _ h).trans (w.determinant _)).symm
  rw [hx, hy g hg, ← he, LinearMap.map_smul, ← mul_smul, Units.inv_mul, one_smul]

end

variable {X Y : Over (Spec (.of k))} {q : Y ⟶ X} {d : PointAction (Mu.group k n) Y}
  (h : FiniteTorsor (H := Mu.group k n) d q) (w : D.Scaling n)

attribute [local instance] SpecPoint.algebra

/-- Generation and naturality of the two pullbacks of top classes on the
product. This condition concerns only structure sheaf cohomology. -/
def BoundaryProducts : Prop :=
  let s := fst (Mu.group k n) Y
  let x := snd (Mu.group k n) Y
  ∀ z : Cohomology ((pullback q.left).obj (𝟙_ X.left.Modules)) 2,
    BoundaryPair w (Mu.value s) (Mu.pow s) (testClass x.left rfl z)
      (testClass (d.act s x).left (h.left s x) z)

theorem BoundaryProducts.weight (p : BoundaryProducts h w) :
    h.StructureWeight 2 (Mu.tautological k n)⁻¹ := by
  intro z
  rw [map_inv]
  exact (p z).transport

end Surfaces.Eff.Binary
