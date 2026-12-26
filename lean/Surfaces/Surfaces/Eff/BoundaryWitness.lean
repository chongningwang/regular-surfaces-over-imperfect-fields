/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoundaryMap
public import Surfaces.Eff.CurveTrace

/-! # A single nonzero boundary product determines the top character -/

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

theorem BoundaryPair.smul {w : D.Scaling n} {s : Rˣ} {h : s ^ n = 1} {x y : V}
    (p : BoundaryPair w s h x y) (r : R) : BoundaryPair w s h (r • x) (r • y) := by
  obtain ⟨F, hx, hy⟩ := p
  exact ⟨r • F, congrArg (r • ·) hx, fun g hg ↦ congrArg (r • ·) (hy g hg)⟩

end

open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_trivial)

variable {X Y : Over (Spec (.of k))} {q : Y ⟶ X} {d : PointAction (Mu.group k n) Y}
  (h : FiniteTorsor (H := Mu.group k n) d q) (w : D.Scaling n)


/-- A weight test on one nonzero class over the full group scheme. -/
def BoundaryWitness : Prop :=
  let s := fst (Mu.group k n) Y
  let x := snd (Mu.group k n) Y
  ∃ z : Cohomology ((pullback q.left).obj (𝟙_ X.left.Modules)) 2, z ≠ 0 ∧
    testClass (d.act s x).left (h.left s x) z =
      ((Mu.value s)⁻¹).val • testClass x.left rfl z

variable [IsIso Y.hom.appTop] {K : InvertibleSheaf Y.left}

private theorem rank_of_dual {V : Type u} [AddCommGroup V] [Module k V]
    (one : Module.finrank k (Module.Dual k V) = 1) : Module.finrank k V = 1 := by
  have := Module.finite_of_finrank_pos (R := k) (M := Module.Dual k V) (by rw [one]; exact one_pos)
  have := (Module.finite_dual_iff k).mp this
  rwa [Subspace.dual_finrank_eq] at one

theorem top_span (q : Y ⟶ X) (hy : TopLine 2 Y K) (b : LineFrame K (𝟙 Y.left))
    {z : Cohomology ((pullback q.left).obj (𝟙_ X.left.Modules)) 2} (hz : z ≠ 0)
    (t : Cohomology ((pullback q.left).obj (𝟙_ X.left.Modules)) 2) :
    ∃ r : Γ(Y.left, ⊤), r • z = t := by
  let _ : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  let O := InvertibleSheaf.trivial Y.left
  have dim : Module.finrank k (Cohomology O.obj 2) = 1 := by
    have eq : LineBundleClass.mk O * LineBundleClass.mk O = LineBundleClass.mk K := by
      rw [(LineFrame.nonempty_iff K).mp ⟨b⟩]
      simp [O, mk_trivial]
    obtain ⟨e⟩ := DualizingAt.dualSections (ω := K) hy.2.2 O O eq
    have one : Module.finrank k Γ(O.obj, ⊤) = 1 :=
      finrank_sections_of_trivial (Y := Y) (K := O) mk_trivial
    rw [e.finrank_eq] at one
    exact rank_of_dual one
  have rank := (cohomologyBaseLinearEquivOfIso k (pullbackObjUnitIso q.left ≪≫
    (InvertibleSheaf.trivialObjIsoUnit _).symm) 2).finrank_eq.trans dim
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' z hz).mp rank t
  rw [base_smul_cohomology] at ha
  exact ⟨_, ha⟩


omit [IsIso Y.hom.appTop] in
private theorem test_smul {T : Over (Spec (.of k))} (a : T ⟶ Y)
    {f : T.left ⟶ X.left} (e : a.left ≫ q.left = f)
    (r : Γ(Y.left, ⊤)) (t : Cohomology ((pullback q.left).obj (𝟙_ X.left.Modules)) 2) :
    testClass a.left e (r • t) = a.left.appTop r • testClass a.left e t := by
  rw [testClass, Scheme.Hom.cohomologyPullback_smul, LinearMap.map_smul, testClass]

attribute [local instance] SpecPoint.algebra

theorem BoundaryWitness.products (p : BoundaryWitness h)
    (hy : TopLine 2 Y K) (b : LineFrame K (𝟙 Y.left)) : BoundaryProducts h w := by
  obtain ⟨z, hz, pair⟩ := p
  intro t
  obtain ⟨r, rfl⟩ := top_span q hy b hz t
  let s := fst (Mu.group k n) Y
  let x := snd (Mu.group k n) Y
  have eq : (d.act s x).left.appTop = x.left.appTop := by
    rw [← cancel_epi Y.hom.appTop, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
      Over.w, Over.w]
  rw [test_smul x, test_smul (d.act s x), eq]
  exact (BoundaryPair.of_weight (w := w) (h := Mu.pow s) pair).smul _

end Surfaces.Eff.Binary
