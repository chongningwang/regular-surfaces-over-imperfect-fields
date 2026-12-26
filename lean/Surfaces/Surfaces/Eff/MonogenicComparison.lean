/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FixedAdjunction
public import Surfaces.Eff.MonogenicDual

/-! # From functorial finite duality on monogenic fibers to fixed-point adjunction -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.Binary

universe u
open SpecPoint LineFrame Polynomial

attribute [local instance] SpecPoint.algebra

variable {k : Type u} [Field k] {D : Binary k} {H T : Over (Spec (.of k))} [GrpObj H]
  {K : InvertibleSheaf D.obj.left} {d : PointAction H D.obj} {s : T ⟶ H}
  (x : T ⟶ SpecOver k (D.Chart 0))

/-- The fiber of the first projection above the marked x-coordinate. -/
abbrev fiberParameter := aeval (coords x (D.x 0)) (D.branch 0)

abbrev FiberRing := RootAlgebra D.r (fiberParameter x)

/-- A chart point over the marked coordinate evaluates the monogenic fiber. -/
def evalFiber {U} (t : U ⟶ T) (z : U ⟶ SpecOver k (D.Chart 0))
    (h : coords z (D.x 0) = SpecPoint.res t (coords x (D.x 0))) :
    FiberRing x →ₐ[k] Γ(U.left, ⊤) :=
  RootAlgebra.lift (SpecPoint.res t) (coords z (D.y 0)) (by
    rw [D.relation 0 (coords z), h, fiberParameter, ← aeval_algHom_apply])

/-- A lift on the chart over the polynomial p on the base, inducing σ on
the marked fiber. Both identities are tested after arbitrary base change. -/
def FiberLift (d : PointAction H D.obj) (s : T ⟶ H)
    (p : Polynomial Γ(T.left, ⊤)) (σ : FiberRing x →ₐ[Γ(T.left, ⊤)] FiberRing x) : Prop :=
  ∀ {U} (t : U ⟶ T) (z : U ⟶ SpecOver k (D.Chart 0)),
    ∃ w : U ⟶ SpecOver k (D.Chart 0),
      d.act (t ≫ s) (z ≫ D.incl 0) = w ≫ D.incl 0 ∧
      coords w (D.x 0) = p.eval₂ (SpecPoint.res t).toRingHom (coords z (D.x 0)) ∧
      (∀ h : coords z (D.x 0) = SpecPoint.res t (coords x (D.x 0)),
        coords w (D.y 0) = evalFiber x t z h (σ (RootAlgebra.gen D.r (fiberParameter x))))

theorem ChartScaling.fiberLift {a b : Γ(T.left, ⊤)ˣ} (h : ChartScaling d s a b) :
    FiberLift x d s (C a.val * X) (RootAlgebra.dilate (fiberParameter x) h.ypower) := by
  intro U t z
  obtain ⟨w, hw, hx, hy⟩ := h.lift t z
  refine ⟨w, hw, ?_, ?_⟩
  · rw [hx, eval₂_mul, eval₂_C, eval₂_X]
    rfl
  · intro e
    rw [hy, RootAlgebra.dilate_gen, map_mul, evalFiber, RootAlgebra.lift_base,
      RootAlgebra.lift_gen]
    rfl

abbrev FiberForm := FiberRing x →ₗ[Γ(T.left, ⊤)] Γ(T.left, ⊤)

def Perfect (φ : FiberForm x) : Prop :=
  Function.Bijective ((LinearMap.mul Γ(T.left, ⊤) (FiberRing x)).compr₂ φ)

theorem perfect_scale {φ : FiberForm x} (h : Perfect x φ) (u : Γ(T.left, ⊤)ˣ) :
    Perfect x (u.val • φ) := by
  let e := LinearEquiv.smulOfUnit (M := FiberForm x) u
  exact e.bijective.comp h

/-- Finite duality with the base differential dx. A generator of the linear
dual gives a frame at the marked point. Pullback transports functionals by
precomposition with the inverse fiber map and pullback of the base differential.
No determinant or character is specified. -/
structure FiberComparison (δ : FiniteFrameDuality k) (top : TopLine 1 D.obj K) where
  frame : ∀ (φ : FiberForm x), Perfect x φ → LineFrame K (x ≫ D.incl 0).left
  scalar : ∀ (φ : FiberForm x) (h : Perfect x φ) (u : Γ(T.left, ⊤)ˣ),
    frame (u.val • φ) (perfect_scale x h u) = scale u (frame φ h)
  change : ∀ {G : Over (Spec (.of k))} [GrpObj G] (act : PointAction G D.obj)
    (g : T ⟶ G) (e : act.act g (x ≫ D.incl 0) = x ≫ D.incl 0)
    (p : Polynomial Γ(T.left, ⊤)) (σ : FiberRing x →ₐ[Γ(T.left, ⊤)] FiberRing x),
    FiberLift x act g p σ →
    ∀ (φ ψ : FiberForm x) (hφ : Perfect x φ) (hψ : Perfect x ψ),
      (∀ z, ψ (σ z) = p.derivative.eval (coords x (D.x 0)) * φ z) →
      (δ.action act top).pull g _ e (frame φ hφ) = frame ψ hψ

variable {x} {δ : FiniteFrameDuality k} {top : TopLine 1 D.obj K}

/-- The base differential contributes a, and contragredient transport of
the highest coefficient contributes b. The result holds for every frame. -/
theorem FiberComparison.determinant (F : FiberComparison x δ top)
    {a b : Γ(T.left, ⊤)ˣ} (h : ChartScaling d s a b)
    (e : d.act s (x ≫ D.incl 0) = x ≫ D.incl 0)
    (c : LineFrame K (x ≫ D.incl 0).left) :
    (δ.action d top).pull s _ e c = scale (a * b) c := by
  let φ := RootAlgebra.residue (fiberParameter x) D.pos
  have hφ : Perfect x φ := RootAlgebra.residue_perfect _ _
  have step := F.change d s e _ _ (h.fiberLift x) φ _ hφ (perfect_scale x hφ (a * b))
    (fun z ↦ by
      rw [derivative_C_mul, derivative_X, mul_one, eval_C]
      exact RootAlgebra.residue_transport _ _ h.ypower a z)
  rw [F.scalar φ hφ (a * b)] at step
  obtain ⟨u, rfl, _⟩ := exists_scale (F.frame φ hφ) c
  rw [FrameAction.scale, step, ← scale_mul, ← scale_mul, mul_comm u]

/-- The extra comparison needed for finite projections of binary charts. -/
def MonogenicDuality (δ : FiniteFrameDuality k) : Prop :=
  ∀ {D : Binary k} {K : InvertibleSheaf D.obj.left} (top : TopLine 1 D.obj K)
    {T : Over (Spec (.of k))} (x : T ⟶ SpecOver k (D.Chart 0)),
    Nonempty (FiberComparison x δ top)

theorem MonogenicDuality.fixed (h : MonogenicDuality δ) : FixedAdjunction δ := by
  intro D K top H T _ d s a b lift x e c
  obtain ⟨F⟩ := h top x
  exact F.determinant lift e c

theorem MonogenicDuality.equivariant (h : MonogenicDuality δ) : SymbolCompatibility δ :=
  (fixedAdjunction_iff δ).mp h.fixed

/-- For a binary model, one fiber comparison over a cover of μₙ suffices. -/
theorem Model.eigen_of_fiber {n : ℕ} (M : Model k n)
    (s : T ⟶ Mu.group k n) [Epi s.left] (x : T ⟶ SpecOver k (M.data.Chart 0))
    (e : M.weights.action.act s (x ≫ M.data.incl 0) = x ≫ M.data.incl 0)
    (F : FiberComparison x δ M.regular.top)
    (b : LineFrame (InvertibleSheaf.trivial M.data.curve) (𝟙 M.data.obj.left)) :
    FrameEigen (δ.action M.weights.action M.regular.top) b (Mu.tautological k n) := by
  intro U r y
  refine M.eigen_of_test (δ := δ) s x e ?_ b r y
  let c := b.atPoint (x ≫ M.data.incl 0)
  have h := M.weights.chartScaling s
  exact (intertwines_iff x _ s e _ _ (h.fiber x).symm c).mpr (F.determinant h e c)

end Surfaces.Eff.Binary
