/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SymbolFiber

/-! # Computing the character on a binary curve by fixed-point adjunction -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Binary

open SpecPoint LineFrame

attribute [local instance] SpecPoint.algebra

variable {k : Type u} [Field k] {D : Binary k} {H T : Over (Spec (.of k))} [GrpObj H]

/-- A diagonal lift to the ambient affine plane which fixes the defining
equation. The chart identities are required after arbitrary base change. -/
structure ChartScaling (d : PointAction H D.obj) (s : T ⟶ H)
    (a b : Γ(T.left, ⊤)ˣ) : Prop where
  xpower : a ^ D.e = 1
  ypower : b ^ D.r = 1
  lift : ∀ {U} (t : U ⟶ T) (x : U ⟶ SpecOver k (D.Chart 0)),
    ∃ y : U ⟶ SpecOver k (D.Chart 0),
      d.act (t ≫ s) (x ≫ D.incl 0) = y ≫ D.incl 0 ∧
      coords y (D.x 0) = (unitMap t.left a).val * coords x (D.x 0) ∧
      coords y (D.y 0) = (unitMap t.left b).val * coords x (D.y 0)

/-- The polynomial lift in a scaling chart acts on the explicit adjunction
symbol by the determinant. Identifying this action with the abstract
dualizing action is the remaining comparison. -/
theorem ChartScaling.symbol {d : PointAction H D.obj} {s : T ⟶ H}
    {a b : Γ(T.left, ⊤)ˣ} (h : ChartScaling d s a b) :
    pulledSymbol (D.diagonal_relation a b h.xpower h.ypower) =
      Ideal.Quotient.mk (Hypersurface.ideal (D.relationPoly Γ(T.left, ⊤)))
        (MvPolynomial.C (a * b).val) • D.symbol Γ(T.left, ⊤) :=
  diagonal_symbol a b h.xpower h.ypower

/-- Local hypersurface adjunction input at a fixed point. The conormal
generator is unchanged, so the determinant acts on the dualizing fiber.
This law concerns a single fiber and does not require a global frame. -/
@[expose] def FixedAdjunction (δ : FiniteFrameDuality k) : Prop :=
  ∀ {D : Binary k} {K : InvertibleSheaf D.obj.left} (top : TopLine 1 D.obj K)
    {H T : Over (Spec (.of k))} [GrpObj H] (d : PointAction H D.obj)
    (s : T ⟶ H) (a b : Γ(T.left, ⊤)ˣ), ChartScaling d s a b →
    ∀ (x : T ⟶ SpecOver k (D.Chart 0)) (e : d.act s (x ≫ D.incl 0) = x ≫ D.incl 0)
      (c : LineFrame K (x ≫ D.incl 0).left),
      (δ.action d top).pull s _ e c = scale (a * b) c

/-- The frame identification intertwines pullback of the actual symbol with
the abstract action wherever the pulled-back line has a frame. -/
@[expose] def SymbolCompatibility (δ : FiniteFrameDuality k) : Prop :=
  ∀ {D : Binary k} {K : InvertibleSheaf D.obj.left} (top : TopLine 1 D.obj K)
    {H T : Over (Spec (.of k))} [GrpObj H] (d : PointAction H D.obj)
    (s : T ⟶ H) (a b : Γ(T.left, ⊤)ˣ) (h : ChartScaling d s a b)
    (x : T ⟶ SpecOver k (D.Chart 0)) (e : d.act s (x ≫ D.incl 0) = x ≫ D.incl 0),
    Nonempty (LineFrame K (x ≫ D.incl 0).left) →
    Intertwines x (δ.action d top) s e
      (pulledSymbol (D.diagonal_relation a b h.xpower h.ypower))

theorem ChartScaling.fiber {d : PointAction H D.obj} {s : T ⟶ H}
    {a b : Γ(T.left, ⊤)ˣ} (h : ChartScaling d s a b) (x : T ⟶ SpecOver k (D.Chart 0)) :
    fiberValue x (pulledSymbol (D.diagonal_relation a b h.xpower h.ypower)) = (a * b).val := by
  rw [h.symbol, fiberValue_smul, fiberValue_symbol, mul_one]

/-- The determinant law is exactly the equivariance missing from a bare frame
identification. The reverse implication also covers nonreduced test schemes. -/
theorem fixedAdjunction_iff (δ : FiniteFrameDuality k) :
    FixedAdjunction δ ↔ SymbolCompatibility δ := by
  constructor
  · intro adj D K top H T _ d s a b h x e frame
    obtain ⟨c⟩ := frame
    exact (intertwines_iff x (δ.action d top) s e _ _ (h.fiber x).symm c).mpr
      (adj top d s a b h x e c)
  · intro compat D K top H T _ d s a b h x e c
    exact (intertwines_iff x (δ.action d top) s e _ _ (h.fiber x).symm c).mp
      (compat top d s a b h x e ⟨c⟩)

variable {n : ℕ}

theorem Scaling.chartScaling (w : D.Scaling n) (s : T ⟶ Mu.group k n) :
    ChartScaling (H := Mu.group k n) w.action s (w.α 0 (Mu.value s)) (w.β 0 (Mu.value s)) := by
  obtain ⟨hx, hy⟩ := w.powers (Mu.pow s)
  refine ⟨by simpa only [α, ite_true] using hx, by simpa only [β, ite_true] using hy, ?_⟩
  intro U t x
  refine ⟨(w.chart 0).act (t ≫ s) x, w.on_chart 0 _ _, ?_, ?_⟩
  · simp only [action_coords, move_x, α, ite_true, Mu.comp, map_pow]
  · simp only [action_coords, move_y, β, ite_true, Mu.comp, map_pow]

/-- The character of the explicit symbol on every scheme-valued point of μₙ. -/
theorem Scaling.chart_symbol (w : D.Scaling n) (s : T ⟶ Mu.group k n) :
    pulledSymbol (D.diagonal_relation _ _ (w.chartScaling s).xpower (w.chartScaling s).ypower) =
      Ideal.Quotient.mk (Hypersurface.ideal (D.relationPoly Γ(T.left, ⊤)))
        (MvPolynomial.C (Mu.value s).val) • D.symbol Γ(T.left, ⊤) := by
  exact (w.chartScaling s).symbol.trans (by rw [w.determinant])

/-- A single equivariant comparison over a test scheme covering μₙ detects
the global character. No compatibility at other points is required. -/
theorem Model.eigen_of_test (M : Model k n) {δ : FiniteFrameDuality k}
    (s : T ⟶ Mu.group k n) [Epi s.left] (x : T ⟶ SpecOver k (M.data.Chart 0))
    (e : M.weights.action.act s (x ≫ M.data.incl 0) = x ≫ M.data.incl 0)
    (h : Intertwines x (δ.action M.weights.action M.regular.top) s e
      (pulledSymbol (M.data.diagonal_relation _ _
        (M.weights.chartScaling s).xpower (M.weights.chartScaling s).ypower)))
    (b : LineFrame (InvertibleSheaf.trivial M.data.curve) (𝟙 M.data.obj.left)) :
    FrameEigen (H := Mu.group k n) (δ.action (H := Mu.group k n) M.weights.action M.regular.top)
      b (Mu.tautological k n) := by
  let ρ := δ.action (H := Mu.group k n) M.weights.action M.regular.top
  obtain ⟨χ, hχ⟩ := FrameAction.scalar (H := Mu.group k n) ρ b
  let c := b.atPoint (x ≫ M.data.incl 0)
  have eq := (FrameEigen.fixed (H := Mu.group k n) hχ s _ e c).symm.trans
    ((intertwines_iff x ρ s e _ _ ((M.weights.chartScaling s).fiber x).symm c).mp h)
  rw [M.weights.determinant] at eq
  have same : χ = Mu.tautological k n := unitMap_injective_of_epi s.left (scale_inj eq)
  subst χ
  exact fun {_} r y ↦ hχ r y

/-- Specialize the comparison to the geometric center times the full group scheme. -/
theorem Model.eigen_of_compatibility (M : Model k n) {δ : FiniteFrameDuality k}
    (adj : SymbolCompatibility δ)
    (b : LineFrame (InvertibleSheaf.trivial M.data.curve) (𝟙 M.data.obj.left)) :
    FrameEigen (H := Mu.group k n) (δ.action (H := Mu.group k n) M.weights.action M.regular.top)
      b (Mu.tautological k n) := by
  let P := SpecOver k (AlgebraicClosure k)
  let G := Mu.group k n
  let s := fst G P
  let t := snd G P
  obtain ⟨f, hf⟩ := M.center
  let x := t ≫ specMap f
  have e : M.weights.action.act s (x ≫ M.data.incl 0) = x ≫ M.data.incl 0 := by
    simpa only [x, atChart, Category.assoc] using hf.fixed s t
  have : Nonempty P.left := ⟨IsLocalRing.closedPoint (AlgebraicClosure k)⟩
  have : Surjective P.hom := ⟨Function.surjective_to_subsingleton _⟩
  have : Epi s.left := by
    change Epi (Limits.pullback.fst G.hom P.hom)
    exact Flat.epi_of_flat_of_surjective _
  intro U r y
  refine M.eigen_of_test (δ := δ) s x e ?_ b r y
  exact adj (H := Mu.group k n) M.regular.top _ s _ _ (M.weights.chartScaling s) x e
    ⟨b.atPoint (x ≫ M.data.incl 0)⟩

/-- Test the multiplier at the fixed point over the algebraic closure.
Faithful flatness detects the original character, including nilpotents. -/
theorem Model.eigen (M : Model k n) {δ : FiniteFrameDuality k} (adj : FixedAdjunction δ)
    (b : LineFrame (InvertibleSheaf.trivial M.data.curve) (𝟙 M.data.obj.left)) :
    FrameEigen (H := Mu.group k n) (δ.action (H := Mu.group k n) M.weights.action M.regular.top)
      b (Mu.tautological k n) := by
  exact M.eigen_of_compatibility ((fixedAdjunction_iff δ).mp adj) b

end Binary

end Surfaces.Eff
