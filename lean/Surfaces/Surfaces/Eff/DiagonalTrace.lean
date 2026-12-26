/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GapAction
public import Surfaces.Eff.CanonicalPairing
public import Surfaces.Eff.DiagonalDuality

/-! # The binary symbol and the two torsor actions in the diagonal construction -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory LineFrame
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {H X Y A C : Over (Spec (.of k))} [GrpObj H]
  {d : PointAction H Y} {q : Y ⟶ X} {n : ℕ}

namespace Binary
attribute [local instance] SpecPoint.algebra

variable {D : Binary k} {K : InvertibleSheaf D.obj.left} {T : Over (Spec (.of k))}
  {x : T ⟶ SpecOver k (D.Chart 0)} {act : PointAction H D.obj}

theorem ActionComparison.symbol {ρ : FrameAction act K} (F : ActionComparison x ρ)
    {s : T ⟶ H} {a b : Γ(T.left, ⊤)ˣ} (h : ChartScaling act s a b)
    (e : act.act s (x ≫ D.incl 0) = x ≫ D.incl 0) :
    Intertwines x ρ s e (pulledSymbol (D.diagonal_relation a b h.xpower h.ypower)) := by
  have hf : Perfect x (lastForm x) := lastPerfect x
  apply (intertwines_iff x ρ s e _ _ (h.fiber x).symm (F.frame _ hf)).mpr
  have step := F.change s e _ _ (h.fiberLift x) _ _ hf (perfect_scale x hf (a * b))
    (fun z ↦ by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, Polynomial.eval_C]
      exact RootAlgebra.residue_transport _ _ h.ypower a z)
  exact step.trans (F.scalar _ hf _)

theorem Scaling.symbol [IsAffine T.left] (w : D.Scaling n) (c : LineFrame K (𝟙 D.obj.left))
    (s : T ⟶ Mu.group k n) (e : w.action.act s (x ≫ D.incl 0) = x ≫ D.incl 0) :
    Intertwines (H := Mu.group k n) x (w.gapAction c) s e
      (pulledSymbol (D.diagonal_relation _ _
        (w.chartScaling s).xpower (w.chartScaling s).ypower)) :=
  (w.comparison c x).symbol (w.chartScaling s) e

open SpecPoint

/-- The geometric center supplies the comparison over an epimorphic group test. -/
theorem Model.comparison_cover [NeZero n] (M : Model k n)
    (c : LineFrame (InvertibleSheaf.trivial M.data.curve) (𝟙 M.data.obj.left)) :
    ∃ (T : Over (Spec (.of k))) (s : T ⟶ Mu.group k n) (x : T ⟶ SpecOver k (M.data.Chart 0)),
      Epi s.left ∧ M.weights.action.act s (x ≫ M.data.incl 0) = x ≫ M.data.incl 0 ∧
      Nonempty (ActionComparison (H := Mu.group k n) x (M.weights.gapAction c)) := by
  let P := SpecOver k (AlgebraicClosure k)
  let G := Mu.group k n
  let s := fst G P
  let t := snd G P
  obtain ⟨f, hf⟩ := M.center
  let x := t ≫ specMap f
  have : Nonempty P.left := ⟨IsLocalRing.closedPoint (AlgebraicClosure k)⟩
  have : Surjective P.hom := ⟨Function.surjective_to_subsingleton _⟩
  have : IsAffine (G ⊗ P).left := by
    change IsAffine (Limits.pullback G.hom P.hom)
    have : IsAffine P.left := inferInstanceAs (IsAffine (Spec (.of (AlgebraicClosure k))))
    exact isAffine_of_isAffineHom (Limits.pullback.snd G.hom P.hom)
  refine ⟨_, s, x, ?_, ?_, ⟨M.weights.comparison c x⟩⟩
  · change Epi (Limits.pullback.fst G.hom P.hom)
    exact Flat.epi_of_flat_of_surjective _
  · simpa only [x, atChart, Category.assoc] using hf.fixed s t

end Binary

theorem FiniteTorsor.trivial_eigen [IsIso Y.hom.appTop]
    (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
    {K : InvertibleSheaf Y.left} (hy : TopLine n Y K)
    (hx : TopLine n X (InvertibleSheaf.trivial X.left)) (b : LineFrame K (𝟙 Y.left)) :
    FrameEigen (h.canonicalAction M I hy hx) b 1 := by
  have : IsProper Y.hom := hy.1
  have := M.finite
  let P := (h.canonicalPairing M I hy hx).toSplitDuality I.generates
  obtain ⟨χ, hw⟩ := FrameWeight.exists_weight h (h.inducedFrame M I P b)
  have eq := FrameWeight.order h hw
  rw [mk_trivial, orderOf_one, eq_comm, orderOf_eq_one_iff] at eq
  subst χ
  exact fun {_} s x ↦ (h.action_iff_weight M I P b 1).mpr hw s x

/-- Exterior product compatibility for three specified linearizations. -/
def TensorFrames {d : PointAction H A} {c : PointAction H C}
    {K : InvertibleSheaf A.left} {L : InvertibleSheaf C.left}
    (r : FrameAction d K) (t : FrameAction c L)
    (p : FrameAction (d.prod c) (exterior A C K L))
    (b : LineFrame K (𝟙 A.left)) (e : LineFrame L (𝟙 C.left)) : Prop :=
  ∃ w : LineFrame (exterior A C K L) (𝟙 (A ⊗ C).left),
    ∀ {T} (s : T ⟶ H) (z : T ⟶ A ⊗ C) (u v : Γ(T.left, ⊤)ˣ),
      let x := z ≫ fst A C
      let y := z ≫ snd A C
      r.pull s x rfl (b.atPoint (d.act s x)) = scale u (b.atPoint x) →
      t.pull s y rfl (e.atPoint (c.act s y)) = scale v (e.atPoint y) →
      p.pull s z rfl (w.atPoint ((d.prod c).act s z)) = scale (u * v) (w.atPoint z)

namespace Binary.Model

variable [NeZero n] (M : Model k n) (E : EllipticCurveGeom (Spec (.of k)))

/-- Only the product comparison for the two actual torsors is needed. -/
def ProductComparison : Prop :=
  ∀ (F : EllipticCurveGeom (Spec (.of k))) (i : Mu.group k n ⟶ E.toCommGrp.X)
    [IsMonHom i] (v : E.toCommGrp.X ⟶ F.toCommGrp.X) [IsMonHom v]
    (h : FiniteTorsor (H := Mu.group k n) (translate i) v)
    {Z : Over (Spec (.of k))} {q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z}
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q)
    {L : InvertibleSheaf Z.left} (z : TopLine 2 Z L)
    (p : TopLine 2 (E.toCommGrp.X ⊗ M.data.obj) (exterior E.toCommGrp.X M.data.obj
      (InvertibleSheaf.trivial E.toCommGrp.X.left) (InvertibleSheaf.trivial M.data.curve)))
    (B : HopfModel (Mu.group k n)) (I : BiIntegral k B.A) (b : _) (e : _),
    TensorFrames (H := Mu.group k n)
      (h.canonicalAction B I (Elliptic.top E) (Elliptic.top F)) (M.weights.gapAction e)
      (g.canonicalAction B I p z) b e

/-- The duality formula needed for this one pair of curves. -/
def ProductTop : Prop :=
  TopLine 2 (E.toCommGrp.X ⊗ M.data.obj) (exterior E.toCommGrp.X M.data.obj
    (InvertibleSheaf.trivial E.toCommGrp.X.left) (InvertibleSheaf.trivial M.data.curve))

omit [NeZero n] in
theorem top_of_products (products : ProductDuality k) : M.ProductTop E := by
  have : IsIntegral E.toCommGrp.X.left := E.isIntegral_carrier
  have : IsIntegral M.data.obj.left := M.regular.curve.toIsIntegral
  exact products (Elliptic.top E) M.regular.top

theorem order_of_product_top (p : M.ProductTop E) (compat : M.ProductComparison E)
    (F : EllipticCurveGeom (Spec (.of k))) (i : Mu.group k n ⟶ E.toCommGrp.X)
    [IsMonHom i] (v : E.toCommGrp.X ⟶ F.toCommGrp.X) [IsMonHom v]
    (h : FiniteTorsor (H := Mu.group k n) (translate i) v)
    {Z : Over (Spec (.of k))} {q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z}
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q)
    {L : InvertibleSheaf Z.left} (z : TopLine 2 Z L) : orderOf (LineBundleClass.mk L) = n := by
  have : IsProper E.toCommGrp.X.hom := E.proper
  have : IsIntegral E.toCommGrp.X.left := E.isIntegral_carrier
  have : IsIso E.toCommGrp.X.hom.appTop := Elliptic.constants E
  have : IsIntegral M.data.obj.left := M.regular.curve.toIsIntegral
  have := product_constants E.toCommGrp.X M.data.obj
  have : IsProper (E.toCommGrp.X ⊗ M.data.obj).hom := p.1
  obtain ⟨b⟩ := (nonempty_iff _).mpr (mk_trivial (X := E.toCommGrp.X.left))
  obtain ⟨e⟩ := (nonempty_iff _).mpr (mk_trivial (X := M.data.curve))
  obtain ⟨B⟩ := hopfModel (Mu.group k n)
  have := B.finite
  obtain ⟨I⟩ := B.integral (Or.inl inferInstance)
  obtain ⟨w, hw⟩ := compat F i v h g z p B I b e
  have a : FrameEigen (H := Mu.group k n) (g.canonicalAction B I p z) w
      (Mu.tautological k n) := by
    intro T s y
    have step := hw s y _ _ (h.trivial_eigen B I (Elliptic.top E) (Elliptic.top F) b s _)
      (M.weights.gapAction_eigen e s _)
    rwa [map_one, one_mul] at step
  let P := (g.canonicalPairing B I p z).toSplitDuality I.generates
  exact (FrameWeight.order g ((g.action_iff_weight B I P w _).mp a)).trans (Mu.order k n)

theorem order_of_product (products : ProductDuality k) (compat : M.ProductComparison E)
    (F : EllipticCurveGeom (Spec (.of k))) (i : Mu.group k n ⟶ E.toCommGrp.X)
    [IsMonHom i] (v : E.toCommGrp.X ⟶ F.toCommGrp.X) [IsMonHom v]
    (h : FiniteTorsor (H := Mu.group k n) (translate i) v)
    {Z : Over (Spec (.of k))} {q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z}
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q)
    {L : InvertibleSheaf Z.left} (z : TopLine 2 Z L) : orderOf (LineBundleClass.mk L) = n := by
  exact M.order_of_product_top E (M.top_of_products E products) compat F i v h g z

end Binary.Model

end Surfaces.Eff
