/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MonogenicComparison
public import Surfaces.Eff.EllipticDual
public import Surfaces.Eff.ProductDuality
public import Surfaces.Eff.NormalInputs

/-! # Canonical generators for a diagonal quotient

The comparison hypotheses concern duality on the factors, exterior
products and arbitrary finite maps. The order on the quotient is deduced
by character descent.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

open LineFrame

variable {k : Type u} [Field k] {H A C : Over (Spec (.of k))} [GrpObj H]

/-- Compatibility of pullback on dualizing frames with changing the acting
group and with exterior products of two proper integral curves. -/
structure FrameCompatibility (δ : FiniteFrameDuality k) : Prop where
  restrict : ∀ {H G Y : Over (Spec (.of k))} [GrpObj H] [GrpObj G]
    (i : H ⟶ G) [IsMonHom i] (d : PointAction G Y) (c : PointAction H Y)
    (_ : ∀ {T} (s : T ⟶ H) (x : T ⟶ Y), c.act s x = d.act (s ≫ i) x)
    {r : ℕ} {L : InvertibleSheaf Y.left} (top : TopLine r Y L)
    (b : LineFrame L (𝟙 Y.left)) (χ : Γ(G.left, ⊤)ˣ),
    FrameEigen (δ.action d top) b χ → FrameEigen (δ.action c top) b (unitMap i.left χ)
  product : ∀ {H A C : Over (Spec (.of k))} [GrpObj H]
    [IsIntegral A.left] [IsIntegral C.left] (d : PointAction H A) (c : PointAction H C)
    {K : InvertibleSheaf A.left} {L : InvertibleSheaf C.left}
    (a : TopLine 1 A K) (l : TopLine 1 C L) (p : TopLine 2 (A ⊗ C) (exterior A C K L))
    (b : LineFrame K (𝟙 A.left)) (e : LineFrame L (𝟙 C.left)),
    ∃ w : LineFrame (exterior A C K L) (𝟙 (A ⊗ C).left),
      ∀ {T} (s : T ⟶ H) (z : T ⟶ A ⊗ C) (u v : Γ(T.left, ⊤)ˣ),
        let x := z ≫ fst A C
        let y := z ≫ snd A C
        (δ.action d a).pull s x rfl (b.atPoint (d.act s x)) = scale u (b.atPoint x) →
        (δ.action c l).pull s y rfl (e.atPoint (c.act s y)) = scale v (e.atPoint y) →
        (δ.action (d.prod c) p).pull s z rfl (w.atPoint ((d.prod c).act s z)) =
          scale (u * v) (w.atPoint z)

/-- Classical comparisons for the order calculation, independent of the
parameter fields, isogenies and quotient surfaces. -/
structure DiagonalDuality (k : Type u) [Field k] where
  finite : FiniteFrameDuality k
  compatible : FrameCompatibility finite
  adjunction : Binary.FixedAdjunction finite
  products : ProductDuality k
  canonical : CanonicalExists k

variable {δ : FiniteFrameDuality k}

/-- Use functorial finite duality for the first projection to discharge
the fixed-point calculation in the diagonal examples. -/
def DiagonalDuality.ofMonogenic (δ : FiniteFrameDuality k) (c : FrameCompatibility δ)
    (h : Binary.MonogenicDuality δ) (p : ProductDuality k) (can : CanonicalExists k) :
    DiagonalDuality k :=
  ⟨δ, c, h.fixed, p, can⟩

theorem FrameCompatibility.translation (h : FrameCompatibility δ) [GrpObj A] [IsIso A.hom.appTop]
    (i : H ⟶ A) [IsMonHom i] {K : InvertibleSheaf A.left} (a : TopLine 1 A K)
    (b : LineFrame K (𝟙 A.left)) :
    FrameEigen (δ.action (translate i) a) b 1 := by
  have : IsProper A.hom := a.1
  have r : FrameEigen (δ.action (translate i) a) b (unitMap i.left 1) :=
    h.restrict i (translate (𝟙 A)) (translate i)
      (fun s x ↦ by simp [translate]) a b 1 ((δ.action _ a).invariant b)
  rw [map_one] at r
  exact fun {_} s x ↦ r s x

theorem FrameCompatibility.tensor (h : FrameCompatibility δ)
    [IsIntegral A.left] [IsIntegral C.left] {d : PointAction H A} {c : PointAction H C}
    {K : InvertibleSheaf A.left} {L : InvertibleSheaf C.left}
    {a : TopLine 1 A K} {l : TopLine 1 C L} (p : TopLine 2 (A ⊗ C) (exterior A C K L))
    {b : LineFrame K (𝟙 A.left)} {e : LineFrame L (𝟙 C.left)} {χ ψ : Γ(H.left, ⊤)ˣ}
    (hb : FrameEigen (δ.action d a) b χ) (he : FrameEigen (δ.action c l) e ψ) :
    ∃ w, FrameEigen (δ.action (d.prod c) p) w (χ * ψ) := by
  obtain ⟨w, hw⟩ := h.product d c a l p b e
  refine ⟨w, ?_⟩
  intro T s z
  rw [map_mul]
  exact hw s z _ _ (hb s _) (he s _)

namespace Binary.Model

variable {n : ℕ} [NeZero n] (M : Model k n)
  (E : EllipticCurveGeom (Spec (.of k))) (i : Mu.group k n ⟶ E.toCommGrp.X) [IsMonHom i]
  {Z : Over (Spec (.of k))} {q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z}

/-- The translation contributes weight zero and the binary curve weight one. -/
theorem canonical_order (D : DiagonalDuality k)
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q)
    {L : InvertibleSheaf Z.left} (z : TopLine 2 Z L) : orderOf (LineBundleClass.mk L) = n := by
  have : IsProper E.toCommGrp.X.hom := E.proper
  have : IsIntegral E.toCommGrp.X.left := E.isIntegral_carrier
  have : IsIso E.toCommGrp.X.hom.appTop := Elliptic.constants E
  have : IsIntegral M.data.obj.left := M.regular.curve.toIsIntegral
  have := product_constants E.toCommGrp.X M.data.obj
  have p := D.products (Elliptic.top E) M.regular.top
  obtain ⟨b⟩ := (nonempty_iff _).mpr (mk_trivial (X := E.toCommGrp.X.left))
  obtain ⟨e⟩ := (nonempty_iff _).mpr (mk_trivial (X := M.data.curve))
  obtain ⟨w, hw⟩ := D.compatible.tensor (H := Mu.group k n) p
    (D.compatible.translation (H := Mu.group k n) i (Elliptic.top E) b)
    (M.eigen D.adjunction e)
  rw [one_mul] at hw
  exact (canonical_order_of_eigen (H := Mu.group k n) D.finite g (Or.inl inferInstance)
    p z w hw).trans (Mu.order k n)

end Binary.Model

end Surfaces.Eff
