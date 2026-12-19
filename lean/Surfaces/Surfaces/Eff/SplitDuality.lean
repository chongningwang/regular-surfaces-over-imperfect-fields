/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Linearization

/-! # Finite duality in split coordinates

For a finite flat map with split model Spec A over T, finite duality reads
Hom(A, k) ⊗ ω_X on the model. A Frobenius functional trivializes the first
factor. We use the resulting comparison at a marked point and its naturality
under base extension and changes of coordinates preserving the functional.

The classical input below concerns arbitrary finite flat maps, finite
algebras, and actions over the target. It requires no triviality of the
canonical lines and contains no assertion about characters or orders.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {P H T W X Y : Over (Spec (.of k))}
  {q : Y ⟶ X} {x : T ⟶ Y} {z : T ⟶ P}
  [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left} {L : InvertibleSheaf X.left}

/-- Finite duality in pointed charts, for one choice of linearization and
one generator of the linear dual of the finite coordinate algebra. -/
structure SplitDuality (q : Y ⟶ X) (L : InvertibleSheaf X.left) (ρ : FrameAction d K)
    {A : Type u} [CommRing A] [Algebra k A] (f : A →ₗ[k] k) where
  frame : ∀ {T} {x : T ⟶ Y} {z : T ⟶ SpecOver k A} (_C : SplitChart q x z)
    {w : T.left ⟶ X.left} (_ : x.left ≫ q.left = w), LineFrame K x.left ≃ LineFrame L w
  scale : ∀ {T} {x : T ⟶ Y} {z : T ⟶ SpecOver k A} (C : SplitChart q x z)
    {w} (hx : x.left ≫ q.left = w) (u : Γ(T.left, ⊤)ˣ) (b : LineFrame K x.left),
    frame C hx (LineFrame.scale u b) = LineFrame.scale u (frame C hx b)
  restrict : ∀ {T W : Over (Spec (.of k))} {x : T ⟶ Y} {z : T ⟶ SpecOver k A}
    (C : SplitChart q x z) (a : W ⟶ T) {y : W ⟶ Y} {z' : W ⟶ SpecOver k A}
    (C' : SplitChart q y z') (e : a ≫ x = y) (_ : a ≫ z = z')
    (_ : ∀ {U} (t : U ⟶ W) (g : U ⟶ SpecOver k A), C'.send t g = C.send (t ≫ a) g)
    {v w} (hx : x.left ≫ q.left = v) (hy : y.left ≫ q.left = w)
    (ha : a.left ≫ v = w) (b : LineFrame K x.left),
    (frame C hx b).res a.left ha =
      frame C' hy (b.res a.left (congrArg Over.Hom.left e))
  change : ∀ {T} (s : T ⟶ H) {x y : T ⟶ Y} {z z' : T ⟶ SpecOver k A}
    (C : SplitChart q x z) (C' : SplitChart q y z')
    (r : ∀ {W}, (W ⟶ T) → (W ⟶ SpecOver k A) → (W ⟶ SpecOver k A))
    (_ : PreservesDual f r) (_ : r (𝟙 T) z = z')
    (_ : ∀ {W} (a : W ⟶ T) (g : W ⟶ SpecOver k A),
      d.act (a ≫ s) (C.send a g) = C'.send a (r a g))
    (e : d.act s x = y) {w} (hx : x.left ≫ q.left = w) (hy : y.left ≫ q.left = w)
    (b : LineFrame K y.left),
    frame C hx (ρ.pull s x e b) = frame C' hy b

/-- Functoriality of the dualizing sheaf and finite duality with flat
base change, stated on generators in all finite split charts. -/
structure FiniteFrameDuality (k : Type u) [Field k] where
  action : ∀ {n : ℕ} {H Y : Over (Spec (.of k))} [GrpObj H] (d : PointAction H Y)
    {K : InvertibleSheaf Y.left}, TopLine n Y K → FrameAction d K
  comparison : ∀ {n : ℕ} {H X Y : Over (Spec (.of k))} [GrpObj H] (d : PointAction H Y)
    (q : Y ⟶ X) (_ : IsFinite q.left) (_ : Flat q.left)
    (_ : ∀ {T} (s : T ⟶ H) (x : T ⟶ Y), d.act s x ≫ q = x ≫ q)
    {K : InvertibleSheaf Y.left} {L : InvertibleSheaf X.left}
    (hy : TopLine n Y K) (_ : TopLine n X L)
    {A : Type u} [CommRing A] [Algebra k A] [Module.Finite k A] (f : A →ₗ[k] k)
    (_ : f.IsFrobeniusFunctional), SplitDuality q L (action d hy) f

end Surfaces.Eff
