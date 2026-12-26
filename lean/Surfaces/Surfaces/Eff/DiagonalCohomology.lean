/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineEffacement
public import Surfaces.Eff.ClassFaithful
public import Surfaces.Eff.BoundaryProducts
public import Surfaces.Eff.DiagonalExample

/-! # Exterior compatibility from top cohomology on the diagonal quotient -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u
open LineFrame

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))} {q : Y ⟶ X} {n : ℕ}
  {d : PointAction (Mu.group k n) Y}

/-- The unit of pullback and direct image splits on the chosen line. -/
def SplitOn (q : Y ⟶ X) (L : InvertibleSheaf X.left) : Prop :=
  ∃ r : (pushforward q.left).obj ((pullback q.left).obj L.obj) ⟶ L.obj,
    (pullbackPushforwardAdjunction q.left).unit.app L.obj ≫ r = 𝟙 L.obj

theorem FiniteTorsor.invariant_of_split [Nonempty X.left] [IsProper Y.hom]
    (h : FiniteTorsor (H := Mu.group k n) d q) {L : InvertibleSheaf X.left}
    (hx : TopLine 2 X L) (a : SplitOn q L) : h.InvariantClass L 2 := by
  have : IsProper X.hom := hx.1
  have := Scheme.IsSeparated.of_isSeparated X.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have := quasiSeparatedSpace_of_quasiSeparated Y.hom
  have := h.finite
  have := h.flat
  obtain ⟨r, hr⟩ := a
  obtain ⟨z, hz⟩ := top_nonzero hx
  let s := fst (Mu.group k n) Y
  let x := snd (Mu.group k n) Y
  let y := d.act s x
  have sq : IsPullback y.left x.left q.left q.left := IsPullback.map (Over.forget _) h.square
  have : Flat y.left := MorphismProperty.of_isPullback sq.flip h.flat
  have : Flat x.left := MorphismProperty.of_isPullback sq h.flat
  apply h.invariant_of_nonzero (L := L) (pullback_ne_of_split q.left L.obj r hr hz)
  exact (testClass_pull (effaceQC X.left) y.left q.left (h.left s x) L.obj 2 z).trans
    (testClass_pull (effaceQC X.left) x.left q.left rfl L.obj 2 z).symm

theorem FiniteTorsor.eigen_of_products [Nonempty X.left] [IsIso Y.hom.appTop]
    (h : FiniteTorsor (H := Mu.group k n) d q)
    {D : Binary k} (w : D.Scaling n)
    {L : InvertibleSheaf X.left} {K : InvertibleSheaf Y.left}
    (hy : TopLine 2 Y K) (hx : TopLine 2 X L)
    (B : HopfModel (Mu.group k n)) (I : BiIntegral k B.A)
    (b : LineFrame K (𝟙 Y.left)) (p : Binary.BoundaryProducts h w) (a : SplitOn q L) :
    FrameEigen (H := Mu.group k n) (h.canonicalAction B I hy hx) b (Mu.tautological k n) := by
  have : IsProper Y.hom := hy.1
  have inv := h.invariant_of_split hx a
  have := B.finite
  let P := (h.canonicalPairing B I hy hx).toSplitDuality I.generates
  have f : FrameWeight (H := Mu.group k n) d (h.inducedFrame B I P b)
      (Mu.tautological k n)⁻¹⁻¹ :=
    fun {_} s x _ u v ↦ h.weight_of_class _ (p.weight h w) inv s x u v
  rw [inv_inv] at f
  exact fun {_} s x ↦ (h.action_iff_weight B I P b _).mpr f s x

namespace Binary.Model

variable (M : Model k n) (E : EllipticCurveGeom (Spec (.of k)))

/-- The two geometric computations are independent of Hopf models, chosen
integrals and all choices of dualizing frames. -/
def TopProducts : Prop :=
  ∀ (i : Mu.group k n ⟶ E.toCommGrp.X) [IsMonHom i]
    {Z : Over (Spec (.of k))} {q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z}
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q)
    {L : InvertibleSheaf Z.left}, TopLine 2 Z L →
      BoundaryProducts g M.weights ∧ SplitOn q L

theorem productComparison_of_tests (top :
  ∀ (F : EllipticCurveGeom (Spec (.of k))) (i : Mu.group k n ⟶ E.toCommGrp.X) [IsMonHom i]
    (v : E.toCommGrp.X ⟶ F.toCommGrp.X) [IsMonHom v]
    (_h : FiniteTorsor (H := Mu.group k n) (translate i) v)
    {Z : Over (Spec (.of k))} {q : E.toCommGrp.X ⊗ M.data.obj ⟶ Z}
    (g : FiniteTorsor (H := Mu.group k n)
      (PointAction.prod (H := Mu.group k n) (translate i) M.weights.action) q)
    {L : InvertibleSheaf Z.left}, TopLine 2 Z L →
      IsProper (E.toCommGrp.X ⊗ M.data.obj).hom →
      BoundaryProducts g M.weights ∧ SplitOn q L) : M.ProductComparison E := by
  intro F i _ v _ h Z q g L z p B I b e
  have : IsProper E.toCommGrp.X.hom := E.proper
  have : IsIso E.toCommGrp.X.hom.appTop := Elliptic.constants E
  have := product_constants E.toCommGrp.X M.data.obj
  have : Nonempty M.data.obj.left := by
    have := M.regular.curve
    exact inferInstanceAs (Nonempty M.data.curve)
  have : Surjective M.data.obj.hom := ⟨Function.surjective_to_subsingleton _⟩
  have this_surj : Surjective (fst E.toCommGrp.X M.data.obj).left := by
    rw [Over.fst_left]
    infer_instance
  have : Nonempty Z.left := by
    have : IsIntegral E.toCommGrp.X.left := E.isIntegral_carrier
    obtain ⟨y, _⟩ := this_surj.surj (Classical.arbitrary E.toCommGrp.X.left)
    exact ⟨q.left y⟩
  obtain ⟨bd, pull⟩ := top F i v h g z p.1
  apply FrameEigen.tensorFrames (H := Mu.group k n)
    (h.trivial_eigen B I (Elliptic.top E) (Elliptic.top F) b) (M.weights.gapAction_eigen e)
  rw [one_mul]
  exact fun {_} s x ↦ g.eigen_of_products M.weights p z B I (globalBox b e) bd pull s x

theorem productComparison_of_top (top : M.TopProducts E) : M.ProductComparison E :=
  M.productComparison_of_tests E fun _ i _ _ _ _ _ _ g _ z _ ↦ top i g z

end Binary.Model

open Binary Elliptic Parameters

structure CohomologyInputs {k : Type} [Field k] {n : ℕ} [NeZero n]
    (M : Model k n) (E : EllipticCurveGeom (Spec (.of k))) : Prop where
  canonical : CanonicalExists k
  products : ProductDuality k
  top : M.TopProducts E

theorem CohomologyInputs.toProducts {k : Type} [Field k] {n : ℕ} [NeZero n]
    {M : Model k n} {E : EllipticCurveGeom (Spec (.of k))} (a : CohomologyInputs M E) :
    ProductInputs M E :=
  ⟨a.canonical, a.products, M.productComparison_of_top E a.top⟩

/-- The four examples with no frame comparison hypothesis. The two cohomological
inputs are the product boundary calculation and splitting of the unit. -/
theorem example_8_4_of_cohomology
    (a : CohomologyInputs quarticModel (extend four (Ground 2 2)))
    (b : CohomologyInputs cubicTwo (extend three (Ground 2 1)))
    (c : CohomologyInputs cubicThree (extend six (Ground 3 1)))
    (d : CohomologyInputs planeModel (extend six (Ground 3 2))) :
    Realizes quarticModel (extend four (Ground 2 2)) ∧
    Realizes cubicTwo (extend three (Ground 2 1)) ∧
    Realizes cubicThree (extend six (Ground 3 1)) ∧
    Realizes planeModel (extend six (Ground 3 2)) :=
  example_8_4_of_products ⟨a.toProducts, b.toProducts, c.toProducts, d.toProducts⟩

end Surfaces.Eff
