/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PerfectForm
public import Surfaces.Eff.SplitDuality

/-! # From transport of affine dual generators to comparison of split frames -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped TensorProduct

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {H T X Y : Over (Spec (.of k))}
  [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left} {L : InvertibleSheaf X.left}

open Scheme Scheme.Modules in
theorem LineFrame.ext_affine {w : T.left ⟶ X.left} {e f : LineFrame L w}
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (a : SpecOver k R ⟶ T),
      e.res a.left rfl = f.res a.left rfl) : e = f := by
  let S : Sieve (Over.mk w) := {
    arrows := fun _ a ↦ e.res a.left (Over.w a) = f.res a.left (Over.w a)
    downward_closed := by
      intro U V a ha b
      have eq := congrArg (fun z : LineFrame L U.hom ↦ z.res b.left (Over.w b)) ha
      rw [res_res, res_res] at eq
      exact eq }
  have mem : S ∈ (fpqcTopology.over X.left) (Over.mk w) := by
    rw [GrothendieckTopology.mem_over_iff]
    apply zariskiTopology_le_fpqcTopology
    apply zariskiTopology.superset_covering _ T.left.affineCover.mem_grothendieckTopology
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    intro U a ha
    obtain ⟨i⟩ := ha
    rw [Sieve.overEquiv_iff]
    let R := T.left.affineOpenCover.X i
    let g : Spec R ⟶ T.left := T.left.affineOpenCover.f i
    let : Algebra k R := (Spec.preimage (g ≫ T.hom)).hom.toAlgebra
    let t : SpecOver k R ⟶ T := Over.homMk g (Spec.map_preimage (g ≫ T.hom)).symm
    exact h R t
  have sheaf := (isSheaf_iff_isSheaf_of_type _ _).mp
    (frameSheaf L.obj (le_refl fpqcTopology)).property
  apply (sheaf _ mem).isSeparatedFor.ext
  exact fun _ _ ha ↦ ha

open FixedDual

/-- Unlinearized comparison for a fixed generator, with its affine description.
On affine probes one may vary the dual generator. Transport is required only
for the single universal point, with the dual acted on by inverse composition. -/
structure PairingFrames (q : Y ⟶ X) (L : InvertibleSheaf X.left) (ρ : FrameAction d K)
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
  affine : ∀ {T} {x : T ⟶ Y} {z : T ⟶ SpecOver k A} (_C : SplitChart q x z)
    {w} (_ : x.left ≫ q.left = w) {R : Type u} [CommRing R] [Algebra k R]
    (a : SpecOver k R ⟶ T) (φ : R ⊗[k] A →ₗ[R] R), Perfect φ →
    LineFrame K x.left → LineFrame L (a.left ≫ w)
  specialize : ∀ {T} {x : T ⟶ Y} {z : T ⟶ SpecOver k A} (C : SplitChart q x z)
    {w} (hx : x.left ≫ q.left = w) {R : Type u} [CommRing R] [Algebra k R]
    (a : SpecOver k R ⟶ T) (hf : Perfect (form R f)) (b : LineFrame K x.left),
    (frame C hx b).res a.left rfl = affine C hx a (form R f) hf b
  transport : ∀ {T} (s : T ⟶ H) {x y : T ⟶ Y} {z z' : T ⟶ SpecOver k A}
    (C : SplitChart q x z) (C' : SplitChart q y z')
    {R : Type u} [CommRing R] [Algebra k R] (a : SpecOver k R ⟶ T)
    (σ : R ⊗[k] A ≃ₐ[R] R ⊗[k] A) (p : A →ₐ[k] R ⊗[k] A)
    (_ : ∀ v, σ (1 ⊗ₜ[k] v) = p v)
    (_ : d.act ((specMap Algebra.TensorProduct.includeLeft ≫ a) ≫ s)
      (C.send (specMap Algebra.TensorProduct.includeLeft ≫ a)
        (specMap Algebra.TensorProduct.includeRight)) =
      C'.send (specMap Algebra.TensorProduct.includeLeft ≫ a) (specMap p))
    (e : d.act s x = y) {w} (hx : x.left ≫ q.left = w) (hy : y.left ≫ q.left = w)
    (φ : R ⊗[k] A →ₗ[R] R) (ψ : R ⊗[k] A →ₗ[R] R)
    (hφ : Perfect φ) (hψ : Perfect ψ) (_ : pull σ φ = ψ)
    (b : LineFrame K y.left),
    affine C hx a ψ hψ (ρ.pull s x e b) = affine C' hy a φ hφ b

/-- Form preservation on affine tests suffices for global chart independence. -/
def PairingFrames.toSplitDuality {q : Y ⟶ X} {ρ : FrameAction d K}
    {A : Type u} [CommRing A] [Algebra k A] [Module.Finite k A] {f : A →ₗ[k] k}
    (D : PairingFrames q L ρ f) (hf : f.IsFrobeniusFunctional) : SplitDuality q L ρ f where
  frame := D.frame
  scale := D.scale
  restrict := D.restrict
  change := by
    intro T s x y z z' C C' r hr _ hc e w hx hy b
    apply LineFrame.ext_affine
    intro R _ _ a
    obtain ⟨p, hp, he⟩ := hr R a
    obtain ⟨σ, hs, fix⟩ := lift_preserving hf hp
    have h := perfect_form R hf
    let i := specMap (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A) ≫ a
    have eq := hc i (specMap Algebra.TensorProduct.includeRight)
    rw [D.specialize C hx a h, D.specialize C' hy a h]
    exact D.transport s C C' a σ p.ofConv hs (eq.trans (congrArg (C'.send i) he))
      e hx hy _ _ h h fix b

end Surfaces.Eff
