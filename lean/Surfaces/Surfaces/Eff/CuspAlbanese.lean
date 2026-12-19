/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PathRigidity
public import Surfaces.Eff.CuspPaths

/-! # The Albanese of the product of the two cusps
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

variable {k : Type u} [Field k]
open scoped TensorProduct

theorem PolynomialPaths.albanese {R : Type u} [CommRing R] [Algebra k R]
    (h : PolynomialPaths k R) {Z : Over (Spec (.of k))} (r : SurfaceOver Z)
    (j : SpecOver k R ⟶ Z) [IsOpenImmersion j.left]
    (b : R →ₐ[k] AlgebraicClosure k) :
    let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
    TrivialAlbanese k Z.left := by
  intro _
  have reg : RegularSurface k Z.left := r
  have := reg.integral
  have : Nontrivial R := b.toRingHom.domain_nontrivial
  have : Nonempty (SpecOver k R).left := inferInstanceAs (Nonempty (PrimeSpectrum R))
  have ig := isIntegral_of_isOpenImmersion j.left
  have : IsDomain R := (affine_isIntegral_iff (.of R)).mp ig
  have den : DenseRange j.left := j.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  apply trivialAlbanese_of_constant reg.constants
  intro P π t f hf
  let a : Z ⟶ Over.mk π := Over.homMk f hf
  obtain ⟨T, cl, sub, le⟩ := h.constant (P := Over.mk π) t (j ≫ a) b
  apply sub.anti
  rintro _ ⟨z, rfl⟩
  exact den.induction_on (p := fun x ↦ f x ∈ T) z (cl.preimage f.continuous)
    (fun w ↦ le (Set.mem_range_self w))

namespace Binary

open Algebra.TensorProduct

variable (D E : Binary k)

@[expose] def pairChart : SpecOver k (D.Chart 0 ⊗[k] E.Chart 0) ⟶ D.obj ⊗ E.obj :=
  specPair k (D.Chart 0) (E.Chart 0) ≫ (D.incl 0 ▷ _) ≫ (_ ◁ E.incl 0)

instance pairChart_open : IsOpenImmersion (D.pairChart E).left := by
  have a : IsOpenImmersion (D.incl 0 ▷ SpecOver k (E.Chart 0)).left :=
    MorphismProperty.of_isPullback (Family.right_square _ _).flip (D.incl_open 0)
  have b : IsOpenImmersion (D.obj ◁ E.incl 0).left :=
    MorphismProperty.of_isPullback (Family.left_square _ _).flip (E.incl_open 0)
  rw [pairChart, Over.comp_left, Over.comp_left]
  infer_instance

theorem cusp_albanese {p : ℕ} [CharP k p] (hp : p = 2 ∨ p = 3) (a b : k)
    (r : SurfaceOver ((cusp a).obj ⊗ (cusp b).obj)) :
    let Z := (cusp a).obj ⊗ (cusp b).obj
    let _ : Z.left.Over (Spec (.of k)) := ⟨Z.hom⟩
    TrivialAlbanese k Z.left := by
  obtain ⟨f⟩ := cusp_geom_point a (AlgebraicClosure k)
  obtain ⟨g⟩ := cusp_geom_point b (AlgebraicClosure k)
  exact PolynomialPaths.albanese (PolynomialPaths.tensor (cusp_paths a hp) (cusp_paths b hp)) r
    ((cusp a).pairChart (cusp b)) (productMap f g)

end Binary

end

end Surfaces.Eff
