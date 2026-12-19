/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DominatedImage
public import Surfaces.Eff.Geometric

/-! # An Albanese image covered by a para-abelian variety

Flat base change preserves schematic dominance onto the image. If the
geometric map factors through a surjection to a para-abelian variety,
the image itself is para-abelian. Universality forces surjectivity.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k : Type u} [Field k] {X P Q S B : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {a : X ⟶ P}

theorem Albanese.of_image (A : Albanese k X π a) [IsProper a]
    (pa : ParaAbelian k (a.imageι ≫ π)) : Surjective a := by
  obtain ⟨r, ⟨hr, ar⟩, -⟩ := A.universal _ pa a.toImage
    (by rw [← Category.assoc, a.toImage_imageι, A.overBase])
  have eq : r ≫ a.imageι = 𝟙 P := A.ext A.target (by rw [Category.assoc, hr])
    (Category.id_comp _) (by rw [← Category.assoc, ar, a.toImage_imageι, Category.comp_id])
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨x, hx⟩ := a.toImage_surjective_of_isClosed_range a.isClosedMap.isClosed_range (r z)
  exact ⟨x, by rw [← a.toImage_imageι, Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, eq]
               rfl⟩

theorem Albanese.covered (A : Albanese k X π a) [IsProper (X ↘ Spec (.of k))]
    {f : Q ⟶ P} {ρ : Q ⟶ Spec (.of (AlgebraicClosure k))}
    (t : IsPullback f ρ π (Spec.algebraMap k (AlgebraicClosure k)))
    {y : S ⟶ X} {g : S ⟶ Q} (sq : IsPullback y g a f)
    {γ : B ⟶ Spec (.of (AlgebraicClosure k))} (pc : ParaAbelian (AlgebraicClosure k) γ)
    (v : S ⟶ B) [Surjective v] (b : B ⟶ Q) (hb : b ≫ ρ = γ) (fac : v ≫ b = g) :
    Surjective a := by
  have := A.target.1
  have : IsProper (a ≫ π) := by rw [A.overBase]; infer_instance
  have := IsProper.of_comp a π
  have : Flat f := MorphismProperty.of_isPullback t.flip inferInstance
  let w := IsPullback.of_hasPullback a.imageι f
  let p := pullback.fst a.imageι f
  let i := pullback.snd a.imageι f
  let d := w.lift (y ≫ a.toImage) g (by rw [Category.assoc, a.toImage_imageι, sq.w])
  have u : IsPullback y d a.toImage p := by
    apply IsPullback.of_bot _ _ w
    · rw [a.toImage_imageι, show d ≫ i = g from w.lift_snd ..]
      exact sq
    · exact (w.lift_fst ..).symm
  have : Flat p := inferInstanceAs (Flat (pullback.fst a.imageι f))
  have : QuasiCompact a.toImage := by
    have : IsProper (a.toImage ≫ a.imageι) := by rw [a.toImage_imageι]; infer_instance
    have := IsProper.of_comp a.toImage a.imageι
    infer_instance
  have := IsSchemeTheoreticallyDominant.of_isPullback u
  obtain ⟨⟨grp⟩, gi⟩ := dominated_image (A.target.baseChange t) pc i rfl d v b hb
    (fac.trans (w.lift_snd ..).symm)
  have : IsProper ρ := (A.target.baseChange t).1
  exact A.of_image ⟨inferInstance, Over.mk (i ≫ ρ), grp, p,
    inferInstanceAs (IsProper (i ≫ ρ)), gi, w.paste_vert t⟩

end Surfaces.Eff
