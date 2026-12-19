/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Big
public import Surfaces.Red.Models.Local.ChartBasic

/-! # Ample classes on a fiber product over an affine base

A product of sections cuts out a product of affine charts. Common powers
on each factor give one invertible sheaf on the entire product.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules MonoidalCategory LinearSystem Serre

variable {X Y S : Scheme.{u}}

theorem affine_rectangle [IsAffine S] (a : X ⟶ S) (b : Y ⟶ S)
    {U : X.Opens} {V : Y.Opens} (aff : IsAffineOpen U) (af : IsAffineOpen V) :
    IsAffineOpen (Limits.pullback.fst a b ⁻¹ᵁ U ⊓ Limits.pullback.snd a b ⁻¹ᵁ V) := by
  have : IsAffine U := aff
  have : IsAffine V := af
  let j := Limits.pullback.map (U.ι ≫ a) (V.ι ≫ b) a b U.ι V.ι (𝟙 S)
    (Category.comp_id _) (Category.comp_id _)
  have : IsOpenImmersion j := by unfold j; infer_instance
  have eq : j.opensRange =
      Limits.pullback.fst a b ⁻¹ᵁ U ⊓ Limits.pullback.snd a b ⁻¹ᵁ V := by
    apply TopologicalSpace.Opens.ext
    change Set.range j = _
    simp [j, Scheme.Pullback.range_map]
  rw [← eq]
  exact isAffineOpen_opensRange j

theorem pull_section (f : X ⟶ Y) (L : InvertibleSheaf Y) (s : Γ(L.obj, ⊤))
    (aff : IsAffineOpen (L.obj.nonvanishingLocus s)) :
    let P := (InvertibleSheaf.pullback f).obj L
    ∃ t : Γ(P.obj, ⊤), P.obj.nonvanishingLocus t = f ⁻¹ᵁ L.obj.nonvanishingLocus s := by
  intro P
  change _ ∈ Set.range (P.obj.nonvanishingLocus (U := ⊤))
  rw [range_nonvanishingLocus_eq_of_iso (eqToIso (InvertibleSheaf.pullback_obj_obj f L)) ⊤]
  exact ⟨_, pull_locus f L s aff⟩

theorem product_ample [IsAffine S] (a : X ⟶ S) (b : Y ⟶ S) [QuasiCompact a]
    (amp : ∃ A : LineBundleClass X, A.IsAmple) (ample : ∃ A : LineBundleClass Y, A.IsAmple) :
    ∃ A : LineBundleClass (Limits.pullback a b), A.IsAmple := by
  obtain ⟨A, h⟩ := amp
  obtain ⟨B, g⟩ := ample
  have := g.compactSpace
  obtain ⟨P, I, _, s, cov, aff⟩ := Ample.common h
  obtain ⟨Q, J, _, t, cover, af⟩ := Ample.common g
  let u := Limits.pullback.fst a b
  let v := Limits.pullback.snd a b
  let L := (InvertibleSheaf.pullback u).obj P
  let M := (InvertibleSheaf.pullback v).obj Q
  let N := product L M
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ N.obj := N.property
  refine ⟨mk N, inferInstance, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show u x ∈ ⨆ i, P.obj.nonvanishingLocus (s i) by rw [cov]; trivial)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show v x ∈ ⨆ j, Q.obj.nonvanishingLocus (t j) by rw [cover]; trivial)
  obtain ⟨l, el⟩ := pull_section u P (s i) (aff i)
  obtain ⟨m, em⟩ := pull_section v Q (t j) (af j)
  have e : N.obj.nonvanishingLocus (tmulRight L.obj m l) =
      u ⁻¹ᵁ P.obj.nonvanishingLocus (s i) ⊓ v ⁻¹ᵁ Q.obj.nonvanishingLocus (t j) :=
    (tensor_locus L M m l).trans (congrArg₂ (· ⊓ ·) el em)
  exact ⟨1, one_pos, N, (pow_one _).symm, tmulRight L.obj m l, by rw [e]; exact ⟨hi, hj⟩,
    by rw [e]; exact affine_rectangle a b (aff i) (af j)⟩

end Surfaces.Eff
