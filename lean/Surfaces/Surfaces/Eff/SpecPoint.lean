/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SpecPair

/-! # Coordinates of an affine scheme on arbitrary test schemes
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section

namespace SpecPoint

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {T U : Over (Spec (.of k))}

@[expose, instance_reducible] def algebra (T : Over (Spec (.of k))) : Algebra k Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop).hom.toAlgebra

attribute [local instance] algebra

@[expose] def res (a : U ⟶ T) : Γ(T.left, ⊤) →ₐ[k] Γ(U.left, ⊤) where
  toRingHom := a.left.appTop.hom
  commutes' c := ConcreteCategory.congr_hom
    (show ((Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop) ≫ a.left.appTop =
      (Scheme.ΓSpecIso (.of k)).inv ≫ U.hom.appTop by
      rw [Category.assoc, ← Scheme.Hom.comp_appTop, Over.w]) c

@[expose] def coords (x : T ⟶ SpecOver k R) : R →ₐ[k] Γ(T.left, ⊤) where
  toRingHom := ((Scheme.ΓSpecIso (.of R)).inv ≫ x.left.appTop).hom
  commutes' c := ConcreteCategory.congr_hom
    (show CommRingCat.ofHom (algebraMap k R) ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ x.left.appTop =
      (Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appTop by
      erw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Scheme.Hom.comp_appTop]
      exact congrArg (fun t ↦ (Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop) (Over.w x)) c

theorem ext {x y : T ⟶ SpecOver k R} (h : coords x = coords y) : x = y := by
  apply Over.OverMorphism.ext
  apply ext_to_Spec
  exact congrArg (fun g ↦ CommRingCat.ofHom (AlgHom.toRingHom g)) h

@[expose] def ofCoords (f : R →ₐ[k] Γ(T.left, ⊤)) : T ⟶ SpecOver k R := by
  let g := (ΓSpec.adjunction.homEquiv T.left (.op (.of R))) (CommRingCat.ofHom f.toRingHom).op
  refine Over.homMk g ?_
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of k)).inv ≫
    (g ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))).appTop = _ ≫ T.hom.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
  exact CommRingCat.hom_ext (RingHom.ext f.commutes)

@[simp] theorem coords_ofCoords (f : R →ₐ[k] Γ(T.left, ⊤)) : coords (ofCoords f) = f := by
  exact AlgHom.ext fun c ↦
    ConcreteCategory.congr_hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
      (X := T.left) (CommRingCat.ofHom f.toRingHom)) c

theorem pre (a : U ⟶ T) (x : T ⟶ SpecOver k R) :
    coords (a ≫ x) = (res a).comp (coords x) := by
  apply AlgHom.ext
  intro c
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ (a.left ≫ x.left).appTop) c = _
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem post (x : T ⟶ SpecOver k S) (f : R →ₐ[k] S) :
    coords (x ≫ specMap f) = (coords x).comp f := by
  apply AlgHom.ext
  intro c
  change ((Scheme.ΓSpecIso (.of R)).inv ≫
    (x.left ≫ Spec.map (CommRingCat.ofHom f.toRingHom)).appTop) c = _
  erw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

end SpecPoint

end

end Surfaces.Eff
