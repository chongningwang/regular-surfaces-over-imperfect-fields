/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.TorsorCanonical
public import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup

/-! # Gluing a natural unit given on affine tests -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.GroupScheme.Gm
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff.AffineTest

universe u

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {T W : Over (Spec (.of k))}

theorem faithful {f g : R →ₐ[k] S} (h : specMap f = specMap g) : f = g := by
  have e := congrArg Over.Hom.left h
  change Spec.map (CommRingCat.ofHom f.toRingHom) = Spec.map (CommRingCat.ofHom g.toRingHom) at e
  apply AlgHom.ext
  intro x
  exact ConcreteCategory.congr_hom (Spec.map_injective e) x

theorem full (a : SpecOver k S ⟶ SpecOver k R) : ∃ f : R →ₐ[k] S, specMap f = a := by
  let g := Spec.preimage a.left
  have e : CommRingCat.ofHom (algebraMap k R) ≫ g = CommRingCat.ofHom (algebraMap k S) := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map g = a.left from Spec.map_preimage _]
    exact Over.w a
  let f : R →ₐ[k] S := { g.hom with commutes' := fun x ↦ ConcreteCategory.congr_hom e x }
  exact ⟨f, Over.OverMorphism.ext (Spec.map_preimage a.left)⟩

def asPoint {B : CommRingCat.{u}} (a : Spec B ⟶ T.left) :
    @SpecOver k _ B _ (Spec.preimage (a ≫ T.hom)).hom.toAlgebra ⟶ T :=
  Over.homMk a (Spec.map_preimage (a ≫ T.hom)).symm

def onSpec {U : Over (Spec (.of k))}
    (F : ∀ {R : Type u} [CommRing R] [Algebra k R], (SpecOver k R ⟶ T) → (SpecOver k R ⟶ U))
    {B : CommRingCat.{u}} (a : Spec B ⟶ T.left) : Spec B ⟶ U.left :=
  letI := (Spec.preimage (a ≫ T.hom)).hom.toAlgebra
  (F (asPoint a)).left

variable {U : Over (Spec (.of k))}
  (F : ∀ {R : Type u} [CommRing R] [Algebra k R], (SpecOver k R ⟶ T) → (SpecOver k R ⟶ U))
  (nat : ∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (a : SpecOver k R ⟶ T) (b : SpecOver k S ⟶ SpecOver k R), F (b ≫ a) = b ≫ F a)

include nat in
theorem onSpec_comp {B : CommRingCat.{u}} (a : SpecOver k R ⟶ T)
    (g : Spec B ⟶ Spec (.of R)) : onSpec F (g ≫ a.left) = g ≫ (F a).left := by
  let : Algebra k B := (Spec.preimage ((g ≫ a.left) ≫ T.hom)).hom.toAlgebra
  let b : SpecOver k B ⟶ SpecOver k R :=
    Over.homMk g (by
      change g ≫ (SpecOver k R).hom = Spec.map (Spec.preimage ((g ≫ a.left) ≫ T.hom))
      erw [Spec.map_preimage, Category.assoc, Over.w])
  have e : asPoint (g ≫ a.left) = b ≫ a := by ext; rfl
  exact congrArg Over.Hom.left ((congrArg F e).trans (nat a b))

include nat in
theorem glue : ∃ f : T ⟶ U, ∀ {R : Type u} [CommRing R] [Algebra k R]
    (a : SpecOver k R ⟶ T), a ≫ f = F a := by
  have h : ∀ {A B : CommRingCat.{u}} (g : Spec B ⟶ Spec A) (a : Spec A ⟶ T.left),
      onSpec F (g ≫ a) = g ≫ onSpec F a := by
    intro A B g a
    let : Algebra k A := (Spec.preimage (a ≫ T.hom)).hom.toAlgebra
    exact onSpec_comp F nat (asPoint a) g
  let f := Scheme.homOfAffinePoints (onSpec F) h
  have e : f ≫ U.hom = T.hom := by
    apply Scheme.hom_ext_of_forall_spec
    intro A a
    let : Algebra k A := (Spec.preimage (a ≫ T.hom)).hom.toAlgebra
    rw [← Category.assoc, show a ≫ f = _ from Scheme.comp_homOfAffinePoints _ h a]
    exact (Over.w (F (asPoint a))).trans (Over.w (asPoint a)).symm
  refine ⟨Over.homMk f e, ?_⟩
  intro R _ _ a
  apply Over.OverMorphism.ext
  refine (Scheme.comp_homOfAffinePoints _ h (A := .of R) a.left).trans ?_
  have eq := onSpec_comp F nat a (𝟙 (Spec (.of R)))
  erw [Category.id_comp, Category.id_comp] at eq
  exact eq

def unit (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] :
    Rˣ →* Γ((SpecOver k R).left, ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom

theorem unit_map (g : R →ₐ[k] S) (x : Rˣ) :
    unitMap (specMap g).left (unit k R x) = unit k S (Units.map g.toMonoidHom x) := by
  apply Units.ext
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom)).symm x.val

theorem glue_unit (G : ∀ {R : Type u} [CommRing R] [Algebra k R], (SpecOver k R ⟶ T) → Rˣ)
    (hg : ∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (a : SpecOver k R ⟶ T) (g : R →ₐ[k] S), G (specMap g ≫ a) = Units.map g.toMonoidHom (G a)) :
    ∃ u : Γ(T.left, ⊤)ˣ, ∀ {R : Type u} [CommRing R] [Algebra k R] (a : SpecOver k R ⟶ T),
      unitMap a.left u = unit k R (G a) := by
  let F {R : Type u} [CommRing R] [Algebra k R] (a : SpecOver k R ⟶ T) :=
    (pointsMulEquiv (SpecOver k R)).symm (unit k R (G a))
  obtain ⟨f, hf⟩ := glue F (by
    intro R S _ _ _ _ a b
    obtain ⟨g, rfl⟩ := full b
    apply (pointsMulEquiv _).injective
    rw [pointsMulEquiv_naturality]
    simp only [F, MulEquiv.apply_symm_apply, hg, ← unit_map]
    rfl)
  refine ⟨pointsMulEquiv T f, ?_⟩
  intro R _ _ a
  exact (pointsMulEquiv_naturality a f).symm.trans
    ((congrArg (pointsMulEquiv _) (hf a)).trans (MulEquiv.apply_symm_apply _ _))

end Surfaces.Eff.AffineTest
