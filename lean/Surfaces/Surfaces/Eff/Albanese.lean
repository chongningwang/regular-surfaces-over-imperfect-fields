/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Statements
public import TauCeti.Topology.KrullDimension.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # The unpointed Albanese property and triviality

The dimension of the target and the dimension of the image need not agree.
We prove that their vanishing agrees, using exact constants. This requires
neither separability nor an a priori choice of an Albanese variety.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open scoped MonoidalCategory

variable {k : Type u} [Field k] {X P Q : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {ρ : Q ⟶ Spec (.of k)} {a : X ⟶ P} {b : X ⟶ Q}

theorem para_point (k : Type u) [Field k] : ParaAbelian k (𝟙 (Spec (.of k))) := by
  let S := Spec (.of (AlgebraicClosure k))
  have hint : GeometricallyIntegral (𝟙 S) := ⟨by
    intro K _ y Z fst snd h
    have : IsIso snd := h.isIso_snd_of_isIso
    have : Nonempty Z := ⟨(inv snd) (⊥ : PrimeSpectrum K)⟩
    exact isIntegral_of_isOpenImmersion snd⟩
  refine ⟨inferInstance, 𝟙_ (Over S), inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))),
    inferInstanceAs (IsProper (𝟙 S)),
    hint, ?_⟩
  have : IsIso (𝟙_ (Over S)).hom := inferInstanceAs (IsIso (𝟙 S))
  have sq : CommSq (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
      (𝟙_ (Over S)).hom (𝟙 (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) :=
    ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩
  exact IsPullback.of_vert_isIso sq

theorem ParaAbelian.irreducible (h : ParaAbelian k π) : IrreducibleSpace P := by
  obtain ⟨_, G, _, g, _, gi, sq⟩ := h
  have := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have : Surjective g := MorphismProperty.of_isPullback sq.flip inferInstance
  exact g.surjective.irreducibleSpace g.continuous

theorem Albanese.ext (A : Albanese k X π a) (h : ParaAbelian k ρ)
    {f g : P ⟶ Q} (hf : f ≫ ρ = π) (hg : g ≫ ρ = π)
    (eq : a ≫ f = a ≫ g) : f = g := by
  have over : (a ≫ g) ≫ ρ = X ↘ Spec (.of k) := by rw [Category.assoc, hg, A.overBase]
  exact (A.universal ρ h (a ≫ g) over).unique ⟨hf, eq⟩ ⟨hg, rfl⟩

theorem Albanese.unique (A : Albanese k X π a) (B : Albanese k X ρ b) :
    ∃ e : P ≅ Q, e.hom ≫ ρ = π ∧ a ≫ e.hom = b := by
  obtain ⟨f, ⟨hf, ef⟩, _⟩ := A.universal _ B.target _ B.overBase
  obtain ⟨g, ⟨hg, eg⟩, _⟩ := B.universal _ A.target _ A.overBase
  have l : f ≫ g = 𝟙 _ := A.ext A.target (by rw [Category.assoc, hg, hf])
    (Category.id_comp _) (by rw [← Category.assoc, ef, eg, Category.comp_id])
  have r : g ≫ f = 𝟙 _ := B.ext B.target (by rw [Category.assoc, hf, hg])
    (Category.id_comp _) (by rw [← Category.assoc, eg, ef, Category.comp_id])
  exact ⟨⟨f, g, l, r⟩, hf, ef⟩

theorem Albanese.trivial_iff (A : Albanese k X π a) : TrivialAlbanese k X ↔ IsIso π := by
  constructor
  · intro h
    obtain ⟨e, he, _⟩ := A.unique h
    rw [Category.comp_id] at he
    rw [← he]
    infer_instance
  · intro iso
    refine ⟨para_point k, Category.comp_id _, ?_⟩
    intro Q ρ h g hg
    obtain ⟨f, ⟨hf, ef⟩, un⟩ := A.universal ρ h g hg
    refine ⟨inv π ≫ f, ⟨by rw [Category.assoc, hf, IsIso.inv_hom_id],
      by rw [← A.overBase, Category.assoc, IsIso.hom_inv_id_assoc, ef]⟩, ?_⟩
    rintro v ⟨hv, ev⟩
    apply (cancel_epi π).mp
    rw [IsIso.hom_inv_id_assoc]
    exact un _ ⟨by rw [Category.assoc, hv, Category.comp_id], by rw [← Category.assoc,
      A.overBase, ev]⟩

omit [X.Over (Spec (.of k))] in
theorem structure_epi [Nonempty X] (f : X ⟶ Spec (.of k)) : Epi f := by
  have : Surjective f := ⟨fun _ ↦ ⟨Classical.arbitrary X,
    Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective f

/-- If the image lies in one affine chart the morphism factors through the constants. -/
theorem factor_affine (hc : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    (a : X ⟶ P) {U : P.Opens} (aff : IsAffineOpen U) (range : ∀ x, a x ∈ U) :
    ∃ s : Spec (.of k) ⟶ P, (X ↘ Spec (.of k)) ≫ s = a := by
  have sub : Set.range a ⊆ Set.range aff.fromSpec := by
    rw [aff.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact range x
  let f := IsOpenImmersion.lift aff.fromSpec a sub
  let r := (Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop
  have : IsIso r := (ConcreteCategory.isIso_iff_bijective r).mpr (by
    have eq : Scheme.Modules.baseRingToGlobalSections k X = r.hom :=
      RingHom.ext (Scheme.Modules.baseRingToGlobalSections_apply k X)
    rw [eq] at hc
    exact hc)
  have fac {R : CommRingCat} (g : X ⟶ Spec R) :
      X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = g := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  refine ⟨inv (Spec.map r) ≫ Spec.map ((Scheme.ΓSpecIso _).inv ≫ f.appTop) ≫ aff.fromSpec, ?_⟩
  have eq : X.toSpecΓ ≫ Spec.map r = X ↘ Spec (.of k) := fac _
  rw [← eq, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, fac]
  exact IsOpenImmersion.lift_fac _ _ _

theorem Albanese.constant_iff (A : Albanese k X π a) [Nonempty X]
    (hc : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    TrivialAlbanese k X ↔ (Set.range a).Subsingleton := by
  rw [A.trivial_iff]
  constructor
  · intro _
    have : Subsingleton P := π.homeomorph.injective.subsingleton
    exact Set.subsingleton_of_subsingleton
  · intro sub
    let x := Classical.arbitrary X
    obtain ⟨U, aff, hu, -⟩ := exists_isAffineOpen_mem_and_subset (show a x ∈ (⊤ : P.Opens)
      from trivial)
    obtain ⟨s, hs⟩ := factor_affine hc a aff fun t ↦
      (sub (Set.mem_range_self t) (Set.mem_range_self x)).symm ▸ hu
    have := structure_epi (X ↘ Spec (.of k))
    have h : s ≫ π = 𝟙 _ := by
      rw [← cancel_epi (X ↘ Spec (.of k)), ← Category.assoc, hs, A.overBase, Category.comp_id]
    have g : π ≫ s = 𝟙 _ :=
      A.ext A.target (by rw [Category.assoc, h, Category.comp_id]) (Category.id_comp _)
        (by rw [← Category.assoc, A.overBase, hs, Category.comp_id])
    exact ⟨s, g, h⟩

theorem Albanese.dim_zero_iff (A : Albanese k X π a) [Nonempty X]
    (hc : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    topologicalKrullDim P = 0 ↔ TrivialAlbanese k X := by
  have := A.target.irreducible
  rw [TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton]
  constructor
  · intro _
    exact (A.constant_iff hc).mpr Set.subsingleton_of_subsingleton
  · intro h
    have := A.trivial_iff.mp h
    exact π.homeomorph.injective.subsingleton

theorem Albanese.image_zero_iff (A : Albanese k X π a) [IsIntegral X]
    (hc : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    topologicalKrullDim (Set.range a) = 0 ↔ TrivialAlbanese k X := by
  have : IrreducibleSpace (Set.range a) :=
    isIrreducible_iff_irreducibleSpace.mp (by
      simpa only [Set.image_univ] using
        (IrreducibleSpace.isIrreducible_univ X).image a a.continuous.continuousOn)
  rw [TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton, Set.subsingleton_coe, A.constant_iff hc]

theorem TrivialAlbanese.constant (h : TrivialAlbanese k X)
    (t : ParaAbelian k π) (ha : a ≫ π = X ↘ Spec (.of k)) :
    (Set.range a).Subsingleton := by
  obtain ⟨s, ⟨_, hs⟩, -⟩ := h.universal π t a ha
  rw [← hs]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact congrArg s (Subsingleton.elim (α := PrimeSpectrum k) _ _)

theorem trivialAlbanese_of_constant [Nonempty X]
    (hc : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    (h : ∀ {Q : Scheme.{u}} (ρ : Q ⟶ Spec (.of k)), ParaAbelian k ρ →
      ∀ g : X ⟶ Q, g ≫ ρ = X ↘ Spec (.of k) → (Set.range g).Subsingleton) :
    TrivialAlbanese k X := by
  refine ⟨para_point k, Category.comp_id _, ?_⟩
  intro Q ρ t g hg
  have sub := h ρ t g hg
  let x := Classical.arbitrary X
  obtain ⟨U, aff, hu, -⟩ := exists_isAffineOpen_mem_and_subset (show g x ∈ (⊤ : Q.Opens)
    from trivial)
  obtain ⟨s, hs⟩ := factor_affine hc g aff fun y ↦
    (sub (Set.mem_range_self y) (Set.mem_range_self x)).symm ▸ hu
  have := structure_epi (X ↘ Spec (.of k))
  refine ⟨s, ⟨?_, hs⟩, fun u hu ↦ (cancel_epi (X ↘ Spec (.of k))).mp (hu.2.trans hs.symm)⟩
  rw [← cancel_epi (X ↘ Spec (.of k)), ← Category.assoc, hs, hg, Category.comp_id]

open CategoryTheory.Limits

variable {K : Type u} [Field K]

theorem lift_to_closure (f : Spec (.of K) ⟶ Spec (.of k)) :
    ∃ g : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of (AlgebraicClosure k)),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) =
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ f := by
  let i := Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ f)
  let := i.hom.toAlgebra
  let g : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom), ?_⟩
  have eq : CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)) ≫
      CommRingCat.ofHom g.toRingHom = i :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦ g.commutes x
  rw [← Spec.map_comp, eq]
  exact Spec.map_preimage _

theorem ParaAbelian.baseChange (h : ParaAbelian k π)
    {v : Q ⟶ P} {w : Q ⟶ Spec (.of K)} {f : Spec (.of K) ⟶ Spec (.of k)}
    (sq : IsPullback v w π f) : ParaAbelian K w := by
  obtain ⟨hp, G, grp, u, prop, gi, t⟩ := h
  obtain ⟨g, eq⟩ := lift_to_closure f
  let _ : GrpObj (Over.mk G.hom) := grp
  have S := (IsPullback.of_hasPullback G.hom g).paste_horiz t
  rw [eq] at S
  refine ⟨MorphismProperty.of_isPullback sq hp, Over.mk (pullback.snd G.hom g),
    Over.grpObjMkPullbackSnd, _, inferInstanceAs (IsProper (pullback.snd G.hom g)),
    inferInstanceAs (GeometricallyIntegral (pullback.snd G.hom g)), S.of_right' sq⟩

theorem TrivialAlbanese.descend [Nonempty X]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] (h : TrivialAlbanese K Y)
    (hc : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X))
    (v : Y ⟶ X) [Surjective v] (f : Spec (.of K) ⟶ Spec (.of k))
    (hv : v ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of K)) ≫ f) :
    TrivialAlbanese k X := by
  apply trivialAlbanese_of_constant hc
  intro P π t a ha
  let b := pullback.lift (v ≫ a) (Y ↘ Spec (.of K)) (by rw [Category.assoc, ha, hv])
    (f := π) (g := f)
  have sub := h.constant (t.baseChange (IsPullback.of_hasPullback π f))
    (a := b) (pullback.lift_snd _ _ _)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨s, rfl⟩ := v.surjective x
  obtain ⟨r, rfl⟩ := v.surjective y
  have e : b ≫ pullback.fst π f = v ≫ a := pullback.lift_fst _ _ _
  change (v ≫ a) s = (v ≫ a) r
  rw [← e]
  exact congrArg (pullback.fst π f) (sub (Set.mem_range_self s) (Set.mem_range_self r))

end Surfaces.Eff
