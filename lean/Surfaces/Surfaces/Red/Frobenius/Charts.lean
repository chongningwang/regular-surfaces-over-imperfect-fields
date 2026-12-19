/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Frobenius.Cartier
public import Surfaces.Red.Frobenius.Normalization
public import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
public import TauCeti.AlgebraicGeometry.Normalization.Modification

/-! # Height one on the charts of the normalized Frobenius base change -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Frobenius

universe u

variable {k : Type u} [Field k] {p : ℕ}

/-- Frobenius on the pushout factors through the original ring. -/
theorem pushout [ExpChar k p] {A B : CommRingCat.{u}} (a : CommRingCat.of k ⟶ A)
    (b : CommRingCat.of k ⟶ B) (i : A ⟶ B)
    (sq : IsPushout a (CommRingCat.ofHom (frobenius k p)) i b) :
    HeightOne p i.hom := by
  intro z
  rcases subsingleton_or_nontrivial B with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nontrivial A := i.hom.domain_nontrivial
  let _ : Algebra k A := a.hom.toAlgebra
  let _ : Algebra k B := b.hom.toAlgebra
  have := expChar_of_injective_algebraMap (algebraMap k A).injective p
  have := expChar_of_injective_algebraMap (algebraMap k B).injective p
  let F := CommRingCat.ofHom (frobenius A p)
  let G := CommRingCat.ofHom (frobenius B p)
  have comm : a ≫ F = CommRingCat.ofHom (frobenius k p) ≫ a := by
    ext x
    exact (map_pow a.hom x p).symm
  have eq : sq.desc F a comm ≫ i = G := by
    apply sq.hom_ext
    · rw [sq.inl_desc_assoc]
      ext x
      exact map_pow i.hom x p
    · rw [sq.inr_desc_assoc, sq.w]
      ext x
      exact map_pow b.hom x p
  exact ⟨sq.desc F a comm z, congr($eq z)⟩

variable {X Y : Scheme.{u}}

/-- Stalk elements are fractions on an affine neighborhood. A unit downstairs
can be detected after applying the local homomorphism. -/
theorem stalk (f : Y ⟶ X) (x : Y) {U : X.Opens} (hx : f x ∈ U)
    (aff : IsAffineOpen (f ⁻¹ᵁ U)) (height : HeightOne p (f.app U).hom) :
    HeightOne p (f.stalkMap x).hom := by
  let V := f ⁻¹ᵁ U
  let y : V := ⟨x, hx⟩
  let _ := Y.presheaf.algebra_section_stalk y
  have := aff.isLocalization_stalk y
  let S := (aff.primeIdealOf y).asIdeal.primeCompl
  intro z
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj S z
  have unit := IsLocalization.map_units (Y.presheaf.stalk x) (show S from b)
  let g := Y.presheaf.germ V x hx
  let d := X.presheaf.germ U (f x) hx
  change z * g b.val = g a at hz
  change IsUnit (g b.val) at unit
  obtain ⟨u, hu⟩ := height a
  obtain ⟨v, hv⟩ := height b.val
  have map (r : Γ(X, U)) : (f.stalkMap x).hom (d r) = g ((f.app U).hom r) :=
    f.germ_stalkMap_apply U x hx r
  have hv' : (f.stalkMap x).hom (d v) = g b.val ^ p := by rw [map, hv, map_pow]
  have dv := isUnit_of_map_unit (f.stalkMap x).hom _ (hv'.symm ▸ unit.pow p)
  refine ⟨d u * ↑dv.unit⁻¹, (unit.pow p).mul_left_inj.mp ?_⟩
  rw [← mul_pow, hz, ← hv', ← map_mul, mul_assoc, dv.val_inv_mul, mul_one, map, hu, map_pow]

/-- Apply normality of A to integral elements of a birational overring of B. -/
theorem overring {A B C L : Type u} [CommRing A] [CommRing B] [CommRing C]
    [IsDomain A] [IsIntegrallyClosed A] [Field L] [Algebra B L] [IsFractionRing B L]
    (f : A →+* B) (g : B →+* C) (σ : C →+* L) (hs : Function.Injective σ)
    (comm : ∀ b, σ (g b) = algebraMap B L b) (inj : Function.Injective f)
    (integral : g.IsIntegral) (hp : 0 < p) (height : HeightOne p f) :
    HeightOne p (g.comp f) := by
  let _ := f.toAlgebra
  let _ := ((algebraMap B L).comp f).toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi : Function.Injective (algebraMap A L) :=
    (IsFractionRing.injective B L).comp inj
  let j : FractionRing A →ₐ[A] L :=
    { IsFractionRing.lift hi with commutes' := IsFractionRing.lift_algebraMap hi }
  intro c
  have int : _root_.IsIntegral B (σ c) := by
    obtain ⟨q, hq, eq⟩ := integral c
    refine ⟨q, hq, ?_⟩
    rw [← RingHom.ext (f := σ.comp g) comm, ← Polynomial.hom_eval₂, eq, map_zero]
  obtain ⟨a, ha⟩ := normalization j hp height (σ c) int
  exact ⟨a, hs (by rw [RingHom.comp_apply, comm, map_pow]; exact ha)⟩

/-- A finite modification has the same rational functions on every nonempty affine open. -/
theorem chart [IsIntegral X] [IsIntegral Y] (ν : Y ⟶ X) [IsModification ν] [IsFinite ν]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] [Nonempty (ν ⁻¹ᵁ U)]
    {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (f : A →+* Γ(X, U)) (inj : Function.Injective f)
    (hp : 0 < p) (height : HeightOne p f) :
    HeightOne p ((ν.app U).hom.comp f) := by
  obtain ⟨V, hd, -, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := ν)
  obtain ⟨y, hy, hyV⟩ := hd.inter_open_nonempty U U.isOpen (Set.nonempty_coe_sort.mp ‹_›)
  obtain ⟨a, ha, hya⟩ := hU.exists_basicOpen_le (V := V) ⟨y, hyV⟩ hy
  let W := X.basicOpen a
  have : Nonempty W := ⟨⟨y, hya⟩⟩
  have : IsIso (ν ∣_ W) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) iso ha
  have : IsIso (ν.app W) := (isIso_morphismRestrict_iff_isIso_app ν (hU.basicOpen a)).mp ‹_›
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have le : W ≤ U := X.basicOpen_le a
  let σ := Y.presheaf.map (homOfLE (ν.preimage_mono le)).op ≫ inv (ν.app W) ≫
    X.germToFunctionField W
  have hs : Function.Injective σ :=
    (X.germToFunctionField_injective _).comp
      ((ConcreteCategory.bijective_of_isIso (inv (ν.app W))).1.comp
        (map_injective_of_isIntegral Y _))
  refine overring f _ σ.hom hs ?_ inj (ν.isIntegral_app U hU) hp height
  intro b
  have nat : ν.app U ≫ Y.presheaf.map (homOfLE (ν.preimage_mono le)).op =
      X.presheaf.map (homOfLE le).op ≫ ν.app W := (ν.naturality _).symm
  have eq : ν.app U ≫ σ = X.germToFunctionField U := by
    rw [reassoc_of% nat, IsIso.hom_inv_id_assoc]
    exact TopCat.Presheaf.germ_res _ _ _ _
  exact congr($eq b)

variable [X.Over (Spec (.of k))] [ExpChar k p]

theorem pullback_chart {U : X.Opens} (hU : IsAffineOpen U) :
    HeightOne p ((pullback.fst (X ↘ Spec (.of k)) (frobeniusBase k p)).app U).hom := by
  let _ : Algebra k k := (frobenius k p).toAlgebra
  let g := frobeniusBase k p
  let f := X ↘ Spec (.of k)
  let _ : (pullback f g : Scheme).Over (Spec (.of k)) := ⟨pullback.snd f g⟩
  have sq : IsPullback (pullback.fst f g) (pullback f g ↘ Spec (.of k)) f
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := IsPullback.of_hasPullback f g
  rw [Scheme.Hom.app_eq_appLE]
  exact pushout _ _ _
    (isPushout_baseRingToStructurePresheaf_app_of_flat sq hU.isCompact hU.isQuasiSeparated rfl)

open AlgebraicGeometry.Scheme.IdealSheafData

theorem HeightOne.surj {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} (h : HeightOne p f) (g : B →+* C) (surj : Function.Surjective g) :
    HeightOne p (g.comp f) := by
  intro z
  obtain ⟨w, rfl⟩ := surj z
  obtain ⟨a, ha⟩ := h w
  exact ⟨a, by rw [RingHom.comp_apply, ha, map_pow]⟩

set_option backward.isDefEq.respectTransparency.types false in
omit [ExpChar k p] in
theorem normal_height_of_charts {K : Type u} [Field K] [IsIntegral X] [IsNormalScheme X]
    [IsProper (X ↘ Spec (.of k))]
    (g : Spec (.of K) ⟶ Spec (.of k)) (N : NormalizedChange K g (X ↘ Spec (.of k)))
    (hp : 0 < p) (charts : ∀ {U : X.Opens}, IsAffineOpen U →
      HeightOne p ((pullback.fst (X ↘ Spec (.of k)) g).app U).hom) :
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) g
    IsDominant f ∧ ∀ x, HeightOne p (f.stalkMap x).hom := by
  let f := X ↘ Spec (.of k)
  let r := pullback.fst f g
  have : IsAffineHom r := MorphismProperty.pullback_fst f g (inferInstanceAs (IsAffineHom g))
  have : Surjective g := ⟨fun x ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds (pullback f g : Scheme))
  have : Surjective I.subschemeι := by
    constructor
    rw [← Set.range_eq_univ, I.range_subschemeι, coe_support_vanishingIdeal]
    rfl
  obtain ⟨hi, e, eq⟩ := N.presentation
  let ν := (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (I.subschemeι ≫ pullback.snd f g)
  let l := I.subschemeι ≫ r
  have : IsIntegral (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).normalization :=
    inferInstance
  rw [eq]
  refine ⟨by infer_instance, fun x ↦ ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((e.hom ≫ ν ≫ l) x)) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have : Nonempty (l ⁻¹ᵁ U) := ⟨⟨ν (e.hom x), hx⟩⟩
  have : Nonempty (ν ⁻¹ᵁ l ⁻¹ᵁ U) := ⟨⟨e.hom x, hx⟩⟩
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU
  have ht : HeightOne p (l.app U).hom := by
    exact (charts hU).surj _ (I.subschemeι.app_surjective _ (hU.preimage r))
  have inj : Function.Injective (l.app U).hom := by
    rw [Scheme.Hom.app_eq_appLE]
    exact l.appLE_injective_of_isDominant U _ le_rfl
  have ht' := chart ν (hU.preimage l) (l.app U).hom inj hp ht
  apply stalk _ x hx (hU.preimage _)
  exact ht'.surj _ (e.hom.app_surjective _ ((hU.preimage l).preimage ν))

omit [ExpChar k p] in
theorem height_of_charts {K : Type u} [Field K] (h : RegularSurface k X)
    (g : Spec (.of K) ⟶ Spec (.of k)) (N : NormalizedChange K g (X ↘ Spec (.of k)))
    (hp : 0 < p) (charts : ∀ {U : X.Opens}, IsAffineOpen U →
      HeightOne p ((pullback.fst (X ↘ Spec (.of k)) g).app U).hom) :
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) g
    IsDominant f ∧ ∀ x, HeightOne p (f.stalkMap x).hom := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  exact normal_height_of_charts g N hp charts

set_option backward.isDefEq.respectTransparency.types false in
/-- The composite to the original surface is dominant and of height one. -/
theorem normalized_height (h : RegularSurface k X)
    (N : NormalizedChange k (frobeniusBase k p) (X ↘ Spec (.of k))) (hp : 0 < p) :
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (frobeniusBase k p)
    IsDominant f ∧ ∀ x, HeightOne p (f.stalkMap x).hom := by
  exact height_of_charts h _ N hp (fun hU ↦ pullback_chart hU)

variable (h : RegularSurface k X)
  (N : NormalizedChange k (frobeniusBase k p) (X ↘ Spec (.of k)))

include h in
/-- On the normalized reduction of the Frobenius base change every Weil divisor
becomes Cartier after multiplication by the exponential characteristic. -/
theorem normalized_p_cartier (D : SchemeWeilDivisor N.Y) :
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p))
    ∃! E : Scheme.CartierDivisor N.Y, E.toWeilDivisor = p • D := by
  intro int pr noeth
  have := N.normal
  obtain ⟨dom, ht⟩ := normalized_height h N (expChar_pos k p)
  exact p_cartier h _ (expChar_pos k p) ht D

/-- The class of the unique Cartier representative of pD. -/
def multiple (h : RegularSurface k X)
    (N : NormalizedChange k (frobeniusBase k p) (X ↘ Spec (.of k)))
    (D : SchemeWeilDivisor N.Y) : LineBundleClass N.Y :=
  let _ := N.integral
  let _ := N.proper
  let _ := isNoetherian_of_finiteType
    (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p))
  (normalized_p_cartier h N D).exists.choose.toLineBundleClass

/-- A Cartier representative of pD together with its class, independent of the choice. -/
theorem multiple_rep (D : SchemeWeilDivisor N.Y) :
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p))
    ∃ E : Scheme.CartierDivisor N.Y, E.toWeilDivisor = p • D ∧
      E.toLineBundleClass = multiple h N D := by
  intro int pr noeth
  exact ⟨_, (normalized_p_cartier h N D).exists.choose_spec, rfl⟩

end Surfaces.Red.Frobenius
