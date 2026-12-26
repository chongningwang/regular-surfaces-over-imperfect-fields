/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.RankOneGeneration
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import all Surfaces.Geonormal.KoszulComplex
import all Surfaces.Geonormal.RankOneGeneration
import all Surfaces.Geonormal.KoszulComparison
import all Surfaces.Geonormal.QuadraticCount
import all Surfaces.Geonormal.RankOneGenus
import all Surfaces.Geonormal.SliceDescent
import all TauCeti.AlgebraicGeometry.Modules.GlobalSections
import all TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! # Short exactness of the Koszul sequence on the resolution in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules
open Scheme.IdealSheafData

universe u

section Algebra

variable {R : Type*} [CommRing R] {a b u : R}

/-- The two equations for a relation in a principal ideal, with a unique multiplier. -/
theorem koszul_relation (hu : IsLeftRegular u) (gen : Ideal.span {a, b} = Ideal.span {u})
    {p q : R} (hp : p ∈ Ideal.span {u}) (hq : q ∈ Ideal.span {u}) (h : a * p + b * q = 0) :
    ∃! c : R, -(c * b) = p ∧ c * a = q := by
  obtain ⟨r, s, e⟩ := Ideal.mem_span_pair.mp (gen.symm ▸ Ideal.subset_span (Set.mem_singleton u) :
    u ∈ Ideal.span {a, b})
  obtain ⟨P, rfl⟩ := Ideal.mem_span_singleton.mp hp
  obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hq
  have rel : a * P + b * Q = 0 := hu (by
    change u * (a * P + b * Q) = u * 0; rw [mul_zero]; linear_combination h)
  refine ⟨r * Q - s * P, ⟨?_, ?_⟩, ?_⟩
  · linear_combination P * e - r * rel
  · linear_combination Q * e - s * rel
  · rintro c ⟨h₁, h₂⟩
    apply hu
    change u * c = u * (r * Q - s * P)
    linear_combination r * h₂ - s * h₁ - c * e

theorem koszul_preimage (gen : Ideal.span {a, b} = Ideal.span {u}) {z : R}
    (hz : z ∈ Ideal.span {u} ^ 2) :
    ∃ p ∈ Ideal.span {u}, ∃ q ∈ Ideal.span {u}, a * p + b * q = z := by
  obtain ⟨r, s, e⟩ := Ideal.mem_span_pair.mp (gen.symm ▸ Ideal.subset_span (Set.mem_singleton u) :
    u ∈ Ideal.span {a, b})
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
  obtain ⟨w, rfl⟩ := hz
  refine ⟨u * (r * w), Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
    u * (s * w), Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩
  linear_combination u * w * e

end Algebra

variable {W : Scheme.{u}}

private theorem app_inj {M N : W.Modules} (f : M ⟶ N) [Mono f] (U : W.Opens) :
    Function.Injective (f.app U) := by
  let T : W.Modules ⥤ _ := SheafOfModules.evaluation W.ringCatSheaf (Opposite.op U)
  have : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation W.ringCatSheaf _))
  exact (ModuleCat.mono_iff_injective _).mp (T.map_mono f)

private theorem iso_of_bijective {M N : AddCommGrpCat.{u}}
    (f : M ⟶ N) (h : Function.Bijective f) : IsIso f := by
  have : Mono f := (AddCommGrpCat.mono_iff_injective f).mpr h.1
  have : Epi f := (AddCommGrpCat.epi_iff_surjective f).mpr h.2
  exact isIso_of_mono_of_epi f

private theorem app_iso {M N : W.Modules} (f : M ⟶ N) (U : W.Opens)
    (hi : Function.Injective (f.app U)) (hs : Function.Surjective (f.app U)) : IsIso (f.app U) :=
  iso_of_bijective (f.app U) ⟨hi, hs⟩

private theorem short_on_basis (S : ShortComplex W.Modules)
    {ι : Type*} {B : ι → W.Opens} (basis : TopologicalSpace.Opens.IsBasis (Set.range B))
    (inj : ∀ i, Function.Injective (S.f.app (B i)))
    (mid : ∀ i, ∀ y : Γ(S.X₂, B i), S.g.app (B i) y = 0 → ∃ x, S.f.app (B i) x = y)
    (surj : ∀ i, Function.Surjective (S.g.app (B i))) : S.ShortExact := by
  let k := kernel.lift S.g S.f S.zero
  have eq : k ≫ kernel.ι S.g = S.f := kernel.lift_ι _ _ _
  have iso : IsIso k := by
    apply Hom.isIso_of_isBasis k basis
    intro i
    let U := B i
    have e (x : Γ(S.X₁, U)) : (kernel.ι S.g).app U (k.app U x) = S.f.app U x := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, eq]
    have ki : Function.Injective (k.app U) := by
      intro x y h
      apply inj i
      exact (e x).symm.trans ((congrArg ((kernel.ι S.g).app U) h).trans (e y))
    have ks : Function.Surjective (k.app U) := by
      intro y
      have h : S.g.app U ((kernel.ι S.g).app U y) = 0 := by
        rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition, Hom.zero_app]
        rfl
      obtain ⟨x, hx⟩ := mid i _ h
      exact ⟨x, app_inj (kernel.ι S.g) U ((e x).trans hx)⟩
    exact app_iso k U ki ks
  have : Mono S.f := eq ▸ (inferInstance : Mono (k ≫ kernel.ι S.g))
  have : Epi S.g := Hom.epi_of_surjective_app_of_isBasis S.g basis surj
  exact ⟨S.exact_iff_epi_kernel_lift.mpr (inferInstance : Epi k)⟩

section Sections

variable (L : W.IdealSheafData) (a b : Γ(W, ⊤)) (ha : a ∈ L.sections ⊤)
  (hb : b ∈ L.sections ⊤) (U : W.Opens)

private def res (a : Γ(W, ⊤)) : Γ(W, U) := W.presheaf.map U.leTop.op a

private theorem section_app (r : Γ(W, U)) :
    L.sheafι.app U ((sectionMap L a ha).app U r) = r * res U a := by
  erw [sectionMap, Hom.app_apply, Hom.app_apply, unitHomEquivTop_symm_val_app]
  rfl

private def readVal (r : Γ(L.sheaf, U)) : Γ(W, U) := L.sheafι.app U r

private theorem mul_app (r : Γ(L.sheaf, U)) :
    (L ^ 2).sheafι.app U ((mulSection L a ha).app U r) = res U a * readVal L U r := by
  unfold mulSection
  erw [← ConcreteCategory.comp_apply, ← Hom.comp_app, sheafLift_ι, Hom.comp_app,
    ConcreteCategory.comp_apply, globalSectionsSmul_app]
  rfl

private def fst (z : Γ(L.sheaf ⊞ L.sheaf, U)) : Γ(L.sheaf, U) :=
  (biprod.fst : L.sheaf ⊞ L.sheaf ⟶ L.sheaf).app U z
private def snd (z : Γ(L.sheaf ⊞ L.sheaf, U)) : Γ(L.sheaf, U) :=
  (biprod.snd : L.sheaf ⊞ L.sheaf ⟶ L.sheaf).app U z

private theorem pair_ext {z w : Γ(L.sheaf ⊞ L.sheaf, U)}
    (h : fst L U z = fst L U w) (k : snd L U z = snd L U w) : z = w := by
  have total (x : Γ(L.sheaf ⊞ L.sheaf, U)) :
      (biprod.inl : L.sheaf ⟶ L.sheaf ⊞ L.sheaf).app U (fst L U x) +
      (biprod.inr : L.sheaf ⟶ L.sheaf ⊞ L.sheaf).app U (snd L U x) = x := by
    have e := ConcreteCategory.congr_hom (congrArg (Hom.app · U)
      (biprod.total (X := L.sheaf) (Y := L.sheaf))) x
    rw [Hom.add_app, Hom.comp_app, Hom.comp_app, Hom.id_app] at e
    exact e
  exact (total z).symm.trans (by rw [h, k, total])

private theorem in_values (r : Γ(W, U)) :
    L.sheafι.app U (fst L U ((koszulIn L a b ha hb).app U r)) = -(r * res U b) ∧
    L.sheafι.app U (snd L U ((koszulIn L a b ha hb).app U r)) = r * res U a := by
  have e₁ : koszulIn L a b ha hb ≫ biprod.fst = -sectionMap L b hb := biprod.lift_fst _ _
  have e₂ : koszulIn L a b ha hb ≫ biprod.snd = sectionMap L a ha := biprod.lift_snd _ _
  have h₁ := ConcreteCategory.congr_hom (congrArg (Hom.app · U) e₁) r
  have h₂ := ConcreteCategory.congr_hom (congrArg (Hom.app · U) e₂) r
  erw [Hom.comp_app, ConcreteCategory.comp_apply] at h₁ h₂
  unfold fst snd
  erw [h₁, h₂]
  refine ⟨?_, section_app L a ha U r⟩
  change L.sheafι.app U (-((sectionMap L b hb).app U r)) = _
  rw [map_neg, section_app]
  rfl

private theorem out_values (z : Γ(L.sheaf ⊞ L.sheaf, U)) :
    (L ^ 2).sheafι.app U ((koszulMap L a b ha hb).app U z) =
      res U a * readVal L U (fst L U z) + res U b * readVal L U (snd L U z) := by
  unfold koszulMap
  rw [biprod.desc_eq, Hom.add_app, Hom.comp_app, Hom.comp_app]
  change (L ^ 2).sheafι.app U
    ((mulSection L a ha).app U (fst L U z) + (mulSection L b hb).app U (snd L U z)) = _
  rw [map_add, mul_app, mul_app]
  rfl


private theorem out_pair (p q : Γ(L.sheaf, U)) :
    ∃ z : Γ(L.sheaf ⊞ L.sheaf, U), readVal (L ^ 2) U ((koszulMap L a b ha hb).app U z) =
      res U a * readVal L U p + res U b * readVal L U q := by
  let i := (biprod.inl : L.sheaf ⟶ L.sheaf ⊞ L.sheaf)
  let j := (biprod.inr : L.sheaf ⟶ L.sheaf ⊞ L.sheaf)
  refine ⟨i.app U p + j.app U q, ?_⟩
  have hi : i ≫ koszulMap L a b ha hb = mulSection L a ha := biprod.inl_desc _ _
  have hj : j ≫ koszulMap L a b ha hb = mulSection L b hb := biprod.inr_desc _ _
  unfold readVal
  rw [map_add, map_add, ← ConcreteCategory.comp_apply (i.app U),
    ← ConcreteCategory.comp_apply (j.app U), ← Hom.comp_app, ← Hom.comp_app, hi, hj,
    mul_app, mul_app]
  rfl

end Sections

section Chart

variable (L : W.IdealSheafData) (a b : Γ(W, ⊤)) (ha : a ∈ L.sections ⊤)
  (hb : b ∈ L.sections ⊤) (gen : ofIdealTop (Ideal.span {a, b}) = L)
  (V : W.affineOpens) {u : Γ(W, V.val)} (hu : IsLeftRegular u) (triv : L.ideal V = Ideal.span {u})

include gen triv in
private theorem chart_span : Ideal.span {res V.val a, res V.val b} = Ideal.span {u} := by
  rw [← triv, ← gen, ofIdealTop_ideal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  rfl

include gen triv hu in
private theorem chart_kernel (z : Γ(L.sheaf ⊞ L.sheaf, V.val))
    (hz : (koszulMap L a b ha hb).app V.val z = 0) :
    ∃! r : Γ(W, V.val), (koszulIn L a b ha hb).app V.val r = z := by
  have mem (p : Γ(L.sheaf, V.val)) : readVal L V.val p ∈ Ideal.span {u} := by
    rw [← triv, ← sections_eq_ideal]
    exact L.sheafι_app_mem _ _
  have rel := out_values L a b ha hb V.val z
  rw [hz, map_zero] at rel
  obtain ⟨r, ⟨h₁, h₂⟩, uniq⟩ := koszul_relation hu (chart_span L a b gen V triv)
    (mem (fst L V.val z)) (mem (snd L V.val z)) rel.symm
  refine ⟨r, pair_ext L V.val (L.sheafι_app_injective _ ?_) (L.sheafι_app_injective _ ?_), ?_⟩
  · exact (in_values L a b ha hb V.val r).1.trans h₁
  · exact (in_values L a b ha hb V.val r).2.trans h₂
  · intro c hc
    have eq := in_values L a b ha hb V.val c
    erw [hc] at eq
    exact uniq c ⟨eq.1.symm, eq.2.symm⟩

include gen triv in
private theorem chart_surj : Function.Surjective ((koszulMap L a b ha hb).app V.val) := by
  intro w
  have mem : readVal (L ^ 2) V.val w ∈ Ideal.span {u} ^ 2 := by
    rw [← triv, ← Pi.pow_apply, ← ideal_pow, ← sections_eq_ideal]
    exact (L ^ 2).sheafι_app_mem _ _
  obtain ⟨p, hp, q, hq, eq⟩ := koszul_preimage (chart_span L a b gen V triv) mem
  rw [← triv, ← sections_eq_ideal] at hp hq
  obtain ⟨z, hz⟩ := out_pair L a b ha hb V.val (L.sectionMk p hp) (L.sectionMk q hq)
  exact ⟨z, (L ^ 2).sheafι_app_injective _ (hz.trans eq)⟩

end Chart

/-- A basis of affine opens on which the ideal is generated by a non-zero-divisor. -/
def RegularCharts (L : W.IdealSheafData) : Prop :=
  ∀ (U : W.Opens) (x : W), x ∈ U → ∃ V : W.affineOpens, x ∈ V.val ∧ V.val ≤ U ∧
    ∃ u : Γ(W, V.val), IsLeftRegular u ∧ L.ideal V = Ideal.span {u}

/-- The Koszul complex is short exact for two global generators of an invertible ideal. -/
theorem koszul_shortExact (L : W.IdealSheafData) (a b : Γ(W, ⊤)) (ha : a ∈ L.sections ⊤)
    (hb : b ∈ L.sections ⊤) (charts : RegularCharts L)
    (gen : ofIdealTop (Ideal.span {a, b}) = L) : (koszul L a b ha hb).ShortExact := by
  let ι := {V : W.affineOpens // ∃ u : Γ(W, V.val), IsLeftRegular u ∧
    L.ideal V = Ideal.span {u}}
  let B : ι → W.Opens := fun V ↦ V.val.val
  have basis : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hx
    obtain ⟨V, hV, sub, triv⟩ := charts U x hx
    exact ⟨V.val, ⟨⟨V, triv⟩, rfl⟩, hV, sub⟩
  apply short_on_basis _ basis
  · rintro ⟨V, u, hu, triv⟩
    change Function.Injective ((koszulIn L a b ha hb).app V.val)
    intro r s eq
    have zero : (koszulMap L a b ha hb).app V.val ((koszulIn L a b ha hb).app V.val s) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, koszul_zero, Hom.zero_app]
      rfl
    exact (chart_kernel L a b ha hb gen V hu triv _ zero).unique eq rfl
  · rintro ⟨V, u, hu, triv⟩ z hz
    exact (chart_kernel L a b ha hb gen V hu triv z hz).exists
  · rintro ⟨V, u, hu, triv⟩
    exact chart_surj L a b ha hb gen V triv

/-- Refining the principalizing cover on an integral scheme gives regular charts
as soon as one nonzero global function belongs to the ideal. -/
theorem NormalCharts.regular [IsIntegral W] {L : W.IdealSheafData} (charts : NormalCharts L)
    {a : Γ(W, ⊤)} (ha : a ∈ L.sections ⊤) (ne : a ≠ 0) : RegularCharts L := by
  intro U x hx
  obtain ⟨V, hxV, _, _, u, hu⟩ := charts x
  obtain ⟨D, aff, hD, sub⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ U ⊓ V.val from ⟨hx, hxV⟩)
  let T : W.affineOpens := ⟨D, aff⟩
  have le : D ≤ U ⊓ V.val := sub
  have i : T ≤ V := le.trans inf_le_right
  let v := W.presheaf.map (homOfLE i).op u
  have principal : L.ideal T = Ideal.span {v} := by
    rw [← L.map_ideal i, hu, Ideal.map_span, Set.image_singleton]
  have : Nonempty D := ⟨⟨x, hD⟩⟩
  have nz : v ≠ 0 := by
    intro h
    have mem := map_mem_ideal ha T D.leTop
    rw [principal, Ideal.span_singleton_eq_bot.mpr h, Ideal.mem_bot] at mem
    exact ne (map_injective_of_isIntegral W D.leTop (mem.trans (map_zero _).symm))
  have : IsDomain Γ(W, D) := IsIntegral.component_integral D
  exact ⟨T, hD, le.trans inf_le_left, v, (IsRegular.of_ne_zero nz).left, principal⟩

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] {J : Ideal R} {g : ℕ}

/-- On an integral principalization, generation alone suffices for the Koszul comparison. -/
theorem Principalization.exactForGenerators (P : Principalization K J g)
    [IsIntegral P.W] (hne : J ≠ ⊥) : P.ExactForGenerators := by
  let _ := P.overK
  obtain ⟨a, ha, ne⟩ := (Submodule.ne_bot_iff J).mp hne
  have lift := transformed_lift P.functions.e.symm.toRingHom ha
  have nz : P.functions.e.symm a ≠ 0 := (map_ne_zero_iff _ P.functions.e.symm.injective).mpr ne
  have charts : RegularCharts P.L := P.charts.regular lift nz
  exact fun a b ha hb gen ↦ koszul_shortExact P.L a b ha hb charts gen

/-- A generating pair extending to a conormal basis supplies the comparison in
any codimension, without a separate exactness assumption. -/
theorem Principalization.hasKoszulPair {c : ℕ} (P : Principalization K J g)
    [IsIntegral P.W] (hne : J ≠ ⊥) (w : Frame c → J)
    (B : Module.Basis (Frame c) (R ⧸ J) J.Cotangent)
    (hw : ∀ i, J.toCotangent (w i) = B i)
    (gen : let _ := P.overK
           transformed P.functions.e.symm.toRingHom (pairIdeal w) = P.L) :
    HasKoszulPair K J c g := by
  let _ := P.overK
  refine ⟨w, B, hw, ⟨P.toKoszul _ _ (P.exactForGenerators hne) ?_⟩⟩
  rw [transformed, pairIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at gen
  exact gen

open IsLocalRing

variable [IsLocalRing R] [IsNoetherianRing R]

theorem Slice.nonzero {ι : Type*} [Finite ι] {n : ℕ} (S : Slice K R ι n) :
    S.J ≠ ⊥ := by
  let := Fintype.ofFinite ι
  intro h
  have zero (i) : S.v i = 0 := by
    have hi : S.v i ∈ S.J := (S.generator i).property
    rwa [h, Ideal.mem_bot] at hi
  have mem := S.linear_relation (fun _ ↦ 1) (by simp [zero]) (.inl ())
  rw [h, Ideal.mem_bot] at mem
  exact one_ne_zero mem

/-- In rank one the only resolution input is an integral principalization. -/
theorem Binary.Geometry.ofIntegralPrincipalization {s : ℕ} (hs : s ≠ 0)
    (zero : ∀ S : Slice K R (Fin 2) (2 * s), S.J.radical = maximalIdeal R →
      RingHom.ker S.φ ≤ cut (2 * s) ^ 3 → HasKoszulPair K S.J 1 g)
    (resolve : ∀ S : Slice K R (Fin 2) (2 * s), S.J.radical = maximalIdeal R →
      S.v (.inr 1) ^ 2 ∈ S.J ^ 3 → ∃ P : Principalization K S.J g, IsIntegral P.W) :
    Binary.Geometry K R s g := by
  apply Binary.Geometry.ofPrincipalization hs zero
  intro S rad hy
  obtain ⟨P, integral⟩ := resolve S rad hy
  exact ⟨P, P.exactForGenerators S.nonzero⟩

end Surfaces.Geonormal.Taylor
