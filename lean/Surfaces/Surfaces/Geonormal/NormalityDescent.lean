/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.Separable
public import Surfaces.Normality.Scheme

/-! # Descent of geometric normality along a field extension -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ}

variable (K : Type u) [Field K] [Algebra k K]

/-- Normality descends on affine charts by faithful scalar extension. -/
theorem normalOfExtension {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    (h : IsNormalScheme (pullback f (Spec.algebraMap k K))) : IsNormalScheme Y := by
  let g := Spec.algebraMap k K
  have chart (A : CommRingCat.{u}) (j : Spec A ⟶ Y) [IsOpenImmersion j] :
      IsNormalScheme (Spec A) := by
    have hn : IsNormalScheme (pullback (j ≫ f) g) :=
      IsNormalScheme.of_isOpenImmersion (pullback.map (j ≫ f) g f g j (𝟙 _) (𝟙 _)
        (Category.comp_id _) (by simp))
    obtain ⟨φ, eq⟩ := Spec.map_surjective (j ≫ f)
    algebraize [φ.hom]
    have e : Spec.algebraMap k A = j ≫ f := eq
    rw [← e] at hn
    exact (isNormalScheme_Spec_iff_forall_localization _).mpr
      ((Normality.affine_iff (k := k) (K := K) A).mp hn).descend
  refine (isNormalScheme_iff_openCover Y.affineCover).mpr fun i ↦ ?_
  have := chart _ ((Y.affineCover.X i).isoSpec.inv ≫ Y.affineCover.f i)
  exact IsNormalScheme.of_isOpenImmersion (Y.affineCover.X i).isoSpec.hom

/-- Frobenius commutes with scalar extension. Descending normality of its
pullback suffices even for a ground field of infinite p-rank. -/
theorem geomNormalOfExtension [ExpChar k p] (hp : 1 < p)
    (h : RegularSurface k X) (hn : geometrically IsNormalScheme (Extend.base k K X)) :
    GeomNormal k X := by
  have := h.proper
  have : ExpChar K p := expChar_of_injective_ringHom (algebraMap k K).injective p
  let a := Spec.algebraMap k K
  let f := X ↘ Spec (.of k)
  let b := frobeniusBase k p
  let c := frobeniusBase K p
  have comm : c ≫ a = a ≫ b := by
    unfold a b c frobeniusBase Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x ↦ by simp [frobenius_def]))
  apply rootNormality k p hp f
  apply normalOfExtension K (pullback.snd f b)
  have sq := (IsPullback.of_hasPullback (Extend.base k K X) c).paste_horiz (Extend.square k K X)
  rw [comm] at sq
  have other := (IsPullback.of_hasPullback (pullback.snd f b) a).paste_horiz
    (IsPullback.of_hasPullback f b)
  have := pullback_of_geometrically hn K c
  have : IsNormalScheme (pullback f (a ≫ b)) :=
    IsNormalScheme.of_isOpenImmersion sq.isoPullback.inv
  exact IsNormalScheme.of_isOpenImmersion other.isoPullback.hom

/-- The field reduction requires just a model whose separable closure is F-finite. -/
def SmallModel (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : CharP F p) (_ : Algebra F k)
    (Y : Scheme.{u}) (_ : Y.Over (Spec (.of F))) (j : X ⟶ Y) (L : InvertibleSheaf Y),
    (frobenius (SeparableClosure F) p).Finite ∧
    IsPullback j (X ↘ Spec (.of k)) (Y ↘ Spec (.of F)) (Spec.algebraMap F k) ∧
    RegularSurface F Y ∧ IsCanonical F Y L ∧ NumTrivial F Y (mk L)

/-- The assertion over F-finite separably closed fields. -/
def NormalOverSmallFields (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], (frobenius F p).Finite →
    ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of F))], RegularSurface F Y →
      ∀ L : InvertibleSheaf Y, IsCanonical F Y L → NumTrivial F Y (mk L) → GeomNormal F Y

theorem normalOfSmallModel [Fact p.Prime] (model : SmallModel k X p)
    (small : NormalOverSmallFields.{u} p) : GeomNormal k X := by
  obtain ⟨F, field, char, alg, Y, over, j, L, finite, sq, reg, can, num⟩ := model
  let E := SeparableClosure F
  let _ := Extend.over F E Y
  have := reg.proper
  have : IsProper (Extend F E Y ↘ Spec (.of E)) := Extend.proper E reg
  have : IsIntegralHom (Spec.algebraMap F E) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have n := num.pull (Extend.fst F E Y) (Spec.algebraMap F E) (Extend.square F E Y).w
  rw [pullback_mk] at n
  have hn := small E finite _ (Extend.separable E reg) _ (canonicalBaseChange F E reg L can) n
  have base := geomNormalOfExtension E (Fact.out : p.Prime).one_lt reg hn
  exact MorphismProperty.of_isPullback (P := geometrically IsNormalScheme) sq base

end Surfaces.Geonormal
