/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteSpecGenerator
public import Surfaces.Eff.FiniteTwist
public import Surfaces.Eff.FiniteCanonicalCharacter

/-! # The canonical line in a marked split chart -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
  {X Y T H : Over (Spec (.of k))} {q : Y ⟶ X} {x : T ⟶ Y} {z : T ⟶ SpecOver k A}
  {L : InvertibleSheaf X.left} {K : InvertibleSheaf Y.left}

namespace SplitChart

variable (C : SplitChart q x z)

abbrev total := C.send (fst T (SpecOver k A)) (snd T (SpecOver k A))

theorem square : IsPullback C.total.left (fst T (SpecOver k A)).left q.left (x ≫ q).left := by
  suffices IsPullback C.total (fst T (SpecOver k A)) q (x ≫ q) from
    IsPullback.map (Over.forget _) this
  refine IsPullback.mk' (C.over _ _) ?_ ?_
  · intro W a b h e
    rw [total, C.natural, C.natural, e] at h
    exact CartesianMonoidalCategory.hom_ext _ _ e
      ((C.complete _ _ (C.over _ _)).unique h rfl)
  · intro W y a e
    obtain ⟨b, hb, -⟩ := C.complete a y e
    exact ⟨lift a b, by rw [total, C.natural, lift_fst, lift_snd, hb], lift_fst _ _⟩

theorem section_total : lift (𝟙 T) z ≫ C.total = x := by
  rw [total, C.natural, lift_fst, lift_snd, C.marked]

end SplitChart

namespace FiniteDuality

variable [Module.Finite k A]

/-- Pull a Frobenius generator back from the point to the product family. -/
def productGenerator (T : Over (Spec (.of k))) (D : Cover T.left)
    [QuasiSeparatedSpace T.left] {φ : A →ₗ[k] k} (hf : φ.IsFrobeniusFunctional)
    [IsFinite (fst T (SpecOver k A)).left]
    [QuasiSeparatedSpace (T ⊗ SpecOver k A).left] :
    (𝟙_ (T ⊗ SpecOver k A).left.Modules) ≅
      dual (fst T (SpecOver k A)).left (𝟙_ T.left.Modules) D := by
  let p : (T ⊗ SpecOver k A).left ⟶ Spec (.of A) := (snd T (SpecOver k A)).left
  let b := (fst T (SpecOver k A)).left
  let a := Spec.algebraMap k A
  have h : IsPullback p b a T.hom := (IsPullback.of_hasPullback _ _).flip
  have fin : IsFinite a := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  have hp : LocallyOfFinitePresentation a :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation b := MorphismProperty.of_isPullback h hp
  have : (algebraSheaf b).IsFinitePresentation := by unfold algebraSheaf; infer_instance
  have : (algebraSheaf a).IsFinitePresentation := by unfold algebraSheaf; infer_instance
  let D₀ := affineCover (Spec (.of k))
  exact (pullbackObjUnitIso p).symm ≪≫ (pullback p).mapIso (specGenerator D₀ hf) ≪≫
    baseChangeIso h D D₀ (𝟙_ (Spec (.of k)).Modules) (.inl inferInstance) ≪≫
    mapIso D b (pullbackObjUnitIso T.hom)

end FiniteDuality

open FiniteDuality

/-- Cancel a section followed by its retraction in a pullback. -/
def pullSection {U V : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ U) (e : a ≫ b = 𝟙 U)
    (N : U.Modules) : (pullback a).obj ((pullback b).obj N) ≅ N :=
  (pullbackComp a b).app N ≪≫ eqToIso (by rw [e]) ≪≫ (pullbackId U).app N

def atSection {U V W : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ U) (p : V ⟶ W) (t : U ⟶ W)
    (e : a ≫ b = 𝟙 U) (h : a ≫ p = t) {N : U.Modules} {M : W.Modules}
    (i : (pullback p).obj M ≅ (pullback b).obj N) : (pullback t).obj M ≅ N := by
  subst t
  exact ((pullbackComp a p).app M).symm ≪≫ (pullback a).mapIso i ≪≫ pullSection a b e N

def canonicalLineIso [IsFinite q.left] {n : ℕ} (hy : TopLine n Y K) (hx : TopLine n X L)
    (D : Cover X.left) [QuasiSeparatedSpace Y.left] :
    K.obj ≅ dual q.left L.obj D := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  have : q.left.IsOver (Spec (.of k)) := ⟨Over.w q⟩
  have : IsProper X.hom := hx.1
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact canonicalIso q.left D hx.2.2.choose_spec hy.2.2.choose_spec

def splitChange {U V W Z : Scheme.{u}} {f : V ⟶ U} {b : Z ⟶ W} {p : Z ⟶ V} {g : W ⟶ U}
    (h : IsPullback p b f g) [IsFinite f] [Flat f] [IsFinite b]
    [IsLocallyNoetherian U] [QuasiSeparatedSpace V] [QuasiSeparatedSpace Z]
    (D : Cover W) (D₀ : Cover U) (N : U.Modules) [N.IsQuasicoherent]
    (E : FiniteLocallyFreeSheaf W) (e : E.obj = (pullback g).obj N)
    (u : (𝟙_ Z.Modules) ≅ dual b (𝟙_ W.Modules) D) :
    (pullback p).obj (dual f N D₀) ≅ (pullback b).obj ((pullback g).obj N) := by
  have fp : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation b := MorphismProperty.of_isPullback h fp
  have : (algebraSheaf f).IsFinitePresentation := by unfold algebraSheaf; infer_instance
  have : (algebraSheaf b).IsFinitePresentation := by unfold algebraSheaf; infer_instance
  have lf : (algebraSheaf f).IsLocallyFree := isLocallyFree_pushforward f (𝟙_ V.Modules)
  refine baseChangeIso h D D₀ N (.inr lf) ≪≫ ?_
  rw [← e]
  exact generatedIso b D E u

/-- Over a marked chart, the chosen dualizing lines agree at the marked point.
The test base may be nonreduced and need not be Noetherian. -/
def SplitChart.canonical (C : SplitChart q x z) [Module.Finite k A]
    [IsFinite q.left] [Flat q.left] {n : ℕ} (hy : TopLine n Y K) (hx : TopLine n X L)
    (D : Cover T.left) [QuasiSeparatedSpace T.left]
    {φ : A →ₗ[k] k} (hf : φ.IsFrobeniusFunctional) :
    (pullback x.left).obj K.obj ≅ (pullback (x ≫ q).left).obj L.obj := by
  have : IsProper Y.hom := hy.1
  have : IsProper X.hom := hx.1
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := Scheme.IsSeparated.of_isSeparated X.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := quasiSeparatedSpace_of_quasiSeparated Y.hom
  let b := (fst T (SpecOver k A)).left
  have fb : IsFinite b := MorphismProperty.of_isPullback C.square inferInstance
  have : QuasiSeparatedSpace (T ⊗ SpecOver k A).left := quasiSeparatedSpace_of_quasiSeparated b
  let D₀ := affineCover X.left
  let i := canonicalLineIso (q := q) hy hx D₀
  let E := (InvertibleSheaf.toFiniteLocallyFree _).obj
    ((InvertibleSheaf.pullback (x ≫ q).left).obj L)
  let j := (pullback C.total.left).mapIso i ≪≫
    splitChange C.square D D₀ L.obj E (InvertibleSheaf.pullback_obj_obj (x ≫ q).left L)
      (productGenerator T D hf)
  let a := (lift (𝟙 T) z).left
  have ax : a ≫ C.total.left = x.left := congrArg Over.Hom.left C.section_total
  have ab : a ≫ b = 𝟙 T.left := congrArg Over.Hom.left (lift_fst (𝟙 T) z)
  exact atSection a b C.total.left x.left ab ax j

end Surfaces.Eff
