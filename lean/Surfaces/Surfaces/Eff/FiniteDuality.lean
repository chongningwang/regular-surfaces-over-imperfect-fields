/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module


public import Surfaces.Eff.FiniteDualityChart

/-! # Gluing the affine right adjoints to pushforward

We represent compatible families by a kernel of maps of finite products.
The overlap arrows are the transposes of restricted local counits.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules Opposite
namespace Surfaces.Eff.FiniteDuality
universe u
variable {X Y : Scheme.{u}}

variable {U V : X.Opens} {P Q W : X.Modules}

/-- Restrict a morphism on the slice site to a smaller open. -/
def cut (i : V ≤ U) (a : Local U Q W) : Local V Q W :=
  Q.linearHomObjEquiv W V ((Q.val.linearHom W).obj.map (homOfLE i).op
    ((Q.linearHomObjEquiv W U).symm a))

lemma cut_app (i : V ≤ U) (a : Local U Q W) {T : X.Opens} (j : T ≤ V)
    (m : Q.val.obj (op T)) :
    (cut i a).val.app (op (Over.mk (homOfLE j))) m =
      a.val.app (op (Over.mk (homOfLE (j.trans i)))) m := by
  unfold cut
  refine (SheafOfModules.linearHomObjEquiv_map_app Q W (homOfLE i) (homOfLE j)
    ((Q.linearHomObjEquiv W U).symm a) m).trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

lemma cut_comp (i : V ≤ U) (a : P ⟶ Q) (b : Local U Q W) :
    cut i (a.over U ≫ b) = a.over V ≫ cut i b := by
  ext T m
  rcases T with ⟨T, ⟨⟨⟩⟩, j⟩
  exact (cut_app i _ j.le m).trans (cut_app i b j.le (a.val.app (op T) m)).symm

lemma cut_over (i : V ≤ U) (a : Q ⟶ W) : cut i (a.over U) = a.over V := by
  ext T m
  rcases T with ⟨T, ⟨⟨⟩⟩, j⟩
  exact cut_app i _ j.le m

variable (f : Y ⟶ X) [IsAffineHom f] [QuasiSeparatedSpace Y] (W : X.Modules)

def transition (h : IsAffineOpen U) (k : IsAffineOpen V) (i : V ≤ U) :
    piece f W h ⟶ piece f W k :=
  (pieceEquiv f W k _).symm (cut i (pieceEquiv f W h _ (𝟙 _)))

theorem transition_spec (h : IsAffineOpen U) (k : IsAffineOpen V) (i : V ≤ U)
    {N : Y.Modules} [N.IsQuasicoherent] (b : N ⟶ piece f W h) :
    pieceEquiv f W k N (b ≫ transition f W h k i) = cut i (pieceEquiv f W h N b) := by
  rw [pieceEquiv_natural, transition, Equiv.apply_symm_apply, ← cut_comp,
    ← pieceEquiv_natural, Category.comp_id]

/-- A finite affine cover with affine pairwise intersections. -/
structure Cover (X : Scheme.{u}) where
  I : Type u
  [finite : Finite I]
  U : I → X.Opens
  covers : ⨆ i, U i = ⊤
  aff : ∀ i, IsAffineOpen (U i)
  overlap : ∀ i j, IsAffineOpen (U i ⊓ U j)

attribute [instance] Cover.finite

def affineCover (X : Scheme.{u}) [CompactSpace X] [X.IsSeparated] : Cover X where
  I := X.affineCover.finiteSubcover.I₀
  U i := (X.affineCover.finiteSubcover.f i).opensRange
  covers := X.affineCover.finiteSubcover.iSup_opensRange
  aff i := by
    unfold Scheme.OpenCover.finiteSubcover
    exact isAffineOpen_opensRange (X.affineCover.f _)
  overlap i j := by
    unfold Scheme.OpenCover.finiteSubcover
    exact (isAffineOpen_opensRange (X.affineCover.f _)).inf
      (isAffineOpen_opensRange (X.affineCover.f _))

instance qcProduct {ι : Type u} [Finite ι] (M : ι → Y.Modules)
    [∀ i, (M i).IsQuasicoherent] : (∏ᶜ M).IsQuasicoherent := by
  have : HasBiproduct M := HasBiproduct.of_hasProduct M
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    ((biproduct.isoCoproduct M).symm ≪≫ biproduct.isoProduct M) (isQuasicoherent_sigma M)

variable (D : Cover X)

abbrev parts (i : D.I) := piece f W (D.aff i)
abbrev overlaps (p : D.I × D.I) := piece f W (D.overlap p.1 p.2)

def diff : ∏ᶜ parts f W D ⟶ ∏ᶜ overlaps f W D :=
  Pi.lift fun p ↦
    Pi.π _ p.1 ≫ transition f W (D.aff p.1) (D.overlap p.1 p.2) inf_le_left -
    Pi.π _ p.2 ≫ transition f W (D.aff p.2) (D.overlap p.1 p.2) inf_le_right

/-- The representing object consists of tuples agreeing on each overlap. -/
abbrev dual := kernel (diff f W D)

instance : (dual f W D).IsQuasicoherent := by
  unfold dual
  infer_instance

variable {N : Y.Modules} [N.IsQuasicoherent]

def component (b : N ⟶ ∏ᶜ parts f W D) (i : D.I) :=
  pieceEquiv f W (D.aff i) N (b ≫ Pi.π _ i)

theorem compatible (b : N ⟶ ∏ᶜ parts f W D) :
    b ≫ diff f W D = 0 ↔ ∀ i j,
      cut (inf_le_left (a := D.U i) (b := D.U j)) (component f W D b i) =
      cut inf_le_right (component f W D b j) := by
  have e (i j : D.I) : (b ≫ diff f W D) ≫ Pi.π _ (i, j) = 0 ↔
      cut (inf_le_left (a := D.U i) (b := D.U j)) (component f W D b i) =
      cut inf_le_right (component f W D b j) := by
    rw [Category.assoc, diff, Pi.lift_comp_π, Preadditive.comp_sub, sub_eq_zero,
      ← Category.assoc, ← Category.assoc, ← (pieceEquiv f W (D.overlap i j) N).injective.eq_iff,
      transition_spec, transition_spec]
    rfl
  constructor
  · intro hb i j
    exact (e i j).mp (by rw [hb, zero_comp])
  · intro hh
    apply Pi.hom_ext
    rintro ⟨i, j⟩
    rw [zero_comp]
    exact (e i j).mpr (hh i j)

theorem glue {A B : X.Modules} (s : ∀ i, Local (D.U i) A B)
    (hs : ∀ i j, cut (inf_le_left (a := D.U i) (b := D.U j)) (s i) =
      cut inf_le_right (s j)) :
    ∃! t : A ⟶ B, ∀ i, t.over (D.U i) = s i := by
  have h (i j : D.I) (T : X.Opens) (hi : T ≤ D.U i) (hj : T ≤ D.U j)
      (m : A.val.obj (op T)) :
      (s i).val.app (op (Over.mk (homOfLE hi))) m =
        (s j).val.app (op (Over.mk (homOfLE hj))) m := by
    have e := cut_app inf_le_left (s i) (le_inf hi hj) m
    rw [hs i j] at e
    exact e.symm.trans (cut_app inf_le_right (s j) (le_inf hi hj) m)
  refine ⟨A.glueOfOpenCover B D.U D.covers s h, ?_, ?_⟩
  · intro i
    ext T m
    rcases T with ⟨T, ⟨⟨⟩⟩, j⟩
    exact A.glueOfOpenCover_app B D.U D.covers s h i T j.le m
  · intro t ht
    apply A.glueOfOpenCover_unique B D.U D.covers s h
    intro i T hi m
    rw [← ht i]
    rfl

theorem exists_counit :
    ∃! t : (pushforward f).obj (dual f W D) ⟶ W, ∀ i,
      t.over (D.U i) = component f W D (kernel.ι (diff f W D)) i :=
  glue D _ ((compatible f W D _).mp (kernel.condition _))

/-- The global counit is determined by the local coextension counits. -/
def counit := (exists_counit f W D).exists.choose

theorem counit_spec (b : N ⟶ dual f W D) (i : D.I) :
    ((pushforward f).map b ≫ counit f W D).over (D.U i) =
      component f W D (b ≫ kernel.ι (diff f W D)) i := by
  change ((pushforward f).map b).over _ ≫ (counit f W D).over _ = _
  rw [show (counit f W D).over (D.U i) = _ from
    (exists_counit f W D).exists.choose_spec i]
  unfold component
  rw [Category.assoc, pieceEquiv_natural _ _ _ b]

/-- Adjunction on quasi-coherent sources, with no coherence assumption on W. -/
theorem bijective (N : Y.Modules) [N.IsQuasicoherent] :
    Function.Bijective (fun b : N ⟶ dual f W D ↦ (pushforward f).map b ≫ counit f W D) := by
  constructor
  · intro b c e
    apply (cancel_mono (kernel.ι (diff f W D))).mp
    apply Pi.hom_ext
    intro i
    apply (pieceEquiv f W (D.aff i) N).injective
    change component f W D (b ≫ kernel.ι _) i = component f W D (c ≫ kernel.ι _) i
    dsimp only at e
    rw [← counit_spec, ← counit_spec, e]
  · intro t
    let b : N ⟶ ∏ᶜ parts f W D :=
      Pi.lift fun i ↦ (pieceEquiv f W (D.aff i) N).symm (t.over (D.U i))
    have hb (i : D.I) : component f W D b i = t.over (D.U i) := by
      unfold component b
      rw [Pi.lift_comp_π, Equiv.apply_symm_apply]
    have ok := (compatible f W D b).mpr (by
      intro i j
      rw [hb, hb, cut_over, cut_over])
    refine ⟨kernel.lift _ b ok, ?_⟩
    dsimp only
    apply (glue D _ ((compatible f W D b).mp ok)).unique _ (fun i ↦ (hb i).symm)
    intro i
    rw [counit_spec, kernel.lift_ι]

end Surfaces.Eff.FiniteDuality
