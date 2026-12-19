/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Etale.Signs

/-! # The étale kernel of squaring is the constant sheaf of order two -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace Surfaces.Red.Kummer

universe u

variable (S : Scheme.{u})

local notation "J" => smallEtaleTopology S

/-- The coefficient sheaf of the Kummer boundary on the small site. -/
abbrev roots := (restrictEtale S).obj (kernel (square S))

private abbrev res := restrictEtale S ⋙ sheafToPresheaf J AddCommGrpCat.{u + 1}

private abbrev incl := (res S).map (kernel.ι (square S))

private def signs : (Functor.const S.Etaleᵒᵖ).obj ModTwo.{u} ⟶ (res S).obj (units S) where
  app T := AddCommGrpCat.ofHom (signHom Γ(T.unop.left, ⊤))
  naturality := by
    intro T V f
    ext m
    apply ULift.ext
    apply Additive.toMul.injective
    apply Units.ext
    change (Additive.toMul (signHom Γ(V.unop.left, ⊤) m).down).val =
      f.unop.left.appTop (Additive.toMul (signHom Γ(T.unop.left, ⊤) m).down).val
    by_cases h : m.down = 0 <;> simp [signHom, h]

private theorem zero : signs S ≫ (res S).map (square S) = 0 := by
  ext T m
  exact sign_square m

private def toRoots : (Functor.const S.Etaleᵒᵖ).obj ModTwo.{u} ⟶ (roots S).obj :=
  kernel.lift _ (signs S) (zero S) ≫ (PreservesKernel.iso (res S) (square S)).inv

private theorem incl_sign (T : S.Etaleᵒᵖ) (m : ModTwo.{u}) :
    (incl S).app T ((toRoots S).app T m) = signHom Γ(T.unop.left, ⊤) m := by
  have e : toRoots S ≫ incl S = signs S := by
    rw [toRoots, incl, Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]
  exact ConcreteCategory.congr_hom (congr_app e T) m

private theorem incl_inj (T : S.Etaleᵒᵖ) : Function.Injective ((incl S).app T) :=
  (AddCommGrpCat.mono_iff_injective _).mp <|
    (NatTrans.mono_iff_mono_app (incl S)).mp (inferInstanceAs (Mono (incl S))) T

private theorem square_eq_one (T : S.Etaleᵒᵖ) (x : (roots S).obj.obj T) :
    let a : Γ(T.unop.left, ⊤)ˣ := Additive.toMul ((incl S).app T x).down
    (a : Γ(T.unop.left, ⊤)) * a = 1 := by
  have e : incl S ≫ (res S).map (square S) = 0 := by
    rw [incl, ← Functor.map_comp, kernel.condition, Functor.map_zero]
  have eq : (incl S).app T x + (incl S).app T x = 0 :=
    ConcreteCategory.congr_hom (congr_app e T) x
  exact congrArg (fun u : ULift.{u + 1} (Additive Γ(T.unop.left, ⊤)ˣ) ↦
    (Additive.toMul u.down).val) eq

private theorem locally_injective (h : IsUnit (2 : Γ(S, ⊤))) :
    Presheaf.IsLocallyInjective J (toRoots S) where
  equalizerSieve_mem {T} m n he := by
    by_cases hm : m = n
    · subst n
      simp
    have : IsEmpty T.unop.left := by
      refine ⟨fun x ↦ hm ?_⟩
      have : Nontrivial Γ(T.unop.left, ⊤) :=
        (T.unop.left.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
      apply sign_injective (R := Γ(T.unop.left, ⊤)) (two_pullback T.unop.hom h)
      rw [← incl_sign S T, ← incl_sign S T, he]
    exact (J).superset_covering bot_le (bot_mem_smallGrothendieckTopology _)

private def value {T : S.Etale} (x : (roots S).obj.obj (op T)) : Γ(T.left, ⊤) :=
  (Additive.toMul ((incl S).app (op T) x).down).val

private theorem value_map {T V : S.Etale} (f : V ⟶ T) (x : (roots S).obj.obj (op T)) :
    value S ((roots S).obj.map f.op x) = f.left.appTop (value S x) := by
  have e := ConcreteCategory.congr_hom ((incl S).naturality f.op) x
  exact congrArg (fun u : ULift.{u + 1} (Additive Γ(V.left, ⊤)ˣ) ↦
    (Additive.toMul u.down).val) e

private theorem lift_sign {T : S.Etale} (x : (roots S).obj.obj (op T))
    (h : value S x = 1 ∨ value S x = -1) :
    ∃ m : ModTwo.{u}, (toRoots S).app (op T) m = x := by
  rcases h with h | h
  · refine ⟨0, incl_inj S _ ?_⟩
    rw [incl_sign]
    apply ULift.ext
    apply Additive.toMul.injective
    apply Units.ext
    exact h.symm
  · refine ⟨ULift.up 1, incl_inj S _ ?_⟩
    rw [incl_sign]
    apply ULift.ext
    apply Additive.toMul.injective
    apply Units.ext
    exact h.symm

private theorem locally_surjective (h : IsUnit (2 : Γ(S, ⊤))) :
    Presheaf.IsLocallySurjective J (toRoots S) where
  imageSieve_mem {T} x := by
    have hs : value S x * value S x = 1 := square_eq_one S (op T) x
    choose V hx he using locally_sign (X := T.left) (two_pullback T.hom h) (value S x) hs
    let f (t : T.left) : Etale.mk ((V t).ι ≫ T.hom) ⟶ T :=
      MorphismProperty.Over.homMk (V t).ι
    refine (J).superset_covering ?_ ((ofArrows_mem_smallEtaleTopology_iff f).2 ?_)
    · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
      intro t
      apply lift_sign S
      rw [value_map]
      exact he t
    · exact Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.mpr ⟨t, ⟨⟨t, hx t⟩, rfl⟩⟩

/-- Send the nonzero class modulo two to the negative unit on every étale chart. -/
def constantToRoots : (constantSheaf J AddCommGrpCat.{u + 1}).obj ModTwo.{u} ⟶ roots S :=
  ⟨sheafifyLift J (toRoots S) (roots S).property⟩

theorem isIso_constantToRoots (h : IsUnit (2 : Γ(S, ⊤))) : IsIso (constantToRoots S) := by
  have := locally_injective S h
  have := locally_surjective S h
  apply ((J).W_sheafToPresheaf_map_iff_isIso _).mp
  apply (J).W.of_precomp _ _ ((J).W_toSheafify ((Functor.const _).obj ModTwo.{u}))
  change (J).W (_ ≫ sheafifyLift J (toRoots S) (roots S).property)
  rw [toSheafify_sheafifyLift]
  exact (J).W_of_isLocallyBijective (toRoots S)

/-- The small étale sheaf μ₂ is constant wherever 2 is invertible. -/
def rootsIso (h : IsUnit (2 : Γ(S, ⊤))) :
    roots S ≅ (constantSheaf J AddCommGrpCat.{u + 1}).obj ModTwo.{u} := by
  have := isIso_constantToRoots S h
  exact (asIso (constantToRoots S)).symm

end Surfaces.Red.Kummer
