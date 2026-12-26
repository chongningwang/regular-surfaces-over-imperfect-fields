/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import Surfaces.Eff.DoubleKernel
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! # Extending a functional regular on an affine cover -/

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open Scheme.Modules MonoidalCategory TopologicalSpace

namespace Surfaces.Eff.OrderFive.Residue
noncomputable section

namespace Extension

variable {X : Scheme.{0}} {M : X.Modules} [M.IsQuasicoherent]
    {T V W : X.Opens}

abbrev fn (i : W ≤ V) := X.presheaf.map (homOfLE i).op
abbrev sec (M : X.Modules) (i : W ≤ V) := M.presheaf.map (homOfLE i).op

theorem generate (a : IsAffineOpen V) (b : IsAffineOpen W) (i : W ≤ V)
    (P : Γ(M, W) → Prop) (base : ∀ m, P (sec M i m))
    (mul : ∀ (r : Γ(X, W)) m, P m → P (r • m))
    (add : ∀ x y, P x → P y → P (x + y)) (m : Γ(M, W)) : P m := by
  let := (fn i).hom.toAlgebra
  let _ : Module Γ(X, V) Γ(M, W) := Module.compHom _ (algebraMap Γ(X, V) Γ(X, W))
  have : IsScalarTower Γ(X, V) Γ(X, W) Γ(M, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  exact (M.isBaseChange_sectionsRestrictionLinearMap a b i fun _ ↦ rfl).inductionOn
    m base mul add

variable (t : IsAffineOpen T) (g : Γ(M, T) →ₗ[Γ(X, T)] Γ(X, T))

include t in
theorem lift (b : IsAffineOpen W) (i : W ≤ T) :
    ∃ l : Γ(M, W) →ₗ[Γ(X, W)] Γ(X, W), ∀ m, l (sec M i m) = fn i (g m) := by
  let := (fn i).hom.toAlgebra
  let _ : Module Γ(X, T) Γ(M, W) := Module.compHom _ (algebraMap Γ(X, T) Γ(X, W))
  have : IsScalarTower Γ(X, T) Γ(X, W) Γ(M, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  have h := M.isBaseChange_sectionsRestrictionLinearMap t b i fun _ ↦ rfl
  let p := (Algebra.linearMap Γ(X, T) Γ(X, W)).comp g
  exact ⟨h.lift p, h.lift_eq p⟩

variable (l : ∀ W : X.Opens, IsAffineOpen W → W ≤ T → Γ(M, W) →ₗ[Γ(X, W)] Γ(X, W))
    (hl : ∀ W b i m, l W b i (sec M i m) = fn i (g m))

def Matches (m : Γ(M, V)) (r : Γ(X, V)) :=
  ∀ W : X.Opens, ∀ (b : IsAffineOpen W) (i : W ≤ T) (j : W ≤ V),
    fn j r = l W b i (sec M j m)

include hl in
theorem chart (a : IsAffineOpen V) (u : T ≤ V)
    (reg : ∀ m, ∃ r, fn u r = g (sec M u m)) (b : IsAffineOpen W) (i : W ≤ V)
    (m : Γ(M, W)) : ∃ r, Matches l m r := by
  refine generate a b i (fun m ↦ ∃ r, Matches l m r) ?_ ?_ ?_ m
  · intro n
    obtain ⟨r, hr⟩ := reg n
    refine ⟨fn i r, fun A d j k ↦ ?_⟩
    have e := hl A d j (sec M u n)
    rw [← hr] at e
    unfold fn sec at *
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at e ⊢
    exact e.symm
  · rintro r n ⟨s, hs⟩
    refine ⟨r * s, fun A d j k ↦ ?_⟩
    rw [map_mul, hs A d j k, sec, Scheme.Modules.map_smul, LinearMap.map_smul]
    rfl
  · rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, fun A d j k ↦ by rw [map_add, hr A d j k, hs A d j k, map_add, map_add]⟩


omit [M.IsQuasicoherent] in
theorem smaller (i : W ≤ V) {m : Γ(M, V)} {r : Γ(X, V)} (h : Matches l m r) :
    Matches l (sec M i m) (fn i r) := by
  intro A b j k
  unfold fn sec
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  exact h A b j (k.trans i)

variable [IsIntegral X] [Nonempty T]

omit [M.IsQuasicoherent] in
theorem unique {m : Γ(M, V)} {r s : Γ(X, V)} (h : Matches l m r) (e : Matches l m s) :
    r = s := by
  rcases V.carrier.eq_empty_or_nonempty with a|a
  · have : Subsingleton Γ(X, V) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty (SetLike.ext' a))
    exact Subsingleton.elim _ _
  have : Nonempty V := a.to_subtype
  obtain ⟨_, ⟨W, b, rfl⟩, x, i⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Opens.mem_inf.mpr ⟨Scheme.genericPoint_mem T, Scheme.genericPoint_mem V⟩) (T ⊓ V).is_open'
  have : Nonempty W := ⟨⟨_, x⟩⟩
  have j : W ≤ T := i.trans inf_le_left
  have k : W ≤ V := i.trans inf_le_right
  exact map_injective_of_isIntegral X (homOfLE k) ((h W b j k).trans (e W b j k).symm)

variable {ι : Type} (C : ι → X.Opens) (aff : ∀ i, IsAffineOpen (C i))
    (cov : ⨆ i, C i = ⊤) (inc : ∀ i, T ≤ C i)
    (reg : ∀ i m, ∃ r, fn (inc i) r = g (sec M (inc i) m))

include aff cov reg hl in
theorem glue (m : Γ(M, V)) : ∃ r, Matches l m r := by
  let I := {W : X.Opens // IsAffineOpen W ∧ W ≤ V ∧ ∃ i, W ≤ C i}
  let D : I → X.Opens := Subtype.val
  have le (i : I) : D i ≤ V := i.property.2.1
  have cover : V ≤ iSup D := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cov.ge (Set.mem_univ x))
    obtain ⟨_, ⟨W, b, rfl⟩, y, j⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Opens.mem_inf.mpr ⟨hx, hi⟩) (V ⊓ C i).is_open'
    exact (le_iSup D ⟨W, b, j.trans inf_le_left, i, j.trans inf_le_right⟩) y
  have localize (i : I) : ∃ r, Matches l (sec M (le i) m) r := by
    obtain ⟨j, hj⟩ := i.property.2.2
    exact chart g l hl (aff j) (inc j) (reg j) i.property.1 hj _
  choose s hs using localize
  obtain ⟨r, hr, -⟩ := X.sheaf.existsUnique_gluing' D V (fun i ↦ homOfLE (le i)) cover s (by
    intro i j
    have a := smaller l (inf_le_left (a := D i) (b := D j)) (hs i)
    have b := smaller l (inf_le_right (a := D i) (b := D j)) (hs j)
    unfold sec at a b
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at a b
    exact unique l a b)
  refine ⟨r, fun W b j k ↦ ?_⟩
  obtain ⟨i⟩ := ‹Nonempty T›
  obtain ⟨p, hp⟩ := Opens.mem_iSup.mp (cov.ge (Set.mem_univ i.val))
  let q : I := ⟨W, b, k, p, j.trans (inc p)⟩
  have eq := hs q W b j le_rfl
  change X.presheaf.map (𝟙 _) (s q) = l W b j (M.presheaf.map (𝟙 _) _) at eq
  rw [X.presheaf.map_id, M.presheaf.map_id,
    ConcreteCategory.id_apply, ConcreteCategory.id_apply] at eq
  exact (hr q).trans eq

include aff cov reg t in
theorem extend : ∃ p : M ⟶ 𝟙_ X.Modules, ∀ m, p.app T m = g m := by
  choose L hL using fun W (b : IsAffineOpen W) (i : W ≤ T) ↦ lift t g b i
  choose p hp using fun V (m : Γ(M, V)) ↦ glue g L hL C aff cov inc reg m
  have add (V : X.Opens) (m n : Γ(M, V)) : p V (m + n) = p V m + p V n := by
    refine unique L (hp V _) fun W b i j ↦ ?_
    rw [map_add, hp V m W b i j, hp V n W b i j, map_add, map_add]
  have mul (V : X.Opens) (r : Γ(X, V)) (m : Γ(M, V)) : p V (r • m) = r * p V m := by
    refine unique L (hp V _) fun W b i j ↦ ?_
    rw [map_mul, hp V m W b i j, sec, Scheme.Modules.map_smul, LinearMap.map_smul]
    rfl
  let a : M.presheaf ⟶ (𝟙_ X.Modules).presheaf :=
    { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (p U.unop) (add U.unop))
      naturality := fun U V i ↦ by
        ext m
        exact unique L (hp _ _) (smaller L i.unop.le (hp _ m)) }
  refine ⟨⟨PresheafOfModules.homMk a fun U r m ↦ mul U.unop r m⟩, fun m ↦ ?_⟩
  exact unique L (hp T m) (fun W b i j ↦ (hL W b i m).symm)

end Extension

end
end Surfaces.Eff.OrderFive.Residue
