/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DegreeZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic

/-! # Line filtrations and exterior powers

The list records quotient classes from the top down. Exactness for one
invertible quotient is stated separately from the induction through a flag.
A nonzero map from a degree-zero line sees a product of distinct positions
in the list of degree-zero factors.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory Limits Serre
open scoped ZeroObject

variable {C : Scheme.{u}}

noncomputable abbrev wedge (q : ℕ) (E : C.Modules) : C.Modules :=
  (SheafOfModules.exteriorPower C.sheaf q).obj E

/-- Extension of Q by A. -/
@[expose] def Extension (A E Q : C.Modules) : Prop :=
  ∃ (i : A ⟶ E) (π : E ⟶ Q) (zero : i ≫ π = 0), (ShortComplex.mk i π zero).ShortExact

/-- The standard short exact sequence for a locally split extension by
a line. This formulation allows the kernel to be an arbitrary module. -/
@[expose] def ExteriorSequence (C : Scheme.{u}) : Prop :=
  ∀ {A E : C.Modules} {Q : InvertibleSheaf C}, Extension A E Q.obj → ∀ q : ℕ,
    Extension (wedge (q + 1) A) (wedge (q + 1) E) (wedge q A ⊗ Q.obj)

inductive LineFlag : C.Modules → List (LineBundleClass C) → Prop
  | nil : LineFlag 0 []
  | cons {A E : C.Modules} {Q : InvertibleSheaf C} {l : List (LineBundleClass C)} :
      LineFlag A l → Extension A E Q.obj → LineFlag E (mk Q :: l)

theorem Extension.detect {A E Q P : C.Modules} (h : Extension A E Q)
    (f : P ⟶ E) (ne : f ≠ 0) : (∃ g : P ⟶ A, g ≠ 0) ∨ (∃ g : P ⟶ Q, g ≠ 0) := by
  obtain ⟨i, π, z, s⟩ := h
  by_cases eq : f ≫ π = 0
  · have := s.mono_f
    refine Or.inl ⟨s.exact.lift f eq, fun hz ↦ ne ?_⟩
    rw [← s.exact.lift_f f eq, hz, zero_comp]
  exact Or.inr ⟨_, eq⟩

theorem untwist {L Q : InvertibleSheaf C} {E : C.Modules}
    (f : L.obj ⟶ E ⊗ Q.obj) (ne : f ≠ 0) :
    ∃ (P : InvertibleSheaf C) (g : P.obj ⟶ E), g ≠ 0 ∧ mk L = mk Q * mk P := by
  obtain ⟨P, hp⟩ := mk_surjective (mk L / mk Q)
  have eq : mk L = mk P * mk Q := by rw [hp, div_mul_cancel]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (eq.trans (product_mk P Q).symm)
  let F := tensorRight Q.obj
  have : F.IsEquivalence := by
    unfold F
    rw [← Q.tensorRightDualEquivalence_inverse]
    infer_instance
  obtain ⟨g, hg⟩ := F.map_surjective (X := P.obj) (Y := E) (e.inv ≫ f)
  refine ⟨P, g, ?_, eq.trans (mul_comm ..)⟩
  rintro rfl
  apply ne
  rw [← cancel_epi e.inv, comp_zero, ← hg, F.map_zero]

theorem wedge_empty (q : ℕ) {L : C.Modules} (f : L ⟶ wedge (q + 1) (0 : C.Modules)) :
    f = 0 := by
  have hz : 𝟙 (wedge (q + 1) (0 : C.Modules)) = 0 := by
    apply TauCeti.SheafOfModules.exteriorPower_hom_ext (R := C.sheaf)
    intro U m
    have z : 𝟙 (0 : C.Modules) = 0 := Subsingleton.elim _ _
    have a : m 0 = 0 := ConcreteCategory.congr_hom (congrArg (fun f ↦
      f.val.app U) z) (m 0)
    have e : ModuleCat.exteriorPower.mk m = 0 :=
      ModuleCat.exteriorPower.mk.map_coord_zero 0 a
    have az {R : Type u} [Ring R] {U V : ModuleCat.{u} R} (g : U ⟶ V) : g 0 = 0 :=
      g.hom.map_zero
    erw [e, az, az, az]
  rw [← Category.comp_id f, hz, comp_zero]

theorem wedge_zero {E : C.Modules} {L : InvertibleSheaf C}
    (f : L.obj ⟶ wedge 0 E) (ne : f ≠ 0) :
    ∃ g : L.obj ⟶ (InvertibleSheaf.trivial C).obj, g ≠ 0 := by
  let e : wedge 0 E ≅ (InvertibleSheaf.trivial C).obj :=
    (SheafOfModules.exteriorPowerZeroIso C.sheaf).app E ≪≫
      (InvertibleSheaf.trivialObjIsoUnit C).symm
  exact ⟨f ≫ e.hom, fun hz ↦ ne ((cancel_mono e.hom).mp (by rw [hz, zero_comp]))⟩

variable {k : Type u} [Field k] [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- Sublist membership rules out repeated use of a single normal factor. -/
theorem LineFlag.factor (exterior : ExteriorSequence C) {E : C.Modules}
    {l : List (LineBundleClass C)} (flag : LineFlag E l)
    (deg : ∀ b ∈ l, eulerDegree k b = 0) {L : InvertibleSheaf C}
    (dl : eulerDegree k (mk L) = 0) {q : ℕ} (f : L.obj ⟶ wedge q E) (ne : f ≠ 0) :
    ∃ t : List (LineBundleClass C), t.Sublist l ∧ mk L = t.prod := by
  have empty {A : C.Modules} {M : InvertibleSheaf C} (dm : eulerDegree k (mk M) = 0)
      (g : M.obj ⟶ wedge 0 A) (ng : g ≠ 0) : mk M = 1 := by
    obtain ⟨u, nu⟩ := wedge_zero g ng
    have eq : mk (InvertibleSheaf.trivial C) = 1 := rfl
    exact (eq_of_degree_map (k := k) u nu (by rw [eq, dm, eulerDegree_one])).trans eq
  induction flag generalizing q L with
  | nil =>
    cases q with
    | zero => exact ⟨[], .slnil, empty dl f ne⟩
    | succ q => exact (ne (wedge_empty q f)).elim
  | @cons A E Q l _ ext ih =>
    cases q with
    | zero => exact ⟨[], List.nil_sublist _, empty dl f ne⟩
    | succ q =>
      have tail := fun b (hb : b ∈ l) ↦ deg b (List.mem_cons_of_mem _ hb)
      rcases (exterior ext q).detect f ne with ⟨g, ng⟩ | ⟨g, ng⟩
      · obtain ⟨t, sub, eq⟩ := ih tail dl g ng
        exact ⟨t, sub.cons _, eq⟩
      · obtain ⟨P, u, nu, eq⟩ := untwist g ng
        have dp : eulerDegree k (mk P) = 0 := by
          rw [eq, degree_mul, deg (mk Q) (List.mem_cons_self ..), zero_add] at dl
          exact dl
        obtain ⟨t, sub, et⟩ := ih tail dp u nu
        exact ⟨mk Q :: t, sub.cons_cons _, by rw [eq, et, List.prod_cons]⟩

end Surfaces.Eff
