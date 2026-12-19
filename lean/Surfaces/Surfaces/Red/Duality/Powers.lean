/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Intersection.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
public import TauCeti.AlgebraicGeometry.LineBundle.Power

/-! # A common exponent for an ample affine cover -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.Ample

universe u

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

theorem inv_pow (n : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (TauCeti.tensorPow L.obj n) := by
  induction n with
  | zero => rw [TauCeti.tensorPow_zero]; infer_instance
  | succ n ih =>
    rw [TauCeti.tensorPow_succ]
    let P : InvertibleSheaf X := ⟨_, ih⟩
    exact (SheafOfModules.isInvertible X).prop_of_iso
      (InvertibleSheaf.tensorProductObjIso L P) (L.tensorProduct P).property

abbrev power (n : ℕ) : InvertibleSheaf X := ⟨_, inv_pow L n⟩

theorem power_mk (n : ℕ) : mk (power L n) = mk L ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact mk_eq_one_iff.mpr ⟨eqToIso (TauCeti.tensorPow_zero L.obj)⟩
  | succ n ih =>
    rw [pow_succ', ← ih, ← mk_tensorProduct]
    exact mk_eq_mk_iff.mpr ⟨eqToIso (TauCeti.tensorPow_succ L.obj n) ≪≫
      (InvertibleSheaf.tensorProductObjIso L (power L n)).symm⟩

theorem power_locus (s : Γ(L.obj, ⊤)) {n : ℕ} (hn : 0 < n) :
    let _ := inv_pow L n
    (TauCeti.tensorPow L.obj n).nonvanishingLocus (tensorPowSection s n) =
      L.obj.nonvanishingLocus s := by
  intro inv
  ext x
  obtain ⟨V, t, hx⟩ := exists_mem_trivialization L.obj x
  let i : V ⟶ ⊤ := homOfLE le_top
  have gen := (nonvanishingLocus_trivializationGenerator t).ge
  obtain ⟨r, hr⟩ := surjective_smul_of_le_nonvanishingLocus gen (L.obj.presheaf.map i.op s)
  have gen' : V ≤ (TauCeti.tensorPow L.obj n).nonvanishingLocus
      (tensorPowSection (trivializationGenerator L.obj t) n) := by
    refine (le_nonvanishingLocus_iff _ (𝟙 V)).mpr ?_
    simpa only [Category.comp_id] using bijective_smul_tensorPowSection
      (trivializationGenerator L.obj t) (by
        simpa only [Category.comp_id] using (le_nonvanishingLocus_iff _ (𝟙 V)).mp gen) n
  have eq := basicOpen_eq_inf_nonvanishingLocus i (tensorPowSection s n) gen'
    (f := r ^ n) (by rw [map_tensorPowSection, ← hr, tensorPowSection_smul])
  rw [X.basicOpen_pow _ hn, basicOpen_eq_inf_nonvanishingLocus i s gen hr] at eq
  exact ⟨fun h ↦ (show x ∈ V ⊓ L.obj.nonvanishingLocus s from eq.symm ▸
    (show x ∈ V ⊓ _ from ⟨hx, h⟩)).2, fun h ↦
    (show x ∈ V ⊓ (TauCeti.tensorPow L.obj n).nonvanishingLocus (tensorPowSection s n)
      from eq ▸ (show x ∈ V ⊓ L.obj.nonvanishingLocus s from ⟨hx, h⟩)).2⟩

/-- Keep the exponent so further multiples can be chosen after the affine cover. -/
theorem common_exponent {a : LineBundleClass X} (amp : a.IsAmple) :
    ∃ (b : ℕ) (P : InvertibleSheaf X) (ι : Type u) (_ : Fintype ι) (s : ι → Γ(P.obj, ⊤)),
      0 < b ∧ mk P = a ^ b ∧ (⨆ i, P.obj.nonvanishingLocus (s i)) = ⊤ ∧
        ∀ i, IsAffineOpen (P.obj.nonvanishingLocus (s i)) := by
  classical
  obtain ⟨S, cover, hS⟩ := amp.exists_finset_isAffineOpen_nonvanishingLocus
  choose n hn M eq s loc using fun i : S ↦ (hS i i.property).2
  let b := ∏ i, n i
  have pos : 0 < b := Finset.prod_pos fun i _ ↦ hn i
  obtain ⟨P, hP⟩ := mk_surjective (a ^ b)
  have ex (i : S) : ∃ t : Γ(P.obj, ⊤), P.obj.nonvanishingLocus t = i.val := by
    obtain ⟨m, hm⟩ := show n i ∣ b from Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    have hm' : 0 < m := Nat.pos_of_ne_zero fun z ↦ by simp [z, hm] at pos
    obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk P = mk (power (M i) m) by
      rw [power_mk, eq, hP, hm, pow_mul])
    change i.val ∈ Set.range (P.obj.nonvanishingLocus (U := ⊤))
    have := inv_pow (M i) m
    rw [range_nonvanishingLocus_eq_of_iso e ⊤]
    exact ⟨tensorPowSection (s i) m, (power_locus (M i) (s i) hm').trans (loc i)⟩
  choose t ht using ex
  refine ⟨b, P, S, inferInstance, t, pos, hP, ?_, fun i ↦ (ht i).symm ▸ (hS i i.property).1⟩
  simp only [ht]
  exact (sSup_eq_iSup' (s := (S : Set X.Opens))).symm.trans cover

theorem common {a : LineBundleClass X} (amp : a.IsAmple) :
    ∃ (P : InvertibleSheaf X) (ι : Type u) (_ : Fintype ι) (s : ι → Γ(P.obj, ⊤)),
      (⨆ i, P.obj.nonvanishingLocus (s i)) = ⊤ ∧
        ∀ i, IsAffineOpen (P.obj.nonvanishingLocus (s i)) := by
  obtain ⟨_, P, ι, fin, s, _, _, cov, aff⟩ := common_exponent amp
  exact ⟨P, ι, fin, s, cov, aff⟩

end Surfaces.Red.Ample
