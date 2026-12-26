/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.UniformFrobenius

/-! # The action of Frobenius on first cohomology via principal parts -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules SchemeWeilDivisor Surfaces.Red Modification

namespace Surfaces.Eff.Parts

universe u

variable {W : Scheme.{u}} [IsIntegral W] [IsNoetherian W]
  [∀ i : CodimensionOnePoint W, IsDiscreteValuationRing (W.presheaf.stalk (i : W))]

noncomputable section

abbrev H (B : SchemeWeilDivisor W) := Cohomology (-B).sheaf 1

private abbrev seq (B : SchemeWeilDivisor W) := ShortComplex.cokernelSequence (-B).sheafι

private theorem exactSeq (B : SchemeWeilDivisor W) : (seq B).ShortExact :=
  .mk' (ShortComplex.cokernelSequence_exact _) inferInstance inferInstance

private def boundary (B : SchemeWeilDivisor W) :
    Γ(cokernel (-B).sheafι, ⊤) →+ H B :=
  (cohomologyδ (exactSeq B) 0 1 rfl).comp
    (cohomologyZeroEquiv (seq B).X₃).symm.toAddMonoidHom

/-- A class is given by rational functions modulo the order bounds on a cover. -/
def Represents (B : SchemeWeilDivisor W) (x : H B) (U : W → W.Opens)
    (w : W → W.functionField) : Prop :=
  ∃ t : Γ(cokernel (-B).sheafι, ⊤), boundary B t = x ∧
    ∀ i : W, ∀ V : W.Opens, V ≤ U i → ∀ [Nonempty V],
      principalPart (-B) V (w i) = (cokernel (-B).sheafι).presheaf.map V.leTop.op t

variable {B : SchemeWeilDivisor W} {x y : H B} {U V : W → W.Opens} {w v : W → W.functionField}

theorem representations (B : SchemeWeilDivisor W) (x : H B) :
    ∃ U : W → W.Opens, (∀ i, i ∈ U i) ∧ ∃ w, Represents B x U w := by
  have : (seq B).X₂.presheaf.IsFlasque :=
    inferInstanceAs (Scheme.rationalFunctions W).presheaf.IsFlasque
  obtain ⟨a, ha⟩ := cohomologyδ_surjective_of_isFlasque (exactSeq B) 0 1 rfl x
  let t := cohomologyZeroEquiv (seq B).X₃ a
  choose U mem lift using local_lifts (cokernel.π (-B).sheafι) t
  have nonempty (i) : Nonempty (U i) := ⟨⟨i, mem i⟩⟩
  choose l hl using lift
  refine ⟨U, mem, fun i ↦ Scheme.rationalFunctionsEquiv (U i) (l i), t, ?_, ?_⟩
  · change cohomologyδ (exactSeq B) 0 1 rfl ((cohomologyZeroEquiv _).symm _) = _
    rw [show t = _ from rfl, AddEquiv.symm_apply_apply]; exact ha
  intro i V le _
  erw [← principalPart_res _ (homOfLE le), principalPart, LinearEquiv.symm_apply_apply, hl,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem Represents.compatible (h : Represents B x U w) (mem : ∀ i, i ∈ U i) (i j : W) :
    HasOrder (U i ⊓ U j) B (w i - w j) := by
  obtain ⟨t, _, ht⟩ := h
  have ne (k) : Nonempty (U k) := ⟨k, mem k⟩
  have : Nonempty (U i ⊓ U j : W.Opens) :=
    ⟨genericPoint W, Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩
  have a := (principalPart_eq (-B) (U i ⊓ U j) _ _).mp
    ((ht i _ inf_le_left).trans (ht j _ inf_le_right).symm)
  rwa [neg_neg] at a

theorem Represents.sub (h : Represents B x U w) (g : Represents B y V v) :
    Represents B (x - y) (fun i ↦ U i ⊓ V i) (fun i ↦ w i - v i) := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨t, rfl, ht⟩ := g
  refine ⟨s - t, map_sub _ _ _, fun i A le _ ↦ ?_⟩
  rw [map_sub, ← hs i A (le.trans inf_le_left), ← ht i A (le.trans inf_le_right)]
  simp only [principalPart, map_sub]

theorem Represents.zero (h : Represents B x U w) (mem : ∀ i, i ∈ U i) :
    x = 0 ↔ ∃ a, ∀ i, HasOrder (U i) B (a - w i) := by
  obtain ⟨t, rfl, ht⟩ := h
  have nonempty (i) : Nonempty (U i) := ⟨⟨i, mem i⟩⟩
  change cohomologyδ (exactSeq B) 0 1 rfl ((cohomologyZeroEquiv _).symm t) = 0 ↔ _
  rw [exact_cohomologyMap_cohomologyδ (exactSeq B) 0 1 rfl]
  constructor
  · rintro ⟨a, ha⟩
    let r := cohomologyZeroEquiv (seq B).X₂ a
    have eq : (cokernel.π (-B).sheafι).app ⊤ r = t := by
      change (seq B).g.app ⊤ (cohomologyZeroEquiv (seq B).X₂ a) = _
      erw [← cohomologyZeroEquiv_cohomologyMap, ha, AddEquiv.apply_symm_apply]
    refine ⟨Scheme.rationalFunctionsEquiv ⊤ r, fun i ↦ ?_⟩
    erw [← neg_neg B, ← principalPart_eq, ht i _ le_rfl, ← principalPart_res _ (U i).leTop,
      principalPart, LinearEquiv.symm_apply_apply, eq]
  · rintro ⟨a, ha⟩
    refine ⟨(cohomologyZeroEquiv (seq B).X₂).symm ((Scheme.rationalFunctionsEquiv ⊤).symm a),
      (cohomologyZeroEquiv (seq B).X₃).injective ?_⟩
    erw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    let F : TopCat.Sheaf AddCommGrpCat W :=
      ⟨(cokernel (-B).sheafι).presheaf, (cokernel (-B).sheafι).isSheaf⟩
    refine F.eq_of_locally_eq' U ⊤ (fun i ↦ (U i).leTop)
      (fun i _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨i, mem i⟩) _ t (fun i ↦ ?_)
    refine (principalPart_res (-B) (U i).leTop a).trans
      (((principalPart_eq _ _ _ _).mpr ?_).trans (ht i _ le_rfl))
    rw [neg_neg]; exact ha i

variable (p : ℕ) [Fact p.Prime] [CharP W.functionField p]

/-- Graph of the p-power operation on principal parts. -/
@[expose] def Power (B : SchemeWeilDivisor W) (x : H B) (y : H (p • B)) : Prop :=
  ∃ U : W → W.Opens, (∀ i, i ∈ U i) ∧ ∃ w, Represents B x U w ∧
    Represents (p • B) y U (fun i ↦ w i ^ p)

theorem power_exists (x : H B) : ∃ y, Power p B x y := by
  obtain ⟨U, mem, w, hx⟩ := representations B x
  have ne (i) : Nonempty (U i) := ⟨i, mem i⟩
  let D := -(p • B)
  let F : TopCat.Sheaf AddCommGrpCat W :=
    ⟨(cokernel D.sheafι).presheaf, (cokernel D.sheafι).isSheaf⟩
  let s (i : W) := principalPart D (U i) (w i ^ p)
  have agree : TopCat.Presheaf.IsCompatible F.obj U s := by
    intro i j
    have : Nonempty (U i ⊓ U j : W.Opens) :=
      ⟨genericPoint W, Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩
    have a := hx.compatible mem i j
    refine (principalPart_res D (homOfLE inf_le_left) _).trans
      (((principalPart_eq D _ _ _).mpr ?_).trans
        (principalPart_res D (homOfLE inf_le_right) _).symm)
    rw [← sub_pow_char, show -D = p • B from neg_neg _]
    exact (HasOrder.pow_iff (Fact.out : p.Prime).pos).mpr a
  obtain ⟨r, hr, -⟩ := F.existsUnique_gluing' U ⊤ (fun i ↦ (U i).leTop)
    (fun i _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨i, mem i⟩) s agree
  refine ⟨_, U, mem, w, hx, r, rfl, ?_⟩
  intro i A le _
  change principalPart D A _ = F.obj.map _ r
  rw [← principalPart_res D (homOfLE le), ← show F.obj.map (U i).leTop.op r =
    principalPart D (U i) (w i ^ p) from hr i]
  change F.obj.map _ (F.obj.map _ r) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable {p} {a b : H (p • B)}

theorem Power.sub (h : Power p B x a) (g : Power p B y b) : Power p B (x - y) (a - b) := by
  obtain ⟨U, m, w, hx, ha⟩ := h
  obtain ⟨V, n, v, hy, hb⟩ := g
  refine ⟨fun i ↦ U i ⊓ V i, fun i ↦ ⟨m i, n i⟩, _, hx.sub hy, ?_⟩
  simp only [sub_pow_char]
  exact ha.sub hb

theorem Power.forward (h : Power p B x a) (e : x = 0) : a = 0 := by
  obtain ⟨U, m, w, hx, ha⟩ := h
  obtain ⟨z, hz⟩ := (hx.zero m).mp e
  apply (ha.zero m).mpr
  refine ⟨z ^ p, fun i ↦ ?_⟩
  rw [← sub_pow_char]
  exact (HasOrder.pow_iff (Fact.out : p.Prime).pos).mpr (hz i)

theorem Power.backward (h : Power p B x a) (no : ∀ z, ¬ AlphaClass p B z) (e : a = 0) :
    x = 0 := by
  obtain ⟨U, m, w, hx, ha⟩ := h
  obtain ⟨z, hz⟩ := (ha.zero m).mp e
  have ex : ∃ b, z = b ^ p := by
    by_contra! np
    exact no z ⟨np, fun i ↦ ⟨_, m i, w i, hz i⟩⟩
  obtain ⟨b, rfl⟩ := ex
  apply (hx.zero m).mpr
  refine ⟨b, fun i ↦ ?_⟩
  specialize hz i
  rw [← sub_pow_char] at hz
  exact (HasOrder.pow_iff (Fact.out : p.Prime).pos).mp hz

variable (p) in
noncomputable def frobenius (B : SchemeWeilDivisor W) : H B →+ H (p • B) := by
  let f := fun x : H B ↦ (power_exists p x).choose
  have h (x : H B) : Power p B x (f x) := (power_exists p x).choose_spec
  refine AddMonoidHom.mk' f (fun x y ↦ ?_)
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp
    (((h (x + y)).sub (h y)).sub (h x) |>.forward (by simp)))

/-- The additive map is independent of all choices of representatives. -/
theorem frobenius_eq_iff : frobenius p B x = a ↔ Power p B x a := by
  have h : Power p B x (frobenius p B x) := (power_exists p x).choose_spec
  constructor
  · rintro rfl
    exact h
  · intro g
    exact sub_eq_zero.mp ((h.sub g).forward (sub_self x))

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
  [IsNormalScheme Y] [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]

include k in
theorem uniform_injective (amp : HasAmpleLine Y) (D : SchemeWeilDivisor Y)
    (pos : 0 ≤ D) (hit : ∃ t, 0 < D t) (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNoetherian Z]
      [IsNormalScheme Z] (π : Z ⟶ Y) [IsModification π] (B : SchemeWeilDivisor Z),
      (∀ i, B (strictPrime π i) = (m • D) i) →
      ∀ [CharP Z.functionField p]
        [∀ i : CodimensionOnePoint Z, IsDiscreteValuationRing (Z.presheaf.stalk (i : Z))],
      Function.Injective (frobenius p B) := by
  obtain ⟨n, hn⟩ := uniform_no_alpha (k := k) amp D pos hit p
  refine ⟨n, ?_⟩
  intro m le Z _ _ _ π _ B h _ _ x y eq
  exact sub_eq_zero.mp ((frobenius_eq_iff.mp (map_sub (frobenius p B) x y)).backward
    (hn m le π B h) (sub_eq_zero.mpr eq))

end
end Surfaces.Eff.Parts
