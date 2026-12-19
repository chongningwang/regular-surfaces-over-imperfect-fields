/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ChartExtension

/-! # Splitting functions on overlaps in a supporting chart -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open Ample Serre RegularSurface

variable (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) {V U W : X.Opens}

/-- A boundary killed by a shift is already zero, since its splitting
on the two opens pulls back along the trivialization. -/
theorem split_of_shift {F G : InvertibleSheaf X} {f : F.obj ⟶ G.obj}
    (hf : Shift L s F G f) (le : U ⊔ W ≤ L.obj.nonvanishingLocus s)
    (t : cohomologyOn F.obj 0 (U ⊓ W))
    (kill : cohomologyOnMap f 1 (U ⊔ W) (mayerVietorisδLinear F.obj U W 0 1 rfl t) = 0) :
    ∃ a : Γ(F.obj, U), ∃ b : Γ(F.obj, W),
      F.obj.presheaf.map (homOfLE inf_le_left).op a -
        F.obj.presheaf.map (homOfLE inf_le_right).op b =
          cohomologyOnZeroEquiv F.obj (U ⊓ W) t := by
  rw [mayerVietorisδLinear_apply, cohomologyOnMap_mayerVietorisδ,
    ← mayerVietorisδLinear_apply] at kill
  obtain ⟨⟨x, y⟩, eq⟩ := (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear
    G.obj U W 0 _).mp kill
  obtain ⟨a, ha⟩ := (hf.bij U (le_sup_left.trans le)).2 (cohomologyOnZeroEquiv G.obj U x)
  obtain ⟨b, hb⟩ := (hf.bij W (le_sup_right.trans le)).2 (cohomologyOnZeroEquiv G.obj W y)
  refine ⟨a, b, (hf.bij _ (inf_le_left.trans (le_sup_left.trans le))).1 ?_⟩
  have h := congrArg (cohomologyOnZeroEquiv G.obj (U ⊓ W)) eq
  rw [mayerVietorisFromProdLinear_apply, map_sub, cohomologyOnZeroEquiv_cohomologyOnRes,
    cohomologyOnZeroEquiv_cohomologyOnRes, cohomologyOnZeroEquiv_naturality] at h
  dsimp only at h
  rw [← ha, ← hb] at h
  rw [map_sub, ← h]
  exact congrArg₂ (· - ·) (PresheafOfModules.naturality_apply f.val _ a)
    (PresheafOfModules.naturality_apply f.val _ b)

abbrev structureLine (X : Scheme.{u}) : InvertibleSheaf X := ⟨𝟙_ X.Modules, inferInstance⟩

@[expose] def Splits (V : X.Opens) : Prop :=
  ∀ U W : X.Opens, U ⊔ W = V → ∀ t : Γ(X, U ⊓ W),
    ∃ a : Γ(X, U), ∃ b : Γ(X, W), X.presheaf.map (homOfLE inf_le_left).op a -
      X.presheaf.map (homOfLE inf_le_right).op b = t

/-- Vanishing for sufficiently large powers gives additive splitting on
the nonvanishing locus, without requiring that locus to be affine. -/
theorem splits [IsIntegral X] [IsNoetherian X] (nv : Nonempty V)
    (loc : L.obj.nonvanishingLocus s = V)
    (van : ∀ᶠ n : ℕ in atTop, ∀ F : InvertibleSheaf X, mk F = mk L ^ n →
      Subsingleton (Cohomology F.obj 1)) : Splits V := by
  intro U W eq t
  rw [← eq] at loc nv
  let F := structureLine X
  let y := (cohomologyOnZeroEquiv F.obj (U ⊓ W)).symm t
  let x := mayerVietorisδLinear F.obj U W 0 1 rfl y
  obtain ⟨G, f, hf, z, hz⟩ := extend_class L s nv loc F x
  obtain ⟨j, hj⟩ := hf.degree
  obtain ⟨n, hn⟩ := eventually_atTop.mp van
  let H := product G (power L n)
  have : Subsingleton (Cohomology H.obj 1) := by
    apply hn (j + n) (Nat.le_add_left _ _)
    have one : mk F = 1 := mk_eq_one_iff.mpr ⟨Iso.refl _⟩
    rw [product_mk, power_mk, hj, one, one_mul, pow_add]
  have := (cohomologyOnTopLinearEquiv H.obj 1).injective.subsingleton
  have zero : cohomologyOnMap (twist G L s n) 1 ⊤ z = 0 := @Subsingleton.elim _ this _ _
  have kill : cohomologyOnMap (f ≫ twist G L s n) 1 (U ⊔ W) x = 0 := by
    rw [cohomologyOnMap_comp, ConcreteCategory.comp_apply, ← hz, cohomologyOnMap_cohomologyOnRes,
      zero, map_zero]
  obtain ⟨a, b, hab⟩ := split_of_shift L s (hf.comp (shift L s G n)) loc.ge y kill
  unfold y at hab
  exact ⟨a, b, hab.trans ((cohomologyOnZeroEquiv F.obj (U ⊓ W)).apply_symm_apply t)⟩

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

theorem chart_splits (h : RegularSurface k X) {i : CodimensionOnePoint X}
    (first : (prime i).IsExceptionalCurveOfFirstKind)
    (chart : SupportingChart h i V) : Splits V := by
  have := h.integral
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨H, d, m, L, s, amp, hd, md, zero, rep, loc, inside⟩ := chart
  have nv : Nonempty V := ⟨⟨(i : X), inside ((prime_mem i i).mpr (specializes_refl _))⟩⟩
  apply splits L s nv loc.symm
  obtain ⟨N, bound⟩ := eventually_atTop.mp (h.middle_vanishing H amp)
  filter_upwards [eventually_ge_atTop N] with n hn F repF
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at md)
  have big : N ≤ n * m := hn.trans (Nat.le_mul_of_pos_right _ hm)
  have deg : row h i ((n * m) • H) = (((n * m) * d : ℕ) : ℤ) * weight k i := by
    rw [map_add, map_nsmul, nsmul_eq_mul, row, pairing_single, one_mul, one_mul,
      exceptional_self h i first, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at zero
    rw [row, map_nsmul, nsmul_eq_mul, zero]
    simp only [Nat.cast_mul, mul_assoc]
  have van := (h.extend_sections first deg (bound _ big) ((n * m) * d) le_rfl).1
  rw [rep, ← h.line_nsmul, smul_smul, smul_add, smul_smul] at repF
  have := h.coherent_finite F.obj 1
  rw [h.middle_eq F repF, Int.natCast_eq_zero] at van
  exact Module.finrank_zero_iff.mp van

end Surfaces.Red.LinearSystem
