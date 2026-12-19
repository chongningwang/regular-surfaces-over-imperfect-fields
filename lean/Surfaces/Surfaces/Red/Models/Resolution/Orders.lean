/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Resolution.LocalPullback
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Cartier.Inverse
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LinearEquivalence

/-! # Rational trivializations and orders on the isomorphism locus -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open SchemeWeilDivisor WeilDivisor

namespace Surfaces.Red.Modification

open Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  [dx : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))]
  [dy : ∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {D : SchemeWeilDivisor Y} {R : SchemeWeilDivisor X}

theorem local_generator (h : D.IsLocallyPrincipal) (x : Y) :
    ∃ U : Y.Opens, x ∈ U ∧ ∀ V : Y.Opens, V ≤ U → ∀ [Nonempty V],
      ∃ s : Γ(D.sheaf, V), value D.sheafι V s ≠ 0 ∧
        ∀ t : CodimensionOnePoint Y, (t : Y) ∈ V → Y.ord (value D.sheafι V s) (t : Y) = -D t := by
  obtain ⟨U, mem, g, eq⟩ := isLocallyPrincipal_iff.mp h.neg x
  let z : Y.functionField := g.toMul
  have ord (t : CodimensionOnePoint Y) (ht : (t : Y) ∈ U) : Y.ord z (t : Y) = -D t := by
    have h := eq t ht
    rw [coeff_neg, orderAt_apply] at h
    exact h.symm
  refine ⟨U, mem, fun V le _ ↦ ?_⟩
  obtain ⟨s, hs⟩ := (divisor_value D V z).mpr (fun t ht ↦ .inr (ord t (le ht)).ge)
  exact ⟨s, hs.symm ▸ g.toMul.ne_zero, fun t ht ↦ by rw [hs, ord t (le ht)]⟩

variable (f : X ⟶ Y) [IsModification f]

omit dx dy in
theorem ord_over_iso (U : Y.Opens) [IsIso (f ∣_ U)] {x : X} (hx : f x ∈ U)
    (z : Y.functionField) : X.ord (f.functionFieldMap.hom z) x = Y.ord z (f x) := by
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
  let j := (f ⁻¹ᵁ U).ι
  have : IsOpenImmersion (j ≫ f) := by
    rw [show j ≫ f = (f ∣_ U) ≫ U.ι from (morphismRestrict_ι f U).symm]
    infer_instance
  let t : f ⁻¹ᵁ U := ⟨x, hx⟩
  have h := Scheme.ord_functionFieldMap (j ≫ f) z t
  rw [Scheme.Hom.functionFieldMap_comp] at h
  exact (Scheme.ord_functionFieldMap j (f.functionFieldMap.hom z) t).symm.trans h

variable (e : (pullback f).obj D.sheaf ≅ R.sheaf)

theorem rational_scalar (h : D.IsLocallyPrincipal) :
    ∃ c : X.functionFieldˣ, ∀ (V : Y.Opens) [Nonempty V] (t : Γ(D.sheaf, V)),
      value R.sheafι (f ⁻¹ᵁ V) (transport f e V t) =
        f.functionFieldMap.hom (value D.sheafι V t) * c := by
  obtain ⟨U, dense, _, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  obtain ⟨W, hw, gen⟩ := local_generator h (genericPoint Y)
  have : Nonempty U := dense.nonempty.to_subtype
  let T := U ⊓ W
  have : Nonempty T := ⟨⟨genericPoint Y, Scheme.genericPoint_mem U, hw⟩⟩
  have : IsIso (f ∣_ T) :=
    IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) iso inf_le_left
  obtain ⟨s, nz, _⟩ := gen T inf_le_right
  have nz' : value R.sheafι (f ⁻¹ᵁ T) (transport f e T s) ≠ 0 := by
    intro eq
    have he : transport f e T s = transport f e T 0 := by
      apply injective_value
      rw [eq]
      simpa using (transport_smul f e T 0 s).symm
    exact nz (by rw [(transport_bijective f e T).1 he, map_zero])
  let c := value R.sheafι (f ⁻¹ᵁ T) (transport f e T s) /
    f.functionFieldMap.hom (value D.sheafι T s)
  have nc : c ≠ 0 := div_ne_zero nz'
    ((map_ne_zero_iff f.functionFieldMap.hom f.functionFieldMap.hom.injective).mpr nz)
  refine ⟨Units.mk0 c nc, fun V _ t ↦ ?_⟩
  rw [transport_ratio f e T s nz, map_div₀, Units.val_mk0]
  unfold c
  rw [div_mul_eq_mul_div, mul_div_assoc]

end Surfaces.Red.Modification
