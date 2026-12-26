/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DominantOrders
public import Surfaces.Eff.FrobeniusGraph

/-! # Frobenius on principal parts factors through the normal graph -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

namespace Surfaces.Eff.Parts

universe u

variable {W Q : Scheme.{u}} [IsIntegral W] [IsIntegral Q] {p : ℕ} [Fact p.Prime]
  (b : Q ⟶ W) (c : W ⟶ Q) (hw : (p : Γ(W, ⊤)) = 0)
  (fac : c ≫ b = W.frobenius p hw)

include fac in
theorem dominant_return [IsIntegralHom b] : IsDominant c := by
  apply isDominant_iff_genericPoint_eq.mpr
  have h := FieldLimit.coheight_le (g := b) (c (genericPoint W))
  rw [← Scheme.Hom.comp_apply, fac, Scheme.frobenius_apply,
    Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at h
  exact Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp (le_bot_iff.mp h))

include fac in
theorem field_power [IsDominant b] [IsDominant c] (w : W.functionField) :
    c.functionFieldMap.hom (b.functionFieldMap.hom w) = w ^ p := by
  have hz : (p : W.functionField) = 0 := by
    simpa only [map_natCast, map_zero] using congr((W.germToFunctionField ⊤) $hw)
  have eq : b.functionFieldMap ≫ c.functionFieldMap =
      CommRingCat.ofHom (TauCeti.powRingHom W.functionField p hz) := by
    rw [← Spec.map_inj, ← cancel_mono (W.fromSpecStalk (genericPoint W)),
      Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
      ← Category.assoc, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc,
      fac, Scheme.Spec_map_powRingHom, Scheme.frobenius_naturality]
  exact (congrArg (fun l : W.functionField ⟶ W.functionField ↦ l.hom w) eq).trans
    (TauCeti.powRingHom_apply _ _)

variable [IsNoetherian W] [IsNormalScheme W] [IsNoetherian Q] [IsNormalScheme Q]
  [IsDominant b] [IsDominant c] {P : Scheme.CartierDivisor W} {D : Scheme.CartierDivisor Q}

omit [IsNormalScheme Q] in
theorem forward_order (pull : Pulls b P D) {U : W.Opens} {w : W.functionField}
    (h : HasOrder U P.toWeilDivisor w) :
    HasOrder (b ⁻¹ᵁ U) D.toWeilDivisor (b.functionFieldMap.hom w) := by
  intro nz i hi
  obtain ⟨a, ha⟩ := exists_isLocalEquationAt P (b i)
  obtain ⟨V, hv, he⟩ := isLocalEquationAt_iff.mp (pull _ _ ha)
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  refine le_trans (le_of_eq (coeff_toWeilDivisor_eq_ord D i hv _ he)) ?_
  exact order_transport b h i hi a ha nz

include fac in
omit [IsNormalScheme W] in
theorem return_order (pull : Pulls b P D) {U : W.Opens} {z : Q.functionField}
    (h : HasOrder (b ⁻¹ᵁ U) D.toWeilDivisor z) :
    HasOrder U (p • P.toWeilDivisor) (c.functionFieldMap.hom z) := by
  intro nz i hi
  have back : b (c i) = (i : W) := by
    rw [← Scheme.Hom.comp_apply, fac, Scheme.frobenius_apply]
  obtain ⟨a, ha⟩ := exists_isLocalEquationAt P (i : W)
  have hd := pull (c i) a (by rw [back]; exact ha)
  have r := order_transport c h i (show b (c i) ∈ U by rw [back]; exact hi) _ hd nz
  obtain ⟨V, hv, he⟩ := isLocalEquationAt_iff.mp ha
  have : Nonempty V := ⟨⟨_, hv⟩⟩
  have coeff : P.toWeilDivisor i = _ := coeff_toWeilDivisor_eq_ord P i hv _ he
  rw [Finsupp.smul_apply, coeff, nsmul_eq_mul]
  change W.ord (c.functionFieldMap.hom (b.functionFieldMap.hom a.val)) (i : W) ≤ _ at r
  rw [field_power b c hw fac, Scheme.ord_pow] at r
  exact r

include fac in
/-- The map used for uniform injectivity is zero whenever the intermediate
negative twist has vanishing first cohomology. -/
theorem frobenius_zero
    [∀ i : CodimensionOnePoint W, IsDiscreteValuationRing (W.presheaf.stalk (i : W))]
    [∀ i : CodimensionOnePoint Q, IsDiscreteValuationRing (Q.presheaf.stalk (i : Q))]
    [CharP W.functionField p] (pull : Pulls b P D)
    (van : Subsingleton (H D.toWeilDivisor)) :
    frobenius p P.toWeilDivisor = 0 := by
  have parts := (parts_iff (-D.toWeilDivisor)).mp van
  rw [neg_neg] at parts
  ext x
  obtain ⟨U, mem, w, hx, hy⟩ := (frobenius_eq_iff (p := p) (x := x)).mp rfl
  have compat := hx.compatible mem
  obtain ⟨z, hz⟩ := parts (fun q ↦ b ⁻¹ᵁ U (b q)) (fun q ↦ mem _)
    (fun q ↦ b.functionFieldMap.hom (w (b q))) (fun q r ↦ by
      rw [← map_sub, ← Scheme.Hom.preimage_inf]
      exact forward_order b pull (compat _ _))
  apply (hy.zero mem).mpr
  refine ⟨c.functionFieldMap.hom z, fun i ↦ ?_⟩
  have h := hz (c i)
  rw [← Scheme.Hom.comp_apply, fac, Scheme.frobenius_apply] at h
  have e := return_order b c hw fac pull h
  rw [map_sub, field_power b c hw fac] at e
  exact e

end Surfaces.Eff.Parts
