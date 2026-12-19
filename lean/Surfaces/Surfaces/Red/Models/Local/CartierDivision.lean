/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ChartSplitting
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import all TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import all TauCeti.AlgebraicGeometry.IdealSheaf.Module
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-! # Division by a local equation of an effective Cartier divisor -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

open Scheme.IdealSheafData TensorProduct

variable (I : X.IdealSheafData) {V U W : X.Opens}

abbrev fn (s : Γ(I.sheaf, V)) : Γ(X, V) := I.sheafι.app V s

set_option backward.isDefEq.respectTransparency false in
/-- A section of the square is divisible by any local generator of the ideal. -/
theorem divide_square (eff : I.IsEffectiveCartier) (a : Γ(I.sheaf, V))
    (gen : let _ := eff.isInvertible_sheaf; V ≤ I.sheaf.nonvanishingLocus a)
    (z : Γ(X, V)) (hz : z ∈ (I * I).sections V) :
    ∃ b : Γ(I.sheaf, V), fn I b * fn I a = z := by
  have := eff.isInvertible_sheaf
  let e : I.sheaf ⊗ I.sheaf ≅ (I * I).sheaf :=
    I.sheaf.tensorUnderlyingIso I.sheaf ≪≫
      (TauCeti.SheafOfModules.tensorProductIso X.sheaf I.sheaf I.sheaf).symm ≪≫
        tensorProductSheafIso I eff
  have bij := bijective_tmulRight I.sheaf a (fun W j ↦ by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff a (𝟙 V)).mp gen W j)
  obtain ⟨b, hb⟩ := bij.2 (e.inv.app V ((I * I).sectionMk z hz))
  have eq : e.hom.app V (tmulRight I.sheaf a b) = sectionsMul I I V b a :=
    by
      have h := TauCeti.SheafOfModules.forget_μ_comp_map (R := X.sheaf) e.hom
      unfold e at h
      rw [Iso.trans_hom, Iso.inv_hom_id_assoc, Adjunction.homEquiv_unit] at h
      exact (congrArg (fun f ↦ f.app (Opposite.op V) (b ⊗ₜ a)) h).trans
        (tensorProductSheafIso_hom_tmul I eff V b a)
  rw [hb, ← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app] at eq
  refine ⟨b, ?_⟩
  unfold fn
  rw [← sheafι_app_sectionsMul, ← eq]
  exact (I * I).sheafι_app_sectionMk z hz

abbrev res (i : U ≤ V) := X.presheaf.map (homOfLE i).op

theorem res_res (i : U ≤ V) (j : W ≤ U) (x : Γ(X, V)) :
    res j (res i x) = res (j.trans i) x := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem swap_res {a : Γ(X, U)} {b : Γ(X, W)}
    (eq : res inf_le_left a = res (inf_le_right : U ⊓ W ≤ W) b) :
    res inf_le_left b = res (inf_le_right : W ⊓ U ≤ U) a := by
  have h := congrArg (res (inf_comm W U).le) eq.symm
  rwa [res_res, res_res] at h

theorem glue_pair (i : U ≤ V) (j : W ≤ V) (cover : V ≤ U ⊔ W)
    (a : Γ(X, U)) (b : Γ(X, W)) (eq : res inf_le_left a = res (inf_le_right : U ⊓ W ≤ W) b) :
    ∃ c : Γ(X, V), res i c = a ∧ res j c = b := by
  let D : Bool → X.Opens := fun x ↦ cond x W U
  let s : ∀ x, Γ(X, D x) := fun x ↦ by
    cases x
    · exact a
    · exact b
  have le : ∀ x, D x ≤ V := by
    rintro (_ | _)
    · exact i
    · exact j
  have cv : V ≤ iSup D := cover.trans (sup_le (le_iSup D false) (le_iSup D true))
  obtain ⟨c, hc, -⟩ := X.sheaf.existsUnique_gluing' D V (fun x ↦ homOfLE (le x)) cv s
    (by
      rintro (_ | _) (_ | _)
      · rfl
      · exact eq
      · exact swap_res eq
      · rfl)
  exact ⟨c, hc false, hc true⟩

theorem glue_ideal (i : U ≤ V) (j : W ≤ V) (cover : V ≤ U ⊔ W)
    (a : Γ(X, U)) (b : Γ(X, W)) (ha : a ∈ I.sections U) (hb : b ∈ I.sections W)
    (eq : res inf_le_left a = res (inf_le_right : U ⊓ W ≤ W) b) :
    ∃ c ∈ I.sections V, res i c = a ∧ res j c = b := by
  obtain ⟨c, hc, hd⟩ := glue_pair i j cover a b eq
  refine ⟨c, I.mem_sections_of_forall_exists ?_, hc, hd⟩
  intro x hx
  rcases cover hx with h | h
  · exact ⟨U, homOfLE i, h, hc.symm ▸ ha⟩
  · exact ⟨W, homOfLE j, h, hd.symm ▸ hb⟩

theorem fn_map (i : U ≤ V) (a : Γ(I.sheaf, V)) :
    fn I (I.sheaf.presheaf.map (homOfLE i).op a) = res i (fn I a) :=
  I.sheafι_app_map _ a

theorem fn_smul (r : Γ(X, V)) (a : Γ(I.sheaf, V)) : fn I (r • a) = r * fn I a :=
  (Hom.app_smul I.sheafι r a).trans (unit_smul_eq_mul X V r (I.sheafι.app V a))

theorem cancel_fn [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.sheaf]
    (a : Γ(I.sheaf, V)) (gen : V ≤ I.sheaf.nonvanishingLocus a) {r t : Γ(X, V)}
    (eq : r * fn I a = t * fn I a) : r = t := by
  apply injective_smul_of_le_nonvanishingLocus gen
  apply I.sheafι_app_injective
  exact (fn_smul I r a).trans (eq.trans (fn_smul I t a).symm)

end Surfaces.Red.LinearSystem
