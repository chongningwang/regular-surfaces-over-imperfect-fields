/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.WeilCoherence
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre

/-! # Injectivity of a nonzero map between divisorial sheaves across a modification -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Red.Canonical Surfaces.Red.Modification

namespace Surfaces.Eff.WeilCoherence

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
  [dx : ∀ t : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (t : X))]
  [∀ t : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (t : Y))]
  {D : SchemeWeilDivisor Y} {R : SchemeWeilDivisor X} (f : X ⟶ Y) [IsModification f]

/-- A section with nonzero generic value generates rationally. If it maps
to zero, every other section maps to zero on a dense open, hence everywhere. -/
theorem mono_of_nonzero (φ : (pushforward f).obj R.sheaf ⟶ D.sheaf) (ne : φ ≠ 0) :
    Mono φ := by
  let M := (pushforward f).obj R.sheaf
  apply Preadditive.mono_of_cancel_zero
  intro P b eq
  apply ext_nonempty
  intro U _ t
  let s : Γ(M, U) := b.app U t
  have zero : φ.app U s = 0 := by
    change (b ≫ φ).app U t = _
    rw [eq]
    rfl
  let z := value R.sheafι (f ⁻¹ᵁ U) s
  by_cases hz : z = 0
  · apply injective_value R (f ⁻¹ᵁ U)
    exact hz.trans (map_zero _).symm
  exfalso
  apply ne
  apply ext_nonempty
  intro V _ a
  obtain ⟨q, hq⟩ := (bijective f).surjective (value R.sheafι (f ⁻¹ᵁ V) a / z)
  obtain ⟨T, ht, c, hc⟩ := Y.presheaf.exists_germ_eq q
  let W := U ⊓ V ⊓ T
  have : Nonempty W :=
    ⟨⟨genericPoint Y, ⟨Scheme.genericPoint_mem U, Scheme.genericPoint_mem V⟩, ht⟩⟩
  let i := homOfLE (show W ≤ U from inf_le_left.trans inf_le_left)
  let j := homOfLE (show W ≤ V from inf_le_left.trans inf_le_right)
  let l := homOfLE (show W ≤ T from inf_le_right)
  let r := Y.presheaf.map l.op c
  have hr : Y.germToFunctionField W r = q :=
    (Y.presheaf.germ_res_apply l _ (Scheme.genericPoint_mem W) c).trans hc
  have rel : M.presheaf.map j.op a = r • M.presheaf.map i.op s := by
    apply injective_value R (f ⁻¹ᵁ W)
    have eqr := ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap W).symm r
    simp only [ConcreteCategory.comp_apply] at eqr
    rw [pushforward_obj_smul, value_smul, eqr, hr, hq]
    have e (B : Y.Opens) [Nonempty B] (k : W ⟶ B) (x : Γ(M, B)) :
        value R.sheafι (f ⁻¹ᵁ W) (M.presheaf.map k.op x) = value R.sheafι (f ⁻¹ᵁ B) x :=
      value_res _ (homOfLE (f.preimage_mono (leOfHom k))) _
    rw [e V j, e U i, div_mul_cancel₀ _ hz]
  change φ.app V a = 0
  apply injective_value D V
  rw [map_zero, ← value_res D.sheafι j, ← natural, rel, Hom.app_smul, natural,
    zero, map_zero, smul_zero, map_zero]

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X] dx in
/-- A surjection on the isomorphism locus of the modification is nonzero. -/
theorem nonzero_of_epi {M : Y.Modules} (φ : M ⟶ D.sheaf)
    (epi : Epi ((restrictFunctor f.isoLocus.ι).map φ)) : φ ≠ 0 := by
  intro eq
  let F := restrictFunctor f.isoLocus.ι
  have id : 𝟙 (F.obj D.sheaf) = 0 := by
    rw [← cancel_epi (F.map φ), Category.comp_id, comp_zero, eq, Functor.map_zero]
  let u := (restrictAdjunction f.isoLocus.ι).unit.app D.sheaf
  have zero : u = 0 := by
    have w := congrArg (pushforward f.isoLocus.ι).map id
    rw [CategoryTheory.Functor.map_id, Functor.map_zero] at w
    exact (Category.comp_id u).symm.trans ((congrArg (u ≫ ·) w).trans comp_zero)
  obtain ⟨y, hy⟩ := (IsModification.dense_isoLocus f).nonempty
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, le⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    hy f.isoLocus.isOpen
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  obtain ⟨s, hs⟩ := nonzero D hu
  have := isIso_restrictAdjunction_unit_app_app f.isoLocus.ι D.sheaf (V := U)
    (by simpa using le)
  have zs : s = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (u.app U)).injective
    rw [zero]
    rfl
  exact hs (zs ▸ map_zero _)

end Surfaces.Eff.WeilCoherence
