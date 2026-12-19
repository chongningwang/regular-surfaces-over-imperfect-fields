/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DivisorFrame

/-! # Transition functions for the conormal line

Two equations of the divisor differ by a unit. Its residue is
the transition function of the pulled-back ideal at the generic point.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.IdealSheafData Scheme.Modules Retraction

variable {S : Scheme.{u}} {I : S.IdealSheafData} {eff : I.IsEffectiveCartier}
  [IsIntegral I.subscheme]

namespace DivisorFrame

noncomputable section

variable (a b : DivisorFrame eff)

abbrev chart : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ a.U

instance nonempty : Nonempty a.chart := ⟨⟨_, a.mem⟩⟩

abbrev pulled : InvertibleSheaf I.subscheme :=
  (InvertibleSheaf.pullback I.subschemeι).obj eff.toInvertibleSheaf

abbrev frame : Γ((pulled (eff := eff)).obj, a.chart) :=
  I.subschemeι.pullbackSections eff.toInvertibleSheaf.obj a.U a.s

theorem generates : Generates (pulled (eff := eff)) a.frame := a.gen.pull a.affine _

instance intersection : Nonempty (a.chart ⊓ b.chart : I.subscheme.Opens) :=
  ⟨⟨_, a.mem, b.mem⟩⟩

theorem transition (r : Γ(I.subscheme, a.chart ⊓ b.chart))
    (eq : r • (pulled (eff := eff)).obj.presheaf.map
      (homOfLE (inf_le_left : a.chart ⊓ b.chart ≤ a.chart)).op a.frame =
      (pulled (eff := eff)).obj.presheaf.map
      (homOfLE (inf_le_right : a.chart ⊓ b.chart ≤ b.chart)).op b.frame) :
    ∃ u : ring I.subschemeι, u * a.parameter = b.parameter ∧
      residue I.subschemeι u = I.subscheme.germToFunctionField (a.chart ⊓ b.chart) r := by
  let M := eff.toInvertibleSheaf.obj
  let i := I.subschemeι
  let T := I.subscheme
  let W := a.U ⊓ b.U
  let l : W ⟶ a.U := homOfLE inf_le_left
  let j : W ⟶ b.U := homOfLE inf_le_right
  let η := genericPoint T
  have hW : i η ∈ W := ⟨a.mem, b.mem⟩
  obtain ⟨v, hv, -⟩ := (a.gen.restrict l).coeff (M.presheaf.map j.op b.s)
  refine ⟨S.presheaf.germ W _ hW v, ?_, ?_⟩
  · have ev : v * S.presheaf.map l.op a.equation = S.presheaf.map j.op b.equation := by
      let p := idealInclusion eff
      have nat {U : S.Opens} (k : W ⟶ U) (s : Γ(M, U)) :
          p.app W (M.presheaf.map k.op s) = S.presheaf.map k.op (p.app U s) :=
        PresheafOfModules.naturality_apply p.val k.op s
      exact (congrArg (v * ·) (nat l a.s).symm).trans
        ((Hom.app_smul p v _).symm.trans ((congrArg (p.app W) hv).trans (nat j b.s)))
    have e := congrArg (S.presheaf.germ W _ hW) ev
    rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at e
    exact e
  have rv : i.app W v = r := by
    let P := (Scheme.Modules.pullback i).obj M
    let f := (TopologicalSpace.Opens.map i.base).map l
    let g := (TopologicalSpace.Opens.map i.base).map j
    apply injective_smul_of_le_nonvanishingLocus
      (show Generates (pulled (eff := eff)) (P.presheaf.map f.op a.frame) from
        a.generates.restrict f)
    refine Eq.trans ?_ eq.symm
    change i.app W v • P.presheaf.map f.op (i.pullbackSections M a.U a.s) =
      P.presheaf.map g.op (i.pullbackSections M b.U b.s)
    rw [Scheme.Hom.pullbackSections_restrict, Scheme.Hom.pullbackSections_restrict]
    exact (map_smulₛₗ _ v _).symm.trans (congrArg (i.pullbackSections M W) hv)
  exact (ConcreteCategory.congr_hom (i.germ_stalkMap W η hW) v).trans
    (congrArg (T.presheaf.germ (i ⁻¹ᵁ W) η hW) rv)

end

end DivisorFrame

end Surfaces.Eff
