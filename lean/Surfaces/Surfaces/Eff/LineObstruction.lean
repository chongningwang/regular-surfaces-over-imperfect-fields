/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FramePotential
public import Surfaces.Eff.BlowdownDetection
public import Surfaces.Eff.FlasqueQuotient

/-! # Detecting the positive twist on any trivializing cover -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Scheme.Modules MonoidalCategory TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {X : Scheme.{u}} {L : InvertibleSheaf X} {ι : Type u} {D : ι → X.Opens}

theorem LocalFrames.trivial (F : LocalFrames D L) (k : Type u) [Field k]
    [X.Over (Spec (.of k))] (one : LineBundleClass.mk L = 1) :
    ∃ b, F.Potential k b := by
  obtain ⟨e⟩ := mk_eq_one_iff.mp one
  let a (i : ι) := ((F.gen i).unit_image e).unit
  have ha (i : ι) : (a i).val = e.hom.app _ (F.s i) := rfl
  refine ⟨fun i ↦ dlog k (a i), fun i j ↦ ?_⟩
  let u := homOfLE (inf_le_left : D i ⊓ D j ≤ D i)
  let v := homOfLE (inf_le_right : D i ⊓ D j ≤ D j)
  have eq : Units.map (X.presheaf.map v.op).hom.toMonoidHom (a j) =
      F.unit i j * Units.map (X.presheaf.map u.op).hom.toMonoidHom (a i) := by
    apply Units.ext
    change X.presheaf.map v.op (a j).val = (F.unit i j).val * X.presheaf.map u.op (a i).val
    rw [ha, ha]
    change (𝟙_ X.Modules).presheaf.map v.op (e.hom.app _ _) =
      (F.unit i j).val • (𝟙_ X.Modules).presheaf.map u.op (e.hom.app _ _)
    rw [res_app, res_app, ← Hom.app_smul, F.act]
  rw [dlog_res, dlog_res, eq, dlog_mul, add_sub_cancel_right]

namespace LineCharts

open projectiveLine

variable {K : Type u} [Field K]

abbrev twist (K : Type u) [Field K] := Proj.twistingSheaf
  (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1

abbrev basisSection (K : Type u) [Field K] (i : Fin 2) :=
  Proj.twistingSheaf.chartGenerator 1 (coord K i) (coord_mem K i) (chart K i) le_rfl

variable {P : InvertibleSheaf (projectiveLine K)} (e : twist K ≅ P.obj)

theorem basis_gen (i : Fin 2) :
    Generates P (e.hom.app (chart K i) (basisSection K i)) := by
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (projectiveLine K) (twist K) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).prop_of_iso e.symm P.property
  unfold Generates
  rw [nonvanishingLocus_hom_app]
  apply (le_nonvanishingLocus_iff _ (𝟙 _)).mpr
  intro V j
  unfold twist basisSection
  erw [Proj.twistingSheaf.res_chartGenerator]
  convert (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (coord K i)
    (coord_mem K i) V j.le).bijective using 1
  funext r
  exact (Proj.twistingSheaf.chartSectionsLinearEquiv_apply _ _ _ _ _ _).symm

theorem basis_change :
    ((basis_gen e 0).restrict (homOfLE (inf_le_left : both K ≤ chart K 0))).change K
      ((basis_gen e 1).restrict (homOfLE inf_le_right)) = dlog K (ratio K) := by
  apply Generates.change_eq
  rw [res_app, res_app, ← Hom.app_smul]
  unfold basisSection twist at *
  erw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
  exact congrArg (e.hom.app (both K)) (transition K).symm

theorem obstruction {U : ι → (projectiveLine K).Opens} (F : LocalFrames U P)
    (cover : iSup U = ⊤) (one : IsTwistOne (LineBundleClass.mk P)) :
    ¬ ∃ b, F.Potential K b := by
  rintro ⟨b, p⟩
  obtain ⟨Q, eq, ⟨a⟩⟩ := one
  obtain ⟨j⟩ := mk_eq_mk_iff.mp eq
  let d := a.symm ≪≫ j.symm
  obtain ⟨x, hx⟩ := p.extend cover (basis_gen d 0)
  obtain ⟨y, hy⟩ := p.extend cover (basis_gen d 1)
  have eq := LocalFrames.Compatible.compare cover hx hy
    (show both K ≤ chart K 0 from inf_le_left) inf_le_right
  rw [basis_change] at eq
  let M := (projectiveLine K).relativeDifferentials K
  have mem : dlog K (ratio K) ∈
      LinearMap.range (mayerVietorisSectionsDifferenceLinear M (chart K 0) (chart K 1)) := by
    refine ⟨(-x, -y), ?_⟩
    erw [mayerVietorisSectionsDifferenceLinear_apply, mayerVietorisSectionsDifference_apply,
      map_neg, map_neg, neg_sub_neg]
    exact eq
  rw [← ker_mayerVietorisBoundaryLinear _ _ _ (basicOpen_coord_sup_eq_top K),
    LinearMap.mem_ker] at mem
  have bad := trace_dlog_ratio K
  rw [mem, map_zero] at bad
  exact zero_ne_one bad

end LineCharts
end Surfaces.Eff
