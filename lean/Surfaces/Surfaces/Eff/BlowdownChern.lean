/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowdownDetection
public import Surfaces.Eff.ProductVanishing
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Differentials
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent

/-! # Finite differential cohomology and the scalars of exceptional lines -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}} [X.Over (Spec (.of k))]

abbrev HodgeOne (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :=
  Cohomology (X.relativeDifferentials k) 1

theorem hodgeOne_finite (A : Model k) : FiniteDimensional k (HodgeOne k A.X) := by
  have := A.regular.proper
  exact HasAmpleLine.finite (k := k) A.regular.ample _ _

private theorem recover_map {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) :
    Y.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) = f := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    ← SpecMap_ΓSpecIso_hom, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.comp_id]

theorem line_scalars (f : projectiveLine K ⟶ X) :
    ∃ _ : Algebra k K, CommSq f (projectiveLine K ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.algebraMap k K) := by
  let g := f ≫ X ↘ Spec (.of k)
  let a := (Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop
  let b := (Scheme.ΓSpecIso (.of K)).inv ≫ (projectiveLine K ↘ Spec (.of K)).appTop
  let e := RingEquiv.ofBijective (baseRingToGlobalSections K (projectiveLine K))
    (projectiveLine.bijective_baseRingToGlobalSections K)
  let q := e.symm.toRingHom.comp a.hom
  have eq : CommRingCat.ofHom q ≫ b = a := by
    apply CommRingCat.hom_ext
    ext x
    change (projectiveLine K ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (q x)) = _
    rw [← baseRingToGlobalSections_apply]
    exact e.apply_symm_apply (a.hom x)
  refine ⟨q.toAlgebra, ⟨?_⟩⟩
  change g = _ ≫ Spec.map (CommRingCat.ofHom q)
  exact (recover_map g).symm.trans (by
    change _ ≫ Spec.map a = _
    rw [← eq, Spec.map_comp, ← Category.assoc, show _ ≫ Spec.map b = _ from
      recover_map (projectiveLine K ↘ Spec (.of K))])

end Surfaces.Eff
