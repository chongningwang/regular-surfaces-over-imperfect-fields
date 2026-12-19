/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BoundedDerivation

/-! # Detecting non-powers among the constants

Full roots ensure that constants outside the p-th powers also lie
outside the original function field. Exactness of the constants on
the original surface is essential to this implication.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k F : Type u} [Field k] [Field F] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] {p : ℕ}

theorem pull_constant [IsIntegral X] [IsIntegral Y] [Y.Over (Spec (.of F))]
    (f : Y ⟶ X) [IsDominant f] (v : Spec (.of F) ⟶ Spec (.of k))
    (comm : f ≫ (X ↘ Spec (.of k)) = (Y ↘ Spec (.of F)) ≫ v) (a : k) :
    f.functionFieldMap.hom (algebraMap k X.functionField a) =
      algebraMap F Y.functionField ((Spec.preimage v).hom a) := by
  have eq : CommRingCat.ofHom (algebraMap k X.functionField) ≫ f.functionFieldMap =
      Spec.preimage v ≫ CommRingCat.ofHom (algebraMap F Y.functionField) := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, Spec.map_preimage,
      ← Scheme.fromSpecStalk_genericPoint_comp_over, ← Scheme.fromSpecStalk_genericPoint_comp_over,
      ← Category.assoc, f.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc, comm,
      Category.assoc]
  exact congrArg (fun g ↦ g.hom a) eq

theorem FullRoots.outside {b : HeightCover k X p} (roots : FullRoots b)
    (h : RegularSurface k X) (hp : 0 < p) {a : b.F} (ne : ∀ t, a ≠ t ^ p) :
    let _ := h.integral
    algebraMap b.F b.Y.functionField a ∉ Set.range b.f.functionFieldMap.hom := by
  intro _ mem
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := exact_constants h.constants
  obtain ⟨x, hx⟩ := mem
  let _ := b.f.functionFieldMap.hom.toAlgebra
  have reg (i : CodimensionOnePoint X) : x ∈ Canonical.localRing i := by
    obtain ⟨y, e⟩ := b.f.surjective (i : X)
    change x ∈ ringAt (i : X)
    rw [← e]
    apply (preimage_stalk b.f rfl hp b.height y x).mp
    exact hx.symm ▸ constant_mem y a
  have alg := (Canonical.constant_criterion (k := k) (K := k) x).mpr reg
  obtain ⟨c, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (mem_algebraicClosure_iff'.mp alg)
  rw [pull_constant b.f b.v b.comm] at hx
  obtain ⟨t, ht⟩ := roots c
  exact ne t (((algebraMap b.F b.Y.functionField).injective hx).symm.trans ht.symm)

theorem ResolvedChange.detect [Fact p.Prime] [CharP k p]
    {h : RegularSurface k X} {ω : InvertibleSheaf X} (m : ResolvedChange h p ω)
    (roots : FullRoots m.b) {a : m.b.F} (ne : ∀ t, a ≠ t ^ p) :
    let _ := m.A.regular.integral
    let _ := m.A.regular.proper
    let _ := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
    ∃ δ : Derivation ℤ m.A.Y.functionField m.A.Y.functionField,
      δ (algebraMap m.b.F m.A.Y.functionField a) ≠ 0 ∧ BoundedAt m.A.σ m.delta δ :=
  m.bound_derivation _ (roots.outside h (Fact.out : p.Prime).pos ne)

end Surfaces.Eff
