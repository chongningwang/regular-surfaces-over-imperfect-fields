/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.UniformNegative
public import Surfaces.Eff.LerayBound

/-! # A global bound on the twisted first higher direct image -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y W : Scheme.{u}}

/-- One fixed twist on the cover works for every normal modification.
The bound is the dimension of a single second cohomology group on the cover. -/
theorem HeightCover.twisted_bound [X.Over (Spec (.of k))]
    {p : ℕ} [Fact p.Prime] [CharP k p] (b : HeightCover k X p) (r : RegularSurface k X) :
    ∃ L : InvertibleSheaf b.Y, ∀ {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
      (π : Z ⟶ b.Y) [IsModification π],
      let M := (π.higherDirectImage 1).obj ((pullback π).obj L.obj)
      FiniteDimensional b.F Γ(M, ⊤) ∧
        Module.finrank b.F Γ(M, ⊤) ≤ Module.finrank b.F (Cohomology L.obj 2) := by
  obtain ⟨A, _, n, van⟩ := b.uniform_vanishing r
  obtain ⟨L, rep⟩ := LineBundleClass.mk_surjective (A ^ n)⁻¹
  have amp : HasAmpleLine b.Y := b.ample r
  have := amp.finite (k := b.F) L.obj 2
  refine ⟨L, ?_⟩
  intro Z _ _ π _ M
  have := Modification.contraction π
  have := contraction_unit π L
  let e := asIso ((pullbackPushforwardAdjunction π).unit.app L.obj)
  have zero := van n le_rfl π ((InvertibleSheaf.pullback π).obj L)
    (by rw [← LineBundleClass.pullback_mk, rep])
  rw [InvertibleSheaf.pullback_obj_obj] at zero
  obtain ⟨l, hl⟩ := ProperExcision.leray_injection (k := b.F) π _ zero
  let a := (cohomologyZeroBaseLinearEquiv b.F b.Y M).symm
  let c := cohomologyBaseLinearEquivOfIso b.F e.symm 2
  let g : Γ(M, ⊤) →ₗ[b.F] Cohomology L.obj 2 := c.toLinearMap.comp (l.comp a.toLinearMap)
  have inj : Function.Injective g := c.injective.comp (hl.comp a.injective)
  exact ⟨Module.Finite.of_injective g inj, LinearMap.finrank_le_finrank_of_injective inj⟩

end Surfaces.Eff
