import Surfaces.Eff.ModuleCohomology
import Surfaces.Eff.DualizingAt
import SurfaceLib.Canonical.TopDuality

/-! # Transporting top-degree duality along the natural comparison -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

noncomputable section

open Scheme.Modules CategoryTheory.Abelian MonoidalCategory

namespace ModuleComparison

variable {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
  {M N : X.Modules} {n : ℕ}

abbrev Legacy (k : Type) [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
    (M : X.Modules) (n : ℕ) :=
  SurfaceLib.Canonical.Cohomology k (X ↘ Spec (.of k)) M n

theorem scalar (a : k) (x : Legacy k M n) :
    a • x = SurfaceLib.Canonical.cohomologyMap k (X ↘ Spec (.of k))
      (M.globalSectionsSmul (baseRingToGlobalSections k X a)) n x := by
  let _ := Red61.schemeModulesBaseLinear k (X ↘ Spec (.of k))
  let y : Ext.{0} (𝟙_ X.Modules) M n := x
  have eq : M.globalSectionsSmul (baseRingToGlobalSections k X a) = a • 𝟙 M :=
    (Category.id_comp (Red61.fieldModuleScalar k (X ↘ Spec (.of k)) M a)).symm
  change a • y = y.comp (Ext.mk₀ (M.globalSectionsSmul (baseRingToGlobalSections k X a)))
    (add_zero n)
  rw [eq, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

/-- Forgetting the module structure on extensions respects the given field action. -/
def legacyEquiv (k : Type) [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
    (M : X.Modules) (n : ℕ) : Legacy k M n ≃ₗ[k] Cohomology M n :=
  LinearEquiv.ofBijective
    ({ toFun := fun x ↦ compare M n x
       map_add' := fun x y ↦ map_add (compare M n) x y
       map_smul' := by
         intro a x
         rw [RingHom.id_apply, base_smul_cohomology, cohomology_smul, scalar,
           cohomologyFunctor_map]
         exact (comparison_map _ n x).symm } : Legacy k M n →ₗ[k] Cohomology M n)
    (comparison_bijective M n)

theorem legacy_natural (f : M ⟶ N) (x : Legacy k M n) :
    legacyEquiv k N n (SurfaceLib.Canonical.cohomologyMap k (X ↘ Spec (.of k)) f n x) =
      cohomologyMapBaseLinear k X f n (legacyEquiv k M n x) := by
  rw [coe_cohomologyMapBaseLinear]
  exact (comparison_map f n x).symm

end ModuleComparison

open ModuleComparison

/-- The trace from normalized adjunction is a Serre trace in the new convention. -/
theorem legacy_dual {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
    {M : X.Modules} {n : ℕ}
    (d : SurfaceLib.Canonical.TopDuality k (X ↘ Spec (.of k)) n M) :
    DualizingAt k X n M := by
  let E (N : X.Modules) := legacyEquiv k N n
  let tr := d.trace.comp (E M).symm.toLinearMap
  refine ⟨tr, fun N h ↦ ?_⟩
  have bij := (E N).symm.dualMap.bijective.comp (d.perfect N h)
  refine (show (E N).symm.dualMap ∘
      SurfaceLib.Canonical.tracePairing k (X ↘ Spec (.of k)) n d.trace N =
      fun f ↦ tr.comp (cohomologyMapBaseLinear k X f n) from ?_) ▸ bij
  funext f
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (E N).surjective x
  change d.trace (SurfaceLib.Canonical.cohomologyMap k _ f n ((E N).symm (E N z))) =
    d.trace ((E M).symm (cohomologyMapBaseLinear k X f n (E N z)))
  rw [LinearEquiv.symm_apply_apply, ← legacy_natural, LinearEquiv.symm_apply_apply]

end

end Surfaces.Eff
