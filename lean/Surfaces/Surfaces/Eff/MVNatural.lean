/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MVClasses

/-! # Boundary formulas for morphisms of coefficients -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

namespace Surfaces.Eff.ProductTrace

universe u


variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {M N : X.Modules}

theorem PairCover.first_map (C : PairCover X) (f : M ⟶ N) (s : Γ(M, C.both)) :
    cohomologyMapBaseLinear k X f 1 (C.first M s) = C.first N (f.app C.both s) := by
  let z := (cohomologyOnZeroEquiv M C.both).symm s
  have eq : cohomologyOnMap f 0 C.both z =
      (cohomologyOnZeroEquiv N C.both).symm (f.app C.both s) := by
    apply (cohomologyOnZeroEquiv N _).injective
    unfold z
    rw [cohomologyOnZeroEquiv_naturality, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  change cohomologyMapBaseLinear k X f 1 ((cohomologyOnTopIso M 1).hom
    (cohomologyOnRes M 1 C.cover.ge (mayerVietorisδ M C.U C.V 0 1 rfl z))) = _
  rw [cohomologyMapBaseLinear_apply, ← cohomologyOnTopIso_hom_cohomologyOnMap,
    cohomologyOnMap_cohomologyOnRes, cohomologyOnMap_mayerVietorisδ, eq]
  rfl

theorem boundary_map {Z : Scheme.{u}} [Z.Over (Spec (.of k))] (T : DoubleCover Z)
    {M N : Z.Modules} (f : M ⟶ N) (s : Γ(M, T.overlap)) :
    cohomologyMapBaseLinear k Z f 2 (T.boundary M s) = T.boundary N (f.app _ s) := by
  rw [cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply, DoubleCover.boundary,
    DoubleCover.connect_map, DoubleCover.boundary]
  apply congrArg
  apply (cohomologyOnZeroEquiv N _).injective
  rw [cohomologyOnZeroEquiv_naturality, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Surfaces.Eff.ProductTrace
