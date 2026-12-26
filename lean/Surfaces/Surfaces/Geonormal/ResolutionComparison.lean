/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ResolutionFinite
public import Surfaces.Eff.ProjectiveExtension
import all Surfaces.Eff.BlowupComparison
import all Surfaces.Geonormal.ResolutionFinite

/-! # Comparing first cohomology on two local resolutions -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open TauCeti.IsLocalRing Surfaces.Eff

namespace Surfaces.Geonormal.Taylor.ReferenceResolution

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]

/-- The puncture witnesses birationality of a resolution of a local surface. -/
theorem modification (M : ReferenceResolution R) (dim : ringKrullDim R = 2) :
    IsModification M.p := by
  have := M.integral
  have := M.proper
  have := M.punctured
  let U := puncturedSpectrum R
  obtain ⟨x⟩ : Nonempty U := (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  exact ⟨⟨U, U.isOpen.dense ⟨x.val, x.property⟩,
    (M.p ⁻¹ᵁ U).isOpen.dense ⟨_, (inv (M.p ∣_ U) x).property⟩, M.punctured⟩⟩

variable [IsNoetherianRing R]

/-- A point blowup tower over the resolution dominates any modification of the local base. -/
theorem dominate (M : ReferenceResolution R) (dim : ringKrullDim R = 2)
    {X : Scheme.{u}} [IsIntegral X] (π : X ⟶ Spec (.of R)) [IsModification π] :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (r : Z ⟶ M.W) (h : Z ⟶ X),
      BlowupTower r ∧ IsModification h ∧ h ≫ π = r ≫ M.p := by
  have := M.integral
  have := M.regular
  have := M.modification dim
  have := M.punctured
  have := isNoetherian_of_finiteType M.p
  have nonempty : Nonempty (puncturedSpectrum R) :=
    (nonempty_puncturedSpectrum_iff R).mpr (by rw [dim]; norm_num)
  obtain ⟨s, hs, sec⟩ := punctured_section M.p
  have d := dim_of_open_section _ _ s sec dim
  obtain ⟨Y, _, p, _, _, _, eq⟩ := exists_projectiveModification π
  obtain ⟨n, i, _, hi⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi (X := Y) (R := R)
  have over : i ≫ ambient R n ↘ Spec (.of R) = p ≫ π := HomIsOver.comp_over.trans eq
  let b := p ≫ π
  have : IsModification b := inferInstanceAs (IsModification (p ≫ π))
  obtain ⟨U, dense, _, iso⟩ := IsModification.exists_isIso_morphismRestrict (f := b)
  have : Nonempty U := dense.nonempty.to_subtype
  let t := U.fromSpecStalkOfMem _ (Scheme.genericPoint_mem U) ≫ inv (b ∣_ U) ≫ (b ⁻¹ᵁ U).ι
  have gen : (t ≫ i) ≫ ambient R n ↘ Spec (.of R) =
      (Spec (.of R)).fromSpecStalk (genericPoint _) := by
    rw [Category.assoc, over]
    change (_ ≫ _ ≫ _) ≫ b = _
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι]
  obtain ⟨I, lifts⟩ := projective_coordinate_ideal n (t ≫ i) gen
  obtain ⟨Z, int, _, r, tower, pr⟩ :=
    QuadraticTransform.regular_principalize (I.comap M.p) d.le
  have := tower.modification
  let q := r ≫ M.p
  have : IsModification q := inferInstanceAs (IsModification (r ≫ M.p))
  have principal : ∀ z, ((I.comap q).stalkIdeal z).IsPrincipal := by
    rw [show q = r ≫ M.p from rfl, Scheme.IdealSheafData.comap_comp]
    exact pr
  have := Scheme.IsSeparated.of_isSeparated (ambient R n ↘ Spec (.of R))
  obtain ⟨g, hg, eg⟩ := extend_from_stalks q (ambient R n ↘ Spec (.of R))
    (Spec.map q.functionFieldMap ≫ t ≫ i)
    (by rw [Category.assoc, gen, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk])
    (lifts q principal)
  let j := Z.fromSpecStalk (genericPoint Z)
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have ker : i.ker ≤ g.ker := by
    rw [← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant j g, eg, ← Category.assoc]
    exact Scheme.Hom.le_ker_comp _ _
  let h := IsClosedImmersion.lift i g ker ≫ p
  have fac : h ≫ π = q := by
    rw [show h = _ ≫ p from rfl, Category.assoc, ← over, ← Category.assoc,
      IsClosedImmersion.lift_fac, hg]
  have : IsModification (h ≫ π) := fac.symm ▸ (inferInstance : IsModification q)
  exact ⟨Z, int, r, h, tower, modification_of_triangle h π, fac⟩


variable (K : Type u) [Field K] [Algebra K R]

/-- Compare ranks before passing to natural numbers, so no finiteness hypothesis
on the residue extension is needed. -/
theorem h1Rank_le (M N : ReferenceResolution R) (dim : ringKrullDim R = 2) :
    let _ : M.W.Over (Spec (.of K)) := ⟨M.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
    let _ : N.W.Over (Spec (.of K)) := ⟨N.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K R))⟩
    Module.rank K (Cohomology (unit M.W) 1) ≤ Module.rank K (Cohomology (unit N.W) 1) := by
  intro m n
  have := M.integral
  have := M.regular
  have := M.modification dim
  have := N.proper
  have := isNoetherian_of_finiteType N.p
  obtain ⟨Z, int, r, h, tower, modif, fac⟩ := N.dominate dim M.p
  let _ : Z.Over (Spec (.of K)) := ⟨r ≫ N.W ↘ Spec (.of K)⟩
  have : h.IsOver (Spec (.of K)) := by
    constructor
    change h ≫ M.p ≫ _ = r ≫ N.p ≫ _
    rw [← Category.assoc, fac, Category.assoc]
  have := Modification.contraction h
  obtain ⟨e⟩ := tower.h1Equiv K
  let a := cohomologyBaseLinearEquivOfIso K (contractionUnitIso h) 1
  let b := ProperExcision.edgeLinear K h (unit Z) 1
  exact LinearMap.rank_le_of_injective (e.symm.toLinearMap.comp (b.comp a.toLinearMap))
    (e.symm.injective.comp ((ProperExcision.edge_one h _).comp a.injective))

/-- The first cohomology dimension of a local resolution is independent of the resolution. -/
theorem h1Dim_eq (M N : ReferenceResolution R) (dim : ringKrullDim R = 2) :
    M.h1Dim K = N.h1Dim K :=
  congrArg Cardinal.toNat (le_antisymm (M.h1Rank_le K N dim) (N.h1Rank_le K M dim))

end Surfaces.Geonormal.Taylor.ReferenceResolution
