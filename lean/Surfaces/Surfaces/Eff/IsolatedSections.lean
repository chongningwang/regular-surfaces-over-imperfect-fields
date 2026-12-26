/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SerreCover
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections

/-! # Sections supported on isolated closed points -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}

theorem zero_sections_below (z : Limits.IsZero (M.restrict U.ι)) {V : X.Opens} (le : V ≤ U) :
    Subsingleton Γ(M, V) := by
  let g := (restrictAdjunction U.ι).unit.app M
  have : IsIso (g.app V) := isIso_restrictAdjunction_unit_app_app U.ι M
    (by rw [Scheme.Opens.opensRange_ι]; exact le)
  have h : Limits.IsZero ((pushforward U.ι).obj (M.restrict U.ι)) :=
    (pushforward U.ι).map_isZero z
  have e : g = 0 := h.eq_of_tgt _ _
  refine ⟨fun x y ↦ (ConcreteCategory.bijective_of_isIso (g.app V)).injective ?_⟩
  rw [e, Hom.zero_app]
  rfl

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

theorem section_equiv (e : M.restrict U.ι ≅ N.restrict U.ι) :
    letI := sectionsBaseModule k M U
    letI := sectionsBaseModule k N U
    Nonempty (Γ(M, U) ≃ₗ[k] Γ(N, U)) := by
  let g := (restrictAdjunction U.ι).unit.app M ≫ (pushforward U.ι).map e.hom
  let h := (restrictAdjunction U.ι).unit.app N
  have le : U ≤ U.ι.opensRange := by rw [Scheme.Opens.opensRange_ι]
  have : IsIso (g.app U) := by
    have := isIso_restrictAdjunction_unit_app_app U.ι M le
    unfold g
    rw [Hom.comp_app]
    infer_instance
  have : IsIso (h.app U) := isIso_restrictAdjunction_unit_app_app U.ι N le
  let F := sectionsBasePresheafFunctor (X := X) k
  have bij {A B : X.Modules} (a : A ⟶ B) [IsIso (a.app U)] :
      Function.Bijective ((F.map a).app (.op U)).hom := by
    exact ConcreteCategory.bijective_of_isIso (a.app U)
  exact ⟨(LinearEquiv.ofBijective _ (bij g)).trans (LinearEquiv.ofBijective _ (bij h)).symm⟩

theorem isolated_sections (M : X.Modules) {ι : Type u} (V : ι → X.Opens)
    (cov : ⊤ ≤ iSup V) (overlap : ∀ i j, i ≠ j → Subsingleton Γ(M, V i ⊓ V j)) :
    letI := fun i ↦ sectionsBaseModule k M (V i)
    Nonempty (Γ(M, ⊤) ≃ₗ[k] ∀ i, Γ(M, V i)) := by
  let : Algebra k Γ(X, ⊤) := ((X.baseRingToStructurePresheaf k).app (.op ⊤)).hom.toAlgebra
  have : IsScalarTower k Γ(X, ⊤) Γ(M, ⊤) := .of_algebraMap_smul fun r x ↦
    (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul k X M r x).symm
  let g := sectionsRestrictPiBaseLinear k M V (W := ⊤) (fun _ ↦ le_top)
  refine ⟨LinearEquiv.ofBijective g ⟨sectionsRestrictPiBaseLinear_injective k M V _ cov, ?_⟩⟩
  intro t
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  have agree : TopCat.Presheaf.IsCompatible F.obj V t := by
    intro i j
    by_cases eq : i = j
    · subst j; rfl
    exact (overlap i j eq).elim _ _
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' V ⊤ (fun i ↦ (V i).leTop) cov t agree
  refine ⟨s, funext fun i ↦ ?_⟩
  unfold g
  rw [sectionsRestrictPiBaseLinear_apply]
  exact hs i

/-- On a finite set of closed points, local isomorphisms suffice to
compare global sections. No coherence of either sheaf is required. -/
theorem isolated_comparison (U : X.Opens) (fin : (U : Set X)ᶜ.Finite)
    (cl : ∀ x ∉ U, IsClosed ({x} : Set X)) (m : Limits.IsZero (M.restrict U.ι))
    (n : Limits.IsZero (N.restrict U.ι))
    (loc : ∀ x ∉ U, ∃ V : X.Opens, x ∈ V ∧ ∀ A : X.Opens, A ≤ V →
      Nonempty (M.restrict A.ι ≅ N.restrict A.ι)) :
    Nonempty (Γ(M, ⊤) ≃ₗ[k] Γ(N, ⊤)) := by
  let S := (U : Set X)ᶜ
  have near (x : S) : ∃ V : X.Opens, x.val ∈ V ∧ (∀ y ∈ V, y ∉ U → y = x.val) ∧
      Nonempty (M.restrict V.ι ≅ N.restrict V.ι) := by
    obtain ⟨W, hx, e⟩ := loc x x.property
    have closed : IsClosed (S \ {x.val}) := by
      rw [← Set.biUnion_of_singleton (S \ {x.val})]
      exact (show (S \ {x.val}).Finite from fin.sdiff).isClosed_biUnion (fun y hy ↦ cl y hy.1)
    let T : X.Opens := ⟨_, closed.isOpen_compl⟩
    exact ⟨W ⊓ T, ⟨hx, fun h ↦ h.2 rfl⟩,
      fun y hy out ↦ by_contra fun ne ↦ hy.2 ⟨out, ne⟩, e _ inf_le_left⟩
  choose V mem unique eq using near
  let B : Option S → X.Opens := fun i ↦ i.elim U V
  have cov : ⊤ ≤ iSup B := by
    intro x _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    by_cases h : x ∈ U
    · exact ⟨none, h⟩
    exact ⟨some ⟨x, h⟩, mem _⟩
  have sub (i j : Option S) (ne : i ≠ j) : B i ⊓ B j ≤ U := by
    intro y hy
    cases i with
    | none => exact hy.1
    | some i =>
      cases j with
      | none => exact hy.2
      | some j =>
        by_contra h
        exact ne (congrArg some (Subtype.ext ((unique i y hy.1 h).symm.trans (unique j y hy.2 h))))
  obtain ⟨a⟩ := isolated_sections k M B cov (fun i j h ↦ zero_sections_below m (sub i j h))
  obtain ⟨b⟩ := isolated_sections k N B cov (fun i j h ↦ zero_sections_below n (sub i j h))
  let := fun i ↦ sectionsBaseModule k M (B i)
  let := fun i ↦ sectionsBaseModule k N (B i)
  have localIso (i : Option S) : Nonempty (Γ(M, B i) ≃ₗ[k] Γ(N, B i)) := by
    apply section_equiv k
    cases i with
    | none => exact m.iso n
    | some i => exact (eq i).some
  exact ⟨a.trans ((LinearEquiv.piCongrRight (fun i ↦ (localIso i).some)).trans b.symm)⟩

end Surfaces.Eff
