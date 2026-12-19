/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Projective.ProjectiveImage
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese

/-! # An ample class on any quasi-compact Proj

Take a finite subcover by homogeneous standard opens. Raising the
equations to powers does not change the opens, and makes all degrees
equal. After the corresponding Veronese regrading the equations have
degree one. No generators in degree one are required originally.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open TauCeti.GradedAlgebra TopologicalSpace

variable {R : Type*} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

theorem uniform_proj_cover [CompactSpace (Proj 𝒜)] :
    ∃ d : ℕ, 0 < d ∧ ⨆ f : 𝒜 d, Proj.basicOpen 𝒜 (f : A) = ⊤ := by
  classical
  have loc (x : Proj 𝒜) : ∃ n, 0 < n ∧ ∃ f ∈ 𝒜 n, x ∈ Proj.basicOpen 𝒜 f := by
    by_contra! h
    exact x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr fun n hn f hf ↦ by
      simpa using h n hn f hf)
  choose n pos f deg mem using loc
  obtain ⟨T, cover⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (Proj.basicOpen 𝒜 (f x) : Set (Proj 𝒜)))
    (fun x ↦ (Proj.basicOpen 𝒜 (f x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem x⟩)
  let d := ∏ x ∈ T, n x
  have hp : 0 < d := Finset.prod_pos fun x _ ↦ pos x
  refine ⟨d, hp, top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ?_⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
  obtain ⟨m, eq⟩ := show n y ∣ d from Finset.dvd_prod_of_mem n hy
  have hm : 0 < m := Nat.pos_of_ne_zero fun e ↦ hp.ne' (by rw [eq, e, mul_zero])
  have hg : f y ^ m ∈ 𝒜 d := by
    rw [eq, mul_comm]
    exact SetLike.pow_mem_graded m (deg y)
  exact ⟨⟨_, hg⟩, by rw [Proj.basicOpen_pow _ _ _ hm]; exact hx⟩

theorem ample_of_proj {X : Scheme.{u}} [CompactSpace X] (e : X ≅ Proj 𝒜) :
    ∃ L : LineBundleClass X, L.IsAmple := by
  have := QuasiCompact.compactSpace_of_compactSpace e.inv
  obtain ⟨d, pos, cover⟩ := uniform_proj_cover 𝒜
  have : NeZero d := ⟨pos.ne'⟩
  let g := Proj.veroneseIso 𝒜 d
  have := QuasiCompact.compactSpace_of_compactSpace g.hom
  have mem (f : 𝒜 d) : (f : A) ∈ 𝒜 (d * 1) := by simp
  let q : 𝒜 d → veronese 𝒜 d := fun f ↦ ⟨f, mem_veronese_of_mem (mem f)⟩
  have deg (f : 𝒜 d) : q f ∈ veroneseGrading 𝒜 d 1 := mem_veroneseGrading.mpr (mem f)
  have cov : ⨆ f, Proj.basicOpen (veroneseGrading 𝒜 d) (q f) = ⊤ := by
    have h := congrArg (fun U ↦ g.hom ⁻¹ᵁ U) cover
    rw [Scheme.Hom.preimage_iSup, Scheme.Hom.preimage_top] at h
    simp_rw [← Proj.veroneseIso_hom_preimage_basicOpen]
    exact h
  have a := Proj.isAmple_twistingSheaf q deg cov (by decide : 0 < 1)
  exact ⟨_, LinearSystem.ample_inverse (e.hom ≫ g.inv) a⟩

end Surfaces.Eff
