/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Projective.FiniteImage
public import Surfaces.Red.Duality.Cover
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-! # The relative normalization of a map contracting one closed subscheme -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k]

open Coordinates TauCeti.SymmetricAlgebra

/-- Pullback along an affine morphism preserves ample classes. -/
theorem ample_inverse {Y : Scheme.{u}} (g : Y ⟶ X) [IsAffineHom g]
    {a : LineBundleClass X} (amp : a.IsAmple) : (LineBundleClass.pullback g a).IsAmple := by
  have := amp.compactSpace
  refine ⟨QuasiCompact.compactSpace_of_compactSpace g, fun y ↦ ?_⟩
  obtain ⟨n, hn, L, eq, s, hy, aff⟩ := amp.exists_isAffineOpen_nonvanishingLocus (g y)
  let P := (InvertibleSheaf.pullback g).obj L
  have loc : ∃ t : Γ(P.obj, ⊤), P.obj.nonvanishingLocus t = g ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    change _ ∈ Set.range (P.obj.nonvanishingLocus (U := ⊤))
    rw [range_nonvanishingLocus_eq_of_iso (eqToIso (InvertibleSheaf.pullback_obj_obj g L)) ⊤]
    exact ⟨_, Ample.locus g L.obj s aff⟩
  obtain ⟨t, ht⟩ := loc
  refine ⟨n, hn, P, ?_, t, ht.symm ▸ (show y ∈ g ⁻¹ᵁ _ from hy), ht.symm ▸ aff.preimage g⟩
  rw [← pullback_pow, ← eq, pullback_mk]

variable [X.Over (Spec (.of k))]

/-- Geometry of a projective contraction before checking regularity of the
image point. The chart W records the ring of functions near the fibre. -/
structure Image (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (I : X.IdealSheafData) (p : X) where
  Y : Scheme.{u}
  over : Y.Over (Spec (.of k))
  integral : IsIntegral Y
  proper : letI := over; IsProper (Y ↘ Spec (.of k))
  ample : ∃ a : LineBundleClass Y, a.IsAmple
  f : X ⟶ Y
  comm : letI := over; f ≫ Y ↘ Spec (.of k) = X ↘ Spec (.of k)
  fibre : ∀ x : X, f x = f p ↔ x ∈ I.support
  U : Y.Opens
  complement : (U : Set Y)ᶜ = {f p}
  iso : IsIso (f ∣_ U)
  W : Y.Opens
  aff : IsAffineOpen W
  mem : f p ∈ W
  sections : IsIso (f.app W)

variable (h : RegularSurface k X) (I : X.IdealSheafData) (p : X) (hp : p ∈ I.support)
  (field : IsField Γ(I.subscheme, ⊤))

include h hp field in
/-- The image is taken in the function field of X. This avoids any need
to separate points on the affine charts by a chosen basis of sections. -/
theorem normalize {P : Scheme.{u}} [P.Over (Spec (.of k))] [IsProper (P ↘ Spec (.of k))]
    (ample : ∃ a : LineBundleClass P, a.IsAmple) (f : X ⟶ P) [f.IsOver (Spec (.of k))]
    {V : P.Opens} (aff : IsAffineOpen V) (mem : ∀ x ∈ I.support, f x ∈ V)
    (other : ∀ x ∉ I.support, f x ≠ f p ∧ f.QuasiFiniteAt x) :
    ∃ B : Image k I p, B.f ⁻¹ᵁ B.W = f ⁻¹ᵁ V := by
  have := h.integral
  have : IsProper (f ≫ P ↘ Spec (.of k)) := by rw [HomIsOver.comp_over]; exact h.proper
  have := IsProper.of_comp f (P ↘ Spec (.of k))
  have := finite_image (P ↘ Spec (.of k)) f
  let g := f.toNormalization
  let W := f.fromNormalization ⁻¹ᵁ V
  have comp (x : X) : f.fromNormalization (g x) = f x := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
  have fibre (x : X) : g x = g p ↔ x ∈ I.support := by
    constructor
    · intro eq
      by_contra out
      exact (other x out).1 ((comp x).symm.trans ((congrArg f.fromNormalization eq).trans (comp p)))
    · have inside (y : I.subscheme) : (I.subschemeι ≫ g) y ∈ W := by
        change f.fromNormalization (g (I.subschemeι y)) ∈ V
        rw [comp]
        apply mem
        change I.subschemeι y ∈ (I.support : Set X)
        rw [← I.range_subschemeι]
        exact ⟨y, rfl⟩
      intro hx
      obtain ⟨a, ha⟩ := (show x ∈ Set.range I.subschemeι by rwa [I.range_subschemeι])
      obtain ⟨b, hb⟩ := (show p ∈ Set.range I.subschemeι by rwa [I.range_subschemeι])
      rw [← ha, ← hb]
      exact constant (I.subschemeι ≫ g) field (aff.preimage _) inside a b
  have cl : IsClosed {g p} := by
    have e : g '' (I.support : Set X) = {g p} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨⟨p, hp, rfl⟩, by
        rintro _ ⟨x, hx, rfl⟩
        exact (fibre x).mpr hx⟩
    rw [← e]
    exact g.isClosedMap _ I.support.isClosed
  obtain ⟨U, c, iso⟩ := away f (g p) cl fun x ne ↦ (other x (mt (fibre x).mpr ne)).2
  obtain ⟨a, amp⟩ := ample
  refine ⟨⟨f.normalization, ⟨f.fromNormalization ≫ P ↘ Spec (.of k)⟩, inferInstance,
    ?_, ⟨_, ample_inverse f.fromNormalization amp⟩, g, ?_, fibre, U, c, iso,
    W, aff.preimage _, ?_, functions f aff⟩, ?_⟩
  · exact inferInstanceAs (IsProper (f.fromNormalization ≫ P ↘ Spec (.of k)))
  · change f.toNormalization ≫ f.fromNormalization ≫ _ = _
    rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, HomIsOver.comp_over]
  · change f.fromNormalization (g p) ∈ V
    rw [comp]
    exact mem p hp
  · change f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ V = f ⁻¹ᵁ V
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]

include h hp field in
/-- One generating section along the closed subscheme, together with
affine nonvanishing loci covering its complement, defines a contraction. -/
theorem project (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (gen : (I.support : Set X) ⊆ L.obj.nonvanishingLocus s)
    {ι : Type u} [Finite ι] (t : ι → Γ(L.obj, ⊤))
    (aff : ∀ j, IsAffineOpen (L.obj.nonvanishingLocus (t j)))
    (cov : ∀ x : X, x ∉ I.support ↔ ∃ j, x ∈ L.obj.nonvanishingLocus (t j)) :
    ∃ B : Image k I p, B.f ⁻¹ᵁ B.W = L.obj.nonvanishingLocus s := by
  classical
  let _ := Fintype.ofFinite ι
  let J := Option ι
  let a : J → Γ(L.obj, ⊤) := fun j ↦ j.elim s t
  have cover : (⨆ j, L.obj.nonvanishingLocus (a j)) = ⊤ := by
    apply top_unique
    intro x _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    by_cases hx : x ∈ I.support
    · exact ⟨none, gen hx⟩
    obtain ⟨j, hj⟩ := (cov x).mp hx
    exact ⟨some j, hj⟩
  obtain ⟨R⟩ := ratios L a
  obtain ⟨f, over, pre⟩ := R.charts (k := k) cover
  have : IsProper (space k J ↘ Spec (.of k)) := by rw [over_eq_projToSpec]; infer_instance
  have : IsProper (f ≫ space k J ↘ Spec (.of k)) := by rw [HomIsOver.comp_over]; exact h.proper
  have := IsProper.of_comp f (space k J ↘ Spec (.of k))
  let V (j : J) := Proj.basicOpen (grading k J) (coord k j)
  have hv (j) : IsAffineOpen (V j) :=
    Proj.isAffineOpen_basicOpen _ _ (ι_mem_homogeneousSubmodule k (J → k) _) one_pos
  have mem (j) (x : X) : f x ∈ V j ↔ x ∈ L.obj.nonvanishingLocus (a j) :=
    SetLike.ext_iff.mp (pre j) x
  suffices ∃ B : Image k I p, B.f ⁻¹ᵁ B.W = f ⁻¹ᵁ V none by
    obtain ⟨B, eq⟩ := this
    exact ⟨B, eq.trans (pre none)⟩
  refine normalize h I p hp field ⟨_, isAmple_twistingSheaf k (J → k) one_pos⟩ f (hv none)
    (fun x hx ↦ (mem none x).mpr (gen hx)) ?_
  intro x hx
  obtain ⟨j, hj⟩ := (cov x).mp hx
  have hxj := (mem (some j) x).mpr hj
  refine ⟨fun e ↦ ?_, quasi f (hv (some j)) (by unfold V; rw [pre]; exact aff j)
    x hxj⟩
  rw [e] at hxj
  exact (cov p).mpr ⟨j, (mem (some j) p).mp hxj⟩ hp

end Surfaces.Red.LinearSystem
