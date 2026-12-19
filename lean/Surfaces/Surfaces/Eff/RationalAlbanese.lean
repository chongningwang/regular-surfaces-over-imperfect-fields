/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AffineSegment
public import Surfaces.Eff.ParaCurve
public import Surfaces.Eff.NormalInputs
public import Surfaces.Eff.Geometric
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-! # Trivial Albanese on a smooth rational surface

Straight lines suffice on the common open. The result uses no resolution
of indeterminacies or birational invariance theorem.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X U P : Scheme.{u}} {π : P ⟶ Spec (.of k)}

theorem sections_ext [IsSepClosed k] (u : U ⟶ Spec (.of k)) [Smooth u]
    [IsSeparated π] {a b : U ⟶ P} (over : a ≫ π = b ≫ π)
    (same : ∀ x : Spec (.of k) ⟶ U, x ≫ u = 𝟙 _ → x ≫ a = x ≫ b) : a = b := by
  have := u.isReduced_of_smooth
  let I := {s : Spec (.of k) ⟶ U // s ≫ u = 𝟙 _}
  apply ext_of_dense_iUnion_range_of_isSeparated π over (T := fun _ : I ↦ Spec (.of k))
    (fun i ↦ i.val) _ (fun i ↦ same _ i.property)
  exact u.denseRange_rationalSections.mono (by
    rintro _ ⟨s, rfl⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_range_self _⟩)

variable [X.Over (Spec (.of k))]

theorem rational_albanese [IsAlgClosed k] (h : RegularSurface k X) (r : RationalSurface k X) :
    TrivialAlbanese k X := by
  have := h.integral
  apply trivialAlbanese_of_constant h.constants
  intro P π pa a ha
  have := pa.1
  obtain ⟨f, hf⟩ := r
  let i := f.source.ι
  let j := f.iso.hom ≫ f.target.ι
  let u := i ≫ X ↘ Spec (.of k)
  have eq : j ≫ Spec.algebraMap k (MvPolynomial (Fin 2) k) = u := by
    unfold j
    rw [Category.assoc]
    exact hf
  have : Nonempty f.source := f.dense_source.nonempty.to_subtype
  have := (projective h).smooth
  have : Smooth u := inferInstanceAs (Smooth (i ≫ X ↘ Spec (.of k)))
  obtain ⟨z, hz⟩ := smooth_point u
  let c := z ≫ i ≫ a
  have hc : c ≫ π = 𝟙 _ := by
    unfold c
    rw [Category.assoc, Category.assoc, ha]
    exact hz
  have w : a ≫ π = ((X ↘ Spec (.of k)) ≫ c) ≫ π := by rw [Category.assoc, hc, Category.comp_id, ha]
  have : IsDominant i := ⟨by
    change Dense (Set.range f.source.ι)
    rw [f.source.range_ι]
    exact f.dense_source⟩
  have con : a = (X ↘ Spec (.of k)) ≫ c := by
    apply ext_of_isDominant_of_isSeparated π w i
    apply sections_ext u (π := π) (by rw [Category.assoc, Category.assoc, w])
    intro x hx
    have same := pa.segment j (i ≫ a) (by rw [Category.assoc, ha, eq]) x z
      (by rw [Category.assoc, eq, hx]) (by rw [Category.assoc, eq, hz])
    rw [same, ← Category.assoc i, ← Category.assoc x, hx, Category.id_comp]
  rw [con]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact congrArg c (Subsingleton.elim _ _)

end Surfaces.Eff
