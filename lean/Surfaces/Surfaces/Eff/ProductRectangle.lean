/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryDual
public import Surfaces.Eff.BinaryTensor
public import TauCeti.RingTheory.KrullDimension.Integral

/-! # Affine rectangles in a product over a field
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (u : Spec (.of R) ⟶ X) (v : Spec (.of S) ⟶ Y)
  (hu : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
  (hv : v ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k S)))

namespace Rectangle

@[expose] def map
    (hu : u ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (hv : v ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k S))) :
    Spec (.of (R ⊗[k] S)) ⟶ Limits.pullback f g :=
  (pullbackSpecIso k R S).inv ≫ Limits.pullback.map _ _ f g u v (𝟙 _)
    ((Category.comp_id _).trans hu.symm) ((Category.comp_id _).trans hv.symm)

variable [IsOpenImmersion u] [IsOpenImmersion v]

instance immersion : IsOpenImmersion (map f g u v hu hv) := by unfold map; infer_instance

omit [IsOpenImmersion u] [IsOpenImmersion v] in
theorem range : Set.range (map f g u v hu hv) =
    Limits.pullback.fst f g ⁻¹' Set.range u ∩ Limits.pullback.snd f g ⁻¹' Set.range v := by
  let a := Limits.pullback.map _ _ f g u v (𝟙 _)
    ((Category.comp_id _).trans hu.symm) ((Category.comp_id _).trans hv.symm)
  change Set.range (a ∘ (pullbackSpecIso k R S).inv) = _
  rw [Set.range_comp, (pullbackSpecIso k R S).inv.surjective.range_eq, Set.image_univ]
  exact Scheme.Pullback.range_map ..

include hu hv in
theorem regular {p : ↥(Limits.pullback f g)}
    (h : Limits.pullback.fst f g p ∈ Set.range u)
    (e : Limits.pullback.snd f g p ∈ Set.range v)
    [IsRegularRing (R ⊗[k] S)] :
    IsRegularLocalRing ((Limits.pullback f g).presheaf.stalk p) := by
  obtain ⟨q, rfl⟩ : p ∈ Set.range (map f g u v hu hv) := by
    rw [range]
    exact ⟨h, e⟩
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion (map f g u v hu hv) q).mpr inferInstance

end Rectangle

end

end Surfaces.Eff
