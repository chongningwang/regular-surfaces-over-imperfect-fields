/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LargeCharacteristic
public import Surfaces.Eff.FieldLimit

/-! # Regularity over a separable algebraic extension

Every stalk element is represented over some finite subextension. The
étale maximal ideal equality at that stage then gives the equality in
the limit, where the local rings are still noetherian.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits Scheme.Opens

set_option backward.isDefEq.respectTransparency false in
/-- A germ at a point of a cofiltered limit comes from a finite stage. -/
theorem exists_stalk {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (lim : IsLimit c)
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    (x : c.pt) (a : c.pt.presheaf.stalk x) :
    ∃ i b, (c.π.app i).stalkMap x b = a := by
  obtain ⟨U, hx, s, rfl⟩ := c.pt.presheaf.exists_germ_eq a
  obtain ⟨_, ⟨i, V, hV, rfl⟩, hv, le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_preimage_isAffineOpen D c lim) hx
  let r := c.pt.presheaf.map (homOfLE le).op s
  have (j : _) : IsAffine ((opensDiagram D i V).op.obj j).unop := hV.preimage _
  have (j : _) : IsAffine ((opensDiagram D i V).obj j) := hV.preimage _
  obtain ⟨⟨j⟩, t, ht⟩ := (Types.jointly_surjective_of_isColimit (isColimitOfPreserves
    (Scheme.Γ ⋙ forget _) (isLimitOpensCone D c lim i V).op) ((c.π.app i ⁻¹ᵁ V).topIso.inv r))
  obtain ⟨t, rfl⟩ := (D.map j.hom ⁻¹ᵁ V).topIso.symm.commRingCatIsoToRingEquiv.surjective t
  have h : c.π.app j.left ⁻¹ᵁ D.map j.hom ⁻¹ᵁ V = c.π.app i ⁻¹ᵁ V := congr($(c.w j.hom) ⁻¹ᵁ V)
  have eq : r = (c.π.app j.left).appLE (D.map j.hom ⁻¹ᵁ V) (c.π.app i ⁻¹ᵁ V) h.ge t := by
    convert!
      show r = ((topIso _).inv ≫ ((opensCone D c i V).π.app j).appTop ≫ (topIso _).hom) t from
        (c.π.app i ⁻¹ᵁ V).topIso.commRingCatIsoToRingEquiv.symm_apply_eq.mp ht.symm using 3
    simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.resLE_appLE]
  refine ⟨j.left, (D.obj j.left).presheaf.germ (D.map j.hom ⁻¹ᵁ V)
    (c.π.app j.left x) (h.ge hv) t, ?_⟩
  rw [Scheme.Hom.germ_stalkMap_apply, ← c.pt.presheaf.germ_res_apply (homOfLE le) x hv s]
  change _ = c.pt.presheaf.germ _ x hv r
  rw [eq, Scheme.Hom.appLE, CommRingCat.comp_apply]
  exact (c.pt.presheaf.germ_res_apply (homOfLE h.ge) x hv _).symm

variable {X Y Z : Scheme.{u}}

open IsLocalRing

theorem etale_maximal (f : Y ⟶ X) [Etale f] (x : Y) :
    Ideal.map (f.stalkMap x).hom (maximalIdeal _) = maximalIdeal _ := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have : Algebra.EssFiniteType (X.presheaf.stalk (f x)) (Y.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap f x
  have : Algebra.FormallyUnramified (X.presheaf.stalk (f x)) (Y.presheaf.stalk x) :=
    FormallyUnramified.stalkMap f x
  have : IsLocalHom (algebraMap (X.presheaf.stalk (f x)) (Y.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  exact Algebra.FormallyUnramified.map_maximalIdeal

theorem etale_germ (f : Y ⟶ X) (g : Y ⟶ Z) (v : Z ⟶ X) [Etale v] (comm : g ≫ v = f)
    (x : Y) (b : Z.presheaf.stalk (g x))
    (hx : g.stalkMap x b ∈ maximalIdeal _) :
    g.stalkMap x b ∈ Ideal.map (f.stalkMap x).hom (maximalIdeal _) := by
  subst f
  have hb : b ∈ maximalIdeal _ := fun u ↦ hx (u.map (g.stalkMap x).hom)
  rw [Scheme.Hom.stalkMap_comp]
  change _ ∈ Ideal.map ((g.stalkMap x).hom.comp (v.stalkMap (g x)).hom) (maximalIdeal _)
  rw [← Ideal.map_map, etale_maximal]
  exact Ideal.mem_map_of_mem _ hb

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]
  (K : Type u) [Field K] [Algebra k K] [Algebra.IsSeparable k K]

open FieldLimit

set_option backward.isDefEq.respectTransparency false in
theorem Extend.maximal (x : Extend k K X) :
    Ideal.map ((fst k K X).stalkMap x).hom (maximalIdeal _) = maximalIdeal _ := by
  refine le_antisymm (map_maximalIdeal_le _) fun a ha ↦ ?_
  let w := X ↘ Spec (.of k)
  let e := (square k K X).flip.isoPullback
  let c := scalarCone w K
  have lim : IsLimit (c.extend e.hom) :=
    (scalarLimit w K).ofIsoLimit (c.extendIso e.symm)
  obtain ⟨i, b, rfl⟩ := exists_stalk _ _ lim x a
  let L := stage k K i.unop
  let f := Spec.algebraMap k L
  let g := c.π.app i
  have gsnd : g ≫ pullback.snd f w = pullback.snd (Spec.algebraMap k K) w :=
    Over.w ((Over.pullback w).map ((cone k K).π.app i))
  have eq : (e.hom ≫ g) ≫ pullback.snd f w = fst k K X := by
    rw [Category.assoc, gsnd]
    exact (square k K X).flip.isoPullback_hom_snd
  have : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin
    (fun a _ ↦ Algebra.IsIntegral.isIntegral a)
  have : Etale f := etale_field k L
  exact etale_germ _ _ _ eq x b ha

theorem Extend.separable (h : RegularSurface k X) :
    let _ := over k K X
    RegularSurface K (Extend k K X) := by
  have := proper K h
  have := LocallyOfFiniteType.isLocallyNoetherian (base k K X)
  apply regular K h
  intro x
  let f := fst k K X
  let _ := (f.stalkMap x).hom.toAlgebra
  have : IsRegularLocalRing (X.presheaf.stalk (f x)) := h.regular _
  have : Module.Flat (X.presheaf.stalk (f x)) ((Extend k K X).presheaf.stalk x) :=
    Flat.stalkMap f x
  exact TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq (maximal K x)

/-- Large-characteristic geometric integrality over an arbitrary ground
field, assuming the usual surface theory and flat dualizing base change. -/
theorem large_integral {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 7 ≤ p)
    (geom : ∀ (F : Type u) [Field F] [CharP F p], SurfaceGeometry F)
    (change : CanonicalBaseChange k (SeparableClosure k))
    (h : RegularSurface k X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) : GeometricallyIntegral (X ↘ Spec (.of k)) :=
  large_of_extension _ hp geom change h can num (Extend.separable _ h)

end Surfaces.Eff
