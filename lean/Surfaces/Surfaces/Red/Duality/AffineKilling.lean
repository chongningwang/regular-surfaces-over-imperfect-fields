/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Vanishing
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens

/-! # Killing first cohomology on a finite affine cover -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.Serre

universe u

variable {X : Scheme.{u}}

open Ample

/-- Bundle the actual tensor object so that multiplication maps compose directly. -/
abbrev product (F L : InvertibleSheaf X) : InvertibleSheaf X :=
  ⟨F.obj ⊗ L.obj, (SheafOfModules.isInvertible X).prop_of_iso (F.tensorProductObjIso L)
    (F.tensorProduct L).property⟩

theorem product_mk (F L : InvertibleSheaf X) : mk (product F L) = mk F * mk L := by
  rw [← mk_tensorProduct]
  exact mk_eq_mk_iff.mpr ⟨(F.tensorProductObjIso L).symm⟩

variable (F L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))

theorem twist_zero : twist F L s 0 = (ρ_ F.obj).inv := by
  ext U z
  rw [Trace.multiply_app, rightUnitor_inv_app_eq_tmulRight]
  rw [map_tensorPowSection, tensorPowSection_zero]

theorem twist_succ (n : ℕ) :
    twist F L s (n + 1) = Trace.multiply F L s ≫ twist (product F L) L s n ≫
      (α_ F.obj L.obj (power L n).obj).hom := by
  ext U z
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Trace.multiply_app, Trace.multiply_app, Trace.multiply_app]
  rw [map_tensorPowSection, map_tensorPowSection, tensorPowSection_succ]
  exact (associator_hom_app_tmulRight F.obj _ _ _).symm

variable {U V W : X.Opens}

/-- On adding the affine U to W containing the nonvanishing locus V, a
section on the overlap extends to U after multiplication by a power of s. -/
theorem extend_overlap [IsIntegral X] [Nonempty U] (aff : IsAffineOpen U) (nv : Nonempty V)
    (loc : L.obj.nonvanishingLocus s = V) (le : V ≤ W) (t : Γ(F.obj, U ⊓ W)) :
    ∃ n : ℕ, ∃ z : Γ((product F (power L n)).obj, U),
      (product F (power L n)).obj.presheaf.map (homOfLE inf_le_left).op z =
        (twist F L s n).app (U ⊓ W) t := by
  have : Nonempty (U ⊓ V : X.Opens) :=
    ⟨⟨genericPoint X, Scheme.genericPoint_mem U, Scheme.genericPoint_mem V⟩⟩
  let j : U ⊓ V ⟶ U ⊓ W := homOfLE (inf_le_inf_left _ le)
  obtain ⟨n, z, hz⟩ := (Ample.extend F L s aff (W := U ⊓ V) inf_le_left
    (by rw [loc]) (F.obj.presheaf.map j.op t)).exists
  refine ⟨n, z, (product F (power L n)).map_injective_of_isIntegral j ?_⟩
  rw [← Functor.map_comp_apply]
  exact hz.trans (PresheafOfModules.naturality_apply (twist F L s n).val j.op t)

/-- A class vanishing on W is a boundary on U ∪ W. Extending its
representative from the overlap kills the boundary. -/
theorem kill_boundary [IsIntegral X] [Nonempty U] (aff : IsAffineOpen U) (nv : Nonempty V)
    (loc : L.obj.nonvanishingLocus s = V) (le : V ≤ W)
    (x : cohomologyOn F.obj 1 (U ⊔ W)) (zero : cohomologyOnRes F.obj 1 le_sup_right x = 0) :
    ∃ n : ℕ, cohomologyOnMap (twist F L s n) 1 (U ⊔ W) x = 0 := by
  have := subsingleton_cohomologyOn_succ_of_isAffineOpen F.obj aff 0
  have ker : mayerVietorisToProdLinear F.obj U W 1 x = 0 := by
    rw [mayerVietorisToProdLinear_apply, Prod.mk_eq_zero]
    exact ⟨Subsingleton.elim _ _, zero⟩
  obtain ⟨y, rfl⟩ := (exact_mayerVietorisδLinear_mayerVietorisToProdLinear F.obj U W 0 x).mp ker
  obtain ⟨n, z, hz⟩ := extend_overlap F L s aff nv loc le
    (cohomologyOnZeroEquiv F.obj (U ⊓ W) y)
  let G := (product F (power L n)).obj
  refine ⟨n, ?_⟩
  rw [mayerVietorisδLinear_apply, cohomologyOnMap_mayerVietorisδ,
    ← mayerVietorisδLinear_apply]
  apply (exact_mayerVietorisFromProdLinear_mayerVietorisδLinear G U W 0 _).mpr
  refine ⟨((cohomologyOnZeroEquiv G U).symm z, 0), ?_⟩
  rw [mayerVietorisFromProdLinear_apply, map_zero, sub_zero]
  apply (cohomologyOnZeroEquiv G (U ⊓ W)).injective
  rw [cohomologyOnZeroEquiv_cohomologyOnRes, AddEquiv.apply_symm_apply,
    cohomologyOnZeroEquiv_naturality]
  exact hz

end Surfaces.Red.Serre
