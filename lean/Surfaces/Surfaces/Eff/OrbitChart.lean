/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinaryOrbit

public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Schematic density of the generic orbit on the scalar extension -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj


open Polynomial

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K]
  [Algebra K L] [Algebra k L] [IsScalarTower k K L] {n : ℕ}

private theorem spec_coords {R S : Type u} [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] (f : R →ₐ[k] S) (z : R) :
    SpecPoint.coords (specMap f) z = (Scheme.ΓSpecIso (.of S)).inv.hom (f z) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.toRingHom)).symm z

private theorem universal (k L : Type u) [Field k] [Field L] [Algebra k L] (n : ℕ) :
    ∃ s : SpecOver k (Mu.Ring L n) ⟶ Mu.group k n,
      (Mu.value s).val = (Scheme.ΓSpecIso (.of (Mu.Ring L n))).inv.hom (Mu.coord L n).val := by
  let f : Mu.Ring k n →ₐ[k] Mu.Ring L n := MonoidAlgebra.mapAlgHom _ (Algebra.ofId k L)
  refine ⟨specMap f, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (Mu.Ring L n))).hom).injective
  rw [show (Scheme.ΓSpecIso (.of (Mu.Ring L n))).hom ((Mu.value (specMap f)).val) =
    f (specUnit _ (Mu.tautological k n)).val from specUnit_map f.toRingHom _]
  rw [Mu.tautological, MulEquiv.apply_symm_apply, ← CommRingCat.comp_apply,
    Iso.inv_hom_id, CommRingCat.id_apply]
  let t := Multiplicative.ofAdd (1 : ZMod n)
  change MonoidAlgebra.mapAlgHom _ (Algebra.ofId k L) (MonoidAlgebra.single t 1) =
    MonoidAlgebra.single t 1
  rw [MonoidAlgebra.mapAlgHom_single, map_one]

namespace Binary

variable {D : Binary k} {w : D.Scaling n}

private theorem chart_dense (D : Binary k) [IsIntegral D.obj.left] [IsProper D.obj.hom]
    (K : Type u) [Field K] [Algebra k K] :
    IsSchemeTheoreticallyDominant (D.extChart 0 K).left := by
  have := LocallyOfFiniteType.isLocallyNoetherian D.obj.hom
  have : Nonempty (SpecOver k (D.Chart 0)).left := inferInstanceAs (Nonempty (Spec _))
  have : IsDominant (D.incl 0).left :=
    ⟨(D.incl 0).left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant (D.incl 0).left
  have : Flat (snd (SpecOver k K) D.obj).left := by rw [Over.snd_left]; infer_instance
  have := IsSchemeTheoreticallyDominant.of_isPullback
    (Family.left_square (SpecOver k K) (D.incl 0)).flip
  have : IsIso (specMap ((D.fromTensor 0 K).restrictScalars k)).left :=
    specMap_iso (D.chartEquiv 0 K).bijective
  rw [extChart, Over.comp_left, Over.comp_left]
  infer_instance

attribute [local instance] SpecPoint.algebra

theorem Full.dense [IsIntegral D.obj.left] [IsProper D.obj.hom] [IsAlgClosed L]
    (h : D.Full n w.wx w.wy) (i : K[X] →ₐ[K] L) (hi : Function.Injective i) :
    let T := SpecOver k (Mu.Ring L n)
    let π := specMap (IsScalarTower.toAlgHom k K L)
    let t := specMap (IsScalarTower.toAlgHom k L (Mu.Ring L n))
    ∃ (s : T ⟶ Mu.group k n) (c : SpecOver k L ⟶ D.obj),
      IsSchemeTheoreticallyDominant (lift (t ≫ π) (w.action.act s (t ≫ c))).left := by
  intro T π t
  have hf : (D.base K).Full n w.wx w.wy := ⟨(map_ne_zero (algebraMap k K)).mpr h.1, h.2⟩
  obtain ⟨x, y, inj, hx, hy⟩ := hf.orbit i hi
  obtain ⟨s, hs⟩ := universal k L n
  let c := D.atChart 0 ((x.restrictScalars k).comp (D.toBase 0 K))
  refine ⟨s, c, ?_⟩
  have eq : specMap (y.restrictScalars k) ≫ D.extChart 0 K =
      lift (t ≫ π) (w.action.act s (t ≫ c)) := by
    apply CartesianMonoidalCategory.hom_ext
    · unfold t π
      rw [Category.assoc, extChart_fst, lift_fst, specMap_comp, specMap_comp]
      exact congrArg specMap (AlgHom.ext fun z ↦
        (y.commutes z).trans (IsScalarTower.algebraMap_apply K L (Mu.Ring L n) z))
    · unfold c t
      rw [Category.assoc, extChart_snd, lift_snd, comp_atChart, comp_atChart, atChart,
        atChart, w.on_chart]
      apply congrArg (· ≫ D.incl 0)
      apply SpecPoint.ext
      rw [w.action_coords]
      apply D.point_ext <;>
        simp only [Scaling.move_x, Scaling.move_y, Scaling.α, Scaling.β, ite_true,
          Units.val_pow_eq_pow_val, hs, spec_coords, AlgHom.comp_apply,
          AlgHom.restrictScalars_apply, toBase, point_x, point_y, hx, hy, map_mul, map_pow] <;>
        rfl
  rw [← eq, Over.comp_left]
  have := chart_dense D K
  have : IsSchemeTheoreticallyDominant (specMap (y.restrictScalars k)).left :=
    (isSchemeTheoreticallyDominant_SpecMap_iff
      (CommRingCat.ofHom (y.restrictScalars k).toRingHom)).mpr inj
  infer_instance

end Binary

end Surfaces.Eff
