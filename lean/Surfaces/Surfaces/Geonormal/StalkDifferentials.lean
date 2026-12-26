/-
Copyright (c) 2026 The Surfaces contributors and The Tau Ceti contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.FieldDifferentials
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import all Surfaces.Geonormal.PuncturedCotangent
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.AlgebraicGeometry.Stalk

/-! # Differential bounds at primes of a surface stalk -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The residue field comparison for a preimmersion, adapted from TauCeti's
`Scheme.Hom.residueFieldAlgEquivOfIsOpenImmersion` in Scheme/BaseAlgebra. -/
private def preimmersionResidueEquiv
    {R : CommRingCat.{u}} (g : Spec R ⟶ X) [IsPreimmersion g] (φ : CommRingCat.of k ⟶ R)
    (hφ : Spec.map φ = g ≫ X ↘ Spec (.of k)) (y : Spec R) :
    letI := φ.hom.toAlgebra
    haveI := y.isPrime
    X.residueField (g y) ≃ₐ[k] y.asIdeal.ResidueField :=
  letI := φ.hom.toAlgebra
  haveI := y.isPrime
  have surj : Function.Surjective (g.residueFieldMap y) := by
    intro a
    obtain ⟨b, rfl⟩ := (Spec R).residue_surjective y a
    obtain ⟨c, rfl⟩ := g.stalkMap_surjective y b
    exact ⟨X.residue _ c, congr($(Scheme.residue_residueFieldMap g y) c)⟩
  have iso : IsIso (g.residueFieldMap y) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(g.residueFieldMap y).hom.injective, surj⟩
  let e : X.residueField (g y) ≅ .of y.asIdeal.ResidueField :=
    asIso (g.residueFieldMap y) ≪≫ Scheme.Spec.residueFieldIso R y
  -- On `k`, the composite `k → Γ(X) → κ(g y) → κ(y)` is `k → Γ(Spec R) → κ(y)` by naturality of
  -- evaluation at a point, and the latter is the algebra map `k → R → κ(y)`. The two steps are
  -- glued by `congrArg` rather than `rw`: goals mentioning `y.asIdeal` for `y : Spec R` are not
  -- type-correct at the transparency `rw` uses for its motive.
  have h₁ : (Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop ≫ X.Γevaluation (g y) ≫
      g.residueFieldMap y = φ ≫ (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation y := by
    rw [Scheme.Γevaluation_naturality, ← Scheme.Hom.comp_appTop_assoc, ← hφ,
      Scheme.ΓSpecIso_inv_naturality_assoc]
  have h₂ : ((Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation y) ≫
      (Scheme.Spec.residueFieldIso R y).hom =
        CommRingCat.ofHom (algebraMap R y.asIdeal.ResidueField) :=
    ((Iso.comp_inv_eq _).mp (Scheme.Spec.algebraMap_residueFieldIso_inv R y)).symm
  have he : ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop ≫ X.Γevaluation (g y) ≫
      g.residueFieldMap y) ≫ (Scheme.Spec.residueFieldIso R y).hom =
        φ ≫ CommRingCat.ofHom (algebraMap R y.asIdeal.ResidueField) :=
    (congrArg (· ≫ (Scheme.Spec.residueFieldIso R y).hom) h₁).trans
      ((Category.assoc _ _ _).trans (congrArg (φ ≫ ·) h₂))
  AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) fun c ↦ by
    have hc : algebraMap k (X.residueField (g y)) c =
        X.Γevaluation (g y) ((X ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c)) := by
      rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
        Scheme.residue_baseRingToStalk, Scheme.Modules.baseRingToGlobalSections_apply]
    refine (congrArg e.commRingCatIsoToRingEquiv hc).trans ?_
    refine congr($he c).trans ?_
    exact (IsScalarTower.algebraMap_apply k R y.asIdeal.ResidueField c).symm

variable (K : Type u) [Field K] [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))]

private theorem point_essFiniteType (x : X) : Algebra.EssFiniteType K (X.residueField x) := by
  obtain ⟨R, g, _, y, φ, hφ, rfl, hR⟩ := (X ↘ Spec (.of K)).exists_isOpenImmersion_finiteType x
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K R := hR
  have := y.isPrime
  have : Algebra.EssFiniteType K y.asIdeal.ResidueField := .comp K R _
  let e := g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y
  exact .of_surjective e.symm.toAlgHom e.symm.surjective

/-- The fiber over a prime of the stalk is the field of the corresponding
generalization. Its differential rank is bounded by the dimension of its closure. -/
theorem stalk_prime_rank_le [PerfectField K] (x : X) (P : Ideal (X.presheaf.stalk x))
    [hp : P.IsPrime] {n : ℕ}
    (h : Order.height (X.fromSpecStalk x ⟨P, hp⟩) ≤ n) :
    Module.rank P.ResidueField (KaehlerDifferential K P.ResidueField) ≤ n := by
  let g := X.fromSpecStalk x
  let y : Spec (X.presheaf.stalk x) := ⟨P, hp⟩
  let e : X.residueField (g y) ≃ₐ[K] P.ResidueField :=
    preimmersionResidueEquiv g (CommRingCat.ofHom (algebraMap K (X.presheaf.stalk x)))
      (X.fromSpecStalk_comp_over (k := K) x).symm y
  have := point_essFiniteType K (g y)
  have : Algebra.EssFiniteType K P.ResidueField := .of_surjective e.toAlgHom e.surjective
  refine (differential_rank_le_trdeg K P.ResidueField).trans ?_
  rw [← e.trdeg_eq, ← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 K (X.residueField (g y)))]
  rw [height_eq_toNat_trdeg_residueField K] at h
  exact_mod_cast h

/-- A nonzero prime of an integral surface stalk maps strictly below the generic
point in the specialization order, lowering the bound from two to one. -/
theorem surface_residue_bound [PerfectField K] [IsIntegral X] (x : X)
    (dim : topologicalKrullDim X = 2) : ResidueDifferentialBound K (X.presheaf.stalk x) := by
  intro P hp _
  let g := X.fromSpecStalk x
  let y : Spec (X.presheaf.stalk x) := ⟨P, hp⟩
  let z : Spec (X.presheaf.stalk x) := ⟨⊥, inferInstance⟩
  have bound (w : X) : Order.height w ≤ 2 := by
    have h := coheight_add_height_eq_topologicalKrullDim K w
    rw [dim, ← WithBot.coe_add] at h
    have hh : Order.coheight w + Order.height w = 2 := by
      apply WithBot.coe_eq_coe.mp
      rw [h]
      norm_num
    exact le_of_le_of_eq le_add_self hh
  split
  · simpa using stalk_prime_rank_le K x P (n := 2) (by simpa using bound (g y))
  · rename_i ne
    have lt : g y < g z := by
      rw [lt_iff_le_not_ge]
      constructor
      · rw [Scheme.le_iff_specializes]
        exact ((PrimeSpectrum.le_iff_specializes z y).mp
          (show (⊥ : Ideal (X.presheaf.stalk x)) ≤ P from bot_le)).map g.continuous
      · rw [Scheme.le_iff_specializes, g.isEmbedding.isInducing.specializes_iff]
        intro h
        exact ne (le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes y z).mpr h))
    have h := (Order.height_add_one_le lt).trans (bound (g z))
    have small : Order.height (g y) ≤ 1 :=
      (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp (h.trans (by norm_num))
    simpa using stalk_prime_rank_le K x P (n := 1) (by simpa using small)

end Surfaces.Geonormal.Taylor
