/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LocalElimination
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedPoints
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-! # Projective points over a field and change of homogeneous coordinates -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.SymmetricAlgebra HomogeneousLocalization

namespace Surfaces.Eff.ProjectiveCoordinates

universe u

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] {n : ℕ}

local notation "E" => (Fin (n + 2) → R)
local notation "G" => homogeneousSubmodule R E
local notation "S" => SymmetricAlgebra R E

noncomputable abbrev X (R : Type u) [CommRing R] (i : Fin (n + 2)) :=
  SymmetricAlgebra.ι R (Fin (n + 2) → R) (Pi.single i 1)

theorem deg (R : Type u) [CommRing R] (i : Fin (n + 2)) :
    X R i ∈ homogeneousSubmodule R (Fin (n + 2) → R) 1 :=
  ι_mem_homogeneousSubmodule _ _ _

noncomputable def point (f : S →+* A) (i : Fin (n + 2)) (hi : IsUnit (f (X R i))) :
    Spec (.of A) ⟶ ambient R n :=
  Spec.map (CommRingCat.ofHom (Away.lift G f hi)) ≫ Proj.awayι G _ (deg R i) one_pos

theorem point_base (f : S →+* A) (i : Fin (n + 2)) (hi : IsUnit (f (X R i))) :
    point f i hi ≫ ambient R n ↘ Spec (.of R) =
      Spec.map (CommRingCat.ofHom (f.comp (algebraMap R S))) := by
  unfold point ambient
  rw [Category.assoc, over_eq_projToSpec, awayι_projToSpec, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r ↦ Away.lift_algebraMap (𝒜 := G) f hi (algebraMap R (G 0) r)

theorem point_map (f : S →+* A) (i : Fin (n + 2)) (hi : IsUnit (f (X R i))) (g : A →+* B) :
    Spec.map (CommRingCat.ofHom g) ≫ point f i hi = point (g.comp f) i (hi.map g) := by
  unfold point
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    RingHom.comp_homogeneousLocalizationAwayLift]

theorem exists_eval (α : R →+* A) (v : Fin (n + 2) → A) :
    ∃ f : S →+* A, f.comp (algebraMap R S) = α ∧ ∀ i, f (X R i) = v i := by
  let := α.toAlgebra
  let b := Pi.basisFun R (Fin (n + 2))
  let l := b.constr R v
  refine ⟨(SymmetricAlgebra.lift l).toRingHom, RingHom.ext (SymmetricAlgebra.lift l).commutes, ?_⟩
  intro i
  change SymmetricAlgebra.lift l (SymmetricAlgebra.ι R E (Pi.single i 1)) = _
  rw [SymmetricAlgebra.lift_ι_apply, ← Pi.basisFun_apply]
  exact b.constr_basis R v i

theorem point_eq (f g : S →+* A) (i j : Fin (n + 2))
    (hi : IsUnit (f (X R i))) (hj : IsUnit (g (X R j)))
    (base : f.comp (algebraMap R S) = g.comp (algebraMap R S))
    (c : Aˣ) (eq : ∀ k, g (X R k) = c.val * f (X R k)) :
    point f i hi = point g j hj := by
  have gi : IsUnit (g (X R i)) := by rw [eq]; exact c.isUnit.mul hi
  refine Eq.trans (b := point g i gi) ?_
    (Proj.SpecMap_awayLift_awayι_eq g (deg R i) one_pos (deg R j) one_pos gi hj)
  apply (Proj.SpecMap_awayLift_awayι_eq_iff f g (deg R i) hi gi).mpr
  refine ⟨c, fun d a ha ↦ ?_⟩
  have scalar (r : R) : g (algebraMap R S r) = f (algebraMap R S r) :=
    DFunLike.congr_fun base.symm r
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [scalar]
  | add a b d _ _ h k => rw [map_add, map_add, h, k, mul_add]
  | mem_mul m hm d a _ ih =>
    obtain ⟨m, rfl⟩ := hm
    have lin : g (SymmetricAlgebra.ι R E m) = c.val * f (SymmetricAlgebra.ι R E m) := by
      have rep : ∑ k, m k • (Pi.single k 1 : E) = m := by
        simpa using (Pi.basisFun R (Fin (n + 2))).sum_repr m
      rw [← rep, map_sum, map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, Algebra.smul_def, map_mul, map_mul, scalar, eq k, mul_left_comm]
    rw [map_mul, map_mul, lin, ih, pow_succ]
    ring

theorem represent {K : Type u} [Field K] (s : Spec (.of K) ⟶ ambient R n) :
    ∃ (f : S →+* K) (i : Fin (n + 2)) (hi : IsUnit (f (X R i))), point f i hi = s := by
  let b := Pi.basisFun R (Fin (n + 2))
  have cov : ⨆ i : Fin (n + 2), Proj.basicOpen G (X R i) = ⊤ := by
    simpa only [b, Pi.basisFun_apply, X] using iSup_basicOpen_ι_eq_top R E b b.span_eq
  let x : Spec (.of K) := Classical.arbitrary _
  have mem : s x ∈ ⨆ i : Fin (n + 2), Proj.basicOpen G (X R i) := by rw [cov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  let j := Proj.awayι G _ (deg R i) one_pos
  have sub : Set.range s ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y x, ← Scheme.Hom.coe_opensRange]
    unfold j
    rw [Proj.opensRange_awayι]
    exact hi
  let t := IsOpenImmersion.lift j s sub
  let ψ := (Spec.preimage t).hom
  let := (ψ.comp (algebraMap R (Away G (X R i)))).toAlgebra
  let a : Away G (X R i) →ₐ[R] K := { ψ with commutes' := fun _ ↦ rfl }
  let l := a.chartFunctional
  let f := SymmetricAlgebra.lift l
  have one : f (X R i) = 1 := by
    unfold X f
    rw [SymmetricAlgebra.lift_ι_apply]
    exact a.chartFunctional_self
  have unit : IsUnit (f.toRingHom (X R i)) := one.symm ▸ isUnit_one
  have same : Away.lift G f.toRingHom unit = ψ := by
    ext z
    obtain ⟨d, u, hu, rfl⟩ := Away.mk_surjective G (deg R i) z
    rw [Away.lift_mk]
    have e : unit.unit = 1 := Units.ext one
    rw [e, one_pow, inv_one, Units.val_one, mul_one]
    exact (a.apply_awayMk_eq_lift_chartFunctional (n := d) (a := u) (by simpa using hu)).symm
  refine ⟨_, i, unit, ?_⟩
  unfold point
  rw [same]
  change Spec.map (Spec.preimage t) ≫ j = s
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

end Surfaces.Eff.ProjectiveCoordinates
