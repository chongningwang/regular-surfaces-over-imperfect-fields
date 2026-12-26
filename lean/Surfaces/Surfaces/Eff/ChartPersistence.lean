/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteDefect
public import Surfaces.Eff.Persistence

/-! # Vanishing on charts with arbitrary overlap -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {X Y Z D : Scheme.{u}} (k : Type u) [Field k] [Y.Over (Spec (.of k))]

include k

theorem sections_of_cover (M : Y.Modules) (U V : Y.Opens) (cover : U ⊔ V = ⊤)
    (overlap : Subsingleton Γ(M, U ⊓ V)) (van : Subsingleton Γ(M, ⊤)) :
    Subsingleton Γ(M, U) := by
  let A : ULift.{u} Bool → Y.Opens := fun i ↦ if i.down then U else V
  have cov : ⊤ ≤ iSup A := by
    rw [← cover]
    exact sup_le (le_iSup A ⟨true⟩) (le_iSup A ⟨false⟩)
  have inter : ∀ i j, i ≠ j → Subsingleton Γ(M, A i ⊓ A j) := by
    rintro ⟨i⟩ ⟨j⟩ h
    cases i <;> cases j <;> simp_all only [A, ne_eq, Bool.false_eq_true,
      ↓reduceIte, not_true_eq_false]
    rw [inf_comm]
    exact overlap
  obtain ⟨e⟩ := isolated_sections k M A cov inter
  have := e.toEquiv.symm.subsingleton
  exact (Function.surjective_eval (β := fun i ↦ Γ(M, A i)) ⟨true⟩).subsingleton

theorem chart_of_h2 [IsIntegral Y] [IsNormalScheme Y] [IsIntegral Z]
    (g : Z ⟶ Y) [IsModification g] (U V : Y.Opens) (cover : U ⊔ V = ⊤)
    (aff : IsAffineOpen U) [IsIso (g ∣_ V)]
    (van : Subsingleton (Cohomology (unit Z) 1))
    (top : Subsingleton (Cohomology (unit Y) 2)) :
    Subsingleton (cohomologyOn (unit Z) 1 (g ⁻¹ᵁ U)) := by
  have := Modification.contraction g
  let M := (g.higherDirectImage 1).obj (unit Z)
  obtain ⟨l, inj⟩ := ProperExcision.leray_injection (k := k) g _ van
  have := (cohomologyBaseLinearEquivOfIso k (contractionUnitIso g) 2).symm.toEquiv.subsingleton
  have h : Subsingleton Γ(M, ⊤) :=
    (inj.comp (cohomologyZeroBaseLinearEquiv k Y M).symm.injective).subsingleton
  have := sections_of_cover k M U V cover (zero_sections_below (zero_on_iso g _)
    (inf_le_right.trans (g.le_isoLocus_iff.mpr inferInstance))) h
  exact (g.higherDirectImageSectionsAddEquiv (unit Z) 1 aff).toEquiv.subsingleton

theorem RationalModifications.affine_chart (h : RationalModifications X)
    [IsIntegral Y] [IsNormalScheme Y] (π : Y ⟶ X) [IsModification π]
    (top : Subsingleton (Cohomology (unit Y) 2))
    (U V : Y.Opens) [Nonempty U] [Nonempty V] (cover : U ⊔ V = ⊤)
    (aff : IsAffineOpen U) [IsIntegral D] [IsNormalScheme D]
    (f : D ⟶ U.toScheme) [IsModification f] [IsIso (f ∣_ U.ι ⁻¹ᵁ V)] :
    Subsingleton (Cohomology (unit D) 1) := by
  apply h.chart_with π U V cover _ f
  intro Z _ _ g _ _ van
  exact chart_of_h2 k g U V cover aff van top

end Surfaces.Eff
