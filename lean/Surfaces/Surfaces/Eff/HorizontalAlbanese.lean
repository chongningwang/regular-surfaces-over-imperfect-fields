/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PrimeTransform
public import Surfaces.Eff.CurveGenus

/-! # Horizontal curves and the Albanese map

If a map factors through a ruling and is nonconstant, it is nonconstant
on every horizontal curve. We apply this on both regular surfaces.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface AlgebraicGeometry.Scheme.IdealSheafData

variable {k F : Type u} [Field k] [Field F] {X Y S B P : Scheme.{u}}
  {i : CodimensionOnePoint S}

theorem specializes_prime (i : CodimensionOnePoint S) (x : (prime i).subscheme) :
    (i : S) ⤳ (prime i).subschemeι x := by
  rw [← LinearSystem.prime_mem]
  change _ ∈ ((prime i).support : Set S)
  rw [← range_subschemeι]
  exact Set.mem_range_self x

theorem not_closed_image {μ : S ⟶ Y} {a : Y ⟶ P}
    (nc : ¬ (Set.range (onPrime (μ ≫ a) i)).Subsingleton) : ¬ IsClosed {μ (i : S)} := by
  intro cl
  have eq (x : (prime i).subscheme) : μ ((prime i).subschemeι x) = μ i :=
    ((specializes_prime i x).map μ.continuous).mem_closed cl rfl
  apply nc
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact congrArg a ((eq x).trans (eq y).symm)

theorem nonconstant_image_prime {q : S ⟶ X} {a : X ⟶ P} {j : CodimensionOnePoint X}
    (eq : q i = j) (nc : ¬ (Set.range (onPrime (q ≫ a) i)).Subsingleton) :
    ¬ (Set.range (onPrime a j)).Subsingleton := by
  intro sub
  have lift (x : (prime i).subscheme) :
      onPrime (q ≫ a) i x ∈ Set.range (onPrime a j) := by
    have mem : q ((prime i).subschemeι x) ∈ Set.range (prime j).subschemeι := by
      rw [range_subschemeι]
      exact (LinearSystem.prime_mem j _).mpr (eq ▸ (specializes_prime i x).map q.continuous)
    obtain ⟨y, hy⟩ := mem
    exact ⟨y, congrArg a hy⟩
  apply nc
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact sub (lift x) (lift y)

variable [S.Over (Spec (.of F))] (r : RegularSurface F S)
  [B.Over (Spec (.of F))] [B.IsCurveOver F] {g : S ⟶ B}
  (base : g ≫ B ↘ Spec (.of F) = S ↘ Spec (.of F))

include r base in
theorem horizontal_nonconstant {d : S ⟶ P} {b : B ⟶ P} (fac : g ≫ b = d)
    (nc : ¬ (Set.range d).Subsingleton) (dom : IsDominant (onPrime g i)) :
    ¬ (Set.range (onPrime d i)).Subsingleton := by
  let _ := curveOver F i
  have := r.prime_curve i
  have := over_curve_proper (onPrime g i) (k := F) (by rw [onPrime, Category.assoc, base]; rfl)
  have : Surjective (onPrime g i) := inferInstance
  have nb : ¬ (Set.range b).Subsingleton := by
    intro sub
    apply nc
    rw [← fac]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact sub (Set.mem_range_self (g x)) (Set.mem_range_self (g y))
  rw [← fac, onPrime, ← Category.assoc, range_comp_subsingleton]
  exact nb

variable [X.Over (Spec (.of k))] (h : RegularSurface k X)
  [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
  (β : Y ⟶ Spec (.of F)) [LocallyOfFiniteType β] {μ : S ⟶ Y} [IsModification μ]
  {f : Y ⟶ X} [IsDominant f] (homeo : IsHomeomorph f)

include h β homeo in
theorem horizontal_geometry {ω : InvertibleSheaf X} (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (v : Spec (.of F) ⟶ Spec (.of k)) [IsIntegralHom v]
    (comm : (μ ≫ f) ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ v)
    {π : P ⟶ Spec (.of k)} (pa : ParaAbelian k π) {a : X ⟶ P}
    (ha : a ≫ π = X ↘ Spec (.of k))
    (nc : ¬ (Set.range (onPrime ((μ ≫ f) ≫ a) i)).Subsingleton) :
    weight F i ≤ (curveGenus F i : ℤ) ∧ Nonempty (TotalTransform r μ i) := by
  have nm := nc
  rw [Category.assoc] at nm
  have n := not_closed_image nm
  obtain ⟨j, eq⟩ := prime_downstairs r β μ homeo n
  have gj := genus_lower h pa (𝟙 _) (ha.trans (Category.comp_id _).symm)
    (nonconstant_image_prime eq nc)
  exact ⟨genus_lower r pa v (by rw [Category.assoc, ha, comm]) nc,
    total_transform h r β μ homeo v comm n eq (nonnegative_square h can num gj)⟩

end Surfaces.Eff
