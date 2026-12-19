/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Frobenius.Stalk

/-! # Global p-Cartier divisors for dominant height-one maps to a regular surface -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SchemeWeilDivisor TopologicalSpace Opposite

namespace Surfaces.Red.Frobenius

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
  {k : Type u} [Field k] [Y.Over (Spec (.of k))] {p : ℕ}

omit [IsNormalScheme X] in
/-- The bad orders form a finite set. Removing their closures gives an open
neighborhood of the point on which the rational function is a local equation. -/
theorem of_germs (D : SchemeWeilDivisor X)
    (germs : ∀ x : X, ∃ g : Additive X.functionFieldˣ,
      ∀ y : CodimensionOnePoint X, (y : X) ⤳ x → orderAt y g = D y) :
    IsLocallyPrincipal D := by
  apply isLocallyPrincipal_iff.mpr
  intro x
  obtain ⟨g, hg⟩ := germs x
  let bad := {y : CodimensionOnePoint X | orderAt y g ≠ D y}
  have finite : bad.Finite := by
    refine ((finite_support_orderAt g).union D.support.finite_toSet).subset ?_
    intro y hy
    by_cases zero : orderAt y g = 0
    · exact Or.inr (Finsupp.mem_support_iff.mpr fun e ↦ hy (zero.trans e.symm))
    exact Or.inl zero
  let Z := ⋃ y ∈ bad, closure {(y : X)}
  have closed : IsClosed Z := Set.Finite.isClosed_biUnion finite fun _ _ ↦ isClosed_closure
  refine ⟨⟨Zᶜ, closed.isOpen_compl⟩, ?_, g, fun y hy ↦ ?_⟩
  · intro hx
    obtain ⟨y, hb, mem⟩ := Set.mem_iUnion₂.mp hx
    exact hb (hg y (specializes_iff_mem_closure.mpr mem))
  · by_contra hn
    exact hy (Set.mem_iUnion₂.mpr ⟨y, Ne.symm hn, subset_closure rfl⟩)

/-- Normality makes the ratios of the equations units on double intersections.
Gluing their classes gives a global Cartier divisor with the specified Weil cycle. -/
theorem glue {D : SchemeWeilDivisor X} (localD : IsLocallyPrincipal D) :
    ∃! E : Scheme.CartierDivisor X, E.toWeilDivisor = D := by
  choose U hx g hg using isLocallyPrincipal_iff.mp localD
  have ne : ∀ x, Nonempty (U x) := fun x ↦ ⟨⟨x, hx x⟩⟩
  let s : ∀ x, ((Scheme.cartierDivisorSheaf X).obj.obj (op (U x)) : Type u) :=
    fun x ↦ Scheme.rationalUnitClass X (U x) (g x)
  have comp : TopCat.Presheaf.IsCompatible (Scheme.cartierDivisorSheaf X).obj U s := by
    intro x z
    have : Nonempty (U x ⊓ U z : X.Opens) :=
      ⟨⟨genericPoint X, Scheme.genericPoint_mem (U x), Scheme.genericPoint_mem (U z)⟩⟩
    change s x |_ (U x ⊓ U z) = s z |_ (U x ⊓ U z)
    exact (Scheme.rationalUnitClass_restrict X inf_le_left _).trans
      ((rationalUnitClass_eq_of_forall_orderAt_eq (U := U x ⊓ U z) (fun _ _ ↦ inferInstance)
        (fun y hy ↦ (hg x y hy.1).symm.trans (hg z y hy.2))).trans
          (Scheme.rationalUnitClass_restrict X inf_le_right _).symm)
  obtain ⟨E, res, -⟩ := (Scheme.cartierDivisorSheaf X).existsUnique_gluing' U ⊤
    (fun _ ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩) s comp
  have eq : Scheme.CartierDivisor.toWeilDivisorHom (X := X) E = D := by
    rw [Scheme.CartierDivisor.toWeilDivisorHom_apply]
    refine WeilDivisor.ext fun y ↦ ?_
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor, hg y y (hx y)]
    exact Scheme.CartierDivisor.orderAt_eq_of_restrict_eq_rationalUnitClass E y (U y)
      (hx y) (g y) (res y)
  rw [Scheme.CartierDivisor.toWeilDivisorHom_apply] at eq
  refine ⟨E, eq, fun E' eq' ↦ Scheme.CartierDivisor.toWeilDivisorHom_injective ?_⟩
  rw [Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply,
    eq', eq]

/-- Every Weil divisor has Cartier index dividing p. Height one is imposed on
the stalk maps, and the base surface is regular over an arbitrary field. -/
theorem p_cartier (h : RegularSurface k Y) (f : X ⟶ Y) [IsDominant f]
    (hp : 0 < p) (height : ∀ x, HeightOne p (f.stalkMap x).hom)
    (D : SchemeWeilDivisor X) :
    ∃! E : Scheme.CartierDivisor X, E.toWeilDivisor = p • D := by
  have := h.integral
  have := h.factorial
  have prime (t : CodimensionOnePoint X) :
      IsLocallyPrincipal (Finsupp.single t (p : ℤ) : SchemeWeilDivisor X) := by
    apply of_germs
    intro x
    by_cases sp : (t : X) ⤳ x
    · exact local_orders t sp (f.stalkMap x).hom (f.stalkMap_injective_of_isDominant x)
        hp (height x)
    refine ⟨0, fun y hy ↦ ?_⟩
    have ne : y ≠ t := by rintro rfl; exact sp hy
    rw [map_zero, Finsupp.single_eq_of_ne ne]
  apply glue
  apply mem_locallyPrincipalSubgroup.mp
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E ih jh => rw [smul_add]; exact add_mem ih jh
  | single t n =>
    have eq : p • (Finsupp.single t n : SchemeWeilDivisor X) =
        n • Finsupp.single t (p : ℤ) := by
      rw [Finsupp.smul_single, Finsupp.smul_single, nsmul_eq_mul, smul_eq_mul, mul_comm]
    rw [eq]
    exact (locallyPrincipalSubgroup X).zsmul_mem (mem_locallyPrincipalSubgroup.mpr (prime t)) n

end Surfaces.Red.Frobenius
