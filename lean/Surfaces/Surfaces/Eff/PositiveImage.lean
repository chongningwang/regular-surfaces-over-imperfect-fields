/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SurfaceProgram
public import Surfaces.Eff.Dichotomy

/-! # Curves on an endpoint of numerical rank one

If a morphism takes the generic point of a curve to a closed point, an
affine neighborhood of the image pulls back to an open containing every
codimension-one point. Hartogs extension and exact constants then force
the whole image to be a point.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
  {A : Model k}

/-- Regular functions on a large open are zero or units. -/
theorem unit_or_zero (h : RegularSurface k X) {U : X.Opens} [Nonempty U]
    (big : ∀ i : CodimensionOnePoint X, (i : X) ∈ U) (s : Γ(X, U)) :
    IsUnit s ∨ s = 0 := by
  have := h.integral
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨a, ha⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (U := ⊤) (fun _ _ ↦ inferInstance) (fun i _ ↦ Scheme.ord_germToFunctionField_nonneg s (big i))
  let j := homOfLE (le_top : U ≤ ⊤)
  have eq : X.presheaf.map j.op a = s := X.germToFunctionField_injective U
    ((X.presheaf.germ_res_apply j (genericPoint X) (Scheme.genericPoint_mem U) a).trans ha)
  obtain ⟨r, hr⟩ := h.constants.surjective a
  rw [← eq, ← hr]
  rcases eq_or_ne r 0 with rfl | ne
  · right
    rw [map_zero, map_zero]
  exact .inl (((isUnit_iff_ne_zero.mpr ne).map _).map (X.presheaf.map j.op).hom)

theorem constant_large (h : RegularSurface k X) (f : X ⟶ P)
    {U : P.Opens} (aff : IsAffineOpen U) (big : ∀ i : CodimensionOnePoint X, f i ∈ U)
    {x : X} (hx : f x ∈ U) (cl : IsClosed {f x}) : (Set.range f).Subsingleton := by
  have := h.integral
  have : Nonempty (f ⁻¹ᵁ U) := ⟨x, hx⟩
  have hg : f (genericPoint X) ∈ U := (genericPoint_specializes x).map f.continuous |>.mem_open
    U.isOpen hx
  have sp : f x ⤳ f (genericPoint X) := by
    rw [specializes_iff_forall_open]
    intro V hV hv
    obtain ⟨a, le, mem⟩ := aff.exists_basicOpen_le (V := ⟨V, hV⟩) ⟨_, hv⟩ hg
    apply le
    change x ∈ f ⁻¹ᵁ P.basicOpen a
    change genericPoint X ∈ f ⁻¹ᵁ P.basicOpen a at mem
    rw [Scheme.preimage_basicOpen] at mem ⊢
    rcases unit_or_zero h (U := f ⁻¹ᵁ U) big (f.app U a) with u | z
    · exact (X.mem_basicOpen _ x hx).mpr (u.map (X.presheaf.germ _ x hx).hom)
    rw [z, X.basicOpen_zero] at mem
    exact False.elim mem
  have he (y : X) : f y = f x :=
    ((genericPoint_specializes y).map f.continuous).mem_closed cl (sp.mem_closed cl rfl)
  rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
  exact (he y).trans (he z).symm

theorem PositiveEnd.meet (pt : PositiveEnd A) (i j : CodimensionOnePoint A.X) :
    ∃ x ∈ (prime i).support, x ∈ (prime j).support := by
  by_contra! disj
  have zero := entry_zero A.regular disj
  have r := pt.rank (primeDiv i) (primeDiv j) (primeDiv j)
  simp only [primeDiv, A.regular.pairing_single, one_mul, zero, zero_mul] at r
  exact (mul_pos (pt.2.1 i) (pt.2.1 j)).ne' r

theorem PositiveEnd.nonconstant (pt : PositiveEnd A) {f : A.X ⟶ P}
    (nc : ¬ (Set.range f).Subsingleton) (i : CodimensionOnePoint A.X) :
    ¬ IsClosed {f i} := by
  intro cl
  obtain ⟨_, ⟨U, aff, rfl⟩, mem, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f i)) isOpen_univ
  refine nc (constant_large A.regular f aff (fun j ↦ ?_) mem cl)
  obtain ⟨x, hi, hj⟩ := pt.meet i j
  have e : f x = f i := (((LinearSystem.prime_mem i x).mp hi).map f.continuous).mem_closed cl rfl
  exact (((LinearSystem.prime_mem j x).mp hj).map f.continuous).mem_open U.isOpen (e ▸ mem)

end Surfaces.Eff
