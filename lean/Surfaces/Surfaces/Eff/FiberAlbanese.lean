/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberCycle
public import Surfaces.Eff.ClosedFiber

/-! # Images of negative rulings in para-abelian varieties

Genus zero applies to each component over each closed point. Connectedness
and density of closed points then show that the entire image of the
surface is already the image of any one horizontal curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.IdealSheafData Scheme.Modules

variable {k l : Type u} [Field k] [Field l] {X B P : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {K F : SchemeWeilDivisor X}

theorem Linked.fiber_genus (conn : Linked h F) (th : h.SerreTheory K)
    (pos : ∀ i, 0 ≤ F i) (flat : ∀ i ∈ F.support, row h i F = 0) (neg : h.pairing F K < 0)
    {i} (hi : i ∈ F.support) : curveGenus k i = 0 := by
  let _ := curveOver k i
  have := h.prime_curve i
  have div := finrank_cohomology_zero_trivial_dvd_finrank_cohomology k
    (isField_of_universallyClosed k ((prime i).subscheme ↘ Spec (.of k)))
    (InvertibleSheaf.trivial (prime i).subscheme).obj 1
  by_contra ne
  exact (conn.genus_lt th pos flat neg hi).not_ge
    (Int.ofNat_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div))

theorem Linked.single_image (conn : Linked h F) {a : X ⟶ P}
    (single : ∀ i ∈ F.support, (Set.range (onPrime a i)).Subsingleton)
    (i j : F.support) : a i.val = a j.val := by
  have same (t : F.support) (x : X) (hx : x ∈ (prime t.val).support) : a t.val = a x := by
    have mem : x ∈ Set.range (prime t.val).subschemeι := by rw [range_subschemeι]; exact hx
    obtain ⟨y, rfl⟩ := mem
    apply single t t.property
    · refine ⟨genericPoint _, ?_⟩
      simp only [onPrime, Scheme.Hom.comp_apply, prime,
        subschemeι_genericPoint_vanishingIdeal_closure_singleton]
    exact Set.mem_range_self y
  induction conn i j with
  | refl => rfl
  | @tail s t _ edge ih =>
    rw [ih]
    by_cases eq : s = t
    · rw [eq]
    obtain ⟨x, hxt⟩ := (h.entry_incidence (Subtype.val_injective.ne eq)).2.2.mp edge
    have hxs := (LinearSystem.prime_mem s.val _).mpr (specializes_prime _ x)
    exact (same s _ hxs).trans (same t _ hxt).symm

variable [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B]
  {g : X ⟶ B} [IsDominant g] (base : g ≫ B ↘ Spec (.of k) = X ↘ Spec (.of k))
  (th : h.SerreTheory K) (neg : fiberDegree g K < 0) {a : X ⟶ P}
  {π : P ⟶ Spec (.of l)} (pa : ParaAbelian l π) (v : Spec (.of k) ⟶ Spec (.of l))
  (comm : a ≫ π = (X ↘ Spec (.of k)) ≫ v)

include base th neg pa comm in
theorem fiber_constant {b : B} (cl : IsClosed {b}) (conn : _root_.IsPreconnected (g ⁻¹' {b}))
    {x y : X} (hx : g x = b) (hy : g y = b) : a x = a y := by
  obtain ⟨F, M, rep, deg, pos, supp, linked, cover⟩ := closed_fiber h cl conn
  have flat (i) (hi : i ∈ F.support) : row h i F = 0 :=
    flat_vertical h base (((supp i).mp hi).symm ▸ cl) rep
  have kneg : h.pairing F K < 0 := by
    rw [h.pairing_comm, fiber_pairing h base rep, deg]
    exact mul_neg_of_neg_of_pos neg (Int.natCast_pos.mpr (Nat.pos_of_ne_zero
      ((B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl)))
  have single (i) (hi : i ∈ F.support) : (Set.range (onPrime a i)).Subsingleton :=
    of_not_not fun nc ↦ (linked.genus_lt th pos flat kneg hi).not_ge
      (genus_lower h pa v comm nc)
  have same (z : X) (hz : g z = b) : ∃ i : F.support, a z = a i.val := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover ▸ (show z ∈ g ⁻¹' {b} from hz))
    rw [← range_subschemeι] at hi
    obtain ⟨w, rfl⟩ := hi
    refine ⟨i, single i i.property (Set.mem_range_self (f := ⇑(onPrime a i.val)) w)
      ⟨genericPoint _, ?_⟩⟩
    simp only [onPrime, Scheme.Hom.comp_apply, prime,
      subschemeι_genericPoint_vanishingIdeal_closure_singleton]
  obtain ⟨i, hi⟩ := same x hx
  obtain ⟨j, hj⟩ := same y hy
  exact hi.trans ((linked.single_image single i j).trans hj.symm)

include base th neg pa comm in
theorem horizontal_range [UniversallyClosed a]
    (conn : ∀ b : B, IsClosed {b} → _root_.IsPreconnected (g ⁻¹' {b}))
    {i : CodimensionOnePoint X} (dom : IsDominant (onPrime g i)) :
    Set.range (onPrime a i) = Set.range a := by
  have := h.proper
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  let _ := curveOver k i
  have := h.prime_curve i
  have := over_curve_proper (onPrime g i) (k := k) (by rw [onPrime, Category.assoc, base]; rfl)
  have : IsProper (g ≫ B ↘ Spec (.of k)) := by rw [base]; infer_instance
  have := IsProper.of_comp g (B ↘ Spec (.of k))
  have sub : closedPoints X ⊆ a ⁻¹' Set.range (onPrime a i) := by
    intro x hx
    have cl : IsClosed {g x} := by simpa using g.isClosedMap _ (mem_closedPoints_iff.mp hx)
    obtain ⟨y, hy⟩ := (onPrime g i).surjective (g x)
    exact ⟨y, fiber_constant base th neg pa v comm cl (conn _ cl) hy rfl⟩
  have dens := closure_minimal sub ((onPrime a i).isClosedMap.isClosed_range.preimage a.continuous)
  rw [closure_closedPoints] at dens
  refine Set.Subset.antisymm ?_ (Set.range_subset_iff.mpr fun x ↦ dens (Set.mem_univ x))
  rintro _ ⟨x, rfl⟩
  exact ⟨(prime i).subschemeι x, rfl⟩

end Surfaces.Eff
