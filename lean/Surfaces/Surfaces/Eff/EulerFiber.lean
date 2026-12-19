/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CartierInduction
public import Surfaces.Eff.DirectImage
public import Surfaces.Eff.RulingBase
public import Surfaces.Eff.FiberCohomology
public import Surfaces.Eff.GenericFiber
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-! # Euler characteristic of closed fibers

Compute the ideal sheaf's Euler characteristic by Riemann–Roch.
A closed point may have a nontrivial residue field. The field degree
appears on both sides of the equality of cohomology ranks.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

variable {k : Type u} [Field k] {X Y B : Scheme.{u}} [X.Over (Spec (.of k))]
  {I : X.IdealSheafData} {K : SchemeWeilDivisor X}

theorem cartier_chi (h : RegularSurface k X) (e : I.IsEffectiveCartier)
    (eq : chi k (mk e.toInvertibleSheaf) = chi k (1 : LineBundleClass X)) :
    Module.finrank k (Cohomology I.pushforwardSubscheme 1) =
      Module.finrank k (Cohomology I.pushforwardSubscheme 0) := by
  have van := cartier_vanish h e
  have δ : cohomologyδBaseLinear k X I.shortExact_toPushforwardSubscheme 2 3 rfl = 0 :=
    LinearMap.ext fun x ↦ by
      have z : x = 0 := @Subsingleton.elim _ van x 0
      rw [z, map_zero, LinearMap.zero_apply]
  have fin (i : ℕ) (_ : i < 3) (_ : 0 < i) :
      Module.Finite k (Cohomology I.sheaf i) := by
    rw [← e.toInvertibleSheaf_obj]
    exact h.coherent_finite _ _
  have seq := eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k I.shortExact_toPushforwardSubscheme
    2 fin (fun i _ ↦ h.coherent_finite (unit X) i) δ
  change Scheme.Modules.eulerCharBelow k X (unit X) 3 =
    Scheme.Modules.eulerCharBelow k X I.sheaf 3 +
    Scheme.Modules.eulerCharBelow k X I.pushforwardSubscheme 3 at seq
  have u : (InvertibleSheaf.trivial X).obj ≅ unit X := InvertibleSheaf.trivialObjIsoUnit X
  rw [← e.toInvertibleSheaf_obj, ← eulerCharBelow_mk,
    ← eulerCharBelow_congr k u,
    ← eulerCharBelow_mk, mk_trivial, Scheme.Modules.eulerCharBelow_succ k I.pushforwardSubscheme 2,
    Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero,
    Scheme.Modules.eulerCharBelow_two] at seq
  unfold chi at eq
  omega

theorem closed_chi [Y.Over (Spec (.of k))] (h : RegularSurface k X)
    (f : Y ⟶ X) [IsClosedImmersion f] [f.IsOver (Spec (.of k))]
    (e : f.ker.IsEffectiveCartier)
    (eq : chi k (mk e.toInvertibleSheaf) = chi k (1 : LineBundleClass X)) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 1) =
      Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 0) := by
  have iso := contraction_pushforward f.toImage f.imageι
  rw [f.toImage_imageι] at iso
  obtain ⟨a⟩ := iso
  have rank (n : ℕ) :
      Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj n) =
        Module.finrank k (Cohomology f.ker.pushforwardSubscheme n) := by
    have u : (InvertibleSheaf.trivial Y).obj ≅ unit Y := InvertibleSheaf.trivialObjIsoUnit Y
    rw [finrank_cohomology_congr k u,
      ← (f.cohomologyPushforwardBaseLinearEquiv k (unit Y) n).finrank_eq]
    exact finrank_cohomology_congr k a n
  rw [rank 1, rank 0]
  exact cartier_chi h e eq

theorem closed_point_ker {j : CodimensionOnePoint B} (cl : IsClosed {(j : B)}) :
    (B.fromSpecResidueField j).ker = prime j := by
  have := isClosed_singleton_iff_isClosedImmersion.mp cl
  refine le_antisymm ?_ (vanishingIdeal_le_ker_of_range_subset _ ?_)
  · rw [prime, ← le_support_iff_le_vanishingIdeal]
    change closure {(j : B)} ⊆ ((B.fromSpecResidueField j).ker.support : Set B)
    rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]
  · rw [Scheme.range_fromSpecResidueField]
    exact subset_closure

theorem CurveBase.fiber_chi (r : CurveBase k X) (h : RegularSurface k X)
    (th : h.SerreTheory K) (num : NumTrivial k X (h.line K))
    (b : r.B) (cl : IsClosed {b}) : fiberH r.g 1 b = fiberH r.g 0 b := by
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := h.factorial
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let j : CodimensionOnePoint r.B := ⟨b, closed_codim k cl⟩
  let f := r.g.fiberι b
  let W := r.g.fiber b
  let F := ↥(r.B.residueField b)
  let _ := r.g.fiberOverSpecResidueField b
  let _ : W.Over (Spec (.of k)) := ⟨f ≫ X ↘ Spec (.of k)⟩
  have : f.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := isClosed_singleton_iff_isClosedImmersion.mp cl
  have sq : IsPullback f (W ↘ Spec (.of F)) r.g (r.B.fromSpecResidueField b) :=
    IsPullback.of_hasPullback _ _
  have : IsClosedImmersion f := MorphismProperty.of_isPullback sq.flip inferInstance
  have comp : (W ↘ Spec (.of F)) ≫ Spec.algebraMap k F = W ↘ Spec (.of k) := by
    refine (congrArg ((W ↘ Spec (.of F)) ≫ ·) (r.B.fromSpecResidueField_comp_over k b).symm).trans
      ?_
    rw [← Category.assoc, ← sq.w, Category.assoc]
    exact congrArg (f ≫ ·) r.base
  have pos := (r.B ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed cl
  rw [Scheme.Hom.residueDegree_eq_finrank, ← Scheme.residueFieldBaseAlgebra_eq_compHom k] at pos
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero pos)
  unfold fiberH
  rw [← finrank_cohomology_eq_finrank_mul comp, ← finrank_cohomology_eq_finrank_mul comp]
  have ker : f.ker = (prime j).comap r.g := by
    rw [ker_eq_comap_of_isPullback _ sq]
    exact congrArg (·.comap r.g) (closed_point_ker (j := j) cl)
  obtain ⟨c, -⟩ := closed_cartier k j
  have e : f.ker.IsEffectiveCartier := by
    rw [ker]
    have := valuation_stalk k r.B
    have := r.g.flat_of_isDominant_of_valuationRing
    exact c.comap r.g
  apply closed_chi h f e
  have rep : LineBundleClass.mk e.toInvertibleSheaf =
      LineBundleClass.pullback r.g (LineBundleClass.mk c.toInvertibleSheaf) := by
    generalize f.ker = J at ker e
    subst J
    exact (c.pullback_mk_toInvertibleSheaf e).symm
  obtain ⟨D, hd⟩ := h.line_surjective (LineBundleClass.mk e.toInvertibleSheaf)
  rw [← hd] at rep ⊢
  have rr := h.riemannRoch th.bounds th.dual D
  rw [map_sub, h.pairing_comm D K, numTrivial_pair h num,
    fiber_pairing h r.base rep, r.vertical h rep, zero_mul] at rr
  omega

end Surfaces.Eff
