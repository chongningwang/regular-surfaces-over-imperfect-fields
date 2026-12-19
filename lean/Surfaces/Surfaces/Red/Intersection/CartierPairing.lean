/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Duality.Curve
public import Surfaces.Red.Intersection.Numerical
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-! # Intersection with Cartier subschemes and finite flat pullback -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Red.RegularSurface

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  (h : RegularSurface k X)

theorem line_sub (D E : SchemeWeilDivisor X) : h.line (D - E) = h.line D / h.line E := by
  have a := h.line_add (D - E) E
  rw [sub_add_cancel] at a
  rw [a, mul_div_cancel_right]

/-- The restriction sequence for an effective Cartier divisor with possible multiplicities. -/
theorem restrict_chi_cartier (bounds : CohomologyBounds k X) (I : X.IdealSheafData)
    (c : I.IsEffectiveCartier)
    (vanish : ∀ P : InvertibleSheaf I.subscheme, Subsingleton (Cohomology P.obj 2))
    (a : LineBundleClass X) :
    let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
    chi k a = chi k (a * LineBundleClass.mk c.toInvertibleSheaf) +
      LineBundleClass.eulerCharBelow k (LineBundleClass.pullback I.subschemeι a) 2 := by
  intro over
  obtain ⟨L, rfl⟩ := mk_surjective a
  let E := (InvertibleSheaf.toFixedRankOne X).obj L
  have hE : E.obj.obj = L.obj := by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj]
  let N := InvertibleSheaf.tensorProduct L c.toInvertibleSheaf
  let e : N.obj ≅ L.obj ⊗ I.sheaf :=
    InvertibleSheaf.tensorProductObjIso L c.toInvertibleSheaf ≪≫
      whiskerLeftIso L.obj (eqToIso c.toInvertibleSheaf_obj)
  let u : L.obj ⊗ SheafOfModules.unit X.ringCatSheaf ≅ L.obj :=
    eqToIso (congrArg (L.obj ⊗ ·) (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf).symm) ≪≫ ρ_ L.obj
  have ex := I.shortExact_tensor_toPushforwardSubscheme L.obj
  have fin₁ (i : ℕ) (hi : i < 3) (_ : 0 < i) :
      FiniteDimensional k (Cohomology (L.obj ⊗ I.sheaf) i) :=
    (finiteDimensional_cohomology_congr k e i).mp (bounds.finite N i hi)
  have fin₂ (i : ℕ) (hi : i < 3) :
      FiniteDimensional k (Cohomology (L.obj ⊗ SheafOfModules.unit X.ringCatSheaf) i) :=
    (finiteDimensional_cohomology_congr k u i).mpr (bounds.finite L i hi)
  let P := (InvertibleSheaf.pullback I.subschemeι).obj L
  have van := vanish P
  have ev := I.eulerCharBelow_tensor_pushforwardSubscheme k E.obj
  have ep : ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj).obj = P.obj := by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, hE, InvertibleSheaf.pullback_obj_obj]
  have v : Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) 2) := by
    rw [← hE]
    let eqv := cohomologyBaseLinearEquivOfIso k (I.tensorPushforwardSubschemeIso E.obj) 2
    have vv : Subsingleton (Cohomology
        ((Scheme.Modules.pushforward I.subschemeι).obj
          ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E.obj).obj) 2) := by
      rw [ep]
      exact (Scheme.Hom.cohomologyPushforwardBaseLinearEquiv I.subschemeι k
        P.obj 2).injective.subsingleton
    exact eqv.injective.subsingleton
  have δ : cohomologyδBaseLinear k X ex 2 3 rfl = 0 :=
    LinearMap.ext fun x ↦ by
      have vx : x = 0 := @Subsingleton.elim _ v x 0
      rw [vx, map_zero, LinearMap.zero_apply]
  have seq := eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k ex 2 fin₁ fin₂ δ
  change Scheme.Modules.eulerCharBelow k X (L.obj ⊗ SheafOfModules.unit X.ringCatSheaf) 3 =
    Scheme.Modules.eulerCharBelow k X (L.obj ⊗ I.sheaf) 3 +
    Scheme.Modules.eulerCharBelow k X (L.obj ⊗ I.pushforwardSubscheme) 3 at seq
  have ev' := ev 2
  rw [hE, ep] at ev'
  rw [eulerCharBelow_congr k u, eulerCharBelow_congr k e.symm,
    Scheme.Modules.eulerCharBelow_succ k (L.obj ⊗ I.pushforwardSubscheme) 2,
    Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero, ev'] at seq
  rw [chi, chi, ← mk_tensorProduct, pullback_mk, eulerCharBelow_mk, eulerCharBelow_mk,
    eulerCharBelow_mk]
  exact seq

/-- Taking the second difference of Euler characteristics permits a nonintegral curve. -/
theorem pairing_cartier (I : X.IdealSheafData) (c : I.IsEffectiveCartier)
    (vanish : ∀ P : InvertibleSheaf I.subscheme, Subsingleton (Cohomology P.obj 2))
    {E : SchemeWeilDivisor X} (rep : h.line E = (LineBundleClass.mk c.toInvertibleSheaf)⁻¹)
    (D : SchemeWeilDivisor X) :
    let _ : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
    h.pairing E D = intersectionNumber k I.subschemeι (h.line D) := by
  intro over
  have s := restrict_chi_cartier h.cohomologyBounds I c vanish (h.line D)
  have s₀ := restrict_chi_cartier h.cohomologyBounds I c vanish 1
  have e : h.line (-E) = LineBundleClass.mk c.toInvertibleSheaf := by
    rw [← zero_sub, h.line_sub, h.line_zero, rep, one_div, inv_inv]
  have rr := h.chi_pairing h.cohomologyBounds D (-E)
  rw [h.line_add, e, map_neg, LinearMap.neg_apply] at rr
  rw [one_mul, pullback_one] at s₀
  rw [intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub]
  omega

private theorem two_affines (t : CodimensionOnePoint X) (h : RegularSurface k X) :
    ∃ U V : (prime t).subscheme.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  let _ := curveOver k t
  let C := (prime t).subscheme
  have := h.prime_curve t
  have := Scheme.IsCurveOver.isNoetherian k C
  obtain ⟨_, _, f, _, hf⟩ := Coordinates.finite_map h
  let a := (prime t).subschemeι ≫ f
  obtain ⟨V, hv, mem, _⟩ := a.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver k
    (W := ⊤) (Set.finite_singleton (genericPoint C)) (Set.subset_univ _)
  have fin := TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
    (h.curveDim t).le V.isOpen.isClosed_compl (not_not.mpr (mem (Set.mem_singleton _)))
  obtain ⟨U, hu, hc, _⟩ := a.exists_isAffineOpen_superset_of_isAffineHom_isProjectiveOver k
    (W := ⊤) fin (Set.subset_univ _)
  exact ⟨U, V, hu, hv, top_unique fun x _ ↦ or_iff_not_imp_right.mpr fun hx ↦ hc hx⟩

section Tower

variable {l : Type u} [Field l] [Algebra k l] [Y.Over (Spec (.of l))]
  (r : RegularSurface l Y) (f : Y ⟶ X) [IsFinite f] [Flat f] {n : ℕ}

private theorem pairing_over_prime
    (base : (Y ↘ Spec (.of l)) ≫ Spec.algebraMap k l = f ≫ X ↘ Spec (.of k))
    (rank : ∀ x, f.finrank x = n) (t : CodimensionOnePoint X)
    {D : SchemeWeilDivisor X} {D' E' : SchemeWeilDivisor Y}
    (d : r.line D' = pullback f (h.line D))
    (e : r.line E' = pullback f (h.line (Finsupp.single t 1))) :
    (Module.finrank k l : ℤ) * r.pairing E' D' = n * h.pairing (Finsupp.single t 1) D := by
  let I := prime t
  let J := I.comap f
  let _ := curveOver k t
  let _ : J.subscheme.Over (Spec (.of l)) := ⟨J.subschemeι ≫ Y ↘ Spec (.of l)⟩
  let _ : J.subscheme.Over (Spec (.of k)) := ⟨(J.subschemeι ≫ f) ≫ X ↘ Spec (.of k)⟩
  have comp : (J.subscheme ↘ Spec (.of l)) ≫ Spec.algebraMap k l =
      J.subscheme ↘ Spec (.of k) := by
    change (J.subschemeι ≫ Y ↘ Spec (.of l)) ≫ _ = (J.subschemeι ≫ f) ≫ X ↘ Spec (.of k)
    rw [Category.assoc, base, Category.assoc]
  let j := subschemeMap J I f (I.le_map_comap f)
  have sq : IsPullback J.subschemeι j f I.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (by simp [j]) (by simp [J])
  have : IsFinite j := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have : Flat j := MorphismProperty.of_isPullback (P := @Flat) sq inferInstance
  have : j.IsOver (Spec (.of k)) := by
    constructor
    change j ≫ I.subschemeι ≫ X ↘ Spec (.of k) =
      (J.subschemeι ≫ f) ≫ X ↘ Spec (.of k)
    rw [← Category.assoc, sq.w]
  have rankj : ∀ x, j.finrank x = n := fun x ↦
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq x).trans (rank _)
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (h.curveDim t).le
  have := h.prime_curve t
  have := h.proper
  have := r.proper
  have : IsProper (J.subscheme ↘ Spec (.of l)) :=
    inferInstanceAs (IsProper (J.subschemeι ≫ Y ↘ Spec (.of l)))
  have : (J.subschemeι ≫ f).IsOver (Spec (.of k)) := ⟨rfl⟩
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have fin (i : ℕ) :
      FiniteDimensional k (Cohomology (InvertibleSheaf.trivial J.subscheme).obj i) := by
    apply ((J.subschemeι ≫ f).moduleFinite_cohomology_pushforward_iff_of_isAffineHom k _ i).mp
    exact h.coherent_finite _ i
  have := finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
    k (X := I.subscheme) (h.curveDim t).le
  have vanish (P : InvertibleSheaf J.subscheme) : Subsingleton (Cohomology P.obj 2) := by
    obtain ⟨U, V, hu, hv, cov⟩ := two_affines t h
    refine subsingleton_cohomology_of_two_le_of_isSeparated (R := l)
      ⟨_, _, hu.preimage j, hv.preimage j, ?_⟩ P.obj 2 le_rfl
    rw [← Scheme.Hom.preimage_sup, cov, Scheme.Hom.preimage_top]
  let c := (h.cartier t).comap f
  rw [h.line_prime, pullback_inv, (h.cartier t).pullback_mk_toInvertibleSheaf c] at e
  rw [r.pairing_cartier J c vanish e, d, h.pairing_eq_degree,
    ← intersectionNumber_eq_finrank_mul J.subschemeι comp]
  exact intersectionNumber_pullback_of_finrank_eq k j I.subschemeι rankj f sq.w (h.line D)

/-- Finite flat projection over different fields of constants. Restricting scalars
on the covering surface multiplies its intersection numbers by the field degree. -/
theorem pairing_pullback_tower
    (base : (Y ↘ Spec (.of l)) ≫ Spec.algebraMap k l = f ≫ X ↘ Spec (.of k))
    (rank : ∀ x, f.finrank x = n)
    {D E : SchemeWeilDivisor X} {D' E' : SchemeWeilDivisor Y}
    (d : r.line D' = pullback f (h.line D)) (e : r.line E' = pullback f (h.line E)) :
    (Module.finrank k l : ℤ) * r.pairing E' D' = n * h.pairing E D := by
  obtain ⟨T, ht⟩ := h.numerical_pullback r f
  let F := (r.pairing.range.subtype.comp (T.comp h.pairing.rangeRestrict)).flip D'
  have eval (U : SchemeWeilDivisor X) (V : SchemeWeilDivisor Y)
      (rep : r.line V = pullback f (h.line U)) : F U = r.pairing V D' := by
    change (T (h.pairing.rangeRestrict U)).val D' = _
    rw [ht U V rep]
    rfl
  have law : Module.finrank k l • F = n • h.pairing.flip D := by
    ext t
    obtain ⟨V, rep⟩ := r.line_surjective (pullback f (h.line (Finsupp.single t 1)))
    change (Module.finrank k l • F) (Finsupp.single t 1) =
      (n • h.pairing.flip D) (Finsupp.single t 1)
    simp only [LinearMap.smul_apply, nsmul_eq_mul, eval _ V rep]
    exact h.pairing_over_prime r f base rank t d rep
  have result := LinearMap.congr_fun law E
  simp only [LinearMap.smul_apply, nsmul_eq_mul, eval E E' e] at result
  exact result

end Tower

variable [Y.Over (Spec (.of k))] (r : RegularSurface k Y)
  (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {n : ℕ}

/-- Simultaneous pullback scales the full surface intersection form by the rank.
No integrality or reducedness of the inverse images of prime curves is required. -/
theorem pairing_pullback_finite_flat (rank : ∀ x, f.finrank x = n)
    {D E : SchemeWeilDivisor X} {D' E' : SchemeWeilDivisor Y}
    (d : r.line D' = pullback f (h.line D)) (e : r.line E' = pullback f (h.line E)) :
    r.pairing E' D' = n * h.pairing E D := by
  have base : (Y ↘ Spec (.of k)) ≫ Spec.algebraMap k k = f ≫ X ↘ Spec (.of k) := by
    rw [HomIsOver.comp_over]
    change (Y ↘ Spec (.of k)) ≫ Spec.map (𝟙 (CommRingCat.of k)) = _
    rw [Spec.map_id, Category.comp_id]
  simpa only [Module.finrank_self, Nat.cast_one, one_mul] using
    h.pairing_pullback_tower r f base rank d e

end Surfaces.Red.RegularSurface
