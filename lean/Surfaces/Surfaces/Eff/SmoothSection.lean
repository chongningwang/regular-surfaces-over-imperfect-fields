/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveExtension
public import Surfaces.Eff.Sections
public import Surfaces.Eff.RuledBound

/-! # Smooth genus-one sections

These arguments make no geometric reducedness assumption on the curve
or on the ambient regular surface.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules RegularSurface

variable {k F : Type u} [Field k] [Field F] {C P : Scheme.{u}} {π : P ⟶ Spec (.of k)}
  [C.Over (Spec (.of F))] [C.IsCurveOver F]

theorem ParaAbelian.genus_one_smooth (pa : ParaAbelian k π)
    (v : Spec (.of F) ⟶ Spec (.of k)) {a : C ⟶ P}
    (over : a ≫ π = (C ↘ Spec (.of F)) ≫ v) (nc : ¬ (Set.range a).Subsingleton)
    (one : Scheme.genus F C = 1)
    (c : Function.Bijective (baseRingToGlobalSections F C)) :
    Smooth (C ↘ Spec (.of F)) := by
  have := pa.genus_one_regular v over nc one
  have red : GeometricallyReduced (C ↘ Spec (.of F)) := by
    rcases CharP.exists' F with zero | ⟨p, prime, _⟩
    · exact geometricallyReduced_of_perfectField _
    by_contra bad
    obtain ⟨K, field, alg, fin, _, nr⟩ := Canonical.finite_obstruction prime.out.one_lt bad
    have := pa.finite_extend_normal v over nc one c K _ le_rfl
    exact nr (extend_reduced_iff.mp inferInstance)
  let L := AlgebraicClosure F
  have := extend_irreducible L c
  have := pullback_of_geometrically red.geometrically_isReduced L (Spec.algebraMap F L)
  have : IsIntegral (Extend F L C) := isIntegral_of_irreducibleSpace_of_isReduced _
  let _ := Extend.over F L C
  obtain ⟨curve, _, _, reg⟩ := pa.extend_one v over nc one c L
  have sm : Smooth (Extend.base F L C) := Scheme.Hom.smooth_of_isRegularLocalRing_stalk _
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (Extend.square F L C).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ sm

variable {S X : Scheme.{u}} [S.Over (Spec (.of F))] [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {s : RegularSurface F S} {K : SchemeWeilDivisor S}
  (r : NegativeRuling F S K) (v : Spec (.of F) ⟶ Spec (.of k))
  {q : S ⟶ X} [Surjective q] [UniversallyClosed q]
  (comm : q ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ v)

include h comm in
theorem NegativeRuling.smooth_section (nt : ¬ TrivialAlbanese k X) (th : s.SerreTheory K)
    {i : CodimensionOnePoint S} (one : horizontalDegree (onPrime r.g i) = 1)
    (gen : (curveGenus F i : ℤ) = weight F i) :
    let _ := curveOver F i
    Smooth ((prime i).subscheme ↘ Spec (.of F)) := by
  intro _
  have := h.integral
  have := s.prime_curve i
  obtain ⟨_, _, a, pa, ha, nc⟩ := (nonconstant_iff h.constants).mp nt
  have dom := horizontal_dominant (one.symm ▸ Nat.one_pos : 0 < horizontalDegree (onPrime r.g i))
  exact pa.genus_one_smooth v (a := onPrime (q ≫ a) i) (by
    rw [onPrime, Category.assoc, Category.assoc, ha, comm, ← Category.assoc]
    rfl) ((r.images h v comm th pa ha nc).2 i dom)
    (section_genus s r.base one gen) (section_constants s r.base one)

end Surfaces.Eff
