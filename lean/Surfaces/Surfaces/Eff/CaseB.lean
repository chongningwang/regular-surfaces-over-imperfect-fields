/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlbaneseImage
public import Surfaces.Eff.SymbolNormal

/-! # Case B of effective nonvanishing

Apply the leading-coefficient calculation at the isolated
degree-one components of the resolved boundary and descend
the four ruling exponents through the two morphisms.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification Scheme.IdealSheafData

variable {F k : Type u} [Field F] [Field k] {S X Y : Scheme.{u}}
  [S.Over (Spec (.of F))] [X.Over (Spec (.of k))]
  [IsIntegral S] [IsNoetherian S] [IsNormalScheme S]
  {s : RegularSurface F S} {μ : S ⟶ Y} {K C : SchemeWeilDivisor S}
  {n p : ℕ} {ω : InvertibleSheaf X}

theorem NegativeRuling.jacobian_powers (r : NegativeRuling F S K)
    (J : MultiDerivation S.functionField n)
    (order : ∀ j : CodimensionOnePoint S, ¬ IsClosed {μ (j : S)} → JacobianOrder J j (C j))
    (smooth : ∀ i, horizontalDegree (onPrime r.g i) = 1 →
      (curveGenus F i : ℤ) = weight F i →
      let _ := curveOver F i
      Smooth ((prime i).subscheme ↘ Spec (.of F))) : SectionPowers s μ r.g C := by
  intro i m mult one genus square clear disj _
  let _ := curveOver F i
  have := s.prime_curve i
  have := section_iso s r.base one
  have := IsNormalScheme.of_isOpenImmersion (onPrime r.g i)
  have := smooth i one genus
  let T := (prime i).subscheme
  let a := (prime i).subschemeι
  let g : S ⟶ T := r.g ≫ inv (onPrime r.g i)
  have id : a ≫ g = 𝟙 T := by
    rw [show g = _ from rfl, ← Category.assoc]
    exact IsIso.hom_inv_id _
  have eq : normalLine s i
      = (LineBundleClass.mk (DivisorFrame.pulled (eff := s.cartier i)))⁻¹ := by
    rw [normalLine, primeDiv, s.line_prime, pullback_inv, pullback_mk]
  have pt : a (genericPoint T) = (i : S) :=
    subschemeι_genericPoint_vanishingIdeal_closure_singleton _
  have codim : Order.coheight (a (genericPoint T)) = 1 := by rw [pt]; exact i.property
  have o := order i clear.1
  rw [mult] at o
  rw [eq]
  refine symbol_normal_power (s.cartier i) codim g id (section_constants s r.base one)
    (section_genus s r.base one genus) ?_ J ?_ ?_
  · rw [← eq, normal_degree]
    exact square
  · exact (show (⟨_, codim⟩ : CodimensionOnePoint S) = i from Subtype.ext pt).symm ▸ o
  intro x l sp ne
  have il : i ≠ l := by rintro rfl; exact ne pt.symm
  have meet := (s.entry_incidence il).2.2.mpr
    ⟨x, (LinearSystem.prime_mem l (a x)).mpr sp⟩
  have pole := order l (fun hl ↦ meet.ne' (clear.2 l hl))
  rw [disj l il meet] at pole
  exact pole

variable [Fact p.Prime] [CharP k p]

theorem ResolvedChange.section_powers {h : RegularSurface k X} (m : ResolvedChange h p ω)
    (nt : ¬ TrivialAlbanese k X) (r : NegativeRuling m.b.F m.A.Y m.K) :
    let _ := m.A.regular.integral
    SectionPowers m.A.regular m.A.σ r.g (strict m.A.σ m.D) := by
  intro _
  have := m.A.regular.regularScheme
  have := m.A.regular.proper
  have := isNoetherian_of_finiteType (m.A.Y ↘ Spec (.of m.b.F))
  obtain ⟨_, J, order⟩ := m.jacobian
  exact r.jacobian_powers J order (fun _ ↦ r.smooth_section h m.b.v m.square nt m.cycle.theory)

theorem caseB_of_alternative (test : RootNormality k p)
    (th : ∀ (F : Type u) [Field F] [CharP F p], ResolutionTheory F)
    (alt : ∀ (F : Type u) [Field F] [CharP F p], NegativeAlternative F)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (nt : ¬ TrivialAlbanese k X) :
    (p = 2 ∧ mk ω ^ 12 = 1) ∨ (p = 3 ∧ mk ω ^ 6 = 1) := by
  obtain ⟨m⟩ := resolved_change test th h can num nn
  have := m.b.characteristic
  have := m.A.regular.integral
  have := h.integral
  have hp := (Fact.out (p := p.Prime)).one_lt
  obtain ⟨r⟩ := m.ruling (alt _) hp nt
  exact r.positive_bound h m.b.v m.square nt (m.b.Y ↘ Spec (.of m.b.F))
    (m.b.ample h) m.b.generic can num m.cycle hp (m.section_powers nt r)

/-- Eff, case B, using the surface program and the rank-one argument. -/
theorem caseB (th : SurfaceInputs.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (nt : ¬ TrivialAlbanese k X) :
    (p = 2 ∧ mk ω ^ 12 = 1) ∨ (p = 3 ∧ mk ω ^ 6 = 1) :=
  caseB_of_alternative (th.normality k) th.resolution th.alternative h can num nn nt

end Surfaces.Eff
