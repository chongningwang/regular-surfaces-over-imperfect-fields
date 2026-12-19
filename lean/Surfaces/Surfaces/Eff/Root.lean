/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RootFactor
public import Surfaces.Eff.Descent
public import Surfaces.Red.Models.Projective.ProjectiveImage

/-! # The first normalized change over the root field

Use the Frobenius presentation of the root extension. The reverse map supplies
both exact constants and the comparison of Albanese dimensions.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))]

theorem descend_constants [IsIntegral X] [IsIntegral Y] (g : X ⟶ Y) [IsDominant g]
    (hg : g ≫ (Y ↘ Spec (.of k)) = X ↘ Spec (.of k))
    (c : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k X)) :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections k Y) := by
  refine ⟨(Scheme.Modules.baseRingToGlobalSections k Y).injective, fun b ↦ ?_⟩
  obtain ⟨a, ha⟩ := c.2 (g.appTop b)
  have inj : Function.Injective g.appTop := by
    change Function.Injective (g.app ⊤)
    rw [Scheme.Hom.app_eq_appLE]
    exact g.appLE_injective_of_isDominant ⊤ _ le_rfl
  refine ⟨a, inj ?_⟩
  rw [Scheme.Modules.baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, hg, ← Scheme.Modules.baseRingToGlobalSections_apply]
  exact ha

variable (k X) (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The normalization of the reduction of the first Frobenius base change. -/
abbrev Root :=
  NormalizedChange k (frobeniusBase k p) (X ↘ Spec (.of k))

namespace Root

noncomputable section

variable {k X p} (N : Root k X p)

abbrev base := N.π ≫ pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p)

abbrev over : N.Y.Over (Spec (.of k)) := ⟨N.base⟩

abbrev map := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (frobeniusBase k p)

theorem frobenius_spec : frobeniusBase k p =
    (Spec (.of k)).frobenius p (characteristic k p) := by
  have hp := CharP.cast_eq_zero k p
  have eq : frobenius k p = TauCeti.powRingHom k p hp := RingHom.ext fun a ↦
    (TauCeti.powRingHom_apply hp a).symm
  rw [frobeniusBase, eq]
  exact Scheme.Spec_map_powRingHom (.of k) hp

theorem comm : N.map ≫ (X ↘ Spec (.of k)) = N.base ≫
    (Spec (.of k)).frobenius p (characteristic k p) := by
  rw [← frobenius_spec]
  exact (Category.assoc _ _ _).trans ((congrArg (N.π ≫ ·) pullback.condition).trans
    (Category.assoc _ _ _).symm)

theorem integralHom : IsIntegralHom N.map := by
  have : IsIntegralHom (frobeniusBase k p) := by rw [frobenius_spec]; infer_instance
  have := N.finite
  unfold map
  infer_instance

variable (h : RegularSurface k X)

include h

theorem height :
    let _ := h.integral
    let _ := N.integral
    ∃ _ : IsDominant N.map, Frobenius.HeightOne p N.map.functionFieldMap.hom := by
  intro _ _
  obtain ⟨dom, ht⟩ := Frobenius.normalized_height h N (Fact.out (p := p.Prime)).pos
  exact ⟨dom, height_generic _ ht⟩

theorem factor :
    ∃ g : X ⟶ N.Y, g ≫ N.base = X ↘ Spec (.of k) ∧
      g ≫ N.map = X.frobenius p
        (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p)) ∧
      IsUniversalHomeomorphism g ∧ IsUniversalHomeomorphism N.map := by
  have := h.integral
  have := h.regularScheme
  have := N.integral
  have := N.integralHom
  obtain ⟨dom, ht⟩ := N.height h
  obtain ⟨g, eq, rev, gh, vh⟩ := root_factor N.map
    (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p)) ht
  refine ⟨g, ?_, eq, gh, vh⟩
  apply ext_of_isDominant N.map
  rw [← Category.assoc, rev, Scheme.frobenius_naturality, N.comm]

theorem universal : IsUniversalHomeomorphism N.map := (N.factor h).choose_spec.2.2.2

theorem dimension : topologicalKrullDim N.Y = 2 := by
  have := N.universal h
  exact (IsUniversalHomeomorphism.isHomeomorph N.map).topologicalKrullDim_eq.trans h.dimension

theorem constants :
    let _ := N.over
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections k N.Y) := by
  intro _
  have := h.integral
  have := N.integral
  obtain ⟨g, hg, -, gh, -⟩ := N.factor h
  exact descend_constants g hg h.constants

theorem ample : ∃ a : LineBundleClass N.Y, a.IsAmple := by
  have := N.integralHom
  obtain ⟨a, ha⟩ := h.ample
  exact ⟨_, LinearSystem.ample_inverse N.map ha⟩

theorem alb {P Q : Scheme.{u}} {π : P ⟶ Spec (.of k)} {ρ : Q ⟶ Spec (.of k)}
    {a : X ⟶ P} {b : N.Y ⟶ Q} (A : Albanese k X π a)
    (B : let _ := N.over; Albanese k N.Y ρ b) :
    topologicalKrullDim P = topologicalKrullDim Q ∧
      topologicalKrullDim (Set.range a) = topologicalKrullDim (Set.range b) := by
  let _ := N.over
  have := N.integral
  have : IsProper (N.Y ↘ Spec (.of k)) := N.proper
  obtain ⟨g, hg, eq, gh, -⟩ := N.factor h
  exact A.frobenius_dimension B g hg N.map N.comm eq

theorem trivial_iff :
    let _ := N.over
    TrivialAlbanese k N.Y ↔ TrivialAlbanese k X := by
  intro _
  have := h.integral
  have := N.integral
  obtain ⟨g, hg, _, gh, vh⟩ := N.factor h
  constructor
  · exact fun t ↦ t.descend h.constants N.map _ N.comm
  · exact fun t ↦ t.descend (N.constants h) g (𝟙 _) (hg.trans (Category.comp_id _).symm)

theorem descend {L : LineBundleClass X} {m : ℕ}
    (triv : LineBundleClass.pullback N.map L ^ m = 1) : L ^ (p * m) = 1 := by
  have := h.integral
  have := h.regularScheme
  have := N.integral
  have := N.integralHom
  obtain ⟨dom, ht⟩ := N.height h
  rw [Nat.mul_comm, pow_mul]
  exact height_descent N.map ht (by rw [pullback_pow, triv])

end

end Root

end Surfaces.Eff
