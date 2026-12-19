/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Models.Local.ImagePoint

/-! # Functions on the supporting chart and constants on the exceptional curve -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Red.LinearSystem

universe u

variable {X : Scheme.{u}}

variable (I : X.IdealSheafData) {V : X.Opens}

/-- A generating section on V permits division by that section. When
sections lift globally and the restriction is trivial, every function on
the closed subscheme extends to V. -/
theorem constants (sub : ⊤ ≤ I.subschemeι ⁻¹ᵁ V) (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (gen : V ≤ L.obj.nonvanishingLocus s)
    (triv : mk ((InvertibleSheaf.pullback I.subschemeι).obj L) = 1)
    (sur : Function.Surjective (Scheme.Modules.Hom.app
      ((ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme) ⊤)) :
    Function.Surjective (I.subschemeι.appLE V ⊤ sub) := by
  obtain ⟨e⟩ := quotient_iso I L triv
  let φ := ((ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme) ≫ e.hom
  have onto : Function.Surjective (φ.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).2.comp sur
  let j := V.leTop
  let g := I.subschemeι
  let F := g.appLE V ⊤ sub
  let z : Γ(I.subscheme, ⊤) := φ.app ⊤ s
  have gen' : V ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map j.op s) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl gen
  have div (r : Γ(I.subscheme, ⊤)) : ∃ a : Γ(X, V), F a * z = r := by
    obtain ⟨t, ht⟩ := onto r
    obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus gen'
      (L.obj.presheaf.map j.op t)
    dsimp only at ha
    have nat (w : Γ(L.obj, ⊤)) :
        φ.app V (L.obj.presheaf.map j.op w) =
          I.pushforwardSubscheme.presheaf.map j.op (φ.app ⊤ w) :=
      PresheafOfModules.naturality_apply φ.val j.op w
    have eq := nat t
    rw [← ha, Hom.app_smul, nat, ht] at eq
    let i : g ⁻¹ᵁ V ⟶ ⊤ := homOfLE le_top
    let ρ := I.subscheme.presheaf.map i.op
    have E : g.app V a * ρ z = ρ r := eq
    refine ⟨a, ?_⟩
    have inj : Function.Injective ρ := by
      have : IsIso i := ⟨homOfLE sub, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      exact (ConcreteCategory.bijective_of_isIso ρ).1
    apply inj
    rw [map_mul, ← E]
    have same : ρ (F a) = g.app V a := by
      unfold F ρ Scheme.Hom.appLE
      rw [ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rw [Subsingleton.elim ((homOfLE sub).op ≫ i.op) (𝟙 _), I.subscheme.presheaf.map_id]
      rfl
    rw [same]
  obtain ⟨a, ha⟩ := div 1
  intro r
  obtain ⟨b, hb⟩ := div (r * z)
  refine ⟨b, ?_⟩
  change F b = r
  have E := congrArg (F a * ·) hb
  simpa only [← mul_assoc, mul_right_comm (F a) _ z, ha, one_mul] using E

open RegularSurface

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]
  (h : RegularSurface k X) {i : CodimensionOnePoint X}

/-- Every constant on E lifts to a regular function on the supporting
chart, even when its field of constants is larger than the ground field. -/
theorem chart_constants (first : (prime i).IsExceptionalCurveOfFirstKind)
    (chart : SupportingChart h i V) (sub : ⊤ ≤ (prime i).subschemeι ⁻¹ᵁ V) :
    Function.Surjective ((prime i).subschemeι.appLE V ⊤ sub) := by
  obtain ⟨H, d, m, L, s, amp, hd, md, zero, rep, rfl, _⟩ := chart
  obtain ⟨N, bound⟩ := eventually_atTop.mp (h.middle_vanishing H amp)
  let n := N + 1
  have pos : 0 < n := Nat.succ_pos N
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at md)
  have big : N ≤ n * m := (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hm)
  have eq : mk (Ample.power L n) = h.line
      ((n * m) • (H + d • Finsupp.single i 1) - (0 : ℕ) • Finsupp.single i 1) := by
    rw [zero_smul, sub_zero, ← smul_smul, h.line_nsmul _ n, Ample.power_mk, rep]
  obtain ⟨sur, _, triv⟩ := h.supporting_sections first zero (bound _ big) 0
    (mul_pos (mul_pos pos hm) hd) _ eq
  exact constants (prime i) sub (Ample.power L n) (tensorPowSection s n)
    (Ample.power_locus L s pos).ge (triv rfl) sur

end Surfaces.Red.LinearSystem
