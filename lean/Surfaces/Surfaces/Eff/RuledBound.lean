/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.HorizontalAlbanese
public import Surfaces.Eff.NegativeRuling
public import Surfaces.Eff.RulingBound

/-! # The positive Albanese case on a resolved height-one cover

Even a single nonconstant map to a para-abelian variety forces all the
exceptional components to be vertical. This first gives the restriction
on the characteristic, independent of tangent or exterior powers.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k F : Type u} [Field k] [Field F] {X Y S P : Scheme.{u}}
  [X.Over (Spec (.of k))] [S.Over (Spec (.of F))]
  (h : RegularSurface k X) {s : RegularSurface F S}
  {K C E : SchemeWeilDivisor S} {p : ℕ} {L : LineBundleClass S}

theorem resolved_descent [IsIntegral S] [IsIntegral Y] [IsNormalScheme Y]
    (μ : S ⟶ Y) [IsModification μ] (f : Y ⟶ X) [IsUniversalHomeomorphism f]
    (ht : let _ := h.integral; Frobenius.HeightOne p f.functionFieldMap.hom)
    {M : LineBundleClass X} {m : ℕ} (t : pullback μ (pullback f M) ^ m = 1) :
    M ^ (p * m) = 1 := by
  have := h.integral
  have := h.regularScheme
  rw [Nat.mul_comm, pow_mul]
  exact height_descent f ht (by rw [pullback_pow, descend_power μ (modification_injective μ) t])

namespace NegativeRuling

variable (r : NegativeRuling F S K) (v : Spec (.of F) ⟶ Spec (.of k))
  {q : S ⟶ X} [Surjective q] [UniversallyClosed q]
  (comm : q ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ v)

include h r comm in
theorem images (th : s.SerreTheory K) {π : P ⟶ Spec (.of k)} {a : X ⟶ P}
    (pa : ParaAbelian k π) (ha : a ≫ π = X ↘ Spec (.of k))
    (nc : ¬ (Set.range a).Subsingleton) :
    topologicalKrullDim (Set.range a) = 1 ∧
    ∀ i, IsDominant (onPrime r.g i) → ¬ (Set.range (onPrime (q ≫ a) i)).Subsingleton := by
  have := pa.1
  have := h.proper
  have : IsProper (a ≫ π) := by rw [ha]; infer_instance
  have := IsProper.of_comp a π
  have e : (q ≫ a) ≫ π = (S ↘ Spec (.of F)) ≫ v := by rw [Category.assoc, ha, comm]
  have eq : Set.range (q ≫ a) = Set.range a := by
    change Set.range (a ∘ q) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr q.surjective, Set.image_univ]
  have nq : ¬ (Set.range (q ≫ a)).Subsingleton := by rw [eq]; exact nc
  refine ⟨by rw [← eq]; exact r.image_dimension th pa v e nq, fun i hi ↦ ?_⟩
  rw [r.image th pa v e hi]
  exact nq

variable {μ : S ⟶ Y} [IsModification μ] {f : Y ⟶ X} [IsUniversalHomeomorphism f]
  (square : (μ ≫ f) ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ v)
  (nt : ¬ TrivialAlbanese k X)

include h square nt in
theorem vertical (th : s.SerreTheory K) (i : CodimensionOnePoint S)
    (closed : IsClosed {μ (i : S)}) : ¬ IsDominant (onPrime r.g i) := by
  have := h.integral
  obtain ⟨_, _, _, pa, ha, nc⟩ := (nonconstant_iff h.constants).mp nt
  intro dom
  have n := (r.images h v square th pa ha nc).2 i dom
  rw [Category.assoc] at n
  exact not_closed_image n closed

include h square nt r in
theorem positive_char (c : CanonicalCycle s μ p K C E L) (hp : 1 < p) : p = 2 ∨ p = 3 :=
  conic_char hp c.strict.effective (c.generic_relation r.base r.ample (r.degree c.theory)
    (r.vertical h v square nt c.theory))

variable [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [IsIntegralHom v]

include h square nt in
theorem positive_bound (β : Y ⟶ Spec (.of F)) [LocallyOfFiniteType β]
    (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (ht : let _ := h.integral; Frobenius.HeightOne p f.functionFieldMap.hom)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (num : NumTrivial k X (LineBundleClass.mk ω))
    (c : CanonicalCycle s μ p K C E (pullback μ (pullback f (LineBundleClass.mk ω)))) (hp : 1 < p)
    (powers : SectionPowers s μ r.g C) :
    (p = 2 ∧ LineBundleClass.mk ω ^ 12 = 1) ∨ (p = 3 ∧ LineBundleClass.mk ω ^ 6 = 1) := by
  have := h.integral
  obtain ⟨_, _, _, pa, ha, nc⟩ := (nonconstant_iff h.constants).mp nt
  have := s.integral
  have geom := fun i hi ↦ horizontal_geometry s h β (IsUniversalHomeomorphism.isHomeomorph f)
    can num v square pa ha ((r.images h v square c.theory pa ha nc).2 i hi)
  rcases c.ruling hp r.base amp r.ample (r.degree c.theory) (r.descent c.theory c.num)
      (r.vertical h v square nt c.theory) geom powers with ⟨rfl, t⟩ | ⟨rfl, t⟩
  · exact .inl ⟨rfl, resolved_descent h μ f ht t⟩
  · exact .inr ⟨rfl, resolved_descent h μ f ht t⟩

end NegativeRuling

end Surfaces.Eff
