/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SimpleFiber
public import Surfaces.Eff.RationalAlbanese
public import Surfaces.Eff.AlbaneseDominance

/-! # The geometric resolution of an irregular surface

Only smooth surfaces over an algebraically closed field enter the
classification. On the geometric surface we exclude the rational case,
apply the crepant alternative and prove that the resolution is an
isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k K : Type u} [Field k] [Field K] {X Y S : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The two pencils in the hyperelliptic and quasi-hyperelliptic cases.
Transversality is expressed using a point of a closed member of the
second pencil lying over the generic point of the Albanese curve. -/
@[expose] def BiellipticPencils (K : Type u) [Field K] (S : Scheme.{u})
    [S.Over (Spec (.of K))] : Prop :=
  ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of K))) (_ : C.IsCurveOver K)
    (_ : IsNormalScheme C) (v : S ⟶ C) (q : S ⟶ projectiveLine K),
    Albanese K S (C ↘ Spec (.of K)) v ∧ Surjective v ∧
    (∀ c : C, IsClosed {c} → IsIrreducible (v ⁻¹' {c})) ∧
    q ≫ projectiveLine K ↘ Spec (.of K) = S ↘ Spec (.of K) ∧ Surjective q ∧
    ∃ z : S, IsClosed {q z} ∧ v z = genericPoint C

/-- Bombieri–Mumford II, classification of smooth surfaces of Kodaira
dimension zero, Proposition 5 and Theorem 3. -/
@[expose] def IrregularClassification (K : Type u) [Field K] [IsAlgClosed K] : Prop :=
  ∀ {S : Scheme.{u}} [S.Over (Spec (.of K))], RegularSurface K S →
    ∀ ω : InvertibleSheaf S, IsCanonical K S ω → NumTrivial K S (mk ω) →
    ¬ TrivialAlbanese K S →
    ParaAbelian K (S ↘ Spec (.of K)) ∨ BiellipticPencils K S

theorem iso_of_abelian [IsAlgClosed K] [S.Over (Spec (.of K))] [IsIntegral S]
    [IsNormalScheme Y] [IsIntegral Y] {y : Y ⟶ Spec (.of K)}
    {σ : S ⟶ Y} [IsModification σ] (factor : ContractsRationally y σ)
    (w : σ ≫ y = S ↘ Spec (.of K)) (ab : ParaAbelian K (S ↘ Spec (.of K))) :
    IsIso σ := by
  have := Modification.contraction σ
  obtain ⟨r, -, sr⟩ := factor.descend ab.noRationalCurves (𝟙 S)
    (by rw [Category.id_comp, w])
  exact ⟨r, sr, (cancel_epi σ).mp (by rw [← Category.assoc, sr, Category.id_comp,
    Category.comp_id])⟩

variable [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K]

theorem irregular_resolution (th : ResolutionInputs k K) (ruled : RuledClassification K)
    (irr : IrregularClassification K) (h : RegularSurface k X) {ω : InvertibleSheaf X}
    (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω)) (n : GeomNormal k X)
    (nt : ¬ TrivialAlbanese k X) :
    ∃ (S : Scheme.{u}) (_ : S.Over (Spec (.of K))) (y : S ⟶ X),
      IsPullback y (S ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K) ∧
        (ParaAbelian K (S ↘ Spec (.of K)) ∨ BiellipticPencils K S) := by
  have := h.proper
  have := h.integral
  let _ := Extend.over k K X
  have := n _ _ _ (Extend.square k K X)
  have := (n.integral h).geometrically_isIntegral _ _ _ (Extend.square k K X)
  have := Extend.proper K h
  have := isNoetherian_of_finiteType (Extend.base k K X)
  obtain ⟨A, Ω, F, m, factors, c, supp, eq⟩ := normal_resolution th h n can
  have := A.regular.integral
  have u := on_resolution h A num
  have amp := Extend.ample K h
  have ns : ¬ TrivialAlbanese K A.Y := by
    intro t
    apply nt
    apply t.descend h.constants (A.σ ≫ Extend.fst k K X) (Spec.algebraMap k K)
    rw [Category.assoc, (Extend.square k K X).w, ← Category.assoc, A.comm]
    rfl
  have zero := (rational_or_crepant amp ruled m factors c supp eq u).resolve_left
    (fun rat ↦ ns (rational_albanese A.regular rat))
  rw [zero, A.regular.line_zero, mul_one] at eq
  have split := irr A.regular Ω c (eq.symm ▸ u) ns
  have : IsIso A.σ := by
    rcases split with ab | ⟨C, o, curve, normal, v, q, alb, sur, fiber, -⟩
    · exact iso_of_abelian factors A.comm ab
    · exact iso_of_irreducible_fibers amp factors A.regular A.comm alb fiber
  refine ⟨A.Y, inferInstance, A.σ ≫ Extend.fst k K X, ?_, split⟩
  have sq : IsPullback A.σ (A.Y ↘ Spec (.of K)) (Extend.base k K X) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [A.comm, Category.comp_id]; rfl⟩
  simpa only [Category.id_comp] using sq.paste_horiz (Extend.square k K X)

end Surfaces.Eff
