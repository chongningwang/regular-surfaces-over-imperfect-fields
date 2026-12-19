/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SpreadLines
public import Surfaces.Eff.GenusOne
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! # Regular surfaces over fields of finite type

Descend a regular projective surface with exact constants and a chosen
line class. The two negative hypotheses needed in case C also descend.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits

namespace FieldLimit

variable {X Y : Scheme.{u}} {k K : Type u} [Field k] [Field K]
  [X.Over (Spec (.of K))] [Y.Over (Spec (.of k))]

section

variable [Algebra k K] {g : X ⟶ Y}
  (q : IsPullback g (X ↘ Spec (.of K)) (Y ↘ Spec (.of k)) (Spec.algebraMap k K))

include q

theorem surface (h : RegularSurface K X) (amp : ∃ M : LineBundleClass Y, M.IsAmple) :
    RegularSurface k Y := by
  have := h.proper
  have := h.integral
  have : Flat g := MorphismProperty.of_isPullback q.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback q.flip inferInstance
  have := proper q
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have := integral_descend g
  refine ⟨inferInstance, (dimension_eq q).symm.trans h.dimension, ?_, inferInstance, amp, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := g.surjective y
    have := h.regular x
    exact g.isRegularLocalRing_stalk_of_flat x
  · let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
    exact ⟨(Scheme.Modules.baseRingToGlobalSections k Y).injective,
      exact_of_h0_one ((finrank_cohomology_trivial_eq_of_isPullback q 0).symm.trans
        (finrank_cohomology_zero_trivial_eq_one_of_surjective K h.constants.2))⟩

theorem nonnormal (nn : ¬ GeomNormal K X) : ¬ GeomNormal k Y := by
  intro normal
  apply nn
  intro F _ v Z a b t
  exact normal _ _ _ (t.paste_horiz q)

theorem trivial (s : RegularSurface k Y) (tr : TrivialAlbanese K X) :
    TrivialAlbanese k Y := by
  have := s.integral
  have : Surjective g := MorphismProperty.of_isPullback q.flip inferInstance
  apply trivialAlbanese_of_constant s.constants
  intro P π pa a ha
  let p := IsPullback.of_hasPullback π (Spec.algebraMap k K)
  have rel : (g ≫ a) ≫ π = (X ↘ Spec (.of K)) ≫ Spec.algebraMap k K := by
    rw [Category.assoc, ha, q.w]
  let b := p.lift (g ≫ a) (X ↘ Spec (.of K)) rel
  have hc : (Set.range b).Subsingleton := tr.constant (pa.baseChange p) (p.lift_snd ..)
  rw [← range_comp_subsingleton g, ← p.lift_fst (g ≫ a) _ rel]
  rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
  exact congrArg (pullback.fst π (Spec.algebraMap k K)) (hc ⟨x, rfl⟩ ⟨z, rfl⟩)

end

theorem with_line (p : ℕ) [Fact p.Prime] [CharP K p] (h : RegularSurface K X)
    (L : LineBundleClass X) :
    ∃ (k : Type u) (_ : Field k) (_ : Algebra k K) (_ : CharP k p)
      (_ : (frobenius k p).Finite) (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (g : X ⟶ Y)
      (M : LineBundleClass Y), RegularSurface k Y ∧ LineBundleClass.pullback g M = L ∧
        IsPullback g (X ↘ Spec (.of K)) (Y ↘ Spec (.of k)) (Spec.algebraMap k K) := by
  classical
  have := h.proper
  obtain ⟨s, hs⟩ := ample_model h
  obtain ⟨t, ht⟩ := lines h L
  obtain ⟨F, _, _, _, Y, g, y, q, desc⟩ := ideals p (X ↘ Spec (.of K)) (s ∪ t)
  let _ : Y.Over (Spec (.of F)) := ⟨y⟩
  have : CharP F p := (algebraMap F K).charP (algebraMap F K).injective p
  have : Flat g := MorphismProperty.of_isPullback q.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback q.flip inferInstance
  have := proper q
  have := isNoetherian_of_finiteType y
  obtain ⟨M, rep⟩ := ht g (fun I hi ↦ desc I (Finset.mem_union_right _ hi))
  have a := hs F g y q (fun I hi ↦ desc I (Finset.mem_union_left _ hi))
  exact ⟨F, inferInstance, inferInstance, inferInstance, finite_frobenius p, Y,
    inferInstance, g, M, surface q h a, rep, q⟩

end FieldLimit

end Surfaces.Eff
