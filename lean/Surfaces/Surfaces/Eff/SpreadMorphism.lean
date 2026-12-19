/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FieldLimit

/-! # Spreading a map to a fixed target

A morphism into a finitely presented target over the ground field
factors over one of the finitely generated subextensions.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open CategoryTheory.Limits Opposite

namespace FieldLimit

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y Z : Scheme.{u}} {x : X ⟶ Spec (.of k)} {y : Y ⟶ X} {s : Y ⟶ Spec (.of K)}

theorem spread_map [QuasiCompact x] [QuasiSeparated x]
    (sq : IsPullback y s x (Spec.algebraMap k K))
    {β : Z ⟶ Spec (.of k)} [LocallyOfFinitePresentation β]
    (a : Y ⟶ Z) (w : a ≫ β = y ≫ x) :
    ∃ (i : Finset K) (V : Scheme.{u}) (t : V ⟶ X) (b : V ⟶ Spec (.of (stage k K i)))
      (j : Y ⟶ V) (g : V ⟶ Z),
      IsPullback t b x (Spec.algebraMap k (stage k K i)) ∧
        j ≫ t = y ∧ j ≫ g = a ∧ g ≫ β = t ≫ x := by
  let e := sq.flip.isoPullback
  let c := scalarCone x K
  have lim : IsLimit (c.extend e.hom) :=
    (scalarLimit x K).ofIsoLimit (c.extendIso e.symm)
  have : ∀ i, CompactSpace ↥((scalarDiagram x K).obj i) := by
    intro i
    change CompactSpace (pullback (Spec.algebraMap k (stage k K i.unop)) x : Scheme)
    infer_instance
  have : ∀ i, QuasiSeparatedSpace ↥((scalarDiagram x K).obj i) := by
    intro i
    change QuasiSeparatedSpace (pullback (Spec.algebraMap k (stage k K i.unop)) x : Scheme)
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst _ _)
  let t : scalarDiagram x K ⟶ (Functor.const _).obj X :=
    { app := fun i ↦ ((Over.pullback x).obj ((spectra k K).obj i)).hom
      naturality := fun _ _ h ↦ by
        exact (Over.w ((Over.pullback x).map ((spectra k K).map h))).trans
          (Category.comp_id _).symm }
  have comm (i) : (c.extend e.hom).π.app i ≫ t.app i = y := by
    change (e.hom ≫ c.π.app i) ≫ t.app i = y
    have w' : c.π.app i ≫ t.app i = pullback.snd (Spec.algebraMap k K) x :=
      Over.w ((Over.pullback x).map ((cone k K).π.app i))
    rw [Category.assoc, w']
    exact sq.flip.isoPullback_hom_snd
  obtain ⟨i, g, hg, hw⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (scalarDiagram x K) (t ≫ (Functor.const _).map x) β _ lim a (by
      apply NatTrans.ext
      funext i
      change (c.extend e.hom).π.app i ≫ t.app i ≫ x = a ≫ β
      rw [← Category.assoc, comm, w])
  exact ⟨i.unop, _, _, _, _, g, (IsPullback.of_hasPullback _ _).flip,
    comm i, hg, hw⟩

end FieldLimit

end Surfaces.Eff
