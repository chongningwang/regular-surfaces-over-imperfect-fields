/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LineFrame

/-! # Faithfully flat descent of a frame
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme Scheme.Modules Opposite MonoidalCategory

noncomputable section

variable {X Y Z T : Scheme.{u}} {L M : InvertibleSheaf X}
  {q : Y ⟶ X} {t : T ⟶ X} {z : Z ⟶ X}

namespace LineFrame

theorem nonempty_iff (L : InvertibleSheaf X) :
    Nonempty (LineFrame L (𝟙 X)) ↔ mk L = 1 := by
  rw [mk_eq_one_iff]
  change Nonempty ((frameSheaf L.obj (le_refl fpqcTopology)).obj.obj (op (Over.mk (𝟙 X)))) ↔ _
  rw [nonempty_frameSheaf_obj_iff]
  let j := (Modules.pullbackId X).app L.obj
  exact ⟨fun ⟨i⟩ ↦ ⟨j.symm ≪≫ i.symm⟩, fun ⟨i⟩ ↦ ⟨i.symm ≪≫ j.symm⟩⟩

theorem of_compatible [Flat q] [Surjective q] [QuasiCompact q] (e : LineFrame L q)
    (eq : ∀ {W : Scheme.{u}} {w : W ⟶ X} (s t : W ⟶ Y) (hs : s ≫ q = w) (ht : t ≫ q = w),
      e.res s hs = e.res t ht) : mk L = 1 := by
  let f : Over.mk q ⟶ Over.mk (𝟙 X) := Over.homMk q (Category.comp_id _)
  have cover : Sieve.generate (.singleton f) ∈ (fpqcTopology.over X) (Over.mk (𝟙 X)) := by
    rw [← Presieve.ofArrows_pUnit.{0}, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_pUnit]
    exact q.singleton_mem_fpqcPrecoverage
  have sheaf := (isSheaf_iff_isSheaf_of_type _ _).mp
    (frameSheaf L.obj (le_refl fpqcTopology)).property
  obtain ⟨u, -, -⟩ := Presieve.isSheafFor_singleton.mp (sheaf.isSheafFor _ cover) e
    (fun {_} s t _ ↦ eq s.left t.left (Over.w s) (Over.w t))
  exact (nonempty_iff _).mp ⟨u⟩

end LineFrame

end

end Surfaces.Eff
