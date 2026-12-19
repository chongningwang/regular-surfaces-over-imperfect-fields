/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Red.Kummer.Descent.Units

/-! # Comparing frames on intersections -/

public section
noncomputable section

open CategoryTheory Opposite MonoidalCategory PresheafOfGroups
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Pseudofunctor.LocallyDiscreteOpToCat

namespace Surfaces.Red.Kummer

universe u

variable {S Y : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)

abbrev changeBase (M : S.Modules) (q : Y ⟶ S) {i : I} (a : Y ⟶ X i)
    (ha : a ≫ f i = q) :
    (pullback q).obj M ≅ (pullback a).obj ((pullback (f i)).obj M) :=
  (Cat.Hom.toNatIso (modulesPseudofunctor.mapComp' (f i).op.toLoc a.op.toLoc
    q.op.toLoc (by rw [← ha]; rfl))).app M

/-- Express compatibility of chart maps as an equality of their pullbacks. -/
theorem relation (M : S.Modules) (q : Y ⟶ S) {i j : I} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (x : (pullback (f i)).obj (𝟙_ S.Modules) ⟶ (pullback (f i)).obj M)
    (y : (pullback (f j)).obj (𝟙_ S.Modules) ⟶ (pullback (f j)).obj M)
    (r : Γ(Y, ⊤))
    (eq : (pullback a).map x ≫
        ((changeBase f M q a ha).inv ≫ (changeBase f M q b hb).hom) =
      (globalSectionsSmul _ r ≫ ((changeBase f (𝟙_ S.Modules) q a ha).inv ≫
        (changeBase f (𝟙_ S.Modules) q b hb).hom)) ≫ (pullback b).map y) :
    pullHom (F := modulesPseudofunctor) x a q q ha ha =
      globalSectionsSmul _ r ≫ pullHom (F := modulesPseudofunctor) y b q q hb hb := by
  change (changeBase f (𝟙_ S.Modules) q a ha).hom ≫ (pullback a).map x ≫
    (changeBase f M q a ha).inv = globalSectionsSmul _ r ≫
    (changeBase f (𝟙_ S.Modules) q b hb).hom ≫ (pullback b).map y ≫ (changeBase f M q b hb).inv
  apply (cancel_mono (changeBase f M q b hb).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [eq, Category.assoc, ← globalSectionsSmul_naturality_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Surfaces.Red.Kummer
