/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalPairing

/-! # Independence of the torsor linearization from auxiliary choices -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open LineFrame Scheme.Modules MonoidalCategory
open scoped CategoryTheory.MonObj

section

variable {U V : Scheme.{u}} {q : V ⟶ U} {K : InvertibleSheaf V} {L : InvertibleSheaf U}

/-- Two identifications act on every frame by the same change of scale
pulled back from the source. -/
theorem LineFrame.change_link (i j : Link K q L) :
    ∃ u : Γ(V, ⊤)ˣ, ∀ {W : Scheme.{u}} (a : W ⟶ V) {w} (h : a ≫ q = w) (b : LineFrame K a),
      along j a h b = scale (unitMap a u) (along i a h b) := by
  let A := (Scheme.Modules.pullback (𝟙 V)).obj K.obj
  let u := (unitsGlobalSectionsMulEquivAut A).symm (Aut.of (j ≪≫ i.symm))
  have hu : globalSectionsSmul A u = j.hom ≫ i.inv := by
    rw [globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
    rfl
  have hj : j.hom = globalSectionsSmul A u ≫ i.hom := by
    rw [hu, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨u, ?_⟩
  intro W a w h b
  have r : restrictMap j.hom a a w (Category.comp_id _) h =
      globalSectionsSmul ((Scheme.Modules.pullback a).obj K.obj) (unitMap a u) ≫
        restrictMap i.hom a a w (Category.comp_id _) h := by
    rw [hj]
    exact pullHom_globalSectionsSmul_comp u.val i.hom a a w (Category.comp_id _) h
  apply iso.injective
  apply Iso.ext
  rw [along_hom, iso_scale, along_hom, r, globalSectionsSmul_naturality_assoc,
    globalSectionsSmul_naturality_assoc]

end

variable {k : Type u} [Field k] {H T X Y : Over (Spec (.of k))}
  {q : Y ⟶ X} [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left}
  {L : InvertibleSheaf X.left} {n : ℕ}

theorem FrameAction.ext_pull {r s : FrameAction d K}
    (e : ∀ {W} (a : W ⟶ H) (x y : W ⟶ Y) (p : d.act a x = y) (b : LineFrame K y.left),
      r.pull a x p b = s.pull a x p b) : r = s := by
  cases r
  cases s
  congr 1
  funext W a x y p
  exact Equiv.ext (e a x y p)

open AffineTest in
/-- In torsor coordinates the ratio is one. Thus the chart comparison
recovers exactly the restriction of the original identification. -/
theorem FiniteTorsor.pairingOfLink_chart (h : FiniteTorsor d q) (M : HopfModel H)
    (I : BiIntegral k M.A) (i : Link K q.left L) (x : T ⟶ Y) {w}
    (e : x.left ≫ q.left = w) (b : LineFrame K x.left) :
    (h.pairingOfLink M I i).frame (h.chart M x) e b = along i x.left e b := by
  let C := h.chart M x
  change scale (scalar h M I C) (along i x.left e b) = _
  apply LineFrame.ext_affine
  intro R _ _ a
  have ht : ringMap (transition h M C a).toAlgHom = AlgHom.id k _ := by
    apply coord_ext C a
    · rw [AffineTest.left]
      rfl
    · have hi : specMap (AlgHom.id k _) = 𝟙 (SpecOver k (TensorProduct k R M.A)) :=
        Over.OverMorphism.ext (Spec.map_id _)
      rw [hi, Category.id_comp]
      exact transition_spec h M C a
  have hr : ratio h M I C a (integral_perfect M I R) = 1 := by
    apply Units.ext
    apply detect (integral_perfect M I R)
    intro p
    rw [ratio_spec, Units.val_one, mul_one]
    exact congrArg (FixedDual.form R I.form) (DFunLike.congr_fun ht p)
  rw [res_scale, scalar_spec, value, hr, map_one, map_one, scale_one]

/-- Exact constants make every change of identification invariant. -/
theorem FiniteTorsor.inducedAction_eq [IsIso Y.hom.appTop] (h : FiniteTorsor d q)
    (i j : Link K q.left L) : h.inducedAction i = h.inducedAction j := by
  obtain ⟨u, hu⟩ := change_link i j
  obtain ⟨v, rfl⟩ := (unitMap_bijective Y.hom).surjective u
  apply FrameAction.ext_pull
  intro W s x y e b
  have hy : y.left ≫ q.left = x.left ≫ q.left := by rw [← e, h.left]
  apply (along j x.left rfl).injective
  change along j x.left rfl (h.liftFrames i s x e b) =
    along j x.left rfl (h.liftFrames j s x e b)
  rw [h.liftFrames_spec j s x e rfl hy, hu, hu, h.liftFrames_spec i s x e rfl hy,
    ← unitMap_comp, ← unitMap_comp, Over.w, Over.w]

/-- A single character works for every choice of Hopf coordinates and integral. -/
theorem canonical_character_descent_independent [IsFinite H.hom] [IsIso Y.hom.appTop]
    (h : FiniteTorsor d q) (cases : CharacterCases H)
    (hy : TopLine n Y K) (hx : TopLine n X L) (finite : IsOfFinOrder (mk K)) :
    ∃! χ, ∀ (M : HopfModel H) (I : BiIntegral k M.A),
      FiniteCanonicalCharacter (h.canonicalAction M I hy hx) L χ := by
  obtain ⟨M, I, χ, a, uniq⟩ := canonical_character_descent_of_torsor h cases hy hx finite
  refine ⟨χ, ?_, fun ψ b ↦ uniq ψ (b M I)⟩
  intro N J
  have e : h.canonicalAction N J hy hx = h.canonicalAction M I hy hx :=
    h.inducedAction_eq (h.canonicalLink N J hy hx) (h.canonicalLink M I hy hx)
  rw [e]
  exact a

end Surfaces.Eff
