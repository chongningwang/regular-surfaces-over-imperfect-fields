/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalCharacter

/-! # Computing the scalar on a generator at a fixed point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

open LineFrame

variable {k : Type u} [Field k] {H Y T : Over (Spec (.of k))} [GrpObj H]
  {d : PointAction H Y} {K : InvertibleSheaf Y.left}
  (ρ : FrameAction d K) (b : LineFrame K (𝟙 Y.left))

/-- The multiplier on a global frame depends only on the group coordinate. -/
theorem FrameAction.scalar [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [IsIso Y.hom.appTop] :
    ∃ χ, FrameEigen ρ b χ := by
  let s := fst H Y
  let x := snd H Y
  obtain ⟨u, hu, -⟩ := exists_scale (b.atPoint x)
    (ρ.pull s x rfl (b.atPoint (d.act s x)))
  obtain ⟨χ, rfl⟩ := (unitMap_fst H Y).surjective u
  refine ⟨χ, ?_⟩
  intro U t y
  let a := lift t y
  have r := congrArg (fun c : LineFrame K x.left ↦ c.res a.left rfl) hu
  have nat := ρ.natural a s x _ rfl (b.atPoint (d.act s x))
  rw [atPoint_res b (d.act s x) a rfl] at nat
  have aux {s : U ⟶ H} {x z : U ⟶ Y} (e : d.act s x = z) :
      ρ.pull s x e (b.atPoint z) = ρ.pull s x rfl (b.atPoint (d.act s x)) := by
    subst z
    rfl
  rw [aux] at nat
  change (LineFrame.scale (unitMap s.left χ) (b.atPoint x)).res a.left rfl = _ at r
  rw [res_scale, ← unitMap_comp, atPoint_res b x a rfl] at r
  have w : ρ.pull (a ≫ s) (a ≫ x) rfl (b.atPoint (d.act (a ≫ s) (a ≫ x))) =
      LineFrame.scale (unitMap (a ≫ s).left χ) (b.atPoint (a ≫ x)) := (r.trans nat).symm
  rw [show a ≫ s = t from lift_fst _ _, show a ≫ x = y from lift_snd _ _] at w
  exact w

variable {ρ b} {χ : Γ(H.left, ⊤)ˣ}

/-- At a fixed point any local basis gives the same scalar as a global one. -/
theorem FrameEigen.fixed (h : FrameEigen ρ b χ) (s : T ⟶ H) (x : T ⟶ Y)
    (e : d.act s x = x) (c : LineFrame K x.left) :
    ρ.pull s x e c = scale (unitMap s.left χ) c := by
  have aux {y : T ⟶ Y} (hy : d.act s x = y) :
      ρ.pull s x hy (b.atPoint y) = scale (unitMap s.left χ) (b.atPoint x) := by
    subst y
    exact h s x
  obtain ⟨u, rfl, -⟩ := exists_scale (b.atPoint x) c
  rw [ρ.scale, aux, ← scale_mul, ← scale_mul, mul_comm]

theorem unitMap_injective_of_epi {X Y : Scheme.{u}} (f : X ⟶ Y) [Epi f] :
    Function.Injective (unitMap f) := by
  have : Mono f.appTop := inferInstanceAs (Mono (Scheme.Γ.rightOp.map f).unop)
  intro a b h
  exact Units.ext (ConcreteCategory.injective_of_mono_of_preservesPullback f.appTop
    (congrArg Units.val h))

/-- A group with exact constants acts trivially on any globally framed line
over a proper scheme with exact constants. -/
theorem FrameAction.invariant [IsProper Y.hom] [IsIso Y.hom.appTop] [IsIso H.hom.appTop]
    (ρ : FrameAction d K) (b : LineFrame K (𝟙 Y.left)) : FrameEigen ρ b 1 := by
  obtain ⟨χ, h⟩ := ρ.scalar b
  obtain ⟨u, rfl⟩ := (unitMap_bijective H.hom).surjective χ
  have r := h.fixed 1 (𝟙 Y) (d.one _) b
  rw [ρ.one, ← unitMap_comp, Over.w] at r
  have eq : u = 1 := (unitMap_bijective Y.hom).injective (by
    rw [map_one]
    exact scale_inj (r.symm.trans (scale_one b).symm))
  rw [eq, map_one] at h
  exact fun {_} s x ↦ h s x

end Surfaces.Eff
