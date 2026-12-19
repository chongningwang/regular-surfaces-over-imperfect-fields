/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FrameDescent
public import Surfaces.Eff.FrameTensorMap
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-! # Weights of frames on torsors

The ratio of two frames is a unit. When the covering scheme has exact
constants, on the action groupoid this unit comes from the group, even
if the group is nonreduced.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {H X Y T : Over (Spec (.of k))}
  [GrpObj H] {d : PointAction H Y} {q : Y ⟶ X} {L M : InvertibleSheaf X.left}
  {e : LineFrame L q.left} {f : LineFrame M q.left} {χ ψ : Γ(H.left, ⊤)ˣ}

theorem unitMap_bijective {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g.appTop] :
    Function.Bijective (unitMap g) :=
  (Units.mapEquiv (MulEquiv.ofBijective g.appTop.hom.toMonoidHom
    (ConcreteCategory.bijective_of_isIso g.appTop))).bijective

theorem unitMap_fst (T Y : Over (Spec (.of k)))
    [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [IsIso Y.hom.appTop] :
    Function.Bijective (unitMap (fst T Y).left) := by
  have : IsIso (fst T Y).left.appTop :=
    isIso_app_pullback_fst_of_isIso_appTop Y.hom T.hom ⊤
  exact unitMap_bijective _

/-- Multiplicativity on all test schemes. -/
@[expose] def IsCharacter (H : Over (Spec (.of k))) [GrpObj H] (χ : Γ(H.left, ⊤)ˣ) : Prop :=
  ∀ {T} (s t : T ⟶ H), unitMap (s * t).left χ = unitMap s.left χ * unitMap t.left χ

/-- The action on a frame is multiplication by the indicated unit on the group. -/
@[expose] def FrameWeight (d : PointAction H Y) {q : Y ⟶ X} {L : InvertibleSheaf X.left}
    (e : LineFrame L q.left) (χ : Γ(H.left, ⊤)ˣ) : Prop :=
  ∀ {T} (s : T ⟶ H) (x : T ⟶ Y) {w : T.left ⟶ X.left}
    (ha : (d.act s x).left ≫ q.left = w) (hx : x.left ≫ q.left = w),
    e.res (d.act s x).left ha = LineFrame.scale (unitMap s.left χ) (e.res x.left hx)

theorem FiniteTorsor.left (h : FiniteTorsor d q) (s : T ⟶ H) (x : T ⟶ Y) :
    (d.act s x).left ≫ q.left = x.left ≫ q.left :=
  congrArg Over.Hom.left (h.invariant s x)

namespace FrameWeight

theorem tensor (a : FrameWeight d e χ) (b : FrameWeight d f ψ) :
    FrameWeight d (e.tensor f) (χ * ψ) := by
  intro T s x w ha hx
  rw [LineFrame.res_tensor, LineFrame.res_tensor, a s x ha hx, b s x ha hx,
    LineFrame.tensor_scale, map_mul]

theorem of_universal (h : FiniteTorsor d q)
    (r : e.res (d.act (fst _ _) (snd _ _)).left (h.left _ _) =
      LineFrame.scale (unitMap (fst H Y).left χ) (e.res (snd H Y).left rfl)) :
    FrameWeight d e χ := by
  intro T s x w ha hx
  let z := lift s x
  have eq : z.left ≫ (snd H Y).left ≫ q.left = w := by
    rw [← Category.assoc, ← Over.comp_left, lift_snd]
    exact hx
  have a := congrArg (fun u ↦ LineFrame.res u z.left eq) r
  rw [LineFrame.res_scale, LineFrame.res_res, LineFrame.res_res, ← unitMap_comp] at a
  simpa only [← Over.comp_left, z, d.natural, lift_fst, lift_snd] using a

variable [QuasiCompact Y.hom] [QuasiSeparated Y.hom] [IsIso Y.hom.appTop]

theorem exists_weight (h : FiniteTorsor d q) (e : LineFrame L q.left) :
    ∃ χ, FrameWeight d e χ := by
  obtain ⟨u, r, -⟩ := LineFrame.exists_scale (e.res (snd H Y).left rfl)
    (e.res (d.act (fst H Y) (snd H Y)).left (h.left _ _))
  obtain ⟨χ, rfl⟩ := (unitMap_fst H Y).surjective u
  exact ⟨χ, of_universal h r.symm⟩

theorem unique (h : FiniteTorsor d q) (a : FrameWeight d e χ) (b : FrameWeight d e ψ) :
    χ = ψ :=
  (unitMap_fst H Y).injective (LineFrame.scale_inj
    ((a (fst _ _) (snd _ _) (h.left _ _) rfl).symm.trans (b _ _ _ rfl)))

end FrameWeight

end Surfaces.Eff
