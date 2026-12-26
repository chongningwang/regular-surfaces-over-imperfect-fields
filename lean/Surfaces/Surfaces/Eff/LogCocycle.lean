/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LogDifferential
public import Surfaces.Eff.Frames
public import TauCeti.Topology.Sheaves.Cech.Cocycle
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear

/-! # The logarithmic Čech cocycle of a framed line bundle -/

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.Topology.CechOne Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X : Scheme.{u}} {L : InvertibleSheaf X} {U V W : X.Opens}

theorem Generates.ratio {s t : Γ(L.obj, U)} (a : Generates L s) (b : Generates L t) :
    ∃! r : Γ(X, U)ˣ, r.val • s = t := by
  obtain ⟨r, hr, uniq⟩ := a.coeff t
  obtain ⟨v, hv, -⟩ := b.coeff s
  have eq : r * v = 1 := by
    apply injective_smul_of_le_nonvanishingLocus b
    beta_reduce
    rw [mul_smul, hv, hr, one_smul]
  exact ⟨Units.mkOfMulEqOne r v eq, hr, fun u hu ↦ Units.ext (uniq _ hu)⟩

variable {ι : Type u} (D : ι → X.Opens)

structure LocalFrames (L : InvertibleSheaf X) where
  s : ∀ i, Γ(L.obj, D i)
  gen : ∀ i, Generates L (s i)

namespace LocalFrames

variable {D} (F : LocalFrames D L)

def unit (i j : ι) : Γ(X, D i ⊓ D j)ˣ :=
  (((F.gen i).restrict (homOfLE (inf_le_left : D i ⊓ D j ≤ D i))).ratio
    ((F.gen j).restrict (homOfLE inf_le_right))).choose

theorem act (i j : ι) :
    (F.unit i j).val • L.obj.presheaf.map (homOfLE inf_le_left).op (F.s i) =
      L.obj.presheaf.map (homOfLE (inf_le_right : D i ⊓ D j ≤ D j)).op (F.s j) :=
  (((F.gen i).restrict (homOfLE (inf_le_left : D i ⊓ D j ≤ D i))).ratio
    ((F.gen j).restrict (homOfLE inf_le_right))).choose_spec.1

theorem act_res (i j : ι) (h : W ≤ D i ⊓ D j) :
    X.presheaf.map (homOfLE h).op (F.unit i j).val •
        L.obj.presheaf.map (homOfLE (h.trans inf_le_left)).op (F.s i) =
      L.obj.presheaf.map (homOfLE (h.trans inf_le_right)).op (F.s j) := by
  have e := congrArg (L.obj.presheaf.map (homOfLE h).op) (F.act i j)
  rw [Scheme.Modules.map_smul, ← Functor.map_comp_apply, ← Functor.map_comp_apply] at e
  exact e

theorem trans (i j l : ι) (a : W ≤ D i ⊓ D j) (b : W ≤ D j ⊓ D l)
    (c : W ≤ D i ⊓ D l) :
    Units.map (X.presheaf.map (homOfLE b).op).hom.toMonoidHom (F.unit j l) *
      Units.map (X.presheaf.map (homOfLE a).op).hom.toMonoidHom (F.unit i j) =
      Units.map (X.presheaf.map (homOfLE c).op).hom.toMonoidHom (F.unit i l) := by
  apply Units.ext
  apply injective_smul_of_le_nonvanishingLocus
    ((F.gen i).restrict (homOfLE (a.trans inf_le_left)))
  beta_reduce
  rw [Units.val_mul, mul_smul]
  erw [F.act_res i j a, F.act_res j l b, F.act_res i l c]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

abbrev forms (X : Scheme.{u}) [X.Over (Spec (.of k))] :=
  (sectionsBasePresheafFunctor k).obj (X.relativeDifferentials k)

@[expose] def cocycle : cocycles₁ (forms k X) D := by
  refine ⟨fun i j ↦ dlog k (F.unit i j), (mem_cocycles₁_iff _ _).mpr ?_⟩
  intro i j l
  let W := D i ⊓ D j ⊓ D l
  have a : W ≤ D i ⊓ D j := inf_le_left
  have b : W ≤ D j ⊓ D l := le_inf (a.trans inf_le_right) inf_le_right
  have c : W ≤ D i ⊓ D l := le_inf (a.trans inf_le_left) inf_le_right
  have e := congrArg (dlog k) (F.trans i j l a b c)
  rw [dlog_mul, ← dlog_res, ← dlog_res, ← dlog_res] at e
  exact (show ∀ {G : Type u} [AddCommGroup G] (x y z : G), x + z = y → x - y + z = 0 by
    intro G _ x y z h; rw [← h]; abel) _ _ _ e

end LocalFrames

end Surfaces.Eff
