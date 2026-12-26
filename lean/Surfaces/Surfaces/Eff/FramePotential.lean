/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LogCocycle

/-! # Local potentials for a logarithmic cocycle -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {X : Scheme.{u}} {L : InvertibleSheaf X} {U V W : X.Opens}
  (k : Type u) [Field k] [X.Over (Spec (.of k))]

namespace Generates

variable {s t w : Γ(L.obj, U)}

def change (a : Generates L s) (b : Generates L t) : Γ(X.relativeDifferentials k, U) :=
  dlog k (a.ratio b).choose

theorem change_eq (a : Generates L s) (b : Generates L t) (r : Γ(X, U)ˣ)
    (eq : r.val • s = t) : a.change k b = dlog k r := by
  rw [change, (a.ratio b).unique (a.ratio b).choose_spec.1 eq]

theorem change_add (a : Generates L s) (b : Generates L t) (c : Generates L w) :
    a.change k b + b.change k c = a.change k c := by
  rw [a.change_eq k c ((a.ratio b).choose * (b.ratio c).choose) (by
    rw [Units.val_mul, mul_comm, mul_smul, (a.ratio b).choose_spec.1, (b.ratio c).choose_spec.1]),
    dlog_mul]
  rfl

theorem change_res (a : Generates L s) (b : Generates L t) (i : V ⟶ U) :
    (X.relativeDifferentials k).presheaf.map i.op (a.change k b) =
      (a.restrict i).change k (b.restrict i) := by
  rw [change, dlog_res]
  symm
  apply change_eq
  exact (Scheme.Modules.map_smul L.obj i _ _).symm.trans
    (congrArg (L.obj.presheaf.map i.op) (a.ratio b).choose_spec.1)

end Generates

namespace LocalFrames

variable {ι : Type u} {D : ι → X.Opens} {F : LocalFrames D L}

/-- Local differentials whose differences give the logarithmic transitions. -/
@[expose] def Potential (F : LocalFrames D L) (b : ∀ i, Γ(X.relativeDifferentials k, D i)) :=
  ∀ i j, (X.relativeDifferentials k).presheaf.map (homOfLE (inf_le_right : D i ⊓ D j ≤ D j)).op
    (b j) - (X.relativeDifferentials k).presheaf.map (homOfLE inf_le_left).op (b i) =
      dlog k (F.unit i j)

variable {k} {b : ∀ i, Γ(X.relativeDifferentials k, D i)}

theorem Potential.on_open (p : F.Potential k b) (i j : ι) (a : W ≤ D i) (d : W ≤ D j) :
    (X.relativeDifferentials k).presheaf.map (homOfLE d).op (b j) -
      (X.relativeDifferentials k).presheaf.map (homOfLE a).op (b i) =
      ((F.gen i).restrict (homOfLE a)).change k ((F.gen j).restrict (homOfLE d)) := by
  have eq := congrArg ((X.relativeDifferentials k).presheaf.map (homOfLE (le_inf a d)).op) (p i j)
  rw [map_sub, ← Functor.map_comp_apply, ← Functor.map_comp_apply, dlog_res] at eq
  exact eq.trans (Generates.change_eq _ _ _ _ (F.act_res i j (le_inf a d))).symm

/-- The required transformation law with respect to every member of the cover. -/
@[expose] def Compatible (F : LocalFrames D L) (b : ∀ i, Γ(X.relativeDifferentials k, D i))
    {s : Γ(L.obj, U)} (a : Generates L s) (z : Γ(X.relativeDifferentials k, U)) : Prop :=
  ∀ (i : ι) (W : X.Opens) (h : W ≤ D i) (l : W ≤ U),
    (X.relativeDifferentials k).presheaf.map (homOfLE l).op z =
      (X.relativeDifferentials k).presheaf.map (homOfLE h).op (b i) +
        ((F.gen i).restrict (homOfLE h)).change k (a.restrict (homOfLE l))

theorem Potential.extend (p : F.Potential k b) (cover : iSup D = ⊤)
    {s : Γ(L.obj, U)} (a : Generates L s) :
    ∃ z, F.Compatible b a z := by
  let M := X.relativeDifferentials k
  let C (i : ι) := D i ⊓ U
  let t (i : ι) : Γ(M, C i) :=
    M.presheaf.map (homOfLE inf_le_left).op (b i) +
      ((F.gen i).restrict (homOfLE inf_le_left)).change k (a.restrict (homOfLE inf_le_right))
  have res (i : ι) (W : X.Opens) (h : W ≤ C i) :
      M.presheaf.map (homOfLE h).op (t i) =
        M.presheaf.map (homOfLE (h.trans inf_le_left)).op (b i) +
        ((F.gen i).restrict (homOfLE (h.trans inf_le_left))).change k
          (a.restrict (homOfLE (h.trans inf_le_right))) := by
    dsimp [t, M]
    rw [map_add, ← Functor.map_comp_apply, Generates.change_res]
    congr 1
    simp only [Generates.change, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]
  have cov : U ≤ iSup C := by simp [C, ← iSup_inf_eq, cover]
  let G : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  obtain ⟨z, hz, -⟩ := G.existsUnique_gluing' C U (fun _ ↦ homOfLE inf_le_right) cov t (by
    intro i j
    change M.presheaf.map _ (t i) = M.presheaf.map _ (t j)
    refine (res i _ inf_le_left).trans (Eq.trans ?_ (res j _ inf_le_right).symm)
    have e := p.on_open i j (show C i ⊓ C j ≤ D i from inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left)
    dsimp only [M]
    rw [sub_eq_iff_eq_add'.mp e, add_assoc, Generates.change_add])
  refine ⟨z, fun i W h l ↦ ?_⟩
  have eq : M.presheaf.map (homOfLE (inf_le_right : C i ≤ U)).op z = t i := hz i
  have he := congrArg (M.presheaf.map (homOfLE (le_inf h l)).op) eq
  rw [← Functor.map_comp_apply, res] at he
  exact he

theorem Compatible.compare (cover : iSup D = ⊤)
    {s : Γ(L.obj, U)} {t : Γ(L.obj, V)} {a : Generates L s} {d : Generates L t}
    {x : Γ(X.relativeDifferentials k, U)} {y : Γ(X.relativeDifferentials k, V)}
    (hx : F.Compatible b a x) (hy : F.Compatible b d y) (u : W ≤ U) (v : W ≤ V) :
    (X.relativeDifferentials k).presheaf.map (homOfLE v).op y -
      (X.relativeDifferentials k).presheaf.map (homOfLE u).op x =
      (a.restrict (homOfLE u)).change k (d.restrict (homOfLE v)) := by
  let M := X.relativeDifferentials k
  let G : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  let C (i : ι) := D i ⊓ W
  have cov : W ≤ iSup C := by simp [C, ← iSup_inf_eq, cover]
  refine G.eq_of_locally_eq' C W (fun _ ↦ homOfLE inf_le_right) cov _ _ (fun i ↦ ?_)
  change M.presheaf.map (homOfLE (inf_le_right : C i ≤ W)).op _ = M.presheaf.map _ _
  dsimp only [M]
  rw [map_sub, ← Functor.map_comp_apply, ← Functor.map_comp_apply, Generates.change_res,
    ← op_comp, ← op_comp, homOfLE_comp, homOfLE_comp, hx i _ inf_le_left, hy i _ inf_le_left,
    add_sub_add_left_eq_sub, sub_eq_iff_eq_add']
  rw [← Generates.change_add k ((F.gen i).restrict (homOfLE (inf_le_left : C i ≤ D i)))
    (a.restrict (homOfLE (inf_le_right.trans u))) (d.restrict (homOfLE (inf_le_right.trans v)))]
  congr 1
  simp only [Generates.change, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp]

end LocalFrames
end Surfaces.Eff
