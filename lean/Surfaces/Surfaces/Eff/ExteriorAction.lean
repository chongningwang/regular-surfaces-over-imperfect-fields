/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExteriorFrames
public import Surfaces.Eff.TorsorIndependence

/-! # Exterior action in global frames and its uniqueness -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff

universe u
open LineFrame

variable {k : Type u} [Field k] {H A C Y : Over (Spec (.of k))} [GrpObj H]
  {K : InvertibleSheaf A.left} {L : InvertibleSheaf C.left}
  {d : PointAction H A} {c : PointAction H C}
  {b : LineFrame K (𝟙 A.left)} {e : LineFrame L (𝟙 C.left)}
  {r : FrameAction d K} {t : FrameAction c L} {χ ψ : Γ(H.left, ⊤)ˣ}

theorem FrameEigen.unique_action {p : FrameAction d K} (a : FrameEigen r b χ)
    (a' : FrameEigen p b χ) : r = p := by
  apply FrameAction.ext_pull
  intro T s x y h w
  subst y
  obtain ⟨u, rfl, -⟩ := exists_scale (b.atPoint (d.act s x)) w
  rw [r.scale, p.scale, a, a']

theorem FrameEigen.change [IsIso A.hom.appTop] (a : FrameEigen r b χ)
    (b' : LineFrame K (𝟙 A.left)) : FrameEigen r b' χ := by
  obtain ⟨u, rfl, -⟩ := exists_scale b b'
  obtain ⟨v, rfl⟩ := (unitMap_bijective A.hom).surjective u
  intro T s x
  have step (y : T ⟶ A) :
      (scale (unitMap A.hom v) b).atPoint y = scale (unitMap T.hom v) (b.atPoint y) := by
    unfold atPoint
    rw [res_scale, ← unitMap_comp, Over.w]
  rw [step, step, r.scale, a, ← scale_mul, ← scale_mul, mul_comm]

theorem FrameEigen.tensorFrames {p : FrameAction (d.prod c) (exterior A C K L)}
    (a : FrameEigen r b χ) (l : FrameEigen t e ψ)
    (f : FrameEigen p (globalBox b e) (χ * ψ)) : TensorFrames r t p b e := by
  refine ⟨globalBox b e, ?_⟩
  intro T s z u v x y hu hv
  have eu := scale_inj ((a s x).symm.trans hu)
  have ev := scale_inj ((l s y).symm.trans hv)
  rw [f, map_mul, eu, ev]

theorem tensorFrames_iff [IsIso (A ⊗ C).hom.appTop]
    {p : FrameAction (d.prod c) (exterior A C K L)}
    (a : FrameEigen r b χ) (l : FrameEigen t e ψ) :
    TensorFrames r t p b e ↔ FrameEigen p (globalBox b e) (χ * ψ) := by
  refine ⟨?_, fun h ↦ a.tensorFrames l h⟩
  rintro ⟨w, hw⟩
  have f : FrameEigen p w (χ * ψ) := by
    intro T s z
    rw [map_mul]
    exact hw s z _ _ (a s _) (l s _)
  exact fun {_} s z ↦ f.change (globalBox b e) s z

def exteriorAction (b : LineFrame K (𝟙 A.left)) (e : LineFrame L (𝟙 C.left))
    (d : PointAction H A) (c : PointAction H C) (a : IsCharacter H χ)
    (l : IsCharacter H ψ) : FrameAction (d.prod c) (exterior A C K L) :=
  dualAction (globalBox b e) (d.prod c) (fun s ↦ (unitMap s.left (χ * ψ))⁻¹)
    (by
      intro T
      have one {v : Γ(H.left, ⊤)ˣ} (f : IsCharacter H v) :
          unitMap (1 : T ⟶ H).left v = 1 := by
        have eq := f (1 : T ⟶ H) 1
        rw [one_mul] at eq
        exact mul_left_cancel ((mul_one _).trans eq).symm
      rw [map_mul, one a, one l, one_mul, inv_one])
    (by
      intro T s v
      simp only [map_mul, a s v, l s v, mul_inv]
      ac_rfl)
    (by intro T W f s; rw [map_inv, ← unitMap_comp]; rfl)

theorem exteriorAction_eigen (a : IsCharacter H χ) (l : IsCharacter H ψ) :
    FrameEigen (exteriorAction b e d c a l) (globalBox b e) (χ * ψ) := by
  intro T s z
  let w := globalBox b e
  let y := (d.prod c).act s z
  let u := unitMap s.left (χ * ψ)
  change rebase w z y u⁻¹⁻¹ (w.atPoint y) = scale u (w.atPoint z)
  simpa only [inv_inv, scale_one, mul_one] using rebase_apply w z y 1 u⁻¹⁻¹

/-- The abstract product condition identifies the entire action on all local frames. -/
theorem tensorFrames_iff_action [IsIso (A ⊗ C).hom.appTop]
    {p : FrameAction (d.prod c) (exterior A C K L)}
    (a : FrameEigen r b χ) (l : FrameEigen t e ψ)
    (f : IsCharacter H χ) (g : IsCharacter H ψ) :
    TensorFrames r t p b e ↔ p = exteriorAction b e d c f g := by
  rw [tensorFrames_iff a l]
  constructor
  · intro h
    exact h.unique_action (exteriorAction_eigen f g)
  · rintro rfl
    exact fun {_} s z ↦ exteriorAction_eigen f g s z

/-- Pulling the two factors separately and then taking their exterior product
agrees with pulling the tensor, even after independent changes of local basis. -/
theorem exteriorAction_box (a : FrameEigen r b χ) (l : FrameEigen t e ψ)
    (f : IsCharacter H χ) (g : IsCharacter H ψ)
    {T : Over (Spec (.of k))} (s : T ⟶ H) (z : T ⟶ A ⊗ C)
    (u v : Γ(T.left, ⊤)ˣ) :
    let y := (d.prod c).act s z
    let x := z ≫ fst A C
    let w := z ≫ snd A C
    (exteriorAction b e d c f g).pull s z rfl
      (box y (scale u (b.atPoint _)) (scale v (e.atPoint _))) =
      box z (r.pull s x rfl (scale u (b.atPoint _))) (t.pull s w rfl (scale v (e.atPoint _))) := by
  intro y x w
  rw [box_scale, ← globalBox_at, FrameAction.scale, exteriorAction_eigen, r.scale,
    t.scale, a, l, ← scale_mul, ← scale_mul, ← scale_mul, box_scale, globalBox_at, map_mul]
  congr 1
  ac_rfl

end Surfaces.Eff
