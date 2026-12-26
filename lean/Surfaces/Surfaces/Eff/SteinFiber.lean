/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SteinBoundary
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! # Connectedness of the fiber over a principal closed point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff.Stein

universe u

variable {X B : Scheme.{u}}

private theorem zero_on {U : X.Opens} {z r : Γ(X, ⊤)} (a : Γ(X, U))
    (eq : res U z = res U r * a) {x : X} (hx : x ∈ U) (hz : x ∈ X.basicOpen z) :
    x ∈ X.basicOpen r := by
  have m : x ∈ X.basicOpen (res U z) := by
    rw [show res U z = X.presheaf.map U.leTop.op z from rfl, Scheme.basicOpen_res]
    exact ⟨hx, hz⟩
  rw [eq, Scheme.basicOpen_mul] at m
  exact X.basicOpen_restrict U.leTop r m.1

/-- All functions descend, so the two values of a separating function
would have to occur over the same point of the base. -/
theorem principal [_root_.IsNoetherian Γ(X, ⊤) (Cohomology (unit X) 1)]
    (g : X ⟶ B) [IsIso g.appTop] (b : B) (t : Γ(B, ⊤))
    (loc : ∀ y : B, y ∈ B.basicOpen t ↔ y ≠ b) :
    _root_.IsPreconnected (g ⁻¹' {b}) := by
  rw [isPreconnected_closed_iff]
  rintro C D hc hd cov ⟨x, hx, cx⟩ ⟨y, hy, dy⟩
  by_contra disj
  let S := g ⁻¹' ({b} : Set B)
  have cl : IsClosed S := by
    have e : S = g ⁻¹' (B.basicOpen t : Set B)ᶜ := by
      ext w
      simp [S, loc]
    rw [e]
    exact (B.basicOpen t).isOpen.isClosed_compl.preimage g.continuous
  let U : X.Opens := ⟨(S ∩ D)ᶜ, (cl.inter hd).isOpen_compl⟩
  let V : X.Opens := ⟨(S ∩ C)ᶜ, (cl.inter hc).isOpen_compl⟩
  have cover : U ⊔ V = ⊤ := by
    refine top_unique fun w _ ↦ or_iff_not_imp_left.mpr fun out h ↦ ?_
    exact out (show w ∈ U from fun h' ↦ disj ⟨w, h.1, h.2, h'.2⟩)
  let r := g.appTop t
  have eq : X.basicOpen r = g ⁻¹ᵁ B.basicOpen t := (Scheme.preimage_basicOpen g t).symm
  have mem (w : X) : w ∈ X.basicOpen r ↔ w ∉ S := by rw [eq]; exact loc (g w)
  have le : U ⊓ V ≤ X.basicOpen r := by
    intro w hw
    apply (mem w).mpr
    exact fun h ↦ (cov h).elim (fun a ↦ hw.2 ⟨h, a⟩) (fun a ↦ hw.1 ⟨h, a⟩)
  obtain ⟨z, a, d, ha, hd⟩ := separate U V cover r le
  have xu : x ∈ U := fun h ↦ disj ⟨x, hx, cx, h.2⟩
  have yv : y ∈ V := fun h ↦ disj ⟨y, hy, h.2, dy⟩
  have nz : x ∉ X.basicOpen z := fun h ↦ (mem x).mp (zero_on a ha xu h) hx
  have nz' : y ∉ X.basicOpen (1 - z) := by
    have e : res V (1 - z) = res V r * (-d) := by rw [map_sub, map_one, hd]; ring
    exact fun h ↦ (mem y).mp (zero_on (-d) e yv h) hy
  have yz : y ∈ X.basicOpen z := by
    have m : y ∈ X.basicOpen (z + (1 - z)) := by rw [add_sub_cancel, Scheme.basicOpen_one]; trivial
    exact (X.basicOpen_add_le _ _ m).resolve_right nz'
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso g.appTop).2 z
  have e : X.basicOpen z = g ⁻¹ᵁ B.basicOpen w := by rw [← hw]; exact (g.preimage_basicOpen w).symm
  rw [e] at nz yz
  have same : g x = g y := (show g x = b from hx).trans (show g y = b from hy).symm
  exact nz (show g x ∈ B.basicOpen w from same.symm ▸ (show g y ∈ B.basicOpen w from yz))

end Surfaces.Eff.Stein
