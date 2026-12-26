/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartTransport

/-! # Canonical pairing frames for a finite torsor -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped TensorProduct CategoryTheory.MonObj

namespace Surfaces.Eff

universe u

open LineFrame FixedDual

variable {k : Type u} [Field k] {H T X Y : Over (Spec (.of k))}
  {q : Y ⟶ X} [GrpObj H] {d : PointAction H Y} {K : InvertibleSheaf Y.left}
  {L : InvertibleSheaf X.left} {n : ℕ}

def LineFrame.scaleEquiv {U V : Scheme.{u}} {N : InvertibleSheaf V} {p : U ⟶ V}
    (u : Γ(U, ⊤)ˣ) : LineFrame N p ≃ LineFrame N p where
  toFun := scale u
  invFun := scale u⁻¹
  left_inv b := by rw [← scale_mul, inv_mul_cancel, scale_one]
  right_inv b := by rw [← scale_mul, mul_inv_cancel, scale_one]

namespace FiniteTorsor

open AffineTest

variable (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)

/-- Change from the universal torsor coordinates to the given chart, with
the quotient of the two dual generators evaluated at its marked section. -/
def pairingOfLink (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
    (i : Link K q.left L) : PairingFrames q L (h.inducedAction i) I.form where
  frame := fun {_ x _} C {_} hx ↦
    (along i x.left hx).trans (scaleEquiv (scalar h M I C))
  scale := by
    intro T x z C w hx u b
    change scale _ (along i x.left hx (scale u b)) = scale u (scale _ (along i x.left hx b))
    rw [along_scale, ← scale_mul, ← scale_mul, mul_comm]
  restrict := by
    intro T W x z C a y v D e _ hc r s hx hy ha b
    subst y
    change (scale (scalar h M I C) (along i x.left hx b)).res a.left ha =
      scale (scalar h M I D) (along i (a ≫ x).left hy (b.res a.left rfl))
    rw [res_scale, along_res i x.left hx a.left hy ha]
    exact scalar_res h M I C D a rfl hc _
  affine := fun {_ x _} C {_} hx {R} _ _ a _ hp b ↦
    scale (AffineTest.unit k R (value h M I C a hp)) ((along i x.left hx b).res a.left rfl)
  specialize := by
    intro T x z C w hx R _ _ a hf b
    change (scale (scalar h M I C) (along i x.left hx b)).res a.left rfl = _
    rw [res_scale, scalar_spec]
  transport := by
    intro T s x y z z' C D R _ _ a σ p ep he e w hx hy φ ψ hf hg fix b
    have eq := value_transport h M I s C D a σ
      (he.trans (substitution D a σ.toAlgHom p ep).symm) e hf hg fix
    change scale (AffineTest.unit k R (value h M I C a hg))
      ((along i x.left hx (h.liftFrames i s x e b)).res a.left rfl) = _
    rw [eq, h.liftFrames_spec i s x e hx hy]

/-- The linearization defined by the trace-normalized universal chart. -/
def canonicalAction (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
    (hy : TopLine n Y K) (hx : TopLine n X L) : FrameAction d K :=
  h.inducedAction (h.canonicalLink M I hy hx)

/-- All chart data for the chosen torsor are constructed from the dualizing
properties and the integral. -/
def canonicalPairing (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
    (hy : TopLine n Y K) (hx : TopLine n X L) :
    PairingFrames q L (h.canonicalAction M I hy hx) I.form :=
  h.pairingOfLink M I (h.canonicalLink M I hy hx)

end FiniteTorsor

/-- Lemma 8.1 for the action transported from the quotient via finite duality. -/
theorem canonical_character_descent_of_integral [IsFinite H.hom] [IsIso Y.hom.appTop]
    (h : FiniteTorsor d q) (M : HopfModel H) (I : BiIntegral k M.A)
    (hy : TopLine n Y K) (hx : TopLine n X L) (finite : IsOfFinOrder (mk K)) :
    ∃! χ, FiniteCanonicalCharacter (h.canonicalAction M I hy hx) L χ := by
  have : IsProper Y.hom := hy.1
  exact canonical_character_descent_of_pairing h M I (h.canonicalPairing M I hy hx) finite

/-- In each of the three group cases we obtain the character and the order
formula with no separate comparison hypothesis. -/
theorem canonical_character_descent_of_torsor [IsFinite H.hom] [IsIso Y.hom.appTop]
    (h : FiniteTorsor d q) (cases : CharacterCases H)
    (hy : TopLine n Y K) (hx : TopLine n X L) (finite : IsOfFinOrder (mk K)) :
    ∃ (M : HopfModel H) (I : BiIntegral k M.A),
      ∃! χ, FiniteCanonicalCharacter (h.canonicalAction M I hy hx) L χ := by
  obtain ⟨M⟩ := hopfModel H
  obtain ⟨I⟩ := M.integral cases
  exact ⟨M, I, canonical_character_descent_of_integral h M I hy hx finite⟩

end Surfaces.Eff
