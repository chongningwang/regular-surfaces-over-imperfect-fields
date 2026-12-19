/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalTransition

/-! # A power of the normal bundle from its local coefficients
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Retraction DivisorFrame

variable {S : Scheme.{u}} {I : S.IdealSheafData} {eff : I.IsEffectiveCartier}
  [IsIntegral S]

theorem normal_section [IsIntegral I.subscheme] (a : DivisorFrame eff)
    (nt : a.parameter ≠ 0)
    (d : ℕ) (c : I.subscheme.functionField) (nc : c ≠ 0)
    (regular : ∀ (b : DivisorFrame eff) (u : ring I.subschemeι), u * a.parameter = b.parameter →
      ∀ x : I.subscheme, I.subschemeι x ∈ b.U → residue I.subschemeι u ^ d * c ∈ curveRing x)
    {P : InvertibleSheaf I.subscheme} (rep : mk P = (mk (pulled (eff := eff)) ^ d)⁻¹) :
    ∃ t : Γ(P.obj, ⊤), t ≠ 0 := by
  have ratio (b : DivisorFrame eff) : ∃ u, u * a.parameter = b.parameter :=
    (Ideal.mem_span_singleton'.mp (by rw [← a.kernel]; exact b.zero))
  choose u hu using ratio
  let q (b : DivisorFrame eff) := residue I.subschemeι (u b) ^ d * c
  choose f hf using fun b ↦ Scheme.exists_germToFunctionField_eq_of_forall_mem_range
    (X := I.subscheme) (U := b.chart) (f := q b) (regular b _ (hu b))
  refine dual_section d rep chart ?_ frame generates f ⟨a, ?_⟩ ?_
  · intro x _
    obtain ⟨b, hb⟩ := divisor_frame eff x
    exact (le_iSup chart b : b.chart ≤ _) hb
  · have ua : u a = 1 := mul_right_cancel₀ nt ((hu a).trans (one_mul _).symm)
    intro zero
    have eq := hf a
    rw [zero, map_zero] at eq
    apply nc
    simpa only [q, ua, map_one, one_pow, one_mul] using eq.symm
  intro b b' r eq
  obtain ⟨v, val, res⟩ := b.transition b' r eq
  have vc : v * u b = u b' :=
    mul_right_cancel₀ nt (by rw [mul_assoc, hu, val, hu])
  apply I.subscheme.germToFunctionField_injective _
  have restrict {U V : I.subscheme.Opens} [Nonempty U] [Nonempty V] (l : U ⟶ V)
      (s : Γ(I.subscheme, V)) :
      I.subscheme.germToFunctionField U (I.subscheme.presheaf.map l.op s) =
        I.subscheme.germToFunctionField V s :=
    I.subscheme.presheaf.germ_res_apply l _ (Scheme.genericPoint_mem _) s
  rw [map_mul, map_pow, restrict, restrict, hf, hf, ← res]
  unfold q
  rw [← mul_assoc, ← mul_pow, ← map_mul, vc]

theorem normal_power {k : Type u} [Field k] [I.subscheme.Over (Spec (.of k))]
    [I.subscheme.IsCurveOver k] (a : DivisorFrame eff) (nt : a.parameter ≠ 0)
    (deg : eulerDegree k (mk (pulled (eff := eff)))⁻¹ = 0)
    (d : ℕ) (c : I.subscheme.functionField) (nc : c ≠ 0)
    (regular : ∀ (b : DivisorFrame eff) (u : ring I.subschemeι), u * a.parameter = b.parameter →
      ∀ x : I.subscheme, I.subschemeι x ∈ b.U → residue I.subschemeι u ^ d * c ∈ curveRing x) :
    (mk (pulled (eff := eff)))⁻¹ ^ d = 1 := by
  obtain ⟨P, rep⟩ := mk_surjective ((mk (pulled (eff := eff)) ^ d)⁻¹)
  obtain ⟨t, ne⟩ := normal_section a nt d c nc regular rep
  rw [inv_pow, ← rep]
  apply degree_zero_section (k := k) _ t ne
  rw [rep, ← inv_pow, degree_pow, deg, mul_zero]

end Surfaces.Eff
