import Eff.YExample
import OrderFive.Duality
import OrderFive.Geometry
import OrderFive.Tensor
import Surfaces.Eff.OrderExample

/-! # Exact canonical order five over the rational function field in two variables -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

noncomputable section

open Red61.Fields SurfaceLib.Canonical

/-- The quotient surface over its explicit field of constants. -/
theorem order_five_over_constants (adjunction : ClassicalAdjunction) :
    ExampleC ell 5 := by
  let Y := _root_.Eff.Y
  let _ : Y.Over (Spec (.of ell)) := ⟨_root_.Eff.yToBase⟩
  obtain ⟨-, proj, prop, int, dim, reg, constants, -, nn⟩ := _root_.Eff.y_example
  have normal : _root_.Eff.IsNormalScheme = (IsNormalScheme : ObjectProperty Scheme.{0}) :=
    funext fun _ ↦ propext isNormalScheme_iff_forall_stalk.symm
  rw [normal] at nn
  have h : RegularSurface ell Y := ⟨int, dim, reg, prop,
    legacy_projective (X := Y) (k := ell) prop proj, constants⟩
  obtain ⟨⟨M, ⟨d⟩⟩, order, alb⟩ := _root_.Eff.case_C_p5 adjunction legacy_rigidity
  have := d.finitePresentation
  have inv := legacy_invertible (M := M) (n := 4) ((order M d 5).mpr dvd_rfl)
  let ω : InvertibleSheaf Y := ⟨M, inv⟩
  have can : IsCanonical ell Y ω := legacy_dual (X := Y) (k := ell) d
  exact ExampleC.of_powers h can nn (legacy_albanese (X := Y) (k := ell) alb) (by decide)
    fun n ↦ (legacy_power ω n).trans (order M d n)

/-- Eff, Theorem `prop:order-five-intro`, including trivial Albanese.
The only parameter is the classical normalized duality statement for
regular surfaces over a finitely generated extension of the prime field. -/
theorem order_five (adjunction : ClassicalAdjunction) :
    ExampleC (FractionRing (MvPolynomial (Fin 2) (ZMod 5))) 5 :=
  (order_five_over_constants adjunction).transport baseEquiv.symm

end

end Surfaces.Eff
