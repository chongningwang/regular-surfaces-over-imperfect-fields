import Eff.YExample
import OrderFive.Comparison
import OrderFive.Geometry
import OrderFive.Red61
import OrderFive.Tensor
import Surfaces.Eff.OrderExample

/-! # Exact canonical order five over the rational function field in two variables -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

noncomputable section

open Red61.Fields SurfaceLib.Canonical

/-- The quotient surface over its explicit field of constants. -/
theorem order_five_over_constants_of_duality (dual : OrderFive.YDuality) :
    ExampleC ell 5 := by
  let Y := _root_.Eff.Y
  let _ : Y.Over (Spec (.of ell)) := ⟨_root_.Eff.yToBase⟩
  obtain ⟨-, proj, prop, int, dim, reg, constants, -, nn⟩ := _root_.Eff.y_example
  have normal : _root_.Eff.IsNormalScheme = (IsNormalScheme : ObjectProperty Scheme.{0}) :=
    funext fun _ ↦ propext isNormalScheme_iff_forall_stalk.symm
  rw [normal] at nn
  have h : RegularSurface ell Y := ⟨int, dim, reg, prop,
    legacy_projective (X := Y) (k := ell) prop proj, constants⟩
  obtain ⟨fp, tr⟩ := dual
  have inv := legacy_invertible (M := _root_.Eff.yOmega) (n := 4)
    ((_root_.Eff.omega_tensorPower_trivial_iff 5).mpr dvd_rfl)
  let ω : InvertibleSheaf Y := ⟨_root_.Eff.yOmega, inv⟩
  have can : IsCanonical ell Y ω := tr
  have alb := _root_.Eff.y_albanese_is_base legacy_rigidity
  exact ExampleC.of_powers h can nn (legacy_albanese (X := Y) (k := ell) alb) (by decide)
    fun n ↦ (legacy_power ω n).trans (_root_.Eff.omega_tensorPower_trivial_iff n)

theorem order_five_of_duality (dual : OrderFive.YDuality) :
    ExampleC (FractionRing (MvPolynomial (Fin 2) (ZMod 5))) 5 :=
  (order_five_over_constants_of_duality dual).transport baseEquiv.symm

/-- The order-five surface over its field of constants, with the explicit dualizing line. -/
theorem order_five_over_constants_unconditional : ExampleC ell 5 :=
  order_five_over_constants_of_duality OrderFive.yDuality

/-- The exact order-five example over the rational function field. -/
theorem order_five_unconditional :
    ExampleC (FractionRing (MvPolynomial (Fin 2) (ZMod 5))) 5 :=
  order_five_of_duality OrderFive.yDuality

theorem order_five_over_constants (adjunction : ClassicalAdjunction) :
    ExampleC ell 5 :=
  order_five_over_constants_of_duality (OrderFive.of_adjunction adjunction)

/-- Eff, Theorem `prop:order-five-intro`, including trivial Albanese.
The only parameter is the classical normalized duality statement for
regular surfaces over a finitely generated extension of the prime field. -/
theorem order_five (adjunction : ClassicalAdjunction) :
    ExampleC (FractionRing (MvPolynomial (Fin 2) (ZMod 5))) 5 :=
  (order_five_over_constants adjunction).transport baseEquiv.symm

end

end Surfaces.Eff
