-- From lean/Surfaces, with the project built:
-- lake env lean ../../presentations/PullbackDemo.lean
import Surfaces.Eff.StrictInputs

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

universe u

#check pullback_pow
#check pullback_one
#print NefBound
#check curve_witness
#check curve_power_of_change
#check curve_power

-- The last step of one ruled branch of Strict.nef_power.
theorem powerFromBase {X B : Scheme.{u}} (g : X ⟶ B)
    {L : LineBundleClass X} {M : LineBundleClass B} {p : ℕ}
    (eq : L = pullback g M) (pow : M ^ p = 1) :
    L ^ p = 1 := by
  rw [eq, ← pullback_pow, pow, pullback_one]

#print axioms powerFromBase

-- Check that the smaller set of inputs still proves the original target.
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example [CharP k 5] (geom : SurfaceGeometryIn.{u} 5)
    (test : RootNormality k 5) (abel : CurveAbel k) : NefBound k X 5 :=
  Strict.nef geom test (fun h ↦ by omega) abel (fun h ↦ by omega) (fun h ↦ by omega)

#check Strict.trivial_case
#check Strict.nef_power
#check nef_nontrivial
#check Strict.nef
#print axioms Strict.nef
