import TauCeti.AlgebraicGeometry.LineBundle.Power
import Surfaces.Eff.TensorUnit
import SurfaceLib.LineBundle.RationalLine

/-! # Sheafified tensor powers and the Picard group -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

noncomputable section

open MonoidalCategory SurfaceLib.LineBundle Red61

variable {X : Scheme.{0}}

/-- One step in the recursive sheafification is the monoidal product. -/
def legacyStep (M : X.Modules) (n : ℕ) :
    tensorPower M n ⊗ M ≅ tensorPower M (n + 1) :=
  SheafOfModules.tensorUnderlyingIso (R := X.sheaf) (tensorPower M n) M

theorem legacy_invertible {M : X.Modules} [M.IsQuasicoherent] {n : ℕ}
    (u : Nonempty (tensorPower M (n + 1) ≅ structureSheafModule X)) :
    SheafOfModules.isInvertible X M := by
  have qc (m : ℕ) : (tensorPower M m).IsQuasicoherent := by
    induction m with
    | zero => exact inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent
    | succ m ih =>
      exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (legacyStep M m)
        (inferInstanceAs (tensorPower M m ⊗ M).IsQuasicoherent)
  have := qc n
  obtain ⟨e⟩ := u
  exact invertible_of_tensor_unit ((β_ M (tensorPower M n)) ≪≫ legacyStep M n ≪≫ e)

/-- Invertible sheaves have the same powers in both conventions. -/
def legacyPowerIso (L : InvertibleSheaf X) (n : ℕ) :
    (L.tensorPow n).obj ≅ tensorPower L.obj n := by
  induction n with
  | zero =>
    rw [InvertibleSheaf.tensorPow_zero]
    exact InvertibleSheaf.trivialObjIsoUnit X
  | succ n ih =>
    rw [InvertibleSheaf.tensorPow_succ]
    exact InvertibleSheaf.tensorProductObjIso _ _ ≪≫ (ih ⊗ᵢ Iso.refl L.obj) ≪≫
      legacyStep L.obj n

theorem legacy_power (L : InvertibleSheaf X) (n : ℕ) :
    mk L ^ n = 1 ↔ Nonempty (tensorPower L.obj n ≅ structureSheafModule X) := by
  rw [← mk_tensorPow, mk_eq_one_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(legacyPowerIso L n).symm ≪≫ e⟩,
    fun ⟨e⟩ ↦ ⟨legacyPowerIso L n ≪≫ e⟩⟩

end

end Surfaces.Eff
