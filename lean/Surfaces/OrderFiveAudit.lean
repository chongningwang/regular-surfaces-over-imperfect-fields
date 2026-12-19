import OrderFive.Optimal
import Lean.Util.CollectAxioms
import Lean.Util.Path

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

-- Check the full statement, including the particular field and geometric nonnormality.
example (adjunction : SurfaceLib.Canonical.ClassicalAdjunction) :
    let k := FractionRing (MvPolynomial (Fin 2) (ZMod 5))
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of k))) (ω : InvertibleSheaf X),
      RegularSurface k X ∧ IsCanonical k X ω ∧ TestDegrees k X ω (· = 0) ∧
      ¬ geometrically IsNormalScheme (X ↘ Spec (.of k)) ∧
        TrivialAlbanese k X ∧ orderOf (mk ω) = 5 := by
  obtain ⟨X, o, ω, h, d, num, nn, a, e⟩ := order_five adjunction
  exact ⟨X, o, ω, h, d, (numTrivial_mk ω).mp num, nn, a, e⟩

#print SurfaceLib.Canonical.ClassicalAdjunction
#print SurfaceLib.Canonical.TopDuality
#print Surfaces.Eff.ExampleC
#check order_five
#print axioms Surfaces.Eff.legacy_rigidity
#print axioms Surfaces.Eff.legacy_dual
#print axioms Surfaces.Eff.legacy_power
#print axioms Surfaces.Eff.order_five

example (th : UniformInputs.{0})
    (formula : ∀ k : Type, ∀ [Field k], NoetherFormula (AlgebraicClosure k))
    (change : ∀ k : Type, ∀ [Field k], AlbaneseChange k (AlgebraicClosure k))
    (e : PicardExampleInputs) : IsLeast {n : ℕ | 0 < n ∧ PicardExponent.{0} n} 30 :=
  picard_least th formula change e

#print PicardExampleInputs
#check picard_optimal
#print axioms Surfaces.Eff.picard_necessary
#print axioms Surfaces.Eff.picard_least

-- The sources in the parent directory are also checked by their original versioned audits.
-- Check the entire imported portion again here on the new toolchain.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut sources : NameSet := ({} : NameSet).insert `OrderFive
  for file in ← System.FilePath.walkDir "OrderFive" do
    if file.extension != some "lean" then continue
    let mod ← moduleNameOfFileName file none
    unless (env.getModuleIdx? mod).isSome do throwError "Missing import for {file}"
    sources := sources.insert mod
  let mut programs : NameSet := {}
  for mod in env.header.moduleNames do
    if (`OrderFive).isPrefixOf mod && !sources.contains mod then
      throwError "No source for {mod}"
    if #[`OrderFive, `Eff, `Red61, `SurfaceLib, `SurfaceCompat].any (·.isPrefixOf mod) then
      programs := programs.insert mod
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless programs.contains mod do continue
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    count := count + 1
  logInfo m!"Checked {count} declarations in {programs.size} example and comparison modules."
