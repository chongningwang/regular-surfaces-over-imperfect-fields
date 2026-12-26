import OrderFive.Optimal
import Lean.Util.CollectAxioms
import Lean.Util.Path

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

-- Check Red 6.1 without any adjunction or duality parameter.
section
open Red61 Red61.Fields Red61.Contraction SurfaceLib.Canonical SurfaceLib.Projective

example :
    Nonempty (FractionRing (MvPolynomial (Fin 2) (ZMod 5)) ≃+* ell) ∧
      IsProjectiveOver ell sToBase ∧ IsProper sToBase ∧ IsIntegral S ∧
      topologicalKrullDim S = 2 ∧
      (∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)) ∧
      Function.Bijective (globalScalarMap ell sToBase) ∧ ¬ GeometricallyReduced sToBase ∧
      (∃ K : S.Modules, Nonempty (TopDuality ell sToBase 2 K)) ∧
      ∀ (K : S.Modules) (_ : TopDuality ell sToBase 2 K),
        Nonempty (K ≅ structureSheafModule S) ∧ IsCurveNumericallyTrivial ell sToBase K :=
  Eff.theorem_6_1_unconditional

#print axioms Eff.theorem_6_1_unconditional
end

-- Check the full statement, including the particular field and geometric nonnormality.
example :
    let k := FractionRing (MvPolynomial (Fin 2) (ZMod 5))
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of k))) (ω : InvertibleSheaf X),
      RegularSurface k X ∧ IsCanonical k X ω ∧ TestDegrees k X ω (· = 0) ∧
      ¬ geometrically IsNormalScheme (X ↘ Spec (.of k)) ∧
        TrivialAlbanese k X ∧ orderOf (mk ω) = 5 := by
  obtain ⟨X, o, ω, h, d, num, nn, a, e⟩ := order_five_unconditional
  exact ⟨X, o, ω, h, d, (numTrivial_mk ω).mp num, nn, a, e⟩

#print SurfaceLib.Canonical.ClassicalAdjunction
#print SurfaceLib.Canonical.TopDuality
#print Surfaces.Eff.ExampleC
#check order_five
#check OrderFive.line_comparison
#check OrderFive.yDuality
#check order_five_unconditional
#check canonical_least_of_upper
#check picard_least_of_upper
#print axioms Surfaces.Eff.OrderFive.Weight.top
#print axioms Surfaces.Eff.OrderFive.Weight.detect
#print axioms Surfaces.Eff.OrderFive.line_comparison
#print axioms Surfaces.Eff.OrderFive.yDuality
#print axioms Surfaces.Eff.order_five_unconditional
#print axioms Surfaces.Eff.canonical_necessary_unconditional
#print axioms Surfaces.Eff.picard_necessary_unconditional
#print axioms Surfaces.Eff.canonical_least_of_upper
#print axioms Surfaces.Eff.picard_least_of_upper
#print Surfaces.Eff.OrderFive.YDuality
#print Surfaces.Eff.OrderFive.SDuality
#print Surfaces.Eff.OrderFive.TwistRanks
#print Surfaces.Eff.OrderFive.SectionTest
#print Surfaces.Eff.OrderFive.UpperBound
#check OrderFive.sDuality_iff_upper
#check OrderFive.s_upper
#check OrderFive.upper
#check OrderFive.sDuality
#check OrderFive.canonical_line
#check OrderFive.of_line_comparison
#check OrderFive.line_of_upper
#print axioms Surfaces.Eff.OrderFive.Residue.witness_res
#print axioms Surfaces.Eff.OrderFive.Residue.top_nonzero
#print axioms Surfaces.Eff.OrderFive.s_top_nonzero
#print axioms Surfaces.Eff.OrderFive.noncoboundary
#print axioms Surfaces.Eff.OrderFive.s_lower
#print axioms Surfaces.Eff.OrderFive.sDuality_iff_upper
#print axioms Surfaces.Eff.OrderFive.s_upper
#print axioms Surfaces.Eff.OrderFive.upper
#print axioms Surfaces.Eff.OrderFive.sDuality
#print axioms Surfaces.Eff.OrderFive.canonical_line
#print axioms Surfaces.Eff.OrderFive.of_line_comparison
#print axioms Surfaces.Eff.OrderFive.line_of_upper
#check OrderFive.sDuality_iff_top
#check OrderFive.sDuality_iff_sections
#check OrderFive.line_of_sections
#print axioms Surfaces.Eff.TraceExtension.of_cofinal_powers
#print axioms Surfaces.Eff.OrderFive.sDuality_iff_top
#print axioms Surfaces.Eff.OrderFive.sDuality_iff_ranks
#print axioms Surfaces.Eff.OrderFive.sDuality_iff_sections
#print axioms Surfaces.Eff.OrderFive.affine_triple
#print axioms Surfaces.Eff.OrderFive.of_sections
#check OrderFive.line
#check OrderFive.of_comparison
#print axioms Surfaces.Eff.OrderFive.yDuality_iff
#print axioms Surfaces.Eff.OrderFive.rhoSplit
#print axioms Surfaces.Eff.OrderFive.flat
#print axioms Surfaces.Eff.OrderFive.line
#print axioms Surfaces.Eff.OrderFive.of_comparison
#print axioms Surfaces.Eff.order_five_of_duality
#print axioms Surfaces.Eff.canonical_necessary_of_duality
#print axioms Surfaces.Eff.picard_necessary_of_duality
#print axioms Surfaces.Eff.legacy_rigidity
#print axioms Surfaces.Eff.legacy_dual
#print axioms Surfaces.Eff.legacy_power
#print axioms Surfaces.Eff.order_five

example (th : UniformInputs.{0})
    (adj : SurfaceLib.Canonical.ClassicalAdjunction) :
    IsLeast {n : ℕ | 0 < n ∧ CanonicalExponent.{0} (fun _ ↦ True) n} 60 :=
  canonical_least_of_adjunction th adj

#print axioms Surfaces.Eff.canonical_necessary_of_adjunction
#print axioms Surfaces.Eff.canonical_optimal_of_adjunction
#print axioms Surfaces.Eff.canonical_least_of_adjunction

#check canonical_optimal
#print axioms Surfaces.Eff.canonical_necessary
#print axioms Surfaces.Eff.canonical_least

example (adjunction : SurfaceLib.Canonical.ClassicalAdjunction)
    {n : ℕ} (h : PicardExponent.{0} n) : 30 ∣ n :=
  picard_necessary_of_adjunction adjunction h

#print axioms Surfaces.Eff.picard_necessary_of_adjunction

example (th : UniformInputs.{0})
    (formula : ∀ k : Type, ∀ [Field k], NoetherFormula (AlgebraicClosure k))
    (change : ∀ k : Type, ∀ [Field k], AlbaneseChange k (AlgebraicClosure k))
    (e : PicardExampleInputs) : IsLeast {n : ℕ | 0 < n ∧ PicardExponent.{0} n} 30 :=
  picard_least th formula change e

#print PicardExampleInputs
#check picard_optimal
#print axioms Surfaces.Eff.picard_necessary
#print axioms Surfaces.Eff.picard_least
#print axioms Surfaces.Eff.PicardExampleInputs.of_adjunction
#print axioms Surfaces.Eff.picard_optimal_of_adjunction
#print axioms Surfaces.Eff.picard_least_of_adjunction

-- The parent project audits the examples independently. Check their imported
-- declarations again here together with the order-five comparison.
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
    if #[`OrderFive, `Eff, `Red61, `SurfaceLib].any (·.isPrefixOf mod) then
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
