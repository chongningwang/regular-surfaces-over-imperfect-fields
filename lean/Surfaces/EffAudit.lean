import Surfaces
import Lean.Util.CollectAxioms
import Lean.Util.Path

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

universe u

section PublicInterface

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} (L : LineBundleClass X)

example [IsProper (X ↘ Spec (.of k))] {m : ℕ} (pos : 0 < m) (pow : L ^ m = 1) :
    NumTrivial k X L :=
  torsion_numTrivial pos pow

example (hp : p.Prime) (h : Cases k X p L) :
    L ^ 60 = 1 ∧ (p ≠ 5 → L ^ 12 = 1) := uniform_of_cases hp h

example [Fact p.Prime] [CharP k p] (h : RegularSurface k X) (N : Root k X p)
    (t : pullback N.map L = 1) : L ^ p = 1 := by
  simpa using N.descend h (L := L) (m := 1) (by rw [pow_one, t])

example (o : orderOf L = 4) : L ^ 12 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [o]; decide)

example (o : orderOf L = 3) : L ^ 6 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [o]; decide)

example (o : orderOf L = 2) : L ^ 30 = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [o]; decide)

example (o : orderOf L = 5) : L ^ 60 = 1 ∧ L ^ 12 ≠ 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, Ne, ← orderOf_dvd_iff_pow_eq_one, o]
  decide


variable {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [IsAlgClosed K]

example (inputs : ResolutionInputs k K) (ruled : RuledClassification K)
    (euler : RationalEuler K) (classify : SmoothClassification K)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) (n : GeomNormal k X) : mk ω ^ 12 = 1 :=
  caseA inputs ruled euler classify h can ((numTrivial_mk ω).mpr test) n

example [PerfectField k] (change : CanonicalBaseChange k K) (classify : SmoothClassification K)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) : mk ω ^ 12 = 1 :=
  casePerfect change classify h can ((numTrivial_mk ω).mpr test)

example (inputs : ResolutionInputs k K) (ruled : RuledClassification K)
    (euler : RationalEuler K) (formula : NoetherFormula K) (change : AlbaneseChange k K)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) (n : GeomNormal k X) (alb : TrivialAlbanese k X)
    (l : NumTrivial k X L) : AllowedOrder p (orderOf L) ∧ L ^ 30 = 1 := by
  have a : AllowedOrder p (orderOf L) := allowed_of_square
    (normal_picard inputs ruled euler formula change h can ((numTrivial_mk ω).mpr test) n alb l)
  exact ⟨a, a.pow_thirty⟩

#check spreadModification
#check NumTrivial.over
#check GeomNormal.exceptional
#check rational_or_crepant
#check caseA
#check casePerfect
#check normal_picard
#print Surfaces.Eff.ResolutionInputs
#print axioms Surfaces.Eff.caseA
#print axioms Surfaces.Eff.normal_picard
example [Fact p.Prime] [CharP k p] (A : Model k) (pt : PositiveEnd A)
    (geom : SurfaceGeometryIn.{u} p) (M : LineBundleClass A.X) (num : NumTrivial k A.X M) :
    M ^ p = 1 ∧ (5 ≤ p → M = 1) :=
  ⟨pt.picard geom num, fun hp ↦ pt.large_trivial hp geom num⟩

#check LastTwist.cover
#check AlphaCover.formula
#check IndexRelation.sharp
#check ResolvedChange.positive_case
#check caseC_or_ruling
#check NegativeRuling.vertical_adjunction
#check nef_vanishing
#check NegativeRuling.twist
#check ResolvedChange.ruled_case
#check RelMinimal.descent
#check split_alternative
#check ResolvedChange.flat_clear
#check ResolvedChange.reduction
#print axioms Surfaces.Eff.ResolvedChange.reduction
#check curve_witness
#check curve_power
#print axioms Surfaces.Eff.curve_power
#print axioms Surfaces.Eff.nef_nontrivial

example [Fact p.Prime] [CharP k p] (geom : SurfaceGeometryIn.{u} p)
    (test : RootNormality k p) (dual : CurveDuality k) (abel : CurveAbel k)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (nef : TestDegrees k X ω (· ≤ 0)) (nonzero : ¬ TestDegrees k X ω (· = 0))
    (alb : TrivialAlbanese k X) (line : NumTrivial k X L) :
    L ^ p = 1 ∧ (5 ≤ p → L = 1) :=
  nef_nontrivial geom test dual abel h can nef (mt (numTrivial_mk ω).mp nonzero) alb line

#check pole_relation
#check FixedBisection.impossible
#check FlatRuling.no_pole
#check ResolvedChange.full_power
#print Surfaces.Eff.PowerInputs
#print axioms Surfaces.Eff.caseC_finite_power

example [Fact p.Prime] [CharP k p] (th : PowerInputs.{u} p) (fin : (frobenius k p).Finite)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) (nn : ¬ GeomNormal k X)
    (alb : TrivialAlbanese k X) (l : NumTrivial k X L) : L ^ p = 1 :=
  caseC_finite_power th fin h can ((numTrivial_mk ω).mpr test) nn alb l

#check FieldLimit.with_line
#check FieldLimit.canonical_test
#print axioms Surfaces.Eff.caseC_power

example [Fact p.Prime] [CharP k p] (th : PowerInputs.{u} p)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) (nn : ¬ GeomNormal k X)
    (alb : TrivialAlbanese k X) (l : NumTrivial k X L) : L ^ p = 1 :=
  caseC_power th h can ((numTrivial_mk ω).mpr test) nn alb l

#check cohomology_descent
#check CanonicalCycle.odd_section
#check ResolvedChange.large_pull
#print axioms Surfaces.Eff.caseC_large_power

example [Fact p.Prime] [CharP k p] (hp : 5 ≤ p) (th : SurfaceInputs.{u} p)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) (nn : ¬ GeomNormal k X)
    (l : NumTrivial k X L) : L ^ p = 1 :=
  caseC_large_power hp (th.normality k) th.geometry h can ((numTrivial_mk ω).mpr test) nn l

#print axioms Surfaces.Eff.caseC_or_ruling
#print axioms Surfaces.Eff.PositiveEnd.picard
#print axioms Surfaces.Eff.PositiveEnd.large_trivial

end PublicInterface

section SurfaceProgram

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

example (th : SurfaceTheory k) (A : Model k) (c : CanonicalModel A) (H)
    (t : NegativeTest A.regular A.K H) :
    Nonempty (NegativeRuling k A.X A.K) ∨ ∃ Z, Blowdowns A Z ∧ PositiveEnd Z :=
  surface_program th c t

example [IsSepClosed k] (hp : 7 ≤ p)
    (geom : ∀ (F : Type u) [Field F] [CharP F p], SurfaceGeometry F)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) : GeometricallyIntegral (X ↘ Spec (.of k)) :=
  large_integral_sep hp geom h can ((numTrivial_mk ω).mpr test)

example (hp : 7 ≤ p) (geom : ∀ (F : Type u) [Field F] [CharP F p], SurfaceGeometry F)
    (change : CanonicalBaseChange k (SeparableClosure k))
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) : GeometricallyIntegral (X ↘ Spec (.of k)) :=
  large_integral hp geom change h can ((numTrivial_mk ω).mpr test)

#check run_descent
#check square_zero_ruling
#check ResolvedChange.exclude_ruling
#check ResolvedChange.exclude_positive
#print Surfaces.Eff.SurfaceGeometry
#print axioms Surfaces.Eff.surface_program
#print axioms Surfaces.Eff.large_integral_sep
#print axioms Surfaces.Eff.large_integral
end SurfaceProgram

section Ruling
open CategoryTheory RegularSurface

variable {k F : Type u} [Field k] [Field F] {X Y S : Scheme.{u}}
  [X.Over (Spec (.of k))] [S.Over (Spec (.of F))]
  (h : RegularSurface k X) {s : RegularSurface F S}
  {K C E : SchemeWeilDivisor S} {p : ℕ} (r : NegativeRuling F S K)
  {μ : S ⟶ Y} [IsModification μ] {f : Y ⟶ X} [IsUniversalHomeomorphism f]
  (v : Spec (.of F) ⟶ Spec (.of k))
  (square : (μ ≫ f) ≫ (X ↘ Spec (.of k)) = (S ↘ Spec (.of F)) ≫ v)
  (nt : ¬ TrivialAlbanese k X)

include h r square nt

example {L : LineBundleClass S} (c : CanonicalCycle s μ p K C E L) (hp : 1 < p) :
    p = 2 ∨ p = 3 := r.positive_char h v square nt c hp

example [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [IsIntegralHom v]
    (β : Y ⟶ Spec (.of F)) [LocallyOfFiniteType β] (amp : ∃ a : LineBundleClass Y, a.IsAmple)
    (ht : let _ := h.integral; Frobenius.HeightOne p f.functionFieldMap.hom)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (c : CanonicalCycle s μ p K C E (pullback μ (pullback f (mk ω)))) (hp : 1 < p)
    (tangent : TangentAlongSections s μ r.g C)
    (exterior : ∀ j : CodimensionOnePoint S, ExteriorSequence (prime j).subscheme) :
    (p = 2 ∧ mk ω ^ 12 = 1) ∨ (p = 3 ∧ mk ω ^ 6 = 1) :=
  r.positive_bound h v square nt β amp ht can num c hp (tangent.powers exterior)

#check conic_descent
#check normal_bundle
#check CanonicalCycle.component
#check NegativeRuling.images
#check NegativeRuling.positive_char
#check NegativeRuling.positive_bound
#print axioms Surfaces.Eff.NegativeRuling.positive_bound
end Ruling

section Changes
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p] {ω : InvertibleSheaf X}
  (th : SurfaceInputs.{u} p)
  (h : RegularSurface k X) (can : IsCanonical k X ω)
  (deg : TestDegrees k X ω (· = 0))

include th h can

example (nn : ¬ GeomNormal k X) :
    ∃ (b : HeightCover k X p) (C : SchemeWeilDivisor b.Y), CoverFormula h b (mk ω) C :=
  finite_cover (th.normality k) h can nn

include deg

example (nn : ¬ GeomNormal k X) (nt : ¬ TrivialAlbanese k X) : p = 2 ∨ p = 3 :=
  caseB_characteristic th h can ((numTrivial_mk ω).mpr deg) nn nt

example (nn : ¬ GeomNormal k X) (large : 5 ≤ p) : TrivialAlbanese k X :=
  caseB_exclusion th h can ((numTrivial_mk ω).mpr deg) nn large

example (nn : ¬ GeomNormal k X) (nt : ¬ TrivialAlbanese k X) :
    (p = 2 ∧ mk ω ^ 12 = 1) ∨ (p = 3 ∧ mk ω ^ 6 = 1) :=
  caseB th h can ((numTrivial_mk ω).mpr deg) nn nt

open CategoryTheory

example {P : Scheme.{u}} {π : P ⟶ Spec (.of k)} {a : X ⟶ P}
    (nn : ¬ GeomNormal k X) (pa : ParaAbelian k π) (ha : a ≫ π = X ↘ Spec (.of k))
    (nc : ¬ (Set.range a).Subsingleton) : Nonempty (TransversePencil k a) :=
  caseB_pencil th h can ((numTrivial_mk ω).mpr deg) nn pa ha nc

example [IsSepClosed k] {P : Scheme.{u}} {π : P ⟶ Spec (.of k)} {a : X ⟶ P}
    (ab : EllipticImages.{u} p) (nn : ¬ GeomNormal k X) (A : Albanese k X π a)
    (nt : ¬ TrivialAlbanese k X) : Surjective a ∧ topologicalKrullDim P = 1 :=
  caseB_albanese th ab h can ((numTrivial_mk ω).mpr deg) nn A nt

example [IsSepClosed k] {P : Scheme.{u}} {π : P ⟶ Spec (.of k)} {a : X ⟶ P}
    (ab : EllipticImages.{u} p) (nn : ¬ GeomNormal k X) (A : Albanese k X π a)
    (nt : ¬ TrivialAlbanese k X) :
    Surjective a ∧ topologicalKrullDim P = 1 ∧ ∃ r : TransversePencil k a, EllipticPencil r :=
  caseB_second_fibration th ab h can ((numTrivial_mk ω).mpr deg) nn A nt

#check cartier_induction
#check CurveBase.fiber_chi
#check TransversePencil.elliptic
#check caseB_second_fibration
#print axioms Surfaces.Eff.caseB_second_fibration
#check semiample_prime
#check caseB_pencil
#check caseB_albanese
#print axioms Surfaces.Eff.semiample_prime
#print axioms Surfaces.Eff.caseB_pencil
#print axioms Surfaces.Eff.caseB_albanese
#check finite_cover
#check resolved_change
#check symbol_normal_power
#check ResolvedChange.jacobian
#print Surfaces.Eff.SurfaceInputs
#check caseB
#print axioms Surfaces.Eff.SurfaceInputs.alternative
#print axioms Surfaces.Eff.caseB
#check ParaAbelian.genus_one_smooth
#check NegativeRuling.smooth_section
#check normal_of_maximal_image
#print axioms Surfaces.Eff.finite_cover
#print axioms Surfaces.Eff.caseB_characteristic
#print axioms Surfaces.Eff.ParaAbelian.genus_one_smooth
end Changes

section EffectiveBounds

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

example [CharZero k]
    (th : ∀ (F : Type u) [Field F] [Algebra k F] [FiniteDimensional k F],
      CanonicalBaseChange F (AlgebraicClosure F) ∧ SmoothClassification (AlgebraicClosure F)) :
    UniformBound k X 0 := uniform_zero th

variable {p : ℕ} [CharP k p]

example [Fact p.Prime] (th : MainInputs.{u} p) : MainTheorem k X p := main_theorem th

example [Fact p.Prime] (th : MainInputs.{u} p) (h : ProjectiveSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (test : TestDegrees k X ω (· = 0)) :
    mk ω ^ 60 = 1 ∧ (p ≠ 5 → mk ω ^ 12 = 1) :=
  uniform_positive th h ω can test

example [Fact p.Prime] (th : NonnormalInputs.{u} p) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (test : TestDegrees k X ω (· = 0))
    (nn : ¬ GeomNormal k X) (L : LineBundleClass X) (line : NumTrivial k X L) (hp : 7 ≤ p) :
    L = 1 := caseC_large hp th.geometry (th.normality k) th.change h can
      ((numTrivial_mk ω).mpr test) nn line

example [Fact p.Prime] (th : NonnormalInputs.{u} p) (dual : CurveDuality k) :
    NefBound k X p :=
  nef_bound th dual

example (pos : ∀ [Fact p.Prime], MainInputs.{u} p)
    (zero : p = 0 → CanonicalBaseChange k (AlgebraicClosure k))
    (formula : NoetherFormula (AlgebraicClosure k))
    (change : AlbaneseChange k (AlgebraicClosure k)) : PicardBound k X p :=
  picard_bound pos zero formula change

#check Twist.local_chart
#check Twist.twisted_cover
#check Twist.nonreduced
#check Twist.surface_integral
#check caseC_large
#check caseC
#print Surfaces.Eff.NonnormalInputs
#print Surfaces.Eff.MainInputs
#check main_theorem
#check uniform_bound
#check genus_one_characteristic
#print axioms Surfaces.Eff.genus_one_characteristic
#check nef_bound
#check normal_card
#check picard_bound
#print axioms Surfaces.Eff.Twist.twisted_cover
#print axioms Surfaces.Eff.caseC_large
#print axioms Surfaces.Eff.main_theorem
#print axioms Surfaces.Eff.uniform_bound
#print axioms Surfaces.Eff.nef_bound
#print axioms Surfaces.Eff.picard_bound
end EffectiveBounds

#check norm_descent
#check height_descent
#check Root.factor
#check Root.alb
#check uniform_of_main
#print axioms Surfaces.Eff.norm_descent
#print axioms Surfaces.Eff.height_descent
#print axioms Surfaces.Eff.Root.factor
#print axioms Surfaces.Eff.Root.alb
#print axioms Surfaces.Eff.uniform_of_main
#check ParaAbelian.affine_space
#check ModuleComparison.comparison_bijective
#check invertible_of_tensor_unit
#check ample_of_proj
#check ExampleC.transport
#print axioms Surfaces.Eff.ParaAbelian.affine_space
#print axioms Surfaces.Eff.ModuleComparison.comparison_bijective
#print axioms Surfaces.Eff.ExampleC.transport

section Optimal
variable (th : UniformInputs.{u}) (b4 : ExampleB.{u} 2 4) (b3 : ExampleB.{u} 2 3)
  {k : Type u} [Field k] [CharP k 5] (c5 : ExampleC k 5)
include th b4 b3

example : IsLeast {n : ℕ | 0 < n ∧ CanonicalExponent.{u} (· ≠ 5) n} 12 :=
  least_positive (by decide) fun _ ↦ canonical_away_iff th b4 b3

include c5 in
example : IsLeast {n : ℕ | 0 < n ∧ CanonicalExponent.{u} (fun _ ↦ True) n} 60 :=
  least_positive (by decide) fun _ ↦ canonical_exponent_iff th b4 b3 c5

include c5 in
example (formula : ∀ F : Type u, ∀ [Field F], NoetherFormula (AlgebraicClosure F))
    (change : ∀ F : Type u, ∀ [Field F], AlbaneseChange F (AlgebraicClosure F))
    (e2 : PicardExample.{u} 2 2) (e3 : PicardExample.{u} 3 3) :
    IsLeast {n : ℕ | 0 < n ∧ PicardExponent.{u} n} 30 :=
  least_positive (by decide) fun _ ↦ picard_exponent_iff th formula change e2 e3 c5

#check caseB_two_iff
#check caseB_three_iff
#check canonical_away_iff
#check canonical_exponent_iff
#check picard_exponent_iff
#print axioms Surfaces.Eff.canonical_exponent_iff
#print axioms Surfaces.Eff.picard_exponent_iff
end Optimal

section Product

open CategoryTheory

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {E : CommGrp (Over (Spec (.of k)))} {a : X.asOver (Spec (.of k)) ⟶ E.X}

example (stein : SteinCurve k) (torsors : GenusOneTorsors k)
    (h : RegularSurface k X) (A : Albanese k X E.X.hom a.left)
    (ell : EllipticBase k E) (m : MultiplicationIsogeny E)
    {n : ℕ} (pos : 0 < n) (d : Translation a (multiply E n)) :
    IsContraction a.left ∧ AlbaneseQuotient k E.X.hom a.left :=
  translation_fibration stein torsors h A ell m pos d

#check Translation.product
#check Translation.diagonal_pair
#check Translation.presentation
#check FiniteTorsor.descend
#check EulerTensor.congr_open
#check euler_isogeny
#check stein_genus
#check translation_fibration
#print axioms Surfaces.Eff.FiniteTorsor.descend
#print axioms Surfaces.Eff.euler_isogeny
#print axioms Surfaces.Eff.translation_fibration
end Product

section AlbaneseFibration

open CategoryTheory

variable {k : Type u} [Field k] [IsSepClosed k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {a : X ⟶ P} {ω : InvertibleSheaf X}
  {p : ℕ} [Fact p.Prime] [CharP k p]

example (th : SurfaceInputs.{u} p) (ab : AlbaneseInputs.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (A : Albanese k X π a) (nt : ¬ TrivialAlbanese k X) :
    Surjective a ∧ IsContraction a ∧ topologicalKrullDim P = 1 ∧ AlbaneseQuotient k π a := by
  obtain ⟨dim, f⟩ := caseB_structure th ab h can num nn A nt
  exact ⟨f.surjective, f.fibration, dim, f.curve dim⟩

example (th : MainInputs.{u} p) (ab : AlbaneseInputs.{u} p)
    (irr : IrregularClassification (AlgebraicClosure k))
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (A : Albanese k X π a) :
    Surjective a ∧ IsContraction a ∧ (topologicalKrullDim P = 2 → IsIso a) ∧
      (topologicalKrullDim P = 1 → AlbaneseQuotient k π a) := by
  have f := albanese_structure th ab irr h can num A
  exact ⟨f.surjective, f.fibration, f.surface, f.curve⟩

#check Family.extend_translation
#check minimal_maps
#check jacobian_action
#check elliptic_multiplication
#check pencil_quotient
#check caseB_structure
#check image_group
#check geometric_pencil
#check irregular_resolution
#check caseA_second_fibration
#check albanese_structure
#print axioms Surfaces.Eff.albanese_structure
#print axioms Surfaces.Eff.Family.extend_translation
#print axioms Surfaces.Eff.caseB_structure
end AlbaneseFibration

section Characters

open CategoryTheory

variable {k : Type u} [Field k] {X Y H : Over (Spec (.of k))}
  [GrpObj H] {d : PointAction H Y} {q : Y ⟶ X}
  {L : InvertibleSheaf X.left} {K : InvertibleSheaf Y.left} [IsIso Y.hom.appTop]

example [QuasiCompact Y.hom] [QuasiSeparated Y.hom] (h : FiniteTorsor d q)
    (b : LineFrame L q.left) :
    ∃ χ, IsCharacter H χ ∧ orderOf (mk L) = orderOf χ := by
  obtain ⟨χ, w⟩ := FrameWeight.exists_weight h b
  exact ⟨χ, w.character h, w.order h⟩

example [IsFinite H.hom] [IsCommMonObj H] {n : ℕ} (duality : FiniteFrameDuality k)
    (h : FiniteTorsor d q) (hy : TopLine n Y K) (hx : TopLine n X L) (triv : mk K = 1) :
    ∃ χ, IsCharacter H χ ∧ (∀ b, FrameEigen (duality.action d hy) b χ) ∧
      0 < orderOf χ ∧ orderOf (mk L) = orderOf χ ∧ (∀ m : ℕ, mk L ^ m = 1 ↔ χ ^ m = 1) := by
  obtain ⟨χ, c, -⟩ := canonical_character_descent duality h (Or.inl inferInstance) hy hx triv
  exact ⟨χ, c.character, c.action, c.positive, c.order, c.powers⟩

#check IsCharacter.finite
#check HopfModel.integral
#check FiniteTorsor.action_iff_weight
#check canonical_character_descent
#check canonical_order_of_eigen
#print axioms Surfaces.Eff.FrameWeight.order
#print axioms Surfaces.Eff.HopfModel.integral
#print axioms Surfaces.Eff.canonical_character_descent

end Characters

section BinaryCovers

open CategoryTheory Scheme.Modules

variable {k : Type u} [Field k] (D : Binary k)

example (n : ℕ) : orderOf (Mu.tautological k n) = n := Mu.order k n

example : IsFinite D.projection ∧ Flat D.projection ∧ Surjective D.projection ∧
    IsProper (D.curve ↘ Spec (.of k)) ∧ topologicalKrullDim D.curve = 1 ∧
    (∃ L : LineBundleClass D.curve, L.IsAmple) ∧
    Function.Bijective (baseRingToGlobalSections k D.curve) ∧ Scheme.genus k D.curve = 1 :=
  ⟨D.finite, D.flat, D.surjective, D.proper, D.dimension, D.ample, D.constants, D.genus_one⟩

#check Mu.character
#check Binary.cokernel
#print axioms Surfaces.Eff.Mu.order
#print axioms Surfaces.Eff.Binary.constants
#print axioms Surfaces.Eff.Binary.genus_one

example (h : D.Parameters) (dual : CurveDuality k) :
    D.curve.IsCurveOver k ∧ IsNormalScheme D.curve ∧
      TopLine 1 D.obj (InvertibleSheaf.trivial D.curve) := by
  have := h.regular
  exact ⟨h.curve, inferInstance, h.top dual⟩

#check Binary.pair
#check Binary.smooth_product
#check Parameters.surface
#print axioms Surfaces.Eff.Parameters.surface

#check Binary.fiber_singular
#check Binary.cusp_order
#check Binary.product_order
#check Binary.cusp_albanese
#check cusp_example
#check Parameters.picard
#print axioms Surfaces.Eff.Binary.cusp_order
#print axioms Surfaces.Eff.Binary.cusp_albanese
#print axioms Surfaces.Eff.Parameters.picard_example
#print axioms Surfaces.Eff.Binary.Model.surface
#print axioms Surfaces.Eff.nonnormal_of_singular_section
#print axioms Surfaces.Eff.FiniteTorsor.fixed_section
#print axioms Surfaces.Eff.Binary.Scaling.Center.singular
#print axioms Surfaces.Eff.Parameters.planeModel

example (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    (dual : CurveDuality (Parameters.Three p)) (product : ProductDuality (Parameters.Three p)) :
    PicardExample.{0} p p :=
  Parameters.picard_example hp dual product

end BinaryCovers
section StrictAssumptions

-- Use positional constructors so that adding a new field requires review.
example (F : Type u) [Field F] (res : SurfaceResolution F) (canonical : CanonicalExists F)
    (restrict : WeilRestriction F) (stein : SteinCurve F)
    (finite : ∀ {S : Scheme.{u}} [S.Over (Spec (.of F))] (h : RegularSurface F S),
      Module.Finite ℤ h.pairing.range) : SurfaceGeometry F :=
  ⟨⟨res, canonical, restrict⟩, stein, finite⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

example (geom : SurfaceGeometryIn.{u} p)
    (test : ∀ (F : Type u) [Field F] [CharP F p], RootNormality F p)
    (bc : ∀ (F K : Type u) [Field F] [Field K] [CharP F p] [Algebra F K],
      CanonicalBaseChange F K)
    (rat : ∀ (F : Type u) [Field F] [CharP F p] [IsAlgClosed F], SmoothRationalCurve F)
    (abel : ∀ (F : Type u) [Field F] [CharP F p], CurveAbel F)
    (elim : ∀ (F : Type u) [Field F] [CharP F p], Elimination (AlgebraicClosure F))
    (cls : ∀ (F : Type u) [Field F] [CharP F p], SmoothClassification (AlgebraicClosure F))
    (rule : ∀ (F : Type u) [Field F] [CharP F p], RuledClassification (AlgebraicClosure F))
    (eul : ∀ (F : Type u) [Field F] [CharP F p], RationalEuler (AlgebraicClosure F)) :
    MainTheorem k X p :=
  main_theorem ⟨⟨⟨geom, test, bc, rat⟩, abel, elim⟩, cls, rule, eul⟩

example (s : MainInputs.{u} p) : MainTheorem k X p :=
  Strict.main s.toSurfaceInputs (s.eliminate k) (s.ruling k) (s.euler k)
    (s.classification k) (fun _ ↦ ⟨s.normality, s.abel, s.eliminate⟩)

example (s : NonnormalInputs.{u} p) (dual : CurveDuality k) : NefBound k X p :=
  Strict.nef s.geometry (s.normality k) (fun _ ↦ dual) (s.abel k)
    (fun _ ↦ ⟨s.normality, s.abel, s.eliminate⟩) (fun _ ↦ s.change)

-- Test the individual conclusions without using Cases as the expected type.
example (s : SurfaceInputs.{u} p) (elim : Elimination (AlgebraicClosure k))
    (ruled : RuledClassification (AlgebraicClosure k))
    (euler : RationalEuler (AlgebraicClosure k))
    (cls : SmoothClassification (AlgebraicClosure k))
    (small : p = 2 ∨ p = 3 → Strict.SmallInputs.{u} p)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) :
    (GeomNormal k X → mk ω ^ 12 = 1) ∧
    (¬ GeomNormal k X → ¬ TrivialAlbanese k X →
      (p = 2 ∧ mk ω ^ 12 = 1) ∨ (p = 3 ∧ mk ω ^ 6 = 1)) ∧
    (¬ GeomNormal k X → TrivialAlbanese k X →
      (7 ≤ p → mk ω = 1) ∧ (p = 2 ∨ p = 3 ∨ p = 5 → mk ω ^ p = 1)) := by
  have r := Strict.main s elim ruled euler cls small (Fact.out : p.Prime).pos
    h ω can ((numTrivial_mk ω).mp num)
  exact ⟨r.normal, r.positive, r.trivial⟩

-- Use an actual dimension-zero Albanese map as in the paper.
example (geom : SurfaceGeometryIn.{u} p) (test : RootNormality k p)
    (dual : 7 ≤ p → CurveDuality k) (abel : CurveAbel k)
    (small : p = 2 ∨ p = 3 → Strict.SmallInputs.{u} p)
    (change : 7 ≤ p → ∀ (F K : Type u) [Field F] [Field K] [CharP F p] [Algebra F K],
      CanonicalBaseChange F K)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (anti : TestDegrees k X ω (· ≤ 0)) {P : Scheme.{u}} {π : P ⟶ Spec (.of k)} {a : X ⟶ P}
    (alb : Albanese k X π a) (dim : topologicalKrullDim P = 0) (nn : ¬ GeomNormal k X)
    (L : LineBundleClass X) (line : NumTrivial k X L) :
    (7 ≤ p → L = 1) ∧ (p = 2 ∨ p = 3 ∨ p = 5 → L ^ p = 1) := by
  have := h.integral
  exact Strict.nef geom test dual abel small change (Fact.out : p.Prime).pos h ω can anti
    ((alb.dim_zero_iff h.constants).mp dim) nn L line

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- In characteristic five neither of the two extra branches can be needed.
example [CharP k 5] (geom : SurfaceGeometryIn.{u} 5) (test : RootNormality k 5)
    (abel : CurveAbel k) : NefBound k X 5 :=
  Strict.nef geom test (fun h ↦ by omega) abel (fun h ↦ by omega) (fun h ↦ by omega)

#check Strict.main
#check Strict.nef
#print axioms Surfaces.Eff.Strict.main
#print axioms Surfaces.Eff.Strict.nef

end StrictAssumptions

-- Check both directions so that stale build products cannot hide a missing source.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut sources : NameSet := ({} : NameSet).insert `Surfaces.Eff
  for file in ← System.FilePath.walkDir "Surfaces/Eff" do
    if file.extension != some "lean" then continue
    let mod ← moduleNameOfFileName file none
    unless (env.getModuleIdx? mod).isSome do
      throwError "{file} is missing from the public import Surfaces"
    sources := sources.insert mod
  let label := fun n : Name ↦ reprStr (n.replacePrefix `Surfaces.Eff .anonymous).toString
  let mut graph := "digraph Eff {\n  rankdir=LR;\n  node [shape=box];\n"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Surfaces.Eff).isPrefixOf mod do continue
    unless sources.contains mod do
      throwError "Imported {mod} has no source under Surfaces/Eff"
    graph := graph ++ s!"  {label mod};\n"
    for dep in data.imports do
      if (`Surfaces.Eff).isPrefixOf dep.module then
        graph := graph ++ s!"  {label mod} -> {label dep.module};\n"
  IO.FS.writeFile ".lake/build/eff-imports.dot" (graph ++ "}\n")
  logInfo m!"Checked coverage of {sources.size} Eff modules."

-- Include generated declarations, as in the separate Red61 audit.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`Surfaces.Eff).isPrefixOf mod do continue
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    count := count + 1
  if count == 0 then throwError "No eff declarations found"
  logInfo m!"Checked {count} declarations in Surfaces.Eff."
