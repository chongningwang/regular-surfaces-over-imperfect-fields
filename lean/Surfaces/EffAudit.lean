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

example [PerfectField k] (classify : SmoothClassification K)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) : mk ω ^ 12 = 1 :=
  casePerfect classify h can ((numTrivial_mk ω).mpr test)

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
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (nef : TestDegrees k X ω (· ≤ 0)) (nonzero : ¬ TestDegrees k X ω (· = 0))
    (alb : TrivialAlbanese k X) (line : NumTrivial k X L) :
    L ^ p = 1 ∧ (5 ≤ p → L = 1) :=
  nef_nontrivial geom h can nef (mt (numTrivial_mk ω).mp nonzero) alb line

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

example [Fact p.Prime] [CharP k p] (hp : 5 ≤ p) (geom : SurfaceGeometryIn.{u} p)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) (nn : ¬ GeomNormal k X)
    (l : NumTrivial k X L) : L ^ p = 1 :=
  caseC_large_power hp geom h can ((numTrivial_mk ω).mpr test) nn l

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
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) : GeometricallyIntegral (X ↘ Spec (.of k)) :=
  large_integral hp geom h can ((numTrivial_mk ω).mpr test)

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

include h can

example (nn : ¬ GeomNormal k X) :
    ∃ (b : HeightCover k X p) (C : SchemeWeilDivisor b.Y), CoverFormula h b (mk ω) C :=
  finite_cover h can nn

include th deg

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
      SmoothClassification (AlgebraicClosure F)) :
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
    L = 1 := caseC_large hp th.geometry h can
      ((numTrivial_mk ω).mpr test) nn line

example [Fact p.Prime] (th : NonnormalInputs.{u} p) :
    NefBound k X p :=
  nef_bound th

example (pos : ∀ [Fact p.Prime], MainInputs.{u} p)
    (formula : NoetherFormula (AlgebraicClosure k))
    (change : AlbaneseChange k (AlgebraicClosure k)) : PicardBound k X p :=
  picard_bound pos formula change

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
#print axioms Surfaces.Eff.CurveTrace.exists_trace
#print axioms Surfaces.Eff.genus_one_dual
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

example (stein : SteinCurve k)
    (h : RegularSurface k X) (A : Albanese k X E.X.hom a.left)
    (ell : EllipticBase k E) (m : MultiplicationIsogeny E)
    {n : ℕ} (pos : 0 < n) (d : Translation a (multiply E n)) :
    IsContraction a.left ∧ AlbaneseQuotient k E.X.hom a.left :=
  translation_fibration stein h A ell m pos d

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

-- Lemma 8.1 with the canonical order independent of the dimension.
example [IsFinite H.hom] [IsCommMonObj H] {dim : ℕ} (duality : FiniteFrameDuality k)
    (h : FiniteTorsor d q) (hy : TopLine dim Y K) (hx : TopLine dim X L)
    (finite : IsOfFinOrder (mk K)) :
    let _ : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
    let n := orderOf (mk K)
    Module.finrank k Γ((Surfaces.Eff.tensorPower K n).obj, ⊤) = 1 ∧
      ∃ χ, IsCharacter H χ ∧ (∀ b, TensorEigen (duality.action d hy) n b χ) ∧
        0 < orderOf (mk L) ∧ orderOf (mk L) = n * orderOf χ ∧
        (∀ m : ℕ, mk L ^ m = 1 → n ∣ m) ∧ (∀ r : ℕ, mk L ^ (n * r) = 1 ↔ χ ^ r = 1) := by
  obtain ⟨χ, c, -⟩ :=
    canonical_character_descent_of_finite_order duality h (Or.inl inferInstance) hy hx finite
  exact ⟨c.dimension, χ, c.character, c.action, c.downstairs, c.order, c.divides, c.powers⟩

-- The torsor comparison is now constructed, including for nonreduced commutative groups.
example [IsFinite H.hom] [IsCommMonObj H] {dim : ℕ} (h : FiniteTorsor d q)
    (hy : TopLine dim Y K) (hx : TopLine dim X L) (finite : IsOfFinOrder (mk K)) :
    ∃ χ, IsCharacter H χ ∧ orderOf (mk L) = orderOf (mk K) * orderOf χ := by
  obtain ⟨χ, c, _, eq, _⟩ := canonical_order_of_torsor h (Or.inl inferInstance) hy hx finite
  exact ⟨χ, c, eq⟩

#check canonical_character_descent_independent
#print axioms Surfaces.Eff.canonical_character_descent_independent
#check canonical_character_descent_of_finite_order
#print axioms Surfaces.Eff.canonical_character_descent_of_finite_order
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

example (h : D.Parameters) :
    D.curve.IsCurveOver k ∧ IsNormalScheme D.curve ∧
      TopLine 1 D.obj (InvertibleSheaf.trivial D.curve) := by
  have := h.regular
  exact ⟨h.curve, inferInstance, h.top⟩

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
    (product : ProductDuality (Parameters.Three p)) :
    PicardExample.{0} p p :=
  Parameters.picard_example hp product

end BinaryCovers

section DiagonalExamples

#print DiagonalInputs
#print DiagonalDuality
#print Binary.Realizes
#check example_8_4

-- The elliptic trace in the product formula requires only the curve over a field.
example {k : Type u} [Field k] (E : EllipticCurveGeom (Spec (.of k))) :
    TopLine 1 E.toCommGrp.X (InvertibleSheaf.trivial E.toCommGrp.X.left) :=
  Elliptic.top E

example {k : Type u} [Field k] (δ : FiniteFrameDuality k) (c : FrameCompatibility δ)
    (a : Binary.FixedAdjunction δ) (p : ProductDuality k) (can : CanonicalExists k) :
    DiagonalDuality k :=
  ⟨δ, c, a, p, can⟩

#print axioms Surfaces.Eff.Elliptic.genus_model
#print axioms Surfaces.Eff.Elliptic.genus_one
#print axioms Surfaces.Eff.Elliptic.top

open Parameters in
example (a : DiagonalDuality (Ground 2 2)) (b : DiagonalDuality (Ground 2 1))
    (c : DiagonalDuality (Ground 3 1)) (d : DiagonalDuality (Ground 3 2)) :
    DiagonalInputs :=
  ⟨a, b, c, d⟩

-- Check the four scheme kernels over arbitrary extensions of the prime fields.
open Elliptic in
example (k : Type) [Field k] [CharP k 2] :
    HasKernel (extend four k) 4 ∧ HasKernel (extend three k) 3 :=
  ⟨kernel_four k, kernel_three k⟩

open Elliptic in
example (k : Type) [Field k] [CharP k 3] :
    HasKernel (extend six k) 2 ∧ HasKernel (extend six k) 3 :=
  ⟨kernel_two k, kernel_inf k⟩

#print axioms Surfaces.Eff.Elliptic.kernel_four
#print axioms Surfaces.Eff.Elliptic.kernel_three
#print axioms Surfaces.Eff.Elliptic.kernel_two
#print axioms Surfaces.Eff.Elliptic.kernel_inf

-- Pin the coefficient choices and the scaled coordinate in each row.
open Parameters in
example :
    quarticModel.data = Binary.quartic (var (ZMod 2) _ (0 : Fin 2))
      (var (ZMod 2) _ (1 : Fin 2)) ∧ quarticModel.weights.wx = 1 ∧
    cubicTwo.data = Binary.cusp (var (ZMod 2) _ (0 : Fin 1)) ∧ cubicTwo.weights.wx = 1 ∧
    cubicThree.data = Binary.cusp (var (ZMod 3) _ (0 : Fin 1)) ∧ cubicThree.weights.wy = 1 ∧
    planeModel.data = Binary.plane
      (-var (ZMod 3) _ (0 : Fin 2) / var (ZMod 3) _ (1 : Fin 2))
      (-1 / var (ZMod 3) _ (1 : Fin 2)) ∧ planeModel.weights.wx = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open Elliptic in
example : four = (⟨1, 0, 0, 0, 1⟩ : WeierstrassCurve (ZMod 2)) ∧
    three = (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve (ZMod 2)) ∧
    six = (⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve (ZMod 3)) ∧
    pointCount four = 4 ∧ pointCount three = 3 ∧ pointCount six = 6 :=
  ⟨rfl, rfl, rfl, count_four, count_three, count_six⟩

example :
    ExampleB.{0} 2 4 ∧ ExampleB.{0} 2 3 ∧ ExampleB.{0} 3 2 ∧ ExampleB.{0} 3 3 :=
  diagonal_witnesses_unconditional

example (two : SurfaceInputs.{0} 2) (three : SurfaceInputs.{0} 3) :
    IsLeast {n : ℕ | 0 < n ∧ CaseBExponent.{0} 2 n} 12 ∧
    IsLeast {n : ℕ | 0 < n ∧ CaseBExponent.{0} 3 n} 6 :=
  ⟨least_positive (by decide) fun n ↦ (diagonal_exponents_of_surface_inputs two three n).1,
    least_positive (by decide) fun n ↦ (diagonal_exponents_of_surface_inputs two three n).2⟩

#print axioms Surfaces.Eff.Binary.Model.reduced
#print axioms Surfaces.Eff.Binary.Model.nonnormal
#print axioms Surfaces.Eff.Binary.Model.canonical_order
#print axioms Surfaces.Eff.example_8_4
#print axioms Surfaces.Eff.diagonal_witnesses
#print axioms Surfaces.Eff.diagonal_exponents
#print axioms Surfaces.Eff.diagonal_canonical_away

end DiagonalExamples

section StrictAssumptions

-- Construct surface geometry from the three remaining inputs.
example (F : Type u) [Field F] (res : SurfaceResolution F) (canonical : CanonicalExists F)
    (ns : ∀ {S : Scheme.{u}} [S.Over (Spec (.of F))], RegularSurface F S →
      Module.Finite ℤ (Family.NeronSeveri (Extend.base F (AlgebraicClosure F) S))) :
    SurfaceGeometry F :=
  (surfaceGeometry_iff_three F).mpr ⟨res, canonical, NeronSeveriFinite.bounded ns⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

example (geom : SurfaceGeometryIn.{u} p)
    (rat : ∀ (F : Type u) [Field F] [CharP F p] [IsAlgClosed F], SmoothRationalCurve F)
    (abel : p = 2 → ∀ (F : Type u) [Field F] [CharP F p], HigherGenusAbel F)
    (elim : PointElimination.{u})
    (cls : ∀ (F : Type u) [Field F] [CharP F p], SmoothClassification (AlgebraicClosure F))
    (rule : ∀ (F : Type u) [Field F] [CharP F p], RuledClassification (AlgebraicClosure F))
    (eul : ∀ (F : Type u) [Field F] [CharP F p], RationalEuler (AlgebraicClosure F)) :
    MainTheorem k X p :=
  main_theorem ⟨⟨⟨geom, rat⟩, abel, elim⟩, cls, rule, eul⟩

example (s : MainInputs.{u} p) : MainTheorem k X p :=
  Strict.main_of_points s.toSurfaceInputs s.eliminate (s.ruling k) (s.euler k)
    (s.classification k) s.abel

example (s : NonnormalInputs.{u} p) : NefBound k X p :=
  Strict.nef s.geometry
    (fun _ ↦ ⟨s.abel, s.eliminate⟩)

-- Test the individual conclusions without using Cases as the expected type.
example (s : SurfaceInputs.{u} p) (elim : PointElimination.{u})
    (ruled : RuledClassification (AlgebraicClosure k))
    (euler : RationalEuler (AlgebraicClosure k))
    (cls : SmoothClassification (AlgebraicClosure k))
    (abel : p = 2 → ∀ (F : Type u) [Field F] [CharP F p], HigherGenusAbel F)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) :
    (GeomNormal k X → mk ω ^ 12 = 1) ∧
    (¬ GeomNormal k X → ¬ TrivialAlbanese k X →
      (p = 2 ∧ mk ω ^ 12 = 1) ∨ (p = 3 ∧ mk ω ^ 6 = 1)) ∧
    (¬ GeomNormal k X → TrivialAlbanese k X →
      (7 ≤ p → mk ω = 1) ∧ (p = 2 ∨ p = 3 ∨ p = 5 → mk ω ^ p = 1)) := by
  have r := Strict.main_of_points s elim ruled euler cls abel (Fact.out : p.Prime).pos
    h ω can ((numTrivial_mk ω).mp num)
  exact ⟨r.normal, r.positive, r.trivial⟩

-- Use an actual dimension-zero Albanese map as in the paper.
example (geom : SurfaceGeometryIn.{u} p)
    (small : p = 2 ∨ p = 3 → Strict.SmallInputs.{u} p)
    (h : RegularSurface k X) (ω : InvertibleSheaf X) (can : IsCanonical k X ω)
    (anti : TestDegrees k X ω (· ≤ 0)) {P : Scheme.{u}} {π : P ⟶ Spec (.of k)} {a : X ⟶ P}
    (alb : Albanese k X π a) (dim : topologicalKrullDim P = 0) (nn : ¬ GeomNormal k X)
    (L : LineBundleClass X) (line : NumTrivial k X L) :
    (7 ≤ p → L = 1) ∧ (p = 2 ∨ p = 3 ∨ p = 5 → L ^ p = 1) := by
  have := h.integral
  exact Strict.nef geom small (Fact.out : p.Prime).pos h ω can anti
    ((alb.dim_zero_iff h.constants).mp dim) nn L line

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Surface geometry alone suffices uniformly in all characteristics at least five.
example (hp : 5 ≤ p) (geom : SurfaceGeometryIn.{u} p) : NefBound k X p :=
  Strict.nef geom (fun h ↦ by omega)

-- Keep the specialization at five as a separate regression test.
example [CharP k 5] (geom : SurfaceGeometryIn.{u} 5) : NefBound k X 5 :=
  Strict.nef geom (fun h ↦ by omega)

-- At three, only elimination is needed in addition to surface geometry.
example [CharP k 3] (geom : SurfaceGeometryIn.{u} 3)
    (elim : PointElimination.{u}) :
    NefBound k X 3 :=
  Strict.nef geom (fun _ ↦ ⟨fun h ↦ by omega, elim⟩)

-- The geometric torsor condition is proved over any field without a chosen origin.
example (F : Type u) [Field F] : GenusOneTorsors F := genusOneTorsors F

#check genus_one_abel
#print axioms Surfaces.Eff.genus_one_weierstrass
#print axioms Surfaces.Eff.genus_one_abel
#print axioms Surfaces.Eff.genusOneTorsors
#print axioms Surfaces.Eff.NegativeRuling.nonsmooth_genus_one

#check Strict.main
#check Strict.nef
#print axioms Surfaces.Eff.Strict.main
#print axioms Surfaces.Eff.Strict.nef

-- The power bound at five needs only the five fields of surface geometry.
example [CharP k 5] (geom : SurfaceGeometryIn.{u} 5) (h : RegularSurface k X)
    (ω : InvertibleSheaf X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (L : LineBundleClass X) (line : NumTrivial k X L) : L ^ 5 = 1 :=
  caseC_large_power (p := 5) (by decide) geom h can num nn line

example (F : Type u) [Field F] : OpenDuality F :=
  resolutionOpenDuality F

-- Recover the entire former input, including the simultaneous coefficient condition.
example (F : Type u) [Field F] : WeilRestriction F :=
  OpenDuality.weil (resolutionOpenDuality F)

-- The Cartier comparison used in case A follows from the same proof.
example (F : Type u) [Field F] : CanonicalRestriction F :=
  WeilRestriction.cartier (OpenDuality.weil (resolutionOpenDuality F))

#print ProperExcision
#print axioms Surfaces.Eff.WeilCoherence.coherent
#print axioms Surfaces.Eff.WeilCoherence.mono_of_nonzero
#print axioms Surfaces.Eff.coherent_surface_image
#print axioms Surfaces.Eff.ProperExcision.trace_epi
#print axioms Surfaces.Eff.ProperExcision.openDuality
#print OpenDuality
#print ResolutionTheory
#print axioms Surfaces.Eff.OpenComparison.coefficients
#print axioms Surfaces.Eff.OpenDuality.weil
#print axioms Surfaces.Eff.ResolutionTheory.restrict

-- Recover every geometric tower, including inseparable field extensions.
example (K : Type u) [Field K] [IsAlgClosed K] (h : PointElimination.{u}) : Elimination K :=
  PointElimination.geometric h K

#print PointElimination
#print BlowupTower
#print axioms Surfaces.Eff.PointBlowup.rational
#print axioms Surfaces.Eff.BlowupTower.geometric
#print axioms Surfaces.Eff.PointElimination.geometric
#print axioms Surfaces.Eff.Strict.main_of_points

-- Recover the old pairing input from geometric Néron–Severi finiteness alone.
example (ns : NeronSeveriFinite k) (h : RegularSurface k X) :
    Module.Finite ℤ h.pairing.range := NeronSeveriFinite.pairing ns h

#print Family.difference
#print Family.algebraic
#print NeronSeveriFinite
#print SurfaceGeometry
#print axioms Surfaces.Eff.Family.constant
#print axioms Surfaces.Eff.Family.ker_le
#print axioms Surfaces.Eff.Family.evaluate_surjective
#print axioms Surfaces.Eff.NeronSeveriFinite.pairing
#print Surfaces.Eff.BoundedBlowdowns
#print axioms Surfaces.Eff.NeronSeveriFinite.bounded
#print axioms Surfaces.Eff.boundedBlowdowns_of_square
#print axioms Surfaces.Eff.shortChains_of_pairing

-- The classical factorization alone supplies the entire former ruling input.
example : SteinCurve k := steinCurve k

#print SteinFactorization
#print axioms Surfaces.Eff.SteinFactorization.normal
#print axioms Surfaces.Eff.SteinFactorization.dimension
#print axioms Surfaces.Eff.SteinFactorization.ample
#print axioms Surfaces.Eff.SteinFactorization.curve
#print axioms Surfaces.Eff.SurfaceGeometry.stein

-- Arbitrary field extensions, with no assumption on the geometric fiber.
example (F K : Type u) [Field F] [Field K] [Algebra F K] : CanonicalBaseChange F K :=
  canonicalBaseChange F K

#print axioms Surfaces.Eff.trace_iso_unique
#print axioms Surfaces.Eff.canonical_unique
#print axioms Surfaces.Eff.TraceExtension.perfect
#print axioms Surfaces.Eff.canonicalBaseChange
#print SurfaceInputs
#print UniformInputs

-- Theorem 1.5 with just a model-dependent upper bound on reachable squares.
example (hp : 5 ≤ p)
    (res : ∀ (F : Type u) [Field F] [CharP F p], SurfaceResolution F)
    (can : ∀ (F : Type u) [Field F] [CharP F p], CanonicalExists F)
    (upper : ∀ (F : Type u) [Field F] [CharP F p] (A : Model F),
      ∃ m : ℤ, ∀ B, A.Reaches B → B.square ≤ m) : NefBound k X p := by
  refine Strict.nef ?_ (fun h ↦ by omega)
  intro F _ _
  exact (surfaceGeometry_iff_three F).mpr
    ⟨res F, can F, boundedBlowdowns_of_square (upper F)⟩

example (res : SurfaceResolution k) (can : CanonicalExists k)
    (tests : ∀ A : Model k, ∃ (r : ℕ) (t : SchemeWeilDivisor A.X →ₗ[ℤ] (Fin r → ℤ)),
      ∀ D, t D = 0 → 0 ≤ A.regular.pairing D D) :
    SurfaceGeometry k :=
  (surfaceGeometry_iff_three k).mpr ⟨res, can, boundedBlowdowns_of_tests tests⟩

#print axioms Surfaces.Eff.boundedBlowdowns_of_tests
#print axioms Surfaces.Eff.boundedBlowdowns_of_pairing
#print axioms Surfaces.Eff.shortChains_of_ground_chart
#print axioms Surfaces.Eff.shortChains_of_factorial_chart
#print axioms Surfaces.Eff.boundedBlowdowns_of_modTwo

end StrictAssumptions

-- Check the old input type, including the field and the scheme quantifiers.
example (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : RootNormality k p :=
  Surfaces.Eff.rootNormality k p

#print axioms Surfaces.Normality.rootNormality
#print axioms Surfaces.Eff.rootNormality

-- Check both directions so that stale build products cannot hide a missing source.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut sources : NameSet := ({} : NameSet).insert `Surfaces.Eff
  let files ← System.FilePath.walkDir "Surfaces/Eff"
  let normality ← System.FilePath.walkDir "Surfaces/Normality"
  for file in files ++ normality do
    if file.extension != some "lean" then continue
    let mod ← moduleNameOfFileName file none
    unless (env.getModuleIdx? mod).isSome do
      throwError "{file} is missing from the public import Surfaces"
    sources := sources.insert mod
  let label := fun n : Name ↦ reprStr (n.replacePrefix `Surfaces.Eff .anonymous).toString
  let mut graph := "digraph Eff {\n  rankdir=LR;\n  node [shape=box];\n"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Surfaces.Eff).isPrefixOf mod || (`Surfaces.Normality).isPrefixOf mod do continue
    unless sources.contains mod do
      throwError "Imported {mod} has no source under Surfaces/Eff or Surfaces/Normality"
    graph := graph ++ s!"  {label mod};\n"
    for dep in data.imports do
      if sources.contains dep.module then
        graph := graph ++ s!"  {label mod} -> {label dep.module};\n"
  IO.FS.writeFile ".lake/build/eff-imports.dot" (graph ++ "}\n")
  logInfo m!"Checked coverage of {sources.size} Eff and normality modules."

-- Excision via first cohomology on the resolution.
example (k : Type u) [Field k] (a : ResolutionApproximation k) : OpenDuality k :=
  ProperExcision.openDuality (properExcision a)

example (k : Type u) [Field k] (s : RelativeSerreVanishing k) : OpenDuality k :=
  ProperExcision.openDuality (properExcision_of_relativeSerre s)

#print axioms Surfaces.Eff.ProperExcision.edge_of_vanishing
#print axioms Surfaces.Eff.ProperExcision.unit_injective
#print axioms Surfaces.Eff.ProperExcision.square
#print axioms Surfaces.Eff.properExcision
#print axioms Surfaces.Eff.resolutionApproximation
#print axioms Surfaces.Eff.resolution_vanishing
#print axioms Surfaces.Eff.resolutionDimensionOne
#print axioms Surfaces.Eff.properExcision_of_relativeSerre

-- Include generated declarations, as in the separate Red61 audit.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`Surfaces.Eff).isPrefixOf mod || (`Surfaces.Normality).isPrefixOf mod do continue
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    count := count + 1
  if count == 0 then throwError "No eff declarations found"
  logInfo m!"Checked {count} declarations in Surfaces.Eff and Surfaces.Normality."

#print axioms Surfaces.Eff.relativeSerreVanishing
#print axioms Surfaces.Eff.resolutionExcision
#print axioms Surfaces.Eff.resolutionOpenDuality
#print axioms Surfaces.Eff.surfaceGeometry_iff
#print axioms Surfaces.Eff.Stein.connected
#print axioms Surfaces.Eff.steinFactorization
#print axioms Surfaces.Eff.steinCurve
#print axioms Surfaces.Eff.surfaceGeometry_iff_three

-- CE5–CE7. The finite algebra dual is invertible on every standard chart.
section CanonicalProjection

open Surfaces.Eff.CanonicalExistence

example (F : Type u) [Field F] {Y : Scheme.{u}} [Y.Over (Spec (.of F))]
    (h : RegularSurface F Y) : ∃ ω : InvertibleSheaf Y, IsCanonical F Y ω :=
  canonicalExists F h

example (F : Type u) [Field F] (r : SurfaceResolution F) :
    SurfaceGeometry F :=
  (geometry_iff_resolution F).mpr r

#print axioms Surfaces.Eff.CanonicalExistence.source_reflexive
#print axioms Surfaces.Eff.CanonicalExistence.source_dualLine
#print axioms Surfaces.Eff.CanonicalExistence.projectionDuals
#print axioms Surfaces.Eff.CanonicalExistence.canonicalExists
#print axioms Surfaces.Eff.CanonicalExistence.resolutionTheory_iff_resolution
#print axioms Surfaces.Eff.CanonicalExistence.geometry_iff_resolution
#print axioms Surfaces.Eff.shortChains_hodge
#print axioms Surfaces.Eff.boundedBlowdowns
#print axioms Surfaces.Eff.regularCase_of_resolution
#print axioms Surfaces.Eff.HeightCover.frobenius_graph
#print axioms Surfaces.Eff.absolute_D_eq_zero_iff
#print axioms Surfaces.Eff.finite_absolute_relations
#print axioms Surfaces.Eff.bounded_constant_coordinates
#print axioms Surfaces.Eff.PointBlowup.regular_local_h1
#print axioms Surfaces.Eff.PointBlowup.affine_preimage_h1
#print axioms Surfaces.Eff.BlowupTower.h1
#print axioms Surfaces.Eff.rationalModifications_of_domination
#print axioms Surfaces.Eff.ProjectiveElimination.rational
#print axioms Surfaces.Eff.StalkElimination.rational
#print axioms Surfaces.Eff.QuadraticTransform.length_drop
#print axioms Surfaces.Eff.QuadraticTransform.step
#print axioms Surfaces.Eff.QuadraticTransform.finite_colength_factor
#print axioms Surfaces.Eff.QuadraticTransform.Bound.chart
#print axioms Surfaces.Eff.QuadraticTransform.principal_tree
#print axioms Surfaces.Eff.QuadraticTransform.LocalChart.compare
#print axioms Surfaces.Eff.QuadraticTransform.point_drop
#print axioms Surfaces.Eff.QuadraticTransform.exceptional_line
#print axioms Surfaces.Eff.QuadraticTransform.fibre_regular
#print axioms Surfaces.Eff.QuadraticTransform.normal_blowup
#print axioms Surfaces.Eff.QuadraticTransform.Stage.advance
#print axioms Surfaces.Eff.QuadraticTransform.principalize
#print axioms Surfaces.Eff.QuadraticTransform.cartier_of_principal
#print axioms Surfaces.Eff.QuadraticTransform.dominate_blowup
#print axioms Surfaces.Eff.QuadraticTransform.h1_of_blowup_domination
#print axioms Surfaces.Eff.ProjectiveCoordinates.represent
#print axioms Surfaces.Eff.ProjectiveCoordinates.point_eq
#print axioms Surfaces.Eff.extend_coordinates
#print axioms Surfaces.Eff.regular_stalk_elimination
#print axioms Surfaces.Eff.regular_rational_modifications
#print axioms Surfaces.Eff.regular_affine_h1
#print axioms Surfaces.Eff.uniform_regular_h1
#print axioms Surfaces.Eff.Parts.dominant_pullback
#print axioms Surfaces.Eff.Parts.frobenius_zero
#print axioms Surfaces.Eff.HeightCover.uniform_vanishing
#print axioms Surfaces.Eff.ProperExcision.leray_injection
#print axioms Surfaces.Eff.HeightCover.twisted_bound
#print axioms Surfaces.Eff.defect_untwist
#print axioms Surfaces.Eff.HeightCover.global_bound
#print axioms Surfaces.Eff.ResolutionDimensionOne.modification_vanishing
#print axioms Surfaces.Eff.HeightCover.maximal_model
#print axioms Surfaces.Eff.ProperExcision.defect_zero_of_rank
#print axioms Surfaces.Eff.HeightCover.zero_above_maximum
#print axioms Surfaces.Eff.HeightCover.projective_vanishing_model
#print axioms Surfaces.Eff.RationalModifications.affine_chart
#print axioms Surfaces.Eff.HeightCover.resolve_of_regular
#print axioms Surfaces.Eff.QuadraticTransform.normalized_coordinates
#print axioms Surfaces.Eff.RationalModifications.chart
#print axioms Surfaces.Eff.uniform_derivatives
#print axioms Surfaces.Eff.uniform_no_alpha
#print axioms Surfaces.Eff.Parts.uniform_injective
#print axioms Surfaces.Eff.Parts.uniform_cartier
#print axioms Surfaces.Eff.RationalModifications.closed_h1
#print axioms Surfaces.Eff.HeightResolution.tower
#print axioms Surfaces.Eff.DegreePResolution.heightOne
#print axioms Surfaces.Eff.HeightCover.vanishing_model
#print axioms Surfaces.Eff.HeightCover.rational_model
#print axioms Surfaces.Eff.rational_closed_chart
#print axioms Surfaces.Eff.rational_persistence
#print axioms Surfaces.Eff.CanonicalExistence.surface_dualizing
#print axioms Surfaces.Eff.CanonicalExistence.ideal_atlas
#print axioms Surfaces.Eff.simultaneous_cartier
#print axioms Surfaces.Eff.principal_dualizing_model
#print axioms Surfaces.Eff.free_on_principal_chart
#print axioms Surfaces.Eff.rational_pullback_bijective
#print axioms Surfaces.Eff.rational_dualizing_iso
#print axioms Surfaces.Eff.rational_dualizing_model
#print axioms Surfaces.Eff.rational_ideal_power_one
#print axioms Surfaces.Eff.rational_ideal_sections
#print axioms Surfaces.Eff.rational_cartier_sections
#print axioms Surfaces.Eff.cartier_relations
#print axioms Surfaces.Eff.radical_center_map
#print axioms Surfaces.Eff.center_powers_of_lift
#print axioms Surfaces.Eff.rational_generated_one
#print axioms Surfaces.Eff.rational_generated_sections
#print axioms Surfaces.Eff.rank_one_ideal
#print axioms Surfaces.Eff.principal_transform_free
#print axioms Surfaces.Eff.rational_trace_lift
#print axioms Surfaces.Eff.ProperExcision.edge_two_surjective
#print axioms Surfaces.Eff.dualizing_pushforward_of_bijective
#print axioms Surfaces.Eff.RationalSurfaceResolution.heightOne
#print axioms Surfaces.Eff.regularCase_of_rational_resolution
#print axioms Surfaces.Eff.regularCase_of_degreeP
#print DualLine
#print ProjectionDuals
#check projection_iff
#check three_forms
#check three_sections
#check plane_perfect
#check plane_dualizing
#print axioms Surfaces.Eff.CanonicalExistence.plane_dualizing
#print axioms Surfaces.Eff.CanonicalExistence.canonical_iff_projectionDuals
#print axioms Surfaces.Eff.CanonicalExistence.geometry_iff_projectionDuals
#print axioms Surfaces.Eff.CanonicalExistence.projections
#print axioms Surfaces.Eff.CanonicalExistence.canonical_iff_duals
#print axioms Surfaces.Eff.CanonicalExistence.geometry_iff_duals
#print axioms Surfaces.Eff.CanonicalExistence.plane_top
#print axioms Surfaces.Eff.CanonicalExistence.plane_twists
#print axioms Surfaces.Eff.CanonicalExistence.canonicalExists_iff
#print axioms Surfaces.Eff.CanonicalExistence.geometry_iff

end CanonicalProjection

-- The local adjunction computation is independent of the frame comparison.
#print axioms Surfaces.Eff.Binary.Hypersurface.conormal
#print axioms Surfaces.Eff.Binary.relation_regular
#print axioms Surfaces.Eff.Binary.Plane.expand
#print axioms Surfaces.Eff.Binary.Plane.diagonal_volume
#print axioms Surfaces.Eff.Binary.conormal_fixed
#print axioms Surfaces.Eff.Binary.Scaling.eval_move
#print axioms Surfaces.Eff.Binary.Scaling.symbol_character
#print axioms Surfaces.Eff.Binary.Scaling.chart_symbol

-- Equivariance is the precise remaining fixed-point comparison.
example {k : Type u} [Field k] (δ : FiniteFrameDuality k) :
    Binary.FixedAdjunction δ ↔ Binary.SymbolCompatibility δ :=
  Binary.fixedAdjunction_iff δ

example {k : Type u} [Field k] (δ : FiniteFrameDuality k) (c : FrameCompatibility δ)
    (a : Binary.SymbolCompatibility δ) (p : ProductDuality k) (can : CanonicalExists k) :
    DiagonalDuality k :=
  ⟨δ, c, (Binary.fixedAdjunction_iff δ).mpr a, p, can⟩

#print axioms Surfaces.Eff.Binary.identify_res
#print axioms Surfaces.Eff.Binary.intertwines_iff
#print axioms Surfaces.Eff.Binary.fixedAdjunction_iff
#print axioms Surfaces.Eff.Binary.Model.eigen_of_test
#print axioms Surfaces.Eff.Binary.Model.eigen_of_compatibility

-- Alternative proof via the monogenic fiber of the first projection.
example {k : Type u} [Field k] (δ : FiniteFrameDuality k) (c : FrameCompatibility δ)
    (h : Binary.MonogenicDuality δ) (p : ProductDuality k) (can : CanonicalExists k) :
    DiagonalDuality k :=
  DiagonalDuality.ofMonogenic δ c h p can

#print axioms Surfaces.Eff.RootAlgebra.residue_perfect
#print axioms Surfaces.Eff.RootAlgebra.residue_preserved_iff
#print axioms Surfaces.Eff.RootAlgebra.residue_transport
#print axioms Surfaces.Eff.Binary.FiberComparison.determinant
#print axioms Surfaces.Eff.Binary.MonogenicDuality.fixed
#print axioms Surfaces.Eff.Binary.MonogenicDuality.equivariant
#print axioms Surfaces.Eff.Binary.Model.eigen_of_fiber
