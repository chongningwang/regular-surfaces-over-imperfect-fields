/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CaseB
public import Surfaces.Eff.HorizontalSquare
public import Surfaces.Eff.RuledReduction

/-! # A transverse genus-one curve on the original surface

A horizontal component on the resolution misses the exceptional locus.
Its image downstairs still has square zero. Adjunction and case B then
make the normal line torsion.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k F : Type u} [Field k] [Field F] {X Y S P : Scheme.{u}}
  [X.Over (Spec (.of k))] [S.Over (Spec (.of F))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {p : ℕ}
  {a : X ⟶ P} {π : P ⟶ Spec (.of k)}

theorem clear_square [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    (h : RegularSurface k X) (s : RegularSurface F S)
    (β : Y ⟶ Spec (.of F)) [LocallyOfFiniteType β] {μ : S ⟶ Y} [IsModification μ]
    {f : Y ⟶ X} [IsUniversalHomeomorphism f]
    {i : CodimensionOnePoint S} (clear : Clear s μ i) (sq : s.entry i i = 0)
    {j : CodimensionOnePoint X} (eq : (μ ≫ f) i = j) : h.entry j j ≤ 0 := by
  obtain ⟨-, aff⟩ := strict_prime_over h s β (f := f) clear.1
  obtain ⟨D, rep, eff, supp⟩ := effective_transform h s (μ ≫ f) j
  by_contra! big
  have pos := degree_positive h s (primeDiv j) D rep eq (by rwa [row_prime])
  have z : row s i D = 0 := by
    rw [row_eq_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [s.entry_comm]
    by_cases cl : IsClosed {μ (t : S)}
    · rw [clear.2 t cl, mul_zero]
    have sp := (supp t).mp ((eff t).lt_of_ne (Finsupp.mem_support_iff.mp ht).symm)
    rw [← eq] at sp
    rw [unique_above s β μ (IsUniversalHomeomorphism.isHomeomorph f) clear.1 cl sp, sq, mul_zero]
  exact pos.ne' z

theorem NegativeRuling.prime_image {K : SchemeWeilDivisor S} (r : NegativeRuling F S K)
    (h : RegularSurface k X) {s : RegularSurface F S} (th : s.SerreTheory K)
    {q : S ⟶ X} [Surjective q] [UniversallyClosed q] (v : Spec (.of F) ⟶ Spec (.of k))
    (base : q ≫ X ↘ Spec (.of k) = (S ↘ Spec (.of F)) ≫ v)
    (pa : ParaAbelian k π) (ha : a ≫ π = X ↘ Spec (.of k))
    {i : CodimensionOnePoint S} {j : CodimensionOnePoint X}
    (hd : 0 < horizontalDegree (onPrime r.g i)) (ij : q i = j) :
    Set.range (onPrime a j) = Set.range a := by
  have := pa.1
  have := h.proper
  have : IsProper (a ≫ π) := by rw [ha]; infer_instance
  have := IsProper.of_comp a π
  have eq := r.image th pa v (a := q ≫ a) (by rw [Category.assoc, ha, base])
    (horizontal_dominant hd)
  obtain ⟨b, fac, -⟩ := prime_factor q ij
  refine Set.Subset.antisymm (fun _ ⟨x, hx⟩ ↦ ⟨(prime j).subschemeι x, hx⟩) ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨t, rfl⟩ := q.surjective x
  obtain ⟨z, hz⟩ : (q ≫ a) t ∈ Set.range (onPrime (q ≫ a) i) := by
    rw [eq]
    exact Set.mem_range_self t
  refine ⟨b z, ?_⟩
  rw [onPrime, ← Category.assoc, show (prime i).subschemeι ≫ q = _ from fac,
    Category.assoc] at hz
  exact hz

theorem ResolvedChange.transverse (m : ResolvedChange h p ω)
    (r : NegativeRuling m.b.F m.A.Y m.K)
    (can : IsCanonical k X ω) (num : NumTrivial k X (LineBundleClass.mk ω))
    (pa : ParaAbelian k π) (ha : a ≫ π = X ↘ Spec (.of k))
    (nc : ¬ (Set.range a).Subsingleton) :
    ∃ j, h.entry j j = 0 ∧ Set.range (onPrime a j) = Set.range a := by
  have := m.A.regular.integral
  have := h.integral
  have img := (r.images h m.b.v m.square m.cycle.theory pa ha nc).2
  have homeo := IsUniversalHomeomorphism.isHomeomorph m.b.f
  have geom := fun i (hd : 0 < horizontalDegree (onPrime r.g i)) ↦
    horizontal_geometry m.A.regular h (m.b.Y ↘ Spec (.of m.b.F)) homeo can num m.b.v
      m.square pa ha (img i (horizontal_dominant hd))
  have nn (i) (hd : 0 < horizontalDegree (onPrime r.g i)) (pos : 0 < m.delta i) :
      0 ≤ m.A.regular.entry i i ∧ Clear m.A.regular m.A.σ i := by
    have n := img i (horizontal_dominant hd)
    rw [Category.assoc] at n
    obtain ⟨gen, ⟨A⟩⟩ := geom i hd
    exact m.cycle.section_square (m.b.ample h) (not_closed_image n) gen A pos
  have eff (i) : 0 ≤ m.delta i := m.cycle.full_effective i
  have deg : fiberDegree r.g m.delta = 2 := m.cycle.total_degree r
  obtain ⟨i, b, eq, bp, hd, -⟩ := horizontal_prime r.g eff (by rw [deg]; decide)
  have pos : 0 < m.delta i := by rw [eq]; exact Int.natCast_pos.mpr bp
  have sq := r.horizontal_square m.cycle.theory eff m.delta_num
    (fun t hor ↦ (geom t hor).1) (fun t hor a ↦ (nn t hor a).1) hd pos
  have clear := (nn i hd pos).2
  obtain ⟨j, ij⟩ := prime_downstairs m.A.regular (m.b.Y ↘ Spec (.of m.b.F)) m.A.σ homeo clear.1
  have nj := nonconstant_image_prime ij (img i (horizontal_dominant hd))
  have lower := genus_lower h pa (𝟙 _) (ha.trans (Category.comp_id _).symm) nj
  exact ⟨j, le_antisymm (clear_square h m.A.regular (m.b.Y ↘ Spec (.of m.b.F)) clear sq ij)
    (nonnegative_square h can num lower), r.prime_image h m.cycle.theory m.b.v m.square pa ha hd ij⟩

theorem normal_torsion {n : ℕ} (h : RegularSurface k X) (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (tor : mk ω ^ n = 1)
    {j : CodimensionOnePoint X} (sq : h.entry j j = 0) :
    (curveGenus k j : ℤ) = weight k j ∧ normalLine h j ^ n = 1 := by
  obtain ⟨K, rep⟩ := h.line_surjective (mk ω)
  have th := h.serreTheory can rep
  have z := (numTrivial_rows h (A := K)).mp (rep.symm ▸ num) j
  have gen : (curveGenus k j : ℤ) = weight k j := by have := th.adjunction j; omega
  have rel := congrArg (· ^ n) (adjoint_trivial th gen)
  rw [h.line_add, pullback_mul, mul_pow, rep, ← pullback_pow, tor, pullback_one, one_mul,
    one_pow] at rel
  exact ⟨gen, rel⟩

theorem caseB_transverse [Fact p.Prime] [CharP k p] (th : SurfaceInputs.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (pa : ParaAbelian k π) (ha : a ≫ π = X ↘ Spec (.of k))
    (nc : ¬ (Set.range a).Subsingleton) :
    ∃ j, h.entry j j = 0 ∧ (curveGenus k j : ℤ) = weight k j ∧
      normalLine h j ^ 12 = 1 ∧ Set.range (onPrime a j) = Set.range a := by
  have nt : ¬ TrivialAlbanese k X := fun t ↦ nc (t.constant pa ha)
  obtain ⟨m⟩ := resolved_change (th.normality k) th.resolution h can num nn
  have := m.b.characteristic
  obtain ⟨r⟩ := m.ruling (th.alternative _) (Fact.out (p := p.Prime)).one_lt nt
  obtain ⟨j, sq, nj⟩ := m.transverse r can num pa ha nc
  have tor : mk ω ^ 12 = 1 := by
    rcases caseB th h can num nn nt with ⟨-, t⟩ | ⟨-, t⟩
    · exact t
    rw [show 12 = 6 * 2 from rfl, pow_mul, t, one_pow]
  obtain ⟨gen, norm⟩ := normal_torsion h can num tor sq
  exact ⟨j, sq, gen, norm, nj⟩

end Surfaces.Eff
