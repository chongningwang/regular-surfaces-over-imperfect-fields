/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AlbaneseSpan
public import Surfaces.Eff.HorizontalImage
public import Surfaces.Eff.SteinFibration
public import Surfaces.Eff.Constants

/-! # The Albanese variety in case B is a curve

The horizontal prime and the surface have the same image. Over its
constant field the prime is a smooth curve of genus one and hence a
torsor under its Jacobian. The classical quotient theorem now forces
the image to be the entire Albanese variety.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Scheme.Modules

variable {k F : Type u} [Field k] [Field F] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {a : X ⟶ P} {p : ℕ} {ω : InvertibleSheaf X}

theorem genus_of_prime (h : RegularSurface k X) {i : CodimensionOnePoint X}
    (gen : (curveGenus k i : ℤ) = weight k i)
    [(prime i).subscheme.Over (Spec (.of F))]
    [(prime i).subscheme.IsCurveOver F]
    (ex : Function.Bijective (baseRingToGlobalSections F (prime i).subscheme)) :
    Scheme.genus F (prime i).subscheme = 1 := by
  let _ := curveOver k i
  have := h.prime_curve i
  let C := (prime i).subscheme
  have cf := isField_of_universallyClosed k (C ↘ Spec (.of k))
  let O := InvertibleSheaf.trivial C
  have pos : 0 < Module.finrank k (Cohomology O.obj 0) := Int.natCast_pos.mp (h.weight_positive i)
  have eq : Module.finrank k (Cohomology O.obj 1) =
      Module.finrank k (Cohomology O.obj 0) := Int.ofNat_inj.mp gen
  have one : Module.finrank Γ(C, ⊤) (Cohomology O.obj 1) = 1 := by
    rw [finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul k cf O.obj 1] at eq
    exact Nat.eq_of_mul_eq_mul_left pos (eq.trans (mul_one _).symm)
  rw [Scheme.genus_def, finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul F cf,
    finrank_cohomology_zero_trivial_eq_one_of_surjective F ex.2, one_mul]
  exact one

/-- Two facts about abelian varieties, used over the exact constants of a curve. -/
structure EllipticImages (p : ℕ) : Prop where
  torsors : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], GenusOneTorsors F
  quotients : ∀ (F : Type u) [Field F] [CharP F p] [IsSepClosed F], AbelianImageQuotients F

variable [Fact p.Prime] [CharP k p] [IsSepClosed k]

theorem Albanese.prime_surjective (A : Albanese k X π a) (th : EllipticImages.{u} p)
    (h : RegularSurface k X) {i : CodimensionOnePoint X}
    (gen : (curveGenus k i : ℤ) = weight k i) (nc : ¬ (Set.range a).Subsingleton)
    (eq : Set.range (onPrime a i) = Set.range a) : Surjective a := by
  have := h.integral
  let _ := curveOver k i
  have := h.prime_curve i
  let C := (prime i).subscheme
  obtain ⟨F, field, alg, over, finite, proper, ex, comp⟩ := exact_field k C
  have : IsSepClosed F := Algebra.IsAlgebraic.isSepClosed (F := k)
  have : CharP F p := charP_of_injective_ringHom (algebraMap k F).injective p
  have : C.IsCurveOver F := ⟨Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k⟩
  have one := genus_of_prime h gen ex
  have base : onPrime a i ≫ π = (C ↘ Spec (.of F)) ≫ Spec.algebraMap k F := by
    rw [onPrime, Category.assoc, A.overBase, comp]
    rfl
  have sm := A.target.genus_one_smooth _ base (by rw [eq]; exact nc) one ex
  have pa := th.torsors F ex one sm
  have sq := IsPullback.of_hasPullback π (Spec.algebraMap k F)
  exact A.covers (p := p) h.constants (th.quotients F) sq pa (sq.lift_snd _ _ base)
    (by rw [sq.lift_fst, eq])

theorem caseB_albanese (th : SurfaceInputs.{u} p) (ab : EllipticImages.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (A : Albanese k X π a) (nt : ¬ TrivialAlbanese k X) :
    Surjective a ∧ topologicalKrullDim P = 1 := by
  have := h.integral
  have nc := mt (A.constant_iff h.constants).mpr nt
  obtain ⟨j, -, gen, -, eq⟩ := caseB_transverse th h can num nn A.target A.overBase nc
  have sur := A.prime_surjective ab h gen nc eq
  have dim := caseB_image th h can num nn A.target A.overBase nc
  rw [Set.range_eq_univ.mpr a.surjective,
    (Homeomorph.Set.univ P).isHomeomorph.topologicalKrullDim_eq] at dim
  exact ⟨sur, dim⟩

end Surfaces.Eff
