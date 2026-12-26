module

public import Surfaces.Normality.Extension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Geometrically.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.Reduced

/-! # Geometric normality detected by one Frobenius pullback -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Surfaces.Normality

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [ExpChar k p]

theorem affine_iff (A : Type u) [CommRing A] [Algebra k A] :
    IsNormalScheme (pullback (Spec.algebraMap k A) (Spec.algebraMap k K)) ↔
      Normal (K ⊗[k] A) := by
  let e := pullbackSpecIso k A K
  let t := (Algebra.TensorProduct.comm k A K).toRingEquiv
  constructor
  · intro h
    have ha : Normal (A ⊗[k] K) :=
      (isNormalScheme_Spec_iff_forall_localization _).mp
        (IsNormalScheme.of_isOpenImmersion e.inv)
    exact ha.transfer t
  · intro h
    have : IsNormalScheme (Spec (.of (A ⊗[k] K))) :=
      (isNormalScheme_Spec_iff_forall_localization _).mpr (h.transfer t.symm)
    exact IsNormalScheme.of_isOpenImmersion e.hom

local instance : ObjectProperty.IsClosedUnderIsomorphisms IsNormalScheme :=
  ⟨fun e _ ↦ IsNormalScheme.of_isOpenImmersion e.inv⟩

theorem geometrically_normal [IsPurelyInseparable k K] (hp : 1 < p)
    (roots : ∀ c : k, ∃ t : K, t ^ p = algebraMap k K c)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (h : IsNormalScheme (pullback f (Spec.algebraMap k K))) :
    geometrically IsNormalScheme f := by
  have onSpec (A : CommRingCat.{u}) (j : Spec A ⟶ X) [IsOpenImmersion j] :
      geometrically IsNormalScheme (j ≫ f) := by
    let g := Spec.algebraMap k K
    have hn : IsNormalScheme (pullback (j ≫ f) g) :=
      IsNormalScheme.of_isOpenImmersion (pullback.map (j ≫ f) g f g j (𝟙 _) (𝟙 _)
        (Category.comp_id _) (by simp))
    obtain ⟨φ, eq⟩ := Spec.map_surjective (j ≫ f)
    algebraize [φ.hom]
    have e : Spec.algebraMap k A = j ≫ f := eq
    rw [← e] at hn ⊢
    rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro L _ _
    exact (affine_iff (k := k) (K := L) A).mpr
      (normal_extension hp roots ((affine_iff (k := k) (K := K) A).mp hn) L)
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let g := Spec.algebraMap k L
  refine (isNormalScheme_iff_openCover (Scheme.Pullback.openCoverOfLeft X.affineCover f g)).mpr
    fun (i : X.affineCover.I₀) ↦ ?_
  have hSpec := onSpec _ ((X.affineCover.X i).isoSpec.inv ≫ X.affineCover.f i)
  rw [Category.assoc] at hSpec
  have hi := ((geometrically IsNormalScheme).cancel_left_of_respectsIso
    (X.affineCover.X i).isoSpec.inv _).mp hSpec
  exact pullback_of_geometrically hi L g

/-- Tanaka, Proposition 2.10(3), with no restriction on the p-rank of the field. -/
theorem rootNormality (hp : 1 < p) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (h : IsNormalScheme (pullback f (Spec.map (CommRingCat.ofHom (frobenius k p))))) :
    geometrically IsNormalScheme f := by
  let _ : Algebra k k := (frobenius k p).toAlgebra
  have : IsPurelyInseparable k k := (isPurelyInseparable_iff_pow_mem k p).mpr
    fun x ↦ ⟨1, x, by rw [pow_one]; rfl⟩
  exact geometrically_normal (K := k) hp (fun c ↦ ⟨c, rfl⟩) f h

end Surfaces.Normality
