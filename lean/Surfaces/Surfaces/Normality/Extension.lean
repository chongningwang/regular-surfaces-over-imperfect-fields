module

public import Surfaces.Normality.Frobenius
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Extending the normality test to arbitrary field extensions -/

public section

open scoped TensorProduct nonZeroDivisors
open TensorProduct
namespace Surfaces.Normality

variable {k K L A : Type*} [Field k] [Field K] [Field L] [CommRing A]
  [Algebra k K] [Algebra k L] [Algebra k A]

theorem Normal.transfer {R S : Type*} [CommRing R] [CommRing S] (h : Normal R)
    (e : R ≃+* S) : Normal S := e.forall_isDomain_and_isIntegrallyClosed h

theorem Normal.fractions {R : Type*} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]
    (h : Normal (A ⊗[k] R)) : Normal (K ⊗[k] A) := by
  let g := Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom k R K)
  let : Algebra (A ⊗[k] R) (A ⊗[k] K) := g.toAlgebra
  have : IsScalarTower A (A ⊗[k] R) (A ⊗[k] K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have := IsLocalization.tensorProduct_tensorProduct_right k A R⁰ K (by
    ext x
    change g (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] algebraMap R K x
    simp [g])
  apply Normal.transfer _ (Algebra.TensorProduct.comm k A K).toRingEquiv
  exact IsLocalization.forall_isDomain_and_isIntegrallyClosed
    (R⁰.map (Algebra.TensorProduct.includeRight (R := k) (A := A))) _ h

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem Normal.fg (h : Normal A) (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra k A] [PerfectField k] [Algebra.EssFiniteType k K] : Normal (K ⊗[k] A) := by
  obtain ⟨s, ts, sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  let R := Algebra.adjoin k (s : Set K)
  let F := IntermediateField.adjoin k (s : Set K)
  have e : Nonempty (MvPolynomial s k ≃ₐ[k] R) := by
    have eq : Set.range ((↑) : s → K) = (s : Set K) := by
      ext x
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    have he := Nonempty.intro ts.1.aevalEquiv
    rw [eq] at he
    exact he
  have hr : Normal (A ⊗[k] R) := by
    let equiv := (MvPolynomial.scalarRTensorAlgEquiv (R := k) (σ := s) (N := A)).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := A)) e.some)
    exact Normal.transfer (TauCeti.MvPolynomial.forall_isDomain_and_isIntegrallyClosed h)
      equiv.toRingEquiv
  have hf : Normal (F ⊗[k] A) := hr.fractions
  have := Algebra.EssFiniteType.of_comp k F K
  have : Module.Finite F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact Normal.transfer
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isSeparable
      (k := F) (K := K) hf)
    (Algebra.TensorProduct.cancelBaseChange k F K K A).toRingEquiv

theorem Normal.perfect (h : Normal A) (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra k A] [PerfectField k] : Normal (K ⊗[k] A) := by
  classical
  apply Divides.normal
  intro a b n c hn eq
  let s := insert a (insert b ((Finset.range n).image c))
  choose t ht using (fun x : K ⊗[k] A ↦ TensorProduct.exists_finset x)
  let u := (s.biUnion t).image Prod.fst
  let F := IntermediateField.adjoin k (u : Set K)
  have : Algebra.EssFiniteType k F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite u.finite_toSet)
  let g := Algebra.TensorProduct.map F.val (AlgHom.id k A)
  have inj : Function.Injective g :=
    Module.Flat.rTensor_preserves_injective_linearMap F.val.toLinearMap F.val.injective
  have lift (x) (hx : x ∈ s) : x ∈ g.toRingHom.range := by
    rw [ht x]
    apply sum_mem
    intro i hi
    have m : i.1 ∈ F := IntermediateField.subset_adjoin k _ (Finset.mem_image_of_mem _
      (Finset.mem_biUnion.mpr ⟨x, hx, hi⟩))
    exact ⟨(⟨i.1, m⟩ : F) ⊗ₜ[k] i.2, by simp [g]⟩
  exact divides_of_range (h.fg k F) g.toRingHom inj hn eq
    (lift a (by simp [s])) (lift b (by simp [s]))
    (fun i hi ↦ lift (c i) (by simp [s, Finset.mem_image_of_mem c hi]))



/-- It suffices to check normality after a purely inseparable extension
containing the p-th roots of all elements of the base field. -/
theorem normal_extension [IsPurelyInseparable k K] {p : ℕ} [ExpChar k p] (hp : 1 < p)
    (roots : ∀ t : k, ∃ u : K, u ^ p = algebraMap k K t)
    (h : Normal (K ⊗[k] A)) (L : Type*) [Field L] [Algebra k L] : Normal (L ⊗[k] A) := by
  let E := AlgebraicClosure L
  let F := perfectClosure k E
  let g : K →ₐ[k] E := IsAlgClosed.lift
  let j : K →ₐ[k] F := g.codRestrict F.toSubalgebra fun x ↦ by
    obtain ⟨n, t, ht⟩ := IsPurelyInseparable.pow_mem k p x
    apply (mem_perfectClosure_iff_pow_mem p).mpr
    exact ⟨n, t, by rw [← map_pow, ← ht, g.commutes]⟩
  have := expChar_of_injective_algebraMap (algebraMap k F).injective p
  have hf := normal_pure hp roots h j (frobeniusEquiv F p).surjective
  have he : Normal (E ⊗[k] A) := (hf.perfect F E).transfer
    (Algebra.TensorProduct.cancelBaseChange k F E E A).toRingEquiv
  exact (he.transfer
    (Algebra.TensorProduct.cancelBaseChange k L E E A).symm.toRingEquiv).descend

end Surfaces.Normality
