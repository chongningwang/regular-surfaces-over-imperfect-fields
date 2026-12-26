/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.KoszulComplex
import all Surfaces.Geonormal.KoszulComplex
import all Surfaces.Geonormal.QuadraticCount

/-! # The Koszul comparison for the local genus bound in Theorem 8.3 -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Geonormal.Taylor

universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

variable {W : Scheme.{u}} [W.Over (Spec (.of K))]
variable (L : W.IdealSheafData) (a b : Γ(W, ⊤))
  (ha : a ∈ L.sections ⊤) (hb : b ∈ L.sections ⊤) (G : GlobalFunctions K R W)

def readMod : Cohomology (L ^ 2).sheaf 0 →ₗ[K] R ⧸ Ideal.span {G.e a, G.e b} :=
  (Ideal.Quotient.mkₐ K _).toLinearMap.comp (readH0 (L ^ 2) G)

/-- The image in R/(a,b) is a quotient of the image of the connecting map.
This uses the sheaf cohomology sequence of the displayed Koszul complex. -/
theorem koszul_image (short : (koszul L a b ha hb).ShortExact)
    [Module.Finite K (Cohomology (unit W) 1)] :
    Module.Finite K (readMod L a b G).range ∧
    Module.finrank K (readMod L a b G).range ≤ Module.finrank K (Cohomology (unit W) 1) := by
  let δ : Cohomology (L ^ 2).sheaf 0 →ₗ[K] Cohomology (unit W) 1 :=
    cohomologyδBaseLinear K W short 0 1 rfl
  have le : δ.ker ≤ (readMod L a b G).ker := by
    have eq : δ.ker = (cohomologyMapBaseLinear K W (koszulMap L a b ha hb) 0).range :=
      (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K W short 0).linearMap_ker_eq
    rw [eq]
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change readSection (L ^ 2) G ((cohomologyZeroBaseLinearEquiv K W _)
      (cohomologyMapBaseLinear K W (koszulMap L a b ha hb) 0 x)) ∈ _
    rw [cohomologyZeroBaseLinearEquiv_naturality]
    exact koszul_top L a b ha hb G _
  obtain ⟨fin, h⟩ := image_bound δ _ le
  exact ⟨fin, h.trans (Submodule.finrank_le _)⟩

/-- Any ideal of functions giving sections of L² contributes at most h¹. -/
theorem koszul_bound (short : (koszul L a b ha hb).ShortExact)
    [Module.Finite K (Cohomology (unit W) 1)]
    (I : Ideal R) (lift : ∀ x ∈ I, G.e.symm x ∈ (L ^ 2).sections ⊤) :
    let V := layer K I (Ideal.span {G.e a, G.e b})
    Module.Finite K V ∧ Module.finrank K V ≤ Module.finrank K (Cohomology (unit W) 1) := by
  obtain ⟨fin, bound⟩ := koszul_image L a b ha hb G short
  have le : layer K I (Ideal.span {G.e a, G.e b}) ≤ (readMod L a b G).range := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := in_layer.mp hx
    obtain ⟨y, rfl⟩ := mem_readH0 _ G (lift r hr)
    exact ⟨y, rfl⟩
  exact ⟨Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le),
    (Submodule.finrank_mono le).trans bound⟩

/-- Sections of J lift to the invertible ideal on the resolution. The
chosen pair must give the short exact Koszul sequence there. -/
structure KoszulData (K : Type u) [Field K] {R : Type u} [CommRing R] [Algebra K R]
    (J : Ideal R) (x y : J) (g : ℕ) where
  W : Scheme.{u}
  overK : W.Over (Spec (.of K))
  functions : let _ := overK; GlobalFunctions K R W
  L : W.IdealSheafData
  lift : let _ := overK; ∀ z ∈ J, functions.e.symm z ∈ L.sections ⊤
  short : let _ := overK
          (koszul L _ _ (lift x x.property) (lift y y.property)).ShortExact
  finite : let _ := overK; Module.Finite K (Cohomology (unit W) 1)
  genus : let _ := overK; Module.finrank K (Cohomology (unit W) 1) = g

variable {J : Ideal R} {g c : ℕ}

/-- A form that also applies to the extra sections used in the rank-one case. -/
theorem KoszulData.bound {x y : J} (d : KoszulData K J x y g)
    (I : Ideal R) (lift : let _ := d.overK
                         ∀ z ∈ I, d.functions.e.symm z ∈ (d.L ^ 2).sections ⊤) :
    Module.Finite K (layer K I (Ideal.span {(x : R), (y : R)})) ∧
      Module.finrank K (layer K I (Ideal.span {(x : R), (y : R)})) ≤ g := by
  let _ := d.overK
  have := d.finite
  have h := koszul_bound d.L _ _ (d.lift x x.property) (d.lift y y.property)
    d.functions d.short I lift
  let P := Ideal.span {(x : R), (y : R)}
  have e : Ideal.span {d.functions.e (d.functions.e.symm (x : R)),
      d.functions.e (d.functions.e.symm (y : R))} = P := by
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  dsimp only at h
  rw [e, d.genus] at h
  exact h

theorem counted_le_genus (w : Frame c → J)
    (d : KoszulData K J (w (.inl ())) (w (.inr (.inl ()))) g)
    (inter : pairIdeal w ⊓ J ^ 2 = pairIdeal w * J) :
    Module.finrank K (layer K (J ^ 2) (pairIdeal w * J ⊔ J ^ 3)) ≤ g := by
  let _ := d.overK
  obtain ⟨fin, bound⟩ := d.bound (J ^ 2) (square_sections d.L d.functions d.lift)
  change Module.Finite K (layer K (J ^ 2) (pairIdeal w)) at fin
  have le : pairIdeal w ⊓ J ^ 2 ≤ pairIdeal w * J ⊔ J ^ 3 := inter.le.trans le_sup_left
  exact (layer_bound (K := K) _ _ _ le).2.trans bound
open IsLocalRing

variable [IsLocalRing R] [IsNoetherianRing R]

theorem Slice.radical {n : ℕ} {ι : Type*} [Finite ι] (s : Slice K R ι n) (hn : n ≠ 0) :
    s.J.radical = maximalIdeal R := by
  have ne : s.J ≠ ⊤ := by
    intro h
    have e := s.finrank
    rw [h] at e
    exact hn (e.symm.trans (Module.finrank_zero_of_subsingleton))
  have top := IsLocalRing.le_maximalIdeal ne
  refine le_antisymm ((Ideal.IsRadical.radical_le_iff
    (Ideal.IsPrime.isRadical (inferInstance : (maximalIdeal R).IsPrime))).mpr top) ?_
  have le : maximalIdeal (Hat R) ≤ (sliceIdeal s.φ n).radical := by
    have e : Ideal.map s.φ (maximalIdeal _) = maximalIdeal (Hat R) :=
      map_maximalIdeal_of_surjective s.φ.toRingHom s.onto
    rw [← e]
    exact (Ideal.map_mono (cut_radical n)).trans (Ideal.map_radical_le _)
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_le_iff_le_comap,
    Ideal.comap_radical] at le
  have contract := s.contract 1
  simp only [pow_one] at contract
  rwa [contract] at le

/-- Geometric input for an ideal primary to the closed point. The first
two members of the frame must generate the transformed ideal on W. -/
def HasKoszulPair (K : Type u) [Field K] {R : Type u} [CommRing R] [Algebra K R]
    (J : Ideal R) (c g : ℕ) : Prop :=
  ∃ (w : Frame c → J) (B : Module.Basis (Frame c) (R ⧸ J) J.Cotangent),
    (∀ i, J.toCotangent (w i) = B i) ∧
    Nonempty (KoszulData K J (w (.inl ())) (w (.inr (.inl ()))) g)

/-- The local genus estimate from the degree-two count and the Koszul sequence. -/
theorem genus_comparison [IsDomain R] {p : ℕ} [CharP K p] (hp : p.Prime) (large : 7 ≤ p)
    (D : Derivation K R R) {t : R}
    (res : ∀ x : R, ∃ a : K, x - algebraMap K R a ∈ maximalIdeal R)
    (ht : t ∈ maximalIdeal R) (hit : D t = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c)
    (geom : ∀ s : Slice K R (Fin (c + 1)) (2 * (p / 6)),
      s.J.radical = maximalIdeal R → HasKoszulPair K s.J c g) :
    2 * (p / 6) * ((c + 1).choose 2 - c) ≤ g ∧
    ∃ (s : Slice K R (Fin (c + 1)) (2 * (p / 6))) (f : Fin c → MvPowerSeries (Fin (c + 1)) K),
      s.v (.inl ()) = t ^ (2 * (p / 6)) ∧ (∀ i, f i ∈ maximalIdeal _ ^ 2) ∧
      (RingHom.ker s.φ ⊔ cut (2 * (p / 6)) ^ 3 =
        Ideal.span (Set.range (includeFiber ∘ f)) ⊔ cut (2 * (p / 6)) ^ 3) ∧
      (2 ≤ c ∨ (c = 1 ∧ ∀ i, f i ∈ maximalIdeal _ ^ 3) → 2 * (p / 6) ≤ g) := by
  obtain ⟨s, f, param, order, eq, count⟩ :=
    local_quadratic_count hp D res ht hit dim emb ci
  obtain ⟨w, B, hw, ⟨d⟩⟩ := geom s (s.radical (by omega))
  obtain ⟨inter, lower, cases⟩ := count w B hw
  have bound := counted_le_genus w d inter
  exact ⟨lower.trans bound, s, f, param, order, eq, fun h ↦ (cases h).trans bound⟩

end Surfaces.Geonormal.Taylor
