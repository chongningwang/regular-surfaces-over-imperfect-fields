/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.KoszulExact
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.KrullDimension.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import all Surfaces.Geonormal.KoszulExact
import all Surfaces.Geonormal.SliceDescent
import all Surfaces.Geonormal.KoszulComparison
import all Surfaces.Geonormal.QuadraticCount
import all Surfaces.Geonormal.RankOneGeneration
import all Surfaces.Geonormal.RankOneGenus

/-! # General generators for the Koszul comparison in Theorem 8.3 -/

public section
noncomputable section

namespace Surfaces.Geonormal.Taylor

open Module IsLocalRing

universe u
variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] {J : Ideal R} {c : ℕ}

/-- A generating family whose classes form a basis modulo the square. -/
structure ConormalFrame (J : Ideal R) (c : ℕ) where
  w : Frame c → J
  span : Ideal.span (Set.range fun i ↦ (w i : R)) = J
  B : Basis (Frame c) (R ⧸ J) J.Cotangent
  basis : ∀ i, J.toCotangent (w i) = B i

def Slice.frame [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}
    (S : Slice K R (Fin (c + 1)) n) : ConormalFrame S.J c := by
  let e : (Unit ⊕ Fin (c + 1)) ≃ Frame c := Fintype.equivOfCardEq (by simp [Frame]; omega)
  refine ⟨S.generator ∘ e.symm, ?_, S.basis.reindex e, fun i ↦ ?_⟩
  · change Ideal.span (Set.range (S.v ∘ e.symm)) = _
    rw [e.symm.surjective.range_comp]
    rfl
  · rw [Basis.reindex_apply, S.basis_apply]
    rfl

namespace ConormalFrame

variable (F : ConormalFrame J c)

/-- An elementary column operation simultaneously preserves generation and the basis. -/
theorem shear (i j : Frame c) (ne : j ≠ i) (r : R) :
    ∃ G : ConormalFrame J c, G.w i = F.w i + r • F.w j ∧
      ∀ k, k ≠ i → G.w k = F.w k := by
  classical
  let w := Function.update F.w i (F.w i + r • F.w j)
  have sp : Ideal.span (Set.range fun k ↦ (w k : R)) = J := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact (w k).property
    · let I := Ideal.span (Set.range fun k ↦ (w k : R))
      have mem (k) : (w k : R) ∈ I := Ideal.subset_span ⟨_, rfl⟩
      have old (k) (h : k ≠ i) : (F.w k : R) ∈ I := by simpa [w, h] using mem k
      refine F.span.ge.trans (Ideal.span_le.mpr ?_)
      rintro _ ⟨k, rfl⟩
      by_cases h : k = i
      · subst k
        have hi : (F.w i : R) + r * (F.w j : R) ∈ I := by
          simpa [w] using mem i
        exact (I.add_mem_iff_left (I.mul_mem_left r (old j ne))).mp hi
      · exact old k h
  let v := algebraMap R (R ⧸ J) r • F.B j
  have hv : F.B.coord i v = 0 := by
    simp [v, Basis.coord_apply, Ne.symm ne]
  refine ⟨⟨w, sp, F.B.map (LinearEquiv.transvection hv), ?_⟩,
    Function.update_self .., fun k h ↦ Function.update_of_ne h ..⟩
  intro k
  rw [Basis.map_apply, LinearEquiv.transvection.apply]
  by_cases h : k = i
  · subst k
    simp [w, v, Basis.coord_apply, F.basis, algebraMap_smul]
  · simp [w, h, Basis.coord_apply, Ne.symm h, F.basis]

variable (K) [Infinite K]

include K in
omit [Infinite K] in
private theorem finite_bad (I : Ideal R) (x y : R) (h : x ∉ I ∨ y ∉ I) :
    {t : K | x + algebraMap K R t * y ∈ I}.Finite := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  by_contra ne
  have unit : IsUnit (algebraMap K R (a - b)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map _
  have hy : y ∈ I := by
    apply (I.unit_mul_mem_iff_mem unit).mp
    rw [map_sub, sub_mul]
    simpa only [add_sub_add_left_eq_sub] using I.sub_mem ha hb
  exact h.elim (fun hx ↦ hx ((I.add_mem_iff_left (I.mul_mem_left _ hy)).mp ha)) (· hy)

include K in
/-- Vary one member of a frame to avoid finitely many proper conditions. -/
theorem avoid {X : Type*} (i : Frame c) {T : Set X} (fin : T.Finite)
    (bad : X → Ideal R) (proper : ∀ x ∈ T, ¬ J ≤ bad x) :
    ∃ G : ConormalFrame J c, (∀ x ∈ T, (G.w i : R) ∉ bad x) ∧
      ∀ k, k ≠ i → G.w k = F.w k := by
  classical
  induction T, fin using Set.Finite.induction_on with
  | empty => exact ⟨F, by simp, fun _ _ ↦ rfl⟩
  | @insert x T hx fin ih =>
    obtain ⟨G, ok, same⟩ := ih fun y hy ↦ proper y (Set.mem_insert_of_mem _ hy)
    by_cases h : (G.w i : R) ∈ bad x
    · obtain ⟨j, hj⟩ : ∃ j, (G.w j : R) ∉ bad x := by
        by_contra! all
        apply proper x (Set.mem_insert _ _)
        refine G.span.ge.trans (Ideal.span_le.mpr ?_)
        rintro _ ⟨k, rfl⟩
        exact all k
      have ne : j ≠ i := by rintro rfl; exact hj h
      let E (y : X) := {t : K | (G.w i : R) + algebraMap K R t * (G.w j : R) ∈ bad y}
      have fe : (⋃ y ∈ insert x T, E y).Finite := by
        apply (fin.insert x).biUnion
        rintro y (rfl | hy)
        · exact finite_bad K _ _ _ (Or.inr hj)
        · exact finite_bad K _ _ _ (Or.inl (ok y hy))
      obtain ⟨t, ht⟩ := fe.exists_notMem
      obtain ⟨H, eq, keep⟩ := G.shear i j ne (algebraMap K R t)
      refine ⟨H, ?_, fun k hk ↦ (keep k hk).trans (same k hk)⟩
      intro y hy
      rw [eq]
      exact fun hm ↦ ht (Set.mem_iUnion₂.mpr ⟨y, hy, hm⟩)
    · exact ⟨G, Set.forall_mem_insert.mpr ⟨h, ok⟩, same⟩

end ConormalFrame

open TopologicalSpace Order

/-- On a Noetherian fiber of dimension at most one, a closed set missing a point of
each component is finite. -/
theorem finite_zeros {X : Type*} [TopologicalSpace X] [T0Space X] [NoetherianSpace X]
    (dim : topologicalKrullDim X ≤ 1) {Z : Set X} (closed : IsClosed Z)
    (miss : ∀ C ∈ irreducibleComponents X, ∃ x ∈ C, x ∉ Z) : Z.Finite := by
  have small (C : Set Z) (hc : C ∈ irreducibleComponents Z) :
      (Subtype.val '' C : Set X).Subsingleton := by
    let A : IrreducibleCloseds X :=
      ⟨Subtype.val '' C, hc.1.image _ continuous_subtypeVal.continuousOn,
        closed.isClosedEmbedding_subtypeVal.isClosedMap _
          (isClosed_of_mem_irreducibleComponents _ hc)⟩
    obtain ⟨D, hd, le⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ A.isIrreducible
    let B : IrreducibleCloseds X := ⟨D, hd.1, isClosed_of_mem_irreducibleComponents _ hd⟩
    have lt : A < B := by
      obtain ⟨x, hx, h⟩ := miss D hd
      refine lt_of_le_not_ge le ?_
      intro sub
      have hA : x ∈ (Subtype.val '' C : Set X) := sub hx
      obtain ⟨z, _, rfl⟩ := hA
      exact h z.property
    have all (x : X) (hx : x ∈ A) : (A : Set X) ⊆ closure {x} := by
      let P : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure,
        isClosed_closure⟩
      change A ≤ P
      by_contra h
      have l : P < A := lt_of_le_not_ge
        (closure_minimal (Set.singleton_subset_iff.mpr hx) A.isClosed) h
      have bound : height B ≤ 1 := WithBot.coe_le_coe.mp ((height_le_krullDim B).trans dim)
      have lo : 1 ≤ height A := le_trans (by simp) (height_add_one_le l)
      have : (1 : ℕ∞) + 1 ≤ 1 :=
        (add_le_add_left lo 1).trans ((height_add_one_le lt).trans bound)
      norm_num at this
    intro x hx y hy
    exact ((specializes_iff_mem_closure.mpr (all x hx hy)).antisymm
      (specializes_iff_mem_closure.mpr (all y hy hx))).eq
  have fin := (NoetherianSpace.finite_irreducibleComponents (α := Z)).biUnion
    (t := fun C ↦ Subtype.val '' C) (fun C h ↦ (small C h).finite)
  apply fin.subset
  intro x hx
  let z : Z := ⟨x, hx⟩
  exact Set.mem_iUnion₂.mpr ⟨_, irreducibleComponent_mem_irreducibleComponents z,
    z, mem_irreducibleComponent, rfl⟩

open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData

namespace GeneralPair

variable {W : Scheme.{u}} (f : R →+* Γ(W, ⊤))

/-- Locus on which the section generates the transformed ideal. -/
def good (J : Ideal R) (a : R) : Set W :=
  {x | ∃ V : W.affineOpens, x ∈ V.val ∧ (transformed f J).ideal V =
    (transformed f (Ideal.span {a})).ideal V}

theorem isOpen_good (a : R) : IsOpen (good f J a) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨V, hx, eq⟩
  exact ⟨V.val, fun y hy ↦ ⟨V, hy, eq⟩, V.val.isOpen, hx⟩

private def restrict (V : W.affineOpens) : R →+* Γ(W, V.val) :=
  (W.presheaf.map V.val.leTop.op).hom.comp f

private theorem transformed_chart (V : W.affineOpens) (I : Ideal R) :
    (transformed f I).ideal V = I.map (restrict f V) := by
  rw [transformed, ofIdealTop_ideal, Ideal.map_map]
  rfl

/-- At each point the sections that fail to generate lie in a proper condition on J. -/
theorem bad_ideal (charts : RegularCharts (transformed f J)) (x : W) :
    ∃ I : Ideal R, ¬ J ≤ I ∧ ∀ a ∈ J, a ∉ I → x ∈ good f J a := by
  obtain ⟨V, hx, _, u, reg, eq⟩ := charts ⊤ x trivial
  let p := (V.property.primeIdealOf ⟨x, hx⟩).asIdeal
  let g := restrict f V
  let I := (Ideal.span {u} * p).comap g
  have gen : J.map g = Ideal.span {u} := (transformed_chart f V J).symm.trans eq
  refine ⟨I, ?_, ?_⟩
  · intro le
    have h : J.map g ≤ Ideal.span {u} * p := Ideal.map_le_iff_le_comap.mpr le
    rw [gen, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul] at h
    obtain ⟨r, hr, e⟩ := h
    have one : r = 1 := reg (e.trans (mul_one u).symm)
    exact (V.property.primeIdealOf ⟨x, hx⟩).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hr (one.symm ▸ isUnit_one))
  intro a ha avoid
  have mem : g a ∈ Ideal.span {u} := gen ▸ Ideal.mem_map_of_mem g ha
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp mem
  have h : x ∈ W.basicOpen r := by
    apply (V.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ r).mpr
    exact fun h ↦ avoid (Ideal.mem_span_singleton_mul.mpr ⟨r, h, hr.symm⟩)
  let D : W.affineOpens := ⟨W.basicOpen r, V.property.basicOpen r⟩
  have le : D ≤ V := W.basicOpen_le r
  refine ⟨D, h, ?_⟩
  have unit : IsUnit ((W.presheaf.map (homOfLE le).op).hom r) :=
    W.toRingedSpace.isUnit_res_basicOpen r
  rw [← map_ideal _ le, ← map_ideal (transformed f (Ideal.span {a})) le, eq,
    transformed_chart, Ideal.map_span (restrict f V), Set.image_singleton]
  change _ = Ideal.map (W.presheaf.map (homOfLE le).op).hom (Ideal.span {g a})
  rw [hr, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton, map_mul,
    Ideal.span_singleton_mul_right_unit unit]

variable (K) [Infinite K]

include K in
/-- Choose the two generators in turn on a fiber of dimension at most one. -/
theorem on_fiber (F : ConormalFrame J c) (charts : RegularCharts (transformed f J))
    (E : Set W) [NoetherianSpace E] (dim : topologicalKrullDim E ≤ 1) :
    ∃ G : ConormalFrame J c, E ⊆ good f J (G.w (.inl ())) ∪ good f J (G.w (.inr (.inl ()))) := by
  classical
  choose bad proper works using bad_ideal f charts
  have point (C : irreducibleComponents E) : ∃ x : E, x ∈ C.val := C.property.1.nonempty
  choose x hx using point
  have : Finite (irreducibleComponents E) := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨G, first, _⟩ := F.avoid K (.inl ()) (Set.finite_range (fun C ↦ (x C).val))
    bad (fun z _ ↦ proper z)
  let U := good f J (G.w (.inl ()))
  let Z : Set E := (Subtype.val ⁻¹' U)ᶜ
  have fin : Z.Finite := by
    refine finite_zeros dim (((isOpen_good f _).preimage continuous_subtypeVal).isClosed_compl) ?_
    intro C hC
    let i : irreducibleComponents E := ⟨C, hC⟩
    exact ⟨x i, hx i, not_not.mpr (works _ _ (G.w (.inl ())).property
      (first _ ⟨i, rfl⟩))⟩
  obtain ⟨H, second, same⟩ := G.avoid K (.inr (.inl ())) (fin.image Subtype.val)
    bad (fun z _ ↦ proper z)
  refine ⟨H, ?_⟩
  rw [same (.inl ()) (by simp)]
  intro z hz
  by_cases h : z ∈ U
  · exact Or.inl h
  · exact Or.inr (works z _ (H.w (.inr (.inl ()))).property (second z ⟨⟨z, hz⟩, h, rfl⟩))

private theorem cover_eq (G : ConormalFrame J c)
    (cover : ∀ x : W, x ∈ good f J (G.w (.inl ())) ∪ good f J (G.w (.inr (.inl ())))) :
    transformed f (pairIdeal G.w) = transformed f J := by
  let I := pairIdeal G.w
  have le : I ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ (rfl | rfl) <;> exact Subtype.property _
  have aux (a : R) (ha : a ∈ I) (x : W) (hx : x ∈ good f J a) :
      ∃ V : W.affineOpens, x ∈ V.val ∧ (transformed f I).ideal V = (transformed f J).ideal V := by
    obtain ⟨V, hv, eq⟩ := hx
    refine ⟨V, hv, le_antisymm ?_ ?_⟩
    · rw [transformed_chart, transformed_chart]
      exact Ideal.map_mono le
    · rw [eq, transformed_chart, transformed_chart]
      apply Ideal.map_mono
      rwa [Ideal.span_singleton_le_iff_mem]
  have localEq (x : W) :
      ∃ V : W.affineOpens, x ∈ V.val ∧ (transformed f I).ideal V = (transformed f J).ideal V :=
    (cover x).elim (aux _ (Ideal.subset_span (Or.inl rfl)) x)
      (aux _ (Ideal.subset_span (Or.inr rfl)) x)
  choose V mem eq using localEq
  exact ext_of_iSup_eq_top V (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, mem x⟩) eq

end GeneralPair

namespace Principalization

variable {g : ℕ} (P : Principalization K J g)

/-- The structural morphism induced by the chosen identification of global functions. -/
def projection : P.W ⟶ Spec (.of R) :=
  let _ := P.overK
  P.W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom P.functions.e.symm.toRingHom)

variable [IsLocalRing R]

def exceptionalFiber : Set P.W := {x | P.projection x = closedPoint R}

private theorem cover_of_fiber [IsProper P.projection] (U : Set P.W)
    (op : IsOpen U) (cover : P.exceptionalFiber ⊆ U) : ∀ x : P.W, x ∈ U := by
  intro x
  by_contra hx
  have cl := P.projection.isClosedMap _ op.isClosed_compl
  have mem : closedPoint R ∈ P.projection '' Uᶜ :=
    (specializes_closedPoint (P.projection x)).mem_closed cl ⟨x, hx, rfl⟩
  obtain ⟨y, hy, eq⟩ := mem
  exact hy (cover eq)

/-- On a proper integral principalization, a general pair generates everywhere and
extends to a conormal basis. -/
theorem general_pair [Infinite K] [IsNoetherianRing R] [IsIntegral P.W]
    [IsProper P.projection] (hne : J ≠ ⊥) (F : ConormalFrame J c)
    (dim : topologicalKrullDim P.exceptionalFiber ≤ 1) : HasKoszulPair K J c g := by
  let _ := P.overK
  let f := P.functions.e.symm.toRingHom
  have : CompactSpace P.W := QuasiCompact.compactSpace_of_compactSpace P.projection
  have : IsNoetherian P.W := { __ := LocallyOfFiniteType.isLocallyNoetherian P.projection }
  obtain ⟨a, ha, ne⟩ := (Submodule.ne_bot_iff J).mp hne
  have nz : P.functions.e.symm a ≠ 0 := (map_ne_zero_iff _ P.functions.e.symm.injective).mpr ne
  have charts := P.charts.regular (transformed_lift f ha) nz
  obtain ⟨G, cover⟩ := GeneralPair.on_fiber K f F charts P.exceptionalFiber dim
  apply P.hasKoszulPair hne G.w G.B G.basis
  apply GeneralPair.cover_eq f G
  exact P.cover_of_fiber _ ((GeneralPair.isOpen_good f _).union
    (GeneralPair.isOpen_good f _)) cover

end Principalization

variable [IsLocalRing R] {g : ℕ}

/-- A proper surface principalization of a nonzero proper ideal has exceptional
fiber of dimension at most one. -/
theorem Principalization.fiber_dim [IsDomain R] (P : Principalization K J g)
    [IsIntegral P.W] [IsProper P.projection] (hne : J ≠ ⊥) (proper : J ≠ ⊤)
    (dim : topologicalKrullDim P.W ≤ 2) : topologicalKrullDim P.exceptionalFiber ≤ 1 := by
  have : CompactSpace P.W := QuasiCompact.compactSpace_of_compactSpace P.projection
  have : IsDominant P.projection := by
    let _ := P.overK
    have : IsIso (CommRingCat.ofHom P.functions.e.symm.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr P.functions.e.symm.bijective
    unfold projection
    infer_instance
  have cl : IsClosed P.exceptionalFiber :=
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (closedPoint R)).mpr
      (maximalIdeal.isMaximal R)).preimage P.projection.continuous
  have ne : P.exceptionalFiber ≠ Set.univ := by
    intro h
    let η : PrimeSpectrum R := ⟨⊥, inferInstance⟩
    obtain ⟨x, hx⟩ := P.projection.surjective η
    have eq : P.projection x = closedPoint R := show x ∈ P.exceptionalFiber by simp [h]
    have bot : maximalIdeal R = ⊥ := congrArg PrimeSpectrum.asIdeal (eq.symm.trans hx)
    exact hne (le_bot_iff.mp ((le_maximalIdeal proper).trans bot.le))
  have h := (cl.topologicalKrullDim_add_one_le ne).trans dim
  apply ENat.WithBot.add_le_add_natCast_right_iff (c := 1) |>.mp
  norm_num
  exact h

/-- Resolution input for the slice ideals. No pair or exactness data are required. -/
def SurfacePrincipalizations (K R : Type u) [Field K] [CommRing R] [Algebra K R]
    [IsLocalRing R] (c n g : ℕ) : Prop :=
  ∀ S : Slice K R (Fin (c + 1)) n, S.J.radical = maximalIdeal R →
    ∃ P : Principalization K S.J g, IsIntegral P.W ∧ IsProper P.projection ∧
      topologicalKrullDim P.W ≤ 2

variable [IsDomain R] [IsNoetherianRing R]

theorem Slice.hasGeneralPair [Infinite K] {n : ℕ} (S : Slice K R (Fin (c + 1)) n)
    (rad : S.J.radical = maximalIdeal R) (resolve : SurfacePrincipalizations K R c n g) :
    HasKoszulPair K S.J c g := by
  obtain ⟨P, integral, proper, dim⟩ := resolve S rad
  have ne : S.J ≠ ⊤ := by
    intro h
    rw [h, Ideal.radical_top] at rad
    exact (maximalIdeal.isMaximal R).ne_top rad.symm
  exact P.general_pair S.nonzero S.frame (P.fiber_dim S.nonzero ne dim)

/-- Theorem 8.3 conditional on the local algebra and the existence of the indicated
surface principalizations. Both generating pairs and Koszul exactness are derived. -/
theorem local_genus_of_principalizations [IsAlgClosed K]
    {p : ℕ} [CharP K p] (hp : p.Prime) (large : 7 ≤ p) (hc : 1 ≤ c)
    (D : Derivation K R R) {z : R}
    (res : ∀ w : R, ∃ a : K, w - algebraMap K R a ∈ maximalIdeal R)
    (ht : z ∈ maximalIdeal R) (hit : D z = 1)
    (dim : ringKrullDim R = 2) (emb : (maximalIdeal R).spanFinrank = c + 2)
    (ci : CompleteIntersection K R c)
    (resolve : SurfacePrincipalizations K R c (2 * (p / 6)) g)
    (regular : IsDomain (Hat R) ∨ PuncturedDifferentialBound K R := by exact Or.inl inferInstance) :
    HasTypeACompletion K R ∨ p / 6 ≤ g := by
  refine local_genus hp large hc D res ht hit dim emb ci ?_ ?_ regular
  · rintro rfl
    apply Binary.Geometry.ofIntegralPrincipalization (by omega)
    · exact fun S rad _ ↦ Slice.hasGeneralPair (c := 1) S rad resolve
    · intro S rad _
      obtain ⟨P, integral, _, _⟩ := resolve S rad
      exact ⟨P, integral⟩
  · exact fun _ S rad ↦ S.hasGeneralPair rad resolve

end Surfaces.Geonormal.Taylor
