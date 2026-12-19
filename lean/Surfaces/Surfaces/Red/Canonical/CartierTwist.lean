/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Surfaces.Red.Canonical.Glue
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.TensorProduct
public import TauCeti.AlgebraicGeometry.CartierDivisor.WeilComparison

/-! # Cartier twists of Weil divisor sheaves on normal schemes

Adapted by the Surfaces contributors from Tau Ceti's CartierDivisor.WeilComparison
and WeilDivisor.Scheme.TensorProduct. Hartogs extension replaces the dimension
bound. Only the second summand needs to be locally principal.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Order TensorProduct TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Surfaces.Red.Canonical.Normal

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

noncomputable section
section Comparison

open Scheme Scheme.CartierDivisor

private lemma sections_subset_toWeilDivisor (D : CartierDivisor X) (U : X.Opens) :
    D.sections U ≤ SchemeWeilDivisor.sections D.toWeilDivisor U := by
  intro s hs
  apply SchemeWeilDivisor.mem_sections.mpr
  intro y hy
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  by_cases hq : rationalFunctionsEquiv U s = 0
  · exact Or.inl hq
  right
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt (y : X)
  obtain ⟨V, hyV, hV⟩ := isLocalEquationAt_iff.mp hf
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  let W : X.Opens := U ⊓ V
  have : Nonempty W := ⟨⟨y, hy, hyV⟩⟩
  let t := (rationalFunctions X).presheaf.map
    (homOfLE inf_le_left : W ⟶ U).op s
  have ht : t ∈ D.sections W := sections_map (homOfLE inf_le_left) hs
  obtain ⟨a, ha⟩ := (mem_sections_iff_of_rationalUnitClass_eq
    (W := W) inf_le_right hV).mp ht
  have hqW : rationalFunctionsEquiv W t = rationalFunctionsEquiv U s :=
    rationalFunctionsEquiv_map (homOfLE inf_le_left) s
  rw [hqW] at ha
  have hreg : 0 ≤ X.ord ((f : X.functionField) * rationalFunctionsEquiv U s) y := by
    rw [← ha]
    exact ord_germToFunctionField_nonneg a ⟨hy, hyV⟩
  have hcoeff := coeff_toWeilDivisor_eq_ord D y hyV f hV
  rw [X.ord_mul (Units.ne_zero f) hq, ← hcoeff] at hreg
  omega

/-- On a normal scheme, a section satisfying the Weil condition of `D` over `U` lies in the Cartier
divisor sheaf of `D`. -/
private lemma toWeilDivisor_sections_subset
    (D : CartierDivisor X) (U : X.Opens) :
    SchemeWeilDivisor.sections D.toWeilDivisor U ≤ D.sections U := by
  intro s hs
  apply mem_sections_iff_exists.mpr
  intro x hx
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
  obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp hf
  let W : X.Opens := U ⊓ V
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty W := ⟨⟨x, hx, hxV⟩⟩
  have hord : ∀ y : CodimensionOnePoint X, (y : X) ∈ W →
      0 ≤ X.ord ((f : X.functionField) * rationalFunctionsEquiv U s) y := by
    intro y hyW
    have hyU : (y : X) ∈ U := hyW.1
    have hyV : (y : X) ∈ V := hyW.2
    have : Nonempty V := ⟨⟨y, hyV⟩⟩
    by_cases hq : rationalFunctionsEquiv U s = 0
    · simp [hq]
    have hbound := (SchemeWeilDivisor.mem_sections.mp hs y hyU).resolve_left hq
    have hcoeff := coeff_toWeilDivisor_eq_ord D y hyV f hV
    rw [hcoeff] at hbound
    rw [X.ord_mul (Units.ne_zero f) hq]
    omega
  obtain ⟨a, ha⟩ := exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
    (U := W) (fun _ _ ↦ inferInstance) hord
  have hxW : x ∈ W := ⟨hx, hxV⟩
  refine ⟨f, hf, ⟨X.presheaf.germ W x hxW a, ?_⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField hxW, ha]

/-- Cartier and Weil sections coincide on a normal scheme. -/
theorem sections_eq_toWeilDivisor
    (D : CartierDivisor X) (U : X.Opens) :
    D.sections U = SchemeWeilDivisor.sections D.toWeilDivisor U :=
  le_antisymm (sections_subset_toWeilDivisor D U) (toWeilDivisor_sections_subset D U)

/-- The line bundle of a Cartier divisor is canonically the line bundle of its Weil divisor.
The isomorphism is induced by equality of their rational-function sections. -/
def sheafIsoToWeilDivisor (D : CartierDivisor X) :
    D.sheaf ≅ SchemeWeilDivisor.sheaf D.toWeilDivisor :=
  let φ := SchemeWeilDivisor.sheafι D.toWeilDivisor
  have hφ : ∀ (U : X.Opens) (s : Γ(SchemeWeilDivisor.sheaf D.toWeilDivisor, U)),
      _root_.AlgebraicGeometry.Scheme.Modules.Hom.app φ U s ∈ D.sections U := fun U s ↦
    (sections_eq_toWeilDivisor D U).symm ▸
      SchemeWeilDivisor.sheafι_app_mem D.toWeilDivisor U s
  haveI : IsIso (D.sheafLift φ hφ) :=
    D.isIso_sheafLift φ hφ
      (SchemeWeilDivisor.sheafι_app_injective D.toWeilDivisor)
      (fun U s hs ↦ ⟨SchemeWeilDivisor.sectionMk s
        ((sections_eq_toWeilDivisor D U) ▸ hs), by
          exact SchemeWeilDivisor.sheafι_app_sectionMk s _⟩)
  (asIso (D.sheafLift φ hφ)).symm

end Comparison

section Product

open SchemeWeilDivisor

variable {E : SchemeWeilDivisor X} {V : X.Opens} [Nonempty V] {g : Additive X.functionFieldˣ}
  (hg : ∀ y : CodimensionOnePoint X, (y : X) ∈ V → WeilDivisor.coeff E y = orderAt y g)
  (D : SchemeWeilDivisor X)

include hg

/-- Dividing by a local equation retracts multiplication of sections. -/
theorem sectionsMulRetraction_sectionsMul
    (a : Γ(sheaf D, V)) (b : Γ(sheaf E, V)) :
    sectionsMulRetraction hg D (sectionsMul D E V a b) = a ⊗ₜ b := by
  obtain ⟨r, hr⟩ : ∃ r : Γ(X, V), Scheme.Modules.Hom.app (Scheme.toRationalFunctions X) V r =
      Scheme.rationalFunctionsMulBilin X V (Scheme.Modules.Hom.app (sheafι E) V b)
        ((Scheme.rationalFunctionsEquiv V).symm
          ((Additive.toMul g : X.functionFieldˣ) : X.functionField)) := by
    suffices h : Scheme.rationalFunctionsMulBilin X V (Scheme.Modules.Hom.app (sheafι E) V b)
        ((Scheme.rationalFunctionsEquiv V).symm g.toMul.val) ∈
          SchemeWeilDivisor.sections 0 V by
      obtain ⟨r, hr⟩ := Scheme.exists_germToFunctionField_eq_of_ord_nonneg_of_isIntegrallyClosed
        (U := V) (f := Scheme.rationalFunctionsEquiv V
          (Scheme.rationalFunctionsMulBilin X V (Scheme.Modules.Hom.app (sheafι E) V b)
            ((Scheme.rationalFunctionsEquiv V).symm g.toMul.val))) (fun _ _ ↦ inferInstance)
        (fun y hy ↦ by
          rcases SchemeWeilDivisor.mem_sections.mp h y hy with hz | hn
          · rw [hz]; simp
          simpa using hn)
      exact ⟨r, (Scheme.rationalFunctionsEquiv V).injective
        ((Scheme.rationalFunctionsEquiv_toRationalFunctions_app V r).trans hr)⟩
    simpa only [add_neg_cancel] using
      rationalFunctionsMulBilin_mem_sections (sheafι_app_mem E V b)
        (localEquation_mem_sections_neg hg)
  have h1 : sectionMk _ (mul_localEquation_mem_sections hg D (sectionsMul D E V a b)) = r • a := by
    refine sheafι_app_injective D V ?_
    rw [sheafι_app_sectionMk, Scheme.Modules.Hom.app_smul,
      ← Scheme.rationalFunctionsMulBilin_toRationalFunctions_app, hr, sheafι_app_sectionsMul]
    refine (Scheme.rationalFunctionsEquiv V).injective ?_
    simp
    ring
  have h2 : r • sectionMk _ (inv_localEquation_mem_sections hg) = b := by
    refine sheafι_app_injective E V ?_
    rw [Scheme.Modules.Hom.app_smul,
      ← Scheme.rationalFunctionsMulBilin_toRationalFunctions_app, hr, sheafι_app_sectionMk]
    exact (Scheme.rationalFunctionsEquiv V).injective (by simp)
  rw [sectionsMulRetraction_apply, h1, TensorProduct.smul_tmul, h2]

/-- **Local injectivity of multiplication.** Where `E` has a local equation, multiplication is
injective on the sectionwise tensor product over `V`, because dividing by that equation retracts
it. -/
theorem sectionsMulLift_injective :
    Function.Injective (sectionsMulLift D E V) := by
  have key : Function.LeftInverse (sectionsMulRetraction hg D) (sectionsMulLift D E V) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      rw [sectionsMulLift_tmul]
      exact sectionsMulRetraction_sectionsMul hg D a b
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  exact key.injective

end Product

open SchemeWeilDivisor

variable (D E : SchemeWeilDivisor X) (principal : IsLocallyPrincipal E)

include principal

omit [IsNormalScheme X] in
lemma exists_localEquation_le (U : X.Opens) {x : X} (hx : x ∈ U) :
    ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ ∃ g : Additive X.functionFieldˣ,
      ∀ y : CodimensionOnePoint X, (y : X) ∈ V → WeilDivisor.coeff E y = orderAt y g := by
  obtain ⟨W, hxW, g, hg⟩ :=
    isLocallyPrincipal_iff.mp principal x
  exact ⟨U ⊓ W, inf_le_left, ⟨hx, hxW⟩, g, fun y hy ↦ hg y hy.2⟩

/-- **Multiplication is locally surjective.** Every point has a neighbourhood on which
`E` has a local equation (`exists_localEquation_le`), and over such a neighbourhood every section of
`𝒪_X(D + E)` is a product of sections of `𝒪_X(D)` and `𝒪_X(E)` (`exists_sectionsMul_eq`). -/
theorem isLocallySurjective_tensorPresheafHom :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (tensorPresheafHom D E)) where
  imageSieve_mem {U} s x hx := by
    obtain ⟨V, hVU, hxV, g, hg⟩ := exists_localEquation_le E principal U hx
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    obtain ⟨a, b, hab⟩ := exists_sectionsMul_eq hg D
      ((sheaf (D + E)).presheaf.map (homOfLE hVU).op s)
    -- Forgetting the module structures leaves the action on sections untouched, so the section
    -- to exhibit over `V` is the elementary tensor `a ⊗ₜ b`.
    refine ⟨V, homOfLE hVU, ⟨a ⊗ₜ b, ?_⟩, hxV⟩
    rw [← sectionsMulLift_tmul, ← tensorPresheafHom_app] at hab
    exact hab

/-- **Multiplication is locally injective.** Every point has a neighbourhood on which
`E` has a local equation (`exists_localEquation_le`), and over such a neighbourhood multiplication
is injective on the sectionwise tensor product (`sectionsMulLift_injective`). -/
theorem isLocallyInjective_tensorPresheafHom :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (tensorPresheafHom D E)) where
  equalizerSieve_mem {U} z z' h x hx := by
    obtain ⟨V, hVU, hxV, g, hg⟩ := exists_localEquation_le E principal U.unop hx
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    -- Forgetting the module structures leaves the action on sections untouched, so the two
    -- restricted sections are compared by `sectionsMulLift` over `V`, where it is injective.
    refine ⟨V, homOfLE hVU, sectionsMulLift_injective hg D ?_, hxV⟩
    rw [← tensorPresheafHom_app]
    exact (PresheafOfModules.naturality_apply (tensorPresheafHom D E) (homOfLE hVU).op z).trans
      ((congrArg ((sheaf (D + E)).val.map (homOfLE hVU).op) h).trans
        (PresheafOfModules.naturality_apply (tensorPresheafHom D E) (homOfLE hVU).op z').symm)

/-- Multiplication becomes an isomorphism after sheafification: it is locally bijective. -/
theorem isIso_sheafification_map_tensorPresheafHom :
    IsIso ((PresheafOfModules.sheafification (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).map (tensorPresheafHom D E)) := by
  have := isLocallySurjective_tensorPresheafHom D E principal
  have := isLocallyInjective_tensorPresheafHom D E principal
  -- `IsIso` after sheafification is the inverse image of the isomorphisms under sheafification,
  -- which Mathlib identifies with local bijectivity of the underlying morphism of presheaves.
  change ((MorphismProperty.isomorphisms _).inverseImage
    (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)))
      (tensorPresheafHom D E)
  rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
  exact (Opens.grothendieckTopology X).W_of_isLocallyBijective _

/-- **The sheaf of a sum of Weil divisors is the tensor product of their sheaves.** When E
is locally principal, multiplication inside `𝒦_X`
identifies `𝒪_X(D) ⊗ 𝒪_X(E)` with `𝒪_X(D + E)`. -/
def tensorProductSheafIso :
    TauCeti.SheafOfModules.tensorProduct X.sheaf (sheaf D) (sheaf E) ≅ sheaf (D + E) :=
  -- The instance argument of `asIso` is supplied by hand: the tensor product is presented here
  -- through `SheafOfModules.tensorProduct`, so instance search does not see the sheafified
  -- multiplication morphism in the shape of `isIso_sheafification_map_tensorPresheafHom`.
  TauCeti.SheafOfModules.tensorProductIso X.sheaf (sheaf D) (sheaf E) ≪≫
    @asIso _ _ _ _ _ (isIso_sheafification_map_tensorPresheafHom D E principal) ≪≫
    TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf (sheaf (D + E))

end

end Surfaces.Red.Canonical.Normal
