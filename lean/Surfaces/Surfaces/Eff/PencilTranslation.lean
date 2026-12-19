/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExtendTranslation
public import Surfaces.Eff.GraphResolution
public import Surfaces.Eff.JacobianAction
public import Surfaces.Eff.EllipticChange

/-! # The second fibration gives the diagonal quotient

For the applications, canonical torsion gives minimality after passage
to the generic point of the acting group. The generic-curve action,
extension, Stein argument and torsor presentation are all proved here.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {E : CommGrp (Over (Spec (.of k)))} {a : X.asOver (Spec (.of k)) ⟶ E.X}
  {ω : InvertibleSheaf X} {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Additional classical inputs in the extension argument. -/
structure TranslationInputs (p : ℕ) : Prop where
  blowup : ∀ (F : Type u) [Field F] [CharP F p], FirstBlowup F
  jacobian : ∀ (F : Type u) [Field F] [CharP F p], GenusOneActions F

theorem TranslationInputs.minimal (t : TranslationInputs.{u} p) (th : SurfaceInputs.{u} p)
    (F : Type u) [Field F] [Algebra k F] : MinimalMaps F := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap k F).injective p
  intro Y V _ _ h ω can num i _ _ _ σ over
  exact minimal_maps (th.resolution F) (t.blowup F) h ω can num i σ over

theorem pencil_translation (t : TranslationInputs.{u} p) (th : SurfaceInputs.{u} p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) {m : ℕ} (pos : 0 < m)
    (tor : mk ω ^ m = 1) (ell : EllipticBase k E) [GeometricallyIntegral E.X.hom]
    {r : TransversePencil k a.left} (fib : EllipticPencil r) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Translation a (multiply E n)) := by
  let _ := r.fiberOver
  have := fib.curve
  let C := r.fiber.asOver (Spec r.field)
  let Z := (Over.map r.scalars).obj C
  let i : Z ⟶ X.asOver (Spec (.of k)) := Over.homMk r.incl (by
    change r.incl ≫ (X.asOver (Spec (.of k))).left ↘ Spec (.of k) =
      (r.fiber ↘ Spec r.field) ≫ r.scalars
    rw [← r.base, ← Category.assoc, TransversePencil.incl, r.g.fiber_fac, Category.assoc]
    rfl)
  have e := ell.change r.scalars
  have nc : ¬ (Set.range (i ≫ a).left).Subsingleton := fib.horizontal
  have : CharP (↥r.field) p :=
    charP_of_injective_ringHom (Spec.preimage r.scalars).hom.injective p
  obtain ⟨n, npos, ⟨d⟩⟩ := jacobian_action (t.jacobian r.field) e r.constants fib.genus fib.smooth
    ((ForgetAction.points r.scalars E C).symm (i ≫ a))
    (nonconstant_extension r.scalars E _ nc)
  obtain ⟨w⟩ := ForgetAction.translation r.scalars E a d i
    ((ForgetAction.points r.scalars E C).apply_symm_apply _).symm
  have : IsIntegral (X.asOver (Spec (.of k))).left := h.integral
  have : IsIntegral Z.left := (generic_fiber_integral r.g).1
  have : IsDominant i.left := (generic_fiber_integral r.g).2
  have : IsPreimmersion i.left := inferInstanceAs (IsPreimmersion r.incl)
  have := flat_generic r.B
  have : Flat i.left := inferInstanceAs
    (Flat (Limits.pullback.fst r.g (r.B.fromSpecResidueField (genericPoint r.B))))
  let _ : E.X.left.Over (Spec (.of k)) := ⟨E.X.hom⟩
  obtain ⟨_, sm, -⟩ := ell
  have : IsProper E.X.hom := inferInstanceAs (IsProper (E.X.left ↘ Spec (.of k)))
  exact ⟨n, npos, Family.extend_translation (E := E.X) (a := a) h can pos tor i
    (t.minimal (k := k) th) (fun F _ _ ↦ th.change k F) w⟩

theorem pencil_fibration (t : TranslationInputs.{u} p) (th : SurfaceInputs.{u} p)
    (torsors : GenusOneTorsors k) (h : RegularSurface k X) (can : IsCanonical k X ω)
    {m : ℕ} (pos : 0 < m) (tor : mk ω ^ m = 1) (A : Albanese k X E.X.hom a.left)
    (ell : EllipticBase k E) [GeometricallyIntegral E.X.hom] (mul : MultiplicationIsogeny E)
    {r : TransversePencil k a.left} (fib : EllipticPencil r) :
    IsContraction a.left ∧ AlbaneseQuotient k E.X.hom a.left := by
  obtain ⟨n, npos, ⟨d⟩⟩ := pencil_translation t th h can pos tor ell fib
  exact translation_fibration (th.geometry k).stein torsors h A ell mul npos d

end Surfaces.Eff
