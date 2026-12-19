/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PowerReverse

/-! # Generation by the Albanese image over a purely inseparable extension

A morphism from an Albanese variety to a para-abelian variety which is
constant on the Albanese image is constant. The same assertion after
a finite purely inseparable extension follows by reversing Frobenius.
In particular, if a para-abelian variety covers this image then the
Albanese morphism is surjective.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme.Modules

/-- The classical quotient by the image of a morphism of abelian varieties.
After translating origins, the image is an abelian subvariety. A proper
image is killed by a nonconstant quotient. -/
@[expose] def AbelianImageQuotients (k : Type u) [Field k] : Prop :=
  ∀ {C P : Scheme.{u}} {γ : C ⟶ Spec (.of k)} {π : P ⟶ Spec (.of k)},
    ParaAbelian k γ → ParaAbelian k π → ∀ b : C ⟶ P, b ≫ π = γ →
    ¬ Surjective b →
    ∃ (Q : Scheme.{u}) (ρ : Q ⟶ Spec (.of k)) (q : P ⟶ Q),
      ParaAbelian k ρ ∧ q ≫ ρ = π ∧ ¬ (Set.range q).Subsingleton ∧
      (Set.range (b ≫ q)).Subsingleton

variable {k F : Type u} [Field k] [Field F] {X P Q : Scheme.{u}}
  [X.Over (Spec (.of k))] {π : P ⟶ Spec (.of k)} {ρ : Q ⟶ Spec (.of F)} {a : X ⟶ P}

theorem Albanese.constant_after (A : Albanese k X π a) [Nonempty X]
    (hc : Function.Bijective (baseRingToGlobalSections k X)) (pa : ParaAbelian F ρ)
    (v : Spec (.of k) ⟶ Spec (.of F)) {q : P ⟶ Q} (base : q ≫ ρ = π ≫ v)
    (sub : (Set.range (a ≫ q)).Subsingleton) : (Set.range q).Subsingleton := by
  let x := Classical.arbitrary X
  obtain ⟨U, aff, mem, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (a ≫ q) x ∈ (⊤ : Q.Opens) from trivial)
  obtain ⟨s, eq⟩ := factor_affine hc (a ≫ q) aff fun t ↦
    (sub (Set.mem_range_self t) (Set.mem_range_self x)).symm ▸ mem
  have := structure_epi (X ↘ Spec (.of k))
  have e : s ≫ ρ = v := by
    rw [← cancel_epi (X ↘ Spec (.of k)), ← Category.assoc, eq, Category.assoc, base,
      ← Category.assoc, A.overBase]
  have g : π ≫ s = q :=
    A.semilinear_ext pa v (by rw [Category.assoc, e]) base
      (by rw [← Category.assoc, A.overBase, eq])
  rw [← g]
  rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
  exact congrArg s (Subsingleton.elim (π y) (π z))

variable {p : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra k F] [IsPurelyInseparable k F] [FiniteDimensional k F]
  {B C : Scheme.{u}} {b : C ⟶ B} {β : B ⟶ Spec (.of F)} {f : B ⟶ P}

include p in
theorem Albanese.covers (A : Albanese k X π a) [Nonempty X]
    (hc : Function.Bijective (baseRingToGlobalSections k X))
    (quot : AbelianImageQuotients F) (sq : IsPullback f β π (Spec.algebraMap k F))
    {γ : C ⟶ Spec (.of F)} (pa : ParaAbelian F γ)
    (base : b ≫ β = γ) (eq : Set.range (b ≫ f) = Set.range a) : Surjective a := by
  have := charP_of_injective_ringHom (algebraMap k F).injective p
  obtain ⟨u, n, uv, vu⟩ := reverse_field (k := k) (F := F) (p := p)
  obtain ⟨r, rg, rf, fr⟩ := reverse_square sq u uv vu
  by_cases sur : Surjective b
  · refine ⟨fun y ↦ ?_⟩
    change y ∈ Set.range a
    rw [← eq]
    obtain ⟨z, hz⟩ := b.surjective (r y)
    exact ⟨z, (congrArg f hz).trans (rf y)⟩
  obtain ⟨Q, τ, q, target, over, nc, sub⟩ := quot pa (A.target.baseChange sq) b base sur
  have sub' : (Set.range (a ≫ (r ≫ q))).Subsingleton := by
    have inside (x : X) : (a ≫ (r ≫ q)) x ∈ Set.range (b ≫ q) := by
      obtain ⟨z, hz⟩ : a x ∈ Set.range (b ≫ f) := by rw [eq]; exact Set.mem_range_self x
      refine ⟨z, ?_⟩
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hz,
        Scheme.Hom.comp_apply, fr]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact sub (inside x) (inside y)
  have subq := A.constant_after hc target u (q := r ≫ q) (by rw [Category.assoc, over, rg]) sub'
  apply False.elim
  apply nc
  rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
  exact subq ⟨f y, congrArg q (fr y)⟩ ⟨f z, congrArg q (fr z)⟩

end Surfaces.Eff
