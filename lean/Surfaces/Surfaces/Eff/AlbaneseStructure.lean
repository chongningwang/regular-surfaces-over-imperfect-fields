/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CaseBStructure
public import Surfaces.Eff.NormalAlbanese
public import Surfaces.Eff.Main

/-! # The Albanese structure theorem of eff

Combine the two constructions of a transverse pencil with the same
scheme-theoretic quotient theorem. All statements apply to the given
unpointed Albanese morphism over a separably closed ground field.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] [IsSepClosed k] {X P : Scheme.{u}} [X.Over (Spec (.of k))]
  {π : P ⟶ Spec (.of k)} {a : X ⟶ P} {ω : InvertibleSheaf X}
  {p : ℕ} [Fact p.Prime] [CharP k p]

/-- In the geometrically normal case with nontrivial Albanese, either
the morphism is an isomorphism or a transverse fibration exists with
smooth genus-one generic fiber. -/
theorem caseA_second_fibration (th : MainInputs.{u} p)
    (irr : IrregularClassification (AlgebraicClosure k))
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (n : GeomNormal k X) (A : Albanese k X π a) (nt : ¬ TrivialAlbanese k X) :
    IsIso a ∨ (topologicalKrullDim P = 1 ∧ ∃ r : TransversePencil k a, EllipticPencil r) := by
  obtain ⟨S, o, y, sq, ab | ell⟩ := irregular_resolution th.normal (th.ruling k) irr h can num n nt
  · exact Or.inl (A.iso_of_geometric h sq ab)
  obtain ⟨dim, ⟨r⟩⟩ := bielliptic_pencil (p := p) (th.geometry k).stein h A nt sq ell
  exact Or.inr ⟨dim, r, r.elliptic h can num A.target A.overBase⟩

theorem caseA_structure (th : MainInputs.{u} p) (ab : AlbaneseInputs.{u} p)
    (irr : IrregularClassification (AlgebraicClosure k))
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (n : GeomNormal k X) (A : Albanese k X π a) (nt : ¬ TrivialAlbanese k X) :
    AlbaneseStructure k π a := by
  rcases caseA_second_fibration th irr h can num n A nt with iso | ⟨dim, r, fib⟩
  · exact .of_iso h iso
  have tor := caseA th.normal (th.ruling k) (th.euler k) (th.classification k) h can num n
  exact .of_quotient dim (pencil_quotient ab th.toSurfaceInputs h can (by decide : 0 < 12)
    tor A dim fib)

/-- Eff, Theorem `thm:albanese-structure-intro`. -/
theorem albanese_structure (th : MainInputs.{u} p) (ab : AlbaneseInputs.{u} p)
    (irr : IrregularClassification (AlgebraicClosure k))
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (A : Albanese k X π a) : AlbaneseStructure k π a := by
  by_cases t : TrivialAlbanese k X
  · exact A.structure_of_trivial h t
  by_cases n : GeomNormal k X
  · exact caseA_structure th ab irr h can num n A t
  exact (caseB_structure th.toSurfaceInputs ab h can num n A t).2

end Surfaces.Eff
