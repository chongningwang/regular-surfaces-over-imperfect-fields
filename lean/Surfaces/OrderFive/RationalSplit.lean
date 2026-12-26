/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Surfaces.Eff.QuotientTrace
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
import Red61.AlgebraicGeometry.Atlas

/-! # Extending a rational projection regular on all stalks -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory
open Red61 Surfaces.Eff.FiniteDuality

namespace Surfaces.Eff.QuotientTrace

noncomputable section

variable {X Y : Scheme} [IsIntegral X] [IsIntegral Y] {f : Y ⟶ X}

structure Projection (f : Y ⟶ X) where
  generic : f (genericPoint Y) = genericPoint X
  eval : Y.functionField →+ X.functionField
  one : eval 1 = 1
  scalar : ∀ a b, eval (genericFieldMap f generic a * b) = a * eval b
  regular : ∀ (x : Y) (a : Y.presheaf.stalk x),
    eval (algebraMap (Y.presheaf.stalk x) Y.functionField a) ∈
      (algebraMap (X.presheaf.stalk (f x)) X.functionField).range

namespace Projection

variable (P : Projection f) [Surjective f]

private theorem extOpen {U : X.Opens} (a b : Γ(X, U))
    (h : ∀ [Nonempty U], X.germToFunctionField U a = X.germToFunctionField U b) : a = b := by
  rcases U.carrier.eq_empty_or_nonempty with e | e
  · have : Subsingleton Γ(X, U) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty (SetLike.ext' e))
    exact Subsingleton.elim _ _
  have : Nonempty U := e.to_subtype
  exact X.germToFunctionField_injective U h

omit [IsIntegral Y] in
private theorem pre (f : Y ⟶ X) [Surjective f] (U : X.Opens) [Nonempty U] :
    Nonempty (f ⁻¹ᵁ U) := by
  obtain ⟨x,hx⟩ := f.surjective (genericPoint X)
  exact ⟨⟨x, show f x ∈ U by rw [hx]; exact Scheme.genericPoint_mem U⟩⟩

attribute [local instance] pre

private theorem existsSection (U : X.Opens) (s : Γ(Y, f ⁻¹ᵁ U)) :
    ∃ a : Γ(X, U), ∀ [Nonempty U],
      X.germToFunctionField U a = P.eval (Y.germToFunctionField _ s) := by
  by_cases h : Nonempty U
  · obtain ⟨a,ha⟩ := Scheme.exists_germToFunctionField_eq_of_forall_mem_range
      (U := U) (f := P.eval (Y.germToFunctionField (f ⁻¹ᵁ U) s)) (by
        intro y hy
        obtain ⟨x,rfl⟩ := f.surjective y
        rw [← Y.algebraMap_germ_eq_germToFunctionField (show x ∈ f ⁻¹ᵁ U from hy) s]
        exact P.regular x _)
    exact ⟨a, fun [_] ↦ ha⟩
  exact ⟨0, by intro e; exact (h e).elim⟩

def sectionMap (U : X.Opens) (s : Γ(Y, f ⁻¹ᵁ U)) : Γ(X, U) :=
  (P.existsSection U s).choose

theorem spec (U : X.Opens) [Nonempty U] (s : Γ(Y, f ⁻¹ᵁ U)) :
    X.germToFunctionField U (P.sectionMap U s) = P.eval (Y.germToFunctionField _ s) :=
  (P.existsSection U s).choose_spec

omit [IsIntegral X] in
private theorem transport {x y : X} (e : x = y) (U : X.Opens) (h : x ∈ U) (h' : y ∈ U) :
    X.presheaf.germ U x h ≫ eqToHom (congrArg X.presheaf.stalk e) =
      X.presheaf.germ U y h' := by subst y; simp

theorem pull (U : X.Opens) [Nonempty U] (a : Γ(X,U)) :
    genericFieldMap f P.generic (X.germToFunctionField U a) =
      Y.germToFunctionField (f ⁻¹ᵁ U) (f.app U a) := by
  have h : f (genericPoint Y) ∈ U := by rw [P.generic]; exact Scheme.genericPoint_mem U
  have t := transport P.generic.symm U (Scheme.genericPoint_mem U) h
  have w := congrArg (fun g : Γ(X,U) ⟶ X.presheaf.stalk (f (genericPoint Y)) ↦
    f.stalkMap (genericPoint Y) (g a)) t
  exact w.trans (f.germ_stalkMap_apply U _ h a)

private theorem add (U : X.Opens) (s t : Γ(Y, f ⁻¹ᵁ U)) :
    P.sectionMap U (s+t) = P.sectionMap U s + P.sectionMap U t := by
  apply extOpen
  intro h
  simp only [P.spec, map_add]

private theorem mul (U : X.Opens) (r : Γ(X,U)) (s : Γ(Y, f ⁻¹ᵁ U)) :
    P.sectionMap U (f.app U r * s) = r * P.sectionMap U s := by
  apply extOpen
  intro h
  simp only [P.spec, map_mul, ← P.pull, P.scalar]

private theorem res {U V : X.Opens} (i : V ⟶ U) (s : Γ(Y, f ⁻¹ᵁ U)) :
    P.sectionMap V (Y.presheaf.map (homOfLE (f.preimage_mono i.le)).op s) =
      X.presheaf.map i.op (P.sectionMap U s) := by
  apply extOpen
  intro h
  have : Nonempty U := ⟨⟨genericPoint X, i.le (Scheme.genericPoint_mem V)⟩⟩
  rw [P.spec]
  exact (congrArg P.eval (Y.presheaf.germ_res_apply (homOfLE (f.preimage_mono i.le))
    _ (Scheme.genericPoint_mem (f ⁻¹ᵁ V)) s)).trans ((P.spec U s).symm.trans
      (X.presheaf.germ_res_apply i _ (Scheme.genericPoint_mem V) _).symm)

def underlying : (algebraSheaf f).presheaf ⟶ (𝟙_ X.Modules).presheaf where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (P.sectionMap U.unop) (P.add U.unop))
  naturality _ _ i := by ext s; exact P.res i.unop s

def split : Split f where
  map := ⟨PresheafOfModules.homMk P.underlying fun U r s ↦ P.mul U.unop r s⟩
  one U := by
    change P.sectionMap U 1 = 1
    apply extOpen
    intro h
    simp only [P.spec, map_one, P.one]

end Projection
end
end Surfaces.Eff.QuotientTrace
