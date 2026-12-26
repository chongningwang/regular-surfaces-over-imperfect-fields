/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BinarySymbol
public import Surfaces.Eff.FrameScalar
public import Surfaces.Eff.ModelSurface

/-! # Evaluating the hypersurface adjunction line on a test scheme

A symbol frame is a unit times the normalized symbol. A choice of frame of the
abstract line identifies these two frame torsors. Equivariance is a separate
condition and can be tested on the normalized symbol alone.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff.Binary

universe u
open SpecPoint LineFrame Hypersurface

attribute [local instance] SpecPoint.algebra

variable {k : Type u} [Field k] {D : Binary k} {H T : Over (Spec (.of k))} [GrpObj H]
  {K : InvertibleSheaf D.obj.left} {d : PointAction H D.obj}
  (x : T ⟶ SpecOver k (D.Chart 0))

/-- Specialization of the hypersurface coordinate ring at a chart point. -/
def specialize : D.coordinateRing Γ(T.left, ⊤) →+* Γ(T.left, ⊤) :=
  Ideal.Quotient.lift _ (MvPolynomial.eval ![coords x (D.y 0), coords x (D.x 0)])
    (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, D.relation_point (coords x), zero_mul])

/-- Evaluate the coefficient of an adjunction section in the volume frame. -/
def fiberValue (l : D.AdjunctionLine Γ(T.left, ⊤)) : Γ(T.left, ⊤) :=
  specialize x (l (Hypersurface.generator (D.relationPoly Γ(T.left, ⊤))))

@[simp] theorem fiberValue_symbol : fiberValue x (D.symbol _) = 1 := by
  rw [fiberValue, symbol_generator, map_one]

theorem fiberValue_smul (r : Γ(T.left, ⊤)) (l : D.AdjunctionLine Γ(T.left, ⊤)) :
    fiberValue x (Ideal.Quotient.mk (ideal (D.relationPoly Γ(T.left, ⊤)))
      (MvPolynomial.C r) • l) = r * fiberValue x l := by
  rw [fiberValue, LinearMap.smul_apply, smul_eq_mul, map_mul, fiberValue]
  congr 1
  simp [specialize]

/-- A frame determines the unique scaling-equivariant identification on generators. -/
def identify (c : LineFrame K (x ≫ D.incl 0).left) :
    Γ(T.left, ⊤)ˣ ≃ LineFrame K (x ≫ D.incl 0).left :=
  Equiv.ofBijective (fun u ↦ scale u c)
    ⟨fun _ _ h ↦ scale_inj h, fun b ↦ (exists_scale c b).exists⟩

theorem identify_mul (c : LineFrame K (x ≫ D.incl 0).left) (u v : Γ(T.left, ⊤)ˣ) :
    identify x c (u * v) = scale u (identify x c v) := scale_mul u v c

/-- The frame identification commutes with restriction to another test scheme. -/
theorem identify_res {U : Over (Spec (.of k))} (t : U ⟶ T)
    (c : LineFrame K (x ≫ D.incl 0).left) (u : Γ(T.left, ⊤)ˣ) :
    let h : t.left ≫ (x ≫ D.incl 0).left = ((t ≫ x) ≫ D.incl 0).left :=
      congrArg Over.Hom.left (Category.assoc t x (D.incl 0)).symm
    (identify x c u).res t.left h = identify (t ≫ x) (c.res t.left h) (unitMap t.left u) := by
  intro h
  exact res_scale u c t.left h

variable (ρ : FrameAction d K) (s : T ⟶ H)
  (e : d.act s (x ≫ D.incl 0) = x ≫ D.incl 0)

/-- Equivariance on the fiber. The multiplier is computed by evaluating the
transformed section, without specifying its value in advance. -/
def Intertwines (l : D.AdjunctionLine Γ(T.left, ⊤)) : Prop :=
  ∃ (c : LineFrame K (x ≫ D.incl 0).left) (v : Γ(T.left, ⊤)ˣ),
    v.val = fiberValue x l ∧ ∀ u, ρ.pull s _ e (identify x c u) = identify x c (v * u)

/-- Testing one generator suffices, and the test is independent of the chosen frame. -/
theorem intertwines_iff (l : D.AdjunctionLine Γ(T.left, ⊤))
    (v : Γ(T.left, ⊤)ˣ) (hv : v.val = fiberValue x l)
    (b : LineFrame K (x ≫ D.incl 0).left) :
    Intertwines x ρ s e l ↔ ρ.pull s _ e b = scale v b := by
  constructor
  · rintro ⟨c, w, hw, h⟩
    have eq : w = v := Units.ext (hw.trans hv.symm)
    obtain ⟨u, rfl⟩ := (identify x c).surjective b
    rw [h, eq, identify_mul]
  · intro h
    refine ⟨b, v, hv, fun u ↦ ?_⟩
    change ρ.pull s _ e (scale u b) = scale (v * u) b
    rw [ρ.scale, h, ← scale_mul, mul_comm]

end Surfaces.Eff.Binary
