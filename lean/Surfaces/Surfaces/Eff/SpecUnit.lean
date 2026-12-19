/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FrameWeight

/-! # Units on affine schemes
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

noncomputable section

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Evaluation of a unit on an affine scheme in its coordinate ring. -/
@[expose] def specUnit (A : Type u) [CommRing A] :
    Γ(Spec (.of A), ⊤)ˣ ≃* Aˣ :=
  Units.mapEquiv (MulEquiv.ofBijective (Scheme.ΓSpecIso (.of A)).hom.hom.toMonoidHom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom))

theorem specUnit_apply (u : Γ(Spec (.of A), ⊤)ˣ) :
    (specUnit A u).val = (Scheme.ΓSpecIso (.of A)).hom.hom u := rfl

theorem specUnit_map (f : A →+* B) (u : Γ(Spec (.of A), ⊤)ˣ) :
    (specUnit B (unitMap (Spec.map (CommRingCat.ofHom f)) u)).val = f (specUnit A u) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) u.val

theorem specUnit_naturality (f : A →+* B) (u : Γ(Spec (.of A), ⊤)ˣ) :
    specUnit B (unitMap (Spec.map (CommRingCat.ofHom f)) u) =
      Units.map f.toMonoidHom (specUnit A u) :=
  Units.ext (specUnit_map f u)

end

end Surfaces.Eff
