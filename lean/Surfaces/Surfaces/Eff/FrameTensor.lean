/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LineFrame

/-! # Tensor products of frames and their scalars
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Scheme Scheme.Modules Opposite MonoidalCategory

noncomputable section

variable {X Y Z T : Scheme.{u}} {L M : InvertibleSheaf X}
  {q : Y ⟶ X} {t : T ⟶ X} {z : Z ⟶ X}

namespace LineFrame

open CategoryTheory.Functor.OplaxMonoidal

/-- Splitting the source and the target of a frame. -/
@[expose] def split (q : Y ⟶ X) :
    (Modules.pullback q).obj (𝟙_ X.Modules) ≅ (Modules.pullback q).obj (𝟙_ X.Modules) ⊗
      (Modules.pullback q).obj (𝟙_ X.Modules) :=
  (Modules.pullback q).mapIso (λ_ (𝟙_ X.Modules)).symm ≪≫ asIso (δ _ _ _)

@[expose] def pair (L M : InvertibleSheaf X) (q : Y ⟶ X) :
    (Modules.pullback q).obj (L.tensorProduct M).obj ≅
      (Modules.pullback q).obj L.obj ⊗ (Modules.pullback q).obj M.obj :=
  (Modules.pullback q).mapIso (L.tensorProductObjIso M) ≪≫ asIso (δ _ _ _)

def tensor (e : LineFrame L q) (f : LineFrame M q) : LineFrame (L.tensorProduct M) q :=
  iso.symm (split q ≪≫ tensorIso (iso e) (iso f) ≪≫ (pair L M q).symm)

theorem tensor_pair (e : LineFrame L q) (f : LineFrame M q) :
    (iso (tensor e f)).hom ≫ (pair L M q).hom =
      (split q).hom ≫ ((iso e).hom ⊗ₘ (iso f).hom) := by
  simp [tensor]

theorem iso_scale (u : Γ(Y, ⊤)ˣ) (e : LineFrame L q) :
    (iso (scale u e)).hom =
      globalSectionsSmul ((Modules.pullback q).obj (𝟙_ X.Modules)) (u : Γ(Y, ⊤)) ≫
        (iso e).hom := by
  unfold iso scale
  rw [frameSheafObjEquiv_GmGrpObjEquiv_smul, inv_inv]
  rfl

theorem scalar_whisker (A : Y.Modules) (e : A ≅ 𝟙_ Y.Modules) (u : Γ(Y, ⊤)) :
    A ◁ globalSectionsSmul A u = globalSectionsSmul (A ⊗ A) u := by
  rw [← cancel_mono (e.hom ▷ A ≫ (λ_ A).hom), ← Category.assoc,
    whisker_exchange, Category.assoc, leftUnitor_naturality,
    globalSectionsSmul_naturality_assoc, globalSectionsSmul_naturality]

theorem whisker_scalar (A : Y.Modules) (e : A ≅ 𝟙_ Y.Modules) (u : Γ(Y, ⊤)) :
    globalSectionsSmul A u ▷ A = globalSectionsSmul (A ⊗ A) u := by
  rw [← cancel_mono (A ◁ e.hom ≫ (ρ_ A).hom), ← Category.assoc,
    ← whisker_exchange, Category.assoc, rightUnitor_naturality,
    globalSectionsSmul_naturality_assoc, globalSectionsSmul_naturality]

theorem scalar_tensor (A : Y.Modules) (e : A ≅ 𝟙_ Y.Modules) (u v : Γ(Y, ⊤)) :
    globalSectionsSmul A u ⊗ₘ globalSectionsSmul A v =
      globalSectionsSmul (A ⊗ A) (u * v) := by
  rw [tensorHom_def, whisker_scalar A e, scalar_whisker A e, mul_comm, globalSectionsSmul_mul]

theorem tensor_scale (u v : Γ(Y, ⊤)ˣ) (e : LineFrame L q) (f : LineFrame M q) :
    tensor (scale u e) (scale v f) = scale (u * v) (tensor e f) := by
  apply iso.injective
  apply Iso.ext
  rw [← cancel_mono (pair L M q).hom, tensor_pair, iso_scale, iso_scale, iso_scale,
    ← tensorHom_comp_tensorHom, scalar_tensor _ (pullbackObjUnitIso q), Category.assoc,
    tensor_pair, Units.val_mul, globalSectionsSmul_naturality_assoc]

end LineFrame

end

end Surfaces.Eff
