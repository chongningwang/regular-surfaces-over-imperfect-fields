import Surfaces.Eff.AffineRigidity
import Surfaces.Eff.ProjAmple
import SurfaceLib.Abelian.Rigidity
import SurfaceLib.Projective.AtlasModel

/-! # The geometric comparison for the order-five example -/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

noncomputable section

open SurfaceLib.Abelian SurfaceLib.Projective

/-- The affine plane case of the affine space theorem. -/
theorem legacy_rigidity : ClassicalRationalRigidity where
  constant k _ _ π pa _ _ _ g w := ParaAbelian.affine_space (k := k) (π := π) pa g w

variable {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]

theorem legacy_projective (prop : IsProper (X ↘ Spec (.of k)))
    (proj : IsProjectiveOver k (X ↘ Spec (.of k))) :
    ∃ L : LineBundleClass X, L.IsAmple := by
  obtain ⟨A, _, _, 𝒜, gr, e, -⟩ := proj
  have := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  exact ample_of_proj 𝒜 e

theorem legacy_albanese
    (a : IsAlbaneseMorphism (X ↘ Spec (.of k)) (𝟙 _) (X ↘ Spec (.of k))) :
    TrivialAlbanese k X :=
  ⟨a.target, a.overBase, a.universal⟩

end

end Surfaces.Eff
