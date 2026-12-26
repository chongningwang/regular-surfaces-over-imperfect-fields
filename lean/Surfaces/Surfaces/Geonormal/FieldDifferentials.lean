/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.PuncturedCotangent
public import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Differential rank over a perfect field for Theorem 8.3 -/

public section
noncomputable section
namespace Surfaces.Geonormal.Taylor

open KaehlerDifferential

universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The differentials of a separating family span, since the remaining
separable algebraic extension is formally étale. -/
theorem span_of_separating (s : Set L) [Algebra.IsSeparable (IntermediateField.adjoin K s) L] :
    Submodule.span L (Set.range fun x : s ↦ D K L x.val) = ⊤ := by
  let E := IntermediateField.adjoin K s
  let W := Submodule.span L (Set.range fun x : s ↦ D K L x.val)
  have mem (x : L) (hx : x ∈ E) : D K L x ∈ W := by
    induction hx using IntermediateField.adjoin_induction K with
    | mem a ha => exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    | algebraMap a => rw [Derivation.map_algebraMap]; exact W.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
    | inv a _ ha => rw [Derivation.leibniz_inv]; exact W.smul_mem _ ha
    | mul a b _ _ ha hb =>
      rw [Derivation.leibniz]
      exact W.add_mem (W.smul_mem _ hb) (W.smul_mem _ ha)
  have et := Algebra.FormallyEtale.of_isSeparable E L
  have bc := isBaseChange_of_formallyEtale K E L
  apply top_unique
  intro y _
  refine bc.inductionOn y (motive := fun z ↦ z ∈ W) ?_
    (fun a _ h ↦ W.smul_mem a h) (fun _ _ ↦ W.add_mem)
  intro z
  have hz : z ∈ Submodule.span E (Set.range (D K E)) := by
    rw [span_range_derivation]
    trivial
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [map_D]
    exact mem a a.prop
  | zero => rw [map_zero]; exact W.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
  | smul a _ _ ha => rw [map_smul]; exact W.smul_of_tower_mem a ha

/-- The differential rank of a finitely generated extension of a perfect field
is bounded by its transcendence degree. -/
theorem differential_rank_le_trdeg [PerfectField K] [Algebra.EssFiniteType K L] :
    Module.rank L (KaehlerDifferential K L) ≤ Algebra.trdeg K L := by
  obtain ⟨s, hs, sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  rw [← rank_top, ← span_of_separating K L (s : Set L)]
  exact (rank_span_le _).trans (Cardinal.mk_range_le.trans hs.1.cardinalMk_le_trdeg)

end Surfaces.Geonormal.Taylor
