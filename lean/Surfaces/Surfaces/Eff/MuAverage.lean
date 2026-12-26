/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.MuExpansion

/-! # Averaging sections by extracting the trivial character -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Surfaces.Eff.Mu

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {n : ℕ} [NeZero n]

abbrev Sec {S : Scheme.{u}} (M : S.Modules) (T : Over S) :=
  Γ((pullback T.hom).obj M, ⊤)

abbrev ground (X : Over (Spec (.of k))) (T : Over X.left) := Over.mk (T.hom ≫ X.hom)

abbrev family (X : Over (Spec (.of k))) (n : ℕ) (T : Over X.left) : Over X.left :=
  Over.mk ((snd (group k n) (ground X T)).left ≫ T.hom)

abbrev proj (X : Over (Spec (.of k))) (n : ℕ) (T : Over X.left) : family X n T ⟶ T :=
  Over.homMk (snd (group k n) (ground X T)).left rfl

abbrev root (X : Over (Spec (.of k))) (n : ℕ) (T : Over X.left) :
    Γ((family X n T).left, ⊤)ˣ := value (fst (group k n) (ground X T))

variable (X) (n : ℕ) [NeZero n] (M : X.left.Modules) [M.IsQuasicoherent]
  (T : Over X.left) [CompactSpace T.left] [QuasiSeparatedSpace T.left]

def series (v : Index n → Sec M T) : Sec M (family X n T) :=
  ∑ i, (root X n T).val ^ i.toAdd.val • bigSectionsRestrict M (proj X n T) (v i)

theorem series_bijective : Function.Bijective (series X n M T) := by
  let x := snd (group k n) (ground X T)
  let N := (pullback T.hom).obj M
  let j := (pullbackComp x.left T.hom).app M ≪≫ (pullbackCongr (Over.w (proj X n T))).app M
  let F := j.hom.app ⊤
  have bij : Function.Bijective F := by
    have : IsIso F := by unfold F; infer_instance
    exact ConcreteCategory.bijective_of_isIso F
  have : CompactSpace (ground X T).left := ‹CompactSpace T.left›
  have : QuasiSeparatedSpace (ground X T).left := ‹QuasiSeparatedSpace T.left›
  have b := bij.comp (expand (ground X T) N n)
  have transfer {A B : Type u} {f g : A → B} (h : Function.Bijective f)
      (e : ∀ a, f a = g a) : Function.Bijective g := funext e ▸ h
  refine transfer b ?_
  intro v
  simp only [Function.comp_apply, series, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  erw [Hom.app_smul, bigSectionsRestrict_apply]
  rfl

def avg (z : Sec M (family X n T)) : Sec M T :=
  (Equiv.ofBijective _ (series_bijective X n M T)).symm z 1

theorem avg_series (v : Index n → Sec M T) : avg X n M T (series X n M T v) = v 1 :=
  congrFun ((Equiv.ofBijective _ (series_bijective X n M T)).symm_apply_apply v) 1

theorem avg_add (a b : Sec M (family X n T)) :
    avg X n M T (a + b) = avg X n M T a + avg X n M T b := by
  obtain ⟨v, rfl⟩ := (series_bijective X n M T).surjective a
  obtain ⟨w, rfl⟩ := (series_bijective X n M T).surjective b
  have eq : series X n M T (v + w) = series X n M T v + series X n M T w := by
    simp only [series, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  rw [← eq, avg_series, avg_series, avg_series]
  rfl

theorem avg_proj (v : Sec M T) :
    avg X n M T (bigSectionsRestrict M (proj X n T) v) = v := by
  let w : Index n → Sec M T := fun i ↦ if i = 1 then v else 0
  have eq : series X n M T w = bigSectionsRestrict M (proj X n T) v := by
    rw [series, Finset.sum_eq_single 1]
    · simp only [w, ↓reduceIte, toAdd_one, ZMod.val_zero, pow_zero]
      exact one_smul _ _
    · intro i _ hi
      simp only [w, ite_eq_right hi]
      rw [map_zero, smul_zero]
    · simp
  rw [← eq, avg_series]
  simp [w]

theorem avg_smul (r : Γ(T.left, ⊤)) (a : Sec M (family X n T)) :
    avg X n M T ((proj X n T).left.appTop r • a) = r • avg X n M T a := by
  obtain ⟨v, rfl⟩ := (series_bijective X n M T).surjective a
  have eq : series X n M T (fun i ↦ r • v i) =
      (proj X n T).left.appTop r • series X n M T v := by
    rw [series, series, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smulₛₗ, smul_comm]
  rw [← eq, avg_series, avg_series]

variable {X n T}

/-- A translated change of parameters leaves the degree-zero coefficient unchanged. -/
theorem avg_map {W : Over X.left} [CompactSpace W.left] [QuasiSeparatedSpace W.left]
    (f : W ⟶ T) (g : family X n W ⟶ family X n T)
    (p : g ≫ proj X n T = proj X n W ≫ f) (u : Γ(W.left, ⊤)ˣ)
    (h : unitMap g.left (root X n T) = root X n W * unitMap (proj X n W).left u)
    (a : Sec M (family X n T)) :
    avg X n M W (bigSectionsRestrict M g a) = bigSectionsRestrict M f (avg X n M T a) := by
  obtain ⟨v, rfl⟩ := (series_bijective X n M T).surjective a
  let t := fun i : Index n ↦ u.val ^ i.toAdd.val • bigSectionsRestrict M f (v i)
  have eq : bigSectionsRestrict M g (series X n M T v) = series X n M W t := by
    rw [series, map_sum, series]
    apply Finset.sum_congr rfl
    intro i _
    unfold t
    rw [map_smulₛₗ, map_pow, ← bigSectionsRestrict_comp, p, bigSectionsRestrict_comp,
      map_smulₛₗ, map_pow, ← mul_smul]
    have e : g.left.appTop.hom (root X n T).val = (root X n W).val *
        (proj X n W).left.appTop.hom u.val := congrArg Units.val h
    rw [e, mul_pow]
  rw [eq, avg_series, avg_series]
  change u.val ^ (0 : ZMod n).val • _ = _
  rw [ZMod.val_zero, pow_zero, one_smul]

end Surfaces.Eff.Mu
