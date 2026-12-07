module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Convex.StrictMajorization

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majorization and (Strict) Schur-Convexity for Separable Single-Letter Constraints

This module formalizes Appendix A (`app:schur`, `schur.tex`) of Bhadane, Wagner, and Acharya
(2021), *Principal Bit Analysis: Autoencoding with Schur-Concave Loss* (`arXiv:2106.02796v2`),
directly on the canonical majorization and Schur-concavity carriers from
`PaperLib.Analysis.Convex.{Majorization,SchurConcave,StrictMajorization}`:

1. **Majorization & Schur-convexity/concavity** (Definitions 7 & 8, `schur.tex:5-17`):
   bridges to `TauCeti.MajorizedBy`, `TauCeti.IsSchurConvexOn`, `TauCeti.IsSchurConcaveOn`, and
   defines `IsStrictlySchurConvexOn`, `IsStrictlySchurConcaveOn`, `IsStrictlySchurConvex`,
   `IsStrictlySchurConcave`.
2. **Separable single-letter proposition** (Proposition 9, `prop:single-letter`, `schur.tex:19-23`):
   all four cases (`ConvexOn`, `ConcaveOn`, `StrictConvexOn`, `StrictConcaveOn`) on both
   `{v : Fin d → ℝ | ∀ i, v i ∈ I}` (e.g. `I = Set.Ici 0`) and `ℝ^d`.
3. **Concrete paper rate functions** (`eq:PCA_F`, `pbca.tex:28`; `eq:LOG_F`, `pbca.tex:64`):
   - PCA indicator `x ↦ if 0 < x then 1 else 0` is concave on `[0, ∞)`, making its sum
     Schur-concave on `ℝ_{\ge 0}^d`.
   - PBA log-rate `(1/2) * log (γ * x + 1)` (`0 < γ`) is strictly concave and continuous on
     `[0, ∞)`, making its sum strictly Schur-concave and continuous on `ℝ_{\ge 0}^d`.
-/

@[expose] public section

open Finset Function Set TauCeti

namespace Papers.arxiv_2106_02796

/-- The nonnegative orthant `{v : Fin d → ℝ | ∀ i, 0 ≤ v i}` in `ℝ^d`. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) := {v : Fin d → ℝ | ∀ i, 0 ≤ v i}

/-- Definitional characterization of `nonnegOrthant`. -/
@[simp]
theorem mem_nonnegOrthant {d : ℕ} {v : Fin d → ℝ} :
    v ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ v i := Iff.rfl

/-- `nonnegOrthant d` is convex. -/
theorem convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) :=
  fun _ hu _ hv _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))

/-- `nonnegOrthant d` is symmetric (permutation-invariant). -/
theorem isSymmetricSet_nonnegOrthant (d : ℕ) : IsSymmetricSet (nonnegOrthant d) :=
  TauCeti.isSymmetricSet_nonneg

section StrictSchur

/-- A function `φ : (Fin d → ℝ) → ℝ` is **strictly Schur-convex on `s`** if it is Schur-convex on
`s` and satisfies the strict inequality `φ x < φ y` whenever `x, y ∈ s`, `x ≺ y`, and `x` is not a
permutation of `y` (`decSort x ≠ decSort y`). -/
def IsStrictlySchurConvexOn {d : ℕ} (s : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) → ℝ) : Prop :=
  IsSchurConvexOn s φ ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → decSort x ≠ decSort y → φ x < φ y

/-- A function `φ : (Fin d → ℝ) → ℝ` is **strictly Schur-concave on `s`** if it is Schur-concave
on `s` and satisfies `φ y < φ x` whenever `x, y ∈ s`, `x ≺ y`, and `x` is not a permutation of
`y` (`decSort x ≠ decSort y`). -/
def IsStrictlySchurConcaveOn {d : ℕ} (s : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) → ℝ) : Prop :=
  IsSchurConcaveOn s φ ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → decSort x ≠ decSort y → φ y < φ x

/-- Globally strictly Schur-convex function on `Fin d → ℝ`. -/
def IsStrictlySchurConvex {d : ℕ} (φ : (Fin d → ℝ) → ℝ) : Prop :=
  IsStrictlySchurConvexOn Set.univ φ

/-- Globally strictly Schur-concave function on `Fin d → ℝ`. -/
def IsStrictlySchurConcave {d : ℕ} (φ : (Fin d → ℝ) → ℝ) : Prop :=
  IsStrictlySchurConcaveOn Set.univ φ

/-- Definitional unfolding of `IsStrictlySchurConvexOn`. -/
theorem isStrictlySchurConvexOn_def {d : ℕ} (s : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) → ℝ) :
    IsStrictlySchurConvexOn s φ ↔
      IsSchurConvexOn s φ ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → decSort x ≠ decSort y → φ x < φ y :=
  Iff.rfl

/-- Definitional unfolding of `IsStrictlySchurConcaveOn`. -/
theorem isStrictlySchurConcaveOn_def {d : ℕ} (s : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) → ℝ) :
    IsStrictlySchurConcaveOn s φ ↔
      IsSchurConcaveOn s φ ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → decSort x ≠ decSort y → φ y < φ x :=
  Iff.rfl

/-- Negation duality: `φ` is strictly Schur-concave on `s` iff `-φ` is strictly Schur-convex on
`s`. -/
theorem isStrictlySchurConcaveOn_iff_neg {d : ℕ} {s : Set (Fin d → ℝ)} {φ : (Fin d → ℝ) → ℝ} :
    IsStrictlySchurConcaveOn s φ ↔ IsStrictlySchurConvexOn s (-φ) := by
  simp only [isStrictlySchurConcaveOn_def, isStrictlySchurConvexOn_def,
    isSchurConcaveOn_iff_neg_isSchurConvexOn, Pi.neg_apply, neg_lt_neg_iff]

/-- Every strictly Schur-concave function on `s` is Schur-concave on `s`. -/
theorem IsStrictlySchurConcaveOn.isSchurConcaveOn {d : ℕ} {s : Set (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → ℝ} (h : IsStrictlySchurConcaveOn s φ) : IsSchurConcaveOn s φ := h.1

/-- Permutation-free characterization of `IsStrictlySchurConcaveOn`:
`φ` is Schur-concave on `s` and `φ y < φ x` whenever `x ≺ y` and `¬ ∃ σ, x = y ∘ σ`. -/
theorem isStrictlySchurConcaveOn_iff_not_perm {d : ℕ} {s : Set (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → ℝ} :
    IsStrictlySchurConcaveOn s φ ↔
      IsSchurConcaveOn s φ ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → MajorizedBy x y → (¬ ∃ σ : Equiv.Perm (Fin d), x = y ∘ σ) →
          φ y < φ x := by
  simp only [isStrictlySchurConcaveOn_def, ne_eq, decSort_eq_iff_exists_perm]

end StrictSchur

section SingleLetterProposition

/-- Separable sum of a convex function on `I`: if `f : ℝ → ℝ` is convex on `I`, then
`v ↦ ∑ i, f (v i)` is Schur-convex on `{v | ∀ i, v i ∈ I}`. -/
theorem prop_single_letter_convexOn {d : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    IsSchurConvexOn {v : Fin d → ℝ | ∀ i, v i ∈ I} (fun v ↦ ∑ i, f (v i)) :=
  hf.isSchurConvexOn_sum

/-- Separable sum of a concave function on `I`: if `f : ℝ → ℝ` is concave on `I`, then
`v ↦ ∑ i, f (v i)` is Schur-concave on `{v | ∀ i, v i ∈ I}`. -/
theorem prop_single_letter_concaveOn {d : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) :
    IsSchurConcaveOn {v : Fin d → ℝ | ∀ i, v i ∈ I} (fun v ↦ ∑ i, f (v i)) :=
  hf.isSchurConcaveOn_sum

/-- Separable sum of a strictly convex function on `I`: if `f : ℝ → ℝ` is strictly convex on `I`,
then `v ↦ ∑ i, f (v i)` is strictly Schur-convex on `{v | ∀ i, v i ∈ I}`. -/
theorem prop_single_letter_strictConvexOn {d : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) :
    IsStrictlySchurConvexOn {v : Fin d → ℝ | ∀ i, v i ∈ I} (fun v ↦ ∑ i, f (v i)) :=
  ⟨hf.convexOn.isSchurConvexOn_sum, fun _ _ _ hy hxy hne ↦
    hxy.sum_comp_lt_of_strictConvexOn hf hy hne⟩

/-- Separable sum of a strictly concave function on `I`: if `f : ℝ → ℝ` is strictly concave on `I`,
then `v ↦ ∑ i, f (v i)` is strictly Schur-concave on `{v | ∀ i, v i ∈ I}`. -/
theorem prop_single_letter_strictConcaveOn {d : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) :
    IsStrictlySchurConcaveOn {v : Fin d → ℝ | ∀ i, v i ∈ I} (fun v ↦ ∑ i, f (v i)) :=
  ⟨hf.concaveOn.isSchurConcaveOn_sum, fun _ _ _ hy hxy hne ↦
    hxy.sum_comp_gt_of_strictConcaveOn hf hy hne⟩

/-- Global strict Schur-convexity on `ℝ^d` for separable sums of `StrictConvexOn` functions. -/
theorem prop_single_letter_strictConvex {d : ℕ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) :
    IsStrictlySchurConvex (fun v : Fin d → ℝ ↦ ∑ i, f (v i)) := by
  have huniv : {v : Fin d → ℝ | ∀ i, v i ∈ Set.univ} = Set.univ := by ext; simp
  simpa only [IsStrictlySchurConvex, huniv] using prop_single_letter_strictConvexOn (d := d) hf

/-- Global strict Schur-concavity on `ℝ^d` for separable sums of `StrictConcaveOn` functions. -/
theorem prop_single_letter_strictConcave {d : ℕ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ Set.univ f) :
    IsStrictlySchurConcave (fun v : Fin d → ℝ ↦ ∑ i, f (v i)) := by
  have huniv : {v : Fin d → ℝ | ∀ i, v i ∈ Set.univ} = Set.univ := by ext; simp
  simpa only [IsStrictlySchurConcave, huniv] using prop_single_letter_strictConcaveOn (d := d) hf

end SingleLetterProposition

section PaperRateFunctions

/-- The PCA single-letter indicator rate proxy `ρ_sl(x) = 1[x > 0]`. -/
noncomputable def pcaRateFn (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- Definitional unfolding of `pcaRateFn`. -/
theorem pcaRateFn_def (x : ℝ) : pcaRateFn x = if 0 < x then 1 else 0 := rfl

@[simp]
theorem pcaRateFn_of_pos {x : ℝ} (hx : 0 < x) : pcaRateFn x = 1 := by simp [pcaRateFn, hx]

@[simp]
theorem pcaRateFn_of_nonpos {x : ℝ} (hx : x ≤ 0) : pcaRateFn x = 0 := by simp [pcaRateFn, hx]

/-- `pcaRateFn` is nonnegative everywhere. -/
theorem pcaRateFn_nonneg (x : ℝ) : 0 ≤ pcaRateFn x := by
  dsimp [pcaRateFn]; split_ifs <;> norm_num

/-- `pcaRateFn` is bounded above by `1`. -/
theorem pcaRateFn_le_one (x : ℝ) : pcaRateFn x ≤ 1 := by
  dsimp [pcaRateFn]; split_ifs <;> norm_num

/-- `pcaRateFn` is concave on `[0, ∞)`. -/
theorem concaveOn_pcaRateFn : ConcaveOn ℝ (Set.Ici (0 : ℝ)) pcaRateFn := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases hxy : 0 < a * x + b * y
  · rw [pcaRateFn_of_pos hxy]
    calc a * pcaRateFn x + b * pcaRateFn y
        ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (pcaRateFn_le_one x) ha)
            (mul_le_mul_of_nonneg_left (pcaRateFn_le_one y) hb)
      _ = 1 := by linarith
  · have hxy0 : a * x + b * y = 0 :=
      le_antisymm (not_lt.mp hxy) (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
    have hax0 : a * x = 0 :=
      le_antisymm (by linarith [mul_nonneg hb hy]) (mul_nonneg ha hx)
    have hby0 : b * y = 0 :=
      le_antisymm (by linarith [mul_nonneg ha hx]) (mul_nonneg hb hy)
    have h1 : a * pcaRateFn x = 0 := by
      rcases mul_eq_zero.mp hax0 with rfl | rfl
      · simp
      · simp
    have h2 : b * pcaRateFn y = 0 := by
      rcases mul_eq_zero.mp hby0 with rfl | rfl
      · simp
      · simp
    rw [h1, h2, add_zero, pcaRateFn_of_nonpos (not_lt.mp hxy)]

/-- The separable PCA constraint `v ↦ ∑ i, pcaRateFn (v i)` is Schur-concave on `ℝ_{\ge 0}^d`. -/
theorem isSchurConcaveOn_pcaRate {d : ℕ} :
    IsSchurConcaveOn (nonnegOrthant d) (fun v ↦ ∑ i : Fin d, pcaRateFn (v i)) :=
  prop_single_letter_concaveOn concaveOn_pcaRateFn

/-- The PBA single-letter rate proxy `ρ_sl(x) = (1/2) * log (γ * x + 1)`. -/
noncomputable def pbaRateFn (γ x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (γ * x + 1)

/-- Definitional unfolding of `pbaRateFn`. -/
theorem pbaRateFn_def (γ x : ℝ) : pbaRateFn γ x = (1 / 2 : ℝ) * Real.log (γ * x + 1) := rfl

@[simp]
theorem pbaRateFn_zero (γ : ℝ) : pbaRateFn γ 0 = 0 := by simp [pbaRateFn]

/-- For `0 ≤ γ` and `0 ≤ x`, `0 ≤ pbaRateFn γ x`. -/
theorem pbaRateFn_nonneg {γ x : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) : 0 ≤ pbaRateFn γ x :=
  mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))

/-- `pbaRateFn γ` is continuous on `[0, ∞)` when `0 ≤ γ`. -/
theorem continuousOn_pbaRateFn {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (pbaRateFn γ) (Set.Ici 0) := fun x (hx : 0 ≤ x) ↦ by
  refine ((ContinuousAt.log ?_ ?_).const_mul _).continuousWithinAt
  · fun_prop
  · linarith [mul_nonneg hγ hx]

/-- `pcaRateFn` is monotone on `ℝ`. -/
theorem pcaRateFn_mono : Monotone pcaRateFn := by
  intro x y hxy
  dsimp [pcaRateFn]
  split_ifs with hx hy
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le hx hxy) hy
  · norm_num
  · exact le_rfl

/-- `pbaRateFn γ` is strictly increasing on `[0, ∞)` when `0 < γ`. -/
theorem pbaRateFn_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (pbaRateFn γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp [pbaRateFn]
  have hx1 : 0 < γ * x + 1 := by linarith [mul_nonneg hγ.le (show 0 ≤ x from hx)]
  have hy1 : 0 < γ * y + 1 := by linarith [mul_nonneg hγ.le (show 0 ≤ y from hy)]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hx1 (by nlinarith)) (by norm_num)

/-- `pbaRateFn γ` is strictly concave on `[0, ∞)` whenever `0 < γ`. -/
theorem strictConcaveOn_pbaRateFn {γ : ℝ} (hγ : 0 < γ) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (pbaRateFn γ) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx1 : γ * x + 1 ∈ Set.Ioi (0 : ℝ) := by
    change 0 < γ * x + 1; linarith [mul_nonneg hγ.le (show 0 ≤ x from hx)]
  have hy1 : γ * y + 1 ∈ Set.Ioi (0 : ℝ) := by
    change 0 < γ * y + 1; linarith [mul_nonneg hγ.le (show 0 ≤ y from hy)]
  have hne : γ * x + 1 ≠ γ * y + 1 := fun h ↦ hxy (mul_left_cancel₀ hγ.ne' (by linarith))
  have hlog := strictConcaveOn_log_Ioi.2 hx1 hy1 hne ha hb hab
  have hcomb : a • (γ * x + 1) + b • (γ * y + 1) = γ * (a • x + b • y) + 1 := by
    simp only [smul_eq_mul]
    calc a * (γ * x + 1) + b * (γ * y + 1)
        = γ * (a * x + b * y) + (a + b) := by ring
      _ = γ * (a * x + b * y) + 1 := by rw [hab]
  rw [hcomb] at hlog
  simp only [smul_eq_mul] at hlog
  simp only [pbaRateFn, smul_eq_mul]
  linarith

/-- The separable PBA log-rate `v ↦ ∑ i, pbaRateFn γ (v i)` is strictly Schur-concave on
`ℝ_{\ge 0}^d` whenever `0 < γ`. -/
theorem isStrictlySchurConcaveOn_pbaRate {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    IsStrictlySchurConcaveOn (nonnegOrthant d) (fun v ↦ ∑ i : Fin d, pbaRateFn γ (v i)) :=
  prop_single_letter_strictConcaveOn (strictConcaveOn_pbaRateFn hγ)

/-- The separable PBA log-rate `v ↦ ∑ i, pbaRateFn γ (v i)` is continuous on `ℝ_{\ge 0}^d`
whenever `0 ≤ γ`. -/
theorem continuousOn_pbaRate_sum {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun v : Fin d → ℝ ↦ ∑ i : Fin d, pbaRateFn γ (v i)) (nonnegOrthant d) := by
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  exact (continuousOn_pbaRateFn hγ).comp (continuous_apply i).continuousOn fun v hv ↦ hv i

end PaperRateFunctions

end Papers.arxiv_2106_02796
