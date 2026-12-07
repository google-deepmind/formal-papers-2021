module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.Basic
public import Papers.arxiv_2104_10005.NearExtremalF1Core

import Papers.arxiv_2104_10005.ThreeClasses
import Papers.arxiv_2104_10005.NearExtremalF1
import Papers.arxiv_2104_10005.NearExtremalF2
import Mathlib.Tactic

/-!
# Main Rademacher Tail Bounds and Near-Extremal Assembly

This module completes the main proofs of `arXiv:2104.10005v4` under standard Lean axioms,
parameterized by an abstract dynamic-programming lower-bound function and its verified
pointwise and mesh inequalities (`DPAssumptions`):

- **A `1 / √7`-type inequality**: `lowther_abs_normalized_of_DP`, `lowther_normalized_of_DP`,
  and `thm_intro_lowther_of_DP`.
- **The `3 / 32` closed-tail lower bound**: `olesz_subcase_a1_ge_07_of_DP`,
  `olesz_normalized_of_DP`, and `thm_intro_olesz_of_DP`.
- **The sharp `1 / 16` strict-tail lower bound**: `olesz2_case_sum3_le_one_of_DP`,
  `olesz2_normalized_of_DP`, `thm_intro_olesz2_of_DP`, and `thm_intro_olesz2_fin_of_DP`.
- **Near-extremal `7 / 64` bounds on `F₁(10⁻⁹)` and `F₂(10⁻⁹)`**:
  `prop_firstpart_of_DP`, `prop_secondpart_of_DP`, and `prop_combinedprops_of_DP`.

## Source correspondence

- `editedarxivjune.tex`:
  - Introduction, Theorem 1.1 (lines 103–108): `thm_intro_olesz_of_DP`.
  - Introduction, Theorem 1.2 (lines 113–118):
    `thm_intro_olesz2_of_DP`, `thm_intro_olesz2_fin_of_DP`.
  - Introduction, Theorem 1.3 (lines 121–126): `thm_intro_lowther_of_DP`.
  - Section 3.5 (lines 524–533):
    `lowther_abs_normalized_of_DP`, `lowther_normalized_of_DP`.
  - Section 4 (lines 545–977):
    `olesz_subcase_a1_ge_07_of_DP`, `olesz_normalized_of_DP`.
  - Section 5 (lines 989–1020):
    `olesz2_case_sum3_le_one_of_DP`, `olesz2_normalized_of_DP`.
  - Section 6 (Proposition 6.2, lines 1066–1068; Proposition 6.3, lines 1104–1106)
    and Appendix B (Proposition B.1, lines 1570–1572):
    `prop_firstpart_of_DP`, `prop_secondpart_of_DP`, `prop_combinedprops_of_DP`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory CommunicationComplexity
open scoped Finset

/-! ### Dynamic-Programming and Mesh Bound Interface -/

/-- Verified dynamic-programming lower bound `D` and the finite list of pointwise stash bounds,
three-class sums, and continuous mesh bounds discharged by certified computation. -/
structure DPAssumptions where
  /-- Lower-bound function `D α β` on strict upper tail probabilities of normalized Rademacher
  sums whose largest weight is at most `α`. -/
  D : ℝ → ℝ → ℝ
  /-- Soundness of `D α β` for all normalized Rademacher sums with leading weight `≤ α`. -/
  D_le_cubeProb_gt :
    ∀ {m : ℕ} (hm : 1 ≤ m) (w : Fin m → ℝ), IsNormalizedWeights w →
      ∀ {α β : ℝ}, w ⟨0, by omega⟩ ≤ α →
        D α β ≤ cubeProb {ω : Fin m → Bool | β < cubeRademacherSum w ω}
  /-- Stash bound `1 / 4 < D 0.35 0.35`. -/
  stash_035_035 : (1 / 4 : ℝ) < D (35 / 100) (35 / 100)
  /-- Stash bound `3 / 32 < D 0.3 1`. -/
  stash_03_1 : (3 / 32 : ℝ) < D (3 / 10) 1
  /-- Stash bound `3 / 16 < D (0.3 / √0.51) (0.3 / √0.51)`. -/
  stash_03_sqrt051 :
    (3 / 16 : ℝ) < D ((3 / 10) / Real.sqrt (51 / 100)) ((3 / 10) / Real.sqrt (51 / 100))
  /-- Stash bound `1 / 12 < D 0.4 1`. -/
  stash_04_1 : (1 / 12 : ℝ) < D (4 / 10) 1
  /-- Stash bound `1 / 6 < D 0.5 0.5`. -/
  stash_05_05 : (1 / 6 : ℝ) < D (1 / 2) (1 / 2)
  /-- Stash bound `0.04 < D 0.34 1.42`. -/
  stash_034_142 : (4 / 100 : ℝ) < D (34 / 100) (142 / 100)
  /-- Stash bound `0.03 < D 0.43 1.42`. -/
  stash_043_142 : (3 / 100 : ℝ) < D (43 / 100) (142 / 100)
  /-- Stash bound `1 / 16 ≤ D 0.51 1.01`. -/
  stash_051_101 : (1 / 16 : ℝ) ≤ D (51 / 100) (101 / 100)
  /-- Three-class sum bound for subfamily `𝒜₁`. -/
  threeClasses_A1 :
    (3 / 4 : ℝ) ≤
      D (216 / 1000) (32 / 1000) + D (216 / 1000) (828 / 1000) +
      D (216 / 1000) (828 / 1000) + D (216 / 1000) (858 / 1000) +
      D (216 / 1000) (1634 / 1000) + D (216 / 1000) (1654 / 1000) +
      D (216 / 1000) (1654 / 1000) + D (216 / 1000) (2452 / 1000)
  /-- Three-class sum bound for subfamily `𝒜₂`. -/
  threeClasses_A2 :
    (3 / 4 : ℝ) ≤
      793 / 2048 + D (41 / 100) (828 / 1000) +
      D (41 / 100) (828 / 1000) + D (41 / 100) (858 / 1000) +
      D (41 / 100) (1634 / 1000) + D (41 / 100) (1654 / 1000) +
      D (41 / 100) (1654 / 1000) + D (41 / 100) (2452 / 1000)
  /-- Three-class sum bound for subfamily `𝒜₃`. -/
  threeClasses_A3 :
    (3 / 4 : ℝ) ≤
      D (41 / 100) (32 / 1000) + 37 / 256 + 37 / 256 +
      D (41 / 100) (858 / 1000) + D (41 / 100) (1634 / 1000) +
      D (41 / 100) (1654 / 1000) + D (41 / 100) (1654 / 1000) +
      D (41 / 100) (2452 / 1000)
  /-- Two-variable elimination mesh bound for `a₁ ∈ [0.3, 0.7]`, `a₃ ≤ 0.325`. -/
  mesh_0325 :
    ∀ {a₁ a₂ : ℝ},
      3 / 10 ≤ a₁ → a₁ ≤ 7 / 10 → 0 < a₂ → a₂ ≤ a₁ → a₁ + a₂ ≤ 1 →
      (3 / 32 : ℝ) ≤ (1 / 4 : ℝ) *
        (D (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         D (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 - a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         D (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 + a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         D (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 + a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)))
  /-- Four-variable mesh bound for the remaining subcase with `a₁ + a₂ < 1 < a₁ + a₂ + a₃`. -/
  mesh_025 :
    ∀ {a₁ a₂ a₃ a₄ : ℝ},
      0 < a₄ → a₄ ≤ a₃ → a₃ ≤ a₂ → a₂ ≤ a₁ → a₁ ≤ 7 / 10 →
      a₁ + a₂ < 1 → 1 < a₁ + a₂ + a₃ → a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 ≤ 1 →
      ¬ (1 - a₁ - a₃ ≤ a₄ ∧
          ((a₄ ≤ a₁ + a₂ + a₃ - 1 ∨ 1 - a₁ - a₂ + a₃ ≤ a₄) ∨
            max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) ≤
              (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2))) →
      (1 / 4 : ℝ) ≤
        D (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
          ((1 - a₁ - a₂ + a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) +
        D (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
          ((1 - a₁ + a₂ - a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) +
        D (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
          ((1 + a₁ - a₂ - a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
  /-- Two-variable elimination mesh bound for `a₁ ∈ [0.4, 0.6]` in the strict tail proof. -/
  mesh_16 :
    ∀ {a₁ a₂ : ℝ},
      4 / 10 ≤ a₁ → a₁ ≤ 6 / 10 → 0 < a₂ → a₂ ≤ a₁ → a₁ + a₂ ≤ 1 →
      (1 / 12 : ℝ) ≤ (1 / 4 : ℝ) *
        (D (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         D (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 - a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         D (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 + a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         D (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 + a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)))

/-- Monotonicity corollary: `D α β` also lower-bounds the closed upper tail `β ≤ X`. -/
theorem DPAssumptions.D_le_cubeProb_ge (hDP : DPAssumptions) {m : ℕ} (hm : 1 ≤ m)
    (w : Fin m → ℝ) (hw : IsNormalizedWeights w) {α β : ℝ} (hα : w ⟨0, by omega⟩ ≤ α) :
    hDP.D α β ≤ cubeProb {ω : Fin m → Bool | β ≤ cubeRademacherSum w ω} := by
  refine le_trans (hDP.D_le_cubeProb_gt hm w hw hα) (cubeProb_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

/-! ### Private Rescaling and Prefix-Elimination Helpers -/

private theorem cubeProb_gt_le_ge {ι : Type*} [Fintype ι] (a : ι → ℝ) (t : ℝ) :
    cubeProb {ω : ι → Bool | t < cubeRademacherSum a ω} ≤
      cubeProb {ω : ι → Bool | t ≤ cubeRademacherSum a ω} := by
  refine cubeProb_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

private theorem sum_sq_dropWeights_pos {n k : ℕ} (hk : k < n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    0 < ∑ i : Fin (n - k), (dropWeights k a i) ^ 2 := by
  refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  rw [dropWeights_apply]
  exact sq_pos_of_pos (ha.pos _)

private theorem sum_sq_dropWeights_one {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    ∑ i : Fin (n - 1), (dropWeights 1 a i) ^ 2 = 1 - a ⟨0, by omega⟩ ^ 2 := by
  rw [sum_sq_dropWeights 1 hn a, ha.sum_sq, Fin.sum_univ_one, takeWeights_apply]
  rfl

private theorem sum_sq_dropWeights_two {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    ∑ i : Fin (n - 2), (dropWeights 2 a i) ^ 2 =
      1 - a ⟨0, by omega⟩ ^ 2 - a ⟨1, by omega⟩ ^ 2 := by
  rw [sum_sq_dropWeights 2 hn a, ha.sum_sq, Fin.sum_univ_two, takeWeights_apply,
    takeWeights_apply]
  simp only [Fin.val_zero, Fin.val_one]
  ring

private theorem sum_sq_dropWeights_three {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    ∑ i : Fin (n - 3), (dropWeights 3 a i) ^ 2 =
      1 - a ⟨0, by omega⟩ ^ 2 - a ⟨1, by omega⟩ ^ 2 - a ⟨2, by omega⟩ ^ 2 := by
  rw [sum_sq_dropWeights 3 hn a, ha.sum_sq, Fin.sum_univ_three, takeWeights_apply,
    takeWeights_apply, takeWeights_apply]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

private theorem isNormalizedWeights_rescaled_dropWeights {n k : ℕ}
    {a : Fin n → ℝ} (ha : IsNormalizedWeights a) {σ : ℝ} (hσ : 0 < σ)
    (hσsq : ∑ i : Fin (n - k), (dropWeights k a i) ^ 2 = σ ^ 2) :
    IsNormalizedWeights (fun i : Fin (n - k) ↦ dropWeights k a i / σ) := by
  rw [isNormalizedWeights_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    refine div_le_div_of_nonneg_right ?_ hσ.le
    simpa [dropWeights_apply] using
      ha.antitone (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij k))
  · intro i
    rw [dropWeights_apply]
    exact div_pos (ha.pos _) hσ
  · have hsum :
        ∑ i : Fin (n - k), (dropWeights k a i / σ) ^ 2 =
          (∑ i : Fin (n - k), (dropWeights k a i) ^ 2) / σ ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ div_pow _ _ _
    rw [hsum, hσsq, div_self (ne_of_gt (sq_pos_of_pos hσ))]

private theorem cubeRademacherSum_div {ι : Type*} [Fintype ι] (w : ι → ℝ) (σ : ℝ)
    (ω : ι → Bool) :
    cubeRademacherSum (fun i ↦ w i / σ) ω = cubeRademacherSum w ω / σ := by
  simp only [cubeRademacherSum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem cubeProb_gt_rescaled_dropWeights {n k : ℕ} {a : Fin n → ℝ}
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    cubeProb {v : Fin (n - k) → Bool |
      t / σ < cubeRademacherSum (fun i ↦ dropWeights k a i / σ) v} =
      cubeProb {v : Fin (n - k) → Bool | t < cubeRademacherSum (dropWeights k a) v} := by
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, cubeRademacherSum_div]
  exact div_lt_div_iff_of_pos_right hσ

private theorem cubeProb_abs_gt_rescaled {m : ℕ} (w : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    cubeProb {v : Fin m → Bool | t < |cubeRademacherSum (fun i ↦ w i / σ) v|} =
      cubeProb {v : Fin m → Bool | t * σ < |cubeRademacherSum w v|} := by
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, cubeRademacherSum_div, abs_div, abs_of_pos hσ]
  exact lt_div_iff₀ hσ

private theorem cubeProb_elim_one_set {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℝ) (S : Set ℝ) :
    cubeProb {v : Fin m → Bool | cubeRademacherSum b v ∈ S} =
      (1 / 2 : ℝ) *
        (cubeProb {u : Fin (m - 1) → Bool |
          b ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 b) u ∈ S} +
         cubeProb {u : Fin (m - 1) → Bool |
          -b ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 b) u ∈ S}) := by
  rw [cubeProb_elim_prefix 1 hm b S]
  have hpow : ((2 : ℝ) ^ (1 : ℕ))⁻¹ = 1 / 2 := by norm_num
  rw [hpow]
  congr 1
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun c _ ↦ c
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]
  congr 1 <;> congr 1 <;> ext u <;>
    simp [e, cubeRademacherSum_apply, takeWeights_apply, boolSign_true, boolSign_false]

private theorem cubeProb_elim_one_symm {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℝ) {S : Set ℝ}
    (hS : ∀ x, -x ∈ S ↔ x ∈ S) :
    cubeProb {v : Fin m → Bool | cubeRademacherSum b v ∈ S} =
      cubeProb {u : Fin (m - 1) → Bool |
        b ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 b) u ∈ S} := by
  rw [cubeProb_elim_one_set hm b S]
  have hneg :
      cubeProb {u : Fin (m - 1) → Bool |
        -b ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 b) u ∈ S} =
      cubeProb {u : Fin (m - 1) → Bool |
        b ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 b) u ∈ S} := by
    rw [← cubeProb_preimage_perm (negBoolCube (Fin (m - 1)))]
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, cubeRademacherSum_negBoolCube]
    have heq : -b ⟨0, by omega⟩ + -cubeRademacherSum (dropWeights 1 b) u =
        -(b ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 b) u) := by ring
    rw [heq, hS]
  rw [hneg]
  ring

/-! ### A `1 / √7`-Type Inequality -/

/-- Two-sided `1 / √7`-type lower bound `1 / 2 ≤ Pr[|X| > 0.35]` for normalized Rademacher
sums. -/
theorem lowther_abs_normalized_of_DP (hDP : DPAssumptions) {n : ℕ} {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    (1 / 2 : ℝ) ≤ cubeProb {ω : Fin n → Bool | (35 / 100 : ℝ) < |cubeRademacherSum a ω|} := by
  have hn : 1 ≤ n := ha.one_le_length
  by_cases h0 : a ⟨0, by omega⟩ ≤ 35 / 100
  · have hD : (1 / 4 : ℝ) ≤
        cubeProb {ω : Fin n → Bool | (35 / 100 : ℝ) < cubeRademacherSum a ω} :=
      le_of_lt (lt_of_lt_of_le hDP.stash_035_035 (hDP.D_le_cubeProb_gt hn a ha h0))
    have hhalf := cubeProb_gt_eq_half_abs_gt a (show (0 : ℝ) ≤ 35 / 100 by norm_num)
    linarith
  · push Not at h0
    let S : Set ℝ := {x : ℝ | (35 / 100 : ℝ) < |x|}
    change (1 / 2 : ℝ) ≤ cubeProb {ω : Fin n → Bool | cubeRademacherSum a ω ∈ S}
    rw [cubeProb_elim_one_set hn a S]
    have huniv :
        (Set.univ : Set (Fin (n - 1) → Bool)) ⊆
          {v | a ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 a) v ∈ S} ∪
          {v | -a ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 a) v ∈ S} := by
      intro v _
      set y := cubeRademacherSum (dropWeights 1 a) v
      have htri : 2 * a ⟨0, by omega⟩ ≤ |a ⟨0, by omega⟩ + y| + |-a ⟨0, by omega⟩ + y| := by
        have h1 : |(a ⟨0, by omega⟩ + y) + (a ⟨0, by omega⟩ - y)| ≤
            |a ⟨0, by omega⟩ + y| + |a ⟨0, by omega⟩ - y| := abs_add_le _ _
        have h2 : (a ⟨0, by omega⟩ + y) + (a ⟨0, by omega⟩ - y) = 2 * a ⟨0, by omega⟩ := by ring
        have h3 : |a ⟨0, by omega⟩ - y| = |-a ⟨0, by omega⟩ + y| := by
          rw [← abs_neg]; congr 1; ring
        rw [h3, h2, abs_of_pos (by linarith [ha.pos ⟨0, by omega⟩])] at h1
        exact h1
      by_cases hge : (35 / 100 : ℝ) < |a ⟨0, by omega⟩ + y|
      · exact Or.inl hge
      · exact Or.inr (show (35 / 100 : ℝ) < |-a ⟨0, by omega⟩ + y| by linarith)
    have h1 : (1 : ℝ) ≤
        cubeProb {v : Fin (n - 1) → Bool |
          a ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 a) v ∈ S} +
        cubeProb {v : Fin (n - 1) → Bool |
          -a ⟨0, by omega⟩ + cubeRademacherSum (dropWeights 1 a) v ∈ S} := by
      calc
        (1 : ℝ) = cubeProb (Set.univ : Set (Fin (n - 1) → Bool)) := (cubeProb_univ _).symm
        _ ≤ cubeProb _ := cubeProb_mono huniv
        _ ≤ _ := cubeProb_union_le _ _
    linarith

/-- One-sided `1 / √7`-type lower bound `1 / 4 ≤ Pr[X > 0.35]` for normalized Rademacher
sums. -/
theorem lowther_normalized_of_DP (hDP : DPAssumptions) {n : ℕ} {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    (1 / 4 : ℝ) ≤ cubeProb {ω : Fin n → Bool | (35 / 100 : ℝ) < cubeRademacherSum a ω} := by
  have habs := lowther_abs_normalized_of_DP hDP ha
  rw [cubeProb_gt_eq_half_abs_gt a (show (0 : ℝ) ≤ 35 / 100 by norm_num)]
  linarith

/-- General Rademacher-family `1 / √7`-type lower bound `1 / 4 ≤ Pr[X > 0.35 √Var(X)]` for
any nonzero weight vector. -/
theorem thm_intro_lowther_of_DP (hDP : DPAssumptions) {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) :
    (1 / 4 : ℝ) ≤
      P.real {ω | (35 / 100 : ℝ) * Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) <
        ∑ i, a i * ε i ω} := by
  rcases ha with ⟨i₀, hi₀⟩
  have hvar : 0 < ∑ i, a i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  have hσ : 0 < Real.sqrt (∑ i, a i ^ 2) := Real.sqrt_pos.mpr hvar
  rw [hε.variance_sum_eq a]
  have hmeas : MeasurableSet (Set.Ioi ((35 / 100 : ℝ) * Real.sqrt (∑ i, a i ^ 2))) :=
    measurableSet_Ioi
  have hlaw := hε.measureReal_sum_mem_eq_cubeProb a hmeas
  simp only [Set.mem_Ioi] at hlaw
  rw [hlaw]
  obtain ⟨n, b, _, hb, _, heq⟩ := exists_isNormalizedWeights_eq_cubeProb a hvar
  have hset :
      {ω : ι → Bool | (35 / 100 : ℝ) * Real.sqrt (∑ i, a i ^ 2) < cubeRademacherSum a ω} =
      {ω : ι → Bool | cubeRademacherSum a ω / Real.sqrt (∑ i, a i ^ 2) ∈
        Set.Ioi (35 / 100 : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_div_iff₀ hσ]
  rw [hset, heq (Set.Ioi (35 / 100 : ℝ))]
  exact lowther_normalized_of_DP hDP hb

/-! ### Proof of the `3 / 32` Closed-Tail Lower Bound -/

/-- Common subcase for `a₀ ≥ 0.7` and `a₀ + a₁ ≤ 1` (or `n = 1`): eliminates `a₀` and applies
`D(0.3 / √0.51, 0.3 / √0.51) > 3 / 16`. -/
theorem olesz_subcase_a1_ge_07_of_DP (hDP : DPAssumptions) {n : ℕ} {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) (ha0 : (7 / 10 : ℝ) ≤ a ⟨0, ha.one_le_length⟩)
    (h12 : ∀ h2 : 2 ≤ n, a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ 1) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  have hn : 1 ≤ n := ha.one_le_length
  by_cases h2 : 2 ≤ n
  · have hsum12 := h12 h2
    have hsq : ∑ i : Fin (n - 1), (dropWeights 1 a i) ^ 2 = 1 - a ⟨0, by omega⟩ ^ 2 :=
      sum_sq_dropWeights_one hn ha
    have hpos : 0 < 1 - a ⟨0, by omega⟩ ^ 2 := by
      rw [← hsq]
      exact sum_sq_dropWeights_pos (by omega) ha
    have ha0_lt : a ⟨0, by omega⟩ < 1 := by
      have : a ⟨0, by omega⟩ ^ 2 < 1 := by linarith
      nlinarith [ha.pos ⟨0, by omega⟩]
    set σ₁ := Real.sqrt (1 - a ⟨0, by omega⟩ ^ 2)
    have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hpos
    have hσ₁_sq : σ₁ ^ 2 = 1 - a ⟨0, by omega⟩ ^ 2 := Real.sq_sqrt hpos.le
    have hratio :
        (1 - a ⟨0, by omega⟩) / σ₁ ≤ (3 / 10 : ℝ) / Real.sqrt (51 / 100) := by
      have h51 : (0 : ℝ) < Real.sqrt (51 / 100) := Real.sqrt_pos.mpr (by norm_num)
      have hlhs : 0 ≤ (1 - a ⟨0, by omega⟩) / σ₁ := div_nonneg (by linarith) hσ₁.le
      have hrhs : 0 ≤ (3 / 10 : ℝ) / Real.sqrt (51 / 100) := div_nonneg (by norm_num) h51.le
      rw [← sq_le_sq₀ hlhs hrhs, div_pow, div_pow, hσ₁_sq, Real.sq_sqrt (by norm_num)]
      rw [div_le_div_iff₀ hpos (by norm_num)]
      nlinarith
    let w : Fin (n - 1) → ℝ := fun i ↦ dropWeights 1 a i / σ₁
    have hw : IsNormalizedWeights w :=
      isNormalizedWeights_rescaled_dropWeights ha hσ₁ (by rw [hsq, hσ₁_sq])
    have hw0 : w ⟨0, by omega⟩ ≤ (3 / 10 : ℝ) / Real.sqrt (51 / 100) := by
      have hle : dropWeights 1 a ⟨0, by omega⟩ ≤ 1 - a ⟨0, by omega⟩ := by
        rw [dropWeights_apply]
        change a ⟨1, by omega⟩ ≤ 1 - a ⟨0, by omega⟩
        linarith
      exact le_trans (div_le_div_of_nonneg_right hle hσ₁.le) hratio
    have hD := hDP.D_le_cubeProb_gt (by omega) w hw hw0 (β := (3 / 10) / Real.sqrt (51 / 100))
    have hmono :
        cubeProb {v : Fin (n - 1) → Bool |
          (3 / 10 : ℝ) / Real.sqrt (51 / 100) < cubeRademacherSum w v} ≤
        cubeProb {v : Fin (n - 1) → Bool |
          (1 - a ⟨0, by omega⟩) / σ₁ < cubeRademacherSum w v} := by
      refine cubeProb_mono fun v hv ↦ ?_
      simp only [Set.mem_ofPred_eq] at hv ⊢
      exact lt_of_le_of_lt hratio hv
    have hres :
        cubeProb {v : Fin (n - 1) → Bool |
          (1 - a ⟨0, by omega⟩) / σ₁ < cubeRademacherSum w v} =
        cubeProb {v : Fin (n - 1) → Bool |
          1 - a ⟨0, by omega⟩ < cubeRademacherSum (dropWeights 1 a) v} :=
      cubeProb_gt_rescaled_dropWeights hσ₁ (1 - a ⟨0, by omega⟩)
    have htail :
        (3 / 16 : ℝ) ≤ cubeProb {v : Fin (n - 1) → Bool |
          1 - a ⟨0, by omega⟩ ≤ cubeRademacherSum (dropWeights 1 a) v} := by
      calc
        (3 / 16 : ℝ) ≤ hDP.D ((3 / 10) / Real.sqrt (51 / 100))
            ((3 / 10) / Real.sqrt (51 / 100)) := le_of_lt hDP.stash_03_sqrt051
        _ ≤ cubeProb {v | (3 / 10 : ℝ) / Real.sqrt (51 / 100) < cubeRademacherSum w v} := hD
        _ ≤ cubeProb {v | (1 - a ⟨0, by omega⟩) / σ₁ < cubeRademacherSum w v} := hmono
        _ = cubeProb {v | 1 - a ⟨0, by omega⟩ < cubeRademacherSum (dropWeights 1 a) v} := hres
        _ ≤ cubeProb {v | 1 - a ⟨0, by omega⟩ ≤ cubeRademacherSum (dropWeights 1 a) v} :=
          cubeProb_gt_le_ge _ _
    rw [cubeProb_ge_elim_one hn a 1]
    linarith [cubeProb_nonneg {v : Fin (n - 1) → Bool |
      1 + a ⟨0, by omega⟩ ≤ cubeRademacherSum (dropWeights 1 a) v}]
  · have hn1 : n = 1 := by omega
    subst hn1
    have ha0_eq : a ⟨0, by omega⟩ = 1 := by
      have hsq : a ⟨0, by omega⟩ ^ 2 = 1 := by simpa [Fin.sum_univ_one] using ha.sum_sq
      nlinarith [ha.pos ⟨0, by omega⟩]
    rw [cubeProb_ge_elim_one (by omega) a 1]
    have h1 :
        cubeProb {v : Fin 0 → Bool |
          1 - a ⟨0, by omega⟩ ≤ cubeRademacherSum (dropWeights 1 a) v} = 1 := by
      have hset :
          {v : Fin 0 → Bool | 1 - a ⟨0, by omega⟩ ≤ cubeRademacherSum (dropWeights 1 a) v} =
            Set.univ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, cubeRademacherSum_apply]
        have hzero : ∑ i : Fin 0, dropWeights 1 a i * boolSign (v i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
        linarith
      rw [hset, cubeProb_univ]
    linarith [cubeProb_nonneg {v : Fin 0 → Bool |
      1 + a ⟨0, by omega⟩ ≤ cubeRademacherSum (dropWeights 1 a) v}]

private theorem olesz_subcase_a1_add_a2_ge_one {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (h12 : 1 ≤ a ⟨0, by omega⟩ + a ⟨1, by omega⟩) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  rw [cubeProb_ge_elim_two hn a 1]
  have hfirst :
      (1 / 2 : ℝ) ≤ cubeProb {v : Fin (n - 2) → Bool |
        1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤ cubeRademacherSum (dropWeights 2 a) v} := by
    refine le_trans (half_le_cubeProb_nonneg (dropWeights 2 a)) (cubeProb_mono ?_)
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    linarith
  have h2 := cubeProb_nonneg {v : Fin (n - 2) → Bool |
    1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ cubeRademacherSum (dropWeights 2 a) v}
  have h3 := cubeProb_nonneg {v : Fin (n - 2) → Bool |
    1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ ≤ cubeRademacherSum (dropWeights 2 a) v}
  have h4 := cubeProb_nonneg {v : Fin (n - 2) → Bool |
    1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ cubeRademacherSum (dropWeights 2 a) v}
  linarith

private theorem olesz_case_sum3_le_one_of_DP (hDP : DPAssumptions) {n : ℕ} (hn : 3 ≤ n)
    {a : Fin n → ℝ} (ha : IsNormalizedWeights a)
    (hsum3 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  by_cases ha0_le : a ⟨0, by omega⟩ ≤ 3 / 10
  · exact le_trans (le_of_lt hDP.stash_03_1)
      (hDP.D_le_cubeProb_ge (by omega) a ha ha0_le)
  · by_cases ha0_ge : (7 / 10 : ℝ) ≤ a ⟨0, by omega⟩
    · refine olesz_subcase_a1_ge_07_of_DP hDP ha ha0_ge (fun _ ↦ ?_)
      linarith [ha.pos ⟨2, by omega⟩]
    · push Not at ha0_le ha0_ge
      by_cases ha2_le : a ⟨2, by omega⟩ ≤ 325 / 1000
      · set a₁ := a ⟨0, by omega⟩
        set a₂ := a ⟨1, by omega⟩
        have hsq : ∑ i : Fin (n - 2), (dropWeights 2 a i) ^ 2 = 1 - a₁ ^ 2 - a₂ ^ 2 :=
          sum_sq_dropWeights_two (by omega) ha
        have hpos : 0 < 1 - a₁ ^ 2 - a₂ ^ 2 := by
          rw [← hsq]
          exact sum_sq_dropWeights_pos (by omega) ha
        set σ₂ := Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)
        have hσ₂ : 0 < σ₂ := Real.sqrt_pos.mpr hpos
        have hσ₂_sq : σ₂ ^ 2 = 1 - a₁ ^ 2 - a₂ ^ 2 := Real.sq_sqrt hpos.le
        let w : Fin (n - 2) → ℝ := fun i ↦ dropWeights 2 a i / σ₂
        have hw : IsNormalizedWeights w :=
          isNormalizedWeights_rescaled_dropWeights ha hσ₂ (by rw [hsq, hσ₂_sq])
        set α := min (1 - a₁ - a₂) (min a₂ (325 / 1000))
        have hw0 : w ⟨0, by omega⟩ ≤ α / σ₂ := by
          have ha2_le_α : dropWeights 2 a ⟨0, by omega⟩ ≤ α := by
            rw [dropWeights_apply]
            change a ⟨2, by omega⟩ ≤ α
            refine le_min (by linarith) (le_min ?_ ha2_le)
            exact ha.antitone (Fin.mk_le_mk.mpr (by omega))
          exact div_le_div_of_nonneg_right ha2_le_α hσ₂.le
        have hterm : ∀ t : ℝ,
            hDP.D (α / σ₂) (t / σ₂) ≤
              cubeProb {v : Fin (n - 2) → Bool | t ≤ cubeRademacherSum (dropWeights 2 a) v} := by
          intro t
          calc
            hDP.D (α / σ₂) (t / σ₂)
                ≤ cubeProb {v : Fin (n - 2) → Bool | t / σ₂ < cubeRademacherSum w v} :=
              hDP.D_le_cubeProb_gt (by omega) w hw hw0
            _ = cubeProb {v : Fin (n - 2) → Bool | t < cubeRademacherSum (dropWeights 2 a) v} :=
              cubeProb_gt_rescaled_dropWeights hσ₂ t
            _ ≤ cubeProb {v : Fin (n - 2) → Bool | t ≤ cubeRademacherSum (dropWeights 2 a) v} :=
              cubeProb_gt_le_ge _ _
        have hmesh := hDP.mesh_0325 (a₁ := a₁) (a₂ := a₂) (le_of_lt ha0_le) (le_of_lt ha0_ge)
          (ha.pos ⟨1, by omega⟩)
          (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
          (by linarith [ha.pos ⟨2, by omega⟩])
        rw [cubeProb_ge_elim_two (by omega) a 1]
        have t1 := hterm (1 - a₁ - a₂)
        have t2 := hterm (1 - a₁ + a₂)
        have t3 := hterm (1 + a₁ - a₂)
        have t4 := hterm (1 + a₁ + a₂)
        change (3 / 32 : ℝ) ≤ (1 / 4 : ℝ) *
          (hDP.D (α / σ₂) ((1 - a₁ - a₂) / σ₂) + hDP.D (α / σ₂) ((1 - a₁ + a₂) / σ₂) +
           hDP.D (α / σ₂) ((1 + a₁ - a₂) / σ₂) + hDP.D (α / σ₂) ((1 + a₁ + a₂) / σ₂)) at hmesh
        change (3 / 32 : ℝ) ≤ (1 / 4 : ℝ) *
          (cubeProb {v | 1 - a₁ - a₂ ≤ cubeRademacherSum (dropWeights 2 a) v} +
           cubeProb {v | 1 - a₁ + a₂ ≤ cubeRademacherSum (dropWeights 2 a) v} +
           cubeProb {v | 1 + a₁ - a₂ ≤ cubeRademacherSum (dropWeights 2 a) v} +
           cubeProb {v | 1 + a₁ + a₂ ≤ cubeRademacherSum (dropWeights 2 a) v})
        linarith
      · push Not at ha2_le
        have hn4 : 4 ≤ n := by
          by_contra hlt4
          have hn3 : n = 3 := by omega
          subst hn3
          have hsumsq : a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 + a ⟨2, by omega⟩ ^ 2 = 1 := by
            simpa [Fin.sum_univ_three] using ha.sum_sq
          have ha1_ge : (325 / 1000 : ℝ) ≤ a ⟨1, by omega⟩ :=
            le_trans (le_of_lt ha2_le) (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
          have ha0_ub : a ⟨0, by omega⟩ ≤ 35 / 100 := by linarith
          have ha1_ub : a ⟨1, by omega⟩ ≤ 35 / 100 :=
            le_trans (ha.antitone (Fin.mk_le_mk.mpr (by omega))) ha0_ub
          have ha2_ub : a ⟨2, by omega⟩ ≤ 35 / 100 :=
            le_trans (ha.antitone (Fin.mk_le_mk.mpr (by omega))) ha0_ub
          have hp0 := ha.pos ⟨0, by omega⟩
          have hp1 := ha.pos ⟨1, by omega⟩
          have hp2 := ha.pos ⟨2, by omega⟩
          nlinarith
        have hA : InHardFamilyA hn4 a :=
          (inHardFamilyA_iff hn4 a).mpr ⟨ha, hsum3, le_of_lt ha2_le⟩
        exact cubeProb_ge_one_of_inHardFamilyA_of_D hA hDP.D
          (fun hm w hw _ _ hα ↦ hDP.D_le_cubeProb_ge hm w hw hα)
          hDP.threeClasses_A1 hDP.threeClasses_A2 hDP.threeClasses_A3

private theorem olesz_case_sum3_gt_one_subcase_424_of_DP (hDP : DPAssumptions) {n : ℕ}
    (hn : 4 ≤ n) {a : Fin n → ℝ} (ha : IsNormalizedWeights a)
    (h12 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1)
    (h123 : 1 < a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩)
    (ha4_lb : 1 - a ⟨0, by omega⟩ - a ⟨2, by omega⟩ ≤ a ⟨3, by omega⟩)
    (hbranch :
      (a ⟨3, by omega⟩ ≤ a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - 1 ∨
        1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ a ⟨3, by omega⟩) ∨
      max (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨3, by omega⟩)
        (a ⟨3, by omega⟩ - (a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - 1)) ≤
        (35 / 100 : ℝ) *
          Real.sqrt (1 - a ⟨0, by omega⟩ ^ 2 - a ⟨1, by omega⟩ ^ 2 -
            a ⟨2, by omega⟩ ^ 2 - a ⟨3, by omega⟩ ^ 2)) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  set a₁ := a ⟨0, by omega⟩
  set a₂ := a ⟨1, by omega⟩
  set a₃ := a ⟨2, by omega⟩
  set a₄ := a ⟨3, by omega⟩
  set L₁ := a₁ + a₂ + a₃ - 1
  set L₂ := 1 - a₁ - a₂ + a₃
  set L₃ := 1 - a₁ + a₂ - a₃
  set L₄ := 1 + a₁ - a₂ - a₃
  set b : Fin (n - 3) → ℝ := dropWeights 3 a
  set b' : Fin (n - 3 - 1) → ℝ := dropWeights 1 b
  have hb0 : b ⟨0, by omega⟩ = a₄ := dropWeights_apply 3 a ⟨0, by omega⟩
  have hL₁_pos : 0 < L₁ := by linarith
  have hL₁_lt_L₂ : L₁ < L₂ := by linarith
  refine cubeProb_ge_one_of_three_step_interval_le (by omega) a
    (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
    (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
    h12 h123 ?_
  have hsym_Ioo : ∀ x : ℝ, |(-x)| ∈ Set.Ioo L₁ L₂ ↔ |x| ∈ Set.Ioo L₁ L₂ := fun x ↦ by
    simp [abs_neg]
  have hsym_L₃ : ∀ x : ℝ, L₃ ≤ |(-x)| ↔ L₃ ≤ |x| := fun x ↦ by simp [abs_neg]
  have hIoo_eq :
      cubeProb {v : Fin (n - 3) → Bool | |cubeRademacherSum b v| ∈ Set.Ioo L₁ L₂} =
        cubeProb {u : Fin (n - 3 - 1) → Bool |
          |a₄ + cubeRademacherSum b' u| ∈ Set.Ioo L₁ L₂} := by
    have h := cubeProb_elim_one_symm (by omega) b (S := {x | |x| ∈ Set.Ioo L₁ L₂}) hsym_Ioo
    rw [hb0] at h
    exact h
  have hL₃_eq :
      cubeProb {v : Fin (n - 3) → Bool | L₃ ≤ |cubeRademacherSum b v|} =
        cubeProb {u : Fin (n - 3 - 1) → Bool | L₃ ≤ |a₄ + cubeRademacherSum b' u|} := by
    have h := cubeProb_elim_one_symm (by omega) b (S := {x | L₃ ≤ |x|}) hsym_L₃
    rw [hb0] at h
    exact h
  have hsplit :
      cubeProb {u : Fin (n - 3 - 1) → Bool |
        |a₄ + cubeRademacherSum b' u| ∈ Set.Ioo L₁ L₂} ≤
      cubeProb {u : Fin (n - 3 - 1) → Bool |
        a₄ + cubeRademacherSum b' u ∈ Set.Ioo L₁ L₂} +
      cubeProb {u : Fin (n - 3 - 1) → Bool |
        a₄ + cubeRademacherSum b' u ∈ Set.Ioo (-L₂) (-L₁)} := by
    refine le_trans (cubeProb_mono ?_) (cubeProb_union_le _ _)
    intro u hu
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hu
    rcases le_or_gt 0 (a₄ + cubeRademacherSum b' u) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at hu
      exact Or.inl hu
    · rw [abs_of_neg hneg] at hu
      exact Or.inr ⟨by linarith, by linarith⟩
  have hneg_le_L₃ :
      cubeProb {u : Fin (n - 3 - 1) → Bool |
        a₄ + cubeRademacherSum b' u ∈ Set.Ioo (-L₂) (-L₁)} ≤
      cubeProb {u : Fin (n - 3 - 1) → Bool | L₃ ≤ |a₄ + cubeRademacherSum b' u|} := by
    calc
      cubeProb {u : Fin (n - 3 - 1) → Bool |
          a₄ + cubeRademacherSum b' u ∈ Set.Ioo (-L₂) (-L₁)}
          ≤ cubeProb {u : Fin (n - 3 - 1) → Bool | cubeRademacherSum b' u < -(L₁ + a₄)} := by
        refine cubeProb_mono fun u hu ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hu ⊢
        linarith
      _ = cubeProb {u : Fin (n - 3 - 1) → Bool | L₁ + a₄ < cubeRademacherSum b' u} :=
        cubeProb_lt_neg_eq b' (L₁ + a₄)
      _ ≤ cubeProb {u : Fin (n - 3 - 1) → Bool | L₃ < a₄ + cubeRademacherSum b' u} := by
        refine cubeProb_mono fun u hu ↦ ?_
        simp only [Set.mem_ofPred_eq] at hu ⊢
        linarith
      _ ≤ cubeProb {u : Fin (n - 3 - 1) → Bool | L₃ ≤ |a₄ + cubeRademacherSum b' u|} := by
        refine cubeProb_mono fun u hu ↦ ?_
        simp only [Set.mem_ofPred_eq] at hu ⊢
        exact le_trans (le_of_lt hu) (le_abs_self _)
  have hpos_le_half :
      cubeProb {u : Fin (n - 3 - 1) → Bool |
        a₄ + cubeRademacherSum b' u ∈ Set.Ioo L₁ L₂} ≤ 1 / 2 := by
    rcases hbranch with (hle | hge) | hmax
    · refine le_trans (cubeProb_mono ?_) (cubeProb_pos_le_half b')
      intro u hu
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hu ⊢
      linarith
    · calc
        cubeProb {u : Fin (n - 3 - 1) → Bool |
            a₄ + cubeRademacherSum b' u ∈ Set.Ioo L₁ L₂}
            ≤ cubeProb {u : Fin (n - 3 - 1) → Bool | cubeRademacherSum b' u < -0} := by
          refine cubeProb_mono fun u hu ↦ ?_
          simp only [Set.mem_ofPred_eq, Set.mem_Ioo] at hu ⊢
          linarith
        _ = cubeProb {u : Fin (n - 3 - 1) → Bool | 0 < cubeRademacherSum b' u} :=
          cubeProb_lt_neg_eq b' 0
        _ ≤ 1 / 2 := cubeProb_pos_le_half b'
    · set σ₄ := Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2)
      have hσ₄ : 0 < σ₄ := by
        have h1 : L₂ - a₄ ≤ max (L₂ - a₄) (a₄ - L₁) := le_max_left _ _
        have h2 : a₄ - L₁ ≤ max (L₂ - a₄) (a₄ - L₁) := le_max_right _ _
        linarith
      have hsq_b' : ∑ i : Fin (n - 3 - 1), (b' i) ^ 2 = 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2 := by
        rw [sum_sq_dropWeights 1 (by omega) b, sum_sq_dropWeights_three (by omega) ha,
          Fin.sum_univ_one, takeWeights_apply]
        have hb0' : b ⟨(0 : Fin 1).1, by omega⟩ = a₄ := hb0
        rw [hb0']
      have hσ₄_sq : σ₄ ^ 2 = 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2 := by
        have hnonneg : 0 ≤ 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2 := by
          rw [← hsq_b']
          exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        exact Real.sq_sqrt hnonneg
      let w' : Fin (n - 3 - 1) → ℝ := fun i ↦ b' i / σ₄
      have hw' : IsNormalizedWeights w' := by
        rw [isNormalizedWeights_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij
          refine div_le_div_of_nonneg_right ?_ hσ₄.le
          simp only [b', b, dropWeights_apply]
          exact ha.antitone (Fin.mk_le_mk.mpr (by omega))
        · intro i
          simp only [w', b', b, dropWeights_apply]
          exact div_pos (ha.pos _) hσ₄
        · have hsum :
              ∑ i : Fin (n - 3 - 1), (b' i / σ₄) ^ 2 =
                (∑ i : Fin (n - 3 - 1), (b' i) ^ 2) / σ₄ ^ 2 := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ div_pow _ _ _
          rw [hsum, hsq_b', ← hσ₄_sq, div_self (ne_of_gt (sq_pos_of_pos hσ₄))]
      have hlow : (1 / 2 : ℝ) ≤
          cubeProb {u : Fin (n - 3 - 1) → Bool |
            (35 / 100 : ℝ) * σ₄ < |cubeRademacherSum b' u|} := by
        rw [← cubeProb_abs_gt_rescaled b' hσ₄ (35 / 100)]
        exact lowther_abs_normalized_of_DP hDP hw'
      have hsub :
          {u : Fin (n - 3 - 1) → Bool | a₄ + cubeRademacherSum b' u ∈ Set.Ioo L₁ L₂} ⊆
            {u : Fin (n - 3 - 1) → Bool |
              (35 / 100 : ℝ) * σ₄ < |cubeRademacherSum b' u|}ᶜ := by
        intro u hu
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_compl_iff, not_lt] at hu ⊢
        have h1 : L₂ - a₄ ≤ (35 / 100 : ℝ) * σ₄ := le_trans (le_max_left _ _) hmax
        have h2 : a₄ - L₁ ≤ (35 / 100 : ℝ) * σ₄ := le_trans (le_max_right _ _) hmax
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hle := cubeProb_mono hsub
      rw [cubeProb_compl] at hle
      linarith
  have hL₄_nn := cubeProb_nonneg {v : Fin (n - 3) → Bool | L₄ ≤ |cubeRademacherSum b v|}
  linarith

private theorem olesz_case_sum3_gt_one_subcase_425_of_DP (hDP : DPAssumptions) {n : ℕ}
    (hn : 4 ≤ n) {a : Fin n → ℝ} (ha : IsNormalizedWeights a)
    (ha0 : a ⟨0, by omega⟩ ≤ 7 / 10)
    (h12 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < 1)
    (h123 : 1 < a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩)
    (hnot424 : ¬ (1 - a ⟨0, by omega⟩ - a ⟨2, by omega⟩ ≤ a ⟨3, by omega⟩ ∧
      ((a ⟨3, by omega⟩ ≤ a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - 1 ∨
        1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ a ⟨3, by omega⟩) ∨
      max (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨3, by omega⟩)
        (a ⟨3, by omega⟩ - (a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - 1)) ≤
        (35 / 100 : ℝ) *
          Real.sqrt (1 - a ⟨0, by omega⟩ ^ 2 - a ⟨1, by omega⟩ ^ 2 -
            a ⟨2, by omega⟩ ^ 2 - a ⟨3, by omega⟩ ^ 2)))) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  set a₁ := a ⟨0, by omega⟩
  set a₂ := a ⟨1, by omega⟩
  set a₃ := a ⟨2, by omega⟩
  set a₄ := a ⟨3, by omega⟩
  set L₁ := a₁ + a₂ + a₃ - 1
  set L₂ := 1 - a₁ - a₂ + a₃
  set L₃ := 1 - a₁ + a₂ - a₃
  set L₄ := 1 + a₁ - a₂ - a₃
  have hsq : ∑ i : Fin (n - 3), (dropWeights 3 a i) ^ 2 = 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 :=
    sum_sq_dropWeights_three (by omega) ha
  have hpos : 0 < 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 := by
    rw [← hsq]
    exact sum_sq_dropWeights_pos (by omega) ha
  set σ₃ := Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)
  have hσ₃ : 0 < σ₃ := Real.sqrt_pos.mpr hpos
  have hσ₃_sq : σ₃ ^ 2 = 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 := Real.sq_sqrt hpos.le
  let w : Fin (n - 3) → ℝ := fun i ↦ dropWeights 3 a i / σ₃
  have hw : IsNormalizedWeights w :=
    isNormalizedWeights_rescaled_dropWeights ha hσ₃ (by rw [hsq, hσ₃_sq])
  have hw0 : w ⟨0, by omega⟩ ≤ a₄ / σ₃ := by
    simp [w, dropWeights_apply, a₄]
  have hsum4 : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 ≤ 1 := by
    have h4 := sum_sq_dropWeights 4 hn a
    have hnn : 0 ≤ ∑ i : Fin (n - 4), (dropWeights 4 a i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [ha.sum_sq, Fin.sum_univ_four, takeWeights_apply, takeWeights_apply,
      takeWeights_apply, takeWeights_apply] at h4
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h4
    change _ = 1 - (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) at h4
    linarith
  have hmesh := hDP.mesh_025 (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄)
    (ha.pos ⟨3, by omega⟩)
    (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
    (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
    (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
    ha0 h12 h123 hsum4 hnot424
  have h2D : ∀ L : ℝ, 0 < L →
      2 * hDP.D (a₄ / σ₃) (L / σ₃) ≤
        cubeProb {v : Fin (n - 3) → Bool | L ≤ |cubeRademacherSum (dropWeights 3 a) v|} := by
    intro L hL
    have hD := hDP.D_le_cubeProb_gt (by omega) w hw hw0 (β := L / σ₃)
    rw [cubeProb_gt_rescaled_dropWeights hσ₃ L] at hD
    have hle := cubeProb_gt_le_ge (dropWeights 3 a) L
    have hhalf := cubeProb_ge_eq_half_abs_ge (dropWeights 3 a) hL
    linarith
  have hL₂_pos : 0 < L₂ := by linarith [ha.pos ⟨2, by omega⟩]
  have hL₃_pos : 0 < L₃ := by
    have := ha.antitone (Fin.mk_le_mk.mpr (show 1 ≤ 2 by omega) :
      (⟨1, by omega⟩ : Fin n) ≤ ⟨2, by omega⟩)
    linarith [ha.pos ⟨2, by omega⟩]
  have hL₄_pos : 0 < L₄ := by
    have h01 := ha.antitone (Fin.mk_le_mk.mpr (show 0 ≤ 1 by omega) :
      (⟨0, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩)
    have h12' := ha.antitone (Fin.mk_le_mk.mpr (show 1 ≤ 2 by omega) :
      (⟨1, by omega⟩ : Fin n) ≤ ⟨2, by omega⟩)
    linarith [ha.pos ⟨2, by omega⟩]
  have hq2 := h2D L₂ hL₂_pos
  have hq3 := h2D L₃ hL₃_pos
  have hq4 := h2D L₄ hL₄_pos
  refine cubeProb_ge_one_of_three_step_interval_le (by omega) a
    (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
    (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
    h12 h123 ?_
  have hIoo_le :
      cubeProb {v : Fin (n - 3) → Bool |
        |cubeRademacherSum (dropWeights 3 a) v| ∈ Set.Ioo L₁ L₂} ≤
      1 - cubeProb {v : Fin (n - 3) → Bool | L₂ ≤ |cubeRademacherSum (dropWeights 3 a) v|} := by
    rw [← cubeProb_compl]
    refine cubeProb_mono fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_compl_iff, not_le] at hv ⊢
    exact hv.2
  linarith

/-- Normalized `3 / 32` closed-tail lower bound `3 / 32 ≤ Pr[X ≥ 1]` for every normalized
Rademacher sum. -/
theorem olesz_normalized_of_DP (hDP : DPAssumptions) {n : ℕ} {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    (3 / 32 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} := by
  have hn : 1 ≤ n := ha.one_le_length
  by_cases hn1 : n = 1
  · subst hn1
    have ha0_eq : a ⟨0, by omega⟩ = 1 := by
      have hsq : a ⟨0, by omega⟩ ^ 2 = 1 := by simpa [Fin.sum_univ_one] using ha.sum_sq
      nlinarith [ha.pos ⟨0, by omega⟩]
    exact olesz_subcase_a1_ge_07_of_DP hDP ha (by linarith) (fun h2 ↦ by omega)
  · by_cases hn2 : n = 2
    · subst hn2
      have hsq : a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 = 1 := by
        simpa [Fin.sum_univ_two] using ha.sum_sq
      have h12 : 1 ≤ a ⟨0, by omega⟩ + a ⟨1, by omega⟩ := by
        nlinarith [ha.pos ⟨0, by omega⟩, ha.pos ⟨1, by omega⟩]
      exact olesz_subcase_a1_add_a2_ge_one (by omega) h12
    · have hn3 : 3 ≤ n := by omega
      by_cases hsum3 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1
      · exact olesz_case_sum3_le_one_of_DP hDP hn3 ha hsum3
      · push Not at hsum3
        by_cases h12 : 1 ≤ a ⟨0, by omega⟩ + a ⟨1, by omega⟩
        · exact olesz_subcase_a1_add_a2_ge_one (by omega) h12
        · push Not at h12
          by_cases ha0 : (7 / 10 : ℝ) ≤ a ⟨0, by omega⟩
          · exact olesz_subcase_a1_ge_07_of_DP hDP ha ha0 (fun _ ↦ le_of_lt h12)
          · push Not at ha0
            have hn4 : 4 ≤ n := by
              by_contra hlt4
              have hn3eq : n = 3 := by omega
              subst hn3eq
              have hsq : a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 +
                  a ⟨2, by omega⟩ ^ 2 = 1 := by
                simpa [Fin.sum_univ_three] using ha.sum_sq
              have h01 := ha.antitone (Fin.mk_le_mk.mpr (show 0 ≤ 1 by omega) :
                (⟨0, by omega⟩ : Fin 3) ≤ ⟨1, by omega⟩)
              have h12' := ha.antitone (Fin.mk_le_mk.mpr (show 1 ≤ 2 by omega) :
                (⟨1, by omega⟩ : Fin 3) ≤ ⟨2, by omega⟩)
              have hp0 := ha.pos ⟨0, by omega⟩
              have hp1 := ha.pos ⟨1, by omega⟩
              have hp2 := ha.pos ⟨2, by omega⟩
              by_cases hhalf : a ⟨0, by omega⟩ ≤ 1 / 2
              · nlinarith
              · nlinarith
            by_cases h424 :
                1 - a ⟨0, by omega⟩ - a ⟨2, by omega⟩ ≤ a ⟨3, by omega⟩ ∧
                ((a ⟨3, by omega⟩ ≤ a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - 1 ∨
                  1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ a ⟨3, by omega⟩) ∨
                max (1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - a ⟨3, by omega⟩)
                  (a ⟨3, by omega⟩ - (a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ - 1)) ≤
                  (35 / 100 : ℝ) *
                    Real.sqrt (1 - a ⟨0, by omega⟩ ^ 2 - a ⟨1, by omega⟩ ^ 2 -
                      a ⟨2, by omega⟩ ^ 2 - a ⟨3, by omega⟩ ^ 2))
            · exact olesz_case_sum3_gt_one_subcase_424_of_DP hDP hn4 ha h12 hsum3 h424.1 h424.2
            · exact olesz_case_sum3_gt_one_subcase_425_of_DP hDP hn4 ha (le_of_lt ha0)
                h12 hsum3 h424

/-- General Rademacher-family closed-tail lower bound `6 / 64 ≤ Pr[X ≥ √Var(X)]`. -/
theorem thm_intro_olesz_of_DP (hDP : DPAssumptions) {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ) :
    (6 / 64 : ℝ) ≤
      P.real {ω | Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) ≤ ∑ i, a i * ε i ω} := by
  by_cases ha : ∃ i, a i ≠ 0
  · rcases ha with ⟨i₀, hi₀⟩
    have hvar : 0 < ∑ i, a i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
    have hσ : 0 < Real.sqrt (∑ i, a i ^ 2) := Real.sqrt_pos.mpr hvar
    rw [hε.variance_sum_eq a]
    have hlaw := hε.measureReal_sum_mem_eq_cubeProb a
      (measurableSet_Ici (a := Real.sqrt (∑ i, a i ^ 2)))
    simp only [Set.mem_Ici] at hlaw
    rw [hlaw]
    obtain ⟨n, b, _, hb, _, heq⟩ := exists_isNormalizedWeights_eq_cubeProb a hvar
    have hset :
        {ω : ι → Bool | Real.sqrt (∑ i, a i ^ 2) ≤ cubeRademacherSum a ω} =
        {ω : ι → Bool | cubeRademacherSum a ω / Real.sqrt (∑ i, a i ^ 2) ∈
          Set.Ici (1 : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, le_div_iff₀ hσ, one_mul]
    rw [hset, heq (Set.Ici (1 : ℝ))]
    have hres := olesz_normalized_of_DP hDP hb
    simp only [Set.mem_Ici]
    linarith
  · push Not at ha
    have hvar0 : variance (fun ω ↦ ∑ i, a i * ε i ω) P = 0 := by
      rw [hε.variance_sum_eq a]
      simp [ha]
    have hset :
        {ω | Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) ≤ ∑ i, a i * ε i ω} =
          Set.univ := by
      ext ω
      rw [hvar0]
      simp [ha]
    have : IsProbabilityMeasure P := ((isRademacherFamily_iff P ε).mp hε).1
    rw [hset, Measure.real_def, measure_univ, ENNReal.toReal_one]
    norm_num

/-! ### Proof of the Sharp `1 / 16` Strict-Tail Lower Bound -/

/-- Strengthened strict-tail bound `1 / 12 ≤ Pr[X > 1]` for normalized Rademacher sums with
`a₀ + a₁ + a₂ ≤ 1`. -/
theorem olesz2_case_sum3_le_one_of_DP (hDP : DPAssumptions) {n : ℕ} (hn : 3 ≤ n)
    {a : Fin n → ℝ} (ha : IsNormalizedWeights a)
    (hsum3 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1) :
    (1 / 12 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 < cubeRademacherSum a ω} := by
  by_cases ha0_le : a ⟨0, by omega⟩ ≤ 4 / 10
  · exact le_trans (le_of_lt hDP.stash_04_1)
      (hDP.D_le_cubeProb_gt (by omega) a ha ha0_le)
  · by_cases ha0_ge : (6 / 10 : ℝ) ≤ a ⟨0, by omega⟩
    · have hsum12 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≤ 1 := by
        linarith [ha.pos ⟨2, by omega⟩]
      have hsq : ∑ i : Fin (n - 1), (dropWeights 1 a i) ^ 2 = 1 - a ⟨0, by omega⟩ ^ 2 :=
        sum_sq_dropWeights_one (by omega) ha
      have hpos : 0 < 1 - a ⟨0, by omega⟩ ^ 2 := by
        rw [← hsq]
        exact sum_sq_dropWeights_pos (by omega) ha
      have ha0_lt : a ⟨0, by omega⟩ < 1 := by
        have : a ⟨0, by omega⟩ ^ 2 < 1 := by linarith
        nlinarith [ha.pos ⟨0, by omega⟩]
      set σ₁ := Real.sqrt (1 - a ⟨0, by omega⟩ ^ 2)
      have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hpos
      have hσ₁_sq : σ₁ ^ 2 = 1 - a ⟨0, by omega⟩ ^ 2 := Real.sq_sqrt hpos.le
      have hratio : (1 - a ⟨0, by omega⟩) / σ₁ ≤ 1 / 2 := by
        have hlhs : 0 ≤ (1 - a ⟨0, by omega⟩) / σ₁ := div_nonneg (by linarith) hσ₁.le
        rw [← sq_le_sq₀ hlhs (by norm_num), div_pow, hσ₁_sq, div_le_iff₀ hpos]
        nlinarith
      let w : Fin (n - 1) → ℝ := fun i ↦ dropWeights 1 a i / σ₁
      have hw : IsNormalizedWeights w :=
        isNormalizedWeights_rescaled_dropWeights ha hσ₁ (by rw [hsq, hσ₁_sq])
      have hw0 : w ⟨0, by omega⟩ ≤ 1 / 2 := by
        have hle : dropWeights 1 a ⟨0, by omega⟩ ≤ 1 - a ⟨0, by omega⟩ := by
          rw [dropWeights_apply]
          change a ⟨1, by omega⟩ ≤ 1 - a ⟨0, by omega⟩
          linarith
        exact le_trans (div_le_div_of_nonneg_right hle hσ₁.le) hratio
      have htail :
          (1 / 6 : ℝ) ≤ cubeProb {v : Fin (n - 1) → Bool |
            1 - a ⟨0, by omega⟩ < cubeRademacherSum (dropWeights 1 a) v} := by
        calc
          (1 / 6 : ℝ) ≤ hDP.D (1 / 2) (1 / 2) := le_of_lt hDP.stash_05_05
          _ ≤ cubeProb {v | (1 / 2 : ℝ) < cubeRademacherSum w v} :=
            hDP.D_le_cubeProb_gt (by omega) w hw hw0
          _ ≤ cubeProb {v | (1 - a ⟨0, by omega⟩) / σ₁ < cubeRademacherSum w v} := by
            refine cubeProb_mono fun _ hv ↦ ?_
            simp only [Set.mem_ofPred_eq] at hv ⊢
            exact lt_of_le_of_lt hratio hv
          _ = cubeProb {v | 1 - a ⟨0, by omega⟩ < cubeRademacherSum (dropWeights 1 a) v} :=
            cubeProb_gt_rescaled_dropWeights hσ₁ (1 - a ⟨0, by omega⟩)
      rw [cubeProb_gt_elim_one (by omega) a 1]
      linarith [cubeProb_nonneg {v : Fin (n - 1) → Bool |
        1 + a ⟨0, by omega⟩ < cubeRademacherSum (dropWeights 1 a) v}]
    · push Not at ha0_le ha0_ge
      set a₁ := a ⟨0, by omega⟩
      set a₂ := a ⟨1, by omega⟩
      have hsq : ∑ i : Fin (n - 2), (dropWeights 2 a i) ^ 2 = 1 - a₁ ^ 2 - a₂ ^ 2 :=
        sum_sq_dropWeights_two (by omega) ha
      have hpos : 0 < 1 - a₁ ^ 2 - a₂ ^ 2 := by
        rw [← hsq]
        exact sum_sq_dropWeights_pos (by omega) ha
      set σ₂ := Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)
      have hσ₂ : 0 < σ₂ := Real.sqrt_pos.mpr hpos
      have hσ₂_sq : σ₂ ^ 2 = 1 - a₁ ^ 2 - a₂ ^ 2 := Real.sq_sqrt hpos.le
      let w : Fin (n - 2) → ℝ := fun i ↦ dropWeights 2 a i / σ₂
      have hw : IsNormalizedWeights w :=
        isNormalizedWeights_rescaled_dropWeights ha hσ₂ (by rw [hsq, hσ₂_sq])
      set α := min a₂ (1 - a₁ - a₂)
      have hw0 : w ⟨0, by omega⟩ ≤ α / σ₂ := by
        have ha2_le_α : dropWeights 2 a ⟨0, by omega⟩ ≤ α := by
          rw [dropWeights_apply]
          change a ⟨2, by omega⟩ ≤ α
          exact le_min (ha.antitone (Fin.mk_le_mk.mpr (by omega))) (by linarith)
        exact div_le_div_of_nonneg_right ha2_le_α hσ₂.le
      have hterm : ∀ t : ℝ,
          hDP.D (α / σ₂) (t / σ₂) ≤
            cubeProb {v : Fin (n - 2) → Bool | t < cubeRademacherSum (dropWeights 2 a) v} := by
        intro t
        calc
          hDP.D (α / σ₂) (t / σ₂)
              ≤ cubeProb {v : Fin (n - 2) → Bool | t / σ₂ < cubeRademacherSum w v} :=
            hDP.D_le_cubeProb_gt (by omega) w hw hw0
          _ = cubeProb {v : Fin (n - 2) → Bool | t < cubeRademacherSum (dropWeights 2 a) v} :=
            cubeProb_gt_rescaled_dropWeights hσ₂ t
      have hmesh := hDP.mesh_16 (a₁ := a₁) (a₂ := a₂) (le_of_lt ha0_le) (le_of_lt ha0_ge)
        (ha.pos ⟨1, by omega⟩)
        (ha.antitone (Fin.mk_le_mk.mpr (by omega)))
        (by linarith [ha.pos ⟨2, by omega⟩])
      rw [cubeProb_gt_elim_two (by omega) a 1]
      have t1 := hterm (1 - a₁ - a₂)
      have t2 := hterm (1 - a₁ + a₂)
      have t3 := hterm (1 + a₁ - a₂)
      have t4 := hterm (1 + a₁ + a₂)
      change (1 / 12 : ℝ) ≤ (1 / 4 : ℝ) *
        (hDP.D (α / σ₂) ((1 - a₁ - a₂) / σ₂) + hDP.D (α / σ₂) ((1 - a₁ + a₂) / σ₂) +
         hDP.D (α / σ₂) ((1 + a₁ - a₂) / σ₂) + hDP.D (α / σ₂) ((1 + a₁ + a₂) / σ₂)) at hmesh
      change (1 / 12 : ℝ) ≤ (1 / 4 : ℝ) *
        (cubeProb {v | 1 - a₁ - a₂ < cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | 1 - a₁ + a₂ < cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | 1 + a₁ - a₂ < cubeRademacherSum (dropWeights 2 a) v} +
         cubeProb {v | 1 + a₁ + a₂ < cubeRademacherSum (dropWeights 2 a) v})
      linarith

/-- Normalized strict-tail lower bound `1 / 16 ≤ Pr[X > 1]` for every normalized Rademacher
sum with at least two nonzero weights. -/
theorem olesz2_normalized_of_DP (hDP : DPAssumptions) {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : IsNormalizedWeights a) :
    (1 / 16 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 < cubeRademacherSum a ω} := by
  by_cases hn2 : n = 2
  · subst hn2
    have hsq : a ⟨0, by omega⟩ ^ 2 + a ⟨1, by omega⟩ ^ 2 = 1 := by
      simpa [Fin.sum_univ_two] using ha.sum_sq
    have h12 : 1 < a ⟨0, by omega⟩ + a ⟨1, by omega⟩ := by
      nlinarith [ha.pos ⟨0, by omega⟩, ha.pos ⟨1, by omega⟩]
    rw [cubeProb_gt_elim_two (by omega) a 1]
    have hfirst :
        cubeProb {v : Fin 0 → Bool |
          1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ < cubeRademacherSum (dropWeights 2 a) v} = 1 := by
      have hset :
          {v : Fin 0 → Bool |
            1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ < cubeRademacherSum (dropWeights 2 a) v} =
            Set.univ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, cubeRademacherSum_apply]
        have hzero : ∑ i : Fin 0, dropWeights 2 a i * boolSign (v i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
        linarith
      rw [hset, cubeProb_univ]
    have h2 := cubeProb_nonneg {v : Fin 0 → Bool |
      1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < cubeRademacherSum (dropWeights 2 a) v}
    have h3 := cubeProb_nonneg {v : Fin 0 → Bool |
      1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ < cubeRademacherSum (dropWeights 2 a) v}
    have h4 := cubeProb_nonneg {v : Fin 0 → Bool |
      1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ < cubeRademacherSum (dropWeights 2 a) v}
    linarith
  · have hn3 : 3 ≤ n := by omega
    by_cases hsum3 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ 1
    · linarith [olesz2_case_sum3_le_one_of_DP hDP hn3 ha hsum3]
    · push Not at hsum3
      rw [cubeProb_gt_elim_three hn3 a 1]
      have hfirst :
          (1 / 2 : ℝ) ≤ cubeProb {v : Fin (n - 3) → Bool |
            1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ <
              cubeRademacherSum (dropWeights 3 a) v} := by
        refine le_trans (half_le_cubeProb_nonneg (dropWeights 3 a)) (cubeProb_mono ?_)
        intro v hv
        simp only [Set.mem_ofPred_eq] at hv ⊢
        linarith
      have h2 := cubeProb_nonneg {v : Fin (n - 3) → Bool |
        1 - a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ <
          cubeRademacherSum (dropWeights 3 a) v}
      have h3 := cubeProb_nonneg {v : Fin (n - 3) → Bool |
        1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ <
          cubeRademacherSum (dropWeights 3 a) v}
      have h4 := cubeProb_nonneg {v : Fin (n - 3) → Bool |
        1 - a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ <
          cubeRademacherSum (dropWeights 3 a) v}
      have h5 := cubeProb_nonneg {v : Fin (n - 3) → Bool |
        1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ - a ⟨2, by omega⟩ <
          cubeRademacherSum (dropWeights 3 a) v}
      have h6 := cubeProb_nonneg {v : Fin (n - 3) → Bool |
        1 + a ⟨0, by omega⟩ - a ⟨1, by omega⟩ + a ⟨2, by omega⟩ <
          cubeRademacherSum (dropWeights 3 a) v}
      have h7 := cubeProb_nonneg {v : Fin (n - 3) → Bool |
        1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ - a ⟨2, by omega⟩ <
          cubeRademacherSum (dropWeights 3 a) v}
      have h8 := cubeProb_nonneg {v : Fin (n - 3) → Bool |
        1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ <
          cubeRademacherSum (dropWeights 3 a) v}
      linarith

/-- General Rademacher-family sharp strict-tail lower bound `1 / 16 ≤ Pr[X > √Var(X)]` when
at least two weights are nonzero. -/
theorem thm_intro_olesz2_of_DP (hDP : DPAssumptions) {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ} (hε : IsRademacherFamily P ε) (a : ι → ℝ)
    (h2 : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0) :
    (1 / 16 : ℝ) ≤
      P.real {ω | Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) < ∑ i, a i * ε i ω} := by
  rcases h2 with ⟨i₀, j₀, hij, hi₀, hj₀⟩
  have hvar : 0 < ∑ i, a i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  have hσ : 0 < Real.sqrt (∑ i, a i ^ 2) := Real.sqrt_pos.mpr hvar
  rw [hε.variance_sum_eq a]
  have hlaw := hε.measureReal_sum_mem_eq_cubeProb a
    (measurableSet_Ioi (a := Real.sqrt (∑ i, a i ^ 2)))
  simp only [Set.mem_Ioi] at hlaw
  rw [hlaw]
  obtain ⟨n, b, _, hb, h2_imp, heq⟩ := exists_isNormalizedWeights_eq_cubeProb a hvar
  have hset :
      {ω : ι → Bool | Real.sqrt (∑ i, a i ^ 2) < cubeRademacherSum a ω} =
      {ω : ι → Bool | cubeRademacherSum a ω / Real.sqrt (∑ i, a i ^ 2) ∈
        Set.Ioi (1 : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_div_iff₀ hσ, one_mul]
  rw [hset, heq (Set.Ioi (1 : ℝ))]
  exact olesz2_normalized_of_DP hDP (h2_imp ⟨i₀, j₀, hij, hi₀, hj₀⟩) hb

/-- Indexed `Fin n` specialization of the strict-tail bound `1 / 16 ≤ Pr[X > √Var(X)]` under
`0 < a₀` and `0 < a₁`. -/
theorem thm_intro_olesz2_fin_of_DP (hDP : DPAssumptions) {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 2 ≤ n) {P : Measure Ω} {ε : Fin n → Ω → ℝ} (hε : IsRademacherFamily P ε)
    (a : Fin n → ℝ) (ha₀ : 0 < a ⟨0, by omega⟩) (ha₁ : 0 < a ⟨1, by omega⟩) :
    (1 / 16 : ℝ) ≤
      P.real {ω | Real.sqrt (variance (fun ω ↦ ∑ i, a i * ε i ω) P) < ∑ i, a i * ε i ω} :=
  thm_intro_olesz2_of_DP hDP hε a
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, ne_of_gt ha₀, ne_of_gt ha₁⟩

/-! ### Near-Extremal `7 / 64` Bounds on `F₁(10⁻⁹)` and `F₂(10⁻⁹)` -/

/-- Near-extremal lower bound `7 / 64 ≤ Pr[X ≥ 1]` for all weight vectors in `F₁(10⁻⁹)`. -/
theorem prop_firstpart_of_DP (hDP : DPAssumptions) {n : ℕ} {a : Fin n → ℝ}
    (hF1 : InFamilyF1 (1 / 10 ^ 9) a) :
    (7 / 64 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} :=
  prop_firstpart_of_D hF1
    (fun hm w hw h0 ↦ lt_of_lt_of_le hDP.stash_034_142 (hDP.D_le_cubeProb_gt hm w hw h0))
    (fun hm w hw h0 ↦ lt_of_lt_of_le hDP.stash_043_142 (hDP.D_le_cubeProb_gt hm w hw h0))
    (fun _ _ hw ↦ olesz_normalized_of_DP hDP hw)

/-- Near-extremal lower bound `7 / 64 ≤ Pr[X ≥ 1]` for all weight vectors in `F₂(10⁻⁹)`. -/
theorem prop_secondpart_of_DP (hDP : DPAssumptions) {n : ℕ} {a : Fin n → ℝ}
    (hF2 : InFamilyF2 (1 / 10 ^ 9) a) :
    (7 / 64 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} :=
  prop_secondpart_of_D
    (fun hm w hw h0 ↦ le_trans hDP.stash_051_101 (hDP.D_le_cubeProb_gt hm w hw h0))
    hF2

/-- Combined near-extremal lower bound `7 / 64 ≤ Pr[X ≥ 1]` for all weight vectors in
`F₁(10⁻⁹) ∪ F₂(10⁻⁹)`. -/
theorem prop_combinedprops_of_DP (hDP : DPAssumptions) {n : ℕ} {a : Fin n → ℝ}
    (hF : InFamilyF1 (1 / 10 ^ 9) a ∨ InFamilyF2 (1 / 10 ^ 9) a) :
    (7 / 64 : ℝ) ≤ cubeProb {ω : Fin n → Bool | 1 ≤ cubeRademacherSum a ω} :=
  hF.elim (prop_firstpart_of_DP hDP) (prop_secondpart_of_DP hDP)

end Papers.arxiv_2104_10005
