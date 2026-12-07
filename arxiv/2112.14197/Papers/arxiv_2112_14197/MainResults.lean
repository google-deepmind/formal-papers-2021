module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.Defs
public import Papers.arxiv_2112_14197.TernaryBound
public import Papers.arxiv_2112_14197.TernaryCount
public import Papers.arxiv_2112_14197.BoostingChain
public import Papers.arxiv_2112_14197.TablesAndExamples
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Real

/-!
# Main Theorems and Non-Vacuity Witnesses (`arXiv:2112.14197v3`)

Collects the top-level main results of Dudek–Grytczuk–Ruciński, *Long twins in random words*
(`arXiv:2112.14197v3`), combining the Table 3 (`TernaryCount`) certification `ρ₁₄ > 0.4119` with the
block-slicing bound (`TernaryBound`) and iterated boosting chain (`BoostingChain`), together with
standing-hypothesis non-vacuity witnesses:

1. **Theorem 1.1**:
   - `theorem_04_exp_div_log`: `P(t(W_3(n)) ≥ 0.411 n) ≥ 1 - exp(-c * n / log n)` (`c > 0`).
   - `theorem_04_exp`: `P(t(W_3(n)) ≥ 0.411 n) ≥ 1 - exp(-c * n)` (`c > 0`).
   - `theorem_04_isLittleO`: `1 - P(t(W_3(n)) ≥ 0.411 n) = o(n^(-k/2))` for every `k : ℕ`.
2. **Theorem 1.2**:
   - `theorem_main1`: for every `k ≥ 3`, `t(W_k(n)) ≥ (1.64 * k / (k + 1)) * (n / k)` a.a.s.
3. **Theorem 1.3**:
   - `theorem_main2_sub_isLittleO`: additive `- o(n)` complement to `BoostingChain.theorem_main2`
     and `BoostingChain.theorem_main2_isLittleO`.
4. **Non-vacuity witnesses**:
   - `nonvacuity_word_twins_and_measures`: genuine non-degenerate word witnesses (`n = 12, 27, 30`)
     and probability measures (`uniformWordMeasure`, `fixedCountWordMeasure`).
   - `nonvacuity_boosting_hypotheses`: concrete balanced count-vector sequence satisfying all
     standing hypotheses of `boosting_lemma` and `iterated_uniform_boost`.

## Source correspondence

- `main.tex` (`arXiv:2112.14197v3`), Section 1 (`Our results`,
  `Multiple twins`), Section 2, Section 3.3, Section 5.
-/

public section

namespace Papers.arxiv_2112_14197

open Finset Filter MeasureTheory
open scoped Asymptotics Topology

/-! ### 1. Theorem 1.1 -/

/-- **Theorem 1.1 (`\label{thm:0.4}`, paper form)**: there exists `c > 0` such that eventually
`1 - exp(-c * n / log n) ≤ P(t(W_3(n)) ≥ 0.411 * n)`. -/
theorem theorem_04_exp_div_log :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      1 - Real.exp (-c * (n : ℝ) / Real.log (n : ℝ)) ≤
        (uniformWordMeasure n 3 (by decide)).real
          {w : Fin n → Fin 3 | 0.411 * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)} :=
  uniformWordMeasure_ternary_block_exp_div_log 14 (by decide) 0.411 rho14_gt_0411

/-- **Theorem 1.1 (`\label{thm:0.4}`, exponential form)**: there exists `c > 0` such that
eventually `1 - exp(-c * n) ≤ P(t(W_3(n)) ≥ 0.411 * n)`. -/
theorem theorem_04_exp :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      1 - Real.exp (-c * (n : ℝ)) ≤
        (uniformWordMeasure n 3 (by decide)).real
          {w : Fin n → Fin 3 | 0.411 * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)} :=
  uniformWordMeasure_ternary_block_exp 14 (by decide) 0.411 rho14_gt_0411

/-- **Theorem 1.1 (`\label{thm:0.4}`, `o(n^(-k/2))` decay)**: for every `k : ℕ`,
`1 - P(t(W_3(n)) ≥ 0.411 * n) = o(n^(-k/2))`. -/
theorem theorem_04_isLittleO (k : ℕ) :
    (fun n : ℕ ↦ 1 - (uniformWordMeasure n 3 (by decide)).real
      {w : Fin n → Fin 3 | 0.411 * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)}) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / 2) :=
  uniformWordMeasure_ternary_block_isLittleO 14 (by decide) 0.411 rho14_gt_0411 k

/-! ### 2. Theorem 1.2 and Theorem 1.3 -/

/-- **Theorem 1.2**: for every alphabet size `k ≥ 3`,
`t(W_k(n)) ≥ (1.64 * k / (k + 1)) * (n / k)` holds asymptotically almost surely. -/
theorem theorem_main1 {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
      {w | (1.64 * (k : ℝ) / ((k : ℝ) + 1)) * ((n : ℝ) / k) ≤ (maxTwinLen 2 w : ℝ)})
      atTop (𝓝 1) :=
  theorem_main1_of_ternary hk
    (by simpa only [show (-((3 : ℕ) : ℝ) / 2) = (-3 / 2 : ℝ) by norm_num] using
      theorem_04_isLittleO 3)

/-- **Theorem 1.3 (`\label{main2}`, additive `- o(n)` form)**: for every `r ≥ 3` and `k > r`,
there exists `err = o(n)` such that `t^{(r)}(W_k(n)) ≥ piProd r k * (n / k) - err n` a.a.s. -/
theorem theorem_main2_sub_isLittleO {r k : ℕ} (hr : 3 ≤ r) (hk : r < k) :
    ∃ err : ℕ → ℝ, err =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto (fun n ↦ (uniformWordMeasure n k (by omega)).real
        {w | piProd r k * ((n : ℝ) / k) - err n ≤ (maxTwinLen r w : ℝ)})
        atTop (𝓝 1) := by
  obtain ⟨η, hη, htend⟩ := theorem_main2_isLittleO hr hk
  let err : ℕ → ℝ := fun n ↦ piProd r k * ((n : ℝ) / k) * η n
  refine ⟨err, ?_, ?_⟩
  · have hlin : (fun n : ℕ ↦ piProd r k * ((n : ℝ) / k)) =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
      refine Asymptotics.IsBigO.of_bound (|piProd r k| / k)
        (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [show piProd r k * ((n : ℝ) / k) = (piProd r k / k) * (n : ℝ) by ring,
        norm_mul, norm_div, Real.norm_eq_abs,
        show ‖(k : ℝ)‖ = (k : ℝ) from Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa only [err, mul_one] using hlin.mul_isLittleO hη
  · refine htend.congr fun n ↦ congrArg _ ?_
    ext w
    simp only [Set.mem_ofPred_eq, err]
    have halg : piProd r k * ((n : ℝ) / k) * (1 - η n) =
        piProd r k * ((n : ℝ) / k) - piProd r k * ((n : ℝ) / k) * η n := by ring
    rw [halg]

/-! ### 3. Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness for deterministic twin families, shuffle squares, squares, and both
random-word probability models (`uniformWordMeasure`, `fixedCountWordMeasure`). -/
theorem nonvacuity_word_twins_and_measures :
    ∃ (w3 : Fin 27 → Fin 3) (w4 : Fin 30 → Fin 4) (ws wsq : Fin 12 → Fin 3)
      (M : Fin 3 → ℕ) (hsum : ∑ c : Fin 3, M c = 27),
      5 ≤ maxTwinLen 3 w3 ∧
      6 ≤ maxTwinLen 3 w4 ∧
      IsShuffleSquare ws 3 ∧
      IsSquare wsq 3 ∧
      IsProbabilityMeasure (uniformWordMeasure 27 3 (by decide)) ∧
      IsProbabilityMeasure (fixedCountWordMeasure M hsum) := by
  let M : Fin 3 → ℕ := ![9, 9, 9]
  have hsum : ∑ c : Fin 3, M c = 27 := by decide
  refine ⟨ternary27Word, quaternary30Word, sec5ShuffleWord, sec5SquareWord, M, hsum,
    le_maxTwinLen (by decide) ternary27Word_hasRTwins,
    le_maxTwinLen (by decide) quaternary30Word_hasRTwins,
    sec5ShuffleWord_isShuffleSquare, sec5SquareWord_isSquare,
    isProbabilityMeasure_uniformWordMeasure (by decide),
    isProbabilityMeasure_fixedCountWordMeasure M hsum⟩

/-- Non-vacuity witness showing that the standing hypotheses of `boosting_lemma` and
`iterated_uniform_boost` are jointly satisfied on a genuine balanced sequence
`M : ℕ → Fin 4 → ℕ` together with the certified `0.411` ternary tail bound at `(r, k) = (2, 3)`. -/
theorem nonvacuity_boosting_hypotheses :
    ∃ (M : ℕ → Fin 4 → ℕ) (hsum : ∀ n, ∑ c : Fin 3, M n c.castSucc = n),
      (fun n ↦ (M n (Fin.last 3) : ℝ) - (n : ℝ) / 3) =O[atTop] (fun n ↦ Real.sqrt n) ∧
      Tendsto (fun n ↦ (fixedCountWordMeasure (fun c ↦ M n c.castSucc) (hsum n)).real
        {W' | (0.411 : ℝ) * (n : ℝ) ≤ (maxTwinLen 2 W' : ℝ)}) atTop (𝓝 1) := by
  let M : ℕ → Fin 4 → ℕ := fun n c ↦
    if c.val = 3 then n / 3 else n / 3 + if c.val = 0 then n % 3 else 0
  have hsum : ∀ n, ∑ c : Fin 3, M n c.castSucc = n := fun n ↦ by
    rw [Fin.sum_univ_three]
    simp [M]
    omega
  have hdiv3 : ∀ n : ℕ, (n : ℝ) / 3 = ((n / 3 : ℕ) : ℝ) + ((n % 3 : ℕ) : ℝ) / 3 := fun n ↦ by
    rw [show (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) + ((n % 3 : ℕ) : ℝ) by
        exact_mod_cast (Nat.div_add_mod n 3).symm,
      add_div, mul_div_cancel_left₀ _ (by norm_num)]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-1 / 2 : ℝ)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h2
    linarith
  have hexp4_le : Real.exp 4 ≤ 256 := by
    calc Real.exp 4 = (Real.exp (1 / 2 : ℝ)) ^ 8 := by
          rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2 ^ 8 := by gcongr
      _ = 256 := by norm_num
  have hdev3 : ∀ n : ℕ, ∀ c : Fin 3,
      |(M n c.castSucc : ℝ) - (n : ℝ) / 3| ≤
        Real.sqrt (((n : ℝ) * Real.log n) / (3 * (3 : ℕ) ^ 2)) ∨ n < 256 := fun n c ↦ by
    by_cases hn : n < 256
    · exact Or.inr hn
    · left
      have hn256 : 256 ≤ n := le_of_not_gt hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hdiff : |(M n c.castSucc : ℝ) - (n : ℝ) / 3| ≤ 2 := by
        have hc3 : c.val ≠ 3 := c.isLt.ne
        dsimp [M]
        rw [ite_eq_right hc3]
        have hrem : ((n % 3 : ℕ) : ℝ) ≤ 2 :=
          by exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt n (by decide))
        split_ifs <;> push_cast <;> rw [hdiv3 n, abs_le] <;> constructor <;> linarith
      have hlog : (4 : ℝ) ≤ Real.log n := by
        have hexp : Real.exp 4 ≤ (n : ℝ) :=
          hexp4_le.trans (by exact_mod_cast hn256)
        exact (Real.le_log_iff_exp_le hn_pos).mpr hexp
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (((n : ℝ) * Real.log n) / (3 * (3 : ℕ) ^ 2)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h256 : (256 : ℝ) ≤ n := by exact_mod_cast hn256
        have : (4 : ℝ) ≤ (256 : ℝ) * 4 / 27 := by norm_num
        calc (2 : ℝ) ^ 2 = 4 := by norm_num
          _ ≤ (256 : ℝ) * 4 / 27 := this
          _ ≤ ((n : ℝ) * Real.log n) / (3 * (3 : ℕ) ^ 2) := by
              rw [show (3 : ℝ) * ((3 : ℕ) : ℝ) ^ 2 = 27 by norm_num]
              gcongr
      exact hdiff.trans hsqrt2
  have hdev_last : (fun n ↦ (M n (Fin.last 3) : ℝ) - (n : ℝ) / 3) =O[atTop]
      (fun n ↦ Real.sqrt n) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hMlast : M n (Fin.last 3) = n / 3 := by simp [M]
    rw [hMlast]
    have hrem : ((n % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast Nat.mod_lt n (by decide)
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
    have hab : |((n / 3 : ℕ) : ℝ) - (n : ℝ) / 3| ≤ 1 := by
      rw [hdiv3 n, abs_le]; constructor <;> linarith
    exact hab.trans h1_sqrt
  have hk3 : 1 ≤ 3 := by decide
  have htend : Tendsto (fun n ↦ (fixedCountWordMeasure (fun c ↦ M n c.castSucc) (hsum n)).real
      {W' | (0.411 : ℝ) * (n : ℝ) ≤ (maxTwinLen 2 W' : ℝ)}) atTop (𝓝 1) := by
    refine fixedCountWordMeasure_tendsto_of_uniform hk3
      (fun n ↦ {W' | (0.411 : ℝ) * (n : ℝ) ≤ (maxTwinLen 2 W' : ℝ)}) ?_
      (fun n c ↦ M n c.castSucc) hsum ?_
    · have h04 := theorem_04_isLittleO 3
      refine h04.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
      have _ := isProbabilityMeasure_uniformWordMeasure (n := n) hk3
      have hsum1 := probReal_add_probReal_compl (μ := uniformWordMeasure n 3 hk3)
        (MeasurableSet.of_discrete
          (s := {w : Fin n → Fin 3 | 0.411 * (n : ℝ) ≤ (maxTwinLen 2 w : ℝ)}))
      linarith
    · filter_upwards [eventually_ge_atTop 256] with n hn c
      rcases hdev3 n c with h | h
      · exact h
      · omega
  exact ⟨M, hsum, hdev_last, htend⟩

end Papers.arxiv_2112_14197
