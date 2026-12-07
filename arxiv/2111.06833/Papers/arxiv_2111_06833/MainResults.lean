module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyao Luo, Yilei Wang, Ke Yi, "Frequency
   Estimation in the Shuffle Model with (Almost) a Single Message", arXiv:2111.06833v1,
   https://arxiv.org/abs/2111.06833v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06833.SmallDomain
public import Papers.arxiv_2111_06833.LargeDomain
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems, Asymptotic Corollaries, Robust Shuffle-DP, and Non-Vacuity Witnesses

This module completes the formalization of Qiyao Luo, Yilei Wang, and Ke Yi,
*Frequency Estimation in the Shuffle Model with (Almost) a Single Message* (`arXiv:2111.06833v1`):
Theorem 2.8 (`the:fe1`, `main.tex:449-451`), Corollary 2.8.1 (`main.tex:453-456`), the
robust `(ε, δ, γ)` shuffle-DP guarantee (`main.tex:488`), and concrete non-degenerate
joint-hypothesis non-vacuity witnesses for Theorems 2.1, 2.4, and 2.8.

## Main results

* `Papers.arxiv_2111_06833.fe1_main_theorem`: Theorem 2.8 (`the:fe1`), combining Bertrand's
  postulate with Lemmas 2.5, 2.6, and repaired Lemma 2.7.
* `Papers.arxiv_2111_06833.fe1_corollary`: Corollary 2.8.1, showing `1 + o(1)` messages and
  `Õ(1)` error when `B = Ω(ε² n / ln(2 / δ))` and `b = ⌊f(n) · ε² n / ln(2 / δ)⌋`.
* `Papers.arxiv_2111_06833.fe1_robust_differentiallyPrivate`: robust `(ε, δ, γ)` shuffle-DP
  when at least a `γ`-fraction of users follow `R^FE1` with `ρ = (32 ln(2 / δ) / (γ ε²)) (b / n)`.
* `Papers.arxiv_2111_06833.bib_nonvacuity_witness`,
  `Papers.arxiv_2111_06833.fe0_nonvacuity_witness`,
  `Papers.arxiv_2111_06833.fe1_nonvacuity_witness`: non-degenerate parameter witnesses.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2111_06833

/-! ### Theorem 2.8 (`the:fe1`) -/

/-- **Theorem 2.8 (`the:fe1`, `main.tex:449-451`)**:
For any `0 < ε ≤ 3`, `0 < δ < 1`, and `n, B, b ∈ ℕ` (`n > 0`) such that `2 ≤ b ≤ B / 2`,
there exists a prime `q ∈ [B, 2 B)` such that the private-coin shuffle protocol `P^FE1` satisfies:
1. `(ε, δ)`-differential privacy in the shuffle model;
2. each user sends `1 + (32 ln(2 / δ) / ε²) (b / n)` messages in expectation, each carrying
   strictly fewer than `3 log₂ B + 1` bits (`O(log B)` bits);
3. expected single-element query time `n + (32 ln(2 / δ) / ε²) b`;
4. expected all-elements query work at most `(5 / 2) B (n / b + 32 ln(2 / δ) / ε²)`
   (`O((n / b + log(1 / δ) / ε²) B)`);
5. for constant failure probability `β = 1 / 3` (success probability `> 2 / 3`), the maximum error
   is at most `6 ln(6 B) + 2 √(3 ln(6 B) (n / b + 32 ln(2 / δ) / ε²))`. -/
theorem fe1_main_theorem {B b n : ℕ} (hn : 0 < n) (hb2 : 2 ≤ b) (hbB : b ≤ B / 2)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 3) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ q : ℕ, q.Prime ∧ B ≤ q ∧ q < 2 * B ∧
      ∀ [NeZero B] [NeZero b] [Nonempty (HashKey q)],
        let hρ := fe1Rho_nonneg b n hε0 hδ0 hδ1
        Cslib.Privacy.DifferentiallyPrivate
          (Cslib.Privacy.HammingAdjacent (ι := Fin n) (X := Fin B))
          (shuffleFE1 q b n ε δ hρ) ε (ENNReal.ofReal δ) ∧
        (∀ x : Fin B,
          ∑ u : UserIdxFE1 (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
            ((userRawPMF q b (fe1Rho b n ε δ) hρ x) u).toReal * ((userToMultiset u).card : ℝ) =
            1 + ((b : ℝ) / (n : ℝ)) * (32 * Real.log (2 / δ) / ε ^ 2)) ∧
        (Real.logb 2 (Fintype.card (MsgFE1 q b) : ℝ) < 3 * Real.logb 2 (B : ℝ) + 1) ∧
        (∀ D : Fin n → Fin B,
          ∑ ω : AllIdxFE1 n (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
            ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal * ((allToMultiset ω).card : ℝ) =
            (n : ℝ) + (b : ℝ) * (32 * Real.log (2 / δ) / ε ^ 2)) ∧
        (∀ D : Fin n → Fin B,
          ∑ ω : AllIdxFE1 n (Nat.floor (fe1Rho b n ε δ)) → Option (MsgFE1 q b),
            ((allRawPMF q b (fe1Rho b n ε δ) hρ D) ω).toReal *
              (allQueryWork B q b (allToMultiset ω) : ℝ) ≤
            (5 / 2 : ℝ) * (B : ℝ) * ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2)) ∧
        IsAccurate (protocolFE1 B q b n ε δ hρ)
          (6 * Real.log (6 * (B : ℝ)) +
            2 * Real.sqrt (3 * Real.log (6 * (B : ℝ)) *
              ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2))) (1 / 3) := by
  have hB4 : 4 ≤ B := by omega
  obtain ⟨q, hq, hBq, hq2B⟩ := exists_prime_in_range (show 2 ≤ B by omega)
  refine ⟨q, hq, hBq, hq2B, ?_⟩
  intro _ _ _ hρ
  have hbq : b ≤ q := by omega
  have hb0 : (0 : ℝ) < b := by positivity
  have hB0 : (0 : ℝ) < B := by positivity
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hlogδ : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  refine ⟨fe1_differentiallyPrivate hq hn hε0 hε3 hδ0 hδ1 hρ,
    fun x ↦ fe1_expectedMessages hq hρ x,
    ?_,
    fun D ↦ fe1_expectedSingleQueryTime hq hn hρ D,
    fun D ↦ ?_,
    ?_⟩
  · -- Message bit size `< 2 log₂ q + log₂ b < 2 log₂(2 B) + log₂(B / 2) = 3 log₂ B + 1`.
    have hbits := fe1_messageBits hq (by omega : 0 < b)
    have hq_lt : (q : ℝ) < 2 * (B : ℝ) := by exact_mod_cast hq2B
    have hb_le : (b : ℝ) ≤ (B : ℝ) / 2 := by
      have : 2 * b ≤ B := by omega
      have : (2 : ℝ) * (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
      linarith
    have hlogq : Real.logb 2 (q : ℝ) < Real.logb 2 (2 * (B : ℝ)) :=
      Real.logb_lt_logb (by norm_num) hq0 hq_lt
    have hlogb : Real.logb 2 (b : ℝ) ≤ Real.logb 2 ((B : ℝ) / 2) :=
      Real.logb_le_logb_of_le (by norm_num) hb0 hb_le
    have h2B : Real.logb 2 (2 * (B : ℝ)) = 1 + Real.logb 2 (B : ℝ) := by
      rw [Real.logb_mul (by norm_num) hB0.ne', Real.logb_self_eq_one (by norm_num)]
    have hB2 : Real.logb 2 ((B : ℝ) / 2) = Real.logb 2 (B : ℝ) - 1 := by
      rw [Real.logb_div hB0.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
    linarith
  · -- All-elements query time: `⌈q / b⌉ ≤ q / b + 1 < 2 B / b + B / (2 b) = (5 / 2) (B / b)`.
    refine (fe1_expectedAllQueryTime_le_ceil hq hBq hbq hn hρ D).trans ?_
    have hceil_le : (((q + b - 1) / b : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * ((B : ℝ) / (b : ℝ)) := by
      have hdiv_le : ((q + b - 1) / b : ℕ) * b ≤ q + b - 1 := Nat.div_mul_le_self _ _
      have hreal : (((q + b - 1) / b : ℕ) : ℝ) * (b : ℝ) ≤ (q : ℝ) + (b : ℝ) := by
        have h1 : (((q + b - 1) / b : ℕ) : ℝ) * (b : ℝ) ≤ ((q + b - 1 : ℕ) : ℝ) := by
          exact_mod_cast hdiv_le
        have h2 : ((q + b - 1 : ℕ) : ℝ) ≤ (q : ℝ) + (b : ℝ) := by
          have : q + b - 1 ≤ q + b := Nat.sub_le _ _
          exact_mod_cast this
        linarith
      have hq2B_r : (q : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hq2B.le
      have hbB_r : (b : ℝ) ≤ (B : ℝ) / 2 := by
        have : 2 * b ≤ B := by omega
        have : (2 : ℝ) * (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast this
        linarith
      have hgoal : (((q + b - 1) / b : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * (B : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ hb0]
        linarith
      have hmul_div : (5 / 2 : ℝ) * (B : ℝ) / (b : ℝ) = (5 / 2 : ℝ) * ((B : ℝ) / (b : ℝ)) := by
        ring
      linarith
    have hfac_nn : 0 ≤ (n : ℝ) + (b : ℝ) * (32 * Real.log (2 / δ) / ε ^ 2) := by positivity
    have hstep := mul_le_mul_of_nonneg_right hceil_le hfac_nn
    refine hstep.trans_eq ?_
    field_simp [hb0.ne']
  · -- Accuracy at constant failure probability `β = 1 / 3`.
    have hacc := fe1_accurate hq hBq hb2 hn hε0 hδ0 hδ1 hρ (β := 1 / 3) (by norm_num) (by norm_num)
    have hα_le : fe1Alpha B b n ε δ (1 / 3) ≤
        6 * Real.log (6 * (B : ℝ)) +
          2 * Real.sqrt (3 * Real.log (6 * (B : ℝ)) *
            ((n : ℝ) / (b : ℝ) + 32 * Real.log (2 / δ) / ε ^ 2)) := by
      have h6 : 2 * (B : ℝ) / (1 / 3 : ℝ) = 6 * (B : ℝ) := by ring
      simpa only [h6] using fe1Alpha_le_add (b := b) (n := n) (ε := ε) (δ := δ)
        (by omega : 0 < B) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
    exact isAccurate_mono hacc hα_le le_rfl

/-! ### Corollary 2.8.1 (`main.tex:453-456`) -/

/-- **Corollary 2.8.1 (`main.tex:453-456`)**:
For a family of parameters with `B n = Ω(ε n ^ 2 * n / ln(2 / δ n))` and
`b n = ⌊f n * (ε n ^ 2 * n / ln(2 / δ n))⌋` where `f n → 0` and
`(ln n)^(-c) ≤ f n` with `f n * (ε n ^ 2 * n / ln(2 / δ n)) → ∞`:
eventually `2 ≤ b n ≤ B n / 2`, `P^FE1` is `(ε n, δ n)`-differentially private, the expected
number of blanket noises per user satisfies `ρ n → 0` (`1 + o(1)` messages), and `P^FE1` achieves
`Õ(1)` error bounded by
`2 max (3 ln(2 B / β)) (√(3 ln(2 B / β) * (2 (ln n)^c + 32) ln(2 / δ) / ε²))`. -/
theorem fe1_corollary {B : ℕ → ℕ} {ε δ β f : ℕ → ℝ} {c CΩ : ℝ}
    (hCΩ : 0 < CΩ)
    (hε0 : ∀ n, 0 < ε n) (hε3 : ∀ n, ε n ≤ 3)
    (hδ0 : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n < 1)
    (hβ0 : ∀ n, 0 < β n) (hβ1 : ∀ n, β n ≤ 1)
    (hf_pos : ∀ n, 0 < f n)
    (hf_o1 : Filter.Tendsto f Filter.atTop (nhds 0))
    (hf_lower : ∀ᶠ (n : ℕ) in Filter.atTop, (Real.log (n : ℝ)) ^ (-c) ≤ f n)
    (hB_omega : ∀ᶠ (n : ℕ) in Filter.atTop,
      CΩ * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)) ≤ (B n : ℝ))
    (hb_grow : Filter.Tendsto
      (fun n ↦ f n * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)))
      Filter.atTop Filter.atTop) :
    let b : ℕ → ℕ := fun n ↦ Nat.floor (f n * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)))
    Filter.Tendsto (fun n ↦ fe1Rho (b n) n (ε n) (δ n)) Filter.atTop (nhds 0) ∧
    ∀ᶠ n in Filter.atTop,
      2 ≤ b n ∧ b n ≤ B n / 2 ∧
      ∃ q : ℕ, q.Prime ∧ B n ≤ q ∧ q < 2 * B n ∧
        ∀ [NeZero (B n)] [NeZero (b n)] [Nonempty (HashKey q)],
          let hρ := fe1Rho_nonneg (b n) n (hε0 n) (hδ0 n) (hδ1 n)
          Cslib.Privacy.DifferentiallyPrivate
            (Cslib.Privacy.HammingAdjacent (ι := Fin n) (X := Fin (B n)))
            (shuffleFE1 q (b n) n (ε n) (δ n) hρ) (ε n) (ENNReal.ofReal (δ n)) ∧
          IsAccurate (protocolFE1 (B n) q (b n) n (ε n) (δ n) hρ)
            (2 * max (3 * Real.log (2 * (B n : ℝ) / β n))
              (Real.sqrt (3 * Real.log (2 * (B n : ℝ) / β n) *
                ((2 * (Real.log (n : ℝ)) ^ c + 32) * Real.log (2 / δ n) / ε n ^ 2)))) (β n) := by
  intro b
  have hlogδ_pos : ∀ n, 0 < Real.log (2 / δ n) := fun n ↦
    Real.log_pos ((one_lt_div (hδ0 n)).mpr (by linarith [hδ1 n]))
  -- 1. `fe1Rho (b n) n (ε n) (δ n) ≤ 32 * f n → 0`.
  have hrho_tendsto :
      Filter.Tendsto (fun n ↦ fe1Rho (b n) n (ε n) (δ n)) Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun n ↦ 32 * f n) Filter.atTop (nhds 0) := by
      simpa using hf_o1.const_mul (32 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Filter.Eventually.of_forall fun n ↦ fe1Rho_nonneg (b n) n (hε0 n) (hδ0 n) (hδ1 n)
    · filter_upwards [Filter.eventually_gt_atTop 0] with n hn0
      have hval_nn : 0 ≤ f n * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)) :=
        mul_nonneg (hf_pos n).le (div_nonneg (by positivity) (hlogδ_pos n).le)
      have hb_le : (b n : ℝ) ≤ f n * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)) :=
        Nat.floor_le hval_nn
      exact fe1Rho_le_of_b_le hn0 (hε0 n) (hδ0 n) (hδ1 n) hb_le
  refine ⟨hrho_tendsto, ?_⟩
  -- 2. Eventually `2 ≤ b n ≤ B n / 2` and `n / b n ≤ 2 * (ln n)^c * ln(2 / δ) / ε²`.
  have hev_ge2 : ∀ᶠ n in Filter.atTop,
      (2 : ℝ) ≤ f n * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)) :=
    hb_grow.eventually (Filter.eventually_ge_atTop 2)
  have hev_f_small : ∀ᶠ n in Filter.atTop, f n ≤ CΩ / 2 :=
    (hf_o1.eventually (Iio_mem_nhds (show 0 < CΩ / 2 by positivity))).mono fun _ h ↦ h.le
  filter_upwards [hev_ge2, hev_f_small, hB_omega, hf_lower, Filter.eventually_gt_atTop 2] with
    n hge2 hfsmall hBω hfl hn2
  have hn0 : 0 < n := by omega
  have hb2 : 2 ≤ b n := Nat.le_floor hge2
  have hS_pos : 0 < ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n) :=
    div_pos (mul_pos (sq_pos_of_pos (hε0 n)) (Nat.cast_pos.mpr hn0)) (hlogδ_pos n)
  have hbB : b n ≤ B n / 2 := by
    have hb_le : (b n : ℝ) ≤ f n * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)) :=
      Nat.floor_le (by linarith)
    have h2b_le : (2 : ℝ) * (b n : ℝ) ≤ (B n : ℝ) := by
      have h1 : f n * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)) ≤
          (CΩ / 2) * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)) :=
        mul_le_mul_of_nonneg_right hfsmall hS_pos.le
      linarith
    have hnat : 2 * b n ≤ B n := by exact_mod_cast h2b_le
    omega
  have hB4 : 4 ≤ B n := by omega
  obtain ⟨q, hq, hBq, hq2B⟩ := exists_prime_in_range (show 2 ≤ B n by omega)
  refine ⟨hb2, hbB, q, hq, hBq, hq2B, ?_⟩
  intro _ _ _ hρ
  refine ⟨fe1_differentiallyPrivate hq hn0 (hε0 n) (hε3 n) (hδ0 n) (hδ1 n) hρ, ?_⟩
  have hacc := fe1_accurate hq hBq hb2 hn0 (hε0 n) (hδ0 n) (hδ1 n) hρ (hβ0 n) (hβ1 n)
  -- Bound `n / b n ≤ 2 * (ln n)^c * ln(2 / δ) / ε²`.
  have hnb_le : (n : ℝ) / (b n : ℝ) ≤
      2 * (Real.log (n : ℝ)) ^ c * Real.log (2 / δ n) / ε n ^ 2 := by
    set X := f n * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n))
    have hX_ge2 : 2 ≤ X := hge2
    have hb_ge_half : X / 2 ≤ (b n : ℝ) := by
      have hlt : X < (b n : ℝ) + 1 := Nat.lt_floor_add_one X
      linarith
    have hb_pos : (0 : ℝ) < b n := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := by
      apply Real.log_pos
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hf_ge : ((Real.log (n : ℝ)) ^ c)⁻¹ ≤ f n := by
      rwa [Real.rpow_neg hlogn_pos.le] at hfl
    have hX_ge : ((Real.log (n : ℝ)) ^ c)⁻¹ * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n)) ≤ X :=
      mul_le_mul_of_nonneg_right hf_ge hS_pos.le
    have hX_pos : 0 < X := by linarith
    have hstep1 : (n : ℝ) / (b n : ℝ) ≤ 2 * (n : ℝ) / X := by
      rw [div_le_div_iff₀ hb_pos hX_pos]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hstep2 : 2 * (n : ℝ) / X ≤
        2 * (Real.log (n : ℝ)) ^ c * Real.log (2 / δ n) / ε n ^ 2 := by
      have hrpow_pos : 0 < (Real.log (n : ℝ)) ^ c := Real.rpow_pos_of_pos hlogn_pos c
      have hlogδ_p : 0 < Real.log (2 / δ n) := hlogδ_pos n
      have hε_p : 0 < ε n := hε0 n
      have hlogδ_ne : Real.log (2 / δ n) ≠ 0 := hlogδ_p.ne'
      have hε_ne : ε n ≠ 0 := hε_p.ne'
      rw [div_le_div_iff₀ hX_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hX_ge
        (show 0 ≤ 2 * (Real.log (n : ℝ)) ^ c * Real.log (2 / δ n) by positivity)
      refine le_trans ?_ hmul
      have hsimp : 2 * (Real.log (n : ℝ)) ^ c * Real.log (2 / δ n) *
          (((Real.log (n : ℝ)) ^ c)⁻¹ * (ε n ^ 2 * (n : ℝ) / Real.log (2 / δ n))) =
          2 * (n : ℝ) * ε n ^ 2 := by
        field_simp [hrpow_pos.ne', hlogδ_ne, hε_ne]
      linarith
    exact hstep1.trans hstep2
  have hα_le : fe1Alpha (B n) (b n) n (ε n) (δ n) (β n) ≤
      2 * max (3 * Real.log (2 * (B n : ℝ) / β n))
        (Real.sqrt (3 * Real.log (2 * (B n : ℝ) / β n) *
          ((2 * (Real.log (n : ℝ)) ^ c + 32) * Real.log (2 / δ n) / ε n ^ 2))) := by
    have hsum_le : (n : ℝ) / (b n : ℝ) + 32 * Real.log (2 / δ n) / ε n ^ 2 ≤
        (2 * (Real.log (n : ℝ)) ^ c + 32) * Real.log (2 / δ n) / ε n ^ 2 := by
      have : (2 * (Real.log (n : ℝ)) ^ c + 32) * Real.log (2 / δ n) / ε n ^ 2 =
          2 * (Real.log (n : ℝ)) ^ c * Real.log (2 / δ n) / ε n ^ 2 +
            32 * Real.log (2 / δ n) / ε n ^ 2 := by ring
      linarith
    exact fe1Alpha_le_of_sum_le (by omega : 0 < B n) (hβ0 n) (hβ1 n) hsum_le
  exact isAccurate_mono hacc hα_le le_rfl

/-! ### Robust `(ε, δ, γ)` Shuffle-DP (`main.tex:488`) -/

/-- Robust blanket-noise rate `ρ_robust = (32 ln(2 / δ) / (γ ε²)) (b / n)` (`main.tex:488`). -/
noncomputable def fe1RhoRobust (b n : ℕ) (ε δ γ : ℝ) : ℝ :=
  (32 * Real.log (2 / δ) / (γ * ε ^ 2)) * ((b : ℝ) / (n : ℝ))

theorem fe1RhoRobust_nonneg (b n : ℕ) {ε δ γ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ) :
    0 ≤ fe1RhoRobust b n ε δ γ := by
  rw [fe1RhoRobust]
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  positivity

/-- Adjacency relation on `Fin n → Fin B` restricting the differing user to an honest subset
`H ⊆ Fin n`. -/
def HonestAdjacent {n B : ℕ} (H : Finset (Fin n)) (D D' : Fin n → Fin B) : Prop :=
  Cslib.Privacy.HammingAdjacent D D' ∧ ∀ i : Fin n, D i ≠ D' i → i ∈ H

/-- **Robust `(ε, δ, γ)` Shuffle-DP (`main.tex:488`)**:
When an honest subset `H ⊆ Fin n` of size `|H| ≥ γ n` (`0 < γ ≤ 1`) executes `R^FE1` with
`ρ = (32 ln(2 / δ) / (γ ε²)) (b / n)`, and the remaining `(1 - γ) n` dishonest users emit an
arbitrary independent multiset distribution `extra`, the combined shuffled output is `(ε, δ)`-DP
with respect to neighboring datasets differing on any honest user. -/
theorem fe1_robust_differentiallyPrivate {B q b n : ℕ} (hq : q.Prime) (hn : 0 < n)
    [NeZero b] [Nonempty (HashKey q)]
    {ε δ γ : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 3) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ)
    (H : Finset (Fin n)) (hH_frac : γ * (n : ℝ) ≤ (H.card : ℝ))
    (extra : PMF (Multiset (MsgFE1 q b))) :
    let hρ := fe1RhoRobust_nonneg b n hε0 hδ0 hδ1 hγ0
    Cslib.Privacy.DifferentiallyPrivate (HonestAdjacent H)
      (fun D : Fin n → Fin B ↦
        (honestShuffleFE1OfRho q b H (fe1RhoRobust b n ε δ γ) hρ D).bind
          fun M ↦ extra.map (M + ·))
      ε (ENNReal.ofReal δ) := by
  intro hρ D D' ⟨hAdj, hH_mem⟩ E
  by_cases hEq : D = D'
  · subst hEq
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε0.le)
    calc ((honestShuffleFE1OfRho q b H (fe1RhoRobust b n ε δ γ) hρ D).bind
            fun M ↦ extra.map (M + ·)).toOuterMeasure E
        = 1 * _ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * _ := by gcongr
      _ ≤ ENNReal.ofReal (Real.exp ε) * _ + ENNReal.ofReal δ := le_self_add
  · have hex : ∃ i₀ : Fin n, D i₀ ≠ D' i₀ := by
      by_contra h
      push Not at h
      exact hEq (funext h)
    rcases hex with ⟨i₀, hi₀_ne⟩
    have hi₀ : i₀ ∈ H := hH_mem i₀ hi₀_ne
    have hupd : D' = Function.update D i₀ (D' i₀) := hAdj.eq_update hi₀_ne
    have hagree : ∀ i ∈ H, i ≠ i₀ → D i = D' i := fun i _ hi ↦ by
      rw [hupd, Function.update_of_ne hi]
    have hH_noise : (32 * Real.log (2 / δ) / ε ^ 2) * (b : ℝ) ≤
        (H.card : ℝ) * fe1RhoRobust b n ε δ γ := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hmul := mul_le_mul_of_nonneg_right hH_frac hρ
      refine le_trans ?_ hmul
      rw [fe1RhoRobust]
      field_simp [hn0, hγ0.ne', hε0.ne']
      exact le_rfl
    exact fe1_honestSubset_differentiallyPrivate hq hρ hε0 hε3 hδ0 hδ1 H hH_noise
      i₀ hi₀ D D' hagree extra E

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Non-degenerate joint-hypothesis witness for Theorem 2.1 (`thm:bibdp`):
`m = 4, s = 2, k = 100, n = 100, p = 1/2, ε = 1, δ = 1/2` satisfies every hypothesis with
two distinct nontrivial subsets `S ≠ S'` of size `2`. -/
theorem bib_nonvacuity_witness :
    ∃ (p ε δ : ℝ), 0 ≤ p ∧ p ≤ 1 ∧
      0 < (2 : ℕ) ∧ 0 < ε ∧ ε ≤ 3 ∧ 0 < δ ∧ δ < 1 ∧
      (32 * Real.log (2 / δ) / ε ^ 2) * ((4 : ℝ) / (2 : ℝ)) ≤ (100 : ℝ) + (100 : ℝ) * p ∧
      ∃ S S' : {S : Finset (Fin 4) // S.card = 2}, BibAdjacent S S' := by
  refine ⟨1 / 2, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · have hlog4 : Real.log 4 < 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hdiv : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
    rw [hdiv]
    linarith
  · refine ⟨⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, ?_⟩
    intro h
    have hval : ({0, 1} : Finset (Fin 4)) = {2, 3} := congrArg Subtype.val h
    have h0 : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
    have h0' : (0 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := hval ▸ h0
    revert h0'
    decide

/-- Non-degenerate joint-hypothesis witness for Theorem 2.4 (`the:fe0`):
`B = 4, n = 1000, ε = 1, δ = 1/2` satisfies `B ≤ ε² n / (32 ln(2 / δ))` with two distinct
neighboring datasets `D, D' : Fin 1000 → Fin 4`. -/
theorem fe0_nonvacuity_witness :
    ∃ (ε δ : ℝ), 0 < ε ∧ ε ≤ 3 ∧ 0 < δ ∧ δ < 1 ∧
      (4 : ℝ) ≤ ε ^ 2 * (1000 : ℝ) / (32 * Real.log (2 / δ)) ∧
      ∃ D D' : Fin 1000 → Fin 4, Cslib.Privacy.HammingAdjacent D D' ∧ D ≠ D' := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hdiv : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog4_lt : Real.log 4 < 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    rw [hdiv, le_div_iff₀ (by positivity)]
    linarith
  · refine ⟨fun _ ↦ 0, Function.update (fun _ ↦ 0) 0 1,
      Cslib.Privacy.hammingAdjacent_update _ _ _, ?_⟩
    intro h
    have h0 := congrFun h 0
    simp at h0

/-- Non-degenerate joint-hypothesis witness for Theorem 2.8 (`the:fe1`):
`B = 10, b = 3, n = 50, ε = 1, δ = 1/2` satisfies `2 ≤ b ≤ B / 2`, yielding a prime `q ∈ [10, 20)`
with nontrivial neighboring datasets `D, D' : Fin 50 → Fin 10`. -/
theorem fe1_nonvacuity_witness :
    0 < (50 : ℕ) ∧ 2 ≤ (3 : ℕ) ∧ (3 : ℕ) ≤ 10 / 2 ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 3 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    ∃ D D' : Fin 50 → Fin 10, Cslib.Privacy.HammingAdjacent D D' ∧ D ≠ D' := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ ↦ 0, Function.update (fun _ ↦ 0) 0 1,
    Cslib.Privacy.hammingAdjacent_update _ _ _, ?_⟩
  intro h
  have h0 := congrFun h 0
  simp at h0

end Papers.arxiv_2111_06833
