module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.BufferPreempt.Balance

/-!
# Three-Dimensional Relay AoI Markov Chain With Size-1 Buffer ($AoI_B^P$): Stationary Law

This module formalizes the explicit closed-form stationary state distribution, structural
recurrences, strict positivity, normalization, stationarity, and uniqueness for the
three-dimensional discrete-time Age of Information (AoI) Markov chain $AoI_B^P$ of Section IV
(Theorem 8, Equations (16)–(20)) and Appendix D (Equations (63)–(87)) of `arXiv:2107.01833v2`
under standard Lean axioms, together with canonical bridges to `PMF State3D`, `Kernel.Invariant`,
and `TauCeti.Probability.markovChainLaw`.

## Main declarations

* Explicit marginals and closed-form 3D stationary weights:
  `sBP`, `sBP_def`, `sTildeBP`, `sTildeBP_def`, `middleMarginalBP`, `middleMarginalBP_def`,
  `middleMarginalBP_zero`, `piBP`, `piBP_def`, `piBP_of_not_valid`, `piBP_zero_zero`,
  `piBP_pos_zero`, `piBP_pos_pos`, `piBP_one_zero_zero`.
* Structural recurrences and strict positivity on $(0, 1)^4$:
  `sBP_pos`, `sBP_lt_one`, `one_sub_sBP_eq`, `sTildeBP_pos`, `piBP_zero_zero_succ_rec`,
  `middleMarginalBP_one`, `middleMarginalBP_succ_rec`, `piBP_nm0_eq_rec`, `piBP_nm1_eq_compact`,
  `piBP_nml_eq_nm1_mul_pow`, `piBP_nml_succ_rec`, `piBP_nm1_eq_sum`, `piBP_nml_eq_sum`,
  `middleMarginalBP_pos`, `piBP_pos`, `piBP_nonneg`.
* Infinite series, normalization, stationarity, uniqueness, and canonical `PMF` and `Kernel`
  bridges:
  `hasSum_piBP_zero`, `tsum_piBP_zero`, `hasSum_middleMarginalBP`, `tsum_middleMarginalBP`,
  `hasSum_piBP_middle_fiber`, `summable_piBP`, `hasSum_piBP`, `tsum_piBP`, `total_sum_piBP`,
  `hasSum_piBP_state3D`, `isStationaryBP_piBP`, `eq_piBP_of_isStationaryBP`,
  `stationaryPMFBP`, `stationaryPMFBP_def`, `stationaryPMFBP_apply`,
  `toMeasure_stationaryPMFBP_real_singleton`, `invariant_kernelBP_stationaryPMFBP`,
  `measurePreserving_shift_markovChainLaw_stationaryPMFBP`, `eq_stationaryPMFBP_of_invariant`.
* Discrepancy witnesses for compiled boundary and index statements:
  `piBPEq17ZPow`, `piBPEq17ZPow_eq_piBP`, `piBPEq17ZPow_two_zero_ne_piBP`,
  `piBP_nm1_sub_eq82_repaired`, `piBP_nm1_succ_rec`, `piBP_nm1_sub_ne_eq82_literal_benchmark`.

## Source correspondence

* Section IV, Theorem 8, Equations (16)–(20): closed-form stationary probabilities
  $\pi_{(n,0,0)}$, $\pi_{(n,m,0)}$, $\pi_{(n,m,l)}$, and constants $\widetilde{S}$ and $S$.
* Appendix D, Equations (63)–(87): recursive solution of the six-equation balance system via
  middle-coordinate marginals $t_n$, uniqueness of $S$, $t_n$, and $\pi_{(n,m,l)}$.

## Formalization Notes

* In Section IV, Theorem 8, line 1309 of `arXiv:2107.01833v2`, Equation (17) for $\pi_{(n,m,0)}$
  is stated under the range $n > m \ge 0$, whereas its derivation in Appendix D, Equation (69)
  (line 2172) applies to $n > m \ge 1$ and the $m = 0$ boundary is governed separately by Equation
  (16). Evaluating the right-hand side of Equation (17) with integer powers (`piBPEq17ZPow`)
  agrees with `piBP` for $1 \le m < n$ (`piBPEq17ZPow_eq_piBP`), while differing from
  $\pi_{(2,0,0)}$ at $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$
  (`piBPEq17ZPow_two_zero_ne_piBP`).
* In Appendix D, Equation (82), line 2306 of `arXiv:2107.01833v2`, the second term on the
  right-hand side prints $\pi_{(n,m,1)} \eta (1 - P_3)$ in place of
  $\pi_{(n-1,m-1,1)} \eta (1 - P_3)$ from line 2305 (Equation (83) immediately following uses the
  intended $\pi_{(n-1,m-1,1)}$ term). Both the repaired identity (`piBP_nm1_sub_eq82_repaired`)
  and a concrete non-equality witness for the literal line-2306 expression at $(4, 3, 1)$
  (`piBP_nm1_sub_ne_eq82_literal_benchmark`) are formalized below.
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Explicit Marginals and 3D Stationary Distribution (Theorem 8, Eqs. (16)–(20)) -/

/-- The empty-relay marginal probability $S = \sum_{n=1}^{\infty} \pi_{(n,0,0)}$ of the size-1
buffer relay AoI Markov chain $AoI_B^P$. -/
noncomputable def sBP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  (p * P₁ * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 + delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2) /
    denomSBP p P₁ P₂ P₃

/-- Definitional unfolding of `sBP`. -/
lemma sBP_def (p P₁ P₂ P₃ : ℝ) :
    sBP p P₁ P₂ P₃ =
      (p * P₁ * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 + delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2) /
        denomSBP p P₁ P₂ P₃ := by rfl

/-- The auxiliary constant $\widetilde{S} = S \eta + (1 - S) (\delta + \eta) P_3$ in the
closed-form stationary distribution of $AoI_B^P$. -/
noncomputable def sTildeBP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  sBP p P₁ P₂ P₃ * eta p P₁ P₂ +
    (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃

/-- Definitional unfolding of `sTildeBP`. -/
lemma sTildeBP_def (p P₁ P₂ P₃ : ℝ) :
    sTildeBP p P₁ P₂ P₃ =
      sBP p P₁ P₂ P₃ * eta p P₁ P₂ +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ := by rfl

/-- The middle-coordinate marginal probability
$t_n = \widetilde{S}[(\delta + \eta)(1 - P_3)]^{n-1} - (1 - S)\delta P_3 [\delta(1 - P_3)]^{n-1}$
for $n \ge 1$, extended by $0$ at $n = 0$. -/
noncomputable def middleMarginalBP (p P₁ P₂ P₃ : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n then
    sTildeBP p P₁ P₂ P₃ * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) -
      (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1)
  else 0

/-- Definitional unfolding of `middleMarginalBP`. -/
lemma middleMarginalBP_def (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    middleMarginalBP p P₁ P₂ P₃ n =
      if 1 ≤ n then
        sTildeBP p P₁ P₂ P₃ * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 1) -
          (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1)
      else 0 := by rfl

/-- Evaluation of `middleMarginalBP` at `0`. -/
@[simp, grind =]
lemma middleMarginalBP_zero (p P₁ P₂ P₃ : ℝ) :
    middleMarginalBP p P₁ P₂ P₃ 0 = 0 := by
  simp [middleMarginalBP_def]

/-- Explicit closed-form stationary state distribution $\pi_{(n, m, l)}$ of the 3D size-1 buffer
AoI Markov chain $AoI_B^P$ on $\mathbb{N}^3$, supported on `IsValidState3D`. -/
noncomputable def piBP (p P₁ P₂ P₃ : ℝ) (s : ℕ × ℕ × ℕ) : ℝ :=
  if 1 ≤ s.1 ∧ s.2.1 < s.1 ∧ (s.2.2 < s.2.1 ∨ (s.2.1 = 0 ∧ s.2.2 = 0)) then
    if s.2.1 = 0 then
      (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (s.1 - 1) -
        (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 1) -
        (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * (s.1 : ℝ) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 1)
    else if s.2.2 = 0 then
      eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (s.1 - 2) *
          (1 - P₃) ^ (s.2.1 - 1) -
        (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2) -
        (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ * ((s.1 - s.2.1 - 1 : ℕ) : ℝ) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2) +
        sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (s.1 - 2) * (s.2.1 : ℝ) *
          (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.1 - 1) -
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (s.2.1 : ℝ) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2)
    else
      (eta p P₁ P₂) ^ 2 * (1 - P₃) *
        ((p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (s.1 - 3) *
            (((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) / delta p P₁ P₂) ^ (s.2.1 - 2) *
            (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1) -
          eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 3) *
            ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (s.2.1 - 2) *
            (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1) -
          (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * ((s.1 - s.2.1 - 1 : ℕ) : ℝ) *
            (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 3) *
            ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (s.2.1 - 2) *
            (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1)) +
        eta p P₁ P₂ * P₃ * sTildeBP p P₁ P₂ P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (s.1 - 2) *
          (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1) -
        eta p P₁ P₂ * P₃ * sTildeBP p P₁ P₂ P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (s.1 - 2) *
          (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.1 - 1) -
        delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 - sBP p P₁ P₂ P₃) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2) *
          ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (s.2.1 - 1) *
          (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1) +
        delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 - sBP p P₁ P₂ P₃) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2)
  else 0

/-- Definitional unfolding of `piBP`. -/
lemma piBP_def (p P₁ P₂ P₃ : ℝ) (s : ℕ × ℕ × ℕ) :
    piBP p P₁ P₂ P₃ s =
      if 1 ≤ s.1 ∧ s.2.1 < s.1 ∧ (s.2.2 < s.2.1 ∨ (s.2.1 = 0 ∧ s.2.2 = 0)) then
        if s.2.1 = 0 then
          (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (s.1 - 1) -
            (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) *
              (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 1) -
            (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * (s.1 : ℝ) *
              (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 1)
        else if s.2.2 = 0 then
          eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (s.1 - 2) *
              (1 - P₃) ^ (s.2.1 - 1) -
            (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2) -
            (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ * ((s.1 - s.2.1 - 1 : ℕ) : ℝ) *
              (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2) +
            sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (s.1 - 2) * (s.2.1 : ℝ) *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.1 - 1) -
            (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (s.2.1 : ℝ) *
              (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2)
        else
          (eta p P₁ P₂) ^ 2 * (1 - P₃) *
            ((p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (s.1 - 3) *
                (((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) / delta p P₁ P₂) ^ (s.2.1 - 2) *
                (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1) -
              eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 3) *
                ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (s.2.1 - 2) *
                (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1) -
              (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * ((s.1 - s.2.1 - 1 : ℕ) : ℝ) *
                (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 3) *
                ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (s.2.1 - 2) *
                (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1)) +
            eta p P₁ P₂ * P₃ * sTildeBP p P₁ P₂ P₃ *
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (s.1 - 2) *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1) -
            eta p P₁ P₂ * P₃ * sTildeBP p P₁ P₂ P₃ *
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (s.1 - 2) *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.1 - 1) -
            delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 - sBP p P₁ P₂ P₃) *
              (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2) *
              ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (s.2.1 - 1) *
              (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (s.2.2 - 1) +
            delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 - sBP p P₁ P₂ P₃) *
              (delta p P₁ P₂ * (1 - P₃)) ^ (s.1 - 2)
      else 0 := by rfl

/-- `piBP` vanishes outside the valid state space `IsValidState3D`. -/
lemma piBP_of_not_valid (p P₁ P₂ P₃ : ℝ) {s : ℕ × ℕ × ℕ} (hs : ¬IsValidState3D s) :
    piBP p P₁ P₂ P₃ s = 0 := by
  rw [isValidState3D_iff] at hs; rw [piBP_def]; simp [hs]

/-- Closed-form expression for empty-relay states $\pi_{(n, 0, 0)}$ when $n \ge 1$. -/
theorem piBP_zero_zero (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    piBP p P₁ P₂ P₃ (n, 0, 0) =
      (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 1) -
        (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) -
        (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * (n : ℝ) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) := by
  rw [piBP_def]; simp [hn, show 0 < n by omega]

/-- Closed-form expression for single-packet relay states $\pi_{(n, m, 0)}$ when $1 \le m < n$. -/
theorem piBP_pos_zero (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, 0) =
      eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 2) * (1 - P₃) ^ (m - 1) -
        (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) -
        (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ * ((n - m - 1 : ℕ) : ℝ) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) +
        sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) * (m : ℝ) *
          (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1) -
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (m : ℝ) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) := by
  rw [piBP_def]; simp [show 1 ≤ n by omega, hmn, show m ≠ 0 by omega]

/-- Closed-form expression for full-buffer relay states $\pi_{(n, m, l)}$ when
$1 \le l < m < n$. -/
theorem piBP_pos_pos (p P₁ P₂ P₃ : ℝ) {n m l : ℕ} (hl : 1 ≤ l) (hlm : l < m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, l) =
      (eta p P₁ P₂) ^ 2 * (1 - P₃) *
        ((p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 3) *
            (((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) / delta p P₁ P₂) ^ (m - 2) *
            (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (l - 1) -
          eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 3) *
            ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 2) *
            (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (l - 1) -
          (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * ((n - m - 1 : ℕ) : ℝ) *
            (delta p P₁ P₂ * (1 - P₃)) ^ (n - 3) *
            ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 2) *
            (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (l - 1)) +
        eta p P₁ P₂ * P₃ * sTildeBP p P₁ P₂ P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (l - 1) -
        eta p P₁ P₂ * P₃ * sTildeBP p P₁ P₂ P₃ *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (m - 1) -
        delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 - sBP p P₁ P₂ P₃) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) *
          ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) ^ (m - 1) *
          (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ (l - 1) +
        delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 - sBP p P₁ P₂ P₃) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) := by
  rw [piBP_def]; simp [show 1 ≤ n by omega, hmn, hlm, show m ≠ 0 by omega, show l ≠ 0 by omega]

/-- Evaluation $\pi_{(1, 0, 0)} = p P_1$ at the reset state $(1, 0, 0)$. -/
theorem piBP_one_zero_zero (p P₁ P₂ P₃ : ℝ) :
    piBP p P₁ P₂ P₃ (1, 0, 0) = p * P₁ := by
  rw [piBP_zero_zero p P₁ P₂ P₃ le_rfl]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one]; ring

/-! ### Structural Recurrences and Strict Positivity (Appendix D, Eqs. (64)–(87)) -/

private lemma denomSBP_sub_num (p P₁ P₂ P₃ : ℝ) :
    denomSBP p P₁ P₂ P₃ -
      (p * P₁ * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 + delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2) =
      eta p P₁ P₂ * (1 - delta p P₁ P₂) * (1 - delta₁ p P₁ P₂ P₃) := by
  rw [denomSBP_def, delta₁_def, delta_def, eta_def]; ring

/-- Factored complement formula
$1 - S = \frac{\eta (1 - \delta)(1 - \delta_1)}{\mathrm{denomSBP}}$ when
`denomSBP p P₁ P₂ P₃ > 0`. -/
theorem one_sub_sBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) :
    1 - sBP p P₁ P₂ P₃ =
      eta p P₁ P₂ * (1 - delta p P₁ P₂) * (1 - delta₁ p P₁ P₂ P₃) /
        denomSBP p P₁ P₂ P₃ := by
  rw [sBP_def, one_sub_div (ne_of_gt (denomSBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀)),
    denomSBP_sub_num]

/-- For every $(p, P_1, P_2, P_3) \in (0, 1)^4$, the empty-relay marginal $S$ is strictly
positive. -/
theorem sBP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    0 < sBP p P₁ P₂ P₃ := by
  rw [sBP_def]
  have hden := denomSBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀
  have hδ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hη := eta_pos hp₀ hP₁₁ hP₂₀
  have hδ₁_lt : delta p P₁ P₂ * (1 - P₃) < 1 := by
    simpa only [delta₁_def, mul_comm (1 - P₃)] using
      delta₁_lt_one hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁
  have h1 : 0 < p * P₁ * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 :=
    mul_pos (mul_pos hp₀ hP₁₀) (sq_pos_of_pos (sub_pos.mpr hδ₁_lt))
  have h2 : 0 ≤ delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 := by positivity
  exact div_pos (by linarith) hden

/-- For every $(p, P_1, P_2, P_3) \in (0, 1)^4$, the empty-relay marginal $S$ is strictly less
than $1$. -/
theorem sBP_lt_one {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    sBP p P₁ P₂ P₃ < 1 := by
  rw [← sub_pos, one_sub_sBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀]
  exact div_pos
    (mul_pos (mul_pos (eta_pos hp₀ hP₁₁ hP₂₀) (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀))
      (one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁))
    (denomSBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀)

/-- For every $(p, P_1, P_2, P_3) \in (0, 1)^4$, the constant $\widetilde{S}$ is strictly
positive. -/
lemma sTildeBP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    0 < sTildeBP p P₁ P₂ P₃ := by
  rw [sTildeBP_def]
  have hS0 := sBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hS1 := sBP_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hδ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hη := eta_pos hp₀ hP₁₁ hP₂₀
  positivity

/-- One-step empty-relay recurrence
$\pi_{(n,0,0)} = \pi_{(n-1,0,0)} \delta +
(S \eta [\delta(1 - P_3)]^{n-2} + (1 - S)\eta P_3 (n - 1)[\delta(1 - P_3)]^{n-2}) \delta P_3$
for $n \ge 2$. -/
theorem piBP_zero_zero_succ_rec (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    piBP p P₁ P₂ P₃ (n, 0, 0) =
      piBP p P₁ P₂ P₃ (n - 1, 0, 0) * delta p P₁ P₂ +
        (sBP p P₁ P₂ P₃ * eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2) +
          (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * ((n - 1 : ℕ) : ℝ) *
            (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2)) *
          (delta p P₁ P₂ * P₃) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [piBP_zero_zero p P₁ P₂ P₃ (by omega), piBP_zero_zero p P₁ P₂ P₃ (by omega),
    show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
    show k + 1 - 1 = k by omega]
  push_cast
  rw [pow_succ (delta p P₁ P₂) k, pow_succ (delta p P₁ P₂ * (1 - P₃)) k]
  ring

/-- Evaluation $t_1 = S \eta + (1 - S) \eta P_3$ of `middleMarginalBP` at $n = 1$. -/
theorem middleMarginalBP_one (p P₁ P₂ P₃ : ℝ) :
    middleMarginalBP p P₁ P₂ P₃ 1 =
      sBP p P₁ P₂ P₃ * eta p P₁ P₂ + (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ := by
  rw [middleMarginalBP_def, sTildeBP_def]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]; ring

/-- One-step recurrence
$t_n = t_{n-1}(\delta + \eta)(1 - P_3) + (1 - S)\eta P_3 [\delta(1 - P_3)]^{n-1}$
for `middleMarginalBP` when $n \ge 2$. -/
theorem middleMarginalBP_succ_rec (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    middleMarginalBP p P₁ P₂ P₃ n =
      middleMarginalBP p P₁ P₂ P₃ (n - 1) * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
        (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega]
  conv_lhs => rw [middleMarginalBP_def]
  conv_rhs => rw [middleMarginalBP_def]
  simp only [show 1 ≤ k + 2 by omega, show 1 ≤ k + 1 by omega, ↓reduceIte,
    show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
  rw [pow_succ ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) k,
    pow_succ (delta p P₁ P₂ * (1 - P₃)) k]
  ring

/-- Decomposition $\pi_{(n,m,0)} = \pi_{(n-m,0,0)} \eta [\delta(1 - P_3)]^{m-1} +
m t_{n-m} \eta P_3 [\delta(1 - P_3)]^{m-1}$ for $1 \le m < n$ when $\delta + \eta > 0$. -/
theorem piBP_nm0_eq_rec {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, 0) =
      piBP p P₁ P₂ P₃ (n - m, 0, 0) * eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) +
        (m : ℝ) * middleMarginalBP p P₁ P₂ P₃ (n - m) * eta p P₁ P₂ * P₃ *
          (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) := by
  have hnm : 1 ≤ n - m := by omega
  have hδη : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0 := by
    rw [delta_add_eta]; exact ne_of_gt (one_sub_p_mul_pos hp₀ hp₁ hP₁₁)
  rw [piBP_pos_zero p P₁ P₂ P₃ hm hmn, piBP_zero_zero p P₁ P₂ P₃ hnm, middleMarginalBP_def]
  simp only [hnm, ↓reduceIte]
  have hexp : n - 2 = (n - m - 1) + (m - 1) := by omega
  have hcast : ((n - m : ℕ) : ℝ) = ((n - m - 1 : ℕ) : ℝ) + 1 := by
    conv_lhs => rw [show n - m = (n - m - 1) + 1 by omega]
    push_cast; rfl
  rw [hexp, pow_add (delta p P₁ P₂), pow_add (delta p P₁ P₂ * (1 - P₃)),
    pow_add ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)), div_pow, hcast]
  simp only [mul_pow]
  field_simp
  ring

/-- Division-free representation $\pi_{(n,m,1)} =
\pi_{(n-m,0,0)} \eta^2 (1 - P_3)[(\delta + \eta)(1 - P_3)]^{m-2} +
\eta P_3 t_{n-m}([(\delta + \eta)(1 - P_3)]^{m-1} - [\delta(1 - P_3)]^{m-1})$ for
$2 \le m < n$. -/
theorem piBP_nm1_eq_compact {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₁ : P₂ < 1) {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, 1) =
      piBP p P₁ P₂ P₃ (n - m, 0, 0) * (eta p P₁ P₂) ^ 2 * (1 - P₃) *
          ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (m - 2) +
        eta p P₁ P₂ * P₃ * middleMarginalBP p P₁ P₂ P₃ (n - m) *
          (((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (m - 1) -
            (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1)) := by
  have hnm : 1 ≤ n - m := by omega
  have hδ : delta p P₁ P₂ ≠ 0 := ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)
  have hδη : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0 := by
    rw [delta_add_eta]; exact ne_of_gt (one_sub_p_mul_pos hp₀ hp₁ hP₁₁)
  rw [piBP_pos_pos p P₁ P₂ P₃ le_rfl (by omega : 1 < m) hmn,
    piBP_zero_zero p P₁ P₂ P₃ hnm, middleMarginalBP_def]
  simp only [hnm, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
  have hexp3 : n - 3 = (n - m - 1) + (m - 2) := by omega
  have hexp2 : n - 2 = (n - m - 1) + (m - 1) := by omega
  have hcast : ((n - m : ℕ) : ℝ) = ((n - m - 1 : ℕ) : ℝ) + 1 := by
    conv_lhs => rw [show n - m = (n - m - 1) + 1 by omega]
    push_cast; rfl
  rw [hexp3, hexp2, pow_add (delta p P₁ P₂), pow_add (delta p P₁ P₂ * (1 - P₃)),
    pow_add (delta p P₁ P₂ * (1 - P₃)) (n - m - 1) (m - 1),
    pow_add ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) (n - m - 1) (m - 1), hcast]
  simp only [div_pow, mul_pow]
  field_simp
  ring

/-- Geometric buffer-shift factorization
$\pi_{(n,m,l)} = \pi_{(n-l+1, m-l+1, 1)} [\delta(1 - P_3)]^{l-1}$ for $1 \le l < m < n$. -/
theorem piBP_nml_eq_nm1_mul_pow {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₁ : P₂ < 1) {n m l : ℕ} (hl : 1 ≤ l) (hlm : l < m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, l) =
      piBP p P₁ P₂ P₃ (n - l + 1, m - l + 1, 1) * (delta p P₁ P₂ * (1 - P₃)) ^ (l - 1) := by
  have hδ : delta p P₁ P₂ ≠ 0 := ne_of_gt (delta_pos hp₀ hp₁ hP₁₁ hP₂₁)
  have hδη : delta p P₁ P₂ + eta p P₁ P₂ ≠ 0 := by
    rw [delta_add_eta]; exact ne_of_gt (one_sub_p_mul_pos hp₀ hp₁ hP₁₁)
  rw [piBP_pos_pos p P₁ P₂ P₃ hl hlm hmn,
    piBP_pos_pos p P₁ P₂ P₃ le_rfl (by omega : 1 < m - l + 1) (by omega : m - l + 1 < n - l + 1)]
  simp only [Nat.sub_self, pow_zero, mul_one,
    show n - l + 1 - (m - l + 1) - 1 = n - m - 1 by omega]
  rw [show n - 3 = (n - l + 1 - 3) + (l - 1) by omega,
    show n - 2 = (n - l + 1 - 2) + (l - 1) by omega,
    show m - 2 = (m - l + 1 - 2) + (l - 1) by omega,
    show m - 1 = (m - l + 1 - 1) + (l - 1) by omega,
    pow_add (delta p P₁ P₂) (n - l + 1 - 3) (l - 1),
    pow_add (delta p P₁ P₂ * (1 - P₃)) (n - l + 1 - 3) (l - 1),
    pow_add (delta p P₁ P₂ * (1 - P₃)) (n - l + 1 - 2) (l - 1),
    pow_add ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) (n - l + 1 - 2) (l - 1),
    pow_add (((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) / delta p P₁ P₂) (m - l + 1 - 2) (l - 1),
    pow_add ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) (m - l + 1 - 2) (l - 1),
    pow_add ((delta p P₁ P₂ + eta p P₁ P₂) / delta p P₁ P₂) (m - l + 1 - 1) (l - 1),
    pow_add (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) (m - l + 1 - 1) (l - 1)]
  simp only [div_pow, mul_pow]
  field_simp

/-- Single-step diagonal recurrence
$\pi_{(n,m,l)} = \pi_{(n-1, m-1, l-1)} \delta (1 - P_3)$ for $2 \le l < m < n$. -/
theorem piBP_nml_succ_rec {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₁ : P₂ < 1) {n m l : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, l) =
      piBP p P₁ P₂ P₃ (n - 1, m - 1, l - 1) * (delta p P₁ P₂ * (1 - P₃)) := by
  conv_lhs => rw [piBP_nml_eq_nm1_mul_pow hp₀ hp₁ hP₁₁ hP₂₁ (by omega) hlm hmn]
  conv_rhs => rw [piBP_nml_eq_nm1_mul_pow hp₀ hp₁ hP₁₁ hP₂₁ (by omega) (by omega) (by omega)]
  rw [show n - 1 - (l - 1) + 1 = n - l + 1 by omega,
    show m - 1 - (l - 1) + 1 = m - l + 1 by omega]
  have hpow : (delta p P₁ P₂ * (1 - P₃)) ^ (l - 1) =
      (delta p P₁ P₂ * (1 - P₃)) ^ (l - 1 - 1) * (delta p P₁ P₂ * (1 - P₃)) := by
    rw [← pow_succ, show l - 1 - 1 + 1 = l - 1 by omega]
  rw [hpow]; ring

/-- Boundary balance identity
$\pi_{(n,m,1)} = \left(\sum_{j=0}^{m-2} \pi_{(n-1, m-1, j)}\right) \eta (1 - P_3)$
for $2 \le m < n$. -/
theorem piBP_nm1_eq_sum {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₁ : P₂ < 1) {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, 1) =
      (∑ j ∈ Finset.range (m - 1), piBP p P₁ P₂ P₃ (n - 1, m - 1, j)) *
        (eta p P₁ P₂ * (1 - P₃)) := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ n = d + m := ⟨n - m, by omega, by omega⟩
  clear hmn
  rw [show d + m - 1 = d + (m - 1) by omega]
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [show (2 : ℕ) - 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
    rw [piBP_nm1_eq_compact hp₀ hp₁ hP₁₁ hP₂₁ le_rfl (by omega : 2 < d + 2),
      piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ le_rfl (by omega : 1 < d + 1),
      show d + 2 - 2 = d by omega, show d + 1 - 1 = d by omega]
    simp only [Nat.sub_self, pow_zero, mul_one, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_one]
    ring
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have hsplit : (∑ j ∈ Finset.range (r + 2), piBP p P₁ P₂ P₃ (d + (r + 2), r + 2, j)) =
        piBP p P₁ P₂ P₃ (d + (r + 2), r + 2, 0) + piBP p P₁ P₂ P₃ (d + (r + 2), r + 2, 1) +
          ((∑ i ∈ Finset.range (r + 1), piBP p P₁ P₂ P₃ (d + (r + 1), r + 1, i)) -
            piBP p P₁ P₂ P₃ (d + (r + 1), r + 1, 0)) * (delta p P₁ P₂ * (1 - P₃)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ' (fun i ↦ piBP p P₁ P₂ P₃ (d + (r + 1), r + 1, i))]
      have hrec : (∑ i ∈ Finset.range r,
          piBP p P₁ P₂ P₃ (d + (r + 2), r + 2, i + 1 + 1)) =
          (∑ i ∈ Finset.range r, piBP p P₁ P₂ P₃ (d + (r + 1), r + 1, i + 1)) *
            (delta p P₁ P₂ * (1 - P₃)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir := Finset.mem_range.mp hi
        rw [piBP_nml_succ_rec hp₀ hp₁ hP₁₁ hP₂₁ (by omega) (by omega) (by omega),
          show d + (r + 2) - 1 = d + (r + 1) by omega,
          show r + 2 - 1 = r + 1 by omega, show i + 1 + 1 - 1 = i + 1 by omega]
      rw [hrec]; ring
    rw [show r + 2 - 1 = r + 1 by omega] at ih
    have hmul :
        (piBP p P₁ P₂ P₃ (d + (r + 2), r + 2, 0) + piBP p P₁ P₂ P₃ (d + (r + 2), r + 2, 1) +
            ((∑ i ∈ Finset.range (r + 1), piBP p P₁ P₂ P₃ (d + (r + 1), r + 1, i)) -
              piBP p P₁ P₂ P₃ (d + (r + 1), r + 1, 0)) * (delta p P₁ P₂ * (1 - P₃))) *
          (eta p P₁ P₂ * (1 - P₃)) =
        (piBP p P₁ P₂ P₃ (d + (r + 2), r + 2, 0) -
            piBP p P₁ P₂ P₃ (d + (r + 1), r + 1, 0) * (delta p P₁ P₂ * (1 - P₃))) *
          (eta p P₁ P₂ * (1 - P₃)) +
          piBP p P₁ P₂ P₃ (d + (r + 2), r + 2, 1) *
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) := by
      linear_combination -delta p P₁ P₂ * (1 - P₃) * ih
    rw [hsplit, hmul,
      piBP_nm1_eq_compact hp₀ hp₁ hP₁₁ hP₂₁ (by omega) (by omega : r + 2 + 1 < d + (r + 2 + 1)),
      piBP_nm1_eq_compact hp₀ hp₁ hP₁₁ hP₂₁ hk (by omega : r + 2 < d + (r + 2)),
      piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ (by omega) (by omega : r + 2 < d + (r + 2)),
      piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ (by omega) (by omega : r + 1 < d + (r + 1))]
    simp only [Nat.add_sub_cancel, show r + 2 + 1 - 2 = r + 1 by omega,
      show r + 2 + 1 - 1 = r + 2 by omega, show r + 2 - 2 = r by omega,
      show r + 2 - 1 = r + 1 by omega]
    push_cast
    rw [pow_succ ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) r,
      pow_succ ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) (r + 1),
      pow_succ (delta p P₁ P₂ * (1 - P₃)) r,
      pow_succ (delta p P₁ P₂ * (1 - P₃)) (r + 1)]
    ring

/-- Sum representation
$\pi_{(n,m,l)} = \left(\sum_{j=0}^{m-l-1} \pi_{(n-l, m-l, j)}\right)
\eta (1 - P_3) [\delta(1 - P_3)]^{l-1}$ for $1 \le l < m < n$. -/
theorem piBP_nml_eq_sum {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₁ : P₁ < 1)
    (hP₂₁ : P₂ < 1) {n m l : ℕ} (hl : 1 ≤ l) (hlm : l < m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, l) =
      (∑ j ∈ Finset.range (m - l), piBP p P₁ P₂ P₃ (n - l, m - l, j)) *
        (eta p P₁ P₂ * (1 - P₃)) * (delta p P₁ P₂ * (1 - P₃)) ^ (l - 1) := by
  rw [piBP_nml_eq_nm1_mul_pow hp₀ hp₁ hP₁₁ hP₂₁ hl hlm hmn,
    piBP_nm1_eq_sum hp₀ hp₁ hP₁₁ hP₂₁ (by omega : 2 ≤ m - l + 1)
      (by omega : m - l + 1 < n - l + 1),
    Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- Strict positivity of `middleMarginalBP p P₁ P₂ P₃ n` for all $n \ge 1$ and
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem middleMarginalBP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < middleMarginalBP p P₁ P₂ P₃ n := by
  have hS0 := sBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have h1S : 0 < 1 - sBP p P₁ P₂ P₃ :=
    sub_pos.mpr (sBP_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
  have hδ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hη := eta_pos hp₀ hP₁₁ hP₂₀
  have h1P₃ : 0 < 1 - P₃ := sub_pos.mpr hP₃₁
  induction n, hn using Nat.le_induction with
  | base => rw [middleMarginalBP_one]; positivity
  | succ k _ ih =>
    rw [middleMarginalBP_succ_rec p P₁ P₂ P₃ (by omega : 2 ≤ k + 1), Nat.add_sub_cancel]
    positivity

private lemma piBP_zero_zero_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < piBP p P₁ P₂ P₃ (n, 0, 0) := by
  have hS0 := sBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have h1S : 0 < 1 - sBP p P₁ P₂ P₃ :=
    sub_pos.mpr (sBP_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
  have hδ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hη := eta_pos hp₀ hP₁₁ hP₂₀
  have h1P₃ : 0 < 1 - P₃ := sub_pos.mpr hP₃₁
  induction n, hn using Nat.le_induction with
  | base => rw [piBP_one_zero_zero]; exact mul_pos hp₀ hP₁₀
  | succ k _ ih =>
    rw [piBP_zero_zero_succ_rec p P₁ P₂ P₃ (by omega : 2 ≤ k + 1), Nat.add_sub_cancel]
    positivity

private lemma piBP_nm1_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    0 < piBP p P₁ P₂ P₃ (n, m, 1) := by
  rw [piBP_nm1_eq_compact hp₀ hp₁ hP₁₁ hP₂₁ hm hmn]
  have h0 := piBP_zero_zero_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega : 1 ≤ n - m)
  have ht := middleMarginalBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega : 1 ≤ n - m)
  have hδ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hη := eta_pos hp₀ hP₁₁ hP₂₀
  have h1P₃ : 0 < 1 - P₃ := sub_pos.mpr hP₃₁
  have hsub : 0 ≤ ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ (m - 1) -
      (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) h1P₃.le) (m - 1))
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- Strict positivity of `piBP p P₁ P₂ P₃ s` on every valid state `s` (`IsValidState3D s`) for
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem piBP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {s : ℕ × ℕ × ℕ} (hs : IsValidState3D s) :
    0 < piBP p P₁ P₂ P₃ s := by
  rcases s with ⟨n, m, l⟩
  rw [isValidState3D_iff] at hs; dsimp at hs
  have hδ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hη := eta_pos hp₀ hP₁₁ hP₂₀
  have h1P₃ : 0 < 1 - P₃ := sub_pos.mpr hP₃₁
  rcases hs.2.2 with hlm | ⟨rfl, rfl⟩
  · by_cases hl0 : l = 0
    · subst hl0
      rw [piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ (by omega : 1 ≤ m) hs.2.1]
      have h0 := piBP_zero_zero_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega : 1 ≤ n - m)
      have ht := middleMarginalBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega : 1 ≤ n - m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hlm
      positivity
    · rw [piBP_nml_eq_nm1_mul_pow hp₀ hp₁ hP₁₁ hP₂₁ (by omega : 1 ≤ l) hlm hs.2.1]
      have h1 := piBP_nm1_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
        (by omega : 2 ≤ m - l + 1) (by omega : m - l + 1 < n - l + 1)
      positivity
  · exact piBP_zero_zero_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hs.1

/-- Nonnegativity of `piBP p P₁ P₂ P₃ s` on all triples $s \in \mathbb{N}^3$ for
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem piBP_nonneg {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (s : ℕ × ℕ × ℕ) :
    0 ≤ piBP p P₁ P₂ P₃ s := by
  by_cases hs : IsValidState3D s
  · exact (piBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hs).le
  · rw [piBP_of_not_valid p P₁ P₂ P₃ hs]

/-! ### Infinite Sums, Normalization, Stationarity, and Uniqueness -/

private lemma sBP_balance_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    sBP p P₁ P₂ P₃ - p * P₁ =
      sBP p P₁ P₂ P₃ * delta p P₁ P₂ +
        sBP p P₁ P₂ P₃ * delta p P₁ P₂ * eta p P₁ P₂ * P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) +
        (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 /
          (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 := by
  have hden := ne_of_gt (denomSBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀)
  have h1δ₁ : 1 - delta p P₁ P₂ * (1 - P₃) ≠ 0 := by
    simpa only [delta₁_def, mul_comm (1 - P₃)] using
      ne_of_gt (one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁)
  rw [sBP_def]; field_simp; rw [denomSBP_def, delta₁_def]; ring

private lemma abs_delta_mul_one_sub_lt_one {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃)
    (hP₃₁ : P₃ < 1) :
    |delta p P₁ P₂ * (1 - P₃)| < 1 := by
  simpa only [delta₁_def, mul_comm (1 - P₃)] using
    abs_delta₁_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- Empty-relay marginal summation identity $\sum_{n=0}^{\infty} \pi_{(n+1, 0, 0)} = S$ in
`HasSum` form on $(0, 1)^4$. -/
theorem hasSum_piBP_zero {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun n : ℕ ↦ piBP p P₁ P₂ P₃ (n + 1, 0, 0)) (sBP p P₁ P₂ P₃) := by
  have hδ := abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
  have hr := abs_delta_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hs1 := (hasSum_pow_of_abs_lt_one hδ).mul_left (p * P₁ + eta p P₁ P₂)
  have hs2 := (hasSum_pow_of_abs_lt_one hr).mul_left
    (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃)
  have hs3 := (hasSum_succ_mul_pow hr).mul_left
    ((1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃)
  have hval :
      (p * P₁ + eta p P₁ P₂) * (1 / (1 - delta p P₁ P₂)) -
        (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) *
          (1 / (1 - delta p P₁ P₂ * (1 - P₃))) -
        ((1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) *
          (1 / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2) = sBP p P₁ P₂ P₃ := by
    have h1δ : 1 - delta p P₁ P₂ ≠ 0 := ne_of_gt (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀)
    have h1r : 1 - delta p P₁ P₂ * (1 - P₃) ≠ 0 := by
      simpa only [delta₁_def, mul_comm (1 - P₃)] using
        ne_of_gt (one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁)
    have hden := ne_of_gt (denomSBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀)
    rw [← one_sub_delta p P₁ P₂, sBP_def]; field_simp
    rw [denomSBP_def, delta₁_def, delta_def, eta_def]; ring
  rw [← hval]
  refine ((hs1.sub hs2).sub hs3).congr_fun fun n ↦ ?_
  rw [piBP_zero_zero p P₁ P₂ P₃ (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]; ring

/-- `tsum` version of `hasSum_piBP_zero`. -/
theorem tsum_piBP_zero {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' n : ℕ, piBP p P₁ P₂ P₃ (n + 1, 0, 0)) = sBP p P₁ P₂ P₃ :=
  (hasSum_piBP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Occupied-relay marginal summation identity $\sum_{n=0}^{\infty} t_{n+1} = 1 - S$ in `HasSum`
form on $(0, 1)^4$. -/
theorem hasSum_middleMarginalBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun n : ℕ ↦ middleMarginalBP p P₁ P₂ P₃ (n + 1)) (1 - sBP p P₁ P₂ P₃) := by
  have hq : |(delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)| < 1 := by
    rw [delta_add_eta]; exact abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁
  have hr := abs_delta_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hs1 := (hasSum_pow_of_abs_lt_one hq).mul_left (sTildeBP p P₁ P₂ P₃)
  have hs2 := (hasSum_pow_of_abs_lt_one hr).mul_left
    ((1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * P₃)
  have hval :
      sTildeBP p P₁ P₂ P₃ * (1 / (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))) -
        ((1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * P₃) *
          (1 / (1 - delta p P₁ P₂ * (1 - P₃))) = 1 - sBP p P₁ P₂ P₃ := by
    have h1q : 1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 := by
      rw [delta_add_eta]; exact ne_of_gt (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁)
    have h1r : 1 - delta p P₁ P₂ * (1 - P₃) ≠ 0 := by
      simpa only [delta₁_def, mul_comm (1 - P₃)] using
        ne_of_gt (one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁)
    have hden := ne_of_gt (denomSBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀)
    rw [mul_one_div, mul_one_div, div_sub_div _ _ h1q h1r, div_eq_iff (mul_ne_zero h1q h1r),
      sTildeBP_def, one_sub_sBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀, sBP_def]
    field_simp
    rw [delta₁_def, delta_def, eta_def]; ring
  rw [← hval]
  refine (hs1.sub hs2).congr_fun fun n ↦ ?_
  rw [middleMarginalBP_def]; simp

/-- `tsum` version of `hasSum_middleMarginalBP`. -/
theorem tsum_middleMarginalBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' n : ℕ, middleMarginalBP p P₁ P₂ P₃ (n + 1)) = 1 - sBP p P₁ P₂ P₃ :=
  (hasSum_middleMarginalBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

private lemma middleMarginalBP_eq_conv_sum (p P₁ P₂ P₃ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    sBP p P₁ P₂ P₃ * eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) +
      (1 - sBP p P₁ P₂ P₃) * (m : ℝ) * eta p P₁ P₂ * P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) +
      (∑ j ∈ Finset.Ico 1 m,
        middleMarginalBP p P₁ P₂ P₃ (m - j) *
          (eta p P₁ P₂ * (1 - P₃) * (delta p P₁ P₂ * (1 - P₃)) ^ (j - 1))) =
      middleMarginalBP p P₁ P₂ P₃ m := by
  induction m, hm using Nat.le_induction with
  | base => simp [middleMarginalBP_one]
  | succ k hk ih =>
    have hsplit :
        (∑ j ∈ Finset.Ico 1 (k + 1),
            middleMarginalBP p P₁ P₂ P₃ (k + 1 - j) *
              (eta p P₁ P₂ * (1 - P₃) * (delta p P₁ P₂ * (1 - P₃)) ^ (j - 1))) =
          middleMarginalBP p P₁ P₂ P₃ k * (eta p P₁ P₂ * (1 - P₃)) +
            (delta p P₁ P₂ * (1 - P₃)) *
              ∑ i ∈ Finset.Ico 1 k,
                middleMarginalBP p P₁ P₂ P₃ (k - i) *
                  (eta p P₁ P₂ * (1 - P₃) * (delta p P₁ P₂ * (1 - P₃)) ^ (i - 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1)]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      have hbij : (∑ j ∈ Finset.Ico 2 (k + 1),
            middleMarginalBP p P₁ P₂ P₃ (k + 1 - j) *
              (eta p P₁ P₂ * (1 - P₃) * (delta p P₁ P₂ * (1 - P₃)) ^ (j - 1))) =
          ∑ i ∈ Finset.Ico 1 k,
            middleMarginalBP p P₁ P₂ P₃ (k - i) *
              (eta p P₁ P₂ * (1 - P₃) * (delta p P₁ P₂ * (1 - P₃)) ^ i) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨_, _⟩
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ hEq
          rcases Finset.mem_Ico.mp hj₁ with ⟨_, _⟩
          rcases Finset.mem_Ico.mp hj₂ with ⟨_, _⟩
          omega
        · intro i hi; rcases Finset.mem_Ico.mp hi with ⟨_, _⟩
          exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨_, _⟩
          rw [show k + 1 - j = k - (j - 1) by omega]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Ico.mp hi with ⟨hi1, _⟩
      obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ (delta p P₁ P₂ * (1 - P₃)) r]; ring
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at ih
    rw [hsplit, middleMarginalBP_succ_rec p P₁ P₂ P₃ (by omega : 2 ≤ r + 1 + 1),
      Nat.add_sub_cancel, pow_succ (delta p P₁ P₂ * (1 - P₃)) r]
    push_cast at ih ⊢
    linear_combination (delta p P₁ P₂ * (1 - P₃)) * ih

/-- Middle-coordinate fiber summation identity
$\sum_{k=0}^{\infty} \sum_{j=0}^{m-1} \pi_{(k+m+1, m, j)} = t_m$ for all $m \ge 1$ and
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_piBP_middle_fiber {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range m, piBP p P₁ P₂ P₃ (k + m + 1, m, j))
      (middleMarginalBP p P₁ P₂ P₃ m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hj0 : HasSum (fun k : ℕ ↦ piBP p P₁ P₂ P₃ (k + m + 1, m, 0))
        (sBP p P₁ P₂ P₃ * eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) +
          (1 - sBP p P₁ P₂ P₃) * (m : ℝ) * eta p P₁ P₂ * P₃ *
            (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1)) := by
      have hs0 := (hasSum_piBP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).mul_right
        (eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1))
      have hst := (hasSum_middleMarginalBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).mul_right
        ((m : ℝ) * eta p P₁ P₂ * P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1))
      have hval :
          sBP p P₁ P₂ P₃ * (eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1)) +
            (1 - sBP p P₁ P₂ P₃) *
              ((m : ℝ) * eta p P₁ P₂ * P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1)) =
            sBP p P₁ P₂ P₃ * eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) +
              (1 - sBP p P₁ P₂ P₃) * (m : ℝ) * eta p P₁ P₂ * P₃ *
                (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) := by ring
      rw [← hval]
      refine (hs0.add hst).congr_fun fun k ↦ ?_
      rw [piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ hm (by omega : m < k + m + 1),
        show k + m + 1 - m = k + 1 by omega]; ring
    have hjpos : ∀ j ∈ Finset.Ico 1 m,
        HasSum (fun k : ℕ ↦ piBP p P₁ P₂ P₃ (k + m + 1, m, j))
          (middleMarginalBP p P₁ P₂ P₃ (m - j) *
            (eta p P₁ P₂ * (1 - P₃) * (delta p P₁ P₂ * (1 - P₃)) ^ (j - 1))) := by
      intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hj1, hjm⟩
      refine ((ih (m - j) (by omega) (by omega)).mul_right
        (eta p P₁ P₂ * (1 - P₃) * (delta p P₁ P₂ * (1 - P₃)) ^ (j - 1))).congr_fun fun k ↦ ?_
      rw [piBP_nml_eq_sum hp₀ hp₁ hP₁₁ hP₂₁ hj1 hjm (by omega : m < k + m + 1),
        show k + m + 1 - j = k + (m - j) + 1 by omega, mul_assoc]
    rw [← middleMarginalBP_eq_conv_sum p P₁ P₂ P₃ hm]
    refine (hj0.add (hasSum_sum hjpos)).congr_fun fun k ↦ ?_
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]

private def swapFstSnd3D : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ where
  toFun s := (s.2.1, s.1, s.2.2)
  invFun s := (s.2.1, s.1, s.2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

private lemma hasSum_piBP_middle_zero_slice {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃)
    (hP₃₁ : P₃ < 1) :
    HasSum (fun nl : ℕ × ℕ ↦ piBP p P₁ P₂ P₃ (nl.1, 0, nl.2)) (sBP p P₁ P₂ P₃) := by
  let g : ℕ → ℕ × ℕ := fun k ↦ (k + 1, 0)
  have hg : Function.Injective g := fun a b hab ↦ by
    rcases Prod.mk.injEq _ _ _ _ |>.mp hab with ⟨_, _⟩; omega
  rw [← hg.hasSum_iff]
  · exact hasSum_piBP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  · intro ⟨n, l⟩ hnl
    refine piBP_of_not_valid p P₁ P₂ P₃ fun hv ↦ hnl ?_
    rw [isValidState3D_iff] at hv; dsimp at hv
    have hl0 : l = 0 := by rcases hv.2.2 with h | ⟨_, h⟩ <;> omega
    exact ⟨n - 1, Prod.ext (by dsimp [g]; omega) (by dsimp [g]; omega)⟩

private lemma hasSum_piBP_middle_pos_slice {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃)
    (hP₃₁ : P₃ < 1) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun nl : ℕ × ℕ ↦ piBP p P₁ P₂ P₃ (nl.1, m, nl.2))
      (middleMarginalBP p P₁ P₂ P₃ m) := by
  have hnn : ∀ nl : ℕ × ℕ, 0 ≤ piBP p P₁ P₂ P₃ (nl.1, m, nl.2) :=
    fun nl ↦ piBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (nl.1, m, nl.2)
  have hrow : ∀ n : ℕ,
      HasSum (fun l : ℕ ↦ piBP p P₁ P₂ P₃ (n, m, l))
        (∑ l ∈ Finset.range m, piBP p P₁ P₂ P₃ (n, m, l)) := fun n ↦
    hasSum_sum_of_ne_finset_zero fun l hl ↦
      piBP_of_not_valid p P₁ P₂ P₃ (by
        rw [Finset.mem_range] at hl; rw [isValidState3D_iff]; dsimp; omega)
  have hfib : HasSum (fun n : ℕ ↦ ∑ l ∈ Finset.range m, piBP p P₁ P₂ P₃ (n, m, l))
      (middleMarginalBP p P₁ P₂ P₃ m) := by
    rw [← hasSum_nat_add_iff' (m + 1)]
    have hz : (∑ n ∈ Finset.range (m + 1),
        ∑ l ∈ Finset.range m, piBP p P₁ P₂ P₃ (n, m, l)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun l _ ↦
        piBP_of_not_valid p P₁ P₂ P₃ (by
          have := Finset.mem_range.mp hn; rw [isValidState3D_iff]; dsimp; omega)
    rw [hz, sub_zero]
    exact (hasSum_piBP_middle_fiber hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hm).congr_fun
      fun k ↦ by rw [Nat.add_assoc]
  have hsum_nl : Summable (fun nl : ℕ × ℕ ↦ piBP p P₁ P₂ P₃ (nl.1, m, nl.2)) := by
    rw [summable_prod_of_nonneg hnn]
    exact ⟨fun n ↦ (hrow n).summable, hfib.summable.congr fun n ↦ (hrow n).tsum_eq.symm⟩
  have htsum : (∑' nl : ℕ × ℕ, piBP p P₁ P₂ P₃ (nl.1, m, nl.2)) =
      middleMarginalBP p P₁ P₂ P₃ m := by
    rw [hsum_nl.tsum_prod' (fun n ↦ (hrow n).summable)]
    simp_rw [(hrow _).tsum_eq]; exact hfib.tsum_eq
  exact htsum ▸ hsum_nl.hasSum

/-- Global `HasSum` normalization of `piBP p P₁ P₂ P₃` over $\mathbb{N}^3$ on $(0, 1)^4$. -/
theorem hasSum_piBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (piBP p P₁ P₂ P₃) 1 := by
  rw [← swapFstSnd3D.hasSum_iff]
  change HasSum (fun s : ℕ × ℕ × ℕ ↦ piBP p P₁ P₂ P₃ (s.2.1, s.1, s.2.2)) 1
  have hnn : ∀ s : ℕ × ℕ × ℕ, 0 ≤ piBP p P₁ P₂ P₃ (s.2.1, s.1, s.2.2) :=
    fun s ↦ piBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (s.2.1, s.1, s.2.2)
  have hslice : ∀ m : ℕ,
      HasSum (fun nl : ℕ × ℕ ↦ piBP p P₁ P₂ P₃ (nl.1, m, nl.2))
        (if m = 0 then sBP p P₁ P₂ P₃ else middleMarginalBP p P₁ P₂ P₃ m) := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte]
      exact hasSum_piBP_middle_zero_slice hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
    · simp only [hm0, ↓reduceIte]
      exact hasSum_piBP_middle_pos_slice hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega)
  have hm_sum : HasSum (fun m : ℕ ↦
      if m = 0 then sBP p P₁ P₂ P₃ else middleMarginalBP p P₁ P₂ P₃ m) 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact hasSum_middleMarginalBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hsumm : Summable (fun s : ℕ × ℕ × ℕ ↦ piBP p P₁ P₂ P₃ (s.2.1, s.1, s.2.2)) := by
    rw [summable_prod_of_nonneg hnn]
    exact ⟨fun m ↦ (hslice m).summable, hm_sum.summable.congr fun m ↦ (hslice m).tsum_eq.symm⟩
  have htsum : (∑' s : ℕ × ℕ × ℕ, piBP p P₁ P₂ P₃ (s.2.1, s.1, s.2.2)) = 1 := by
    rw [hsumm.tsum_prod' (fun m ↦ (hslice m).summable)]
    simp_rw [(hslice _).tsum_eq]; exact hm_sum.tsum_eq
  exact htsum ▸ hsumm.hasSum

/-- Summability of `piBP p P₁ P₂ P₃` over $\mathbb{N}^3$ on $(0, 1)^4$. -/
theorem summable_piBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Summable (piBP p P₁ P₂ P₃) :=
  (hasSum_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).summable

/-- `tsum` normalization $\sum_{s \in \mathbb{N}^3} \pi_s = 1$ for `piBP` on $(0, 1)^4$. -/
theorem tsum_piBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' s : ℕ × ℕ × ℕ, piBP p P₁ P₂ P₃ s) = 1 :=
  (hasSum_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Three-regime total probability identity
$\sum_{n=1}^{\infty} \pi_{(n,0,0)} + \sum_{n=2}^{\infty} \sum_{m=1}^{n-1} \pi_{(n,m,0)} +
\sum_{n=3}^{\infty} \sum_{m=2}^{n-1} \sum_{l=1}^{m-1} \pi_{(n,m,l)} = 1$ on $(0, 1)^4$. -/
theorem total_sum_piBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' n : ℕ, piBP p P₁ P₂ P₃ (n + 1, 0, 0)) +
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), piBP p P₁ P₂ P₃ (n + 2, m, 0)) +
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 2 (n + 3), ∑ l ∈ Finset.Ico 1 m,
        piBP p P₁ P₂ P₃ (n + 3, m, l)) = 1 := by
  rw [← tsum_stateSpace3D_eq (summable_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (fun _ hs ↦ piBP_of_not_valid p P₁ P₂ P₃ hs)]
  exact tsum_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- Normalization `HasSum` of `piBP` restricted to the canonical state space `State3D` on
$(0, 1)^4$. -/
theorem hasSum_piBP_state3D {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun s : State3D ↦ piBP p P₁ P₂ P₃ s.1) 1 := by
  change HasSum (piBP p P₁ P₂ P₃ ∘ (Subtype.val : State3D → ℕ × ℕ × ℕ)) 1
  rw [Subtype.val_injective.hasSum_iff fun s hs ↦
    piBP_of_not_valid p P₁ P₂ P₃ fun hv ↦ hs ⟨⟨s, hv⟩, rfl⟩]
  exact hasSum_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- The explicit closed-form distribution `piBP` satisfies the six-equation stationary balance
system `IsStationaryBP` for all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem isStationaryBP_piBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    IsStationaryBP p P₁ P₂ P₃ (piBP p P₁ P₂ P₃) := by
  rw [isStationaryBP_def]
  refine ⟨fun s hs ↦ piBP_of_not_valid p P₁ P₂ P₃ hs,
    fun n m l hl hlm hmn ↦ piBP_nml_succ_rec hp₀ hp₁ hP₁₁ hP₂₁ hl hlm hmn,
    fun n m hm hmn ↦ piBP_nm1_eq_sum hp₀ hp₁ hP₁₁ hP₂₁ hm hmn, ?_, ?_, ?_, ?_⟩
  · intro n m hm hmn
    have hcol : HasSum (fun k : ℕ ↦ piBP p P₁ P₂ P₃ (k + n, n - 1, m - 1))
        (middleMarginalBP p P₁ P₂ P₃ (n - m) *
          ((eta p P₁ P₂ * (1 - P₃)) * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 2))) := by
      refine ((hasSum_piBP_middle_fiber hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
        (by omega : 1 ≤ n - m)).mul_right
        ((eta p P₁ P₂ * (1 - P₃)) * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 2))).congr_fun fun k ↦ ?_
      rw [piBP_nml_eq_sum hp₀ hp₁ hP₁₁ hP₂₁ (by omega) (by omega) (by omega),
        show k + n - (m - 1) = k + (n - m) + 1 by omega,
        show n - 1 - (m - 1) = n - m by omega, show m - 1 - 1 = m - 2 by omega, mul_assoc]
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    rw [hcol.tsum_eq, piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ (by omega) hmn,
      piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ (by omega) (by omega : r + 2 - 1 < n - 1),
      show n - 1 - (r + 2 - 1) = n - (r + 2) by omega,
      show r + 2 - 1 = r + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel,
      pow_succ (delta p P₁ P₂ * (1 - P₃)) r]
    push_cast; ring
  · intro n hn
    have hfib : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (n - 1), piBP p P₁ P₂ P₃ (k + n, n - 1, j))
        (middleMarginalBP p P₁ P₂ P₃ (n - 1)) :=
      (hasSum_piBP_middle_fiber hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
        (by omega : 1 ≤ n - 1)).congr_fun fun k ↦ by
        rw [show k + (n - 1) + 1 = k + n by omega]
    rw [hfib.tsum_eq, piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ le_rfl (by omega : 1 < n)]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one]; ring
  · intro n hn
    have hcol : HasSum (fun k : ℕ ↦ piBP p P₁ P₂ P₃ (k + n, n - 1, 0))
        (sBP p P₁ P₂ P₃ * (eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2)) +
          (1 - sBP p P₁ P₂ P₃) *
            (eta p P₁ P₂ * P₃ * ((n - 1 : ℕ) : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2))) := by
      have hs0 := (hasSum_piBP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).mul_right
        (eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2))
      have hst := (hasSum_middleMarginalBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).mul_right
        (eta p P₁ P₂ * P₃ * ((n - 1 : ℕ) : ℝ) * (delta p P₁ P₂ * (1 - P₃)) ^ (n - 2))
      refine (hs0.add hst).congr_fun fun k ↦ ?_
      rw [piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ (by omega : 1 ≤ n - 1) (by omega : n - 1 < k + n),
        show k + n - (n - 1) = k + 1 by omega, show n - 1 - 1 = n - 2 by omega]; ring
    rw [hcol.tsum_eq, piBP_zero_zero_succ_rec p P₁ P₂ P₃ hn]; ring
  · rw [total_sum_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁, one_mul, piBP_one_zero_zero]

private lemma isStationaryBP_nml_eq_sum {p P₁ P₂ P₃ : ℝ} {π : ℕ × ℕ × ℕ → ℝ}
    (hstat : IsStationaryBP p P₁ P₂ P₃ π) {l : ℕ} (hl : 1 ≤ l) {n m : ℕ}
    (hlm : l < m) (hmn : m < n) :
    π (n, m, l) =
      (∑ j ∈ Finset.range (m - l), π (n - l, m - l, j)) * (eta p P₁ P₂ * (1 - P₃)) *
        (delta p P₁ P₂ * (1 - P₃)) ^ (l - 1) := by
  obtain ⟨_, h1, h2, _, _, _, _⟩ := (isStationaryBP_def p P₁ P₂ P₃ π).mp hstat
  set r := delta p P₁ P₂ * (1 - P₃)
  induction l, hl using Nat.le_induction generalizing n m with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one]; exact h2 n m (by omega) hmn
  | succ k hk ih =>
    rw [h1 n m (k + 1) (by omega) hlm hmn, Nat.add_sub_cancel,
      ih (by omega : k < m - 1) (by omega : m - 1 < n - 1),
      show n - 1 - k = n - (k + 1) by omega, show m - 1 - k = m - (k + 1) by omega,
      show k = (k - 1) + 1 by omega, pow_succ r (k - 1), show (k - 1) + 1 = k by omega]; ring

private lemma isStationaryBP_nm0_eq_rec {p P₁ P₂ P₃ : ℝ} {π : ℕ × ℕ × ℕ → ℝ}
    (hstat : IsStationaryBP p P₁ P₂ P₃ π) {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hmn : m < n) :
    π (n, m, 0) =
      π (n - m, 0, 0) * eta p P₁ P₂ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) +
        (m : ℝ) * (∑' k : ℕ, ∑ j ∈ Finset.range (n - m), π (k + (n - m) + 1, n - m, j)) *
          eta p P₁ P₂ * P₃ * (delta p P₁ P₂ * (1 - P₃)) ^ (m - 1) := by
  obtain ⟨_, _, _, h3, h4, _, _⟩ := (isStationaryBP_def p P₁ P₂ P₃ π).mp hstat
  set r := delta p P₁ P₂ * (1 - P₃)
  let t : ℕ → ℝ := fun d ↦ ∑' k : ℕ, ∑ j ∈ Finset.range d, π (k + d + 1, d, j)
  change π (n, m, 0) =
    π (n - m, 0, 0) * eta p P₁ P₂ * r ^ (m - 1) +
      (m : ℝ) * t (n - m) * eta p P₁ P₂ * P₃ * r ^ (m - 1)
  induction m, hm using Nat.le_induction generalizing n with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul]
    rw [h4 n (by omega : 2 ≤ n)]
    have heq_t : (∑' k : ℕ, ∑ j ∈ Finset.range (n - 1), π (k + n, n - 1, j)) = t (n - 1) :=
      tsum_congr fun k ↦ by rw [show k + n = k + (n - 1) + 1 by omega]
    rw [heq_t]; ring
  | succ k hk ih =>
    have hcol : (∑' i : ℕ, π (i + n, n - 1, k)) =
        t (n - (k + 1)) * (eta p P₁ P₂ * (1 - P₃) * r ^ (k - 1)) := by
      have hcongr : (fun i : ℕ ↦ π (i + n, n - 1, k)) =
          fun i : ℕ ↦ (∑ j ∈ Finset.range (n - (k + 1)),
            π (i + (n - (k + 1)) + 1, n - (k + 1), j)) *
            (eta p P₁ P₂ * (1 - P₃) * r ^ (k - 1)) := by
        ext i
        rw [isStationaryBP_nml_eq_sum hstat hk (by omega : k < n - 1) (by omega : n - 1 < i + n),
          show i + n - k = i + (n - (k + 1)) + 1 by omega,
          show n - 1 - k = n - (k + 1) by omega, mul_assoc]
      rw [hcongr, tsum_mul_right]
    rw [h3 n (k + 1) (by omega) hmn, Nat.add_sub_cancel, hcol,
      ih (by omega : k < n - 1), show n - 1 - k = n - (k + 1) by omega,
      show k = (k - 1) + 1 by omega, pow_succ r (k - 1), show (k - 1) + 1 = k by omega]
    push_cast; dsimp [r]; ring

private lemma middle_fiber_partition_of_hasSum {π : ℕ × ℕ × ℕ → ℝ}
    (hzero : ∀ s, ¬IsValidState3D s → π s = 0) (hπ_hasSum : HasSum π 1) :
    Summable (fun d : ℕ ↦ ∑' k : ℕ, ∑ j ∈ Finset.range (d + 1), π (k + (d + 1) + 1, d + 1, j)) ∧
      (∑' d : ℕ, ∑' k : ℕ, ∑ j ∈ Finset.range (d + 1), π (k + (d + 1) + 1, d + 1, j)) =
        1 - ∑' k : ℕ, π (k + 1, 0, 0) := by
  have hF_sum : Summable (fun s : ℕ × ℕ × ℕ ↦ π (s.2.1, s.1, s.2.2)) :=
    swapFstSnd3D.summable_iff.mpr hπ_hasSum.summable
  have hF_tot : (∑' s : ℕ × ℕ × ℕ, π (s.2.1, s.1, s.2.2)) = 1 := by
    have hswap := swapFstSnd3D.tsum_eq π
    dsimp [swapFstSnd3D] at hswap
    rw [hswap, hπ_hasSum.tsum_eq]
  have hm_sum : Summable (fun m : ℕ ↦ ∑' nl : ℕ × ℕ, π (nl.1, m, nl.2)) := hF_sum.prod
  have hm_tot : (∑' m : ℕ, ∑' nl : ℕ × ℕ, π (nl.1, m, nl.2)) = 1 := by
    rw [← hF_sum.tsum_prod' (fun m ↦ hF_sum.prod_factor m)]; exact hF_tot
  have hm0 : (∑' nl : ℕ × ℕ, π (nl.1, 0, nl.2)) = ∑' k : ℕ, π (k + 1, 0, 0) := by
    let g : ℕ → ℕ × ℕ := fun k ↦ (k + 1, 0)
    have hg : Function.Injective g := fun a b hab ↦ by
      rcases Prod.mk.injEq _ _ _ _ |>.mp hab with ⟨_, _⟩; omega
    symm
    refine hg.tsum_eq (f := fun nl : ℕ × ℕ ↦ π (nl.1, 0, nl.2)) fun ⟨n, l⟩ hne ↦ ?_
    by_contra hnr
    exact hne (hzero (n, 0, l) fun hv ↦ hnr (by
      rw [isValidState3D_iff] at hv; dsimp at hv
      have hl0 : l = 0 := by rcases hv.2.2 with h | ⟨_, h⟩ <;> omega
      exact ⟨n - 1, Prod.ext (by dsimp [g]; omega) (by dsimp [g]; omega)⟩))
  have hm_pos : ∀ d : ℕ, (∑' nl : ℕ × ℕ, π (nl.1, d + 1, nl.2)) =
      ∑' k : ℕ, ∑ j ∈ Finset.range (d + 1), π (k + (d + 1) + 1, d + 1, j) := fun d ↦ by
    have hprod := hF_sum.prod_factor (d + 1)
    rw [hprod.tsum_prod' (fun n ↦ hprod.prod_factor n)]
    have hrow : ∀ n : ℕ, (∑' l : ℕ, π (n, d + 1, l)) =
        ∑ j ∈ Finset.range (d + 1), π (n, d + 1, j) := fun n ↦
      tsum_eq_sum fun l hl ↦ hzero (n, d + 1, l) (by
        rw [Finset.mem_range] at hl; rw [isValidState3D_iff]; dsimp; omega)
    have hn_sum : Summable (fun n : ℕ ↦ ∑ j ∈ Finset.range (d + 1), π (n, d + 1, j)) :=
      hprod.prod.congr hrow
    simp_rw [hrow]; rw [← hn_sum.sum_add_tsum_nat_add (d + 2)]
    have hz : (∑ n ∈ Finset.range (d + 2),
        ∑ j ∈ Finset.range (d + 1), π (n, d + 1, j)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun j _ ↦
        hzero (n, d + 1, j) (by
          have := Finset.mem_range.mp hn; rw [isValidState3D_iff]; dsimp; omega)
    rw [hz, zero_add]; exact tsum_congr fun k ↦ by rw [Nat.add_assoc]
  have ht_sum : Summable (fun d : ℕ ↦
      ∑' k : ℕ, ∑ j ∈ Finset.range (d + 1), π (k + (d + 1) + 1, d + 1, j)) :=
    ((summable_nat_add_iff 1).mpr hm_sum).congr hm_pos
  rw [hm_sum.tsum_eq_zero_add, hm0] at hm_tot
  simp_rw [hm_pos] at hm_tot; exact ⟨ht_sum, by linarith⟩

private lemma eq_zero_zero_of_isStationaryBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) {π : ℕ × ℕ × ℕ → ℝ}
    (hstat : IsStationaryBP p P₁ P₂ P₃ π) (hπ_hasSum : HasSum π 1) :
    (∑' k : ℕ, π (k + 1, 0, 0)) = sBP p P₁ P₂ P₃ ∧
      ∀ n : ℕ, 1 ≤ n → π (n, 0, 0) = piBP p P₁ P₂ P₃ (n, 0, 0) := by
  obtain ⟨hzero, _, _, _, _, h5, h6⟩ := (isStationaryBP_def p P₁ P₂ P₃ π).mp hstat
  have hcol0 : Summable (fun k : ℕ ↦ π (k + 1, 0, 0)) :=
    hπ_hasSum.summable.comp_injective fun x y hxy ↦ by
      rcases Prod.mk.injEq _ _ _ _ |>.mp hxy with ⟨_, _⟩; omega
  have htot3 :
      (∑' n : ℕ, π (n + 1, 0, 0)) +
        (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m, 0)) +
        (∑' n : ℕ, ∑ m ∈ Finset.Ico 2 (n + 3), ∑ l ∈ Finset.Ico 1 m, π (n + 3, m, l)) = 1 := by
    rw [← tsum_stateSpace3D_eq hπ_hasSum.summable hzero]; exact hπ_hasSum.tsum_eq
  have hπ100 : π (1, 0, 0) = p * P₁ := by rw [h6, htot3, one_mul]
  set r := delta p P₁ P₂ * (1 - P₃)
  set S' : ℝ := ∑' k : ℕ, π (k + 1, 0, 0)
  have ht_part := middle_fiber_partition_of_hasSum hzero hπ_hasSum
  have h_eq70 : ∀ n : ℕ, 2 ≤ n →
      π (n, 0, 0) =
        π (n - 1, 0, 0) * delta p P₁ P₂ +
          (S' * eta p P₁ P₂ * r ^ (n - 2) +
            (1 - S') * eta p P₁ P₂ * P₃ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) *
            (delta p P₁ P₂ * P₃) := by
    intro n hn
    have hcol : (∑' k : ℕ, π (k + n, n - 1, 0)) =
        S' * eta p P₁ P₂ * r ^ (n - 2) +
          (1 - S') * eta p P₁ P₂ * P₃ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2) := by
      have hs0 := hcol0.mul_right (eta p P₁ P₂ * r ^ (n - 2))
      have hst := ht_part.1.mul_right (eta p P₁ P₂ * P₃ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2))
      have hcongr : (fun k : ℕ ↦ π (k + n, n - 1, 0)) =
          fun k : ℕ ↦ π (k + 1, 0, 0) * (eta p P₁ P₂ * r ^ (n - 2)) +
            (∑' i : ℕ, ∑ j ∈ Finset.range (k + 1), π (i + (k + 1) + 1, k + 1, j)) *
              (eta p P₁ P₂ * P₃ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) := by
        ext k
        rw [isStationaryBP_nm0_eq_rec hstat (by omega : 1 ≤ n - 1) (by omega : n - 1 < k + n),
          show k + n - (n - 1) = k + 1 by omega, show n - 1 - 1 = n - 2 by omega]; ring
      rw [hcongr, hs0.tsum_add hst, tsum_mul_right, tsum_mul_right, ht_part.2]
      dsimp [S']; ring
    rw [h5 n hn, hcol]
  have hS'_eq : S' = sBP p P₁ P₂ P₃ := by
    have hr := abs_delta_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
    have hs_tail : HasSum (fun k : ℕ ↦ π (k + 2, 0, 0))
        (S' * delta p P₁ P₂ +
          S' * delta p P₁ P₂ * eta p P₁ P₂ * P₃ * (1 / (1 - r)) +
          (1 - S') * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 / (1 - r) ^ 2)) := by
      have hs1 := hcol0.hasSum.mul_right (delta p P₁ P₂)
      have hs2 := (hasSum_pow_of_abs_lt_one hr).mul_left
        (S' * delta p P₁ P₂ * eta p P₁ P₂ * P₃)
      have hs3 := (hasSum_succ_mul_pow hr).mul_left
        ((1 - S') * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2)
      refine ((hs1.add hs2).add hs3).congr_fun fun k ↦ ?_
      rw [h_eq70 (k + 2) (by omega), show k + 2 - 1 = k + 1 by omega,
        show k + 2 - 2 = k by omega]; dsimp [r]; ring
    have hshift : S' = π (1, 0, 0) + ∑' k : ℕ, π (k + 2, 0, 0) := by
      simpa only [zero_add, Nat.add_assoc] using hcol0.tsum_eq_zero_add
    rw [hπ100, hs_tail.tsum_eq] at hshift
    have hbal_S := sBP_balance_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
    have h1r : 1 - r ≠ 0 := by
      dsimp [r]
      simpa only [delta₁_def, mul_comm (1 - P₃)] using
        ne_of_gt (one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁)
    have hden_pos := denomSBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀
    have hmul_den : (S' - sBP p P₁ P₂ P₃) * denomSBP p P₁ P₂ P₃ = 0 := by
      have hdiff : (S' - p * P₁ -
          (S' * delta p P₁ P₂ +
            S' * delta p P₁ P₂ * eta p P₁ P₂ * P₃ * (1 / (1 - r)) +
            (1 - S') * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 / (1 - r) ^ 2))) -
          (sBP p P₁ P₂ P₃ - p * P₁ -
          (sBP p P₁ P₂ P₃ * delta p P₁ P₂ +
            sBP p P₁ P₂ P₃ * delta p P₁ P₂ * eta p P₁ P₂ * P₃ / (1 - r) +
            (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 / (1 - r) ^ 2)) = 0 := by
        dsimp [r]; linarith
      have hid : (S' - sBP p P₁ P₂ P₃) * denomSBP p P₁ P₂ P₃ =
          ((S' - p * P₁ -
            (S' * delta p P₁ P₂ +
              S' * delta p P₁ P₂ * eta p P₁ P₂ * P₃ * (1 / (1 - r)) +
              (1 - S') * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (1 / (1 - r) ^ 2))) -
          (sBP p P₁ P₂ P₃ - p * P₁ -
            (sBP p P₁ P₂ P₃ * delta p P₁ P₂ +
              sBP p P₁ P₂ P₃ * delta p P₁ P₂ * eta p P₁ P₂ * P₃ / (1 - r) +
              (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 / (1 - r) ^ 2))) *
          (1 - r) ^ 2 := by
        rw [denomSBP_def, delta₁_def]; dsimp [r] at h1r ⊢; field_simp; ring
      rw [hid, hdiff, zero_mul]
    rcases mul_eq_zero.mp hmul_den with h0 | h0 <;> linarith
  refine ⟨hS'_eq, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rw [hπ100, piBP_one_zero_zero]
  | succ k _ ih =>
    rw [h_eq70 (k + 1) (by omega), piBP_zero_zero_succ_rec p P₁ P₂ P₃ (by omega),
      Nat.add_sub_cancel, ih, hS'_eq]

/-- Uniqueness of the 3D stationary distribution: any state distribution $\pi : \mathbb{N}^3 \to
\mathbb{R}$ satisfying `IsStationaryBP p P₁ P₂ P₃ π` and normalized on `State3D`
($\sum_{s \in \mathrm{State3D}} \pi(s) = 1$) equals `piBP p P₁ P₂ P₃` for all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem eq_piBP_of_isStationaryBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) {π : ℕ × ℕ × ℕ → ℝ}
    (hstat : IsStationaryBP p P₁ P₂ P₃ π) (hsum : HasSum (fun s : State3D ↦ π s.1) 1) :
    π = piBP p P₁ P₂ P₃ := by
  have hzero : ∀ s, ¬IsValidState3D s → π s = 0 := ((isStationaryBP_def p P₁ P₂ P₃ π).mp hstat).1
  have hπ_hasSum : HasSum π 1 := by
    have h' : HasSum (π ∘ (Subtype.val : State3D → ℕ × ℕ × ℕ)) 1 := hsum
    rwa [Subtype.val_injective.hasSum_iff fun s hs ↦
      hzero s fun hv ↦ hs ⟨⟨s, hv⟩, rfl⟩] at h'
  have hcol_summable : ∀ a m l : ℕ, Summable (fun k : ℕ ↦ π (k + a, m, l)) := fun a m l ↦
    hπ_hasSum.summable.comp_injective fun x y hxy ↦ by
      rcases Prod.mk.injEq _ _ _ _ |>.mp hxy with ⟨_, _⟩; omega
  have hfib_summable : ∀ d : ℕ,
      Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range d, π (k + d + 1, d, j)) :=
    fun d ↦ summable_sum fun j _ ↦ by
      simpa only [Nat.add_assoc] using hcol_summable (d + 1) d j
  obtain ⟨hS'_eq, h_zero_eq⟩ :=
    eq_zero_zero_of_isStationaryBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hstat hπ_hasSum
  have ht_partition := middle_fiber_partition_of_hasSum hzero hπ_hasSum
  set r := delta p P₁ P₂ * (1 - P₃)
  let t : ℕ → ℝ := fun d ↦ ∑' k : ℕ, ∑ j ∈ Finset.range d, π (k + d + 1, d, j)
  have ht_eq : ∀ d : ℕ, 1 ≤ d → t d = middleMarginalBP p P₁ P₂ P₃ d := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      have hj0 : HasSum (fun k : ℕ ↦ π (k + d + 1, d, 0))
          (sBP p P₁ P₂ P₃ * eta p P₁ P₂ * r ^ (d - 1) +
            (1 - sBP p P₁ P₂ P₃) * (d : ℝ) * eta p P₁ P₂ * P₃ * r ^ (d - 1)) := by
        have hs0 := (hcol_summable 1 0 0).hasSum.mul_right (eta p P₁ P₂ * r ^ (d - 1))
        have hst := ht_partition.1.hasSum.mul_right ((d : ℝ) * eta p P₁ P₂ * P₃ * r ^ (d - 1))
        have hsum_val : (∑' k : ℕ, π (k + 1, 0, 0)) * (eta p P₁ P₂ * r ^ (d - 1)) +
            (∑' k : ℕ, t (k + 1)) * ((d : ℝ) * eta p P₁ P₂ * P₃ * r ^ (d - 1)) =
            sBP p P₁ P₂ P₃ * eta p P₁ P₂ * r ^ (d - 1) +
              (1 - sBP p P₁ P₂ P₃) * (d : ℝ) * eta p P₁ P₂ * P₃ * r ^ (d - 1) := by
          dsimp [t]; rw [ht_partition.2, hS'_eq]; ring
        rw [← hsum_val]
        refine (hs0.add hst).congr_fun fun k ↦ ?_
        rw [isStationaryBP_nm0_eq_rec hstat hd (by omega : d < k + d + 1),
          show k + d + 1 - d = k + 1 by omega]; ring
      have hjpos : ∀ j ∈ Finset.Ico 1 d,
          HasSum (fun k : ℕ ↦ π (k + d + 1, d, j))
            (middleMarginalBP p P₁ P₂ P₃ (d - j) *
              (eta p P₁ P₂ * (1 - P₃) * r ^ (j - 1))) := by
        intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hjd⟩
        have hfib_dj : HasSum (fun k : ℕ ↦
            ∑ y ∈ Finset.range (d - j), π (k + (d - j) + 1, d - j, y))
            (middleMarginalBP p P₁ P₂ P₃ (d - j)) := by
          rw [← ih (d - j) (by omega) (by omega)]; exact (hfib_summable (d - j)).hasSum
        refine (hfib_dj.mul_right (eta p P₁ P₂ * (1 - P₃) * r ^ (j - 1))).congr_fun fun k ↦ ?_
        rw [isStationaryBP_nml_eq_sum hstat hj1 hjd (by omega : d < k + d + 1),
          show k + d + 1 - j = k + (d - j) + 1 by omega, mul_assoc]
      have hcomb : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range d, π (k + d + 1, d, j))
          (middleMarginalBP p P₁ P₂ P₃ d) := by
        rw [← middleMarginalBP_eq_conv_sum p P₁ P₂ P₃ hd]
        dsimp [r] at hj0 hjpos
        refine (hj0.add (hasSum_sum hjpos)).congr_fun fun k ↦ ?_
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d)]
      exact hcomb.tsum_eq
  have h_nm0_eq : ∀ n m : ℕ, 1 ≤ m → m < n → π (n, m, 0) = piBP p P₁ P₂ P₃ (n, m, 0) := by
    intro n m hm hmn; dsimp [t] at ht_eq
    rw [isStationaryBP_nm0_eq_rec hstat hm hmn, piBP_nm0_eq_rec hp₀ hp₁ hP₁₁ hm hmn,
      h_zero_eq (n - m) (by omega), ht_eq (n - m) (by omega)]
  have h_nml_eq : ∀ m : ℕ, ∀ n l : ℕ, 1 ≤ l → l < m → m < n →
      π (n, m, l) = piBP p P₁ P₂ P₃ (n, m, l) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n l hl hlm hmn
      rw [isStationaryBP_nml_eq_sum hstat hl hlm hmn, piBP_nml_eq_sum hp₀ hp₁ hP₁₁ hP₂₁ hl hlm hmn]
      congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0; exact h_nm0_eq (n - l) (m - l) (by omega) (by omega)
      · exact ih (m - l) (by omega) (n - l) j (by omega) hjlt (by omega)
  ext ⟨n, m, l⟩
  by_cases hv : IsValidState3D (n, m, l)
  · rw [isValidState3D_iff] at hv; dsimp at hv
    rcases hv.2.2 with hlm | ⟨rfl, rfl⟩
    · by_cases hl0 : l = 0
      · subst hl0; exact h_nm0_eq n m (by omega) hv.2.1
      · exact h_nml_eq m n l (by omega) hlm hv.2.1
    · exact h_zero_eq n hv.1
  · rw [hzero (n, m, l) hv, piBP_of_not_valid p P₁ P₂ P₃ hv]

/-! ### Canonical `PMF State3D`, `Kernel.Invariant`, and `markovChainLaw` Stationarity -/

/-- Canonical stationary `PMF State3D` of the three-dimensional size-1 buffer AoI Markov chain
$AoI_B^P$ for $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
noncomputable def stationaryPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : PMF State3D :=
  pmfOfWeights (fun s : State3D ↦ piBP p P₁ P₂ P₃ s.1)
    (fun s ↦ (piBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
    (hasSum_piBP_state3D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Definitional unfolding of `stationaryPMFBP`. -/
lemma stationaryPMFBP_def {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
      pmfOfWeights (fun s : State3D ↦ piBP p P₁ P₂ P₃ s.1)
        (fun s ↦ (piBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
        (hasSum_piBP_state3D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by rfl

/-- Pointwise evaluation of `stationaryPMFBP` at a valid state `s : State3D`. -/
@[simp, grind =]
lemma stationaryPMFBP_apply {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (s : State3D) :
    stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s =
      ENNReal.ofReal (piBP p P₁ P₂ P₃ s.1) := by
  rw [stationaryPMFBP_def, pmfOfWeights_apply]

/-- Singleton real probability of `(stationaryPMFBP ...).toMeasure` at a valid state `s`. -/
@[simp, grind =]
lemma toMeasure_stationaryPMFBP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (s : State3D) :
    (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {s} =
      piBP p P₁ P₂ P₃ s.1 := by
  rw [stationaryPMFBP_def, toMeasure_pmfOfWeights_real_singleton]

/-- `(stationaryPMFBP ...).toMeasure` is invariant under `kernelBP` on $(0, 1)^4$. -/
theorem invariant_kernelBP_stationaryPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (kernelBP hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le).Invariant
      (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [invariant_kernelBP_iff_isStationaryBP]
  have heq : (fun s : ℕ × ℕ × ℕ ↦
      if h : IsValidState3D s then
        (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {⟨s, h⟩}
      else 0) = piBP p P₁ P₂ P₃ := by
    ext s; by_cases h : IsValidState3D s
    · simp only [h, ↓reduceDIte, toMeasure_stationaryPMFBP_real_singleton]
    · simp only [h, ↓reduceDIte, piBP_of_not_valid p P₁ P₂ P₃ h]
  rw [heq]; exact isStationaryBP_piBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- The homogeneous Markov chain started from `(stationaryPMFBP ...).toMeasure` has a
shift-invariant path law under `markovChainLaw`. -/
theorem measurePreserving_shift_markovChainLaw_stationaryPMFBP {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    MeasurePreserving (shift State3D)
      (markovChainLaw (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure
        (kernelBP hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le))
      (markovChainLaw (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure
        (kernelBP hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le)) :=
  (invariant_kernelBP_stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
    hP₃₀ hP₃₁).measurePreserving_shift_markovChainLaw

/-- `(stationaryPMFBP ...).toMeasure` is the unique `kernelBP`-invariant probability measure on
`State3D` for all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem eq_stationaryPMFBP_of_invariant {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) {ν : Measure State3D} [IsProbabilityMeasure ν]
    (hinv : (kernelBP hp₀.le hp₁.le hP₁₀.le hP₁₁.le
      hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le).Invariant ν) :
    ν = (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [stationaryPMFBP_def]; rw [kernelBP_def] at hinv
  refine eq_toMeasure_pmfOfWeights_of_invariant stepBP
    (channelOutcomeWeightsValid hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le)
    (fun s ↦ (piBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
    (hasSum_piBP_state3D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (fun f _ hf_sum hf_bal ↦ ?_) hinv
  let πf : ℕ × ℕ × ℕ → ℝ := fun s ↦ if h : IsValidState3D s then f ⟨s, h⟩ else 0
  have hsupp : ∀ s, ¬IsValidState3D s → πf s = 0 := fun s hs ↦ by simp only [πf, hs, ↓reduceDIte]
  have hcoe : ∀ s : State3D, πf s.1 = f s := fun ⟨_, hs⟩ ↦ by simp only [πf, hs, ↓reduceDIte]
  have hπf_state : HasSum (fun s : State3D ↦ πf s.1) 1 := hf_sum.congr_fun hcoe
  have hπf_sum : Summable πf := by
    have hs : Summable (πf ∘ (Subtype.val : State3D → ℕ × ℕ × ℕ)) := hπf_state.summable
    rwa [Subtype.val_injective.summable_iff fun s hnr ↦
      hsupp s fun hv ↦ hnr ⟨⟨s, hv⟩, rfl⟩] at hs
  have hstat : IsStationaryBP p P₁ P₂ P₃ πf := by
    rw [isStationaryBP_iff_markov_balance p P₁ P₂ P₃ hπf_sum hsupp]
    intro t ht
    have hb := hf_bal ⟨t, ht⟩
    simp_rw [innovationTransition_stepBP_eq_transProbBP, ← hcoe] at hb
    have htsum_eq : (∑' s : State3D, πf s.1 * transProbBP p P₁ P₂ P₃ s.1 t) =
        ∑' s : ℕ × ℕ × ℕ, πf s * transProbBP p P₁ P₂ P₃ s t :=
      Subtype.val_injective.tsum_eq (f := fun s ↦ πf s * transProbBP p P₁ P₂ P₃ s t)
        fun x hx ↦ by
          by_cases hv : IsValidState3D x
          · exact ⟨⟨x, hv⟩, rfl⟩
          · exact absurd (by dsimp; rw [hsupp x hv, zero_mul]) hx
    rw [htsum_eq] at hb; exact hb.symm
  have heq := eq_piBP_of_isStationaryBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hstat hπf_state
  ext s; rw [← hcoe s, heq]

/-! ### Compiled-Source Discrepancy Counterexamples (Section IV Eq. (17) & Appendix D Eq. (82)) -/

/-- Integer-power evaluation of the single-packet relay formula $\pi_{(n,m,0)}$ using `zpow` for
the exponents $(n : \mathbb{Z}) - 2$ and $(m : \mathbb{Z}) - 1$ and real subtraction for
$(n : \mathbb{R}) - (m : \mathbb{R}) - 1$, avoiding natural-number subtraction truncation at
$m = 0$. -/
noncomputable def piBPEq17ZPow (p P₁ P₂ P₃ : ℝ) (n m : ℕ) : ℝ :=
  eta p P₁ P₂ * (p * P₁ + eta p P₁ P₂) * (delta p P₁ P₂) ^ ((n : ℤ) - 2) *
      (1 - P₃) ^ ((m : ℤ) - 1) -
    (eta p P₁ P₂) ^ 2 * (delta p P₁ P₂ * (1 - P₃)) ^ ((n : ℤ) - 2) -
    (1 - sBP p P₁ P₂ P₃) * (eta p P₁ P₂) ^ 2 * P₃ * ((n : ℝ) - (m : ℝ) - 1) *
      (delta p P₁ P₂ * (1 - P₃)) ^ ((n : ℤ) - 2) +
    sTildeBP p P₁ P₂ P₃ * eta p P₁ P₂ * P₃ *
      ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ ((n : ℤ) - 2) * (m : ℝ) *
      (delta p P₁ P₂ / (delta p P₁ P₂ + eta p P₁ P₂)) ^ ((m : ℤ) - 1) -
    (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * eta p P₁ P₂ * P₃ ^ 2 * (m : ℝ) *
      (delta p P₁ P₂ * (1 - P₃)) ^ ((n : ℤ) - 2)

/-- For $1 \le m < n$, the integer-power formula `piBPEq17ZPow` agrees identically with
`piBP p P₁ P₂ P₃ (n, m, 0)`. -/
theorem piBPEq17ZPow_eq_piBP (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    piBPEq17ZPow p P₁ P₂ P₃ n m = piBP p P₁ P₂ P₃ (n, m, 0) := by
  rw [piBPEq17ZPow, piBP_pos_zero p P₁ P₂ P₃ hm hmn]
  have hn2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
  have hm1 : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
  have hsub : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
    have h1 : n - m - 1 + m + 1 = n := by omega
    have h2 : ((n - m - 1 + m + 1 : ℕ) : ℝ) = (n : ℝ) := congrArg Nat.cast h1
    push_cast at h2; linarith
  rw [hn2, hm1, hsub]; simp only [zpow_natCast]

/-- At $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3) \in (0, 1)^4$ and $(n, m) = (2, 0)$, the
integer-power single-packet formula `piBPEq17ZPow` differs from the empty-relay stationary
probability `piBP (2/5) (1/4) (1/3) (1/3) (2, 0, 0)`. -/
theorem piBPEq17ZPow_two_zero_ne_piBP :
    piBPEq17ZPow (2 / 5) (1 / 4) (1 / 3) (1 / 3) 2 0 ≠
      piBP (2 / 5) (1 / 4) (1 / 3) (1 / 3) (2, 0, 0) := by
  rw [piBPEq17ZPow, piBP_zero_zero _ _ _ _ (by decide : 1 ≤ 2),
    sTildeBP_def, sBP_def, denomSBP_def, delta₁_def, delta_def, eta_def]
  norm_num

/-- Exact difference identity
$\pi_{(n,m,1)} - \pi_{(n-1,m-1,1)} \delta(1 - P_3) =
t_{n-m} \eta^2 P_3 (1 - P_3) [\delta(1 - P_3)]^{m-2} + \pi_{(n-1,m-1,1)} \eta(1 - P_3)$
for $3 \le m < n$. -/
theorem piBP_nm1_sub_eq82_repaired {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₁ : P₂ < 1) {n m : ℕ} (hm : 3 ≤ m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, 1) -
        piBP p P₁ P₂ P₃ (n - 1, m - 1, 1) * (delta p P₁ P₂ * (1 - P₃)) =
      middleMarginalBP p P₁ P₂ P₃ (n - m) * (eta p P₁ P₂) ^ 2 * P₃ * (1 - P₃) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (m - 2) +
        piBP p P₁ P₂ P₃ (n - 1, m - 1, 1) * (eta p P₁ P₂ * (1 - P₃)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  rw [piBP_nm1_eq_compact hp₀ hp₁ hP₁₁ hP₂₁ (by omega) hmn,
    piBP_nm1_eq_compact hp₀ hp₁ hP₁₁ hP₂₁ (by omega : 2 ≤ r + 3 - 1)
      (by omega : r + 3 - 1 < n - 1),
    show n - 1 - (r + 3 - 1) = n - (r + 3) by omega,
    show r + 3 - 1 = r + 2 by omega, show r + 3 - 2 = r + 1 by omega,
    show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega,
    pow_succ ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) r,
    pow_succ ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) (r + 1),
    pow_succ (delta p P₁ P₂ * (1 - P₃)) (r + 1)]
  ring

/-- One-step boundary recurrence
$\pi_{(n,m,1)} = \pi_{(n-1,m-1,1)} (\delta + \eta)(1 - P_3) +
t_{n-m} \eta^2 P_3 (1 - P_3) [\delta(1 - P_3)]^{m-2}$ for $3 \le m < n$. -/
theorem piBP_nm1_succ_rec {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₁ : P₁ < 1) (hP₂₁ : P₂ < 1) {n m : ℕ} (hm : 3 ≤ m) (hmn : m < n) :
    piBP p P₁ P₂ P₃ (n, m, 1) =
      piBP p P₁ P₂ P₃ (n - 1, m - 1, 1) * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
        middleMarginalBP p P₁ P₂ P₃ (n - m) * (eta p P₁ P₂) ^ 2 * P₃ * (1 - P₃) *
          (delta p P₁ P₂ * (1 - P₃)) ^ (m - 2) := by
  have h := piBP_nm1_sub_eq82_repaired (P₃ := P₃) hp₀ hp₁ hP₁₁ hP₂₁ hm hmn
  linarith

/-- At $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3) \in (0, 1)^4$ and $(n, m) = (4, 3)$, replacing
$\pi_{(n-1,m-1,1)} \eta(1 - P_3)$ by $\pi_{(n,m,1)} \eta(1 - P_3)$ on the right-hand side of
`piBP_nm1_sub_eq82_repaired` fails. -/
theorem piBP_nm1_sub_ne_eq82_literal_benchmark :
    piBP (2 / 5) (1 / 4) (1 / 3) (1 / 3) (4, 3, 1) -
        piBP (2 / 5) (1 / 4) (1 / 3) (1 / 3) (3, 2, 1) *
          (delta (2 / 5) (1 / 4) (1 / 3) * (1 - (1 / 3 : ℝ))) ≠
      middleMarginalBP (2 / 5) (1 / 4) (1 / 3) (1 / 3) 1 *
          (eta (2 / 5) (1 / 4) (1 / 3)) ^ 2 * (1 / 3 : ℝ) * (1 - (1 / 3 : ℝ)) *
          (delta (2 / 5) (1 / 4) (1 / 3) * (1 - (1 / 3 : ℝ))) ^ (3 - 2) +
        piBP (2 / 5) (1 / 4) (1 / 3) (1 / 3) (4, 3, 1) *
          (eta (2 / 5) (1 / 4) (1 / 3) * (1 - (1 / 3 : ℝ))) := by
  rw [piBP_pos_pos _ _ _ _ le_rfl (by decide : 1 < 3) (by decide : 3 < 4),
    piBP_pos_pos _ _ _ _ le_rfl (by decide : 1 < 2) (by decide : 2 < 3),
    middleMarginalBP_one, sTildeBP_def, sBP_def, denomSBP_def, delta₁_def, delta_def, eta_def]
  norm_num

end Papers.arxiv_2107_01833

end
