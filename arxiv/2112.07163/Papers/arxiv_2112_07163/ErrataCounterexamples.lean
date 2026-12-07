module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Minimization of Stochastic
   First-order Oracle Complexity of Adaptive Methods for Nonconvex Optimization",
   arXiv:2112.07163 (v2), https://arxiv.org/abs/2112.07163. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07163.BiasCorrectedPreconditioners
public import Papers.arxiv_2112_07163.CriticalBatch
public import Papers.arxiv_2112_07163.Defs
public import Papers.arxiv_2112_07163.JointWitness
import Mathlib.Analysis.Real.Sqrt

/-!
# Joint Critical-Batch Witness and Source-Errata Counterexamples

Formal verification of:
1. Joint non-vacuity of Theorems 3.1--3.4 (`witness_criticalBatch_joint_satisfies`) on the
   non-degenerate 1D stochastic quadratic optimizer `witnessOptimizer` (`σ² = 1 > 0`, `θ₀ ≠ θ⋆`,
   `X = 27 / 128 > 0`, `A = 6`, `B = 1 / 8`, `C = 1 / 8`, `D = 0`, `E = 27 / 64`, `F = 1 / 8`,
   `G = 0`).
2. Genuine-carrier counterexamples on `witnessOptimizer` and `adamHDiag` demonstrating each
   compiled source discrepancy documented in `README.md#formalization-notes`:
   - `theorem_one_step_bound_counterexample`: Theorem 3.1 step-bound inequality
     direction (`K_ε(b) = 24 > 1 = K` while `V(1, θ) ≤ 0 ≤ 1²`).
   - `theorem_two_step_bound_counterexample`: Theorem 3.3 step-bound inequality
     direction (`K̄_{ε,δ}(b) = 27 < 100 = K` while `1 · (3/8)² = 9/64 ≤ 1/7 ≤ V(100, θ^*)`).
   - `theorem_one_zero_variance_equality` & `theorem_two_negative_F_increasing`: zero-variance
     (`σ² = 0`, `B = 0`) boundary collapse and `F < 0` (`c₁ α γ̃ < 2 c₂ β`) reversal in
     Theorems 3.1--3.4.
   - `table_one_adam_mono_counterexample`: Table 1 Adam `(v_{k,i} ≤ v_{k+1,i})`
     monotonicity claim for `ζ ∈ (0, 1)`.

## Main declarations

* `witness_criticalBatch_joint_satisfies`: joint satisfaction of Theorems 3.1--3.4 hypotheses on
  `witnessOptimizer`.
* `theorem_one_step_bound_counterexample`: counterexample to the stated inequality
  `K_ε(b) ≤ K_ε` in Theorem 3.1.
* `theorem_two_step_bound_counterexample`: counterexample to the stated inequality
  `K̄_{ε,δ}(b) ≥ K_{ε,δ}` in Theorem 3.3.
* `theorem_one_zero_variance_equality`, `theorem_two_negative_F_increasing`: counterexamples for
  `σ² = 0` (`B = 0`) and `F < 0` (`c₁ α γ̃ < 2 c₂ β`) in Theorems 3.1--3.4.
* `table1AdamConstGrad`, `table_one_adam_mono_counterexample`: counterexample to Table 1's Adam
  `(v_{k,i} ≤ v_{k+1,i}) ⇒ (A1)` claim when `0 < ζ < 1`.

## Source correspondence

* Section 2.2 (`iiduka2021.tex`, lines 276, 321--345, Table 1 `table:ex`):
  `table1AdamConstGrad`, `table_one_adam_mono_counterexample`.
* Section 3.1 & Appendix A.2--A.3 (`iiduka2021.tex`, lines 405--455, 1391--1460):
  `witness_criticalBatch_joint_satisfies`, `theorem_one_step_bound_counterexample`,
  `theorem_one_zero_variance_equality`.
* Section 3.2 & Appendix A.4--A.5 (`iiduka2021.tex`, lines 510--561, 1461--1517):
  `witness_criticalBatch_joint_satisfies`, `theorem_two_step_bound_counterexample`,
  `theorem_two_negative_F_increasing`.

## Formalization Notes

Documents and disproves the four compiled source discrepancies recorded in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_07163

open MeasureTheory

section JointCriticalBatchWitness

/-- Joint non-vacuity of Theorems 3.1--3.4 on `witnessOptimizer` at `b = 1`, `ε = 1`, `δ = 1/2`,
and `θ = θ^* = 0` (`A = 6`, `B = 1/8`, `C = 1/8`, `D = 0`, `E = 27/64`, `F = 1/8`, `G = 0`,
`b_* = 2/7`, `b^* = 4`, `K_ε(1) = 8`, `K̄_{ε,δ}(1) = 27/24`). -/
theorem witness_criticalBatch_joint_satisfies :
    let dist : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ 2 * (1 + |θ 0|) ^ 2 + 1
    let A := constA witnessOptimizer.α witnessOptimizer.β (dist 0) 1 (hMax (fun _ : Fin 1 ↦ 1))
    let B := constB witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1
      (h0Min (fun _ : Fin 1 ↦ 1))
    let C := constC witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1
      (h0Min (fun _ : Fin 1 ↦ 1))
    let D := constD witnessOptimizer.β (dist 0) 1 1 1
    let E := constE witnessOptimizer.α witnessOptimizer.β (27 / 128)
    let F := constF witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1 1 1
    let G := constG witnessOptimizer.β 1 1
    C + D < (1 : ℝ) ^ 2 ∧
      B / ((1 : ℝ) ^ 2 - (C + D)) < (1 : ℝ) ∧
      0 < (1 / 2 : ℝ) * (1 : ℝ) ^ 2 + G ∧
      F / ((1 / 2 : ℝ) * (1 : ℝ) ^ 2 + G) < (1 : ℝ) ∧
      0 < A ∧ 0 < B ∧ 0 < C ∧ D = 0 ∧ 0 < E ∧ 0 < F ∧ G = 0 ∧
      bStarLower B C D 1 ∈ Set.Ioi (B / ((1 : ℝ) ^ 2 - (C + D))) ∧
      bStarUpper F G 1 (1 / 2) ∈ Set.Ioi (F / ((1 / 2 : ℝ) * (1 : ℝ) ^ 2 + G)) := by
  have hh0 : h0Min (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    rw [h0Min_def]; simp
  have hH : hMax (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    rw [hMax_def]; simp
  have hA :
      constA witnessOptimizer.α witnessOptimizer.β
        (2 * (1 + |(0 : EuclideanSpace ℝ (Fin 1)) 0|) ^ 2 + 1) 1
        (hMax (fun _ : Fin 1 ↦ 1)) = 6 := by
    rw [constA_def, betaTilde_def, hH]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta, PiLp.zero_apply, abs_zero]
    norm_num
  have hB : constB witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1
      (h0Min (fun _ : Fin 1 ↦ 1)) = 1 / 8 := by
    rw [constB_def, betaTilde_def, gammaTilde_def, hh0]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta, witnessOptimizer_gamma]
    norm_num
  have hC : constC witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1
      (h0Min (fun _ : Fin 1 ↦ 1)) = 1 / 8 := by
    rw [constC_def, betaTilde_def, gammaTilde_def, hh0]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta, witnessOptimizer_gamma]
    norm_num
  have hD :
      constD witnessOptimizer.β
        (2 * (1 + |(0 : EuclideanSpace ℝ (Fin 1)) 0|) ^ 2 + 1) 1 1 1 = 0 := by
    rw [constD_def, betaTilde_def]
    simp only [witnessOptimizer_beta]
    norm_num
  have hE : constE witnessOptimizer.α witnessOptimizer.β (27 / 128) = 27 / 64 := by
    rw [constE_def, betaTilde_def]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta]
    norm_num
  have hF : constF witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1 1 1 = 1 / 8 := by
    rw [constF_def, betaTilde_def, gammaTilde_def]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta, witnessOptimizer_gamma]
    norm_num
  have hG : constG witnessOptimizer.β 1 1 = 0 := by
    rw [constG_def, betaTilde_def]
    simp only [witnessOptimizer_beta]
    norm_num
  dsimp only
  rw [hA, hB, hC, hD, hE, hF, hG, bStarLower_def, bStarUpper_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num, rfl,
    ?_, ?_⟩
  · rw [Set.mem_Ioi]; norm_num
  · rw [Set.mem_Ioi]; norm_num

end JointCriticalBatchWitness

section TheoremOneCounterexample

/-- Counterexample to the stated inequality `K_ε(b) ≤ K_ε` in Theorem 3.1 (`iiduka2021.tex`
lines 422--428): on the non-degenerate stochastic quadratic optimizer
`witnessOptimizer` (`b = 1`, `σ² = 1`, `P = 1`, `H = 1`, `h_0^* = 1`, `Dist(θ) = 2(1 + |θ_0|)² + 1`)
at `θ = witnessVec 1 ∈ S`, `ε = 1`, and `K = 1`:
1. All hypotheses `(S1)`--`(S3)`, `(A1)`--`(A2)`, `(L1)`--`(L2)` hold,
2. `V(1, θ) ≤ 0 ≤ 1² = ε²` holds (`K = 1` satisfies the stopping criterion `V(K, θ) ≤ ε²`),
3. `b = 1 > 1/7 = B / (ε² - (C + D)) ≥ 0` holds,
4. Yet `K_ε(1) = 24 > 1 = K`, disproving `K_ε(b) ≤ K_ε`. -/
theorem theorem_one_step_bound_counterexample :
    let dist : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ 2 * (1 + |θ 0|) ^ 2 + 1
    let θ := witnessVec 1
    let A := constA witnessOptimizer.α witnessOptimizer.β (dist θ) 1 (hMax (fun _ : Fin 1 ↦ 1))
    let B := constB witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1
      (h0Min (fun _ : Fin 1 ↦ 1))
    let C := constC witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1
      (h0Min (fun _ : Fin 1 ↦ 1))
    let D := constD witnessOptimizer.β (dist θ) 1 1 1
    witnessOptimizer.SatisfiesS1 ∧
      witnessOptimizer.SatisfiesS2 witnessMeasure witnessFiltration 1 ∧
      witnessOptimizer.SatisfiesA1 ∧
      witnessOptimizer.SatisfiesA2 witnessMeasure (fun _ ↦ 1) ∧
      witnessOptimizer.SatisfiesL1 witnessMeasure 1 ∧
      witnessOptimizer.SatisfiesL2 dist ∧
      θ ∈ witnessOptimizer.S ∧
      witnessOptimizer.expectedGap witnessMeasure 1 θ ≤ (1 : ℝ) ^ 2 ∧
      0 ≤ B / ((1 : ℝ) ^ 2 - (C + D)) ∧
      B / ((1 : ℝ) ^ 2 - (C + D)) < (1 : ℝ) ∧
      (1 : ℝ) < kLower A B C D 1 1 := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  obtain ⟨hS1, hS2, hA1, hA2, hL1, hL2, _, _, _, _, _, _⟩ :=
    nondegenerateOptimizer_joint_satisfies
  have hh0 : h0Min (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by rw [h0Min_def]; simp
  have hH : hMax (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by rw [hMax_def]; simp
  have hgap : witnessOptimizer.expectedGap witnessMeasure 1 (witnessVec 1) ≤ (1 : ℝ) ^ 2 := by
    rw [witnessOptimizer.expectedGap_def]
    simp only [Nat.cast_one, div_one, Finset.Icc_self, Finset.sum_singleton]
    have hint_le :
        ∫ ω, inner ℝ (witnessOptimizer.θ 1 ω - witnessVec 1)
          (witnessOptimizer.gradL (witnessOptimizer.θ 1 ω)) ∂witnessMeasure ≤ 0 := by
      refine integral_nonpos fun ω ↦ ?_
      simp only [witnessOptimizer_gradL, PiLp.inner_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        witnessOptimizer_theta_apply, witnessVec_apply, RCLike.inner_apply, conj_trivial]
      rcases witnessThetaVal_one_mem ω with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    linarith
  have hA :
      constA witnessOptimizer.α witnessOptimizer.β
        (2 * (1 + |(witnessVec 1) 0|) ^ 2 + 1) 1 (hMax (fun _ : Fin 1 ↦ 1)) = 18 := by
    rw [constA_def, betaTilde_def, hH]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta, witnessVec_apply, abs_one]
    norm_num
  have hB : constB witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1
      (h0Min (fun _ : Fin 1 ↦ 1)) = 1 / 8 := by
    rw [constB_def, betaTilde_def, gammaTilde_def, hh0]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta, witnessOptimizer_gamma]
    norm_num
  have hC : constC witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1
      (h0Min (fun _ : Fin 1 ↦ 1)) = 1 / 8 := by
    rw [constC_def, betaTilde_def, gammaTilde_def, hh0]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta, witnessOptimizer_gamma]
    norm_num
  have hD :
      constD witnessOptimizer.β (2 * (1 + |(witnessVec 1) 0|) ^ 2 + 1) 1 1 1 = 0 := by
    rw [constD_def, betaTilde_def]
    simp only [witnessOptimizer_beta]
    norm_num
  dsimp only
  refine ⟨hS1, hS2, hA1, hA2, hL1, hL2, by simp, hgap, ?_, ?_, ?_⟩
  · rw [hB, hC, hD]; norm_num
  · rw [hB, hC, hD]; norm_num
  · rw [hA, hB, hC, hD, kLower_def]; norm_num

end TheoremOneCounterexample

section TheoremTwoCounterexample

/-- Counterexample to the stated inequality `K̄_{ε,δ}(b) ≥ K_{ε,δ}` in Theorem 3.3
(`iiduka2021.tex` lines 527--533): on `witnessOptimizer` (`b = 1`, `σ² = 1`, `P = 1`, `c₁ = 1`,
`c₂ = 1`, `X(0) = 27 / 128`) at `θ^* = 0 ∈ VI(S, ∇L)`, `δ = 1`, `ε = 3/8`, and `K = 100`:
1. All hypotheses `(S1)`--`(S3)`, `(A1)`, `(L1)`, `(U1)`--`(U3)` hold,
2. `δ ε² = 9/64 ≤ 1/7 ≤ V(100, 0)` holds (`K = 100` satisfies `δ ε² ≤ V(K, θ^*)`),
3. `b = 1 > 8/9 = F / (δ ε² + G) ≥ 0` holds,
4. Yet `K̄_{ε,δ}(1) = 27 < 100 = K`, disproving `K̄_{ε,δ}(b) ≥ K_{ε,δ}`. -/
theorem theorem_two_step_bound_counterexample :
    let E := constE witnessOptimizer.α witnessOptimizer.β (27 / 128)
    let F := constF witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1 1 1
    let G := constG witnessOptimizer.β 1 1
    witnessOptimizer.SatisfiesS1 ∧
      witnessOptimizer.SatisfiesS2 witnessMeasure witnessFiltration 1 ∧
      witnessOptimizer.SatisfiesA1 ∧
      witnessOptimizer.SatisfiesL1 witnessMeasure 1 ∧
      witnessOptimizer.SatisfiesU1 witnessMeasure 1 1 ∧
      witnessOptimizer.SatisfiesU2 witnessMeasure 1 1 1 0 ∧
      witnessOptimizer.SatisfiesU3 witnessMeasure 0 (27 / 128) ∧
      (1 : ℝ) * (3 / 8 : ℝ) ^ 2 ≤ witnessOptimizer.expectedGap witnessMeasure 100 0 ∧
      0 ≤ F / ((1 : ℝ) * (3 / 8 : ℝ) ^ 2 + G) ∧
      F / ((1 : ℝ) * (3 / 8 : ℝ) ^ 2 + G) < (1 : ℝ) ∧
      kUpper E F G (3 / 8) 1 1 < (100 : ℝ) := by
  obtain ⟨hS1, hS2, hA1, _, hL1, _, hU1, hU2, hU3, _, _, _⟩ :=
    nondegenerateOptimizer_joint_satisfies
  have hgap :
      (1 : ℝ) * (3 / 8 : ℝ) ^ 2 ≤ witnessOptimizer.expectedGap witnessMeasure 100 0 := by
    rw [witnessOptimizer.expectedGap_def]
    have hterm :
        ∀ k ∈ Finset.Icc 1 100,
          (1 / 7 : ℝ) ≤
            ∫ ω, inner ℝ (witnessOptimizer.θ k ω - 0)
              (witnessOptimizer.gradL (witnessOptimizer.θ k ω)) ∂witnessMeasure := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have heq :
          (fun ω ↦
              inner ℝ (witnessOptimizer.θ k ω - 0)
                (witnessOptimizer.gradL (witnessOptimizer.θ k ω))) =
            fun ω ↦ (witnessThetaVal k ω) ^ 2 := by
        funext ω
        simp only [sub_zero, witnessOptimizer_gradL, PiLp.inner_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, witnessOptimizer_theta_apply,
          RCLike.inner_apply, conj_trivial]
        ring
      rw [heq]
      exact one_div_seven_le_integral_witnessThetaVal_sq hk1
    have hsum :
        (100 : ℝ) * (1 / 7 : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 100,
            ∫ ω, inner ℝ (witnessOptimizer.θ k ω - 0)
              (witnessOptimizer.gradL (witnessOptimizer.θ k ω)) ∂witnessMeasure := by
      calc
        (100 : ℝ) * (1 / 7 : ℝ) = ∑ _ ∈ Finset.Icc 1 100, (1 / 7 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc]; norm_num
        _ ≤ ∑ k ∈ Finset.Icc 1 100,
              ∫ ω, inner ℝ (witnessOptimizer.θ k ω - 0)
                (witnessOptimizer.gradL (witnessOptimizer.θ k ω)) ∂witnessMeasure :=
          Finset.sum_le_sum hterm
    have havg :
        (1 / 7 : ℝ) ≤
          (1 / ((100 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.Icc 1 100,
              ∫ ω, inner ℝ (witnessOptimizer.θ k ω - 0)
                (witnessOptimizer.gradL (witnessOptimizer.θ k ω)) ∂witnessMeasure := by
      norm_num at hsum ⊢
      linarith
    linarith
  have hE : constE witnessOptimizer.α witnessOptimizer.β (27 / 128) = 27 / 64 := by
    rw [constE_def, betaTilde_def]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta]
    norm_num
  have hF : constF witnessOptimizer.α witnessOptimizer.β witnessOptimizer.γ 1 1 1 = 1 / 8 := by
    rw [constF_def, betaTilde_def, gammaTilde_def]
    simp only [witnessOptimizer_alpha, witnessOptimizer_beta, witnessOptimizer_gamma]
    norm_num
  have hG : constG witnessOptimizer.β 1 1 = 0 := by
    rw [constG_def, betaTilde_def]
    simp only [witnessOptimizer_beta]
    norm_num
  dsimp only
  refine ⟨hS1, hS2, hA1, hL1, hU1, hU2, hU3, hgap, ?_, ?_, ?_⟩
  · rw [hF, hG]; norm_num
  · rw [hF, hG]; norm_num
  · rw [hE, hF, hG, kUpper_def]; norm_num

end TheoremTwoCounterexample

section PositivityEdgeCases

/-- Zero-variance boundary witness (`σ² = 0`, `B = 0`): when `(S2)` holds with `σ² = 0`,
`B = 0`, `b_* = 0` lies on the open-domain boundary `0 ∉ (0, ∞)`, and `K_ε(x) = K_ε^⋆` for all
`x > 0` (so strict inequality `K_ε^⋆ < K_ε(b)` fails). -/
theorem theorem_one_zero_variance_equality {α β γ h0Star A C D eps x : ℝ}
    (heps : C + D < eps ^ 2) (hx : 0 < x) :
    let B := constB α β γ 0 h0Star
    B = 0 ∧
      bStarLower B C D eps = 0 ∧
      bStarLower B C D eps ∉ Set.Ioi (B / (eps ^ 2 - (C + D))) ∧
      kLower A B C D eps x = kLowerAsymp A C D eps := by
  have hB : constB α β γ 0 h0Star = 0 := by rw [constB_def]; simp
  have hp : eps ^ 2 - (C + D) ≠ 0 := ne_of_gt (sub_pos.mpr heps)
  dsimp only
  rw [hB, bStarLower_def, kLower_def, kLowerAsymp_def]
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp [Set.mem_Ioi]
  · simp only [sub_zero]
    rw [div_eq_div_iff (mul_ne_zero hp (ne_of_gt hx)) hp]
    ring

/-- Negative-`F` reversal in Theorems 3.3--3.4 (`iiduka2021.tex` lines 529, 534--540): whenever
`σ² > 0` and `c₁ α (1 - γ) < 2 c₂ β` (for example `c₁ = 0`, `c₂ = 1`, `β = 1/2`), we have
`F < 0`, `F / (δ ε² + G) < 0` (violating `F / (δ ε² + G) ≥ 0`), `K̄_{ε,δ}` is strictly
increasing (`StrictMonoOn`) rather than decreasing on `(F / (δ ε² + G), ∞)`, and
`K̄_{ε,δ}(x) < K̄_{ε,δ}^⋆` (reversing `K̄_{ε,δ}^⋆ < K̄_{ε,δ}(b)`). -/
theorem theorem_two_negative_F_increasing {α β γ σSq c1 c2 E G eps delta : ℝ}
    (hβ : β < 1) (hσ : 0 < σSq) (hneg : c1 * α * gammaTilde γ < 2 * c2 * β)
    (hden : 0 < delta * eps ^ 2 + G) (hE : 0 < E) :
    let F := constF α β γ σSq c1 c2
    F < 0 ∧
      F / (delta * eps ^ 2 + G) < 0 ∧
      StrictMonoOn (kUpper E F G eps delta) (Set.Ioi (F / (delta * eps ^ 2 + G))) ∧
      ∀ x ∈ Set.Ioi (F / (delta * eps ^ 2 + G)),
        kUpper E F G eps delta x < kUpperAsymp E G eps delta := by
  have hF : constF α β γ σSq c1 c2 < 0 := by
    rw [constF_def]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hσ (sub_neg.mpr hneg))
      (mul_pos zero_lt_two (betaTilde_pos hβ))
  dsimp only
  refine ⟨hF, div_neg_of_neg_of_pos hF hden, ?_, ?_⟩
  · intro x hx y hy hxy
    have hdx : 0 < (delta * eps ^ 2 + G) * x - constF α β γ σSq c1 c2 :=
      sub_pos.mpr ((div_lt_iff₀' hden).mp hx)
    have hdy : 0 < (delta * eps ^ 2 + G) * y - constF α β γ σSq c1 c2 :=
      sub_pos.mpr ((div_lt_iff₀' hden).mp hy)
    rw [← sub_pos, kUpper_def, kUpper_def, div_sub_div _ _ (ne_of_gt hdy) (ne_of_gt hdx)]
    have hnum :
        0 < E * y * ((delta * eps ^ 2 + G) * x - constF α β γ σSq c1 c2) -
          ((delta * eps ^ 2 + G) * y - constF α β γ σSq c1 c2) * (E * x) := by
      have hid :
          E * y * ((delta * eps ^ 2 + G) * x - constF α β γ σSq c1 c2) -
            ((delta * eps ^ 2 + G) * y - constF α β γ σSq c1 c2) * (E * x) =
            E * (-constF α β γ σSq c1 c2) * (y - x) := by ring
      rw [hid]
      exact mul_pos (mul_pos hE (neg_pos.mpr hF)) (sub_pos.mpr hxy)
    exact div_pos hnum (mul_pos hdy hdx)
  · intro x hx
    have hdx : 0 < (delta * eps ^ 2 + G) * x - constF α β γ σSq c1 c2 :=
      sub_pos.mpr ((div_lt_iff₀' hden).mp hx)
    rw [kUpper_def, kUpperAsymp_def, div_lt_div_iff₀ hdx hden]
    have hneg_prod : E * constF α β γ σSq c1 c2 < 0 := mul_neg_of_pos_of_neg hE hF
    nlinarith

end PositivityEdgeCases

section TableOneAdamAdaBelief

/-- Constant unit batch-gradient sequence `g_k(ω) = (1)` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def table1AdamConstGrad (_k : ℕ) (_ω : Unit) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private lemma table1AdamConstGrad_apply (k : ℕ) (ω : Unit) (i : Fin 1) :
    table1AdamConstGrad k ω i = 1 := by
  unfold table1AdamConstGrad; rfl

private lemma adamV_const_unit (k : ℕ) (ω : Unit) (i : Fin 1) :
    adamV (1 / 2) (fun _ ↦ 1) table1AdamConstGrad k ω i = 1 := by
  induction k with
  | zero =>
    simp only [adamV_zero, hadamardSq_apply, table1AdamConstGrad_apply]
    norm_num
  | succ k ih =>
    simp only [adamV_succ, hadamardSq_apply, table1AdamConstGrad_apply, ih]
    norm_num

/-- Counterexample to Table 1 (`iiduka2021.tex` lines 276, 327--331) for Adam
with `0 < ζ < 1`: for `η = 1/2`, `ζ = 1/2`, `v_{-1} = (1)`, and constant batch gradients
`g_k = (1)`, we have `v_{k,0} = 1` for all `k` (so `v_{0,0} ≤ v_{1,0}` holds), yet
`h_{0,0} = √2 > √(4/3) = h_{1,0}`, violating condition `(A1)`. -/
theorem table_one_adam_mono_counterexample :
    adamV (1 / 2) (fun _ ↦ 1) table1AdamConstGrad 0 () 0 ≤
        adamV (1 / 2) (fun _ ↦ 1) table1AdamConstGrad 1 () 0 ∧
      adamHDiag (1 / 2) (1 / 2) (fun _ ↦ 1) table1AdamConstGrad 1 () 0 <
        adamHDiag (1 / 2) (1 / 2) (fun _ ↦ 1) table1AdamConstGrad 0 () 0 := by
  rw [adamV_const_unit 0, adamV_const_unit 1]
  refine ⟨le_rfl, ?_⟩
  rw [adamHDiag_def, adamHDiag_def, adamVBar_def, adamVBar_def,
    adamV_const_unit 0, adamV_const_unit 1]
  refine Real.sqrt_lt_sqrt (by norm_num) ?_
  norm_num

end TableOneAdamAdaBelief

end Papers.arxiv_2112_07163
