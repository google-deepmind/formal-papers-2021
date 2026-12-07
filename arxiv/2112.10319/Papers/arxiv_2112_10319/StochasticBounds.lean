module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2112_10319.ConvergenceTools

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Almost Sure Sample-Average Bounds and Centered Product Moment Bounds

This module formalizes the concluding Appendix B stochastic limit and moment lemmas for
`arXiv:2112.10319v2` (`Tutorial_ls_estimator.tex`, lines 2066–2195):

1. **Almost sure vanishing of sample averages under uniform shifted-block second-moment bounds**:
   repaired `ℕ`-indexed and `ℤ`-indexed strong-law bounds via subsequence Borel–Cantelli along
   squares and `ℓ²` maximal control over intermediate blocks, together with a counterexample
   showing that prefix-only second-moment bounds `𝔼[(∑_{t=1}^N s_t)^2] ≤ C_s N` on a zero-mean
   process do not suffice for almost sure convergence to zero.
2. **Higher-order Euclidean norm moments of centered coordinatewise products**:
   explicit uniform `(2 + δ)`-th and `(2 + δ / 2)`-th moment bounds for
   `X_i = β_i γ_i - 𝔼[β_i γ_i]` in `EuclideanSpace ℝ (Fin m)` under `(4 + 2δ)`-th moments,
   `(4 + δ)`-th moments, and coordinatewise independence with `(2 + δ)`-th moments, together with
   a counterexample showing that `(4 + δ)`-th moments without independence need not yield finite
   `(2 + δ)`-th moments of the centered product.

## Main declarations

* `FIRLeastSquares.tendstoAE_avg_zero_of_shifted_sum_sq_le`,
  `FIRLeastSquares.tendstoAE_avg_zero_of_shifted_sum_sq_le_int`: almost sure convergence
  `(N : ℝ)⁻¹ * ∑_{t=1}^N s(t) → 0` under uniform shifted-block second-moment growth `≤ C_s * N`.
* `FIRLeastSquares.exists_prefix_sum_sq_le_not_tendstoAE_avg_zero`: probability-space counterexample
  with zero-mean `L²` terms satisfying `𝔼[(∑_{t=1}^N s_t)^2] ≤ 1 * N` for all `N ≥ 1` whose sample
  averages fail to converge almost surely to zero.
* `FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_le`,
  `FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_half_le`,
  `FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_le_of_indep`: explicit uniform moment
  bounds on `∫ ω, ‖X ω‖ ^ r ∂μ` (`r = 2 + δ` or `2 + δ / 2`) for centered coordinatewise products
  in `EuclideanSpace ℝ (Fin m)`.
* `FIRLeastSquares.exists_fourth_plus_delta_not_integrable_centered_prod_two_plus_delta`:
  counterexample for every `δ > 0` with `β = γ ∈ L^(4 + δ)(μ)` on a probability space where
  `‖X ω‖ ^ (2 + δ)` fails to be integrable.

## Source correspondence

* Appendix B (`Tutorial_ls_estimator.tex`, lines 2066–2141):
  `FIRLeastSquares.tendstoAE_avg_zero_of_shifted_sum_sq_le`,
  `FIRLeastSquares.tendstoAE_avg_zero_of_shifted_sum_sq_le_int`,
  `FIRLeastSquares.exists_prefix_sum_sq_le_not_tendstoAE_avg_zero`.
* Appendix B (`Tutorial_ls_estimator.tex`, lines 2144–2194):
  `FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_le`,
  `FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_half_le`,
  `FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_le_of_indep`,
  `FIRLeastSquares.exists_fourth_plus_delta_not_integrable_centered_prod_two_plus_delta`.

## Formalization Notes

1. **Appendix B, Lemma B.27
   (`\label{lemma:Almost Sure Convergence for Statistics with Bounded Expectation}`,
   `arXiv:2112.10319v2`, lines 2066–2141)**:
   Equation (2069) states only the prefix bound `𝔼[(∑_{t=1}^N s̃(t))^2] ≤ C_s N`, whereas the
   proof step in lines 2121–2129 applies that bound to shifted block sums `∑_{t=N^2+1}^k s̃(t)`
   and treats the random maximizer `k_N` over `N^2 ≤ k ≤ (N + 1)^2` as deterministic inside the
   expectation. Prefix-only `O(N)` second moments do not imply `(1 / N) ∑_{t=1}^N s̃(t) → 0`
   almost surely (`FIRLeastSquares.exists_prefix_sum_sq_le_not_tendstoAE_avg_zero`); assuming the
   uniform shifted-block bound `𝔼[(∑_{t=M+1}^{M+N} s̃(t))^2] ≤ C_s N` (as in Ljung 1999, Theorem
   2B.2, and as supplied by Lemma B.25 at every call site in the paper) yields the intended almost
   sure limit (`FIRLeastSquares.tendstoAE_avg_zero_of_shifted_sum_sq_le`,
   `FIRLeastSquares.tendstoAE_avg_zero_of_shifted_sum_sq_le_int`).
2. **Appendix B, Lemma B.28 (`\label{lemma:bounded result}`, `arXiv:2112.10319v2`,
   lines 2144–2194)**:
   The lemma statement assumes bounded moments of order `4 + δ` on `β_i` and `γ_i` and concludes
   `𝔼‖X‖_2^(2 + δ) ≤ C_{βγ}`, whereas Cauchy–Schwarz in line 2169 bounds `𝔼|β_i γ_i|^(2 + δ)` by
   `(𝔼|β_i|^(4 + 2δ) 𝔼|γ_i|^(4 + 2δ))^(1/2)` (order `4 + 2δ`). Without independence, bounded
   `(4 + δ)`-th moments do not guarantee integrability of `|β_i γ_i - 𝔼[β_i γ_i]|^(2 + δ)`
   (`FIRLeastSquares.exists_fourth_plus_delta_not_integrable_centered_prod_two_plus_delta`), while
   bounded `(4 + δ)`-th moments yield bounded `(2 + δ / 2)`-th moments of `‖X‖_2`
   (`FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_half_le`, which suffices for the
   Lyapunov step in Section III), bounded `(4 + 2δ)`-th moments yield bounded `(2 + δ)`-th moments
   (`FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_le`), and the independent `(2 + δ)`
   clause in line 2153 holds as stated
   (`FIRLeastSquares.integral_norm_centered_prod_rpow_two_add_le_of_indep`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Almost Sure Vanishing of Sample Averages under Shifted-Block Moment Bounds -/

section SampleAverageAlmostSure

private lemma memLp_two_finset_sum_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : ℕ → Ω → ℝ} {I : Finset ℕ} (hs : ∀ t ∈ I, MemLp (s t) 2 μ) :
    MemLp (fun ω ↦ ∑ t ∈ I, s t ω) 2 μ := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [show (fun ω ↦ ∑ t ∈ insert a u, s t ω) = fun ω ↦ s a ω + ∑ t ∈ u, s t ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact (hs a (Finset.mem_insert_self a u)).add
      (ih fun t ht ↦ hs t (Finset.mem_insert_of_mem ht))

private lemma summable_inv_add_one_sq :
    Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simp [Real.summable_nat_pow_inv]
  exact (summable_nat_add_iff 1).mpr hbase

private lemma tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b * b, fun k hk ↦ ?_⟩
  simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hk

/-- **Strong law for sample averages with uniform shifted-block `L²` growth** (`ℕ`-indexed): on a
finite measure space, if `s t ∈ L²(μ)` for `t ≥ 1` and there exists `C_s : ℝ` such that
`∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + N), s t ω) ^ 2 ∂μ ≤ C_s * N` for all `M : ℕ` and `N ≥ 1`,
then `(N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, s t ω → 0` almost surely as `N → ∞`. -/
theorem tendstoAE_avg_zero_of_shifted_sum_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Ω → ℝ} {C_s : ℝ}
    (hs_Lp : ∀ t ≥ 1, MemLp (s t) 2 μ)
    (hbound : ∀ M N : ℕ, 1 ≤ N →
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + N), s t ω) ^ 2 ∂μ ≤ C_s * (N : ℝ)) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, s t ω) (fun _ ↦ 0) μ := by
  have hC_s : 0 ≤ C_s := by
    have h1 := (integral_nonneg fun ω ↦ sq_nonneg
      (∑ t ∈ Finset.Icc (0 + 1) (0 + 1), s t ω)).trans (hbound 0 1 le_rfl)
    simpa using h1
  have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  let A : ℕ → Ω → ℝ := fun N ω ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc 1 (N ^ 2), s t ω
  have hA_ae : TendstoAE A (fun _ ↦ 0) μ := by
    refine tendstoAE_zero_of_summable_prob_gt fun ε hε ↦ ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ (?_ : μ.real {ω | ε < |A (k + 1) ω|} ≤
        (C_s / ε ^ 2) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹))
      (summable_inv_add_one_sq.mul_left (C_s / ε ^ 2))
    let N : ℕ := k + 1
    have hN_pos : 0 < N := Nat.succ_pos k
    have hN2_ge1 : 1 ≤ N ^ 2 := by nlinarith
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hsum_Lp : MemLp (fun ω ↦ ∑ t ∈ Finset.Icc 1 (N ^ 2), s t ω) 2 μ :=
      memLp_two_finset_sum_nat fun t ht ↦ hs_Lp t (Finset.mem_Icc.mp ht).1
    have hA_Lp : MemLp (A N) (ENNReal.ofReal 2) μ :=
      h2_eq.symm ▸ hsum_Lp.const_mul (((N : ℝ) ^ 2)⁻¹)
    have hmarkov := markov_ineq_rpow (r := 2) zero_lt_two hε hA_Lp
    have hint_A : ∫ ω, |A N ω| ^ (2 : ℝ) ∂μ ≤ C_s * (((N : ℝ) ^ 2)⁻¹) := by
      have heq_int : ∫ ω, |A N ω| ^ (2 : ℝ) ∂μ =
          (((N : ℝ) ^ 2)⁻¹) ^ 2 * ∫ ω, (∑ t ∈ Finset.Icc 1 (N ^ 2), s t ω) ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only [A]
        rw [Real.rpow_two, sq_abs, mul_pow]
      rw [heq_int]
      have hb := hbound 0 (N ^ 2) hN2_ge1
      simp only [zero_add, Nat.cast_pow] at hb
      refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
      field_simp [hN_real_pos.ne']
    rw [Real.rpow_two] at hmarkov
    exact hmarkov.trans ((div_le_div_of_nonneg_right hint_A (sq_nonneg ε)).trans_eq
      (by ring))
  let Rsq : ℕ → Ω → ℝ := fun N ω ↦
    ∑ j ∈ Finset.Icc 1 (2 * N + 1),
      (((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω) ^ 2
  have hRsq_ae : TendstoAE Rsq (fun _ ↦ 0) μ := by
    refine tendstoAE_zero_of_summable_prob_gt fun ε hε ↦ ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ (?_ : μ.real {ω | ε < |Rsq (k + 1) ω|} ≤
        (9 * C_s / ε) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹))
      (summable_inv_add_one_sq.mul_left (9 * C_s / ε))
    let N : ℕ := k + 1
    have hN_ge1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le k)
    have hN_real_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_ge1
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN_real_ge1
    have hterm_int (j : ℕ) (hj : j ∈ Finset.Icc 1 (2 * N + 1)) :
        Integrable (fun ω ↦
          (((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω) ^ 2) μ := by
      have hLp_j : MemLp (fun ω ↦ ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω) 2 μ :=
        memLp_two_finset_sum_nat fun t ht ↦ hs_Lp t (by have := (Finset.mem_Icc.mp ht).1; omega)
      exact (hLp_j.const_mul (((N : ℝ) ^ 2)⁻¹)).integrable_sq
    have hRsq_int : Integrable (Rsq N) μ :=
      integrable_finsetSum (Finset.Icc 1 (2 * N + 1)) hterm_int
    have hRsq_Lp1 : MemLp (Rsq N) (ENNReal.ofReal 1) μ := by
      rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
      exact hRsq_int
    have hmarkov := markov_ineq_rpow (r := 1) zero_lt_one hε hRsq_Lp1
    have hint_Rsq : ∫ ω, |Rsq N ω| ^ (1 : ℝ) ∂μ ≤ 9 * C_s * (((N : ℝ) ^ 2)⁻¹) := by
      have heq1 : ∫ ω, |Rsq N ω| ^ (1 : ℝ) ∂μ =
          ∑ j ∈ Finset.Icc 1 (2 * N + 1),
            ∫ ω, (((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω) ^ 2 ∂μ := by
        rw [← integral_finsetSum (Finset.Icc 1 (2 * N + 1)) hterm_int]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        have hnn : 0 ≤ Rsq N ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        dsimp only
        rw [Real.rpow_one, abs_of_nonneg hnn]
      rw [heq1]
      have hsum_le :
          ∑ j ∈ Finset.Icc 1 (2 * N + 1),
            ∫ ω, (((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω) ^ 2 ∂μ ≤
          ∑ _j ∈ Finset.Icc 1 (2 * N + 1),
            (((N : ℝ) ^ 2)⁻¹) ^ 2 * (C_s * ((2 * N + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        have heq_j : ∫ ω, (((N : ℝ) ^ 2)⁻¹ *
            ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω) ^ 2 ∂μ =
            (((N : ℝ) ^ 2)⁻¹) ^ 2 *
              ∫ ω, (∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω) ^ 2 ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; ring)
        rw [heq_j]
        refine mul_le_mul_of_nonneg_left ((hbound (N ^ 2) j hj_mem.1).trans ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj_mem.2) hC_s
      refine hsum_le.trans ?_
      rw [Finset.sum_const, Nat.card_Icc, show 2 * N + 1 + 1 - 1 = 2 * N + 1 by omega,
        nsmul_eq_mul]
      have h2N1_le : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by push_cast; linarith
      have hsq_le : ((2 * N + 1 : ℕ) : ℝ) * (C_s * ((2 * N + 1 : ℕ) : ℝ)) ≤
          9 * C_s * (N : ℝ) ^ 2 := by
        calc ((2 * N + 1 : ℕ) : ℝ) * (C_s * ((2 * N + 1 : ℕ) : ℝ))
            = C_s * (((2 * N + 1 : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ)) := by ring
          _ ≤ C_s * ((3 * (N : ℝ)) * (3 * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_self_le_mul_self (Nat.cast_nonneg _) h2N1_le) hC_s
          _ = 9 * C_s * (N : ℝ) ^ 2 := by ring
      calc ((2 * N + 1 : ℕ) : ℝ) * ((((N : ℝ) ^ 2)⁻¹) ^ 2 * (C_s * ((2 * N + 1 : ℕ) : ℝ)))
          = (((N : ℝ) ^ 2)⁻¹) ^ 2 * (((2 * N + 1 : ℕ) : ℝ) * (C_s * ((2 * N + 1 : ℕ) : ℝ))) := by
            ring
        _ ≤ (((N : ℝ) ^ 2)⁻¹) ^ 2 * (9 * C_s * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
        _ = 9 * C_s * (((N : ℝ) ^ 2)⁻¹) := by field_simp [hN_real_pos.ne']
    rw [Real.rpow_one] at hmarkov
    exact hmarkov.trans ((div_le_div_of_nonneg_right hint_Rsq hε.le).trans_eq (by ring))
  rw [tendstoAE_iff] at hA_ae hRsq_ae ⊢
  filter_upwards [hA_ae, hRsq_ae] with ω hAω hRsqω
  have hupper : Tendsto (fun k : ℕ ↦ |A (Nat.sqrt k) ω| + Real.sqrt (Rsq (Nat.sqrt k) ω))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N ↦ Real.sqrt (Rsq N ω)) atTop (𝓝 0) := by
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hRsqω
      rwa [Real.sqrt_zero] at h
    have hsum_z : Tendsto (fun N ↦ |A N ω| + Real.sqrt (Rsq N ω)) atTop (𝓝 0) := by
      have h := hAω.abs.add hsqrt
      rwa [abs_zero, add_zero] at h
    exact hsum_z.comp tendsto_nat_sqrt_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs]
  let N : ℕ := Nat.sqrt k
  have hsqrt_k : Nat.sqrt k = N := rfl
  have hN_ge1 : 1 ≤ N := by
    have : Nat.sqrt 1 ≤ Nat.sqrt k := Nat.sqrt_le_sqrt hk
    simpa [N] using this
  have hN2_le : N ^ 2 ≤ k := by simpa [sq, N] using Nat.sqrt_le k
  have hk_lt : k < (N + 1) ^ 2 := by simpa [sq, N] using Nat.lt_succ_sqrt k
  have hR_nn : 0 ≤ Real.sqrt (Rsq N ω) := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hN2_le with h_eq | h_lt
  · rw [hsqrt_k, ← h_eq, Nat.cast_pow]
    change |A N ω| ≤ |A N ω| + Real.sqrt (Rsq N ω)
    linarith
  · let j : ℕ := k - N ^ 2
    have hk_eq : k = N ^ 2 + j := by omega
    have hj_mem : j ∈ Finset.Icc 1 (2 * N + 1) := Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩
    have hsplit_sum : ∑ t ∈ Finset.Icc 1 k, s t ω =
        (∑ t ∈ Finset.Icc 1 (N ^ 2), s t ω) +
          ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω := by
      have hunion : Finset.Icc 1 k =
          Finset.Icc 1 (N ^ 2) ∪ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (N ^ 2)) (Finset.Icc (N ^ 2 + 1) (N ^ 2 + j)) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
          have h1 := Finset.mem_Icc.mp ht1; have h2 := Finset.mem_Icc.mp ht2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hk_ge_N2 : (N : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hN2_le
    have hinv_le : (k : ℝ)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := inv_anti₀ hN2_pos hk_ge_N2
    have h1_le : (k : ℝ)⁻¹ * |∑ t ∈ Finset.Icc 1 (N ^ 2), s t ω| ≤ |A N ω| := by
      dsimp only [A]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN2_pos.le)]
      exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
    have h2_le : (k : ℝ)⁻¹ * |∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω| ≤
        Real.sqrt (Rsq N ω) := by
      have hstep : (k : ℝ)⁻¹ * |∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω| ≤
          |((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + j), s t ω| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN2_pos.le)]
        exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
      refine hstep.trans ?_
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      exact Finset.single_le_sum
        (f := fun i ↦ (((N : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.Icc (N ^ 2 + 1) (N ^ 2 + i), s t ω) ^ 2)
        (fun i _ ↦ sq_nonneg _) hj_mem
    rw [hsplit_sum, mul_add]
    refine (abs_add_le _ _).trans ?_
    have hk_inv_nn : 0 ≤ (k : ℝ)⁻¹ := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hk_inv_nn]
    exact add_le_add h1_le h2_le

/-- **Strong law for sample averages with uniform shifted-block `L²` growth** (`ℤ`-indexed): on a
finite measure space, if `s t ∈ L²(μ)` for all `t : ℤ` and there exists `C_s : ℝ` such that
`∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)), s t ω) ^ 2 ∂μ ≤ C_s * N` for all `M : ℤ` and
`N ≥ 1`, then `(N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), s t ω → 0` almost surely as
`N → ∞`. -/
theorem tendstoAE_avg_zero_of_shifted_sum_sq_le_int {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℤ → Ω → ℝ} {C_s : ℝ}
    (hs_Lp : ∀ t : ℤ, MemLp (s t) 2 μ)
    (hbound : ∀ (M : ℤ) (N : ℕ), 1 ≤ N →
      ∫ ω, (∑ t ∈ Finset.Icc (M + 1) (M + (N : ℤ)), s t ω) ^ 2 ∂μ ≤ C_s * (N : ℝ)) :
    TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), s t ω) (fun _ ↦ 0) μ := by
  have hsum_cast (a b : ℕ) (ω : Ω) :
      (∑ t ∈ Finset.Icc a b, s (t : ℤ) ω) = ∑ z ∈ Finset.Icc (a : ℤ) (b : ℤ), s z ω := by
    refine Finset.sum_bij (fun t _ ↦ (t : ℤ))
      (fun t ht ↦ Finset.mem_Icc.mpr ⟨Int.ofNat_le.mpr (Finset.mem_Icc.mp ht).1,
        Int.ofNat_le.mpr (Finset.mem_Icc.mp ht).2⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hz
    have hz_nn : 0 ≤ z := (Int.natCast_nonneg a).trans h1
    refine ⟨z.toNat, Finset.mem_Icc.mpr ?_, Int.toNat_of_nonneg hz_nn⟩
    exact ⟨(Int.toNat_natCast a).symm.trans_le (Int.toNat_le_toNat h1), by omega⟩
  have hnat := tendstoAE_avg_zero_of_shifted_sum_sq_le (μ := μ) (s := fun t : ℕ ↦ s (t : ℤ))
    (C_s := C_s) (fun t _ ↦ hs_Lp (t : ℤ)) fun M N hN ↦ by
      simpa only [hsum_cast (M + 1) (M + N), Nat.cast_add, Nat.cast_one] using hbound (M : ℤ) N hN
  refine hnat.congr_eventually (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_)
    Filter.EventuallyEq.rfl
  rw [hsum_cast 1 N ω, Nat.cast_one]

/-! ### 2. Counterexample to Prefix-Only Second-Moment Strong Law -/

private noncomputable def prefixCounterexampleLaw (n : ℕ) : Measure (Fin 3) :=
  if n = 0 then Measure.dirac 2
  else
    ENNReal.ofReal (2⁻¹ * (n : ℝ)⁻¹) • Measure.dirac 0 +
      ENNReal.ofReal (2⁻¹ * (n : ℝ)⁻¹) • Measure.dirac 1 +
      ENNReal.ofReal (1 - (n : ℝ)⁻¹) • Measure.dirac 2

private instance instIsProbabilityMeasurePrefixCounterexampleLaw (n : ℕ) :
    IsProbabilityMeasure (prefixCounterexampleLaw n) := by
  constructor
  dsimp only [prefixCounterexampleLaw]
  split_ifs with hn
  · simp
  · have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_r
    have hp_nn : 0 ≤ 2⁻¹ * (n : ℝ)⁻¹ := by positivity
    have hq_nn : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr hinv_le
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp_nn hp_nn, ← ENNReal.ofReal_add (add_nonneg hp_nn hp_nn) hq_nn,
      show 2⁻¹ * (n : ℝ)⁻¹ + 2⁻¹ * (n : ℝ)⁻¹ + (1 - (n : ℝ)⁻¹) = 1 by ring, ENNReal.ofReal_one]

private def prefixCounterexampleVal (n : ℕ) : Fin 3 → ℝ
  | 0 => (n : ℝ)
  | 1 => -(n : ℝ)
  | 2 => 0

private lemma integral_prefixCounterexampleLaw (n : ℕ) (g : Fin 3 → ℝ) :
    ∫ j, g j ∂prefixCounterexampleLaw n =
      if n = 0 then g 2
      else (2⁻¹ * (n : ℝ)⁻¹) * g 0 + (2⁻¹ * (n : ℝ)⁻¹) * g 1 + (1 - (n : ℝ)⁻¹) * g 2 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  dsimp only [prefixCounterexampleLaw, Measure.real]
  split_ifs with hn
  · simp
  · have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
    have hp_nn : 0 ≤ 2⁻¹ * (n : ℝ)⁻¹ := by positivity
    have hq_nn : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn_r)
    have hd (a b : Fin 3) : Measure.dirac a ({b} : Set (Fin 3)) = if a = b then 1 else 0 := by
      rw [Measure.dirac_apply' a trivial]
      by_cases hab : a = b <;> simp [hab]
    simp only [add_apply, smul_apply, hd, smul_eq_mul]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [↓reduceIte, h01, h02, h10, h12, h20, h21, mul_one, mul_zero, add_zero, zero_add,
      ENNReal.toReal_ofReal hp_nn, ENNReal.toReal_ofReal hq_nn]

/-- **Counterexample to prefix-only `O(N)` second-moment strong law**: there exists a probability
space `(Ω, μ)` and a zero-mean `L²` sequence `s : ℕ → Ω → ℝ` whose prefix sums satisfy
`MemLp (fun ω ↦ ∑ t ∈ Finset.Icc 1 N, s t ω) 2 μ` and
`∫ ω, (∑ t ∈ Finset.Icc 1 N, s t ω) ^ 2 ∂μ ≤ 1 * (N : ℝ)` for every `N ≥ 1`, yet the sample
averages `(N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, s t ω` do not converge almost surely to `0`. -/
theorem exists_prefix_sum_sq_le_not_tendstoAE_avg_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (s : ℕ → Ω → ℝ),
      (∀ t, MemLp (s t) 2 μ) ∧
      (∀ t, ∫ ω, s t ω ∂μ = 0) ∧
      (∀ N ≥ 1, MemLp (fun ω ↦ ∑ t ∈ Finset.Icc 1 N, s t ω) 2 μ ∧
        ∫ ω, (∑ t ∈ Finset.Icc 1 N, s t ω) ^ 2 ∂μ ≤ 1 * (N : ℝ)) ∧
      ¬ TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, s t ω) (fun _ ↦ 0) μ := by
  let Ω := ℕ → Fin 3
  let μ : Measure Ω := Measure.infinitePi prefixCounterexampleLaw
  let S : ℕ → Ω → ℝ := fun n ω ↦ prefixCounterexampleVal n (ω n)
  let s : ℕ → Ω → ℝ := fun t ω ↦ if t = 0 then 0 else S t ω - S (t - 1) ω
  have hS_meas (n : ℕ) : Measurable (S n) :=
    (measurable_of_finite (prefixCounterexampleVal n)).comp (measurable_pi_apply n)
  have hS_Lp (n : ℕ) : MemLp (S n) 2 μ := by
    refine MemLp.of_bound (hS_meas n).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [S]
    match ω n with
    | 0 => simp [prefixCounterexampleVal]
    | 1 => simp [prefixCounterexampleVal]
    | 2 => simp [prefixCounterexampleVal]
  have hs_Lp (t : ℕ) : MemLp (s t) 2 μ := by
    dsimp only [s]
    split_ifs
    · exact memLp_const 0
    · exact (hS_Lp t).sub (hS_Lp (t - 1))
  have hS_map (n : ℕ) (g : Fin 3 → ℝ) :
      ∫ ω, g (ω n) ∂μ = ∫ j, g j ∂prefixCounterexampleLaw n := by
    rw [← Measure.infinitePi_map_eval prefixCounterexampleLaw n,
      integral_map (measurable_pi_apply n).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable]
  have hS_mean (n : ℕ) : ∫ ω, S n ω ∂μ = 0 := by
    rw [hS_map n (prefixCounterexampleVal n), integral_prefixCounterexampleLaw]
    split_ifs with hn
    · simp [prefixCounterexampleVal]
    · simp only [prefixCounterexampleVal]; ring
  have hs_mean (t : ℕ) : ∫ ω, s t ω ∂μ = 0 := by
    dsimp only [s]
    split_ifs
    · simp
    · rw [integral_sub ((hS_Lp t).integrable one_le_two) ((hS_Lp (t - 1)).integrable one_le_two),
        hS_mean t, hS_mean (t - 1), sub_zero]
  have hsum_eq (N : ℕ) (ω : Ω) : ∑ t ∈ Finset.Icc 1 N, s t ω = S N ω := by
    induction N with
    | zero =>
      dsimp only [S]
      match ω 0 with
      | 0 => simp [prefixCounterexampleVal]
      | 1 => simp [prefixCounterexampleVal]
      | 2 => simp [prefixCounterexampleVal]
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : N + 1 ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]
      rw [hIcc, Finset.sum_insert hnotMem, ih]
      simp only [s, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sub_add_cancel]
  have hS_sq (N : ℕ) (hN : 1 ≤ N) : ∫ ω, (S N ω) ^ 2 ∂μ = (N : ℝ) := by
    have hN0 : N ≠ 0 := by omega
    have hNr0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    rw [hS_map N (fun j ↦ (prefixCounterexampleVal N j) ^ 2),
      integral_prefixCounterexampleLaw]
    simp only [hN0, ↓reduceIte, prefixCounterexampleVal]
    field_simp [hNr0]
    ring
  refine ⟨Ω, inferInstance, μ, inferInstance, s, hs_Lp, hs_mean, ?_, ?_⟩
  · intro N hN
    simp_rw [hsum_eq N]
    refine ⟨hS_Lp N, ?_⟩
    rw [hS_sq N hN, one_mul]
  · intro hae
    let E : ℕ → Set Ω := fun k ↦ (fun ω : Ω ↦ ω (k + 1)) ⁻¹' ({0, 1} : Set (Fin 3))
    have hE_meas (k : ℕ) : MeasurableSet (E k) :=
      (measurable_pi_apply (k + 1)) trivial
    have hE_indep : iIndepSet E μ := by
      have hind_coord : iIndepFun (fun k : ℕ ↦ fun ω : Ω ↦ ω (k + 1)) μ :=
        (TauCeti.Probability.iIndepFun_eval_infinitePi prefixCounterexampleLaw).precomp
          (add_left_injective 1)
      rw [iIndepSet_iff_iIndep]
      refine iIndep_of_iIndep_of_le hind_coord.iIndep fun k ↦ MeasurableSpace.generateFrom_le ?_
      rintro A rfl
      exact ⟨({0, 1} : Set (Fin 3)), trivial, rfl⟩
    have hE_prob (k : ℕ) : μ (E k) = ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := by
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hp_nn : 0 ≤ 2⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have h01_meas : MeasurableSet ({0, 1} : Set (Fin 3)) := trivial
      rw [show E k = (fun ω : Ω ↦ ω (k + 1)) ⁻¹' ({0, 1} : Set (Fin 3)) from rfl,
        ← Measure.map_apply (measurable_pi_apply (k + 1)) h01_meas,
        Measure.infinitePi_map_eval prefixCounterexampleLaw (k + 1)]
      dsimp only [prefixCounterexampleLaw]
      simp only [hk0, ↓reduceIte, add_apply, smul_apply, Measure.dirac_apply' _ h01_meas,
        smul_eq_mul]
      have h0 : (({0, 1} : Set (Fin 3)).indicator 1 0 : ℝ≥0∞) = 1 := by simp
      have h1 : (({0, 1} : Set (Fin 3)).indicator 1 1 : ℝ≥0∞) = 1 := by simp
      have h2 : (({0, 1} : Set (Fin 3)).indicator 1 2 : ℝ≥0∞) = 0 := by
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp [h20, h21]
      rw [h0, h1, mul_one, h2, mul_zero, add_zero, ← ENNReal.ofReal_add hp_nn hp_nn]
      congr 1
      ring
    have hE_tsum : (∑' k : ℕ, μ (E k)) = ∞ := by
      by_contra hne_top
      have hsum_nn : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹).toNNReal) := by
        refine ENNReal.tsum_coe_ne_top_iff_summable.mp ?_
        simpa only [hE_prob, ENNReal.ofReal] using hne_top
      have hsum_r : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
        have h1 := NNReal.summable_coe.mpr hsum_nn
        refine h1.congr fun k ↦ ?_
        exact Real.coe_toNNReal _ (by positivity)
      exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum_r)
    have hlimsup_one : μ (limsup E atTop) = 1 :=
      ProbabilityTheory.measure_limsup_eq_one hE_meas hE_indep hE_tsum
    have hsub : limsup E atTop ⊆
        {ω | ¬ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, s t ω) atTop (𝓝 0)} := by
      intro ω hω htend
      rw [mem_limsup_iff_frequently_mem] at hω
      have hev : ∀ᶠ N : ℕ in atTop, |(N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, s t ω| < (2 : ℝ)⁻¹ := by
        have hdist := (Metric.tendsto_nhds.mp htend) (2 : ℝ)⁻¹ (by positivity)
        filter_upwards [hdist] with N hN
        simpa only [Real.dist_eq, sub_zero] using hN
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
      obtain ⟨k, hk_ge, hk_mem⟩ := hω.forall_exists_of_atTop N₀
      have hlt := hN₀ (k + 1) (by omega)
      rw [hsum_eq (k + 1) ω] at hlt
      have hk_r_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have habs_one : |((k + 1 : ℕ) : ℝ)⁻¹ * S (k + 1) ω| = 1 := by
        rcases hk_mem with h0 | h1
        · change ω (k + 1) = 0 at h0
          simp only [S, h0, prefixCounterexampleVal, inv_mul_cancel₀ hk_r_ne, abs_one]
        · change ω (k + 1) = 1 at h1
          simp only [S, h1, prefixCounterexampleVal, mul_neg, inv_mul_cancel₀ hk_r_ne, abs_neg,
            abs_one]
      linarith
    have hzero : μ {ω | ¬ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 N, s t ω)
        atTop (𝓝 0)} = 0 := ae_iff.mp (tendstoAE_iff.mp hae)
    have hone_le_zero : (1 : ℝ≥0∞) ≤ 0 := hlimsup_one ▸ (measure_mono hsub).trans_eq hzero
    exact not_lt_of_ge hone_le_zero zero_lt_one

end SampleAverageAlmostSure

/-! ### 3. Higher-Order Moment Bounds for Centered Coordinatewise Products -/

section CenteredProductMoments

private lemma integrable_abs_rpow_of_memLp_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hY : MemLp Y (ENNReal.ofReal r) μ) :
    Integrable (fun ω ↦ |Y ω| ^ r) μ := by
  have hm := hY.norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hm
  simpa only [Real.norm_eq_abs] using memLp_one_iff_integrable.mp hm

private lemma memLp_of_aestronglyMeasurable_of_integrable_norm_rpow {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω} {Y : Ω → E} {r : ℝ} (hr : 0 < r)
    (hmeas : AEStronglyMeasurable Y μ) (hint : Integrable (fun ω ↦ ‖Y ω‖ ^ r) μ) :
    MemLp Y (ENNReal.ofReal r) μ := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [← memLp_norm_rpow_iff hmeas hr_ne0 ENNReal.ofReal_ne_top,
    ENNReal.div_self hr_ne0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le,
    memLp_one_iff_integrable]
  exact hint

private lemma centered_prod_euclidean_rpow_le_of_prod_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {η M_prod : ℝ} (hη : 0 < η)
    {β γ : Fin m → Ω → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hZ_Lp : ∀ i, MemLp (fun ω ↦ β i ω * γ i ω) (ENNReal.ofReal (2 + η)) μ)
    (hZ_bdd : ∀ i, ∫ ω, |β i ω * γ i ω| ^ (2 + η) ∂μ ≤ M_prod)
    (hX : ∀ ω i, (X ω).ofLp i = β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ) :
    MemLp X (ENNReal.ofReal (2 + η)) μ ∧
      ∫ ω, ‖X ω‖ ^ (2 + η) ∂μ ≤ 2 ^ (2 + η) * (m : ℝ) ^ (1 + η / 2) * M_prod := by
  have hr_pos : 0 < 2 + η := by linarith
  have hr_gt1 : 1 < 2 + η := by linarith
  let c : Fin m → ℝ := fun i ↦ ∫ ω', β i ω' * γ i ω' ∂μ
  let Y : Fin m → Ω → ℝ := fun i ω ↦ β i ω * γ i ω - c i
  have hY_Lp (i : Fin m) : MemLp (Y i) (ENNReal.ofReal (2 + η)) μ :=
    (hZ_Lp i).sub (memLp_const (c i))
  have hY_int (i : Fin m) : Integrable (fun ω ↦ |Y i ω| ^ (2 + η)) μ :=
    integrable_abs_rpow_of_memLp_pos hr_pos (hY_Lp i)
  have hc_rpow_le (i : Fin m) : |c i| ^ (2 + η) ≤ M_prod := by
    have hlyap := lyapunov_rpow_le (r := 1) (p := 2 + η) zero_lt_one hr_gt1.le (hZ_Lp i)
    have hc_le1 : |c i| ≤ ∫ ω', |β i ω' * γ i ω'| ^ (1 : ℝ) ∂μ := by
      simpa only [Real.norm_eq_abs, Real.rpow_one] using
        norm_integral_le_integral_norm (fun ω' ↦ β i ω' * γ i ω')
    rw [div_one, Real.rpow_one] at hlyap
    have hpow := Real.rpow_le_rpow (abs_nonneg (c i)) (hc_le1.trans hlyap) hr_pos.le
    have hint_nn : 0 ≤ ∫ ω, |β i ω * γ i ω| ^ (2 + η) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hpow
    exact hpow.trans (hZ_bdd i)
  have hY_bdd (i : Fin m) : ∫ ω, |Y i ω| ^ (2 + η) ∂μ ≤ 2 ^ (2 + η) * M_prod := by
    have hcr := cr_ineq_rpow (μ := μ) (X₁ := fun ω ↦ β i ω * γ i ω) (X₂ := fun _ ↦ -c i)
      hr_pos (hZ_Lp i) (memLp_const (-c i))
    have hnot_le1 : ¬ 2 + η ≤ 1 := by linarith
    simp only [hnot_le1, ↓reduceIte] at hcr
    rw [show (2 + η) - 1 = 1 + η by ring] at hcr
    have heq_sub : (fun ω ↦ |β i ω * γ i ω + -c i| ^ (2 + η)) =
        fun ω ↦ |Y i ω| ^ (2 + η) := by
      ext ω; dsimp only [Y]; rw [sub_eq_add_neg]
    have hconst_int : ∫ _ω : Ω, |-c i| ^ (2 + η) ∂μ = |c i| ^ (2 + η) := by
      simp [abs_neg, probReal_univ]
    rw [heq_sub, hconst_int] at hcr
    refine hcr.trans ?_
    calc (2 : ℝ) ^ (1 + η) * ((∫ ω, |β i ω * γ i ω| ^ (2 + η) ∂μ) + |c i| ^ (2 + η))
        ≤ (2 : ℝ) ^ (1 + η) * (M_prod + M_prod) :=
          mul_le_mul_of_nonneg_left (add_le_add (hZ_bdd i) (hc_rpow_le i)) (by positivity)
      _ = 2 ^ (2 + η) * M_prod := by
          rw [show (2 : ℝ) + η = (1 + η) + 1 by ring, Real.rpow_add_one two_ne_zero]; ring
  have hpt_norm (ω : Ω) :
      ‖X ω‖ ^ (2 + η) ≤ (m : ℝ) ^ (η / 2) * ∑ i : Fin m, |Y i ω| ^ (2 + η) := by
    have hnorm_sq : ‖X ω‖ ^ 2 = ∑ i : Fin m, (Y i ω) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, hX ω i]
    have h_lhs : ‖X ω‖ ^ (2 + η) = |∑ i : Fin m, (Y i ω) ^ 2| ^ ((2 + η) / 2) := by
      have hsum_nn : 0 ≤ ∑ i : Fin m, (Y i ω) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [abs_of_nonneg hsum_nn, ← hnorm_sq, ← Real.rpow_two ‖X ω‖,
        ← Real.rpow_mul (norm_nonneg (X ω)), show (2 : ℝ) * ((2 + η) / 2) = 2 + η by ring]
    rw [h_lhs]
    have hfin := finset_sum_rpow_le (Finset.univ : Finset (Fin m)) (fun i ↦ (Y i ω) ^ 2)
      (by linarith : 1 ≤ (2 + η) / 2)
    rw [Finset.card_univ, Fintype.card_fin, show (2 + η) / 2 - 1 = η / 2 by ring] at hfin
    refine hfin.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (Y i ω), ← Real.rpow_two |Y i ω|,
      ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * ((2 + η) / 2) = 2 + η by ring]
  have hX_eq : X = fun ω ↦ WithLp.toLp 2 (fun i ↦ Y i ω) := by
    ext ω i; exact hX ω i
  have hX_meas : AEStronglyMeasurable X μ := by
    rw [hX_eq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp_aestronglyMeasurable
      (aestronglyMeasurable_iff_aemeasurable.mpr
        (aemeasurable_pi_iff.mpr fun i ↦ (hY_Lp i).aemeasurable))
  have hdom_int : Integrable (fun ω ↦ (m : ℝ) ^ (η / 2) * ∑ i : Fin m, |Y i ω| ^ (2 + η)) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hY_int i).const_mul _
  have hX_int : Integrable (fun ω ↦ ‖X ω‖ ^ (2 + η)) μ := by
    refine hdom_int.mono'
      ((Real.continuous_rpow_const hr_pos.le).comp_aestronglyMeasurable hX_meas.norm)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpt_norm ω
  refine ⟨memLp_of_aestronglyMeasurable_of_integrable_norm_rpow hr_pos hX_meas hX_int, ?_⟩
  calc ∫ ω, ‖X ω‖ ^ (2 + η) ∂μ
      ≤ ∫ ω, (m : ℝ) ^ (η / 2) * ∑ i : Fin m, |Y i ω| ^ (2 + η) ∂μ :=
        integral_mono hX_int hdom_int hpt_norm
    _ = (m : ℝ) ^ (η / 2) * ∑ i : Fin m, ∫ ω, |Y i ω| ^ (2 + η) ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hY_int i]
    _ ≤ (m : ℝ) ^ (η / 2) * ∑ _i : Fin m, (2 ^ (2 + η) * M_prod) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hY_bdd i) (by positivity)
    _ = 2 ^ (2 + η) * (m : ℝ) ^ (1 + η / 2) * M_prod := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rcases eq_or_ne m 0 with rfl | hm
        · simp [Real.zero_rpow (by positivity : η / 2 ≠ 0),
            Real.zero_rpow (by positivity : 1 + η / 2 ≠ 0)]
        · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
          rw [show (1 : ℝ) + η / 2 = (η / 2) + 1 by ring, Real.rpow_add_one hm_pos.ne']
          ring

/-- **Uniform `(2 + δ)`-th Euclidean norm moment bound for centered products under `(4 + 2δ)`-th
moments**: on a probability space `(Ω, μ)`, if `δ > 0`, `β i, γ i ∈ L^(4 + 2δ)(μ)` with
`(4 + 2δ)`-th absolute moments bounded by `C_β` and `C_γ`, and `X : Ω → EuclideanSpace ℝ (Fin m)`
has coordinates `(X ω).ofLp i = β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ`, then
`X ∈ L^(2 + δ)(μ)` and
`∫ ω, ‖X ω‖ ^ (2 + δ) ∂μ ≤ 2 ^ (2 + δ) * (m : ℝ) ^ (1 + δ / 2) * √(C_β * C_γ)`. -/
theorem integral_norm_centered_prod_rpow_two_add_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {δ C_β C_γ : ℝ} (hδ : 0 < δ)
    {β γ : Fin m → Ω → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hβ : ∀ i, MemLp (β i) (ENNReal.ofReal (4 + 2 * δ)) μ)
    (hγ : ∀ i, MemLp (γ i) (ENNReal.ofReal (4 + 2 * δ)) μ)
    (hC_β : ∀ i, ∫ ω, |β i ω| ^ (4 + 2 * δ) ∂μ ≤ C_β)
    (hC_γ : ∀ i, ∫ ω, |γ i ω| ^ (4 + 2 * δ) ∂μ ≤ C_γ)
    (hX : ∀ ω i, (X ω).ofLp i = β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ) :
    MemLp X (ENNReal.ofReal (2 + δ)) μ ∧
      ∫ ω, ‖X ω‖ ^ (2 + δ) ∂μ ≤ 2 ^ (2 + δ) * (m : ℝ) ^ (1 + δ / 2) * Real.sqrt (C_β * C_γ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hX0 : X = 0 := by ext ω i; exact Fin.elim0 i
    subst hX0
    refine ⟨MemLp.zero, ?_⟩
    simp [Real.zero_rpow (by linarith : 2 + δ ≠ 0),
      Real.zero_rpow (by linarith : 1 + δ / 2 ≠ 0)]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let i₀ : Fin m := ⟨0, hm_pos⟩
    have hCβ_nn : 0 ≤ C_β :=
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans (hC_β i₀)
    have hr_pos : 0 < 2 + δ := by linarith
    have h2r_pos : 0 < 4 + 2 * δ := by linarith
    have half_Lp {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal (4 + 2 * δ)) μ) :
        MemLp (fun ω ↦ |f ω| ^ (2 + δ)) 2 μ := by
      have hint_2r := integrable_abs_rpow_of_memLp_pos h2r_pos hf
      have hmeas_r : AEStronglyMeasurable (fun ω ↦ |f ω| ^ (2 + δ)) μ :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr hr_pos.le).comp_aestronglyMeasurable
          hf.aestronglyMeasurable
      have hint_sq : Integrable (fun ω ↦ ‖|f ω| ^ (2 + δ)‖ ^ (2 : ℝ)) μ := by
        refine hint_2r.congr (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), show (2 + δ) * 2 = 4 + 2 * δ by ring]
      have hLp2 := memLp_of_aestronglyMeasurable_of_integrable_norm_rpow zero_lt_two
        hmeas_r hint_sq
      rwa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hLp2
    have hZ (i : Fin m) :
        MemLp (fun ω ↦ β i ω * γ i ω) (ENNReal.ofReal (2 + δ)) μ ∧
          ∫ ω, |β i ω * γ i ω| ^ (2 + δ) ∂μ ≤ Real.sqrt (C_β * C_γ) := by
      have hU : MemLp (fun ω ↦ |β i ω| ^ (2 + δ)) 2 μ := half_Lp (hβ i)
      have hV : MemLp (fun ω ↦ |γ i ω| ^ (2 + δ)) 2 μ := half_Lp (hγ i)
      have hpt_eq (ω : Ω) :
          |β i ω * γ i ω| ^ (2 + δ) = |β i ω| ^ (2 + δ) * |γ i ω| ^ (2 + δ) := by
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      have hint_Z : Integrable (fun ω ↦ ‖β i ω * γ i ω‖ ^ (2 + δ)) μ := by
        have hmul : Integrable (fun ω ↦ |β i ω| ^ (2 + δ) * |γ i ω| ^ (2 + δ)) μ :=
          hU.integrable_mul hV
        exact hmul.congr (ae_of_all _ fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, hpt_eq ω])
      have hmeas_Z : AEStronglyMeasurable (fun ω ↦ β i ω * γ i ω) μ :=
        (hβ i).aestronglyMeasurable.mul (hγ i).aestronglyMeasurable
      have hcs := (abs_integral_mul_le_sqrt_integral_sq hU hV).2
      have hsq_eq (f : Ω → ℝ) :
          (∫ ω, (|f ω| ^ (2 + δ)) ^ 2 ∂μ) = ∫ ω, |f ω| ^ (4 + 2 * δ) ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only
          rw [← Real.rpow_two (|f ω| ^ (2 + δ)),
            ← Real.rpow_mul (abs_nonneg _), show (2 + δ) * 2 = 4 + 2 * δ by ring])
      have hint_lhs : ∫ ω, |β i ω * γ i ω| ^ (2 + δ) ∂μ =
          ∫ ω, |(|β i ω| ^ (2 + δ)) * (|γ i ω| ^ (2 + δ))| ∂μ :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only
          have hnn : 0 ≤ (|β i ω| ^ (2 + δ)) * (|γ i ω| ^ (2 + δ)) :=
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
          rw [hpt_eq ω, abs_of_nonneg hnn])
      refine ⟨memLp_of_aestronglyMeasurable_of_integrable_norm_rpow hr_pos hmeas_Z hint_Z, ?_⟩
      rw [hint_lhs]
      refine hcs.trans ?_
      rw [hsq_eq (β i), hsq_eq (γ i)]
      exact Real.sqrt_le_sqrt (mul_le_mul (hC_β i) (hC_γ i)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hCβ_nn)
    exact centered_prod_euclidean_rpow_le_of_prod_bound hδ
      (fun i ↦ (hZ i).1) (fun i ↦ (hZ i).2) hX

/-- **Uniform `(2 + δ / 2)`-th Euclidean norm moment bound for centered products under `(4 + δ)`-th
moments**: on a probability space `(Ω, μ)`, if `δ > 0`, `β i, γ i ∈ L^(4 + δ)(μ)` with
`(4 + δ)`-th absolute moments bounded by `C_β` and `C_γ`, and `X : Ω → EuclideanSpace ℝ (Fin m)`
has coordinates `(X ω).ofLp i = β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ`, then
`X ∈ L^(2 + δ / 2)(μ)` and
`∫ ω, ‖X ω‖ ^ (2 + δ / 2) ∂μ ≤ 2 ^ (2 + δ / 2) * (m : ℝ) ^ (1 + δ / 4) * √(C_β * C_γ)`. -/
theorem integral_norm_centered_prod_rpow_two_add_half_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {δ C_β C_γ : ℝ} (hδ : 0 < δ)
    {β γ : Fin m → Ω → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hβ : ∀ i, MemLp (β i) (ENNReal.ofReal (4 + δ)) μ)
    (hγ : ∀ i, MemLp (γ i) (ENNReal.ofReal (4 + δ)) μ)
    (hC_β : ∀ i, ∫ ω, |β i ω| ^ (4 + δ) ∂μ ≤ C_β)
    (hC_γ : ∀ i, ∫ ω, |γ i ω| ^ (4 + δ) ∂μ ≤ C_γ)
    (hX : ∀ ω i, (X ω).ofLp i = β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ) :
    MemLp X (ENNReal.ofReal (2 + δ / 2)) μ ∧
      ∫ ω, ‖X ω‖ ^ (2 + δ / 2) ∂μ ≤
        2 ^ (2 + δ / 2) * (m : ℝ) ^ (1 + δ / 4) * Real.sqrt (C_β * C_γ) := by
  have h4 : (4 : ℝ) + 2 * (δ / 2) = 4 + δ := by ring
  have hquarter : (δ / 2) / 2 = δ / 4 := by ring
  have hres := integral_norm_centered_prod_rpow_two_add_le (δ := δ / 2) (half_pos hδ)
    (by simpa only [h4] using hβ) (by simpa only [h4] using hγ)
    (by simpa only [h4] using hC_β) (by simpa only [h4] using hC_γ) hX
  rwa [hquarter] at hres

/-- **Uniform `(2 + δ)`-th Euclidean norm moment bound for centered products of coordinatewise
independent random variables**: on a probability space `(Ω, μ)`, if `δ > 0`, `β i` and `γ i` are
independent under `μ` for each `i`, `β i, γ i ∈ L^(2 + δ)(μ)` with `(2 + δ)`-th absolute moments
bounded by `C_β` and `C_γ`, and `X : Ω → EuclideanSpace ℝ (Fin m)` has coordinates
`(X ω).ofLp i = β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ`, then `X ∈ L^(2 + δ)(μ)` and
`∫ ω, ‖X ω‖ ^ (2 + δ) ∂μ ≤ 2 ^ (2 + δ) * (m : ℝ) ^ (1 + δ / 2) * (C_β * C_γ)`. -/
theorem integral_norm_centered_prod_rpow_two_add_le_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {δ C_β C_γ : ℝ} (hδ : 0 < δ)
    {β γ : Fin m → Ω → ℝ} {X : Ω → EuclideanSpace ℝ (Fin m)}
    (hind : ∀ i, IndepFun (β i) (γ i) μ)
    (hβ : ∀ i, MemLp (β i) (ENNReal.ofReal (2 + δ)) μ)
    (hγ : ∀ i, MemLp (γ i) (ENNReal.ofReal (2 + δ)) μ)
    (hC_β : ∀ i, ∫ ω, |β i ω| ^ (2 + δ) ∂μ ≤ C_β)
    (hC_γ : ∀ i, ∫ ω, |γ i ω| ^ (2 + δ) ∂μ ≤ C_γ)
    (hX : ∀ ω i, (X ω).ofLp i = β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ) :
    MemLp X (ENNReal.ofReal (2 + δ)) μ ∧
      ∫ ω, ‖X ω‖ ^ (2 + δ) ∂μ ≤ 2 ^ (2 + δ) * (m : ℝ) ^ (1 + δ / 2) * (C_β * C_γ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hX0 : X = 0 := by ext ω i; exact Fin.elim0 i
    subst hX0
    refine ⟨MemLp.zero, ?_⟩
    simp [Real.zero_rpow (by linarith : 2 + δ ≠ 0),
      Real.zero_rpow (by linarith : 1 + δ / 2 ≠ 0)]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let i₀ : Fin m := ⟨0, hm_pos⟩
    have hCβ_nn : 0 ≤ C_β :=
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans (hC_β i₀)
    have hr_pos : 0 < 2 + δ := by linarith
    have hφ_meas : Measurable (fun x : ℝ ↦ |x| ^ (2 + δ)) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr hr_pos.le).measurable
    have hZ (i : Fin m) :
        MemLp (fun ω ↦ β i ω * γ i ω) (ENNReal.ofReal (2 + δ)) μ ∧
          ∫ ω, |β i ω * γ i ω| ^ (2 + δ) ∂μ ≤ C_β * C_γ := by
      have hind_pow : IndepFun (fun ω ↦ |β i ω| ^ (2 + δ)) (fun ω ↦ |γ i ω| ^ (2 + δ)) μ :=
        (hind i).comp hφ_meas hφ_meas
      have hint_β := integrable_abs_rpow_of_memLp_pos hr_pos (hβ i)
      have hint_γ := integrable_abs_rpow_of_memLp_pos hr_pos (hγ i)
      have hpt_eq (ω : Ω) :
          |β i ω * γ i ω| ^ (2 + δ) = |β i ω| ^ (2 + δ) * |γ i ω| ^ (2 + δ) := by
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      have hint_Z : Integrable (fun ω ↦ ‖β i ω * γ i ω‖ ^ (2 + δ)) μ := by
        have hmul : Integrable (fun ω ↦ |β i ω| ^ (2 + δ) * |γ i ω| ^ (2 + δ)) μ :=
          hind_pow.integrable_mul hint_β hint_γ
        exact hmul.congr (ae_of_all _ fun ω ↦ by
          dsimp only; rw [Real.norm_eq_abs, hpt_eq ω])
      have hmeas_Z : AEStronglyMeasurable (fun ω ↦ β i ω * γ i ω) μ :=
        (hβ i).aestronglyMeasurable.mul (hγ i).aestronglyMeasurable
      refine ⟨memLp_of_aestronglyMeasurable_of_integrable_norm_rpow hr_pos hmeas_Z hint_Z, ?_⟩
      simp_rw [hpt_eq]
      rw [hind_pow.integral_fun_mul_eq_mul_integral hint_β.aestronglyMeasurable
        hint_γ.aestronglyMeasurable]
      exact mul_le_mul (hC_β i) (hC_γ i)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hCβ_nn
    exact centered_prod_euclidean_rpow_le_of_prod_bound hδ
      (fun i ↦ (hZ i).1) (fun i ↦ (hZ i).2) hX

/-! ### 4. Counterexample to `(4 + δ)`-Moment Implication Without Independence -/

/-- **Counterexample to `(2 + δ)`-integrability under `(4 + δ)`-th moments without independence**:
for every `δ > 0`, there exist a probability space `(Ω, μ)`, random variables
`β γ : Fin 1 → Ω → ℝ`, and `C > 0` such that `β i, γ i ∈ L^(4 + δ)(μ)` with
`∫ ω, |β i ω| ^ (4 + δ) ∂μ ≤ C` and `∫ ω, |γ i ω| ^ (4 + δ) ∂μ ≤ C`, yet for the centered product
vector `X ω = WithLp.toLp 2 (fun i ↦ β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ)`, the `(2 + δ)`-th
norm power `ω ↦ ‖X ω‖ ^ (2 + δ)` is not integrable under `μ` (and `X ∉ L^(2 + δ)(μ)`). -/
theorem exists_fourth_plus_delta_not_integrable_centered_prod_two_plus_delta
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (β γ : Fin 1 → Ω → ℝ) (C : ℝ),
      0 < C ∧
      (∀ i, MemLp (β i) (ENNReal.ofReal (4 + δ)) μ ∧ ∫ ω, |β i ω| ^ (4 + δ) ∂μ ≤ C) ∧
      (∀ i, MemLp (γ i) (ENNReal.ofReal (4 + δ)) μ ∧ ∫ ω, |γ i ω| ^ (4 + δ) ∂μ ≤ C) ∧
      ¬ Integrable (fun ω ↦
        ‖WithLp.toLp 2 (fun i : Fin 1 ↦ β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ)‖ ^ (2 + δ)) μ ∧
      ¬ MemLp (fun ω ↦
        WithLp.toLp 2 (fun i : Fin 1 ↦ β i ω * γ i ω - ∫ ω', β i ω' * γ i ω' ∂μ))
        (ENNReal.ofReal (2 + δ)) μ := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one]
  let α : ℝ := 1 / (4 + 3 * δ / 2)
  have hden_pos : 0 < 4 + 3 * δ / 2 := by linarith
  let f : ℝ → ℝ := fun x ↦ x ^ (-α)
  have hf_meas : AEStronglyMeasurable f μ :=
    (continuousOn_id.rpow_const fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦
      Or.inl hx.1.ne').aestronglyMeasurable measurableSet_Ioo
  have hp1_gt : -1 < -α * (4 + δ) := by
    dsimp only [α]
    rw [div_eq_mul_inv, one_mul, neg_mul, neg_lt_neg_iff, inv_mul_lt_iff₀ hden_pos]
    linarith
  have hint_4d : Integrable (fun x ↦ ‖f x‖ ^ (4 + δ)) μ := by
    have h_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-α * (4 + δ))) (Ioo 0 1) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hp1_gt
    refine h_rpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
  have hf_Lp : MemLp f (ENNReal.ofReal (4 + δ)) μ :=
    memLp_of_aestronglyMeasurable_of_integrable_norm_rpow (by linarith) hf_meas hint_4d
  let C : ℝ := (∫ x, |f x| ^ (4 + δ) ∂μ) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∫ x, |f x| ^ (4 + δ) ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    dsimp only [C]; linarith
  have hnot_int_prod : ¬ Integrable (fun x ↦ |f x * f x - ∫ y, f y * f y ∂μ| ^ (2 + δ)) μ := by
    intro hint_sub
    let c : ℝ := ∫ y, f y * f y ∂μ
    have hsub_meas : AEStronglyMeasurable (fun x ↦ f x * f x - c) μ :=
      (hf_meas.mul hf_meas).sub aestronglyMeasurable_const
    have hsub_Lp : MemLp (fun x ↦ f x * f x - c) (ENNReal.ofReal (2 + δ)) μ :=
      memLp_of_aestronglyMeasurable_of_integrable_norm_rpow (by linarith) hsub_meas
        (by simpa only [Real.norm_eq_abs] using hint_sub)
    have hff_Lp : MemLp (fun x ↦ f x * f x) (ENNReal.ofReal (2 + δ)) μ := by
      have hadd : MemLp (fun x ↦ (f x * f x - c) + c) (ENNReal.ofReal (2 + δ)) μ :=
        hsub_Lp.add (memLp_const c)
      exact hadd.ae_eq (ae_of_all _ fun x ↦ sub_add_cancel _ _)
    have hint_ff : IntegrableOn (fun x ↦ |f x * f x| ^ (2 + δ)) (Ioo 0 1) volume :=
      integrable_abs_rpow_of_memLp_pos (by linarith) hff_Lp
    have hint_on : IntegrableOn (fun x : ℝ ↦ x ^ (-2 * α * (2 + δ))) (Ioo 0 1) volume := by
      refine (hint_ff.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo)
      dsimp only [f]
      rw [← Real.rpow_add hx.1, show -α + -α = -2 * α by ring,
        abs_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
    have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint_on
    have hge : -2 * α * (2 + δ) ≤ -1 := by
      dsimp only [α]
      have hfrac : 1 ≤ (2 * (2 + δ)) / (4 + 3 * δ / 2) := by
        rw [one_le_div hden_pos]; linarith
      have heq_e : -2 * (1 / (4 + 3 * δ / 2)) * (2 + δ) = -((2 * (2 + δ)) / (4 + 3 * δ / 2)) := by
        ring
      linarith
    linarith
  let β : Fin 1 → ℝ → ℝ := fun _ ↦ f
  let X : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦
    WithLp.toLp 2 (fun i : Fin 1 ↦ β i x * β i x - ∫ y, β i y * β i y ∂μ)
  have hnorm_X (x : ℝ) : ‖X x‖ = |f x * f x - ∫ y, f y * f y ∂μ| := by
    have hsq : ‖X x‖ ^ 2 = (f x * f x - ∫ y, f y * f y ∂μ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [X, β, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg (X x)), hsq, Real.sqrt_sq_eq_abs]
  have hnot_int_X : ¬ Integrable (fun x ↦ ‖X x‖ ^ (2 + δ)) μ := by
    simpa only [hnorm_X] using hnot_int_prod
  have hnot_Lp_X : ¬ MemLp X (ENNReal.ofReal (2 + δ)) μ := by
    intro hLpX
    have hr_pos : 0 < 2 + δ := by linarith
    have hm := hLpX.norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr_pos.le, memLp_one_iff_integrable] at hm
    exact hnot_int_X hm
  exact ⟨ℝ, inferInstance, μ, hprob, β, β, C, hC_pos,
    fun _ ↦ ⟨hf_Lp, by dsimp only [β, C]; linarith⟩,
    fun _ ↦ ⟨hf_Lp, by dsimp only [β, C]; linarith⟩,
    hnot_int_X, hnot_Lp_X⟩

end CenteredProductMoments

end Papers.arxiv_2112_10319.FIRLeastSquares
