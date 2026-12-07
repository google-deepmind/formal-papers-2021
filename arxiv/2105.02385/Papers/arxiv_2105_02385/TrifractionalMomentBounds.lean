module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyue Han, "A Gladyshev theorem for
   trifractional Brownian motion and $n$-th order fractional Brownian motion", arXiv:2105.02385,
   https://arxiv.org/abs/2105.02385, DOI: https://doi.org/10.1214/21-ecp422. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02385.TrifractionalBoundaryBounds

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Trifractional Brownian Motion: Dyadic Sum, Expectation, and Variance Bounds

Formalization of the finite-sum asymptotic bounds and expectation/variance bounds
(Eqs. (3.9), (3.10), (3.11), and (3.12)) for trifractional Brownian motion in Han
(`arXiv:2105.02385`). Gaussian lower-tail divergence and double-sum row limits reside in
`Papers.arxiv_2105_02385.TrifractionalDoubleSumBounds`.

## Main declarations

* `Papers.arxiv_2105_02385.sum_Icc_rpow_le_of_lt_neg_one`,
  `Papers.arxiv_2105_02385.sum_Icc_rpow_neg_one_le`,
  `Papers.arxiv_2105_02385.sum_Icc_rpow_le_of_neg_one_lt_nonpos`,
  `Papers.arxiv_2105_02385.sum_Icc_pred_le`,
  `Papers.arxiv_2105_02385.summable_mul_rpow_two_neg`:
  dyadic partial-sum bounds and exponential-polynomial summability helpers.
* `Papers.arxiv_2105_02385.integral_weightedQuadraticVar_trifbm_le`,
  `Papers.arxiv_2105_02385.trifbm_diag_sum_bdd_of_lt_half`,
  `Papers.arxiv_2105_02385.trifbm_diag_sum_bdd_of_half_lt`,
  `Papers.arxiv_2105_02385.tendsto_integral_weightedQuadraticVar_trifbm_zero`,
  `Papers.arxiv_2105_02385.summable_variance_weightedQuadraticVar_trifbm`:
  expectation and variance convergence/summability for subcritical exponents.

## Source correspondence

* `TriGladysehv_210504.tex` (`arXiv:2105.02385`):
  * Eqs. (3.9), (3.10), (3.11), and (3.12):
    `Papers.arxiv_2105_02385.integral_weightedQuadraticVar_trifbm_le`,
    `Papers.arxiv_2105_02385.trifbm_diag_sum_bdd_of_half_lt`,
    `Papers.arxiv_2105_02385.summable_variance_weightedQuadraticVar_trifbm`.

## Formalization Notes

* Proof display Eq. (3.12) (`TriGladysehv_210504.tex:508`): displays `(jk)^{4HK-2}` /
  `k^{2HK-1}` instead of `(jk)^{2HK-2}` / `k^{2HK-2}` from Eq. (3.1); the
  corrected squaring of Lemma 3.1(a) gives the exact stated `O`-bounds in Eq. (3.12)
  (`summable_variance_weightedQuadraticVar_trifbm`).
-/

namespace Papers.arxiv_2105_02385

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Real

section DyadicSumBounds

/-- Uniform bound for `∑ k ∈ Icc 1 N, k ^ p` when `p < -1`. -/
theorem sum_Icc_rpow_le_of_lt_neg_one {p : ℝ} (hp : p < -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ p ≤ C := by
  have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ p) := Real.summable_nat_rpow.mpr hp
  refine ⟨∑' k : ℕ, (k : ℝ) ^ p, tsum_nonneg fun k ↦ Real.rpow_nonneg k.cast_nonneg _, fun N ↦ ?_⟩
  exact hs.sum_le_tsum (Finset.Icc 1 N) fun k _ ↦ Real.rpow_nonneg k.cast_nonneg _

/-- Dyadic harmonic sum bound `∑ k ∈ Icc 1 (2 ^ n), k ^ (-1) ≤ n + 1`. -/
theorem sum_Icc_rpow_neg_one_le (n : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (-1 : ℝ) ≤ (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (n + 1)) =
        Finset.Icc 1 (2 ^ n) ∪ Finset.Icc (2 ^ n + 1) (2 ^ (n + 1)) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc]
      rw [pow_succ']
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ n)) (Finset.Icc (2 ^ n + 1) (2 ^ (n + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    have htail :
        ∑ k ∈ Finset.Icc (2 ^ n + 1 : ℕ) (2 ^ (n + 1)), (k : ℝ) ^ (-1 : ℝ) ≤ 1 := by
      have hterm (k : ℕ) (hk : k ∈ Finset.Icc (2 ^ n + 1 : ℕ) (2 ^ (n + 1))) :
          (k : ℝ) ^ (-1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ (-1 : ℝ) := by
        rw [Finset.mem_Icc] at hk
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        exact_mod_cast (by omega : 2 ^ n ≤ k)
      have hcard : (Finset.Icc (2 ^ n + 1 : ℕ) (2 ^ (n + 1))).card = 2 ^ n := by
        rw [Nat.card_Icc, pow_succ']
        omega
      calc ∑ k ∈ Finset.Icc (2 ^ n + 1 : ℕ) (2 ^ (n + 1)), (k : ℝ) ^ (-1 : ℝ)
          ≤ ∑ _ ∈ Finset.Icc (2 ^ n + 1 : ℕ) (2 ^ (n + 1)), ((2 ^ n : ℕ) : ℝ) ^ (-1 : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (2 ^ n : ℝ) * (2 ^ n : ℝ)⁻¹ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Real.rpow_neg_one]; push_cast; rfl
        _ = 1 := mul_inv_cancel₀ (by positivity)
    rw [hsplit, Finset.sum_union hdisj]
    push_cast
    linarith

/-- Integral comparison bound `∑ k ∈ Icc 1 M, k ^ p ≤ M ^ (p + 1) / (p + 1)` for
`-1 < p ≤ 0`. -/
theorem sum_Icc_rpow_le_of_neg_one_lt_nonpos {p : ℝ} (hp0 : -1 < p) (hp1 : p ≤ 0) (M : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) M, (k : ℝ) ^ p ≤ (M : ℝ) ^ (p + 1) / (p + 1) := by
  have hint (k : ℕ) : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow' hp0
  have hsum_int :
      ∑ k ∈ Finset.Icc (1 : ℕ) M, ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), t ^ p =
        ∫ t in (0 : ℝ)..(M : ℝ), t ^ p := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih, Nat.add_sub_cancel]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegral.intervalIntegrable_rpow' hp0)
        (intervalIntegral.intervalIntegrable_rpow' hp0)
  have hcell (k : ℕ) (hk : k ∈ Finset.Icc (1 : ℕ) M) :
      (k : ℝ) ^ p ≤ ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), t ^ p := by
    rw [Finset.mem_Icc] at hk
    have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hk.1, Nat.cast_one]; ring
    have hconst : (k : ℝ) ^ p = ∫ _ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (k : ℝ) ^ p := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, one_mul]
    rw [hconst, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hint k))
      measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) ht.1
    exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2 hp1
  have hint_eval : ∫ t in (0 : ℝ)..(M : ℝ), t ^ p = (M : ℝ) ^ (p + 1) / (p + 1) := by
    rw [integral_rpow (Or.inl hp0), Real.zero_rpow (by linarith), sub_zero]
  exact (Finset.sum_le_sum hcell).trans_eq (hsum_int.trans hint_eval)

/-- Shifted-index sum bound `∑ k ∈ Icc 2 N, f (k - 1) ≤ ∑ k ∈ Icc 1 N, f k` for nonnegative `f`. -/
theorem sum_Icc_pred_le {N : ℕ} (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ Finset.Icc (2 : ℕ) N, f (k - 1) ≤ ∑ k ∈ Finset.Icc (1 : ℕ) N, f k := by
  by_cases hN : 2 ≤ N
  · have hbij : ∑ k ∈ Finset.Icc (2 : ℕ) N, f (k - 1) = ∑ k ∈ Finset.Icc (1 : ℕ) (N - 1), f k := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; exact ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N 1))
      fun k _ _ ↦ hf k
  · have hemp : Finset.Icc (2 : ℕ) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact Finset.sum_nonneg fun k _ ↦ hf k

/-- Summability of `((n : ℝ) + 1) ^ 2 * 2 ^ (-c * n)` for `0 < c`. -/
theorem summable_mul_rpow_two_neg {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-c * (n : ℝ))) := by
  let r : ℝ := (2 : ℝ) ^ (-c)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc)
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 0 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 0 hnorm
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have heq (n : ℕ) : ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-c * (n : ℝ)) =
      (n : ℝ) ^ 2 * r ^ n + 2 * ((n : ℝ) ^ 1 * r ^ n) + (n : ℝ) ^ 0 * r ^ n := by
    have hrpow : (2 : ℝ) ^ (-c * (n : ℝ)) = r ^ n := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-c)) n, ← Real.rpow_mul two_pos.le]
    rw [hrpow]
    ring
  simp_rw [heq]
  exact (hs2.add (hs1.mul_left 2)).add hs0

end DyadicSumBounds

section TrifbmMomentAndVariance

/-- Expectation upper bound (Eq. (3.9)) for a centered Gaussian process with covariance
`trifbmCov H K`:
`E[S_n^α] ≤ 2^((α - 2 H K) n) * ((2 - 2^K) + L₁ * ∑ k ∈ Icc 1 (2^n), k^(2 H K - 2))`. -/
theorem integral_weightedQuadraticVar_trifbm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t) (α : ℝ) (n : ℕ) :
    ∫ ω, weightedQuadraticVar Z 1 α n ω ∂P ≤
      (2 : ℝ) ^ ((α - 2 * H * K) * (n : ℝ)) *
        ((2 - (2 : ℝ) ^ K) +
          trifbmBoundConst₁ H K *
            ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2)) := by
  rw [integral_weightedQuadraticVar_one hZ_gp]
  have h1 : 1 ∈ Finset.Icc (1 : ℕ) (2 ^ n) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩
  have hsplit :
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k =
        incrCov Z P n n 1 1 + ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n k k := by
    have hset : Finset.Icc (1 : ℕ) (2 ^ n) = insert 1 (Finset.Icc 2 (2 ^ n)) := by
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
  have hdiag1 : incrCov Z P n n 1 1 = (2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
    rw [incrCov_trifbm_one_one hH0 hK0 hZ_gp hZ_mean hZ_cov n n, trifbmCov_self hH0.ne' hK0.ne']
    have hcast : ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
      push_cast; rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    rw [hcast, ← Real.rpow_mul two_pos.le]
    congr 2; ring
  have hdiag_k (k : ℕ) (hk : k ∈ Finset.Icc (2 : ℕ) (2 ^ n)) :
      incrCov Z P n n k k ≤
        trifbmBoundConst₁ H K * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
          ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) := by
    have hk1 : 1 < k := (Finset.mem_Icc.mp hk).1
    refine (lemma_upper_bound_1a hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov hk1 hk1).2.trans_eq ?_
    have hnn_eq : -((n + n : ℕ) : ℝ) * (H * K) = -(2 * H * K * (n : ℝ)) := by push_cast; ring
    have hkm1 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrpow_sq :
        ((k - 1 : ℕ) : ℝ) ^ (H * K - 1) * ((k - 1 : ℕ) : ℝ) ^ (H * K - 1) =
          ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) := by
      have hkpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk1
      rw [← Real.rpow_add hkpos]; congr 1; ring
    rw [hnn_eq, mul_assoc (trifbmBoundConst₁ H K * _), hrpow_sq]
  have hsum_k :
      ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n k k ≤
        trifbmBoundConst₁ H K * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2) := by
    calc ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n k k
        ≤ ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n),
            trifbmBoundConst₁ H K * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
              ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) := Finset.sum_le_sum hdiag_k
      _ = trifbmBoundConst₁ H K * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
            ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) := by
          rw [← Finset.mul_sum]
      _ ≤ trifbmBoundConst₁ H K * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
            ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2) := by
          gcongr
          · exact mul_nonneg (trifbmBoundConst₁_pos hH0 hK0 hK1).le (by positivity)
          · exact sum_Icc_pred_le (fun k ↦ (k : ℝ) ^ (2 * H * K - 2))
              fun k ↦ Real.rpow_nonneg k.cast_nonneg _
  have hpow :
      (2 : ℝ) ^ (α * (n : ℝ)) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) =
        (2 : ℝ) ^ ((α - 2 * H * K) * (n : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc (2 : ℝ) ^ (α * (n : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k
      ≤ (2 : ℝ) ^ (α * (n : ℝ)) *
          ((2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) +
            trifbmBoundConst₁ H K * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2)) := by
        gcongr; rw [hsplit, hdiag1]; exact add_le_add le_rfl hsum_k
    _ = ((2 : ℝ) ^ (α * (n : ℝ)) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ)))) *
          ((2 - (2 : ℝ) ^ K) +
            trifbmBoundConst₁ H K *
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2)) := by ring
    _ = _ := by rw [hpow]

/-- Uniform bound on `2^(2 H K n) * ∑ k, φ^{(n)}_{k,k}` when `H * K < 1 / 2`. -/
theorem trifbm_diag_sum_bdd_of_lt_half {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : H * K < 1 / 2) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ,
      (2 : ℝ) ^ (2 * H * K * (n : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k ≤ M := by
  obtain ⟨C, hC0, hC⟩ := sum_Icc_rpow_le_of_lt_neg_one (p := 2 * H * K - 2) (by linarith)
  have h2K_le : (2 : ℝ) ^ K ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hK1.le
  have h2K : 0 ≤ 2 - (2 : ℝ) ^ K := by linarith
  refine ⟨(2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K * C,
    add_nonneg h2K (mul_nonneg (trifbmBoundConst₁_pos hH0 hK0 hK1).le hC0), fun n ↦ ?_⟩
  have h1 := integral_weightedQuadraticVar_trifbm_le hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov
    (2 * H * K) n
  rw [integral_weightedQuadraticVar_one hZ_gp, sub_self, zero_mul, Real.rpow_zero,
    one_mul] at h1
  refine h1.trans ?_
  gcongr
  · exact (trifbmBoundConst₁_pos hH0 hK0 hK1).le
  · exact hC (2 ^ n)

/-- Uniform bound (Eq. (3.10)) on `2^n * ∑ k, φ^{(n)}_{k,k}` when `1 / 2 < H * K`. -/
theorem trifbm_diag_sum_bdd_of_half_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : 1 / 2 < H * K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t) :
    ∀ n : ℕ, (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k ≤
      (2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K / (2 * H * K - 1) := by
  intro n
  have h1 := integral_weightedQuadraticVar_trifbm_le hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov 1 n
  rw [integral_weightedQuadraticVar_one hZ_gp, one_mul] at h1
  have hHK1 : 2 * H * K - 2 ≤ 0 := by nlinarith
  have hsum := sum_Icc_rpow_le_of_neg_one_lt_nonpos (p := 2 * H * K - 2) (by linarith) hHK1 (2 ^ n)
  have hpow1 : ((2 ^ n : ℕ) : ℝ) ^ (2 * H * K - 2 + 1) =
      (2 : ℝ) ^ ((2 * H * K - 1) * (n : ℝ)) := by
    rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) by push_cast; rw [Real.rpow_natCast],
      ← Real.rpow_mul two_pos.le]
    congr 1; ring
  have hL1_nn : 0 ≤ trifbmBoundConst₁ H K := (trifbmBoundConst₁_pos hH0 hK0 hK1).le
  have h2K_le : (2 : ℝ) ^ K ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hK1.le
  have h2K_nn : 0 ≤ 2 - (2 : ℝ) ^ K := by linarith
  have hfac_le : (2 : ℝ) ^ ((1 - 2 * H * K) * (n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Nat.cast_nonneg n))
  have hpow2 :
      (2 : ℝ) ^ ((1 - 2 * H * K) * (n : ℝ)) * (2 : ℝ) ^ ((2 * H * K - 1) * (n : ℝ)) = 1 := by
    rw [← Real.rpow_add two_pos]
    simp [show (1 - 2 * H * K) * (n : ℝ) + (2 * H * K - 1) * n = 0 by ring]
  rw [hpow1, show 2 * H * K - 2 + 1 = 2 * H * K - 1 by ring] at hsum
  calc (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k
      ≤ (2 : ℝ) ^ ((1 - 2 * H * K) * (n : ℝ)) * ((2 - (2 : ℝ) ^ K) +
          trifbmBoundConst₁ H K * ((2 : ℝ) ^ ((2 * H * K - 1) * (n : ℝ)) / (2 * H * K - 1))) :=
        h1.trans (by gcongr)
    _ = (2 : ℝ) ^ ((1 - 2 * H * K) * (n : ℝ)) * (2 - (2 : ℝ) ^ K) +
          trifbmBoundConst₁ H K / (2 * H * K - 1) *
            ((2 : ℝ) ^ ((1 - 2 * H * K) * (n : ℝ)) *
              (2 : ℝ) ^ ((2 * H * K - 1) * (n : ℝ))) := by ring
    _ ≤ 1 * (2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K / (2 * H * K - 1) * 1 := by
        rw [hpow2]; gcongr
    _ = (2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K / (2 * H * K - 1) := by ring

/-- Expectation convergence `E[S_n^α] → 0` for `α < min (2 * H * K) 1`. -/
theorem tendsto_integral_weightedQuadraticVar_trifbm_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {α : ℝ} (hα : α < min (2 * H * K) 1) :
    Tendsto (fun n : ℕ ↦ ∫ ω, weightedQuadraticVar Z 1 α n ω ∂P) atTop (𝓝 0) := by
  have hint_nn (n : ℕ) : 0 ≤ ∫ ω, weightedQuadraticVar Z 1 α n ω ∂P :=
    integral_nonneg (weightedQuadraticVar_nonneg Z 1 α n)
  rcases lt_trichotomy (H * K) (1 / 2) with hHK | hHK | hHK
  · obtain ⟨M, hM0, hM⟩ := trifbm_diag_sum_bdd_of_lt_half hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov
    have hα_sub : α < 2 * H * K := lt_of_lt_of_le hα (min_le_left _ _)
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((α - 2 * H * K) * (n : ℝ)) * M) atTop (𝓝 0) := by
      have hpow : (fun n : ℕ ↦ (2 : ℝ) ^ ((α - 2 * H * K) * (n : ℝ)) * M) =
          fun n : ℕ ↦ ((2 : ℝ) ^ (α - 2 * H * K)) ^ n * M := by
        ext n; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
      rw [hpow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_const M
    refine squeeze_zero hint_nn (fun n ↦ ?_) hlim
    rw [integral_weightedQuadraticVar_one hZ_gp]
    have hpow_eq : (2 : ℝ) ^ (α * (n : ℝ)) =
        (2 : ℝ) ^ ((α - 2 * H * K) * (n : ℝ)) * (2 : ℝ) ^ (2 * H * K * (n : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [hpow_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM n) (by positivity)
  · have hα_sub : α < 1 := lt_of_lt_of_le hα (min_le_right _ _)
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
        ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K) * (2 : ℝ) ^ ((α - 1) * (n : ℝ)))
        atTop (𝓝 0) := by
      have hs := (summable_mul_rpow_two_neg (by linarith : 0 < 1 - α)).tendsto_atTop_zero
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (2 : ℝ) ^ ((α - 1) * (n : ℝ)) *
          ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K)) atTop (𝓝 0) := by
        have hle : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ ((α - 1) * (n : ℝ)) := fun n ↦ by
          positivity
        have hbd : ∀ n : ℕ, ((n : ℝ) + 1) * (2 : ℝ) ^ ((α - 1) * (n : ℝ)) ≤
            ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(1 - α) * (n : ℝ)) := fun n ↦ by
          rw [show -(1 - α) = α - 1 by ring]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have hp : 0 ≤ (2 : ℝ) ^ ((α - 1) * (n : ℝ)) := by positivity
          calc ((n : ℝ) + 1) * (2 : ℝ) ^ ((α - 1) * (n : ℝ))
              = 1 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((α - 1) * (n : ℝ)) := by ring
            _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * (2 : ℝ) ^ ((α - 1) * (n : ℝ)) := by gcongr
            _ = ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((α - 1) * (n : ℝ)) := by ring
        simpa using (squeeze_zero hle hbd hs).mul_const ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K)
      exact h0.congr fun n ↦ by ring
    refine squeeze_zero hint_nn (fun n ↦ ?_) hlim
    have h1 := integral_weightedQuadraticVar_trifbm_le hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov α n
    rw [show 2 * H * K = 1 by linarith, show (1 : ℝ) - 2 = -1 by ring] at h1
    have hL1 := (trifbmBoundConst₁_pos hH0 hK0 hK1).le
    have h2K_le : (2 : ℝ) ^ K ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hK1.le
    have h2K : 0 ≤ 2 - (2 : ℝ) ^ K := by linarith
    have hharm := sum_Icc_rpow_neg_one_le n
    have hpos_pow : (0 : ℝ) ≤ (2 : ℝ) ^ ((α - 1) * (n : ℝ)) := by positivity
    have h1' : ∫ ω, weightedQuadraticVar Z 1 α n ω ∂P ≤
        (2 : ℝ) ^ ((α - 1) * (n : ℝ)) *
          ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K * ((n : ℝ) + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hharm hL1)) hpos_pow)
    refine h1'.trans ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (2 : ℝ) ^ ((α - 1) * (n : ℝ)) *
            ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K * ((n : ℝ) + 1))
        ≤ (2 : ℝ) ^ ((α - 1) * (n : ℝ)) *
            ((2 - (2 : ℝ) ^ K) * ((n : ℝ) + 1) + trifbmBoundConst₁ H K * ((n : ℝ) + 1)) := by
          gcongr; exact le_mul_of_one_le_right h2K hn1
      _ = ((n : ℝ) + 1) * ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K) *
            (2 : ℝ) ^ ((α - 1) * (n : ℝ)) := by ring
  · have hα_sub : α < 1 := lt_of_lt_of_le hα (min_le_right _ _)
    let M : ℝ := (2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K / (2 * H * K - 1)
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((α - 1) * (n : ℝ)) * M) atTop (𝓝 0) := by
      have hpow : (fun n : ℕ ↦ (2 : ℝ) ^ ((α - 1) * (n : ℝ)) * M) =
          fun n : ℕ ↦ ((2 : ℝ) ^ (α - 1)) ^ n * M := by
        ext n; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
      rw [hpow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_const M
    refine squeeze_zero hint_nn (fun n ↦ ?_) hlim
    rw [integral_weightedQuadraticVar_one hZ_gp]
    have hpow_eq : (2 : ℝ) ^ (α * (n : ℝ)) =
        (2 : ℝ) ^ ((α - 1) * (n : ℝ)) * (2 : ℝ) ^ (n : ℝ) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [hpow_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (trifbm_diag_sum_bdd_of_half_lt hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov n)
      (by positivity)

/-- Fast `L^2` variance summability `∑ n, Var[S_n^α] < ∞` (Eqs. (3.11) and (3.12))
for `α < min (2 * H * K) 1`. -/
theorem summable_variance_weightedQuadraticVar_trifbm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {α : ℝ} (hα : α < min (2 * H * K) 1) :
    Summable (fun n : ℕ ↦ Var[weightedQuadraticVar Z 1 α n; P]) := by
  have hmem : ∀ t, MemLp (Z t) 2 P := fun t ↦ (hZ_gp.hasGaussianLaw_eval t).memLp_two
  have hvar_split (n : ℕ) :
      Var[weightedQuadraticVar Z 1 α n; P] ≤
        2 * (2 : ℝ) ^ (2 * α * (n : ℝ)) *
          (∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
              ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 +
            2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n 1 1 * incrCov Z P n n k k) := by
    rw [variance_weightedQuadraticVar_one hZ_gp hZ_mean]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ n) = insert 1 (Finset.Icc 2 (2 ^ n)) := by
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnotin : (1 : ℕ) ∉ Finset.Icc (2 : ℕ) (2 ^ n) := by simp
    have hrow1 :
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n 1 k ^ 2 ≤
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n 1 1 * incrCov Z P n n k k :=
      Finset.sum_le_sum fun k _ ↦ incrCov_sq_le hmem n n 1 k
    have hcol1 :
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j 1 ^ 2 ≤
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n 1 1 * incrCov Z P n n k k := by
      calc ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j 1 ^ 2
          ≤ ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
              incrCov Z P n n j j * incrCov Z P n n 1 1 :=
            Finset.sum_le_sum fun j _ ↦ incrCov_sq_le hmem n n j 1
        _ ≤ ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ n),
              incrCov Z P n n 1 1 * incrCov Z P n n j j := by
            simp_rw [mul_comm (incrCov Z P n n _ _) (incrCov Z P n n 1 1)]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_left (by norm_num))
              fun j _ _ ↦ mul_nonneg (incrCov_self_nonneg Z P n 1) (incrCov_self_nonneg Z P n j)
    have houter :
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 =
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n 1 k ^ 2 +
            ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 := by
      have hins := Finset.sum_insert
        (f := fun j ↦ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2) hnotin
      exact (congrArg (fun s ↦ ∑ j ∈ s, ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
        incrCov Z P n n j k ^ 2) hsplit).trans hins
    have hinner_split :
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 =
          ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j 1 ^ 2 +
            ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
              ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 := by
      simp_rw [hsplit, Finset.sum_insert hnotin, Finset.sum_add_distrib]
    rw [houter, hinner_split]
    linarith
  have hL1 : 0 ≤ trifbmBoundConst₁ H K := (trifbmBoundConst₁_pos hH0 hK0 hK1).le
  have hint_le (n : ℕ) :
      ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
        ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 ≤
        trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) *
          (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2)) ^ 2 := by
    have hterm (j k : ℕ) (hj : j ∈ Finset.Icc (2 : ℕ) (2 ^ n))
        (hk : k ∈ Finset.Icc (2 : ℕ) (2 ^ n)) :
        incrCov Z P n n j k ^ 2 ≤
          trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) *
            (((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) * ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2)) := by
      have hj1 : 1 < j := (Finset.mem_Icc.mp hj).1
      have hk1 : 1 < k := (Finset.mem_Icc.mp hk).1
      have hb := lemma_upper_bound_1a hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov (m := n) (n := n) hj1 hk1
      have hsq := pow_le_pow_left₀ hb.1 hb.2 2
      have hpow2 :
          ((2 : ℝ) ^ (-((n + n : ℕ) : ℝ) * (H * K))) ^ 2 =
            (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
        congr 1; push_cast; ring
      have hj_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj1
      have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk1
      have hj_sq : (((j - 1 : ℕ) : ℝ) ^ (H * K - 1)) ^ 2 =
          ((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) := by
        rw [← Real.rpow_natCast (((j - 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hj_pos.le]
        congr 1; norm_num; ring
      have hk_sq : (((k - 1 : ℕ) : ℝ) ^ (H * K - 1)) ^ 2 =
          ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) := by
        rw [← Real.rpow_natCast (((k - 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
        congr 1; norm_num; ring
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, hpow2, hj_sq, hk_sq]
      ring
    have hsum1 :
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
          ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 ≤
          trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) *
            ((∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n), ((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 2)) *
              (∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2))) := by
      calc ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
            ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2
          ≤ ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
              ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n),
                (trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) *
                  (((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) *
                    ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2))) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hterm j k hj hk
        _ = trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) *
              ((∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n), ((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 2)) *
                (∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), ((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 2))) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine hsum1.trans ?_
    have hpred := sum_Icc_pred_le (N := 2 ^ n) (fun k ↦ (k : ℝ) ^ (2 * H * K - 2))
      fun k ↦ Real.rpow_nonneg k.cast_nonneg _
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n), ((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 2) :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul hpred hpred hnn
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
        (sq _).symm)
      (by positivity)
  have hdiag1 (n : ℕ) :
      incrCov Z P n n 1 1 = (2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
    rw [incrCov_trifbm_one_one hH0 hK0 hZ_gp hZ_mean hZ_cov n n, trifbmCov_self hH0.ne' hK0.ne']
    have hcast : ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
      push_cast; rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    rw [hcast, ← Real.rpow_mul two_pos.le]; congr 2; ring
  have h2K_le : (2 : ℝ) ^ K ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hK1.le
  have h2K : 0 ≤ 2 - (2 : ℝ) ^ K := by linarith
  have hvar_nn (n : ℕ) : 0 ≤ Var[weightedQuadraticVar Z 1 α n; P] := variance_nonneg _ _
  rcases lt_trichotomy (H * K) (1 / 2) with hHK | hHK | hHK
  · obtain ⟨C, hC0, hC⟩ := sum_Icc_rpow_le_of_lt_neg_one (p := 2 * H * K - 2) (by linarith)
    obtain ⟨M, hM0, hM⟩ := trifbm_diag_sum_bdd_of_lt_half hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov
    let B : ℝ := 2 * (trifbmBoundConst₁ H K ^ 2 * C ^ 2 + 2 * (2 - (2 : ℝ) ^ K) * M)
    have hα_sub : α < 2 * H * K := lt_of_lt_of_le hα (min_le_left _ _)
    have hs : Summable (fun n : ℕ ↦ B * (2 : ℝ) ^ (-(4 * H * K - 2 * α) * (n : ℝ))) := by
      have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (-(4 * H * K - 2 * α))) ^ n) :=
        summable_geometric_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
      exact (hgeom.mul_left B).congr fun n ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
    refine Summable.of_nonneg_of_le hvar_nn (fun n ↦ ?_) hs
    have hi : ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
        ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 ≤
        trifbmBoundConst₁ H K ^ 2 * C ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) := by
      refine (hint_le n).trans ?_
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2) :=
        Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg k.cast_nonneg _
      have hsq : (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2)) ^ 2 ≤ C ^ 2 :=
        pow_le_pow_left₀ hsum_nn (hC (2 ^ n)) 2
      calc trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) *
              (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2)) ^ 2
          ≤ trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) * C ^ 2 := by gcongr
        _ = trifbmBoundConst₁ H K ^ 2 * C ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) := by ring
    have hb : 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n 1 1 * incrCov Z P n n k k ≤
        2 * (2 - (2 : ℝ) ^ K) * M * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) := by
      rw [← Finset.mul_sum, hdiag1]
      have hpow : (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k ≤
          M * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) := by
        have h1 := hM n
        calc (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k
            = (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) * ((2 : ℝ) ^ (2 * H * K * (n : ℝ)) *
                ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k) := by
              rw [← mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
          _ ≤ (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) * M := by gcongr
          _ = M * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) := by ring
      calc 2 * ((2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k)
          = 2 * (2 - (2 : ℝ) ^ K) * ((2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k) := by ring
        _ ≤ 2 * (2 - (2 : ℝ) ^ K) * (M * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ)))) := by gcongr
        _ = _ := by ring
    have hpow2 : (2 : ℝ) ^ (2 * α * (n : ℝ)) * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) =
        (2 : ℝ) ^ (-(4 * H * K - 2 * α) * (n : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc Var[weightedQuadraticVar Z 1 α n; P]
        ≤ 2 * (2 : ℝ) ^ (2 * α * (n : ℝ)) *
            (trifbmBoundConst₁ H K ^ 2 * C ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) +
              2 * (2 - (2 : ℝ) ^ K) * M * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ)))) :=
          (hvar_split n).trans (mul_le_mul_of_nonneg_left (add_le_add hi hb) (by positivity))
      _ = B * ((2 : ℝ) ^ (2 * α * (n : ℝ)) * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ)))) := by
          dsimp only [B]; ring
      _ = B * (2 : ℝ) ^ (-(4 * H * K - 2 * α) * (n : ℝ)) := by rw [hpow2]
  · have hα_sub : α < 1 := lt_of_lt_of_le hα (min_le_right _ _)
    let C₁ : ℝ := trifbmBoundConst₁ H K ^ 2 + 2 * (2 - (2 : ℝ) ^ K) * ((2 - (2 : ℝ) ^ K) +
      trifbmBoundConst₁ H K)
    have hC₁ : 0 ≤ C₁ := by positivity
    have hs : Summable (fun n : ℕ ↦ 2 * C₁ * ((n : ℝ) + 1) ^ 2 *
        (2 : ℝ) ^ (-(2 - 2 * α) * (n : ℝ))) := by
      have hs0 := (summable_mul_rpow_two_neg (by linarith : 0 < 2 - 2 * α)).mul_left (2 * C₁)
      exact hs0.congr fun n ↦ by ring
    refine Summable.of_nonneg_of_le hvar_nn (fun n ↦ ?_) hs
    have hEq_hk : 2 * H * K = 1 := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hi : ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
        ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 ≤
        trifbmBoundConst₁ H K ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
      have h1 := hint_le n
      rw [hEq_hk, show (1 : ℝ) - 2 = -1 by ring,
        show -(4 * H * K * (n : ℝ)) = -(2 * (2 * H * K) * (n : ℝ)) by ring, hEq_hk,
        show (2 : ℝ) * 1 * (n : ℝ) = 2 * (n : ℝ) by ring] at h1
      have hsq : (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (-1 : ℝ)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg k.cast_nonneg _)
          (sum_Icc_rpow_neg_one_le n) 2
      calc ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
            ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2
          ≤ trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(2 * (n : ℝ))) * ((n : ℝ) + 1) ^ 2 :=
            h1.trans (by gcongr)
        _ = trifbmBoundConst₁ H K ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by ring
    have hb : 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n 1 1 * incrCov Z P n n k k ≤
        2 * (2 - (2 : ℝ) ^ K) * ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K) *
          ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
      rw [← Finset.mul_sum, hdiag1]
      have hsum_k : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k ≤
          (2 : ℝ) ^ (-(n : ℝ)) * ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K * ((n : ℝ) + 1)) := by
        have h1 := integral_weightedQuadraticVar_trifbm_le hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov 0 n
        rw [integral_weightedQuadraticVar_one hZ_gp, zero_mul, Real.rpow_zero,
          one_mul, show (0 : ℝ) - 2 * H * K = -1 by linarith,
          show 2 * H * K - 2 = -1 by linarith, neg_one_mul] at h1
        have hharm := sum_Icc_rpow_neg_one_le n
        refine h1.trans ?_
        gcongr
      have hsum_le : (2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K * ((n : ℝ) + 1) ≤
          ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K) * ((n : ℝ) + 1) := by
        nlinarith [h2K, hn1]
      have hn1_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [hn1]
      have hpow : (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) * (2 : ℝ) ^ (-(n : ℝ)) =
          (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
        rw [← Real.rpow_add two_pos,
          show -(2 * H * K * (n : ℝ)) + -(n : ℝ) = -((2 * H * K) * (n : ℝ)) - (n : ℝ) by ring,
          hEq_hk]
        congr 1; ring
      calc 2 * ((2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k)
          ≤ 2 * ((2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
              ((2 : ℝ) ^ (-(n : ℝ)) * (((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K) *
                ((n : ℝ) + 1)))) := by gcongr; exact hsum_k.trans (by gcongr)
        _ = 2 * (2 - (2 : ℝ) ^ K) * ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K) *
              ((n : ℝ) + 1) * ((2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
        _ ≤ 2 * (2 - (2 : ℝ) ^ K) * ((2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K) *
              ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by rw [hpow]; gcongr
    have hpow2 : (2 : ℝ) ^ (2 * α * (n : ℝ)) * (2 : ℝ) ^ (-(2 * (n : ℝ))) =
        (2 : ℝ) ^ (-(2 - 2 * α) * (n : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc Var[weightedQuadraticVar Z 1 α n; P]
        ≤ 2 * (2 : ℝ) ^ (2 * α * (n : ℝ)) *
            (C₁ * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(2 * (n : ℝ)))) :=
          (hvar_split n).trans (mul_le_mul_of_nonneg_left ((add_le_add hi hb).trans_eq (by
            dsimp only [C₁]; ring)) (by positivity))
      _ = 2 * C₁ * ((n : ℝ) + 1) ^ 2 *
            ((2 : ℝ) ^ (2 * α * (n : ℝ)) * (2 : ℝ) ^ (-(2 * (n : ℝ)))) := by ring
      _ = _ := by rw [hpow2]
  · have hα_sub : α < 1 := lt_of_lt_of_le hα (min_le_right _ _)
    let M : ℝ := (2 - (2 : ℝ) ^ K) + trifbmBoundConst₁ H K / (2 * H * K - 1)
    let C₂ : ℝ := 2 * (trifbmBoundConst₁ H K ^ 2 / (2 * H * K - 1) ^ 2 + 2 * (2 - (2 : ℝ) ^ K) * M)
    have hM_nn : 0 ≤ M := add_nonneg h2K (div_nonneg hL1 (by linarith))
    have hs : Summable (fun n : ℕ ↦ C₂ * (2 : ℝ) ^ (-(2 - 2 * α) * (n : ℝ))) := by
      have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (-(2 - 2 * α))) ^ n) :=
        summable_geometric_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
      exact (hgeom.mul_left C₂).congr fun n ↦ by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
    refine Summable.of_nonneg_of_le hvar_nn (fun n ↦ ?_) hs
    have hHK1 : 2 * H * K - 2 ≤ 0 := by nlinarith
    have hsum_k :=
      sum_Icc_rpow_le_of_neg_one_lt_nonpos (p := 2 * H * K - 2) (by linarith) hHK1 (2 ^ n)
    have hpow_sum : ((2 ^ n : ℕ) : ℝ) ^ (2 * H * K - 2 + 1) / (2 * H * K - 2 + 1) =
        (2 : ℝ) ^ ((2 * H * K - 1) * (n : ℝ)) / (2 * H * K - 1) := by
      rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) by push_cast; rw [Real.rpow_natCast],
        ← Real.rpow_mul two_pos.le,
        show (n : ℝ) * (2 * H * K - 2 + 1) = (2 * H * K - 1) * (n : ℝ) by ring,
        show 2 * H * K - 2 + 1 = 2 * H * K - 1 by ring]
    rw [hpow_sum] at hsum_k
    have hsum_sq : (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (k : ℝ) ^ (2 * H * K - 2)) ^ 2 ≤
        (2 : ℝ) ^ ((4 * H * K - 2) * (n : ℝ)) / (2 * H * K - 1) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg k.cast_nonneg _)
        hsum_k 2
      refine hsq.trans_eq ?_
      rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
      congr 2; norm_num; ring
    have hi : ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
        ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 ≤
        trifbmBoundConst₁ H K ^ 2 / (2 * H * K - 1) ^ 2 * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
      have hpow : (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) * (2 : ℝ) ^ ((4 * H * K - 2) * (n : ℝ)) =
          (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      calc ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ n),
            ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2
          ≤ trifbmBoundConst₁ H K ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) *
              ((2 : ℝ) ^ ((4 * H * K - 2) * (n : ℝ)) / (2 * H * K - 1) ^ 2) :=
            (hint_le n).trans (by gcongr)
        _ = trifbmBoundConst₁ H K ^ 2 / (2 * H * K - 1) ^ 2 *
              ((2 : ℝ) ^ (-(4 * H * K * (n : ℝ))) * (2 : ℝ) ^ ((4 * H * K - 2) * (n : ℝ))) := by
            ring
        _ = _ := by rw [hpow]
    have hb : 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n 1 1 * incrCov Z P n n k k ≤
        2 * (2 - (2 : ℝ) ^ K) * M * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
      rw [← Finset.mul_sum, hdiag1]
      have hdiag := trifbm_diag_sum_bdd_of_half_lt hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov n
      have hpow_neg : (2 : ℝ) ^ (-((2 * H * K - 1) * (n : ℝ))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (neg_nonpos.mpr (mul_nonneg (by linarith) (Nat.cast_nonneg n)))
      have hpow : (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) * (2 : ℝ) ^ (-(n : ℝ)) =
          (2 : ℝ) ^ (-((2 * H * K - 1) * (n : ℝ))) * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
      have hcancel :
          ((2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) * (2 : ℝ) ^ (-(n : ℝ))) * (2 : ℝ) ^ (n : ℝ) =
            (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
        rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      calc 2 * ((2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) *
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k)
          = 2 * (2 - (2 : ℝ) ^ K) *
              (((2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) * (2 : ℝ) ^ (-(n : ℝ))) *
                (2 : ℝ) ^ (n : ℝ)) *
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k := by
            rw [hcancel]; ring
        _ = 2 * (2 - (2 : ℝ) ^ K) * ((2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) * (2 : ℝ) ^ (-(n : ℝ))) *
              ((2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n k k) := by
            ring
        _ ≤ 2 * (2 - (2 : ℝ) ^ K) * ((2 : ℝ) ^ (-((2 * H * K - 1) * (n : ℝ))) *
              (2 : ℝ) ^ (-(2 * (n : ℝ)))) * M := by rw [hpow]; gcongr
        _ ≤ 2 * (2 - (2 : ℝ) ^ K) * (1 * (2 : ℝ) ^ (-(2 * (n : ℝ)))) * M := by gcongr
        _ = 2 * (2 - (2 : ℝ) ^ K) * M * (2 : ℝ) ^ (-(2 * (n : ℝ))) := by ring
    have hpow2 : (2 : ℝ) ^ (2 * α * (n : ℝ)) * (2 : ℝ) ^ (-(2 * (n : ℝ))) =
        (2 : ℝ) ^ (-(2 - 2 * α) * (n : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc Var[weightedQuadraticVar Z 1 α n; P]
        ≤ 2 * (2 : ℝ) ^ (2 * α * (n : ℝ)) *
            (trifbmBoundConst₁ H K ^ 2 / (2 * H * K - 1) ^ 2 * (2 : ℝ) ^ (-(2 * (n : ℝ))) +
              2 * (2 - (2 : ℝ) ^ K) * M * (2 : ℝ) ^ (-(2 * (n : ℝ)))) :=
          (hvar_split n).trans (mul_le_mul_of_nonneg_left (add_le_add hi hb) (by positivity))
      _ = C₂ * ((2 : ℝ) ^ (2 * α * (n : ℝ)) * (2 : ℝ) ^ (-(2 * (n : ℝ)))) := by
          dsimp only [C₂]; ring
      _ = C₂ * (2 : ℝ) ^ (-(2 - 2 * α) * (n : ℝ)) := by rw [hpow2]

end TrifbmMomentAndVariance

end

end

end Papers.arxiv_2105_02385
