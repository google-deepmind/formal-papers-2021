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

public import Papers.arxiv_2112_10319.AsymptoticLemmas
public import Papers.arxiv_2112_10319.InputNoiseCoupling
public import Papers.arxiv_2112_10319.SampleAutocovariance

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sample Autocovariance Sharpness Witness and Non-Degenerate FIR Witnesses

This module establishes two foundational witness results for `arXiv:2112.10319v2` under standard
Lean axioms:

1. **Unaveraged sample autocovariance sharpness counterexample**
   (`exists_unaveraged_sampleAutocovariance_not_tendsto`): exhibits an i.i.d. Rademacher
   white-noise process satisfying every hypothesis of Lemma B.18 for which the expected scaled
   sample autocovariance product converges to the deterministic Bartlett limit `L = 1`, whereas
   the unaveraged random product `N (γ̂(1) - γ(1))^2` fails to converge in probability (and hence
   fails to converge almost surely) to `L`.
2. **Non-degenerate intended-domain FIR witnesses**
   (`exists_rademacher_geometric_fir_witness`, `exists_gaussian_geometric_fir_witness`): for
   every model order `n : ℕ`, jointly instantiates all five standing FIR assumptions
   (`IsFIRInputProcess`, `IsFIRNoiseProcess`, `IsIndependentFIRInputNoise`,
   `HasBoundedEighthMoments`, `HasBoundedSixteenthMoments`) on the infinite-support causal
   geometric filter `h(k) = (1 / 2)^k`, whose Toeplitz input covariance matrix `Σ` has
   off-diagonal entry `R_u(1) = 2 / 3 ≠ 0` whenever `n ≥ 2`.

## Main declarations

- `FIRLeastSquares.exists_unaveraged_sampleAutocovariance_not_tendsto`:
  counterexample showing that the unaveraged random product in the Bartlett sample
  autocovariance asymptotic formula fails to converge in probability or almost surely to the
  deterministic limit.
- `FIRLeastSquares.inputAutocovariance_geometric_zero`,
  `FIRLeastSquares.inputAutocovariance_geometric_one`,
  `FIRLeastSquares.inputCovMatrix_geometric_zero_one_ne_zero`:
  exact lag-`0` (`4 / 3`) and lag-`1` (`2 / 3`) autocovariances and non-diagonal Toeplitz
  witness for the geometric filter `h(k) = (1 / 2)^k`.
- `FIRLeastSquares.exists_rademacher_geometric_fir_witness`,
  `FIRLeastSquares.exists_gaussian_geometric_fir_witness`:
  joint Rademacher and Gaussian product-space witnesses for all five standing FIR assumptions
  across all orders `n : ℕ`.

## Source correspondence

- Appendix B, Lemma B.18
  (`\label{lemma:properties of covariance function of filtered white noise}`, lines 1647–1671):
  `exists_unaveraged_sampleAutocovariance_not_tendsto`.
- Section II, Assumptions 1–5:
  `inputAutocovariance_geometric_zero`, `inputAutocovariance_geometric_one`,
  `inputCovMatrix_geometric_zero_one_ne_zero`, `exists_rademacher_geometric_fir_witness`,
  `exists_gaussian_geometric_fir_witness`.

## Formalization Notes

1. **Appendix B, Lemma B.18
   (`\label{lemma:properties of covariance function of filtered white noise}`, line 1668)**:
   Equation (1668) omits the expectation operator $\mathbb{E}[\cdot]$ on the left-hand side of
   $\lim_{N \to \infty} N [\widehat{\gamma}(\tau) - \gamma(\tau)]
   [\widehat{\gamma}(\tau') - \gamma(\tau')]$. Theorem
   `exists_unaveraged_sampleAutocovariance_not_tendsto` proves that under all standing
   assumptions of Lemma B.18, the unaveraged random product fails to converge in probability
   (or almost surely) to the right-hand side.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Sharpness Counterexample for Unaveraged Sample Autocovariance Products -/

section BartlettSharpness

private def coinSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma measurable_coinSign : Measurable coinSign :=
  Measurable.of_discrete

private lemma abs_coinSign (b : Bool) : |coinSign b| = 1 := by
  cases b <;> norm_num [coinSign]

private lemma sq_coinSign (b : Bool) : (coinSign b) ^ 2 = 1 := by
  cases b <;> norm_num [coinSign]

private lemma integral_coinSign_fairCoin :
    ∫ b : Bool, coinSign b ∂fairCoinMeasure = 0 := by
  rw [integral_fairCoinMeasure]
  norm_num [coinSign]

private lemma map_coinSign_fairCoin :
    fairCoinMeasure.map coinSign = TauCeti.Probability.rademacherMeasure := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_coinSign hs, fairCoinMeasure_def,
    bernoulliMeasure_apply _ (hs.preimage measurable_coinSign),
    TauCeti.Probability.rademacherMeasure_eq]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hs, Set.indicator_apply, Set.mem_preimage, coinSign]
  have hhalf : ∀ (x : ℝ) (hp : x ∈ unitInterval), x = 2⁻¹ →
      ((unitInterval.toNNReal ⟨x, hp⟩ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := fun x hp hx ↦ by
    have hnn : unitInterval.toNNReal ⟨x, hp⟩ = (2⁻¹ : ℝ≥0) := by ext; simpa using hx
    rw [hnn]
    simp
  have h1_half : ∀ hp : (2⁻¹ : ℝ) ∈ unitInterval,
      ((unitInterval.toNNReal ⟨2⁻¹, hp⟩ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ :=
    fun hp ↦ hhalf _ hp rfl
  have h2_half : ∀ hp : 1 - (2⁻¹ : ℝ) ∈ unitInterval,
      ((unitInterval.toNNReal ⟨1 - 2⁻¹, hp⟩ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ :=
    fun hp ↦ hhalf _ hp (by norm_num)
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s
  · simp [h1, hm1, ENNReal.inv_two_add_inv_two]
  · simp [h1, hm1, h1_half]
  · simp [h1, hm1, unitInterval.symm, h2_half]
  · simp [h1, hm1]

private lemma integrable_of_measurable_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ ω : Ω, |f ω| ≤ B) :
    Integrable f P :=
  (MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB ω)).integrable le_rfl

private def coinLagSum (N : ℕ) (ω : ℤ → Bool) : ℝ :=
  ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), coinSign (ω t) * coinSign (ω (t + 1))

private lemma coinLagSum_zero (ω : ℤ → Bool) : coinLagSum 0 ω = 0 := by
  simp [coinLagSum]

private lemma coinLagSum_succ (N : ℕ) (ω : ℤ → Bool) :
    coinLagSum (N + 1) ω =
      coinLagSum N ω + coinSign (ω ((N : ℤ) + 1)) * coinSign (ω ((N : ℤ) + 2)) := by
  have hIcc : Finset.Icc (1 : ℤ) (((N + 1 : ℕ) : ℤ)) =
      insert ((N : ℤ) + 1) (Finset.Icc (1 : ℤ) (N : ℤ)) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
    omega
  have hnotin : ((N : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) (N : ℤ) := by simp
  rw [coinLagSum, hIcc, Finset.sum_insert hnotin, coinLagSum]
  ring_nf

private lemma abs_coinLagSum_le (N : ℕ) (ω : ℤ → Bool) :
    |coinLagSum N ω| ≤ (N : ℝ) := by
  calc
    |coinLagSum N ω|
        ≤ ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), |coinSign (ω t) * coinSign (ω (t + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _t ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [abs_mul, abs_coinSign, abs_coinSign, mul_one]
    _ = (N : ℝ) := by simp

private lemma measurable_coinLagSum (N : ℕ) : Measurable (coinLagSum N) :=
  Finset.measurable_sum _ fun t _ ↦
    (measurable_coinSign.comp (measurable_pi_apply t)).mul
      (measurable_coinSign.comp (measurable_pi_apply (t + 1)))

private lemma measurable_blockSigma_coinLagSum (N : ℕ) :
    Measurable[TauCeti.Probability.blockSigma
      (fun (t : ℤ) (ω : ℤ → Bool) ↦ coinSign (ω t)) {t : ℤ | t ≤ (N : ℤ) + 1}]
      (coinLagSum N) := by
  let _ : MeasurableSpace (ℤ → Bool) :=
    TauCeti.Probability.blockSigma
      (fun (t : ℤ) (ω : ℤ → Bool) ↦ coinSign (ω t)) {t : ℤ | t ≤ (N : ℤ) + 1}
  refine Finset.measurable_sum _ fun t ht ↦ ?_
  have ht_mem := Finset.mem_Icc.mp ht
  have ht1 : t ∈ {s : ℤ | s ≤ (N : ℤ) + 1} := by simp; omega
  have ht2 : t + 1 ∈ {s : ℤ | s ≤ (N : ℤ) + 1} := by simp; omega
  exact (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (s : ℤ) (ω : ℤ → Bool) ↦ coinSign (ω s)) ht1).mul
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (s : ℤ) (ω : ℤ → Bool) ↦ coinSign (ω s)) ht2)

private lemma integral_prefix_mul_coinSign_succ_eq_zero (m : ℤ) {F : (ℤ → Bool) → ℝ}
    (hF_block : Measurable[TauCeti.Probability.blockSigma
      (fun (t : ℤ) (ω : ℤ → Bool) ↦ coinSign (ω t)) {t : ℤ | t ≤ m}] F)
    (hF_meas : Measurable F) :
    ∫ ω, F ω * coinSign (ω (m + 1)) ∂Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure) = 0 := by
  let P₀ : Measure (ℤ → Bool) := Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure)
  let w : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ coinSign (ω t)
  have hw_meas : ∀ t : ℤ, Measurable (w t) := fun t ↦
    measurable_coinSign.comp (measurable_pi_apply t)
  have hw_ind : iIndepFun w P₀ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ fairCoinMeasure)).comp (fun _ ↦ coinSign) (fun _ ↦ measurable_coinSign)
  have hdisj : Disjoint {t : ℤ | t ≤ m} ({m + 1} : Set ℤ) := by
    rw [Set.disjoint_singleton_right]
    simp
  have hw_next : Measurable[TauCeti.Probability.blockSigma w ({m + 1} : Set ℤ)] (w (m + 1)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := w) (S := {m + 1}) rfl
  have hind : IndepFun F (w (m + 1)) P₀ :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      (hw_ind.precomp Subtype.val_injective) (fun t _ ↦ hw_meas t) hdisj hF_block hw_next
  have hid : IdentDistrib (w (m + 1)) coinSign P₀ fairCoinMeasure := by
    refine ⟨(hw_meas (m + 1)).aemeasurable, measurable_coinSign.aemeasurable, ?_⟩
    change P₀.map (coinSign ∘ fun ω : ℤ → Bool ↦ ω (m + 1)) = fairCoinMeasure.map coinSign
    rw [← Measure.map_map measurable_coinSign (measurable_pi_apply (m + 1)),
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) (m + 1)]
  rw [hind.integral_fun_mul_eq_mul_integral hF_meas.aestronglyMeasurable
    (hw_meas (m + 1)).aestronglyMeasurable, hid.integral_eq, integral_coinSign_fairCoin, mul_zero]

private lemma integral_coinLagSum_sq_and_fourth (N : ℕ) :
    let P₀ : Measure (ℤ → Bool) := Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure)
    (∫ ω, (coinLagSum N ω) ^ 2 ∂P₀ = (N : ℝ)) ∧
      (∫ ω, (coinLagSum N ω) ^ 4 ∂P₀ = 3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) := by
  let P₀ : Measure (ℤ → Bool) := Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure)
  change (∫ ω, (coinLagSum N ω) ^ 2 ∂P₀ = (N : ℝ)) ∧
    (∫ ω, (coinLagSum N ω) ^ 4 ∂P₀ = 3 * (N : ℝ) ^ 2 - 2 * (N : ℝ))
  induction N with
  | zero =>
    simp [coinLagSum_zero]
  | succ N ih =>
    let w : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ coinSign (ω t)
    have hw_meas : ∀ t : ℤ, Measurable (w t) := fun t ↦
      measurable_coinSign.comp (measurable_pi_apply t)
    have hS_meas : Measurable (coinLagSum N) := measurable_coinLagSum N
    have hS_blk : Measurable[TauCeti.Probability.blockSigma w {t : ℤ | t ≤ (N : ℤ) + 1}]
        (coinLagSum N) := measurable_blockSigma_coinLagSum N
    have hw1_blk : Measurable[TauCeti.Probability.blockSigma w {t : ℤ | t ≤ (N : ℤ) + 1}]
        (w ((N : ℤ) + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := w)
        (S := {t : ℤ | t ≤ (N : ℤ) + 1}) (by simp)
    have hint_sq : Integrable (fun ω ↦ (coinLagSum N ω) ^ 2) P₀ :=
      integrable_of_measurable_abs_le (hS_meas.pow_const 2) fun ω ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coinLagSum_le N ω) 2
    have hint_fourth : Integrable (fun ω ↦ (coinLagSum N ω) ^ 4) P₀ :=
      integrable_of_measurable_abs_le (hS_meas.pow_const 4) fun ω ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coinLagSum_le N ω) 4
    let F₂ : (ℤ → Bool) → ℝ := fun ω ↦ 2 * coinLagSum N ω * w ((N : ℤ) + 1) ω
    have hF₂_meas : Measurable F₂ := ((measurable_const.mul hS_meas).mul (hw_meas ((N : ℤ) + 1)))
    have hF₂_blk : Measurable[TauCeti.Probability.blockSigma w {t : ℤ | t ≤ (N : ℤ) + 1}] F₂ := by
      let _ : MeasurableSpace (ℤ → Bool) :=
        TauCeti.Probability.blockSigma w {t : ℤ | t ≤ (N : ℤ) + 1}
      exact (measurable_const.mul hS_blk).mul hw1_blk
    have hint_cross₂ : Integrable (fun ω ↦ F₂ ω * w ((N : ℤ) + 2) ω) P₀ :=
      integrable_of_measurable_abs_le (hF₂_meas.mul (hw_meas ((N : ℤ) + 2)))
        (B := 2 * (N : ℝ)) fun ω ↦ by
          dsimp only [F₂, w]
          rw [abs_mul, abs_mul, abs_mul, abs_coinSign, abs_coinSign, mul_one, mul_one,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left (abs_coinLagSum_le N ω) (by norm_num)
    have hsq_step : ∫ ω, (coinLagSum (N + 1) ω) ^ 2 ∂P₀ = ((N + 1 : ℕ) : ℝ) := by
      have hpt : ∀ ω : ℤ → Bool,
          (coinLagSum (N + 1) ω) ^ 2 =
            ((coinLagSum N ω) ^ 2 + 1) + F₂ ω * w ((N : ℤ) + 2) ω := fun ω ↦ by
        rw [coinLagSum_succ]
        dsimp only [F₂, w]
        have halg : (coinLagSum N ω +
              coinSign (ω ((N : ℤ) + 1)) * coinSign (ω ((N : ℤ) + 2))) ^ 2 =
            (coinLagSum N ω) ^ 2 +
              (coinSign (ω ((N : ℤ) + 1))) ^ 2 * (coinSign (ω ((N : ℤ) + 2))) ^ 2 +
              (2 * coinLagSum N ω * coinSign (ω ((N : ℤ) + 1))) *
                coinSign (ω ((N : ℤ) + 2)) := by ring
        rw [halg, sq_coinSign, sq_coinSign, one_mul]
      simp_rw [hpt]
      have hzero : ∫ ω, F₂ ω * w ((N : ℤ) + 2) ω ∂P₀ = 0 := by
        simpa only [P₀, w, show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring] using
          integral_prefix_mul_coinSign_succ_eq_zero ((N : ℤ) + 1) hF₂_blk hF₂_meas
      rw [integral_add (f := fun ω ↦ (coinLagSum N ω) ^ 2 + 1)
          (g := fun ω ↦ F₂ ω * w ((N : ℤ) + 2) ω)
          (hint_sq.add (integrable_const 1)) hint_cross₂,
        integral_add (f := fun ω ↦ (coinLagSum N ω) ^ 2) (g := fun _ ↦ (1 : ℝ))
          hint_sq (integrable_const 1), ih.1, hzero]
      simp [probReal_univ]
    let F₄ : (ℤ → Bool) → ℝ := fun ω ↦
      (4 * (coinLagSum N ω) ^ 3 + 4 * coinLagSum N ω) * w ((N : ℤ) + 1) ω
    have hF₄_meas : Measurable F₄ :=
      ((measurable_const.mul (hS_meas.pow_const 3)).add
        (measurable_const.mul hS_meas)).mul (hw_meas ((N : ℤ) + 1))
    have hF₄_blk : Measurable[TauCeti.Probability.blockSigma w {t : ℤ | t ≤ (N : ℤ) + 1}] F₄ := by
      let _ : MeasurableSpace (ℤ → Bool) :=
        TauCeti.Probability.blockSigma w {t : ℤ | t ≤ (N : ℤ) + 1}
      exact ((measurable_const.mul (hS_blk.pow_const 3)).add
        (measurable_const.mul hS_blk)).mul hw1_blk
    have hint_cross₄ : Integrable (fun ω ↦ F₄ ω * w ((N : ℤ) + 2) ω) P₀ :=
      integrable_of_measurable_abs_le (hF₄_meas.mul (hw_meas ((N : ℤ) + 2)))
        (B := 4 * (N : ℝ) ^ 3 + 4 * (N : ℝ)) fun ω ↦ by
          dsimp only [F₄, w]
          rw [abs_mul, abs_mul, abs_coinSign, abs_coinSign, mul_one, mul_one]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (abs_coinLagSum_le N ω) 3) (by norm_num)
          · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
            exact mul_le_mul_of_nonneg_left (abs_coinLagSum_le N ω) (by norm_num)
    have hfourth_step :
        ∫ ω, (coinLagSum (N + 1) ω) ^ 4 ∂P₀ =
          3 * ((N + 1 : ℕ) : ℝ) ^ 2 - 2 * ((N + 1 : ℕ) : ℝ) := by
      have hpt : ∀ ω : ℤ → Bool,
          (coinLagSum (N + 1) ω) ^ 4 =
            ((coinLagSum N ω) ^ 4 + 6 * (coinLagSum N ω) ^ 2 + 1) +
              F₄ ω * w ((N : ℤ) + 2) ω := fun ω ↦ by
        rw [coinLagSum_succ]
        dsimp only [F₄, w]
        have halg : (coinLagSum N ω +
              coinSign (ω ((N : ℤ) + 1)) * coinSign (ω ((N : ℤ) + 2))) ^ 4 =
            (coinLagSum N ω) ^ 4 +
              6 * (coinLagSum N ω) ^ 2 *
                ((coinSign (ω ((N : ℤ) + 1))) ^ 2 * (coinSign (ω ((N : ℤ) + 2))) ^ 2) +
              ((coinSign (ω ((N : ℤ) + 1))) ^ 2) ^ 2 *
                ((coinSign (ω ((N : ℤ) + 2))) ^ 2) ^ 2 +
              (4 * (coinLagSum N ω) ^ 3 + 4 * coinLagSum N ω *
                ((coinSign (ω ((N : ℤ) + 1))) ^ 2 * (coinSign (ω ((N : ℤ) + 2))) ^ 2)) *
                coinSign (ω ((N : ℤ) + 1)) * coinSign (ω ((N : ℤ) + 2)) := by ring
        rw [halg, sq_coinSign, sq_coinSign]
        ring
      simp_rw [hpt]
      have hzero : ∫ ω, F₄ ω * w ((N : ℤ) + 2) ω ∂P₀ = 0 := by
        simpa only [P₀, w, show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring] using
          integral_prefix_mul_coinSign_succ_eq_zero ((N : ℤ) + 1) hF₄_blk hF₄_meas
      have hint_main : Integrable
          (fun ω ↦ (coinLagSum N ω) ^ 4 + 6 * (coinLagSum N ω) ^ 2) P₀ :=
        hint_fourth.add (hint_sq.const_mul 6)
      rw [integral_add (f := fun ω ↦ (coinLagSum N ω) ^ 4 + 6 * (coinLagSum N ω) ^ 2 + 1)
          (g := fun ω ↦ F₄ ω * w ((N : ℤ) + 2) ω)
          (hint_main.add (integrable_const 1)) hint_cross₄,
        integral_add (f := fun ω ↦ (coinLagSum N ω) ^ 4 + 6 * (coinLagSum N ω) ^ 2)
          (g := fun _ ↦ (1 : ℝ)) hint_main (integrable_const 1),
        integral_add (f := fun ω ↦ (coinLagSum N ω) ^ 4)
          (g := fun ω ↦ 6 * (coinLagSum N ω) ^ 2) hint_fourth (hint_sq.const_mul 6),
        integral_const_mul, ih.1, ih.2, hzero]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Nat.cast_add, Nat.cast_one]
      ring
    exact ⟨hsq_step, hfourth_step⟩

/-- **Sharpness of expectation in the Bartlett sample autocovariance formula**:
there exist a probability space `(Ω, P)`, an absolutely summable causal filter `h : ℕ → ℝ`, an
i.i.d. zero-mean innovation process `w : ℤ → Ω → ℝ` with positive variance `σ_w_sq > 0`, finite
fourth moments, and fourth-moment kurtosis factor `ε : ℝ` such that for
`x = causalLinearProcess h w` and `γ = inputAutocovariance σ_w_sq h`:
1. The Bartlett limit `L` at lag `τ = τ' = 1` equals `1`, and the expected scaled sample
   autocovariance product `N * 𝔼[(γ̂(1) - γ(1))^2]` converges to `L`;
2. Yet the unaveraged random product `N * (γ̂(1) - γ(1)) * (γ̂(1) - γ(1))` fails to converge in
   probability (and hence fails to converge almost surely) to `L`. -/
theorem exists_unaveraged_sampleAutocovariance_not_tendsto :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (h : ℕ → ℝ) (w : ℤ → Ω → ℝ) (σ_w_sq ε : ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      Summable (fun k : ℕ ↦ |h k|) ∧
      @iIndepFun Ω ℤ mΩ (fun _ ↦ ℝ) _ w P ∧
      (∀ t : ℤ, @IdentDistrib Ω Ω ℝ mΩ mΩ _ (w t) (w 0) P P) ∧
      (∀ t : ℤ, ∫ ω, w t ω ∂P = 0) ∧
      0 < σ_w_sq ∧
      (∀ t : ℤ, ∫ ω, (w t ω) ^ 2 ∂P = σ_w_sq) ∧
      (∀ t : ℤ, @MemLp Ω ℝ mΩ _ _ (w t) 4 P) ∧
      (∀ t : ℤ, ∫ ω, (w t ω) ^ 4 ∂P = ε * σ_w_sq ^ 2) ∧
      (let x := causalLinearProcess h w
       let γ := inputAutocovariance σ_w_sq h
       let L := (ε - 3) * γ 1 * γ 1 +
         ∑' i : ℤ, (γ i * γ (i + 1 - 1) + γ (i + 1) * γ (i - 1))
       L = 1 ∧
       Tendsto (fun N : ℕ ↦
         (N : ℝ) * ∫ ω, (sampleAutocovariance x N 1 ω - γ 1) *
           (sampleAutocovariance x N 1 ω - γ 1) ∂P) atTop (𝓝 L) ∧
       ¬ @TendstoInProb Ω ℝ mΩ _
         (fun N ω ↦ (N : ℝ) * (sampleAutocovariance x N 1 ω - γ 1) *
           (sampleAutocovariance x N 1 ω - γ 1)) (fun _ ↦ L) P ∧
       ¬ @TendstoAE Ω ℝ mΩ _
         (fun N ω ↦ (N : ℝ) * (sampleAutocovariance x N 1 ω - γ 1) *
           (sampleAutocovariance x N 1 ω - γ 1)) (fun _ ↦ L) P) := by
  let Ω := ℤ → Bool
  let P : Measure Ω := Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure)
  let h : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let w : ℤ → Ω → ℝ := fun t ω ↦ coinSign (ω t)
  have hw_meas : ∀ t : ℤ, Measurable (w t) := fun t ↦
    measurable_coinSign.comp (measurable_pi_apply t)
  have hh_abs : Summable (fun k : ℕ ↦ |h k|) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [h, hk]
  have hw_ind : iIndepFun w P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ fairCoinMeasure)).comp (fun _ ↦ coinSign) (fun _ ↦ measurable_coinSign)
  have hw_ident : ∀ t : ℤ, IdentDistrib (w t) (w 0) P P := fun t ↦
    (Measure.identDistrib_eval_infinitePi fairCoinMeasure t 0).comp measurable_coinSign
  have hw_fair : ∀ t : ℤ, IdentDistrib (w t) coinSign P fairCoinMeasure := fun t ↦ by
    refine ⟨(hw_meas t).aemeasurable, measurable_coinSign.aemeasurable, ?_⟩
    change P.map (coinSign ∘ fun ω : Ω ↦ ω t) = fairCoinMeasure.map coinSign
    rw [← Measure.map_map measurable_coinSign (measurable_pi_apply t),
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) t]
  have hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0 := fun t ↦ by
    rw [(hw_fair t).integral_eq, integral_coinSign_fairCoin]
  have hw_sq : ∀ t : ℤ, ∫ ω, (w t ω) ^ 2 ∂P = 1 := fun t ↦ by
    have hpt : ∀ ω : Ω, (w t ω) ^ 2 = 1 := fun ω ↦ sq_coinSign (ω t)
    simp_rw [hpt]
    simp [probReal_univ]
  have hw_mem4 : ∀ t : ℤ, MemLp (w t) 4 P := fun t ↦
    MemLp.of_bound (hw_meas t).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_coinSign (ω t)])
  have hw_fourth : ∀ t : ℤ, ∫ ω, (w t ω) ^ 4 ∂P = 1 * (1 : ℝ) ^ 2 := fun t ↦ by
    have hpt : ∀ ω : Ω, (w t ω) ^ 4 = 1 := fun ω ↦ by
      rw [show (w t ω) ^ 4 = ((w t ω) ^ 2) ^ 2 by ring, sq_coinSign (ω t), one_pow]
    simp_rw [hpt]
    simp [probReal_univ]
  let x := causalLinearProcess h w
  let γ := inputAutocovariance 1 h
  have hx_eq : ∀ t : ℤ, ∀ ω : Ω, causalLinearProcess h w t ω = w t ω := fun t ω ↦ by
    rw [causalLinearProcess_apply, tsum_eq_single 0]
    · simp [h, w]
    · intro k hk; simp [h, hk]
  have hγ_zero : γ 0 = 1 := by
    dsimp only [γ]
    rw [inputAutocovariance_apply, Int.natAbs_zero, tsum_eq_single 0]
    · simp [h]
    · intro k hk; simp [h, hk]
  have hγ_ne : ∀ τ : ℤ, τ ≠ 0 → γ τ = 0 := fun τ hτ ↦ by
    dsimp only [γ]
    rw [inputAutocovariance_apply]
    have hnat : τ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hτ
    have hterm : ∀ k : ℕ, h k * h (k + τ.natAbs) = 0 := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simp [h, hnat]
      · simp [h, hk]
    simp_rw [hterm, tsum_zero, mul_zero]
  let L : ℝ := ((1 : ℝ) - 3) * γ 1 * γ 1 +
    ∑' i : ℤ, (γ i * γ (i + 1 - 1) + γ (i + 1) * γ (i - 1))
  have hL_eq : L = 1 := by
    dsimp only [L]
    rw [hγ_ne 1 one_ne_zero, mul_zero, zero_add, tsum_eq_single 0]
    · simp [hγ_zero, hγ_ne 1 one_ne_zero, hγ_ne (-1) (by omega)]
    · intro i hi
      have h1 : γ i * γ (i + 1 - 1) = 0 := by rw [hγ_ne i hi, zero_mul]
      have h2 : γ (i + 1) * γ (i - 1) = 0 := by
        by_cases hi1 : i + 1 = 0
        · rw [hγ_ne (i - 1) (by omega), mul_zero]
        · rw [hγ_ne (i + 1) hi1, zero_mul]
      rw [h1, h2, add_zero]
  have htend_exp : Tendsto (fun N : ℕ ↦
      (N : ℝ) * ∫ ω, (sampleAutocovariance x N 1 ω - γ 1) *
        (sampleAutocovariance x N 1 ω - γ 1) ∂P) atTop (𝓝 L) :=
    tendsto_mul_integral_sampleAutocovariance_sub hh_abs hw_ind hw_mean hw_sq hw_mem4
      hw_fourth 1 1
  let Z : ℕ → Ω → ℝ := fun N ω ↦
    (N : ℝ) * (sampleAutocovariance x N 1 ω - γ 1) * (sampleAutocovariance x N 1 ω - γ 1)
  have hZ_eq : ∀ N : ℕ, ∀ ω : Ω, Z N ω = (N : ℝ)⁻¹ * (coinLagSum N ω) ^ 2 := fun N ω ↦ by
    dsimp only [Z, x]
    rw [sampleAutocovariance_apply, hγ_ne 1 one_ne_zero, sub_zero]
    have hsum : (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        causalLinearProcess h w t ω * causalLinearProcess h w (t + 1) ω) = coinLagSum N ω :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hx_eq t ω, hx_eq (t + 1) ω]
    rw [hsum]
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [coinLagSum_zero]
    · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      field_simp [hN_ne]
  have hZ_meas : ∀ N : ℕ, AEMeasurable (Z N) P := fun N ↦ by
    have hmeas : Measurable (Z N) := by
      have heq : Z N = fun ω ↦ (N : ℝ)⁻¹ * (coinLagSum N ω) ^ 2 := funext (hZ_eq N)
      rw [heq]
      exact measurable_const.mul ((measurable_coinLagSum N).pow_const 2)
    exact hmeas.aemeasurable
  have hnot_prob : ¬ TendstoInProb Z (fun _ ↦ L) P := by
    intro hprob
    have hw_mem16 : ∀ t : ℤ, MemLp (w t) ((2 * 8 : ℕ) : ℝ≥0∞) P := fun t ↦
      MemLp.of_bound (hw_meas t).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_coinSign (ω t)])
    have hw_16_bdd : ∀ t : ℤ, ∫ ω, (w t ω) ^ (2 * 8) ∂P ≤ 1 := fun t ↦ by
      have hpt : ∀ ω : Ω, (w t ω) ^ (2 * 8) = 1 := fun ω ↦ by
        rw [show (w t ω) ^ (2 * 8) = ((w t ω) ^ 2) ^ 8 by ring, sq_coinSign (ω t), one_pow]
      simp_rw [hpt]
      simp [probReal_univ]
    obtain ⟨C₁, _, hC₁_le⟩ := integral_sum_Icc_linearProcess_mul_sub_pow_le (m := 8) (Or.inr rfl)
      hw_ind hw_mean hw_mem16 hw_16_bdd hh_abs
    have hpair_mean : ∀ t : ℤ,
        ∫ ω', causalLinearProcess h w (t - 0) ω' *
          causalLinearProcess h w (t - (-1)) ω' ∂P = 0 := fun t ↦ by
      have hpt : ∀ ω' : Ω,
          causalLinearProcess h w (t - 0) ω' * causalLinearProcess h w (t - (-1)) ω' =
            w t ω' * w (t + 1) ω' := fun ω' ↦ by
        rw [sub_zero, sub_neg_eq_add, hx_eq t ω', hx_eq (t + 1) ω']
      simp_rw [hpt]
      have hind_t : IndepFun (w t) (w (t + 1)) P := hw_ind.indepFun (by omega)
      rw [hind_t.integral_fun_mul_eq_mul_integral (hw_meas t).aestronglyMeasurable
        (hw_meas (t + 1)).aestronglyMeasurable, hw_mean t, zero_mul]
    have hZ_Lp4 : ∀ N ≥ 1, MemLp (Z N) (ENNReal.ofReal 4) P := fun N _ ↦ by
      refine MemLp.of_bound (hZ_meas N).aestronglyMeasurable ((N : ℝ)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, hZ_eq N ω, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      calc
        (N : ℝ)⁻¹ * |coinLagSum N ω| ^ 2
            ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) (abs_coinLagSum_le N ω) 2) (by positivity)
        _ ≤ (N : ℝ) := by
              rcases eq_or_ne N 0 with rfl | hN0
              · norm_num
              · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
                field_simp [hN_ne]
                exact le_rfl
    have hZ_pow4 : ∀ N ≥ 1, ∫ ω, |Z N ω| ^ (4 : ℝ) ∂P ≤ C₁ := fun N hN1 ↦ by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hpt : ∀ ω : Ω, |Z N ω| ^ (4 : ℝ) = ((N : ℝ) ^ 4)⁻¹ * (coinLagSum N ω) ^ 8 := fun ω ↦ by
        have hZ_nn : 0 ≤ Z N ω := by rw [hZ_eq N ω]; positivity
        rw [abs_of_nonneg hZ_nn, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          hZ_eq N ω]
        ring
      simp_rw [hpt]
      rw [integral_const_mul]
      have hsum8 : ∫ ω, (coinLagSum N ω) ^ 8 ∂P ≤ C₁ * (N : ℝ) ^ (8 / 2) := by
        have hspec := hC₁_le N 0 (-1)
        have hsum_eq : ∀ ω : Ω,
            (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              (causalLinearProcess h w (t - 0) ω * causalLinearProcess h w (t - (-1)) ω -
                ∫ ω', causalLinearProcess h w (t - 0) ω' *
                  causalLinearProcess h w (t - (-1)) ω' ∂P)) = coinLagSum N ω := fun ω ↦ by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hpair_mean t, sub_zero, sub_zero, sub_neg_eq_add, hx_eq t ω, hx_eq (t + 1) ω]
        simpa only [hsum_eq] using hspec
      have hpow_div : (8 : ℕ) / 2 = 4 := by norm_num
      rw [hpow_div] at hsum8
      calc
        ((N : ℝ) ^ 4)⁻¹ * ∫ ω, (coinLagSum N ω) ^ 8 ∂P
            ≤ ((N : ℝ) ^ 4)⁻¹ * (C₁ * (N : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_left hsum8 (by positivity)
        _ = C₁ := by field_simp [hN_pos.ne']
    have hdist : TendstoInDistribution Z atTop (fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ P) P := by
      rw [hL_eq] at hprob
      exact hprob.tendstoInDistribution hZ_meas
    have hmom2 := (tendsto_integral_pow_of_tendstoInDistribution_of_bdd
      (r := 2) (p := 4) (M := C₁) (by omega) (by norm_num) hdist hZ_Lp4 hZ_pow4).2
    have hlim1 : Tendsto (fun N : ℕ ↦ ∫ ω, (Z N ω) ^ 2 ∂P) atTop (𝓝 (1 : ℝ)) := by
      simpa [probReal_univ] using hmom2
    have hge2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ ∫ ω, (Z N ω) ^ 2 ∂P := by
      filter_upwards [eventually_ge_atTop 2] with N hN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hpt : ∀ ω : Ω, (Z N ω) ^ 2 = ((N : ℝ) ^ 2)⁻¹ * (coinLagSum N ω) ^ 4 := fun ω ↦ by
        rw [hZ_eq N ω]; ring
      simp_rw [hpt]
      rw [integral_const_mul, (integral_coinLagSum_sq_and_fourth N).2]
      have hcalc : ((N : ℝ) ^ 2)⁻¹ * (3 * (N : ℝ) ^ 2 - 2 * (N : ℝ)) = 3 - 2 / (N : ℝ) := by
        field_simp [hN_pos.ne']
      rw [hcalc]
      have hdiv_le : 2 / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact hN_ge2
      linarith
    have h2le1 : (2 : ℝ) ≤ 1 := ge_of_tendsto hlim1 hge2
    linarith
  have hnot_ae : ¬ TendstoAE Z (fun _ ↦ L) P :=
    fun hae ↦ hnot_prob (hae.tendstoInProb hZ_meas)
  exact ⟨Ω, inferInstance, P, h, w, 1, 1, inferInstance, hh_abs, hw_ind, hw_ident, hw_mean,
    zero_lt_one, hw_sq, hw_mem4, hw_fourth, hL_eq, htend_exp, hnot_prob, hnot_ae⟩

end BartlettSharpness

/-! ### 2. Non-Degenerate Geometric-Filter FIR Witnesses -/

section GeometricFIRWitnesses

private lemma summable_abs_geometric_half :
    Summable (fun k : ℕ ↦ |((1 / 2 : ℝ) ^ k)|) := by
  have heq : (fun k : ℕ ↦ |((1 / 2 : ℝ) ^ k)|) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
    ext k
    exact abs_of_nonneg (by positivity)
  rw [heq]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Exact lag-`0` autocovariance `R_u(0) = 4 / 3` of unit-variance white noise filtered through
the causal geometric impulse response `h(k) = (1 / 2)^k`. -/
theorem inputAutocovariance_geometric_zero :
    inputAutocovariance 1 (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 0 = 4 / 3 := by
  rw [inputAutocovariance_apply, Int.natAbs_zero, one_mul]
  have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 0)) =
      fun k : ℕ ↦ (1 / 4 : ℝ) ^ k := by
    ext k
    rw [add_zero, ← mul_pow]
    norm_num
  rw [heq, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Exact lag-`1` autocovariance `R_u(1) = 2 / 3` of unit-variance white noise filtered through
the causal geometric impulse response `h(k) = (1 / 2)^k`. -/
theorem inputAutocovariance_geometric_one :
    inputAutocovariance 1 (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 1 = 2 / 3 := by
  rw [inputAutocovariance_apply, Int.natAbs_one, one_mul]
  have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
    ext k
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    ring_nf
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Non-diagonality of the Toeplitz input covariance matrix `Σ` of the causal geometric filter
`h(k) = (1 / 2)^k` for every model order `n ≥ 2`: its `(0, 1)` off-diagonal entry equals
`2 / 3 ≠ 0`. -/
theorem inputCovMatrix_geometric_zero_one_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    inputCovMatrix n 1 (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  rw [inputCovMatrix_apply]
  have hidx : (((⟨0, by omega⟩ : Fin n) : ℤ) - ((⟨1, by omega⟩ : Fin n) : ℤ)) = -1 := by
    norm_num
  rw [hidx, inputAutocovariance_neg, inputAutocovariance_geometric_one]
  norm_num

private lemma fir_product_witness_of_iid {Ω₀ : Type} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (ξ : ℤ → Ω₀ → ℝ) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (hξ_ind : iIndepFun ξ P₀)
    (hξ_law : ∀ t : ℤ, HasLaw (ξ t) μ₀ P₀)
    (hmean : ∫ x : ℝ, x ∂μ₀ = 0)
    (hsq : ∫ x : ℝ, x ^ 2 ∂μ₀ = 1)
    (hmem16 : MemLp (id : ℝ → ℝ) 16 μ₀) (n : ℕ) :
    let h : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let u₀ : ℤ → Ω₀ → ℝ := causalLinearProcess h ξ
    let P : Measure (Ω₀ × Ω₀) := P₀.prod P₀
    let e : ℤ → Ω₀ × Ω₀ → ℝ := prodInputLift ξ
    let u : ℤ → Ω₀ × Ω₀ → ℝ := prodInputLift u₀
    let v : ℤ → Ω₀ × Ω₀ → ℝ := prodNoiseLift ξ
    IsProbabilityMeasure P ∧
      IsFIRInputProcess n h e u 1 P ∧
      IsFIRNoiseProcess v 1 P ∧
      IsIndependentFIRInputNoise n u v P ∧
      HasBoundedEighthMoments e v P ∧
      HasBoundedSixteenthMoments e v P ∧
      (∀ t : ℤ, HasLaw (e t) μ₀ P) ∧
      (∀ t : ℤ, HasLaw (v t) μ₀ P) := by
  let h : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let u₀ : ℤ → Ω₀ → ℝ := causalLinearProcess h ξ
  let P : Measure (Ω₀ × Ω₀) := P₀.prod P₀
  let e : ℤ → Ω₀ × Ω₀ → ℝ := prodInputLift ξ
  let u : ℤ → Ω₀ × Ω₀ → ℝ := prodInputLift u₀
  let v : ℤ → Ω₀ × Ω₀ → ℝ := prodNoiseLift ξ
  have hξ_id : ∀ t : ℤ, IdentDistrib (ξ t) (id : ℝ → ℝ) P₀ μ₀ := fun t ↦
    ⟨(hξ_law t).aemeasurable, aemeasurable_id, by rw [(hξ_law t).map_eq, Measure.map_id]⟩
  have hξ_mean : ∀ t : ℤ, ∫ ω, ξ t ω ∂P₀ = 0 := fun t ↦ by
    rw [(hξ_id t).integral_eq]
    simpa using hmean
  have hξ_sq : ∀ t : ℤ, ∫ ω, (ξ t ω) ^ 2 ∂P₀ = 1 := fun t ↦ by
    rw [(hξ_id t).sq.integral_eq]
    simpa using hsq
  have hmom5 : ∃ δ > 0, ∃ C > 0, ∀ t : ℤ,
      MemLp (ξ t) (ENNReal.ofReal (4 + δ)) P₀ ∧ ∫ ω, |ξ t ω| ^ (4 + δ) ∂P₀ ≤ C := by
    let M₅ : ℝ := ∫ x : ℝ, |x| ^ (4 + (1 : ℝ)) ∂μ₀
    have hM₅_nn : 0 ≤ M₅ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hid5 : MemLp (id : ℝ → ℝ) (ENNReal.ofReal (4 + 1)) μ₀ :=
      hmem16.mono_exponent (by norm_num)
    refine ⟨1, zero_lt_one, M₅ + 1, by positivity, fun t ↦ ?_⟩
    refine ⟨(hξ_id t).symm.memLp_snd hid5, ?_⟩
    have habs : IdentDistrib (fun ω ↦ |ξ t ω| ^ (4 + (1 : ℝ)))
        (fun x : ℝ ↦ |x| ^ (4 + (1 : ℝ))) P₀ μ₀ :=
      (hξ_id t).comp ((continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable)
    rw [habs.integral_eq]
    dsimp only [M₅]
    linarith
  have h16_0 : HasBoundedSixteenthMoments ξ ξ P₀ := by
    let M₁₆ : ℝ := ∫ x : ℝ, x ^ 16 ∂μ₀
    have hM₁₆_nn : 0 ≤ M₁₆ := integral_nonneg fun _ ↦ (by decide : Even 16).pow_nonneg _
    have hstep : ∃ C > 0, ∀ t : ℤ, MemLp (ξ t) 16 P₀ ∧ ∫ ω, (ξ t ω) ^ 16 ∂P₀ ≤ C := by
      refine ⟨M₁₆ + 1, by positivity, fun t ↦ ⟨(hξ_id t).symm.memLp_snd hmem16, ?_⟩⟩
      have hpow : IdentDistrib (fun ω ↦ (ξ t ω) ^ 16) (fun x : ℝ ↦ x ^ 16) P₀ μ₀ :=
        (hξ_id t).comp (continuous_pow 16).measurable
      rw [hpow.integral_eq]
      dsimp only [M₁₆]
      linarith
    exact ⟨hstep, hstep⟩
  have hFIR_u₀ : IsFIRInputProcess n h ξ u₀ 1 P₀ :=
    { summable_abs_filter := summable_abs_geometric_half
      input_eq := fun _ _ ↦ rfl
      indep_innov := hξ_ind
      identDistrib_innov := fun t ↦ (hξ_id t).trans (hξ_id 0).symm
      aemeasurable_innov := fun t ↦ (hξ_law t).aemeasurable
      mean_zero_innov := hξ_mean
      sigma_pos := zero_lt_one
      sq_integral_innov := hξ_sq
      bounded_moment_four_add := hmom5
      posDef_cov := posDef_inputCovMatrix_of_zero_ne_zero n zero_lt_one
        summable_abs_geometric_half (by norm_num [h]) }
  have hFIR_v₀ : IsFIRNoiseProcess ξ 1 P₀ :=
    { indep_noise := hξ_ind
      identDistrib_noise := fun t ↦ (hξ_id t).trans (hξ_id 1).symm
      aemeasurable_noise := fun t ↦ (hξ_law t).aemeasurable
      mean_zero_noise := hξ_mean
      sigma_pos := zero_lt_one
      sq_integral_noise := hξ_sq
      bounded_moment_four_add := hmom5 }
  have hu₀_meas : ∀ t : ℤ, AEMeasurable (u₀ t) P₀ := fun t ↦
    (hFIR_u₀.memLp_four t).aestronglyMeasurable.aemeasurable
  have he_law : ∀ t : ℤ, HasLaw (e t) μ₀ P := fun t ↦ by
    have hπ : MeasurePreserving Prod.fst P P₀ := measurePreserving_fst
    refine ⟨(hξ_law t).aemeasurable.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving, ?_⟩
    change P.map (ξ t ∘ Prod.fst) = μ₀
    rw [← AEMeasurable.map_map_of_aemeasurable
      (by rw [hπ.map_eq]; exact (hξ_law t).aemeasurable) measurable_fst.aemeasurable,
      hπ.map_eq, (hξ_law t).map_eq]
  have hv_law : ∀ t : ℤ, HasLaw (v t) μ₀ P := fun t ↦ by
    have hπ : MeasurePreserving Prod.snd P P₀ := measurePreserving_snd
    refine ⟨(hξ_law t).aemeasurable.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving, ?_⟩
    change P.map (ξ t ∘ Prod.snd) = μ₀
    rw [← AEMeasurable.map_map_of_aemeasurable
      (by rw [hπ.map_eq]; exact (hξ_law t).aemeasurable) measurable_snd.aemeasurable,
      hπ.map_eq, (hξ_law t).map_eq]
  exact ⟨inferInstance, hFIR_u₀.prodLift, hFIR_v₀.prodLift,
    isIndependentFIRInputNoise_prod n hu₀_meas (fun t ↦ (hξ_law t).aemeasurable),
    h16_0.hasBoundedEighthMoments.prodLift, h16_0.prodLift, he_law, hv_law⟩

/-- **Non-degenerate Rademacher geometric-filter FIR witness**: for every model order `n : ℕ`,
there exist a probability space `(Ω, P)`, the causal geometric filter `h(k) = (1 / 2)^k`, and
processes `e, u, v : ℤ → Ω → ℝ` with unit Rademacher marginal laws `e(t), v(t) ~ Rademacher`
jointly satisfying `IsFIRInputProcess n h e u 1 P`, `IsFIRNoiseProcess v 1 P`,
`IsIndependentFIRInputNoise n u v P`, `HasBoundedEighthMoments e v P`, and
`HasBoundedSixteenthMoments e v P`, with non-zero off-diagonal Toeplitz input covariance entry
`Σ_{0, 1} ≠ 0` whenever `2 ≤ n`. -/
theorem exists_rademacher_geometric_fir_witness (n : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (h : ℕ → ℝ) (e u v : ℤ → Ω → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      (∀ k : ℕ, h k = (1 / 2 : ℝ) ^ k) ∧
      @IsFIRInputProcess Ω mΩ n h e u 1 P ∧
      @IsFIRNoiseProcess Ω mΩ v 1 P ∧
      @IsIndependentFIRInputNoise Ω mΩ n u v P ∧
      @HasBoundedEighthMoments Ω mΩ e v P ∧
      @HasBoundedSixteenthMoments Ω mΩ e v P ∧
      (∀ t : ℤ, @HasLaw Ω ℝ mΩ _ (e t) TauCeti.Probability.rademacherMeasure P) ∧
      (∀ t : ℤ, @HasLaw Ω ℝ mΩ _ (v t) TauCeti.Probability.rademacherMeasure P) ∧
      (∀ hn : 2 ≤ n, inputCovMatrix n 1 h ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) := by
  let Ω₀ := ℤ → Bool
  let P₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure)
  let ξ : ℤ → Ω₀ → ℝ := fun t ω ↦ coinSign (ω t)
  have hξ_ind : iIndepFun ξ P₀ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ fairCoinMeasure)).comp (fun _ ↦ coinSign) (fun _ ↦ measurable_coinSign)
  have hξ_law : ∀ t : ℤ, HasLaw (ξ t) TauCeti.Probability.rademacherMeasure P₀ := fun t ↦ by
    refine ⟨(measurable_coinSign.comp (measurable_pi_apply t)).aemeasurable, ?_⟩
    change P₀.map (coinSign ∘ fun ω : Ω₀ ↦ ω t) = TauCeti.Probability.rademacherMeasure
    rw [← Measure.map_map measurable_coinSign (measurable_pi_apply t),
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) t, map_coinSign_fairCoin]
  have hsq : ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by
    rw [TauCeti.Probability.integral_pow_rademacherMeasure 2]
    simp
  have hmem16 : MemLp (id : ℝ → ℝ) 16 TauCeti.Probability.rademacherMeasure := by
    have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [hae] with x hx
    rcases hx with rfl | rfl <;> norm_num
  obtain ⟨hP, hFIR_u, hFIR_v, hind_uv, h8, h16, he_law, hv_law⟩ :=
    fir_product_witness_of_iid P₀ ξ TauCeti.Probability.rademacherMeasure hξ_ind hξ_law
      TauCeti.Probability.integral_id_rademacherMeasure hsq hmem16 n
  exact ⟨Ω₀ × Ω₀, inferInstance, P₀.prod P₀, fun k ↦ (1 / 2 : ℝ) ^ k, prodInputLift ξ,
    prodInputLift (causalLinearProcess (fun k ↦ (1 / 2 : ℝ) ^ k) ξ), prodNoiseLift ξ,
    hP, fun _ ↦ rfl, hFIR_u, hFIR_v, hind_uv, h8, h16, he_law, hv_law,
    fun hn ↦ inputCovMatrix_geometric_zero_one_ne_zero hn⟩

/-- **Non-degenerate Gaussian geometric-filter FIR witness**: for every model order `n : ℕ`,
there exist a probability space `(Ω, P)`, the causal geometric filter `h(k) = (1 / 2)^k`, and
processes `e, u, v : ℤ → Ω → ℝ` with standard Gaussian marginal laws `e(t), v(t) ~ N(0, 1)`
jointly satisfying `IsFIRInputProcess n h e u 1 P`, `IsFIRNoiseProcess v 1 P`,
`IsIndependentFIRInputNoise n u v P`, `HasBoundedEighthMoments e v P`, and
`HasBoundedSixteenthMoments e v P`, with non-zero off-diagonal Toeplitz input covariance entry
`Σ_{0, 1} ≠ 0` whenever `2 ≤ n`. -/
theorem exists_gaussian_geometric_fir_witness (n : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (h : ℕ → ℝ) (e u v : ℤ → Ω → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      (∀ k : ℕ, h k = (1 / 2 : ℝ) ^ k) ∧
      @IsFIRInputProcess Ω mΩ n h e u 1 P ∧
      @IsFIRNoiseProcess Ω mΩ v 1 P ∧
      @IsIndependentFIRInputNoise Ω mΩ n u v P ∧
      @HasBoundedEighthMoments Ω mΩ e v P ∧
      @HasBoundedSixteenthMoments Ω mΩ e v P ∧
      (∀ t : ℤ, @HasLaw Ω ℝ mΩ _ (e t) (gaussianReal 0 1) P) ∧
      (∀ t : ℤ, @HasLaw Ω ℝ mΩ _ (v t) (gaussianReal 0 1) P) ∧
      (∀ hn : 2 ≤ n, inputCovMatrix n 1 h ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) := by
  let Ω₀ := ℤ → ℝ
  let P₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℤ ↦ gaussianReal 0 1)
  let ξ : ℤ → Ω₀ → ℝ := fun t ω ↦ ω t
  have hξ_ind : iIndepFun ξ P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1)
  have hξ_law : ∀ t : ℤ, HasLaw (ξ t) (gaussianReal 0 1) P₀ := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ gaussianReal 0 1) t⟩
  have hsq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
    rw [variance_eq_sub (memLp_id_gaussianReal' 2 (by norm_num))] at hvar
    simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal] at hvar
    linarith
  have hmem16 : MemLp (id : ℝ → ℝ) 16 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 16 (by norm_num)
  obtain ⟨hP, hFIR_u, hFIR_v, hind_uv, h8, h16, he_law, hv_law⟩ :=
    fir_product_witness_of_iid P₀ ξ (gaussianReal 0 1) hξ_ind hξ_law
      integral_id_gaussianReal hsq hmem16 n
  exact ⟨Ω₀ × Ω₀, inferInstance, P₀.prod P₀, fun k ↦ (1 / 2 : ℝ) ^ k, prodInputLift ξ,
    prodInputLift (causalLinearProcess (fun k ↦ (1 / 2 : ℝ) ^ k) ξ), prodNoiseLift ξ,
    hP, fun _ ↦ rfl, hFIR_u, hFIR_v, hind_uv, h8, h16, he_law, hv_law,
    fun hn ↦ inputCovMatrix_geometric_zero_one_ne_zero hn⟩

end GeometricFIRWitnesses

end Papers.arxiv_2112_10319.FIRLeastSquares
