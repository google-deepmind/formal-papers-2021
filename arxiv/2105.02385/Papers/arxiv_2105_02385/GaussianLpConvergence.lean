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

public import Papers.arxiv_2105_02385.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# `L^p` Convergence of Dyadic Weighted Quadratic Variation for Gaussian Processes

Formalization of the double-limit criterion and unconditional/non-degenerate `L^p` convergence for
the weighted dyadic quadratic variation of centered Gaussian processes (`arXiv:2105.02385`).

## Main declarations

* `Papers.arxiv_2105_02385.doubleIncrCovSum_le_mul`,
  `Papers.arxiv_2105_02385.doubleIncrCovSum_mono_right`,
  `Papers.arxiv_2105_02385.doubleIncrCovSum_mono_left`,
  `Papers.arxiv_2105_02385.exists_tendsto_doubleIncrCovSum`:
  boundedness, monotonicity, and existence of the double limit of `doubleIncrCovSum`.
* `Papers.arxiv_2105_02385.prop_lp_convergence_unconditional_ennreal`,
  `Papers.arxiv_2105_02385.prop_lp_convergence_unconditional`:
  unconditional `L^p` convergence of `weightedQuadraticVar X 1 1 n` for all finite `p ≥ 1`
  (and all `p ∈ (1, ∞)`) from bounded expected dyadic variation alone, via an explicit Gaussian
  quadratic-form exponential-moment bound.
* `Papers.arxiv_2105_02385.prop_lp_convergence`,
  `Papers.arxiv_2105_02385.prop_lp_convergence_of_var_zero_one_pos`:
  strictly positive limit variance and non-constancy under the sharp non-degeneracy hypothesis.
* `Papers.arxiv_2105_02385.prop_lp_counterexample_const_process`:
  explicit constant centered Gaussian process showing that bounded expected dyadic variation alone
  does not yield a non-constant limit.

## Source correspondence

* `TriGladysehv_210504.tex` (`arXiv:2105.02385`):
  * Proposition 2.3, Eq. (2.5):
    `Papers.arxiv_2105_02385.prop_lp_convergence_unconditional`,
    `Papers.arxiv_2105_02385.prop_lp_convergence`,
    `Papers.arxiv_2105_02385.prop_lp_convergence_of_var_zero_one_pos`,
    `Papers.arxiv_2105_02385.prop_lp_counterexample_const_process`.

## Formalization Notes

* Proposition 2.3 (`TriGladysehv_210504.tex:317-327`): the source statement claims convergence to
  a non-constant random variable without a non-degeneracy assumption, which fails for a constant
  Gaussian process `X(t, ω) = ω` (`prop_lp_counterexample_const_process`).
  `prop_lp_convergence_unconditional` isolates convergence without non-degeneracy, while
  `prop_lp_convergence` and `prop_lp_convergence_of_var_zero_one_pos` supply the sharp
  non-degeneracy condition `∃ n₀, ∃ k₀ ∈ Finset.Icc 1 (2 ^ n₀), 0 < incrCov X P n₀ n₀ k₀ k₀`
  (and its `n₀ = 0, k₀ = 1` specialization).
-/

namespace Papers.arxiv_2105_02385

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace MatrixOrder Real Matrix

section DoubleLimit

private lemma sum_Icc_two_mul_eq {N : ℕ} (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (f (2 * k - 1) + f (2 * k)) =
      ∑ k ∈ Finset.Icc 1 (2 * N), f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 1 ≤ N + 1 := by omega
    have h2 : 1 ≤ 2 * N + 1 := by omega
    have h3 : 1 ≤ 2 * N + 1 + 1 := by omega
    rw [Finset.sum_Icc_succ_top h1, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
      Finset.sum_Icc_succ_top h3, Finset.sum_Icc_succ_top h2]
    simp only [show 2 * N + 1 + 1 - 1 = 2 * N + 1 by omega]
    ring

/-- Upper bound for `doubleIncrCovSum X P m n` as the product of the two expected dyadic
quadratic variations at levels `m` and `n`. -/
theorem doubleIncrCovSum_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P) (m n : ℕ) :
    doubleIncrCovSum X P m n ≤
      ((2 : ℝ) ^ (m : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov X P m m j j) *
        ((2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k) := by
  rw [doubleIncrCovSum_apply]
  have hsum :
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2 ≤
        (∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov X P m m j j) *
          (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ incrCov_sq_le hX m n j k
  have hpow : (2 : ℝ) ^ ((m + n : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (n : ℝ) := by
    push_cast; exact Real.rpow_add (by norm_num) m n
  calc (2 : ℝ) ^ ((m + n : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2
      ≤ (2 : ℝ) ^ ((m + n : ℕ) : ℝ) *
          ((∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov X P m m j j) *
            (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k)) := by
        gcongr
    _ = ((2 : ℝ) ^ (m : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov X P m m j j) *
          ((2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k) := by
        rw [hpow]; ring

/-- Monotonicity of `doubleIncrCovSum` in the right level index. -/
theorem doubleIncrCovSum_mono_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P) (m n : ℕ) :
    doubleIncrCovSum X P m n ≤ doubleIncrCovSum X P m (n + 1) := by
  simp only [doubleIncrCovSum_apply]
  have hsq (j k : ℕ) (hk : k ∈ Finset.Icc (1 : ℕ) (2 ^ n)) :
      incrCov X P m n j k ^ 2 ≤
        2 * (incrCov X P m (n + 1) j (2 * k - 1) ^ 2 +
          incrCov X P m (n + 1) j (2 * k) ^ 2) := by
    rw [incrCov_add_right hX (Finset.mem_Icc.mp hk).1]
    nlinarith [sq_nonneg (incrCov X P m (n + 1) j (2 * k - 1) -
      incrCov X P m (n + 1) j (2 * k))]
  have hinner (j : ℕ) :
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2 ≤
        2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1)), incrCov X P m (n + 1) j k ^ 2 := by
    calc ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2
        ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
            (2 * (incrCov X P m (n + 1) j (2 * k - 1) ^ 2 +
              incrCov X P m (n + 1) j (2 * k) ^ 2)) :=
          Finset.sum_le_sum fun k hk ↦ hsq j k hk
      _ = 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
            (incrCov X P m (n + 1) j (2 * k - 1) ^ 2 +
              incrCov X P m (n + 1) j (2 * k) ^ 2) := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1)), incrCov X P m (n + 1) j k ^ 2 := by
          rw [pow_succ', sum_Icc_two_mul_eq (fun k ↦ incrCov X P m (n + 1) j k ^ 2)]
  have hpow : (2 : ℝ) ^ ((m + (n + 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((m + n : ℕ) : ℝ) * 2 := by
    rw [← add_assoc, Nat.cast_add, Nat.cast_one, Real.rpow_add (by norm_num), Real.rpow_one]
  calc (2 : ℝ) ^ ((m + n : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2
      ≤ (2 : ℝ) ^ ((m + n : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
            (2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1)),
              incrCov X P m (n + 1) j k ^ 2) := by
        gcongr with j _
        exact hinner j
    _ = (2 : ℝ) ^ ((m + (n + 1) : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
            ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1)), incrCov X P m (n + 1) j k ^ 2 := by
        rw [← Finset.mul_sum, hpow]; ring

/-- Monotonicity of `doubleIncrCovSum` in the left level index. -/
theorem doubleIncrCovSum_mono_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P) (m n : ℕ) :
    doubleIncrCovSum X P m n ≤ doubleIncrCovSum X P (m + 1) n := by
  rw [doubleIncrCovSum_symm X P m n, doubleIncrCovSum_symm X P (m + 1) n]
  exact doubleIncrCovSum_mono_right hX n m

private lemma doubleIncrCovSum_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    doubleIncrCovSum X P m₁ n₁ ≤ doubleIncrCovSum X P m₂ n₂ := by
  have h1 : Monotone (fun m ↦ doubleIncrCovSum X P m n₁) :=
    monotone_nat_of_le_succ fun m ↦ doubleIncrCovSum_mono_left hX m n₁
  have h2 : Monotone (fun n ↦ doubleIncrCovSum X P m₂ n) :=
    monotone_nat_of_le_succ fun n ↦ doubleIncrCovSum_mono_right hX m₂ n
  exact (h1 hm).trans (h2 hn)

/-- Existence and finite upper bound for the double limit `lim_{m,n → ∞} doubleIncrCovSum X P m n`
when the normalized expected dyadic quadratic variation is uniformly bounded. -/
theorem exists_tendsto_doubleIncrCovSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hBdd : ∃ M : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k ≤ M) :
    ∃ b : ℝ, doubleIncrCovSum X P 0 0 ≤ b ∧
      (∀ m n : ℕ, doubleIncrCovSum X P m n ≤ b) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |doubleIncrCovSum X P m n - b| < ε := by
  obtain ⟨M, hM⟩ := hBdd
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hvar_nn (k : ℕ) :
      0 ≤ (2 : ℝ) ^ (k : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ k), incrCov X P k k j j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ incrCov_self_nonneg X P k _)
  have h_le_M₀sq (m n : ℕ) : doubleIncrCovSum X P m n ≤ M₀ ^ 2 := by
    calc doubleIncrCovSum X P m n
        ≤ ((2 : ℝ) ^ (m : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov X P m m j j) *
            ((2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k) :=
          doubleIncrCovSum_le_mul hX m n
      _ ≤ M₀ * M₀ :=
          mul_le_mul ((hM m).trans (le_max_left M 0)) ((hM n).trans (le_max_left M 0))
            (hvar_nn n) hM₀_nn
      _ = M₀ ^ 2 := (sq M₀).symm
  let S : Set ℝ := Set.range (fun p : ℕ × ℕ ↦ doubleIncrCovSum X P p.1 p.2)
  have hS_ne : S.Nonempty := ⟨doubleIncrCovSum X P 0 0, ⟨(0, 0), rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨M₀ ^ 2, by rintro _ ⟨⟨m, n⟩, rfl⟩; exact h_le_M₀sq m n⟩
  refine ⟨sSup S, le_csSup hS_bdd ⟨(0, 0), rfl⟩,
    fun m n ↦ le_csSup hS_bdd ⟨(m, n), rfl⟩, fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨⟨m₀, n₀⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self (sSup S) hε)
  refine ⟨max m₀ n₀, fun m hm n hn ↦ ?_⟩
  have hmono := doubleIncrCovSum_mono hX ((le_max_left m₀ n₀).trans hm)
    ((le_max_right m₀ n₀).trans hn)
  have hle := le_csSup hS_bdd ⟨(m, n), rfl⟩
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

end DoubleLimit

section GaussianQuadFormMoment

private lemma one_dim_mgf_log_ineq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    0 ≤ t + t ^ 2 + Real.log (1 - t) := by
  have ht' := abs_le.mp ht
  let φ : ℝ → ℝ := fun s ↦ s + s ^ 2 + Real.log (1 - s)
  have hderiv (s : ℝ) (hs : s < 1) :
      HasDerivAt φ (1 + 2 * s + (-1) / (1 - s)) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x + x ^ 2) (1 + 2 * s) s :=
      (hasDerivAt_id s).fun_add ((hasDerivAt_pow 2 s).congr_deriv (by ring))
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - s)) s := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      exact hsub.log (sub_ne_zero.mpr hs.ne')
    exact h1.fun_add h2
  have hcont : ContinuousOn φ (Set.Icc (-1 / 2) (1 / 2)) := by
    refine ContinuousOn.add (continuous_id.add (continuous_pow 2)).continuousOn ?_
    refine ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun s hs ↦ ?_
    linarith [hs.2]
  have hmono : MonotoneOn φ (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (hcont.mono (Set.Icc_subset_Icc_left (by norm_num))) ?_ fun s hs ↦ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hderiv s (by linarith [hs.2])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hderiv s (by linarith [hs.2])).deriv]
      have h1s : 0 < 1 - s := by linarith [hs.2]
      rw [show 1 + 2 * s + (-1) / (1 - s) = s * (1 - 2 * s) / (1 - s) by
        field_simp; ring]
      exact div_nonneg (mul_nonneg hs.1.le (by linarith [hs.2])) h1s.le
  have hanti : AntitoneOn φ (Set.Icc (-1 / 2) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
      (hcont.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_ fun s hs ↦ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hderiv s (by linarith [hs.2])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hderiv s (by linarith [hs.2])).deriv]
      have h1s : 0 < 1 - s := by linarith [hs.2]
      rw [show 1 + 2 * s + (-1) / (1 - s) = s * (1 - 2 * s) / (1 - s) by
        field_simp; ring]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hs.2.le (by linarith [hs.2])) h1s.le
  have hφ0 : φ 0 = 0 := by simp [φ]
  rcases le_total 0 t with ht0 | ht0
  · rw [← hφ0]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht'.2⟩ ht0
  · rw [← hφ0]
    exact hanti ⟨by linarith [ht'.1], ht0⟩ ⟨by norm_num, le_rfl⟩ ht0

private lemma integrable_exp_mul_sq_sub_one_gaussianReal {u : ℝ} (hu : |u| ≤ 1 / 4) :
    Integrable (fun x : ℝ ↦ Real.exp (u * (x ^ 2 - 1))) (gaussianReal 0 1) := by
  have hu' := abs_le.mp hu
  let b : ℝ := (1 - 2 * u) / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num),
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have heq : (fun x : ℝ ↦ Real.exp (u * (x ^ 2 - 1)) * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ ↦ ((√(2 * π))⁻¹ * Real.exp (-u)) * Real.exp (-b * x ^ 2) := by
    ext x
    rw [toReal_gaussianPDF, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
    rw [mul_comm (Real.exp (u * (x ^ 2 - 1))), mul_assoc, ← Real.exp_add]
    have hpow : -(x ^ 2 / 2) + u * (x ^ 2 - 1) = -u + -b * x ^ 2 := by
      dsimp only [b]; ring
    rw [hpow, Real.exp_add]
    ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

private lemma integral_exp_mul_sq_sub_one_gaussianReal_le {u : ℝ} (hu : |u| ≤ 1 / 4) :
    ∫ x : ℝ, Real.exp (u * (x ^ 2 - 1)) ∂gaussianReal 0 1 ≤ Real.exp (2 * u ^ 2) := by
  have hu' := abs_le.mp hu
  let b : ℝ := (1 - 2 * u) / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have h1u : 0 < 1 - 2 * u := by linarith
  have hint_eq : ∫ x : ℝ, Real.exp (u * (x ^ 2 - 1)) ∂gaussianReal 0 1 =
      Real.exp (-u) * (√(1 - 2 * u))⁻¹ := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (u * (x ^ 2 - 1))) =
        fun x : ℝ ↦ ((√(2 * π))⁻¹ * Real.exp (-u)) * Real.exp (-b * x ^ 2) := by
      ext x
      rw [smul_eq_mul, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add]
      have hpow : -x ^ 2 / 2 + u * (x ^ 2 - 1) = -u + -b * x ^ 2 := by
        dsimp only [b]; ring
      rw [hpow, Real.exp_add]
      ring
    rw [heq, integral_const_mul, integral_gaussian]
    have hsqrt : (√(2 * π))⁻¹ * √(π / b) = (√(1 - 2 * u))⁻¹ := by
      rw [show π / b = 2 * π / (1 - 2 * u) by dsimp only [b]; field_simp]
      rw [Real.sqrt_div (by positivity), ← inv_mul_eq_div, mul_comm (√(1 - 2 * u))⁻¹,
        ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]
    calc ((√(2 * π))⁻¹ * Real.exp (-u)) * √(π / b)
        = Real.exp (-u) * ((√(2 * π))⁻¹ * √(π / b)) := by ring
      _ = Real.exp (-u) * (√(1 - 2 * u))⁻¹ := by rw [hsqrt]
  rw [hint_eq]
  have hlog : -u - (1 / 2 : ℝ) * Real.log (1 - 2 * u) ≤ 2 * u ^ 2 := by
    have h2u : |2 * u| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    linarith [one_dim_mgf_log_ineq h2u]
  have hsqrt_exp : (√(1 - 2 * u))⁻¹ = Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * u)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1u, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt_exp, ← Real.exp_add, show -u + -(1 / 2 : ℝ) * Real.log (1 - 2 * u) =
    -u - (1 / 2 : ℝ) * Real.log (1 - 2 * u) by ring]
  exact Real.exp_le_exp.mpr hlog

private lemma memLp_sq_gaussianReal :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
  have hid4 : MemLp id (4 : ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal' 4 (by simp)
  have hht : ENNReal.HolderTriple (4 : ℝ≥0∞) (4 : ℝ≥0∞) 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  simpa [sq] using hid4.fun_mul hid4

private lemma var_sq_sub_one_gaussianReal :
    Var[fun x : ℝ ↦ x ^ 2 - 1; gaussianReal 0 1] = 2 := by
  have hint_sq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal]; simp
  have hint_four : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hint_sub : ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
    rw [integral_sub (memLp_sq_gaussianReal.integrable one_le_two) (integrable_const 1),
      hint_sq, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]
  have hae : AEMeasurable (fun x : ℝ ↦ x ^ 2 - 1) (gaussianReal 0 1) := by fun_prop
  rw [variance_of_integral_eq_zero hae hint_sub]
  have hmem4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
    have hid4 : MemLp id 4 (gaussianReal 0 1) := memLp_id_gaussianReal' 4 (by simp)
    have h4 (x : ℝ) : ‖x‖ ^ 4 = x ^ 4 := by
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    exact (hid4.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall h4)
  have hmem2 : Integrable (fun x : ℝ ↦ 2 * x ^ 2) (gaussianReal 0 1) := by
    have hid2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
    exact hid2.integrable_sq.const_mul 2
  calc ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1
      = ∫ x : ℝ, ((x ^ 4 - 2 * x ^ 2) + 1) ∂gaussianReal 0 1 := by
        congr 1 with x; ring
    _ = (∫ x : ℝ, (x ^ 4 - 2 * x ^ 2) ∂gaussianReal 0 1) +
          ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
        integral_add (hmem4.sub hmem2) (integrable_const 1)
    _ = (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 - ∫ x : ℝ, 2 * x ^ 2 ∂gaussianReal 0 1) + 1 := by
        rw [integral_sub hmem4 hmem2, integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ = 3 - 2 * 1 + 1 := by rw [hint_four, integral_const_mul, hint_sq]
    _ = 2 := by norm_num

private lemma covMatrix_posSemidef {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Finite ι]
    (v : Ω → ι → ℝ) (hv : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (v ω)) P) :
    (Matrix.of fun i j ↦ cov[fun ω ↦ v ω i, fun ω ↦ v ω j; P]).PosSemidef := by
  have := Fintype.ofFinite ι
  classical
  have hP : IsProbabilityMeasure P := hv.isProbabilityMeasure
  have hv_mem (i : ι) : MemLp (fun ω ↦ v ω i) 2 P :=
    (hv.map (EuclideanSpace.proj i)).memLp_two
  let covMat : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[fun ω ↦ v ω i, fun ω ↦ v ω j; P]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; simp [covariance_comm]
  · have hcb :
        covarianceBilin (P.map (fun ω ↦ WithLp.toLp 2 (v ω)))
          (WithLp.toLp 2 x) (WithLp.toLp 2 x) =
          star x ⬝ᵥ covMat *ᵥ x := by
      rw [covarianceBilin_apply_pi hv_mem]
      simp only [star_trivial, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum,
        covMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [← hcb]
    exact covarianceBilin_self_nonneg _

private lemma map_toLp_eq_multivariateGaussian {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    (v : Ω → ι → ℝ) (hv : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (v ω)) P)
    (hv_mean : ∀ i, ∫ ω, v ω i ∂P = 0) :
    P.map (fun ω ↦ WithLp.toLp 2 (v ω)) =
      multivariateGaussian 0 (Matrix.of fun i j ↦ cov[fun ω ↦ v ω i, fun ω ↦ v ω j; P]) := by
  have hP : IsProbabilityMeasure P := hv.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (v ω)
  let covMat : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[fun ω ↦ v ω i, fun ω ↦ v ω j; P]
  have hcovMat : covMat.PosSemidef := covMatrix_posSemidef v hv
  have : IsGaussian (P.map Z) := hv.isGaussian_map
  have hmean : (P.map Z)[id] = (multivariateGaussian 0 covMat)[id] := by
    rw [integral_id_multivariateGaussian', integral_map hv.aemeasurable aestronglyMeasurable_id]
    ext i
    have hcoord :
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) (∫ ω, Z ω ∂P) = 0 := by
      dsimp only [Z]
      rw [← ContinuousLinearMap.integral_comp_comm _ hv.integrable]
      exact hv_mean i
    simpa using hcoord
  have hcov : covarianceBilin (P.map Z) = covarianceBilin (multivariateGaussian 0 covMat) := by
    ext x y
    have hv_mem (i : ι) : MemLp (fun ω ↦ v ω i) 2 P :=
      (hv.map (EuclideanSpace.proj i)).memLp_two
    rw [covarianceBilin_apply_pi hv_mem, covarianceBilin_multivariateGaussian hcovMat]
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, covMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hxi : x.ofLp i = x i := rfl
    have hyj : y.ofLp j = y j := rfl
    rw [hxi, hyj]
    ring
  exact IsGaussian.ext hmean hcov

private lemma quadForm_inner_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (z : ι → ℝ) :
    ⟪∑ i, z i • hB.eigenvectorBasis i,
      Matrix.toEuclideanCLM (𝕜 := ℝ) B (∑ i, z i • hB.eigenvectorBasis i)⟫ =
      ∑ i, hB.eigenvalues i * z i ^ 2 := by
  have hBeig (j : ι) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) B (hB.eigenvectorBasis j) =
        hB.eigenvalues j • hB.eigenvectorBasis j := by
    ext k
    rw [Matrix.ofLp_toEuclideanCLM, hB.mulVec_eigenvectorBasis j]
    rfl
  rw [map_sum]
  simp_rw [map_smul, hBeig, smul_smul, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right, orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma quadForm_law_and_variance {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    (v : Ω → ι → ℝ) (hv : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (v ω)) P)
    (hv_mean : ∀ i, ∫ ω, v ω i ∂P = 0) (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    let Q : Ω → ℝ :=
      fun ω ↦ ⟪WithLp.toLp 2 (v ω), Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (v ω))⟫
    ∃ lam : ι → ℝ,
      P.map (fun ω ↦ Q ω - ∫ ω', Q ω' ∂P) =
        (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
          (fun z ↦ ∑ i, lam i * (z i ^ 2 - 1)) ∧
      Var[Q; P] = 2 * ∑ i, lam i ^ 2 := by
  have hP : IsProbabilityMeasure P := hv.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (v ω)
  let covMat : Matrix ι ι ℝ := Matrix.of fun i j ↦ cov[fun ω ↦ v ω i, fun ω ↦ v ω j; P]
  let S_root : Matrix ι ι ℝ := CFC.sqrt covMat
  have hS_herm : S_root.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg covMat)).isHermitian
  let B : Matrix ι ι ℝ := S_root * A * S_root
  have hB : B.IsHermitian := by
    change (S_root * A * S_root)ᴴ = S_root * A * S_root
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_herm.eq, hA.eq, mul_assoc]
  let b := hB.eigenvectorBasis
  let lam := hB.eigenvalues
  let Q : Ω → ℝ := fun ω ↦ ⟪Z ω, Matrix.toEuclideanCLM (𝕜 := ℝ) A (Z ω)⟫
  let q : EuclideanSpace ℝ ι → ℝ := fun u ↦ ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A u⟫
  let qB : EuclideanSpace ℝ ι → ℝ := fun u ↦ ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) B u⟫
  let μ_pi : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  have hqS (u : EuclideanSpace ℝ ι) : q (Matrix.toEuclideanCLM (𝕜 := ℝ) S_root u) = qB u := by
    simp only [q, qB, Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    have hvec : u.ofLp ᵥ* S_root = S_root *ᵥ u.ofLp := by
      ext i
      simp only [Matrix.vecMul_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsji : S_root j i = S_root i j := by simpa using congrFun₂ hS_herm.eq i j
      rw [mul_comm, hsji]
    dsimp only [B]
    calc (S_root *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ (S_root *ᵥ u.ofLp))
        = (S_root *ᵥ u.ofLp) ⬝ᵥ ((A * S_root) *ᵥ u.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = (u.ofLp ᵥ* S_root) ⬝ᵥ ((A * S_root) *ᵥ u.ofLp) := by rw [← hvec]
      _ = u.ofLp ⬝ᵥ (S_root *ᵥ ((A * S_root) *ᵥ u.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = u.ofLp ⬝ᵥ ((S_root * A * S_root) *ᵥ u.ofLp) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hq_cont : Continuous q := by fun_prop
  have hqB_cont : Continuous qB := by fun_prop
  have hS_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      (0 : EuclideanSpace ℝ ι) + Matrix.toEuclideanCLM (𝕜 := ℝ) S_root x) := by fun_prop
  have hbasis_cont : Continuous (fun z : ι → ℝ ↦ ∑ i, z i • b i) := by fun_prop
  have hsum_cont : Continuous (fun z : ι → ℝ ↦ ∑ i, lam i * z i ^ 2) := by fun_prop
  have hQ_meas : AEMeasurable Q P := hq_cont.measurable.comp_aemeasurable hv.aemeasurable
  have hmap_Q : P.map Q = μ_pi.map (fun z ↦ ∑ i, lam i * z i ^ 2) := by
    calc P.map Q
        = (P.map Z).map q :=
          (AEMeasurable.map_map_of_aemeasurable hq_cont.measurable.aemeasurable
            hv.aemeasurable).symm
      _ = (multivariateGaussian 0 covMat).map q := by
          rw [map_toLp_eq_multivariateGaussian v hv hv_mean]
      _ = (stdGaussian (EuclideanSpace ℝ ι)).map qB := by
          rw [multivariateGaussian, Measure.map_map hq_cont.measurable hS_cont.measurable]
          congr 1 with x
          simp only [Function.comp_def, zero_add, hqS]
      _ = (μ_pi.map (fun z ↦ ∑ i, z i • b i)).map qB := by
          rw [stdGaussian_eq_map_pi_orthonormalBasis b]
      _ = μ_pi.map (fun z ↦ ∑ i, lam i * z i ^ 2) := by
          rw [Measure.map_map hqB_cont.measurable hbasis_cont.measurable]
          congr 1 with z
          exact quadForm_inner_eigenvectorBasis hB z
  have hint_Q : ∫ ω, Q ω ∂P = ∑ i, lam i := by
    change ∫ ω, id (Q ω) ∂P = ∑ i, lam i
    rw [← integral_map hQ_meas aestronglyMeasurable_id, hmap_Q,
      integral_map hsum_cont.measurable.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    have hcomp_int (i : ι) : Integrable (fun z : ι → ℝ ↦ lam i * z i ^ 2) μ_pi :=
      ((memLp_sq_gaussianReal.comp_measurePreserving
        (measurePreserving_eval _ i)).integrable one_le_two).const_mul (lam i)
    rw [integral_finsetSum _ (fun i _ ↦ hcomp_int i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq_int : ∫ a : ι → ℝ, a i ^ 2 ∂μ_pi = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 :=
      integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1) (i := i)
        (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    rw [integral_const_mul, hsq_int, TauCeti.Probability.integral_sq_gaussianReal]
    simp
  refine ⟨lam, ?_, ?_⟩
  · have hsub_cont : Continuous (fun x : ℝ ↦ x - ∑ i, lam i) := continuous_sub_right _
    have hsub_map :
        P.map (fun ω ↦ Q ω - ∫ ω', Q ω' ∂P) = (P.map Q).map (· - ∑ i, lam i) := by
      rw [AEMeasurable.map_map_of_aemeasurable hsub_cont.measurable.aemeasurable hQ_meas, hint_Q]
      rfl
    rw [hsub_map, hmap_Q, Measure.map_map hsub_cont.measurable hsum_cont.measurable]
    congr 1 with z
    simp only [Function.comp_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [← variance_id_map hQ_meas, hmap_Q,
      variance_map aestronglyMeasurable_id.aemeasurable hsum_cont.measurable.aemeasurable,
      Function.id_comp]
    have hshift :
        Var[fun z : ι → ℝ ↦ ∑ i, lam i * z i ^ 2; μ_pi] =
          Var[fun z : ι → ℝ ↦ ∑ i, lam i * (z i ^ 2 - 1); μ_pi] := by
      have hmem_sum : MemLp (fun z : ι → ℝ ↦ ∑ i, lam i * (z i ^ 2 - 1)) 2 μ_pi := by
        refine memLp_finsetSum _ fun i _ ↦ ?_
        exact ((memLp_sq_gaussianReal.sub (memLp_const 1)).comp_measurePreserving
          (measurePreserving_eval _ i)).const_mul _
      have heq_add : (fun z : ι → ℝ ↦ ∑ i, lam i * z i ^ 2) =
          fun z : ι → ℝ ↦ (∑ i, lam i) + ∑ i, lam i * (z i ^ 2 - 1) := by
        ext z
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq_add, variance_const_add hmem_sum.aestronglyMeasurable]
    rw [hshift]
    have hX_mem (i : ι) : MemLp (fun x : ℝ ↦ lam i * (x ^ 2 - 1)) 2 (gaussianReal 0 1) :=
      (memLp_sq_gaussianReal.sub (memLp_const 1)).const_mul _
    have hpi := variance_sum_pi hX_mem
    have hsum_fn :
        (∑ i : ι, fun z : ι → ℝ ↦ lam i * (z i ^ 2 - 1)) =
          fun z : ι → ℝ ↦ ∑ i, lam i * (z i ^ 2 - 1) := by
      ext z; simp
    rw [hsum_fn] at hpi
    rw [hpi]
    calc ∑ i : ι, Var[fun x : ℝ ↦ lam i * (x ^ 2 - 1); gaussianReal 0 1]
        = ∑ i : ι, lam i ^ 2 * Var[fun x : ℝ ↦ x ^ 2 - 1; gaussianReal 0 1] := by
          refine Finset.sum_congr rfl fun i _ ↦ variance_const_mul _ _ _
      _ = 2 * ∑ i : ι, lam i ^ 2 := by
          simp_rw [var_sq_sub_one_gaussianReal, ← Finset.sum_mul, mul_comm]

private lemma quadForm_exp_moment_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    (v : Ω → ι → ℝ) (hv : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (v ω)) P)
    (hv_mean : ∀ i, ∫ ω, v ω i ∂P = 0) (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    let Q : Ω → ℝ :=
      fun ω ↦ ⟪WithLp.toLp 2 (v ω), Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (v ω))⟫
    0 < Var[Q; P] →
      ∀ s : ℝ, |s| ≤ 1 / (4 * √(Var[Q; P])) →
        Integrable (fun ω ↦ Real.exp (s * (Q ω - ∫ ω', Q ω' ∂P))) P ∧
        ∫ ω, Real.exp (s * (Q ω - ∫ ω', Q ω' ∂P)) ∂P ≤ Real.exp (s ^ 2 * Var[Q; P]) := by
  have hP : IsProbabilityMeasure P := hv.isProbabilityMeasure
  intro Q hvar_pos s hs
  obtain ⟨lam, hlaw, hvar⟩ := quadForm_law_and_variance v hv hv_mean A hA
  let D : Ω → ℝ := fun ω ↦ Q ω - ∫ ω', Q ω' ∂P
  have hD_meas : AEMeasurable D P := by
    have hq_cont :
        Continuous (fun u : EuclideanSpace ℝ ι ↦ ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A u⟫) := by
      fun_prop
    exact (hq_cont.measurable.comp_aemeasurable hv.aemeasurable).sub_const _
  let μ_pi : Measure (ι → ℝ) := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  let g : (ι → ℝ) → ℝ := fun z ↦ ∑ i, lam i * (z i ^ 2 - 1)
  have hu (i : ι) : |s * lam i| ≤ 1 / 4 := by
    have hlam_sq : lam i ^ 2 ≤ Var[Q; P] := by
      rw [hvar]
      have hsingle : lam i ^ 2 ≤ ∑ j, lam j ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam j)) (Finset.mem_univ i)
      have hsum_nn : 0 ≤ ∑ j, lam j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (lam j)
      linarith
    have hlam_abs : |lam i| ≤ √(Var[Q; P]) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hlam_sq
    have hdenom : 0 < √(Var[Q; P]) := Real.sqrt_pos.mpr hvar_pos
    calc |s * lam i| = |s| * |lam i| := abs_mul s (lam i)
      _ ≤ (1 / (4 * √(Var[Q; P]))) * √(Var[Q; P]) :=
          mul_le_mul hs hlam_abs (abs_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp
  have hfac_int (i : ι) :
      Integrable (fun x : ℝ ↦ Real.exp (s * lam i * (x ^ 2 - 1))) (gaussianReal 0 1) :=
    integrable_exp_mul_sq_sub_one_gaussianReal (hu i)
  have hprod_eq (z : ι → ℝ) :
      Real.exp (s * g z) = ∏ i, Real.exp (s * lam i * (z i ^ 2 - 1)) := by
    simp only [g, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ by ring_nf
  have hg_cont : Continuous g := by fun_prop
  have hg_meas : Measurable g := hg_cont.measurable
  have hexp_meas : Measurable (fun x : ℝ ↦ Real.exp (s * x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hpi_int : Integrable (fun z ↦ Real.exp (s * g z)) μ_pi := by
    simp_rw [hprod_eq]
    exact Integrable.fintype_prod hfac_int
  have hexp_int : Integrable (fun ω ↦ Real.exp (s * D ω)) P := by
    have hmap_int : Integrable (fun x : ℝ ↦ Real.exp (s * x)) (P.map D) := by
      rw [hlaw, integrable_map_measure hexp_meas.aestronglyMeasurable hg_meas.aemeasurable]
      exact hpi_int
    exact (integrable_map_measure hexp_meas.aestronglyMeasurable hD_meas).mp hmap_int
  refine ⟨hexp_int, ?_⟩
  calc ∫ ω, Real.exp (s * D ω) ∂P
      = ∫ x : ℝ, Real.exp (s * x) ∂(P.map D) :=
        (integral_map hD_meas hexp_meas.aestronglyMeasurable).symm
    _ = ∫ z, Real.exp (s * g z) ∂μ_pi := by
        rw [hlaw, integral_map hg_meas.aemeasurable hexp_meas.aestronglyMeasurable]
    _ = ∏ i, ∫ x : ℝ, Real.exp (s * lam i * (x ^ 2 - 1)) ∂gaussianReal 0 1 := by
        simp_rw [hprod_eq]
        exact integral_fintype_prod_eq_prod
          (fun (i : ι) (x : ℝ) ↦ Real.exp (s * lam i * (x ^ 2 - 1)))
    _ ≤ ∏ i, Real.exp (2 * (s * lam i) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          fun i _ ↦ integral_exp_mul_sq_sub_one_gaussianReal_le (hu i)
    _ = Real.exp (∑ i, 2 * (s * lam i) ^ 2) := (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (s ^ 2 * Var[Q; P]) := by
        congr 1
        rw [hvar, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma quadForm_memLp {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    (v : Ω → ι → ℝ) (hv : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (v ω)) P)
    (A : Matrix ι ι ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp
      (fun ω ↦
        ⟪WithLp.toLp 2 (v ω), Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (v ω))⟫)
      p P := by
  have hv_memLp (i : ι) (q : ℝ≥0∞) (hq : q ≠ ∞) : MemLp (fun ω ↦ v ω i) q P :=
    (hv.map (EuclideanSpace.proj i)).memLp hq
  have hprod_memLp (i j : ι) : MemLp (fun ω ↦ A i j * (v ω i * v ω j)) p P := by
    have hp_fin : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
    refine MemLp.const_mul ?_ _
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [memLp_zero_iff_aestronglyMeasurable]
      exact (((hv_memLp i 0 (by simp)).aemeasurable.fun_mul
        (hv_memLp j 0 (by simp)).aemeasurable)).aestronglyMeasurable
    · have hht : ENNReal.HolderTriple (2 * p) (2 * p) p := by
        refine ⟨?_⟩
        rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      exact (hv_memLp i _ hp_fin).fun_mul (hv_memLp j _ hp_fin)
  have hQ_eq :
      (fun ω ↦
        ⟪WithLp.toLp 2 (v ω), Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (v ω))⟫) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, A i j * (v ω i * v ω j) := by
    ext ω
    simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec_apply_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hQ_eq]
  exact memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦ hprod_memLp i j

private lemma quadForm_centered_even_moment_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    (v : Ω → ι → ℝ) (hv : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (v ω)) P)
    (hv_mean : ∀ i, ∫ ω, v ω i ∂P = 0) (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (r : ℕ) (hr : 1 ≤ r) :
    let Q : Ω → ℝ :=
      fun ω ↦ ⟪WithLp.toLp 2 (v ω), Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (v ω))⟫
    ∫ ω, (Q ω - ∫ ω', Q ω' ∂P) ^ (2 * r) ∂P ≤
      2 * Real.exp 1 * ((2 * r).factorial : ℝ) * (4 * √(Var[Q; P])) ^ (2 * r) := by
  have hP : IsProbabilityMeasure P := hv.isProbabilityMeasure
  intro Q
  let D : Ω → ℝ := fun ω ↦ Q ω - ∫ ω', Q ω' ∂P
  have hQ_memLp : MemLp Q ((2 * r : ℕ) : ℝ≥0∞) P :=
    quadForm_memLp v hv A _ (ENNReal.natCast_ne_top _)
  have hD_memLp : MemLp D ((2 * r : ℕ) : ℝ≥0∞) P := hQ_memLp.sub (memLp_const _)
  rcases eq_or_lt_of_le (variance_nonneg Q P) with hvar0 | hvar_pos
  · have hD_sq_int : ∫ ω, D ω ^ 2 ∂P = 0 := by
      rw [← variance_eq_integral (hQ_memLp.aemeasurable)]
      exact hvar0.symm
    have hQ_mem2 : MemLp Q 2 P := quadForm_memLp v hv A 2 (by simp)
    have hD_sq_ae : (fun ω ↦ D ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hQ_mem2.sub (memLp_const _)).integrable_sq).mp hD_sq_int
    have hD_pow_ae : (fun ω ↦ D ω ^ (2 * r)) =ᵐ[P] 0 := by
      filter_upwards [hD_sq_ae] with ω hω
      have h0 : D ω = 0 := by simpa using hω
      simp [h0, show 2 * r ≠ 0 by omega]
    rw [integral_congr_ae hD_pow_ae]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · let s₀ : ℝ := 1 / (4 * √(Var[Q; P]))
    have hs₀_pos : 0 < s₀ := by positivity
    have hpos_m := quadForm_exp_moment_le v hv hv_mean A hA hvar_pos s₀ (by
      rw [abs_of_pos hs₀_pos])
    have hneg_m := quadForm_exp_moment_le v hv hv_mean A hA hvar_pos (-s₀) (by
      rw [abs_neg, abs_of_pos hs₀_pos])
    have hD_pow_int : Integrable (fun ω ↦ D ω ^ (2 * r)) P := by
      have hnorm (ω : Ω) : ‖D ω‖ ^ (2 * r) = D ω ^ (2 * r) := by
        rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
      exact (hD_memLp.integrable_norm_pow (by positivity)).congr (Eventually.of_forall hnorm)
    have hpt (ω : Ω) :
        s₀ ^ (2 * r) * D ω ^ (2 * r) / ((2 * r).factorial : ℝ) ≤
          Real.exp (s₀ * D ω) + Real.exp (-s₀ * D ω) := by
      have h1 := Real.pow_div_factorial_le_exp (s₀ * |D ω|)
        (mul_nonneg hs₀_pos.le (abs_nonneg (D ω))) (2 * r)
      have hpow_eq : (s₀ * |D ω|) ^ (2 * r) = s₀ ^ (2 * r) * D ω ^ (2 * r) := by
        rw [mul_pow, pow_mul |D ω| 2 r, sq_abs, ← pow_mul]
      have hexp_le : Real.exp (s₀ * |D ω|) ≤ Real.exp (s₀ * D ω) + Real.exp (-s₀ * D ω) := by
        rcases le_total 0 (D ω) with h0 | h0
        · rw [abs_of_nonneg h0]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_nonpos h0, mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      rw [hpow_eq] at h1
      exact h1.trans hexp_le
    have hint_mono :
        ∫ ω, (s₀ ^ (2 * r) * D ω ^ (2 * r) / ((2 * r).factorial : ℝ)) ∂P ≤
          ∫ ω, (Real.exp (s₀ * D ω) + Real.exp (-s₀ * D ω)) ∂P :=
      integral_mono ((hD_pow_int.const_mul _).div_const _) (hpos_m.1.add hneg_m.1) hpt
    rw [integral_div, integral_const_mul, integral_add hpos_m.1 hneg_m.1] at hint_mono
    have hexp_var : Real.exp (s₀ ^ 2 * Var[Q; P]) ≤ Real.exp 1 := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : s₀ ^ 2 = 1 / (16 * Var[Q; P]) := by
        dsimp only [s₀]
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hvar_pos.le]
        ring
      have h16 : 1 / (16 * Var[Q; P]) * Var[Q; P] = 1 / 16 := by field_simp
      rw [hsq, h16]
      norm_num
    have hexp_pos : ∫ ω, Real.exp (s₀ * D ω) ∂P ≤ Real.exp 1 := hpos_m.2.trans hexp_var
    have hexp_neg : ∫ ω, Real.exp (-s₀ * D ω) ∂P ≤ Real.exp 1 := by
      have hneg_eq : (-s₀) ^ 2 * Var[Q; P] = s₀ ^ 2 * Var[Q; P] := by ring
      have hneg2 : ∫ ω, Real.exp (-s₀ * D ω) ∂P ≤ Real.exp ((-s₀) ^ 2 * Var[Q; P]) := hneg_m.2
      rw [hneg_eq] at hneg2
      exact hneg2.trans hexp_var
    have hsum_le : s₀ ^ (2 * r) * (∫ ω, D ω ^ (2 * r) ∂P) / ((2 * r).factorial : ℝ) ≤
        2 * Real.exp 1 := by
      have hmono' : s₀ ^ (2 * r) * (∫ ω, D ω ^ (2 * r) ∂P) / ((2 * r).factorial : ℝ) ≤
          ∫ ω, Real.exp (s₀ * D ω) ∂P + ∫ ω, Real.exp (-s₀ * D ω) ∂P := hint_mono
      linarith
    have hfact_pos : (0 : ℝ) < ((2 * r).factorial : ℝ) := by positivity
    have hs₀_inv : (s₀ ^ (2 * r))⁻¹ = (4 * √(Var[Q; P])) ^ (2 * r) := by
      dsimp only [s₀]
      rw [one_div, inv_pow, inv_inv]
    calc ∫ ω, D ω ^ (2 * r) ∂P
        = (s₀ ^ (2 * r))⁻¹ * ((s₀ ^ (2 * r) * (∫ ω, D ω ^ (2 * r) ∂P) /
            ((2 * r).factorial : ℝ)) * ((2 * r).factorial : ℝ)) := by
          field_simp [hs₀_pos.ne', hfact_pos.ne']
      _ ≤ (s₀ ^ (2 * r))⁻¹ * ((2 * Real.exp 1) * ((2 * r).factorial : ℝ)) := by gcongr
      _ = 2 * Real.exp 1 * ((2 * r).factorial : ℝ) * (4 * √(Var[Q; P])) ^ (2 * r) := by
          rw [hs₀_inv]; ring

end GaussianQuadFormMoment

section MeanAndL2

private lemma sum_fin_eq_sum_Icc {N : ℕ} (f : ℕ → ℝ) :
    ∑ j : Fin N, f j.1 = ∑ k ∈ Finset.Icc (1 : ℕ) N, f (k - 1) := by
  refine Finset.sum_bij (fun (j : Fin N) _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_Icc]
    exact ⟨by omega, j.isLt⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    change k - 1 + 1 = k
    omega
  · intro j _; simp

private lemma eLpNorm_two_mul_toReal_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} {r : ℕ} (hr : 1 ≤ r) (hf : MemLp f ((2 * r : ℕ) : ℝ≥0∞) P) :
    (eLpNorm f ((2 * r : ℕ) : ℝ≥0∞) P).toReal ^ (2 * r) = ∫ ω, f ω ^ (2 * r) ∂P := by
  have h2r_pos : 0 < (2 * r : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r)
  have h2r_ne0 : ((2 * r : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * r ≠ 0)
  have h2r_netop : ((2 * r : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hpow (ω : Ω) : ‖f ω‖ ^ (2 * r) = f ω ^ (2 * r) := by
    rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]
  have hint : Integrable (fun ω ↦ f ω ^ (2 * r)) P :=
    (hf.integrable_norm_pow (by positivity)).congr (Eventually.of_forall hpow)
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (2 * r : ℝ) ∂P = ENNReal.ofReal (∫ ω, f ω ^ (2 * r) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω ↦ by change 0 ≤ f ω ^ (2 * r); rw [← hpow]; positivity)]
    congr 1 with ω
    rw [Real.eNorm_eq_ofReal_abs, show (2 * r : ℝ) = ((2 * r : ℕ) : ℝ) by norm_cast,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
      show |f ω| ^ (2 * r) = f ω ^ (2 * r) by rw [pow_mul, sq_abs, ← pow_mul]]
  have hnn : 0 ≤ ∫ ω, f ω ^ (2 * r) ∂P := integral_nonneg fun ω ↦ by rw [← hpow]; positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2r_ne0 h2r_netop hf.aestronglyMeasurable,
    ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat, hlint,
    ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [Nat.cast_mul, Nat.cast_ofNat, one_div]
  rw [inv_mul_cancel₀ h2r_pos.ne', Real.rpow_one]

private lemma integral_weightedQuadraticVar_one_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P) (n : ℕ) :
    ∫ ω, weightedQuadraticVar X 1 1 n ω ∂P ≤
      ∫ ω, weightedQuadraticVar X 1 1 (n + 1) ω ∂P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [integral_weightedQuadraticVar_one hX, integral_weightedQuadraticVar_one hX]
  simp only [one_mul]
  have hcell (k : ℕ) (hk : k ∈ Finset.Icc (1 : ℕ) (2 ^ n)) :
      incrCov X P n n k k ≤
        2 * (incrCov X P (n + 1) (n + 1) (2 * k - 1) (2 * k - 1) +
          incrCov X P (n + 1) (n + 1) (2 * k) (2 * k)) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmem : ∀ t, MemLp (X t) 2 P := fun t ↦ (hX.hasGaussianLaw_eval t).memLp_two
    let a := incrCov X P (n + 1) (n + 1) (2 * k - 1) (2 * k - 1)
    let b := incrCov X P (n + 1) (n + 1) (2 * k - 1) (2 * k)
    let c := incrCov X P (n + 1) (n + 1) (2 * k) (2 * k)
    have hid : incrCov X P n n k k = a + 2 * b + c := by
      rw [incrCov_add_right hmem hk1, incrCov_add_left hmem hk1, incrCov_add_left hmem hk1]
      rw [incrCov_symm X P (n + 1) (n + 1) (2 * k) (2 * k - 1)]
      dsimp only [a, b, c]; ring
    have hcs : b ^ 2 ≤ a * c := incrCov_sq_le hmem (n + 1) (n + 1) (2 * k - 1) (2 * k)
    have ha_nn : 0 ≤ a := incrCov_self_nonneg X P (n + 1) (2 * k - 1)
    have hc_nn : 0 ≤ c := incrCov_self_nonneg X P (n + 1) (2 * k)
    nlinarith [sq_nonneg (a - c)]
  have hsum :
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k ≤
        2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1)), incrCov X P (n + 1) (n + 1) k k := by
    calc ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k
        ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
            (2 * (incrCov X P (n + 1) (n + 1) (2 * k - 1) (2 * k - 1) +
              incrCov X P (n + 1) (n + 1) (2 * k) (2 * k))) :=
          Finset.sum_le_sum hcell
      _ = 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
            (incrCov X P (n + 1) (n + 1) (2 * k - 1) (2 * k - 1) +
              incrCov X P (n + 1) (n + 1) (2 * k) (2 * k)) := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1)),
            incrCov X P (n + 1) (n + 1) k k := by
          rw [pow_succ', sum_Icc_two_mul_eq (fun k ↦ incrCov X P (n + 1) (n + 1) k k)]
  have hpow : (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) * 2 := by
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add (by norm_num), Real.rpow_one]
  calc (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k
      ≤ (2 : ℝ) ^ (n : ℝ) *
          (2 * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1)),
            incrCov X P (n + 1) (n + 1) k k) := by gcongr
    _ = (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ (n + 1)), incrCov X P (n + 1) (n + 1) k k := by
        rw [hpow]; ring

private lemma eLpNorm_weightedQuadraticVar_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (r : ℕ) (hr : 1 ≤ r) (m n : ℕ) :
    let S := weightedQuadraticVar X 1 1
    (eLpNorm (S m - S n) ((2 * r : ℕ) : ℝ≥0∞) P).toReal ≤
      |∫ ω, (S m ω - S n ω) ∂P| +
        (2 * Real.exp 1 * ((2 * r).factorial : ℝ)) ^ (1 / (2 * r : ℝ)) *
          (4 * √(Var[S m - S n; P])) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  intro S
  let ι := Fin (2 ^ m) ⊕ Fin (2 ^ n)
  let t₁ : ι → ℝ≥0 := Sum.elim
    (fun j : Fin (2 ^ m) ↦ ((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m)
    (fun j : Fin (2 ^ n) ↦ ((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)
  let t₂ : ι → ℝ≥0 := Sum.elim
    (fun j : Fin (2 ^ m) ↦ (j.1 : ℝ≥0) / (2 : ℝ≥0) ^ m)
    (fun j : Fin (2 ^ n) ↦ (j.1 : ℝ≥0) / (2 : ℝ≥0) ^ n)
  let c : ι → ℝ := Sum.elim (fun _ : Fin (2 ^ m) ↦ √((2 : ℝ) ^ m))
    (fun _ : Fin (2 ^ n) ↦ √((2 : ℝ) ^ n))
  let w : ι → ℝ := Sum.elim (fun _ : Fin (2 ^ m) ↦ (1 : ℝ)) (fun _ : Fin (2 ^ n) ↦ (-1 : ℝ))
  let v : Ω → ι → ℝ := fun ω i ↦ c i * (X (t₁ i) ω - X (t₂ i) ω)
  have hv_gauss : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (v ω)) P := by
    let I : Finset ℝ≥0 := Finset.univ.image t₁ ∪ Finset.univ.image t₂
    let L : (I → ℝ) →L[ℝ] (ι → ℝ) :=
      { toFun x i :=
          c i * (x ⟨t₁ i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩ -
            x ⟨t₂ i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
        map_add' x y := by ext i; simp only [Pi.add_apply]; ring
        map_smul' a x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hcomp : (fun ω (i : ι) ↦ v ω i) = L ∘ (fun ω (t : I) ↦ X t.1 ω) := by
      ext ω i; simp [L, v]
    have hv_pi : HasGaussianLaw (fun ω (i : ι) ↦ v ω i) P := by
      rw [hcomp]
      exact (hX.hasGaussianLaw I).map L
    exact hv_pi.toLp_pi 2
  have hv_mean (i : ι) : ∫ ω, v ω i ∂P = 0 := by
    have h1 := (hX.hasGaussianLaw_eval (t₁ i)).integrable
    have h2 := (hX.hasGaussianLaw_eval (t₂ i)).integrable
    simp only [v, integral_const_mul, integral_sub h1 h2, hX_mean, sub_self, mul_zero]
  let A : Matrix ι ι ℝ := Matrix.diagonal w
  have hA : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs with h1 h2 <;> simp_all
  have hQ_eq :
      (fun ω ↦ ⟪WithLp.toLp 2 (v ω), Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (v ω))⟫) =
        fun ω ↦ S m ω - S n ω := by
    ext ω
    have hinner :
        ⟪WithLp.toLp 2 (v ω), Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 (v ω))⟫ =
          ∑ i : ι, w i * v ω i ^ 2 := by
      simp only [Matrix.inner_toEuclideanCLM, dotProduct, A, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hterm_m (j : Fin (2 ^ m)) :
        w (Sum.inl j) * v ω (Sum.inl j) ^ 2 =
          (2 : ℝ) ^ m *
            (X (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
              X ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) ^ 2 := by
      simp only [w, v, c, t₁, t₂, Sum.elim_inl, one_mul, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]
    have hterm_n (j : Fin (2 ^ n)) :
        w (Sum.inr j) * v ω (Sum.inr j) ^ 2 =
          -((2 : ℝ) ^ n *
            (X (((j.1 + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
              X ((j.1 : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ^ 2) := by
      simp only [w, v, c, t₁, t₂, Sum.elim_inr, neg_one_mul, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    have hm_sum :
        ∑ j : Fin (2 ^ m), w (Sum.inl j) * v ω (Sum.inl j) ^ 2 =
          (2 : ℝ) ^ m * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m),
            (X ((k : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
              X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) ^ 2 := by
      simp_rw [hterm_m, ← Finset.mul_sum]
      rw [sum_fin_eq_sum_Icc (fun i ↦
        (X (((i + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
          X ((i : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) ^ 2)]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
    have hn_sum :
        ∑ j : Fin (2 ^ n), w (Sum.inr j) * v ω (Sum.inr j) ^ 2 =
          -((2 : ℝ) ^ n * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
            (X ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
              X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ^ 2) := by
      simp_rw [hterm_n, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [sum_fin_eq_sum_Icc (fun i ↦
        (X (((i + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
          X ((i : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ^ 2)]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
    rw [hinner, Fintype.sum_sum_type, hm_sum, hn_sum]
    simp only [S, weightedQuadraticVar_apply, one_mul, mul_one, Real.rpow_natCast]
    ring
  have hmom := quadForm_centered_even_moment_le v hv_gauss hv_mean A hA r hr
  dsimp only at hmom
  have hmom' :
      ∫ ω, (S m ω - S n ω - ∫ ω', (S m ω' - S n ω') ∂P) ^ (2 * r) ∂P ≤
        2 * Real.exp 1 * ((2 * r).factorial : ℝ) * (4 * √(Var[S m - S n; P])) ^ (2 * r) := by
    simpa only [congrFun hQ_eq, ← Pi.sub_def] using hmom
  let D : Ω → ℝ := fun ω ↦ (S m ω - S n ω) - ∫ ω', (S m ω' - S n ω') ∂P
  let C_r : ℝ := (2 * Real.exp 1 * ((2 * r).factorial : ℝ)) ^ (1 / (2 * r : ℝ))
  have hSm : MemLp (S m) ((2 * r : ℕ) : ℝ≥0∞) P :=
    memLp_weightedQuadraticVar_of_ne_top hX 1 1 m (ENNReal.natCast_ne_top _)
  have hSn : MemLp (S n) ((2 * r : ℕ) : ℝ≥0∞) P :=
    memLp_weightedQuadraticVar_of_ne_top hX 1 1 n (ENNReal.natCast_ne_top _)
  have hD_mem : MemLp D ((2 * r : ℕ) : ℝ≥0∞) P := (hSm.sub hSn).sub (memLp_const _)
  have hD_eLp :
      (eLpNorm D ((2 * r : ℕ) : ℝ≥0∞) P).toReal ≤ C_r * (4 * √(Var[S m - S n; P])) := by
    have h2r_pos : (0 : ℝ) < 2 * r := by exact_mod_cast (by omega : 0 < 2 * r)
    have hpow_le :
        (eLpNorm D ((2 * r : ℕ) : ℝ≥0∞) P).toReal ^ (2 * r) ≤
          (C_r * (4 * √(Var[S m - S n; P]))) ^ (2 * r) := by
      rw [eLpNorm_two_mul_toReal_pow hr hD_mem, mul_pow]
      have hCpow : C_r ^ (2 * r) = 2 * Real.exp 1 * ((2 * r).factorial : ℝ) := by
        dsimp only [C_r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        simp only [Nat.cast_mul, Nat.cast_ofNat, one_div]
        rw [inv_mul_cancel₀ h2r_pos.ne', Real.rpow_one]
      rw [hCpow]
      exact hmom'
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le
  have htri :
      eLpNorm (S m - S n) ((2 * r : ℕ) : ℝ≥0∞) P ≤
        eLpNorm D ((2 * r : ℕ) : ℝ≥0∞) P +
          eLpNorm (fun _ : Ω ↦ ∫ ω', (S m ω' - S n ω') ∂P) ((2 * r : ℕ) : ℝ≥0∞) P := by
    have hdecomp : S m - S n = D + fun _ : Ω ↦ ∫ ω', (S m ω' - S n ω') ∂P := by
      ext ω; simp [D]
    have h1le : (1 : ℝ≥0∞) ≤ ((2 * r : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : 1 ≤ 2 * r)
    rw [hdecomp]
    exact eLpNorm_add_le h1le
  have hconst_eLp :
      eLpNorm (fun _ : Ω ↦ ∫ ω', (S m ω' - S n ω') ∂P) ((2 * r : ℕ) : ℝ≥0∞) P =
        ENNReal.ofReal |∫ ω', (S m ω' - S n ω') ∂P| := by
    have hne0 : ((2 * r : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * r ≠ 0)
    have hnetop : ((2 * r : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [eLpNorm_const' _ hne0 hnetop, measure_univ, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal_abs]
  have htoReal :
      (eLpNorm (S m - S n) ((2 * r : ℕ) : ℝ≥0∞) P).toReal ≤
        (eLpNorm D ((2 * r : ℕ) : ℝ≥0∞) P).toReal + |∫ ω', (S m ω' - S n ω') ∂P| := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hD_mem.eLpNorm_ne_top, (memLp_const _).eLpNorm_ne_top⟩) htri
    rwa [ENNReal.toReal_add hD_mem.eLpNorm_ne_top (memLp_const _).eLpNorm_ne_top,
      hconst_eLp, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
  linarith

end MeanAndL2

section MainPropositions

/-- Unconditional `L^p` convergence (for all finite `p ≥ 1`) of `weightedQuadraticVar X 1 1 n`
for any centered Gaussian process with uniformly bounded expected dyadic quadratic variation. -/
theorem prop_lp_convergence_unconditional_ennreal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hBdd : ∃ M : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k ≤ M) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        MemLp Y p P ∧
        Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar X 1 1 n - Y) p P) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let S := weightedQuadraticVar X 1 1
  obtain ⟨M, hM⟩ := hBdd
  let μ : ℕ → ℝ := fun n ↦ ∫ ω, S n ω ∂P
  have hμ_mono : Monotone μ :=
    monotone_nat_of_le_succ fun n ↦ integral_weightedQuadraticVar_one_mono hX n
  have hμ_bdd : BddAbove (Set.range μ) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [μ, S]
    rw [integral_weightedQuadraticVar_one hX]
    simpa only [one_mul] using hM n
  have hμ_cauchy : CauchySeq μ := (tendsto_atTop_ciSup hμ_mono hμ_bdd).cauchySeq
  have hmem2 : ∀ t, MemLp (X t) 2 P := fun t ↦ (hX.hasGaussianLaw_eval t).memLp_two
  obtain ⟨b, _, _, hb_lim⟩ := exists_tendsto_doubleIncrCovSum hmem2 ⟨M, hM⟩
  have hvar_sub_lim :
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Var[S m - S n; P] < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := hb_lim (δ / 8) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hSm : MemLp (S m) 2 P := memLp_weightedQuadraticVar hX 1 1 m
    have hSn : MemLp (S n) 2 P := memLp_weightedQuadraticVar hX 1 1 n
    have hvar_eq : Var[S m - S n; P] = Var[S m; P] - 2 * cov[S m, S n; P] + Var[S n; P] :=
      variance_sub hSm hSn
    have hpow_eq (k : ℕ) : (2 : ℝ) * 1 * (k : ℝ) = ((k + k : ℕ) : ℝ) := by push_cast; ring
    have hvm : Var[S m; P] = 2 * doubleIncrCovSum X P m m := by
      rw [variance_weightedQuadraticVar_one hX hX_mean, doubleIncrCovSum_apply, hpow_eq m,
        mul_assoc]
    have hvn : Var[S n; P] = 2 * doubleIncrCovSum X P n n := by
      rw [variance_weightedQuadraticVar_one hX hX_mean, doubleIncrCovSum_apply, hpow_eq n,
        mul_assoc]
    have hcmn : cov[S m, S n; P] = 2 * doubleIncrCovSum X P m n := by
      rw [cov_weightedQuadraticVar_one hX hX_mean, doubleIncrCovSum_apply,
        show (1 : ℝ) * (m : ℝ) + 1 * (n : ℝ) = ((m + n : ℕ) : ℝ) by push_cast; ring, mul_assoc]
    have hmm := abs_lt.mp (hN m hm m hm)
    have hnn := abs_lt.mp (hN n hn n hn)
    have hmn := abs_lt.mp (hN m hm n hn)
    linarith
  have hcauchy_r (r : ℕ) (hr : 1 ≤ r) :
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        (eLpNorm (S m - S n) ((2 * r : ℕ) : ℝ≥0∞) P).toReal < ε := by
    intro ε hε
    let C_r : ℝ := (2 * Real.exp 1 * ((2 * r).factorial : ℝ)) ^ (1 / (2 * r : ℝ))
    have hC_pos : 0 < C_r := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hμ_cauchy (ε / 2) (half_pos hε)
    let δ : ℝ := (ε / (8 * C_r + 1)) ^ 2
    have hδ : 0 < δ := by positivity
    obtain ⟨N₂, hN₂⟩ := hvar_sub_lim δ hδ
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hmean_lt : |∫ ω, (S m ω - S n ω) ∂P| < ε / 2 := by
      rw [integral_sub (integrable_weightedQuadraticVar hX 1 1 m)
        (integrable_weightedQuadraticVar hX 1 1 n)]
      exact hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have hvar_lt : Var[S m - S n; P] < δ :=
      hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    have hsqrt_lt : √(Var[S m - S n; P]) < ε / (8 * C_r + 1) := by
      calc √(Var[S m - S n; P])
          < √δ := Real.sqrt_lt_sqrt (variance_nonneg _ _) hvar_lt
        _ = ε / (8 * C_r + 1) := Real.sqrt_sq (by positivity)
    have hterm2_lt : C_r * (4 * √(Var[S m - S n; P])) < ε / 2 := by
      have hmul : C_r * (4 * √(Var[S m - S n; P])) < (4 * C_r) * (ε / (8 * C_r + 1)) := by
        nlinarith [hC_pos, hsqrt_lt]
      have hhalf : (4 * C_r) * (ε / (8 * C_r + 1)) < ε / 2 := by
        have hden : 0 < 8 * C_r + 1 := by positivity
        rw [mul_div_assoc', div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        nlinarith [hε]
      exact hmul.trans hhalf
    have hbound := eLpNorm_weightedQuadraticVar_sub_le hX hX_mean r hr m n
    dsimp only [S] at hbound
    linarith
  have hlim_r (r : ℕ) (hr : 1 ≤ r) :
      ∃ Y_r : Lp ℝ ((2 * r : ℕ) : ℝ≥0∞) P,
        Tendsto (fun n ↦ eLpNorm (S n - ⇑Y_r) ((2 * r : ℕ) : ℝ≥0∞) P) atTop (𝓝 0) := by
    have : Fact ((1 : ℝ≥0∞) ≤ ((2 * r : ℕ) : ℝ≥0∞)) :=
      ⟨by exact_mod_cast (by omega : 1 ≤ 2 * r)⟩
    let f : ℕ → Lp ℝ ((2 * r : ℕ) : ℝ≥0∞) P :=
      fun n ↦ (memLp_weightedQuadraticVar_of_ne_top hX 1 1 n (ENNReal.natCast_ne_top _)).toLp (S n)
    have hf_cauchy : CauchySeq f := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_r r hr ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Lp.dist_def]
      have hcongr :
          eLpNorm (⇑(f m) - ⇑(f n)) ((2 * r : ℕ) : ℝ≥0∞) P =
            eLpNorm (S m - S n) ((2 * r : ℕ) : ℝ≥0∞) P := by
        refine eLpNorm_congr_ae ?_
        filter_upwards
          [(memLp_weightedQuadraticVar_of_ne_top hX 1 1 m (ENNReal.natCast_ne_top _)).coeFn_toLp,
           (memLp_weightedQuadraticVar_of_ne_top hX 1 1 n (ENNReal.natCast_ne_top _)).coeFn_toLp]
          with ω hmω hnω
        simp only [Pi.sub_apply] at hmω hnω ⊢
        rw [hmω, hnω]
      rw [hcongr]
      exact hN m hm n hn
    obtain ⟨Y_r, hY_r⟩ := cauchySeq_tendsto_of_complete hf_cauchy
    refine ⟨Y_r, ?_⟩
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hY_r
    refine hY_r.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards
      [(memLp_weightedQuadraticVar_of_ne_top hX 1 1 n (ENNReal.natCast_ne_top _)).coeFn_toLp]
      with ω hω
    simp only [Pi.sub_apply]
    rw [hω]
  obtain ⟨Y₂, hY₂⟩ := hlim_r 1 le_rfl
  let Y : Ω → ℝ := ⇑Y₂
  have hY_ae : AEMeasurable Y P := (Lp.aestronglyMeasurable Y₂).aemeasurable
  have hY_r_all (r : ℕ) (hr : 1 ≤ r) :
      MemLp Y ((2 * r : ℕ) : ℝ≥0∞) P ∧
      Tendsto (fun n ↦ eLpNorm (S n - Y) ((2 * r : ℕ) : ℝ≥0∞) P) atTop (𝓝 0) := by
    obtain ⟨Y_r, hY_r⟩ := hlim_r r hr
    have h2le : (2 : ℝ≥0∞) ≤ ((2 * r : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 2 ≤ 2 * r)
    have heq_ae : ⇑Y_r =ᵐ[P] Y := by
      have hzero : eLpNorm (Y - ⇑Y_r) 2 P = 0 := by
        have htri (n : ℕ) :
            eLpNorm (Y - ⇑Y_r) 2 P ≤
              eLpNorm (Y - S n) 2 P + eLpNorm (S n - ⇑Y_r) ((2 * r : ℕ) : ℝ≥0∞) P := by
          have hadd : Y - ⇑Y_r = (Y - S n) + (S n - ⇑Y_r) := by ext ω; simp
          have h1 :
              eLpNorm (Y - ⇑Y_r) 2 P ≤ eLpNorm (Y - S n) 2 P + eLpNorm (S n - ⇑Y_r) 2 P := by
            rw [hadd]
            exact eLpNorm_add_le one_le_two
          exact h1.trans (add_le_add le_rfl (eLpNorm_le_eLpNorm_of_exponent_le h2le))
        have h_neg (n : ℕ) : eLpNorm (Y - S n) 2 P = eLpNorm (S n - Y) 2 P := by
          rw [show Y - S n = -(S n - Y) by ext ω; simp, eLpNorm_neg]
        simp_rw [h_neg] at htri
        have htend :
            Tendsto (fun n ↦ eLpNorm (S n - Y) 2 P +
              eLpNorm (S n - ⇑Y_r) ((2 * r : ℕ) : ℝ≥0∞) P) atTop (𝓝 (0 + 0)) := by
          simpa using hY₂.add hY_r
        rw [add_zero] at htend
        exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend htri) zero_le
      have hsub_ae : Y - ⇑Y_r =ᵐ[P] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp hzero
      filter_upwards [hsub_ae] with ω hω
      exact (sub_eq_zero.mp hω).symm
    refine ⟨(Lp.memLp Y_r).ae_eq heq_ae, hY_r.congr fun n ↦ eLpNorm_congr_ae ?_⟩
    filter_upwards [heq_ae] with ω hω
    simp only [Pi.sub_apply, hω]
  refine ⟨Y, hY_ae, fun p hp1 hptop ↦ ?_⟩
  let r : ℕ := Nat.ceil p.toReal + 1
  have hr : 1 ≤ r := by omega
  have hle : p ≤ ((2 * r : ℕ) : ℝ≥0∞) := by
    have hceil : p.toReal ≤ (r : ℝ) :=
      (Nat.le_ceil p.toReal).trans (by exact_mod_cast (by omega : Nat.ceil p.toReal ≤ r))
    have h2r_real : p.toReal ≤ ((2 * r : ℕ) : ℝ) :=
      hceil.trans (by exact_mod_cast (by omega : r ≤ 2 * r))
    calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hptop).symm
      _ ≤ ENNReal.ofReal ((2 * r : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal h2r_real
      _ = ((2 * r : ℕ) : ℝ≥0∞) := by simp
  obtain ⟨hY_mem, hY_lim⟩ := hY_r_all r hr
  refine ⟨hY_mem.mono_exponent hle, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hY_lim
    (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hle)

/-- Unconditional `L^p` convergence for all `p ∈ (1, ∞)` of `weightedQuadraticVar X 1 1 n` for
any centered Gaussian process with uniformly bounded expected dyadic quadratic variation. -/
theorem prop_lp_convergence_unconditional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hBdd : ∃ M : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k ≤ M) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧
      ∀ p : ℝ, 1 < p →
        MemLp Y (ENNReal.ofReal p) P ∧
        Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar X 1 1 n - Y) (ENNReal.ofReal p) P)
          atTop (𝓝 0) := by
  obtain ⟨Y, hY_ae, hY_all⟩ := prop_lp_convergence_unconditional_ennreal hX hX_mean hBdd
  refine ⟨Y, hY_ae, fun p hp ↦ ?_⟩
  exact hY_all (ENNReal.ofReal p) (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top

private lemma tendsto_variance_of_tendsto_eLpNorm_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hS : ∀ n, MemLp (S n) 2 P) (hY : MemLp Y 2 P)
    (hLim : Tendsto (fun n ↦ eLpNorm (S n - Y) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Var[S n; P]) atTop (𝓝 Var[Y; P]) := by
  let f : ℕ → Lp ℝ 2 P := fun n ↦ (hS n).toLp (S n)
  let g : Lp ℝ 2 P := hY.toLp Y
  have hLp : Tendsto f atTop (𝓝 g) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S hS Y hY).mpr hLim
  have hnorm_sq : Tendsto (fun n ↦ ‖f n‖ ^ 2) atTop (𝓝 (‖g‖ ^ 2)) :=
    (hLp.norm).pow 2
  have hsq_eq (u : Ω → ℝ) (hu : MemLp u 2 P) : ‖hu.toLp u‖ ^ 2 = ∫ ω, u ω ^ 2 ∂P := by
    rw [Lp.norm_toLp]
    simpa using eLpNorm_two_mul_toReal_pow (r := 1) le_rfl (by simpa using hu)
  have hsq_lim : Tendsto (fun n ↦ ∫ ω, S n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, Y ω ^ 2 ∂P)) := by
    refine hnorm_sq.congr' (Eventually.of_forall fun n ↦ hsq_eq (S n) (hS n)) |>.trans ?_
    rw [hsq_eq Y hY]
  have h2_toReal : Tendsto (fun n ↦ (eLpNorm (S n - Y) 2 P).toReal) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hLim
  have hmean_diff (n : ℕ) :
      |∫ ω, S n ω ∂P - ∫ ω, Y ω ∂P| ≤ (eLpNorm (S n - Y) 2 P).toReal := by
    have hint : Integrable (S n - Y) P := ((hS n).sub hY).integrable one_le_two
    rw [← integral_sub ((hS n).integrable one_le_two) (hY.integrable one_le_two)]
    change |∫ ω, (S n - Y) ω ∂P| ≤ (eLpNorm (S n - Y) 2 P).toReal
    have h1 : |∫ ω, (S n - Y) ω ∂P| ≤ ∫ ω, ‖(S n - Y) ω‖ ∂P := by
      simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs
    have h2 : ∫ ω, ‖(S n - Y) ω‖ ∂P = (eLpNorm (S n - Y) 1 P).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h3 : (eLpNorm (S n - Y) 1 P).toReal ≤ (eLpNorm (S n - Y) 2 P).toReal :=
      ENNReal.toReal_mono ((hS n).sub hY).eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    linarith
  have hmean_lim : Tendsto (fun n ↦ ∫ ω, S n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h2_toReal
    simpa only [Real.norm_eq_abs] using hmean_diff n
  have hvar_eq (u : Ω → ℝ) (hu : MemLp u 2 P) : Var[u; P] = ∫ ω, u ω ^ 2 ∂P - (∫ ω, u ω ∂P) ^ 2 :=
    variance_eq_sub hu
  simp_rw [fun n ↦ hvar_eq (S n) (hS n), hvar_eq Y hY]
  exact hsq_lim.sub (hmean_lim.pow 2)

/-- `L^p` convergence to a non-constant limit (with strictly positive variance) for all
`p ∈ (1, ∞)` of `weightedQuadraticVar X 1 1 n` for a centered Gaussian process with uniformly
bounded expected dyadic variation and at least one non-degenerate dyadic increment variance. -/
theorem prop_lp_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hBdd : ∃ M : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k ≤ M)
    (hPos : ∃ n₀ : ℕ, ∃ k₀ ∈ Finset.Icc (1 : ℕ) (2 ^ n₀), 0 < incrCov X P n₀ n₀ k₀ k₀) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧
      0 < Var[Y; P] ∧
      (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
      ∀ p : ℝ, 1 < p →
        MemLp Y (ENNReal.ofReal p) P ∧
        Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar X 1 1 n - Y) (ENNReal.ofReal p) P)
          atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨Y, hY_ae, hY_all⟩ := prop_lp_convergence_unconditional_ennreal hX hX_mean hBdd
  obtain ⟨hY2, hLim2⟩ := hY_all 2 (by norm_num) (by simp)
  have hvar_lim : Tendsto (fun n ↦ Var[weightedQuadraticVar X 1 1 n; P]) atTop (𝓝 Var[Y; P]) :=
    tendsto_variance_of_tendsto_eLpNorm_two
      (fun n ↦ memLp_weightedQuadraticVar hX 1 1 n) hY2 hLim2
  obtain ⟨n₀, k₀, hk₀, hk₀_pos⟩ := hPos
  have hmem2 : ∀ t, MemLp (X t) 2 P := fun t ↦ (hX.hasGaussianLaw_eval t).memLp_two
  have hvar_n₀_pos : 0 < Var[weightedQuadraticVar X 1 1 n₀; P] := by
    rw [variance_weightedQuadraticVar_one hX hX_mean]
    have hterm : incrCov X P n₀ n₀ k₀ k₀ ^ 2 ≤
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ n₀),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n₀), incrCov X P n₀ n₀ j k ^ 2 := by
      refine Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) hk₀
        |>.trans' (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) hk₀)
    have hsq_pos : 0 < incrCov X P n₀ n₀ k₀ k₀ ^ 2 := sq_pos_of_pos hk₀_pos
    have hpow_pos : 0 < 2 * (2 : ℝ) ^ (2 * 1 * (n₀ : ℝ)) := by positivity
    exact mul_pos hpow_pos (lt_of_lt_of_le hsq_pos hterm)
  have hvar_mono : ∀ n ≥ n₀,
      Var[weightedQuadraticVar X 1 1 n₀; P] ≤ Var[weightedQuadraticVar X 1 1 n; P] := by
    intro n hn
    rw [variance_weightedQuadraticVar_one hX hX_mean,
      variance_weightedQuadraticVar_one hX hX_mean]
    have h1 := doubleIncrCovSum_mono hmem2 hn hn
    simp only [doubleIncrCovSum_apply] at h1
    have hpow_eq (k : ℕ) : (2 : ℝ) * 1 * (k : ℝ) = ((k + k : ℕ) : ℝ) := by push_cast; ring
    rw [hpow_eq n₀, hpow_eq n, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hvar_le_Y : Var[weightedQuadraticVar X 1 1 n₀; P] ≤ Var[Y; P] :=
    ge_of_tendsto hvar_lim (eventually_atTop.mpr ⟨n₀, hvar_mono⟩)
  have hvar_Y_pos : 0 < Var[Y; P] := lt_of_lt_of_le hvar_n₀_pos hvar_le_Y
  have hnonconst : ∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c) := by
    intro c hc
    have hv0 : Var[Y; P] = 0 := by
      rw [variance_congr hc, ← covariance_self aemeasurable_const, covariance_const_left]
    linarith
  refine ⟨Y, hY_ae, hvar_Y_pos, hnonconst, fun p hp ↦
    hY_all (ENNReal.ofReal p) (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top⟩

/-- `L^p` convergence to a non-constant limit when the coarse variance `incrCov X P 0 0 1 1` is
strictly positive. -/
theorem prop_lp_convergence_of_var_zero_one_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hBdd : ∃ M : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k ≤ M)
    (hPos : 0 < incrCov X P 0 0 1 1) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧
      0 < Var[Y; P] ∧
      (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
      ∀ p : ℝ, 1 < p →
        MemLp Y (ENNReal.ofReal p) P ∧
        Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar X 1 1 n - Y) (ENNReal.ofReal p) P)
          atTop (𝓝 0) :=
  prop_lp_convergence hX hX_mean hBdd ⟨0, 1, by simp, hPos⟩

/-- Counterexample showing that a centered Gaussian process with uniformly bounded expected dyadic
quadratic variation can have identically zero weighted quadratic variation (so every `L^p` limit
is `P`-a.s. constant): the constant standard Gaussian process `X(t, ω) = ω` on
`(ℝ, gaussianReal 0 1)`. -/
theorem prop_lp_counterexample_const_process :
    IsGaussianProcess (fun (_ : ℝ≥0) (ω : ℝ) ↦ ω) (gaussianReal 0 1) ∧
    (∀ t : ℝ≥0, ∫ ω : ℝ, (fun (_ : ℝ≥0) (ω : ℝ) ↦ ω) t ω ∂(gaussianReal 0 1) = 0) ∧
    (∃ M : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          incrCov (fun (_ : ℝ≥0) (ω : ℝ) ↦ ω) (gaussianReal 0 1) n n k k ≤ M) ∧
    (∀ p : ℝ, 1 < p → ∀ Y : ℝ → ℝ,
      Tendsto (fun n ↦
        eLpNorm (weightedQuadraticVar (fun (_ : ℝ≥0) (ω : ℝ) ↦ ω) 1 1 n - Y)
          (ENNReal.ofReal p) (gaussianReal 0 1)) atTop (𝓝 0) →
      Y =ᵐ[gaussianReal 0 1] fun _ ↦ (0 : ℝ)) := by
  let X : ℝ≥0 → ℝ → ℝ := fun _ ω ↦ ω
  let P : Measure ℝ := gaussianReal 0 1
  have hgauss : IsGaussianProcess X P := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    have hcomp : (fun ω ↦ I.restrict (fun x ↦ X x ω)) = L ∘ id := by ext ω t; rfl
    rw [hcomp]
    exact IsGaussian.hasGaussianLaw_id.map L
  have hmean : ∀ t : ℝ≥0, ∫ ω : ℝ, X t ω ∂P = 0 := fun _ ↦ integral_id_gaussianReal
  have hbdd : ∃ M : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k ≤ M :=
    ⟨0, fun n ↦ by simp [X]⟩
  refine ⟨hgauss, hmean, hbdd, fun p hp Y hlim ↦ ?_⟩
  have hS0 (n : ℕ) : weightedQuadraticVar X 1 1 n = 0 := by
    ext ω; simp [weightedQuadraticVar_apply, X]
  have heq : (fun n ↦ eLpNorm (weightedQuadraticVar X 1 1 n - Y) (ENNReal.ofReal p) P) =
      fun _ ↦ eLpNorm Y (ENNReal.ofReal p) P := by
    ext n
    rw [hS0 n, zero_sub, eLpNorm_neg]
  rw [heq, tendsto_const_nhds_iff] at hlim
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  exact (eLpNorm_eq_zero_iff hp0).mp hlim

end MainPropositions

section DyadicLawTransfer

private lemma covariance_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  exact integral_congr_ae (hf.mp (hg.mono fun _ hωg hωf ↦ by dsimp; rw [hωf, hωg]))

private lemma isGaussianProcess_precomp {T₁ T₂ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : T₂ → Ω → ℝ} (hX : IsGaussianProcess X P) (f : T₁ → T₂) :
    IsGaussianProcess (fun t ↦ X (f t)) P := by
  have := hX.isProbabilityMeasure
  refine ⟨fun I ↦ ?_⟩
  classical
  let J : Finset T₂ := I.image f
  let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun x i := x ⟨f i.1, Finset.mem_image_of_mem f i.2⟩
      map_add' x y := by ext i; rfl
      map_smul' a x := by ext i; rfl }
  have hcomp : (fun ω ↦ I.restrict (fun t ↦ X (f t) ω)) =
      L ∘ (fun ω ↦ J.restrict (fun s ↦ X s ω)) := by ext ω i; rfl
  rw [hcomp]
  exact (hX.hasGaussianLaw J).map L

/-- Almost-sure divergence of `weightedQuadraticVar` transfers across any two centered Gaussian
processes sharing the same covariance kernel `K`, with no sample-path continuity hypothesis on
`X`. -/
theorem tendsto_atTop_ae_weightedQuadraticVar_of_cov_eq
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : ℝ≥0 → Ω₁ → ℝ} {Y : ℝ≥0 → Ω₂ → ℝ} {K : ℝ≥0 → ℝ≥0 → ℝ}
    (hX_gp : IsGaussianProcess X P₁) (hX_mean : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hX_cov : ∀ s t, cov[X s, X t; P₁] = K s t)
    (hY_gp : IsGaussianProcess Y P₂) (hY_mean : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hY_cov : ∀ s t, cov[Y s, Y t; P₂] = K s t)
    {T : ℝ≥0} {α : ℝ}
    (hY_div : ∀ᵐ ω ∂P₂, Tendsto (fun n : ℕ ↦ weightedQuadraticVar Y T α n ω) atTop atTop) :
    ∀ᵐ ω ∂P₁, Tendsto (fun n : ℕ ↦ weightedQuadraticVar X T α n ω) atTop atTop := by
  have := hX_gp.isProbabilityMeasure
  have := hY_gp.isProbabilityMeasure
  let idx : ℕ × ℕ → ℝ≥0 := fun p ↦ ((p.2 : ℝ≥0) * T) / (2 : ℝ≥0) ^ p.1
  let X' : ℕ × ℕ → Ω₁ → ℝ := fun p ↦ (hX_gp.aemeasurable (idx p)).mk (X (idx p))
  let Y' : ℕ × ℕ → Ω₂ → ℝ := fun p ↦ (hY_gp.aemeasurable (idx p)).mk (Y (idx p))
  have hX'_meas : ∀ p, Measurable (X' p) := fun p ↦ (hX_gp.aemeasurable (idx p)).measurable_mk
  have hY'_meas : ∀ p, Measurable (Y' p) := fun p ↦ (hY_gp.aemeasurable (idx p)).measurable_mk
  have hX'_eq : ∀ p, X' p =ᵐ[P₁] X (idx p) := fun p ↦
    (hX_gp.aemeasurable (idx p)).ae_eq_mk.symm
  have hY'_eq : ∀ p, Y' p =ᵐ[P₂] Y (idx p) := fun p ↦
    (hY_gp.aemeasurable (idx p)).ae_eq_mk.symm
  have hX'_gp : IsGaussianProcess X' P₁ :=
    (isGaussianProcess_precomp hX_gp idx).congr fun p ↦ (hX'_eq p).symm
  have hY'_gp : IsGaussianProcess Y' P₂ :=
    (isGaussianProcess_precomp hY_gp idx).congr fun p ↦ (hY'_eq p).symm
  have hX'_mean : ∀ p, ∫ ω, X' p ω ∂P₁ = 0 := fun p ↦ by
    rw [integral_congr_ae (hX'_eq p), hX_mean (idx p)]
  have hY'_mean : ∀ p, ∫ ω, Y' p ω ∂P₂ = 0 := fun p ↦ by
    rw [integral_congr_ae (hY'_eq p), hY_mean (idx p)]
  have hX'_cov : ∀ p q, cov[X' p, X' q; P₁] = K (idx p) (idx q) := fun p q ↦ by
    rw [covariance_ae_eq (hX'_eq p) (hX'_eq q), hX_cov (idx p) (idx q)]
  have hY'_cov : ∀ p q, cov[Y' p, Y' q; P₂] = K (idx p) (idx q) := fun p q ↦ by
    rw [covariance_ae_eq (hY'_eq p) (hY'_eq q), hY_cov (idx p) (idx q)]
  obtain ⟨_, hmap1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    hX'_meas hX'_gp hX'_mean hX'_cov
  obtain ⟨_, hmap2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    hY'_meas hY'_gp hY'_mean hY'_cov
  have hmap : P₁.map (fun ω p ↦ X' p ω) = P₂.map (fun ω p ↦ Y' p ω) := hmap1.trans hmap2.symm
  let S_path : ℕ → (ℕ × ℕ → ℝ) → ℝ := fun n f ↦
    (2 : ℝ) ^ (α * (n : ℝ)) *
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (f (n, k) - f (n, k - 1)) ^ 2
  have hS_meas : ∀ n, Measurable (S_path n) := fun n ↦
    (Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply (n, k)).sub (measurable_pi_apply (n, k - 1))).pow_const 2).const_mul _
  let E : Set (ℕ × ℕ → ℝ) :=
    ⋂ M : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (S_path n) ⁻¹' Ici (M : ℝ)
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_Ici.preimage (hS_meas n)
  have hE_iff (f : ℕ × ℕ → ℝ) : f ∈ E ↔ Tendsto (fun n ↦ S_path n f) atTop atTop := by
    simp only [E, mem_iInter, mem_iUnion, mem_preimage, mem_Ici, tendsto_atTop_atTop]
    constructor
    · intro h b
      obtain ⟨M, hM⟩ := exists_nat_ge b
      obtain ⟨N, hN⟩ := h M
      exact ⟨N, fun n hn ↦ hM.trans (hN n hn)⟩
    · intro h M
      exact h (M : ℝ)
  have hX_ae_all : ∀ᵐ ω ∂P₁, ∀ p : ℕ × ℕ, X' p ω = X (idx p) ω := ae_all_iff.mpr hX'_eq
  have hY_ae_all : ∀ᵐ ω ∂P₂, ∀ p : ℕ × ℕ, Y' p ω = Y (idx p) ω := ae_all_iff.mpr hY'_eq
  have hY_mem : ∀ᵐ ω ∂P₂, (fun p ↦ Y' p ω) ∈ E := by
    filter_upwards [hY_div, hY_ae_all] with ω hdiv hae
    rw [hE_iff]
    refine hdiv.congr fun n ↦ ?_
    simp only [weightedQuadraticVar_apply, S_path]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hae (n, k), hae (n, k - 1)]
  have hY_compl : P₂ ((fun ω p ↦ Y' p ω) ⁻¹' Eᶜ) = 0 := ae_iff.mp hY_mem
  have hX_compl : P₁ ((fun ω p ↦ X' p ω) ⁻¹' Eᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_pi_iff.mpr hX'_meas) hE_meas.compl, hmap,
      Measure.map_apply (measurable_pi_iff.mpr hY'_meas) hE_meas.compl, hY_compl]
  have hX_mem : ∀ᵐ ω ∂P₁, (fun p ↦ X' p ω) ∈ E := ae_iff.mpr hX_compl
  filter_upwards [hX_mem, hX_ae_all] with ω hmem hae
  rw [hE_iff] at hmem
  refine hmem.congr fun n ↦ ?_
  simp only [weightedQuadraticVar_apply, S_path]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hae (n, k), hae (n, k - 1)]

end DyadicLawTransfer

end

end

end Papers.arxiv_2105_02385
