module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maor Siboni, Pavel Sasorov, Baruch Meerson,
   "Fluctuations of a swarm of Brownian bees", arXiv:2106.11619 (v2),
   https://arxiv.org/abs/2106.11619, DOI: https://doi.org/10.1103/PhysRevE.104.054131. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11619.Defs
public import Papers.arxiv_2106_11619.LinearizedSolution
public import Papers.arxiv_2106_11619.SeriesIdentities
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Moments.Variance

/-!
# Center-of-Mass Fluctuations, Covariance Asymptotics, and Variance (`COM55`–`COM130`, Fig. 1)

Formalizes the reduced single-mode center-of-mass covariance $g_X(\tau)$, positivity and
$O(n^{-4})$ decay of $r_n^{(X)}$, identification with the stationary two-time covariance and
variance of $X(t)$, certified numerical bounds on $r_1^{(X)}$ and $N \mathrm{Var}[X(t)]$,
long-time exponential decay $\sim (1/N) r_1^{(X)} e^{-3|\tau|}$, and the exact small-$\tau$
linear slope $-\pi^2 / 4 \approx -2.4674$.

## Main declarations

- `Papers.«arxiv-2106.11619».comCovariance`, `Papers.«arxiv-2106.11619».comCoeff_pos`,
  `Papers.«arxiv-2106.11619».comCoeff_le_inv_pow_four`: reduced single-mode COM covariance
  (`COM100`), positivity, and $1/n^4$ decay of $r_n^{(X)}$.
- `Papers.«arxiv-2106.11619».covariance_comProcess_eq_comCovariance`,
  `Papers.«arxiv-2106.11619».variance_comProcess_eq`: exact COM covariance and variance
  (`COM55`, `COM100`).
- `Papers.«arxiv-2106.11619».comCoeff_one_bounds`,
  `Papers.«arxiv-2106.11619».comVariance_const_bounds`: certified bounds
  $0.61321 < r_1^{(X)} < 0.61322$ (`COM130`) and $0.6346 < \sum_{n=1}^\infty r_n^{(X)} < 0.6347$
  (`COM60`).
- `Papers.«arxiv-2106.11619».tendsto_comCovariance_mul_exp_three`,
  `Papers.«arxiv-2106.11619».hasSum_eigenvalue_mul_comCoeff`,
  `Papers.«arxiv-2106.11619».hasDerivWithinAt_comCovariance_zero_right`: long-time decay
  (`COM120`) and exact small-$\tau$ slope $-\pi^2 / 4$ (Fig. 1 caption).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
namespace Papers.arxiv_2106_11619

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology

/-! ### COM Covariance Function & Mode Coefficient Bounds (`COM100`) -/

/-- Stationary two-time covariance $g_X(\tau) = \frac{1}{N} \sum_{n=1}^\infty r_n^{(X)}
\exp(-(4n^2 - 1)|\tau|)$ of the center-of-mass fluctuation $X(t)$ (Eq. `COM100`). -/
@[expose] noncomputable def comCovariance (N τ : ℝ) : ℝ :=
  (1 / N) * ∑' k : ℕ, comCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|)

/-- Definitional formula for `comCovariance`. -/
lemma comCovariance_def (N τ : ℝ) : comCovariance N τ =
    (1 / N) * ∑' k : ℕ, comCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|) := rfl

/-- Time-reversal symmetry $g_X(-\tau) = g_X(\tau)$. -/
@[simp] lemma comCovariance_neg (N τ : ℝ) : comCovariance N (-τ) = comCovariance N τ := by
  simp [comCovariance_def, abs_neg]

private lemma coth_eq_one_add_two_div {y : ℝ} (hy : 0 < y) :
    Real.coth y = 1 + 2 / (Real.exp (2 * y) - 1) := by
  have hexp1 : 1 < Real.exp (2 * y) := Real.one_lt_exp_iff.mpr (by linarith)
  have hsub : Real.exp y - Real.exp (-y) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith)).ne'
  have hden : Real.exp y * Real.exp y - 1 ≠ 0 := by
    rw [← Real.exp_add, ← two_mul]; exact (sub_pos.mpr hexp1).ne'
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq, Real.exp_neg,
    show Real.exp (2 * y) = Real.exp y * Real.exp y by rw [← Real.exp_add, two_mul],
    one_add_div hden]; field_simp [(Real.exp_pos y).ne', hsub, hden]; ring

private lemma coth_le_one_add_two_div {y B : ℝ} (hy : 0 < y) (hB1 : 1 < B)
    (hB : B ≤ Real.exp (2 * y)) : Real.coth y ≤ 1 + 2 / (B - 1) := by
  rw [coth_eq_one_add_two_div hy]
  linarith [div_le_div_of_nonneg_left (zero_le_two : (0 : ℝ) ≤ 2)
    (by linarith : 0 < B - 1) (by linarith : B - 1 ≤ Real.exp (2 * y) - 1)]

private lemma one_add_two_div_le_coth {y U : ℝ} (hy : 0 < y) (hU : Real.exp (2 * y) ≤ U) :
    1 + 2 / (U - 1) ≤ Real.coth y := by
  rw [coth_eq_one_add_two_div hy]
  have hexp1 : 1 < Real.exp (2 * y) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith [div_le_div_of_nonneg_left (zero_le_two : (0 : ℝ) ≤ 2)
    (by linarith : 0 < Real.exp (2 * y) - 1) (by linarith : Real.exp (2 * y) - 1 ≤ U - 1)]

private lemma coth_le_one_add_inv {y : ℝ} (hy : 0 < y) : Real.coth y ≤ 1 + 1 / y := by
  have hexp : 1 + 2 * y ≤ Real.exp (2 * y) := by linarith [Real.add_one_le_exp (2 * y)]
  have h := coth_le_one_add_two_div hy (by linarith) hexp
  have heq : 2 / ((1 + 2 * y) - 1) = 1 / y := by rw [add_sub_cancel_left]; field_simp [hy.ne']
  linarith

private lemma comCoeff_denom_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (4 * (n : ℝ) ^ 2 - 1) ^ 2 *
      (128 * (n : ℝ) ^ 6 - 128 * (n : ℝ) ^ 4 + 34 * (n : ℝ) ^ 2 - 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show 128 * (n : ℝ) ^ 6 - 128 * (n : ℝ) ^ 4 + 34 * (n : ℝ) ^ 2 - 1 =
    (2 * (n : ℝ) ^ 2 - 1) * (64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1) by ring]
  have h3 : 0 < 64 * (n : ℝ) ^ 4 - 32 * (n : ℝ) ^ 2 + 1 := by
    have : 6 ≤ 8 * (n : ℝ) ^ 2 - 2 := by nlinarith
    nlinarith
  exact mul_pos (sq_pos_of_pos (by nlinarith)) (mul_pos (by nlinarith) h3)

/-- Strict positivity $r_n^{(X)} > 0$ for every mode $n \ge 1$. -/
theorem comCoeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < comCoeff n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (n : ℝ)
  have hy_arg : 0 < x ^ 2 - 1 / 2 := by dsimp [x]; nlinarith
  let y : ℝ := Real.pi * Real.sqrt (x ^ 2 - 1 / 2)
  have hy_pos : 0 < y := mul_pos Real.pi_pos (Real.sqrt_pos.mpr hy_arg)
  have h2y : Real.pi * Real.sqrt (4 * x ^ 2 - 2) = 2 * y := by
    dsimp [y]; rw [show 4 * x ^ 2 - 2 = 2 ^ 2 * (x ^ 2 - 1 / 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]; ring
  have hsqrt_lt : Real.sqrt (4 * x ^ 2 - 2) < 2 * x := by
    rw [Real.sqrt_lt' (by dsimp [x]; positivity)]; dsimp [x]; nlinarith
  have hy_lt : 2 * y < 8 * x := by
    rw [← h2y]; nlinarith [Real.pi_lt_four, Real.sqrt_pos.mpr (show 0 < 4 * x ^ 2 - 2 by nlinarith)]
  have hcoth : Real.pi * Real.sqrt (4 * x ^ 2 - 2) * Real.coth y < 8 * x + 2 := by
    rw [h2y]
    have h1 := mul_le_mul_of_nonneg_left (coth_le_one_add_inv hy_pos) (by positivity : 0 ≤ 2 * y)
    have h2 : 2 * y * (1 + 1 / y) = 2 * y + 2 := by field_simp [hy_pos.ne']
    linarith
  let t : ℝ := x - 1; have ht : 0 ≤ t := sub_nonneg.mpr hn1
  have hpoly : 0 <
      8 * (64 * x ^ 6 - 32 * x ^ 4 + x ^ 2) - 2 * (4 * x ^ 2 - 1) ^ 2 * (8 * x + 2) := by
    rw [show x = t + 1 by dsimp [t]; ring,
      show 8 * (64 * (t + 1) ^ 6 - 32 * (t + 1) ^ 4 + (t + 1) ^ 2) -
        2 * (4 * (t + 1) ^ 2 - 1) ^ 2 * (8 * (t + 1) + 2) =
        84 + 960 * t + 3624 * t ^ 2 + 6528 * t ^ 3 + 6080 * t ^ 4 + 2816 * t ^ 5 + 512 * t ^ 6 by
      ring]; positivity
  have hsq_pos : 0 < (4 * x ^ 2 - 1) ^ 2 := sq_pos_of_pos (by dsimp [x]; nlinarith)
  rw [comCoeff_def]; exact div_pos (by nlinarith) (comCoeff_denom_pos hn)

/-- Asymptotic $O(n^{-4})$ upper bound $r_n^{(X)} \le 1 / n^4$ for all $n \ge 1$. -/
theorem comCoeff_le_inv_pow_four {n : ℕ} (hn : 1 ≤ n) : comCoeff n ≤ 1 / (n : ℝ) ^ 4 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (n : ℝ)
  have hy_pos : 0 < Real.pi * Real.sqrt (x ^ 2 - 1 / 2) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by dsimp [x]; nlinarith))
  have hsub_pos : 0 < 2 * Real.pi * (4 * x ^ 2 - 1) ^ 2 * Real.sqrt (4 * x ^ 2 - 2) *
      Real.coth (Real.pi * Real.sqrt (x ^ 2 - 1 / 2)) := by
    have h1 : 0 < Real.sqrt (4 * x ^ 2 - 2) := Real.sqrt_pos.mpr (by dsimp [x]; nlinarith)
    have h2 : 0 < Real.coth (Real.pi * Real.sqrt (x ^ 2 - 1 / 2)) :=
      lt_trans zero_lt_one (Real.one_lt_coth_of_pos hy_pos)
    have h3 : 0 < (4 * x ^ 2 - 1) ^ 2 := sq_pos_of_pos (by dsimp [x]; nlinarith)
    positivity
  let u : ℝ := x ^ 2 - 1; have hu : 0 ≤ u := by dsimp [u]; nlinarith
  have hpoly : x ^ 4 * (8 * (64 * x ^ 6 - 32 * x ^ 4 + x ^ 2)) ≤
      (4 * x ^ 2 - 1) ^ 2 * (128 * x ^ 6 - 128 * x ^ 4 + 34 * x ^ 2 - 1) := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, show x ^ 6 = (x ^ 2) ^ 3 by ring,
      show x ^ 2 = u + 1 by dsimp [u]; ring]
    have hid : (4 * (u + 1) - 1) ^ 2 * (128 * (u + 1) ^ 3 - 128 * (u + 1) ^ 2 + 34 * (u + 1) - 1) -
        (u + 1) ^ 2 * (8 * (64 * (u + 1) ^ 3 - 32 * (u + 1) ^ 2 + (u + 1))) =
        33 + 690 * u + 3112 * u ^ 2 + 5784 * u ^ 3 + 4864 * u ^ 4 + 1536 * u ^ 5 := by ring
    linarith [show 0 ≤ 33 + 690 * u + 3112 * u ^ 2 + 5784 * u ^ 3 + 4864 * u ^ 4 + 1536 * u ^ 5 by
      positivity]
  rw [comCoeff_def, div_le_div_iff₀ (comCoeff_denom_pos hn) (by positivity), one_mul]
  change (8 * (64 * x ^ 6 - 32 * x ^ 4 + x ^ 2) - 2 * Real.pi * (4 * x ^ 2 - 1) ^ 2 *
      Real.sqrt (4 * x ^ 2 - 2) * Real.coth (Real.pi * Real.sqrt (x ^ 2 - 1 / 2))) * x ^ 4 ≤ _
  nlinarith [show 0 < x ^ 4 by dsimp [x]; positivity]

/-- Summability of the single-mode COM coefficients $\sum_{n=1}^\infty r_n^{(X)}$. -/
theorem summable_comCoeff : Summable (fun k : ℕ ↦ comCoeff (k + 1)) := by
  have hp : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 4)) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4))
  exact hp.of_nonneg_of_le (fun k ↦ (comCoeff_pos (Nat.succ_pos k)).le)
    fun k ↦ comCoeff_le_inv_pow_four (Nat.succ_pos k)

/-- Summability of the exponentially damped single-mode COM series for all $\tau \in \mathbb{R}$. -/
theorem summable_comCoeff_mul_exp (τ : ℝ) :
    Summable (fun k : ℕ ↦ comCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * |τ|)) := by
  refine summable_comCoeff.of_nonneg_of_le
    (fun k ↦ mul_nonneg (comCoeff_pos (Nat.succ_pos k)).le (Real.exp_pos _).le) fun k ↦ ?_
  exact mul_le_of_le_one_right (comCoeff_pos (Nat.succ_pos k)).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (eigenvalue_pos (Nat.succ_pos k)).le) (abs_nonneg τ)))

/-- Exact reduction of the double-sum two-time COM covariance to `comCovariance` (Eq. `COM100`). -/
theorem covariance_comProcess_eq_comCovariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N) (τ : ℝ) :
    cov[comProcess (μ := μ) η χ N 0, comProcess (μ := μ) η χ N τ; μ] = comCovariance N τ := by
  rw [covariance_comProcess_eq hNoise hN τ, comCovariance_def]
  congr 1; exact tsum_congr fun n ↦ (hasSum_comTerm (Nat.succ_pos n) τ).tsum_eq

private lemma sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  let a : ℝ := ∫ ω, f ω ^ 2 ∂μ; let b : ℝ := ∫ ω, f ω * g ω ∂μ; let c : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := fun t ↦ by
    let f1 : Ω → ℝ := fun ω ↦ t ^ 2 * f ω ^ 2; let f2 : Ω → ℝ := fun ω ↦ 2 * t * (f ω * g ω)
    let f3 : Ω → ℝ := fun ω ↦ g ω ^ 2
    have hnn : 0 ≤ ∫ ω, ((f1 + f2) + f3) ω ∂μ := integral_nonneg fun ω ↦ by
      dsimp [Pi.zero_apply, Pi.add_apply, f1, f2, f3]; nlinarith [sq_nonneg (t * f ω + g ω)]
    have h123 : ∫ ω, ((f1 + f2) + f3) ω ∂μ = (∫ ω, (f1 + f2) ω ∂μ) + ∫ ω, f3 ω ∂μ :=
      MeasureTheory.integral_add
        ((hf.integrable_sq.const_mul _).add ((hf.integrable_mul hg).const_mul _))
        hg.integrable_sq
    have h12 : ∫ ω, (f1 + f2) ω ∂μ = (∫ ω, f1 ω ∂μ) + ∫ ω, f2 ω ∂μ :=
      MeasureTheory.integral_add (hf.integrable_sq.const_mul _) ((hf.integrable_mul hg).const_mul _)
    rw [h123, h12] at hnn; dsimp [f1, f2, f3] at hnn
    rw [integral_const_mul, integral_const_mul] at hnn; dsimp [a, b, c] at hnn ⊢; linarith
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra hne; have h1 := hquad (-(c + 1) / (2 * b))
      rw [ha0, zero_mul, zero_add,
        show 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) by field_simp [hne]] at h1; linarith
    dsimp [a, b] at ha0 hb0; rw [ha0, hb0]; norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm ha0)
    have hmin := hquad (-b / a)
    rw [show a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a by
      field_simp [ha0]; ring, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

private lemma tendsto_integral_sq_of_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ K, MemLp (f K) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun K ↦ ∫ ω, (f K ω - g ω) ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun K ↦ ∫ ω, f K ω ^ 2 ∂μ) atTop (nhds (∫ ω, g ω ^ 2 ∂μ)) := by
  let C : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hdiff : ∀ K, |(∫ ω, f K ω ^ 2 ∂μ) - C| ≤
      (∫ ω, (f K ω - g ω) ^ 2 ∂μ) + 2 * Real.sqrt C * Real.sqrt (∫ ω, (f K ω - g ω) ^ 2 ∂μ) := by
    intro K
    have hsub : (∫ ω, f K ω ^ 2 ∂μ) - C =
        (∫ ω, (f K ω - g ω) ^ 2 ∂μ) + 2 * ∫ ω, g ω * (f K ω - g ω) ∂μ := by
      dsimp [C]
      let u1 : Ω → ℝ := fun ω ↦ (f K ω - g ω) ^ 2
      let u2 : Ω → ℝ := fun ω ↦ 2 * (g ω * (f K ω - g ω))
      have heq : (fun ω ↦ f K ω ^ 2 - g ω ^ 2) = u1 + u2 := funext fun ω ↦ by
        dsimp [Pi.add_apply, u1, u2]; ring
      have hu12 : ∫ ω, (u1 + u2) ω ∂μ = (∫ ω, u1 ω ∂μ) + ∫ ω, u2 ω ∂μ :=
        MeasureTheory.integral_add ((hf K).sub hg).integrable_sq
          ((hg.integrable_mul ((hf K).sub hg)).const_mul _)
      rw [← integral_sub (hf K).integrable_sq hg.integrable_sq, heq, hu12]
      dsimp [u1, u2]; rw [integral_const_mul]
    have habs : |∫ ω, g ω * (f K ω - g ω) ∂μ| ≤
        Real.sqrt C * Real.sqrt (∫ ω, (f K ω - g ω) ^ 2 ∂μ) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hC]
      exact Real.sqrt_le_sqrt (sq_integral_mul_le hg ((hf K).sub hg))
    rw [hsub]
    calc |(∫ ω, (f K ω - g ω) ^ 2 ∂μ) + 2 * ∫ ω, g ω * (f K ω - g ω) ∂μ|
        ≤ (∫ ω, (f K ω - g ω) ^ 2 ∂μ) + 2 * |∫ ω, g ω * (f K ω - g ω) ∂μ| :=
          (abs_add_le _ _).trans_eq (by
            rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul, abs_of_pos two_pos])
      _ ≤ _ := by linarith
  have hbound0 : Tendsto (fun K ↦
      (∫ ω, (f K ω - g ω) ^ 2 ∂μ) + 2 * Real.sqrt C * Real.sqrt (∫ ω, (f K ω - g ω) ^ 2 ∂μ))
      atTop (nhds 0) := by
    simpa using hlim.add (((Real.continuous_sqrt.tendsto 0).comp hlim).const_mul (2 * Real.sqrt C))
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound0
    (fun _ ↦ abs_nonneg _) hdiff

/-- Stationary variance $\mathrm{Var}[X(t)] = g_X(0) =
\frac{1}{N} \sum_{n=1}^\infty r_n^{(X)}$ for every $t \in \mathbb{R}$ (Eq. `COM55`). -/
theorem variance_comProcess_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η χ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hNoise : IsIndependentSpaceTimeWhiteNoisePair μ η χ) {N : ℝ} (hN : 0 < N) (t : ℝ) :
    Var[comProcess (μ := μ) η χ N t; μ] = comCovariance N 0 := by
  have : IsProbabilityMeasure μ := hNoise.eta_whiteNoise.isProbabilityMeasure
  have hsq_cov : ∀ {Y : Ω → ℝ}, MemLp Y 2 μ → ∫ ω, Y ω ∂μ = 0 →
      ∫ ω, Y ω ^ 2 ∂μ = cov[Y, Y; μ] := fun hY hmean ↦ by
    rw [covariance_eq_sub hY hY, hmean, zero_mul, sub_zero]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ sq _)
  have hvar_eq : ∀ s : ℝ, Var[comProcess (μ := μ) η χ N s; μ] =
      ∫ ω, comProcess (μ := μ) η χ N s ω ^ 2 ∂μ := fun s ↦ by
    rw [← covariance_self (comProcess_memLp_two η χ N s).aemeasurable,
      hsq_cov (comProcess_memLp_two η χ N s) (comProcess_integral_eq_zero hNoise hN s)]
  have hps_eq : ∀ K : ℕ,
      ∫ ω, comPartialSum η χ N K t ω ^ 2 ∂μ = ∫ ω, comPartialSum η χ N K 0 ω ^ 2 ∂μ := fun K ↦ by
    have hcov_ps : ∀ s : ℝ, ∫ ω, comPartialSum η χ N K s ω ^ 2 ∂μ =
        ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K,
          cov[comMode η χ N (n + 1) s, comMode η χ N (m + 1) s; μ] := fun s ↦ by
      rw [hsq_cov (comPartialSum_memLp_two hNoise N K s)
          (comPartialSum_integral_eq_zero hNoise N K s),
        show comPartialSum η χ N K s = ∑ n ∈ Finset.range K, comMode η χ N (n + 1) s from
          funext fun _ ↦ by simp [comPartialSum_def],
        covariance_self (show AEMeasurable (∑ n ∈ Finset.range K, comMode η χ N (n + 1) s) μ from
          Finset.aemeasurable_sum (Finset.range K) fun n _ ↦
            (comMode_memLp_two hNoise N (n + 1) s).aemeasurable),
        variance_sum' fun n _ ↦ comMode_memLp_two hNoise N (n + 1) s]
    rw [hcov_ps t, hcov_ps 0]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp [covariance_comMode_eq hNoise hN (Nat.succ_pos n) (Nat.succ_pos m)]
  have hlim_t := tendsto_integral_sq_of_L2 (fun K ↦ comPartialSum_memLp_two hNoise N K t)
    (comProcess_memLp_two η χ N t) (tendsto_comPartialSum_L2 hNoise hN t)
  have hlim_0 := tendsto_integral_sq_of_L2 (fun K ↦ comPartialSum_memLp_two hNoise N K 0)
    (comProcess_memLp_two η χ N 0) (tendsto_comPartialSum_L2 hNoise hN 0)
  simp_rw [hps_eq] at hlim_t
  rw [hvar_eq t, tendsto_nhds_unique hlim_t hlim_0, ← hvar_eq 0,
    ← covariance_self (comProcess_memLp_two η χ N 0).aemeasurable,
    covariance_comProcess_eq_comCovariance hNoise hN 0]

/-! ### Ground-State Value $r_1^{(X)}$ & Numerical Bounds (`COM130`) -/

private lemma comCoeff_one_tight : (0.61321353 : ℝ) < comCoeff 1 ∧ comCoeff 1 < 0.61322 := by
  have hsqrt2_lo : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_hi : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let y : ℝ := Real.pi / Real.sqrt 2
  have hy_pos : 0 < y := div_pos Real.pi_pos (Real.sqrt_pos.mpr zero_lt_two)
  have h2y_eq : Real.sqrt 2 * Real.pi = 2 * y := by
    dsimp [y]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; nlinarith
  have h2y_lo : (4.4428818 : ℝ) < 2 * y := by
    have := mul_lt_mul'' hsqrt2_lo Real.pi_gt_d6 (by norm_num) (by norm_num)
    rw [h2y_eq] at this; norm_num at this; linarith
  have h2y_hi : 2 * y < (4.4428847 : ℝ) := by
    have := mul_lt_mul'' hsqrt2_hi Real.pi_lt_d6 (Real.sqrt_nonneg _) Real.pi_pos.le
    rw [h2y_eq] at this; norm_num at this; linarith
  let x : ℝ := (2 * y) / 8
  have hx_lo : (0.55536022 : ℝ) < x := by dsimp [x]; linarith
  have hx_hi : x < (0.55536059 : ℝ) := by dsimp [x]; linarith
  have hx_nonneg : 0 ≤ x := by linarith
  have hex_lo : (1.7425683 : ℝ) < Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 8
    have hmono : ∑ i ∈ Finset.range 8, (0.55536022 : ℝ) ^ i / (i.factorial : ℝ) ≤
        ∑ i ∈ Finset.range 8, x ^ i / (i.factorial : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) hx_lo.le i) (Nat.cast_nonneg _)
    have hnum : (1.7425683 : ℝ) <
        ∑ i ∈ Finset.range 8, (0.55536022 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    linarith
  have hex_hi : Real.exp x < (1.7425693 : ℝ) := by
    have hb := (abs_le.mp (Real.exp_bound (by rw [abs_of_nonneg hx_nonneg]; linarith)
      (by norm_num : 0 < 8))).2
    rw [abs_of_nonneg hx_nonneg] at hb
    have hmono : ∑ i ∈ Finset.range 8, x ^ i / (i.factorial : ℝ) ≤
        ∑ i ∈ Finset.range 8, (0.55536059 : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hx_nonneg hx_hi.le i) (Nat.cast_nonneg _)
    have hrem : x ^ 8 * ((Nat.succ 8 : ℕ) : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℝ)) ≤
        (0.55536059 : ℝ) ^ 8 * ((Nat.succ 8 : ℕ) : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx_nonneg hx_hi.le 8) (Nat.cast_nonneg _)) (by positivity)
    have hnum : (∑ i ∈ Finset.range 8, (0.55536059 : ℝ) ^ i / (i.factorial : ℝ)) +
        (0.55536059 : ℝ) ^ 8 * ((Nat.succ 8 : ℕ) : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℝ)) <
          (1.7425693 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    linarith
  have he2y_eq : Real.exp (2 * y) = (Real.exp x) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
  have he2y_lo : (85.0194 : ℝ) < Real.exp (2 * y) := by
    rw [he2y_eq]
    exact lt_of_lt_of_le (by norm_num : (85.0194 : ℝ) < (1.7425683 : ℝ) ^ 8)
      (pow_le_pow_left₀ (by norm_num) hex_lo.le 8)
  have he2y_hi : Real.exp (2 * y) < (85.0201 : ℝ) := by
    rw [he2y_eq]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos x).le hex_hi.le 8)
      (by norm_num : (1.7425693 : ℝ) ^ 8 < (85.0201 : ℝ))
  have hcoth_lo := one_add_two_div_le_coth hy_pos he2y_hi.le
  have hcoth_hi := coth_le_one_add_two_div hy_pos (by norm_num) he2y_lo.le
  have hcoth_nn : 0 ≤ Real.coth y :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1 + 2 / (85.0201 - 1)) hcoth_lo
  have hprod_lo : (4.4428818 : ℝ) * (1 + 2 / (85.0201 - 1)) ≤ (2 * y) * Real.coth y := by nlinarith
  have hprod_hi : (2 * y) * Real.coth y ≤ (4.4428847 : ℝ) * (1 + 2 / (85.0194 - 1)) := by nlinarith
  rw [comCoeff_one]
  change (0.61321353 : ℝ) < (264 - 18 * Real.sqrt 2 * Real.pi * Real.coth y) / 297 ∧
    (264 - 18 * Real.sqrt 2 * Real.pi * Real.coth y) / 297 < 0.61322
  rw [show 18 * Real.sqrt 2 * Real.pi * Real.coth y = 18 * ((2 * y) * Real.coth y) by
    rw [← h2y_eq]; ring]; constructor <;> linarith

/-- Certified ground-state COM coefficient $r_1^{(X)} = 0.61321\dots$ (Eq. `COM130`). -/
theorem comCoeff_one_bounds : (0.61321 : ℝ) < comCoeff 1 ∧ comCoeff 1 < 0.61322 :=
  ⟨by linarith [comCoeff_one_tight.1], comCoeff_one_tight.2⟩

/-! ### Long-Time Exponential Decay (`COM120`) -/

/-- Long-time exponential decay $N e^{3|\tau|} g_X(\tau) \to r_1^{(X)}$ as $\tau \to +\infty$
(Eq. `COM120`). -/
theorem tendsto_comCovariance_mul_exp_three {N : ℝ} (hN : 0 < N) :
    Tendsto (fun τ : ℝ ↦ N * Real.exp (3 * |τ|) * comCovariance N τ) atTop (nhds (comCoeff 1)) := by
  have hrew : ∀ τ : ℝ, N * Real.exp (3 * |τ|) * comCovariance N τ =
      comCoeff 1 + ∑' k : ℕ, comCoeff (k + 2) * Real.exp (-(eigenvalue (k + 2) - 3) * |τ|) := by
    intro τ; rw [comCovariance_def, (summable_comCoeff_mul_exp τ).tsum_eq_zero_add]
    have h0 : comCoeff 1 * Real.exp (-eigenvalue 1 * |τ|) * Real.exp (3 * |τ|) = comCoeff 1 := by
      rw [eigenvalue_one, mul_assoc, ← Real.exp_add]; simp
    have htail : (∑' k : ℕ, comCoeff (k + 2) * Real.exp (-eigenvalue (k + 2) * |τ|)) *
        Real.exp (3 * |τ|) =
        ∑' k : ℕ, comCoeff (k + 2) * Real.exp (-(eigenvalue (k + 2) - 3) * |τ|) := by
      rw [← tsum_mul_right]
      exact tsum_congr fun k ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc N * Real.exp (3 * |τ|) * (1 / N * (comCoeff 1 * Real.exp (-eigenvalue 1 * |τ|) +
            ∑' k : ℕ, comCoeff (k + 2) * Real.exp (-eigenvalue (k + 2) * |τ|)))
        = (N * (1 / N)) * (comCoeff 1 * Real.exp (-eigenvalue 1 * |τ|) * Real.exp (3 * |τ|) +
            (∑' k : ℕ, comCoeff (k + 2) * Real.exp (-eigenvalue (k + 2) * |τ|)) *
              Real.exp (3 * |τ|)) := by ring
      _ = comCoeff 1 + ∑' k : ℕ, comCoeff (k + 2) * Real.exp (-(eigenvalue (k + 2) - 3) * |τ|) := by
          rw [one_div, mul_inv_cancel₀ hN.ne', one_mul, h0, htail]
  simp_rw [hrew]
  let S : ℝ := ∑' k : ℕ, comCoeff (k + 2)
  have hsum_shift : Summable (fun k : ℕ ↦ comCoeff (k + 2)) :=
    (summable_nat_add_iff 1).mpr summable_comCoeff
  have hbound : ∀ τ : ℝ,
      ∑' k : ℕ, comCoeff (k + 2) * Real.exp (-(eigenvalue (k + 2) - 3) * |τ|) ≤
        S * Real.exp (-12 * |τ|) := by
    intro τ; rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      ((hsum_shift.mul_right (Real.exp (-12 * |τ|))).of_nonneg_of_le
        (fun k ↦ mul_nonneg (comCoeff_pos (by omega)).le (Real.exp_pos _).le) fun k ↦ ?_)
      (hsum_shift.mul_right (Real.exp (-12 * |τ|)))
    all_goals
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (comCoeff_pos (by omega)).le
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
      rw [eigenvalue_def, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg τ)
  have htail0 : Tendsto
      (fun τ : ℝ ↦ ∑' k : ℕ, comCoeff (k + 2) * Real.exp (-(eigenvalue (k + 2) - 3) * |τ|))
      atTop (nhds 0) := by
    have hexp0 : Tendsto (fun τ : ℝ ↦ S * Real.exp (-12 * |τ|)) atTop (nhds 0) := by
      have hlin : Tendsto (fun τ : ℝ ↦ -12 * |τ|) atTop atBot := by
        rw [tendsto_atBot]; intro b
        filter_upwards [eventually_ge_atTop (max 0 (-b / 12))] with τ hτ
        rw [abs_of_nonneg (le_trans (le_max_left _ _) hτ)]
        linarith [le_trans (le_max_right _ _) hτ]
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul S
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp0
      (fun _ ↦ tsum_nonneg fun k ↦ mul_nonneg (comCoeff_pos (by omega)).le (Real.exp_pos _).le)
      hbound
  simpa using tendsto_const_nhds.add htail0

/-- Long-time exponential decay $N e^{3|\tau|} g_X(\tau) \to r_1^{(X)}$ as $\tau \to -\infty$
(Eq. `COM120`). -/
theorem tendsto_comCovariance_mul_exp_three_atBot {N : ℝ} (hN : 0 < N) :
    Tendsto (fun τ : ℝ ↦ N * Real.exp (3 * |τ|) * comCovariance N τ)
      atBot (nhds (comCoeff 1)) := by
  convert (tendsto_comCovariance_mul_exp_three hN).comp tendsto_neg_atBot_atTop using 2 with τ
  simp [abs_neg]

/-! ### Certified Variance Constant (`COM60`) -/

private lemma tsum_inv_pow_four_tail_le {M : ℕ} (hM : 1 ≤ M) :
    ∑' k : ℕ, 1 / (((k + M + 1 : ℕ) : ℝ) ^ 4) ≤ 1 / (3 * (M : ℝ) ^ 3) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hsum : Summable (fun k : ℕ ↦ 1 / (((k + M + 1 : ℕ) : ℝ) ^ 4)) := by
    simpa [one_div, add_assoc, add_left_comm, add_comm] using (summable_nat_add_iff (M + 1)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4))
  let F : ℕ → ℝ := fun k ↦ 1 / (3 * (((k + M : ℕ) : ℝ) ^ 3))
  have hstep : ∀ k : ℕ, 1 / (((k + M + 1 : ℕ) : ℝ) ^ 4) ≤ F k - F (k + 1) := by
    intro k; dsimp [F]; push_cast
    set x : ℝ := (k : ℝ) + (M : ℝ)
    have hx : 1 ≤ x := by
      change 1 ≤ (k : ℝ) + (M : ℝ); linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (3 * (x + 1) ^ 3 - 3 * x ^ 3) * (x + 1) ^ 4 - 3 * x ^ 3 * (x + 1) ^ 3 * 3 =
        3 * (6 * x ^ 2 + 4 * x + 1) * (x + 1) ^ 3 := by ring
    nlinarith [show 0 ≤ 3 * (6 * x ^ 2 + 4 * x + 1) * (x + 1) ^ 3 by positivity]
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun K ↦ ?_)
  calc ∑ k ∈ Finset.range K, 1 / (((k + M + 1 : ℕ) : ℝ) ^ 4)
      ≤ ∑ k ∈ Finset.range K, (F k - F (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = F 0 - F K := Finset.sum_range_sub' F K
    _ ≤ 1 / (3 * (M : ℝ) ^ 3) := by simpa [F] using sub_le_self (F 0) (by positivity)

private noncomputable def comCoeffLower (n : ℕ) : ℝ :=
  (8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) -
      2 * (3.141593 : ℝ) * (4 * (n : ℝ) ^ 2 - 1) ^ 2 *
        (2 * (n : ℝ) - 1 / (2 * (n : ℝ)) - 1 / (16 * (n : ℝ) ^ 3)) * (25001 / 25000)) /
    ((4 * (n : ℝ) ^ 2 - 1) ^ 2 * (128 * (n : ℝ) ^ 6 - 128 * (n : ℝ) ^ 4 + 34 * (n : ℝ) ^ 2 - 1))

private noncomputable def comCoeffUpper (n : ℕ) : ℝ :=
  (8 * (64 * (n : ℝ) ^ 6 - 32 * (n : ℝ) ^ 4 + (n : ℝ) ^ 2) -
      2 * (3.141592 : ℝ) * (4 * (n : ℝ) ^ 2 - 1) ^ 2 *
        (2 * (n : ℝ) - 1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ) ^ 3))) /
    ((4 * (n : ℝ) ^ 2 - 1) ^ 2 * (128 * (n : ℝ) ^ 6 - 128 * (n : ℝ) ^ 4 + 34 * (n : ℝ) ^ 2 - 1))

private lemma comCoeff_sandwich_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    comCoeffLower n ≤ comCoeff n ∧ comCoeff n ≤ comCoeffUpper n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (n : ℝ)
  have hy_arg : 0 < x ^ 2 - 1 / 2 := by dsimp [x]; nlinarith
  let y : ℝ := Real.pi * Real.sqrt (x ^ 2 - 1 / 2)
  have hy_pos : 0 < y := mul_pos Real.pi_pos (Real.sqrt_pos.mpr hy_arg)
  have h2y : Real.pi * Real.sqrt (4 * x ^ 2 - 2) = 2 * y := by
    dsimp [y]; rw [show 4 * x ^ 2 - 2 = 2 ^ 2 * (x ^ 2 - 1 / 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]; ring
  have hslo_pos : 0 ≤ 2 * x - 1 / (2 * x) - 1 / (4 * x ^ 3) := by
    have : 1 / (2 * x) ≤ 1 ∧ 1 / (4 * x ^ 3) ≤ 1 := by
      constructor <;> rw [div_le_one (by dsimp [x]; positivity)] <;> dsimp [x] <;> nlinarith
    dsimp [x] at *; nlinarith
  have hshi_pos : 0 ≤ 2 * x - 1 / (2 * x) - 1 / (16 * x ^ 3) := by
    have : 1 / (16 * x ^ 3) ≤ 1 / (4 * x ^ 3) :=
      div_le_div_of_nonneg_left zero_le_one (by dsimp [x]; positivity) (by dsimp [x]; nlinarith)
    linarith
  have hsqrt_lo : 2 * x - 1 / (2 * x) - 1 / (4 * x ^ 3) ≤ Real.sqrt (4 * x ^ 2 - 2) := by
    rw [Real.le_sqrt hslo_pos (by dsimp [x]; nlinarith),
      show 4 * x ^ 2 - 2 = (2 * x - 1 / (2 * x) - 1 / (4 * x ^ 3)) ^ 2 +
        (12 * x ^ 2 - 4 - 1 / x ^ 2) / (16 * x ^ 4) by
          field_simp [show x ≠ 0 by dsimp [x]; linarith]; ring]
    have h1 : 1 / x ^ 2 ≤ 1 := by rw [div_le_one (by dsimp [x]; positivity)]; dsimp [x]; nlinarith
    linarith [show 0 ≤ (12 * x ^ 2 - 4 - 1 / x ^ 2) / (16 * x ^ 4) from
      div_nonneg (by dsimp [x] at *; nlinarith) (by dsimp [x]; positivity)]
  have hsqrt_hi : Real.sqrt (4 * x ^ 2 - 2) ≤ 2 * x - 1 / (2 * x) - 1 / (16 * x ^ 3) := by
    rw [Real.sqrt_le_left hshi_pos,
      show (2 * x - 1 / (2 * x) - 1 / (16 * x ^ 3)) ^ 2 =
        (4 * x ^ 2 - 2) + (1 / (16 * x ^ 4) + 1 / (256 * x ^ 6)) by
          field_simp [show x ≠ 0 by dsimp [x]; linarith]; ring]
    linarith [show 0 ≤ 1 / (16 * x ^ 4) + 1 / (256 * x ^ 6) by dsimp [x]; positivity]
  have h2y_gt11 : (11 : ℝ) < 2 * y := by
    rw [← h2y]; have h4 : (3.7 : ℝ) ≤ Real.sqrt (4 * x ^ 2 - 2) := by
      rw [Real.le_sqrt (by norm_num) (by dsimp [x]; nlinarith)]; dsimp [x]; nlinarith
    nlinarith [Real.pi_gt_three]
  have he2y_gt : (50001 : ℝ) ≤ Real.exp (2 * y) := by
    have he11 : (2.7182818283 : ℝ) ^ 11 ≤ Real.exp 11 :=
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 11).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num)
    linarith [Real.exp_le_exp.mpr h2y_gt11.le,
      (by norm_num : (50001 : ℝ) ≤ (2.7182818283 : ℝ) ^ 11)]
  have hcoth_hi : Real.coth y ≤ 25001 / 25000 := by
    linarith [coth_le_one_add_two_div hy_pos (by norm_num) he2y_gt]
  have hcoth_pos : 0 < Real.coth y := lt_trans zero_lt_one (Real.one_lt_coth_of_pos hy_pos)
  have hden := comCoeff_denom_pos (show 1 ≤ n by omega)
  have hsq : 0 ≤ (4 * x ^ 2 - 1) ^ 2 := sq_nonneg _
  rw [comCoeffLower, comCoeff_def, comCoeffUpper,
    div_le_div_iff₀ hden hden, div_le_div_iff₀ hden hden]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hden.le, mul_le_mul_of_nonneg_right ?_ hden.le⟩
  · have hterm := mul_le_mul (mul_le_mul Real.pi_lt_d6.le hsqrt_hi (Real.sqrt_nonneg _)
      (by norm_num)) hcoth_hi hcoth_pos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.141593) hshi_pos)
    dsimp only [x, y] at hterm; nlinarith
  · have h1 := mul_le_mul Real.pi_gt_d6.le hsqrt_lo hslo_pos Real.pi_pos.le
    have hc1 := Real.one_lt_coth_of_pos hy_pos
    have h2 : 3.141592 * (2 * (n : ℝ) - 1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ) ^ 3)) ≤
        Real.pi * Real.sqrt (4 * (n : ℝ) ^ 2 - 2) * Real.coth y := by
      have hpos : 0 ≤ 3.141592 * (2 * (n : ℝ) - 1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ) ^ 3)) :=
        mul_nonneg (by norm_num) hslo_pos
      nlinarith
    dsimp only [x, y] at h2 hsq; nlinarith

/-- Certified variance constant $\sum_{n=1}^\infty r_n^{(X)} = 0.6346\dots$ (Eq. `COM60`). -/
theorem comVariance_const_bounds :
    (0.6346 : ℝ) < (∑' k : ℕ, comCoeff (k + 1)) ∧ (∑' k : ℕ, comCoeff (k + 1)) < 0.6347 := by
  have hsplit : ∑' k : ℕ, comCoeff (k + 1) =
      comCoeff 1 + (∑ k ∈ Finset.Ico 1 29, comCoeff (k + 1)) + ∑' k : ℕ, comCoeff (k + 30) := by
    rw [← summable_comCoeff.sum_add_tsum_nat_add 29,
      ← Finset.sum_range_add_sum_Ico _ (by norm_num : 1 ≤ 29), Finset.sum_range_one]
  have htail_nonneg : 0 ≤ ∑' k : ℕ, comCoeff (k + 30) :=
    tsum_nonneg fun k ↦ (comCoeff_pos (by omega)).le
  have htail_le : ∑' k : ℕ, comCoeff (k + 30) ≤ 1 / (3 * (29 : ℝ) ^ 3) := by
    have hp : Summable (fun k : ℕ ↦ 1 / (((k + 29 + 1 : ℕ) : ℝ) ^ 4)) := by
      simpa [one_div, add_assoc] using (summable_nat_add_iff 30).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4))
    calc ∑' k : ℕ, comCoeff (k + 30)
        ≤ ∑' k : ℕ, 1 / (((k + 29 + 1 : ℕ) : ℝ) ^ 4) :=
          ((summable_nat_add_iff 29).mpr summable_comCoeff).tsum_le_tsum
            (fun k ↦ comCoeff_le_inv_pow_four (by omega)) hp
      _ ≤ 1 / (3 * (29 : ℝ) ^ 3) := tsum_inv_pow_four_tail_le (by norm_num)
  have hfin_lo : ∑ k ∈ Finset.Ico 1 29, comCoeffLower (k + 1) ≤
      ∑ k ∈ Finset.Ico 1 29, comCoeff (k + 1) := Finset.sum_le_sum fun k hk ↦
    (comCoeff_sandwich_of_two_le (by rw [Finset.mem_Ico] at hk; omega)).1
  have hfin_hi : ∑ k ∈ Finset.Ico 1 29, comCoeff (k + 1) ≤
      ∑ k ∈ Finset.Ico 1 29, comCoeffUpper (k + 1) := Finset.sum_le_sum fun k hk ↦
    (comCoeff_sandwich_of_two_le (by rw [Finset.mem_Ico] at hk; omega)).2
  have hIco_list : ∀ g : ℕ → ℝ, ∑ k ∈ Finset.Ico 1 29, g (k + 1) =
      ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map g).sum +
      ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map g).sum := by
    intro g
    have h1 : ∑ k ∈ Finset.Ico 1 29, g (k + 1) =
        ((List.range' 1 28).map (fun k ↦ g (k + 1))).sum := by
      rw [show Finset.Ico 1 29 = (List.range' 1 28).toFinset by decide,
        List.sum_toFinset _ (List.nodup_range')]
    have h2 : (List.range' 1 28).map (fun k ↦ g (k + 1)) =
        ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ++
         [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]).map g := by
      rw [show ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ++
        [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) = List.range' 2 28 by decide]
      exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp; congr 1; omega
    rw [h1, h2, List.map_append, List.sum_append]
  have hr1 := comCoeff_one_tight
  have hlo1 : (0.02136775 : ℝ) <
      ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map comCoeffLower).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, comCoeffLower]; norm_num
  have hlo2 : (0.00001874 : ℝ) <
      ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map comCoeffLower).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, comCoeffLower]; norm_num
  have hhi1 :
      ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map comCoeffUpper).sum < (0.02140 : ℝ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, comCoeffUpper]; norm_num
  have hhi2 : ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map comCoeffUpper).sum <
      (0.000025 : ℝ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, comCoeffUpper]; norm_num
  have htail_num : (1 : ℝ) / (3 * (29 : ℝ) ^ 3) < 0.000015 := by norm_num
  rw [hIco_list comCoeffLower] at hfin_lo; rw [hIco_list comCoeffUpper] at hfin_hi
  rw [hsplit]; exact ⟨by linarith, by linarith⟩

/-! ### Small-$\tau$ Linear Slope $-\pi^2 / 4 = -2.4674\dots$ (Fig. 1 Caption) -/
private noncomputable def symCornerTerm (n m : ℕ) : ℝ :=
  -4 / ((4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1) * (4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1))
private noncomputable def antiCornerTerm (n m : ℕ) : ℝ :=
  2 * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) * comTerm n m 0
private lemma four_sq_sub_one_ne_zero_nat (a b : ℕ) : 4 * ((a : ℝ) - (b : ℝ)) ^ 2 - 1 ≠ 0 := by
  intro h; have hz : (4 * ((a : ℤ) - (b : ℤ)) ^ 2 - 1 : ℤ) = 0 := by exact_mod_cast h
  have hcases := sq_eq_one_iff.mp (by linarith : (2 * ((a : ℤ) - (b : ℤ))) ^ 2 = 1); omega

private lemma eigenvalue_mul_comTerm_split {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    eigenvalue n * comTerm n m 0 =
      (-(2 / (4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1)) - 2 / (4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1)) +
        symCornerTerm n m + antiCornerTerm n m := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set A : ℝ := 4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1; set B : ℝ := 4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1
  set C : ℝ := 2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1
  have hA : A ≠ 0 := by dsimp [A]; nlinarith
  have hB : B ≠ 0 := four_sq_sub_one_ne_zero_nat n m
  have hC : C ≠ 0 := by dsimp [C]; nlinarith
  rw [eigenvalue_def, comTerm_def, symCornerTerm, antiCornerTerm, comTerm_def]
  simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
  change (4 * (n : ℝ) ^ 2 - 1) * (-16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / (A * B * C)) =
    (-(2 / A) - 2 / B) + (-4 / (A * B)) +
      2 * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) * (-16 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / (A * B * C))
  field_simp [hA, hB, hC]; dsimp [A, B, C]; ring

private lemma antiCornerTerm_skew (n m : ℕ) : antiCornerTerm m n = -antiCornerTerm n m := by
  rw [antiCornerTerm, antiCornerTerm, comTerm_def, comTerm_def]
  simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
  rw [show 4 * ((m : ℝ) + (n : ℝ)) ^ 2 - 1 = 4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1 by ring,
    show 4 * ((m : ℝ) - (n : ℝ)) ^ 2 - 1 = 4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1 by ring,
    show 2 * (m : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2 - 1 = 2 * (n : ℝ) ^ 2 + 2 * (m : ℝ) ^ 2 - 1 by ring]
  ring

private lemma sum_antiCornerTerm_square (K : ℕ) :
    ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K, antiCornerTerm (n + 1) (m + 1) = 0 := by
  have hneg : ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K, antiCornerTerm (n + 1) (m + 1) =
      -(∑ n ∈ Finset.range K, ∑ m ∈ Finset.range K, antiCornerTerm (n + 1) (m + 1)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      antiCornerTerm_skew (m + 1) (n + 1)
  linarith

private lemma symCornerTerm_partial_fraction {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    symCornerTerm n m =
      (-1 / ((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1))) *
          ((m : ℝ) * (1 / (4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1) -
            1 / (4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1))) +
        (-2 / (4 * (n : ℝ) ^ 2 - 1)) *
          (1 / (4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1) + 1 / (4 * ((n : ℝ) - (m : ℝ)) ^ 2 - 1)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [symCornerTerm]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show 4 * (n : ℝ) ^ 2 - 1 ≠ 0 by nlinarith,
    show 4 * ((n : ℝ) + (m : ℝ)) ^ 2 - 1 ≠ 0 by nlinarith, four_sq_sub_one_ne_zero_nat n m]; ring

private lemma hasSum_symCornerTerm_row {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun m : ℕ ↦ symCornerTerm n (m + 1)) (2 / (4 * (n : ℝ) ^ 2 - 1) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : 4 * (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h := ((hasSum_mul_inv_four_add_sq_sub_sub_sq hn).mul_left
    (-1 / ((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1)))).add
    ((hasSum_inv_four_add_sq_add_sub_sq hn).mul_left (-2 / (4 * (n : ℝ) ^ 2 - 1)))
  have hval : (-1 / ((n : ℝ) * (4 * (n : ℝ) ^ 2 - 1))) * 0 +
      (-2 / (4 * (n : ℝ) ^ 2 - 1)) * (-1 / (4 * (n : ℝ) ^ 2 - 1)) =
      2 / (4 * (n : ℝ) ^ 2 - 1) ^ 2 := by
    field_simp [show (n : ℝ) ≠ 0 by linarith, hne, pow_ne_zero 2 hne]; ring
  rw [hval] at h
  exact h.congr_fun fun m ↦ by rw [symCornerTerm_partial_fraction hn (by omega : 1 ≤ m + 1)]

private lemma hasSum_odd_sq :
    HasSum (fun k : ℕ ↦ 1 / ((2 * (k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 8) := by
  have heven : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    convert hasSum_zeta_two.mul_left (1 / 4 : ℝ) using 2 with k
    · push_cast; ring
    · ring
  have hsplit : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
        (∑ n ∈ Finset.range (2 * K), (1 : ℝ) / (n : ℝ) ^ 2) -
          ∑ k ∈ Finset.range K, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 := fun K ↦ by induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (K + 1) = (2 * K + 1) + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; ring
  have ht := (hasSum_zeta_two.tendsto_sum_nat.comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).sub heven.tendsto_sum_nat
  rw [show Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24 = Real.pi ^ 2 / 8 by ring] at ht
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  refine ht.congr fun K ↦ ?_
  dsimp [Function.comp, id]; rw [← hsplit K]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

private lemma hasSum_two_div_four_sq_sub_one_sq :
    HasSum (fun n : ℕ ↦ 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) ^ 2) (Real.pi ^ 2 / 8 - 1) := by
  have hodd2 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2))
      ((1 / 2 : ℝ) * (Real.pi ^ 2 / 8 - 1)) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_odd_sq
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, one_pow, div_one] at hshift
    exact hshift.mul_left (1 / 2 : ℝ)
  have htel : HasSum (fun n : ℕ ↦ -(1 / 2 : ℝ) *
      (1 / (2 * ((n + 1 : ℕ) : ℝ) - 1) - 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1))) (-(1 / 2 : ℝ)) := by
    have hpos : HasSum (fun n : ℕ ↦ -(-(1 / 2 : ℝ) *
        (1 / (2 * ((n + 1 : ℕ) : ℝ) - 1) - 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)))) (1 / 2 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ by
        have h1 : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have hle : 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) - 1) :=
          div_le_div_of_nonneg_left zero_le_one h1 (by push_cast; linarith)
        linarith]
      have hsum : ∀ K : ℕ, ∑ n ∈ Finset.range K, -(-(1 / 2 : ℝ) *
            (1 / (2 * ((n + 1 : ℕ) : ℝ) - 1) - 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1))) =
          1 / 2 - 1 / (2 * (2 * (K : ℝ) + 1)) := fun K ↦ by induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]; push_cast
          field_simp [show 2 * ((K : ℝ) + 1) - 1 ≠ 0 by linarith,
            show 2 * ((K : ℝ) + 1) + 1 ≠ 0 by linarith]; ring
      simp_rw [hsum]
      have h0 : Tendsto (fun K : ℕ ↦ 1 / (2 * (2 * (K : ℝ) + 1))) atTop (nhds 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.const_mul_atTop two_pos (tendsto_atTop_add_const_right atTop (1 : ℝ)
            (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)))
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
    simpa using hpos.neg
  have h := ((hasSum_odd_sq.mul_left (1 / 2 : ℝ)).add hodd2).add htel
  rw [show (1 / 2 : ℝ) * (Real.pi ^ 2 / 8) + (1 / 2 : ℝ) * (Real.pi ^ 2 / 8 - 1) + -(1 / 2 : ℝ) =
    Real.pi ^ 2 / 8 - 1 by ring] at h
  refine h.congr_fun fun n ↦ ?_
  push_cast; set u : ℝ := (n : ℝ)
  have hu1 : 2 * u + 1 ≠ 0 := by dsimp [u]; linarith
  have hu2 : 2 * u + 3 ≠ 0 := by dsimp [u]; linarith
  rw [show 2 * (u + 1) + 1 = 2 * u + 3 by ring, show 2 * (u + 1) - 1 = 2 * u + 1 by ring,
    show 4 * (u + 1) ^ 2 - 1 = (2 * u + 1) * (2 * u + 3) by ring]
  field_simp [hu1, hu2, pow_ne_zero 2 hu1, pow_ne_zero 2 hu2]; ring

private lemma antiCornerTerm_approx_bound {K n m : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ K) (hm : K + 1 ≤ m) :
    0 ≤ antiCornerTerm n m - 1 / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ∧
      antiCornerTerm n m - 1 / ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) ≤
        128 / (27 * ((K + 1 : ℕ) : ℝ) * ((m : ℝ) - (n : ℝ)) ^ 3) := by
  have hb1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hab1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
  have haK1 : ((K + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set a : ℝ := (m : ℝ); set b : ℝ := (n : ℝ)
  have hab_pos : 0 < a - b := by dsimp [a, b]; linarith
  have hapb_pos : 0 < a + b := by dsimp [a, b]; linarith
  have hsq_diff_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hKab : ((K + 1 : ℕ) : ℝ) ≤ a + b := by dsimp [a, b] at *; linarith
  have h2ab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hanti_eq : antiCornerTerm n m = 32 * (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) /
      ((4 * (a + b) ^ 2 - 1) * (4 * (a - b) ^ 2 - 1) * (2 * a ^ 2 + 2 * b ^ 2 - 1)) := by
    rw [antiCornerTerm, comTerm_def]; simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
    rw [show 4 * (b + a) ^ 2 - 1 = 4 * (a + b) ^ 2 - 1 by ring,
      show 4 * (b - a) ^ 2 - 1 = 4 * (a - b) ^ 2 - 1 by ring,
      show 2 * b ^ 2 + 2 * a ^ 2 - 1 = 2 * a ^ 2 + 2 * b ^ 2 - 1 by ring]; dsimp [a, b]; ring
  set D1 := (4 * (a + b) ^ 2 - 1) * (4 * (a - b) ^ 2 - 1) * (2 * a ^ 2 + 2 * b ^ 2 - 1)
  set D2 := 32 * (a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 + b ^ 2)
  have hD1_pos : 0 < D1 := mul_pos (mul_pos (by nlinarith) (by nlinarith)) (by nlinarith)
  have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
  have hD2_eq : D2 = (4 * (a + b) ^ 2) * (4 * (a - b) ^ 2) * (2 * (a ^ 2 + b ^ 2)) := by
    dsimp [D2]; ring
  have hD_diff_pos : 0 < D2 - D1 := by
    set X : ℝ := 4 * (a + b) ^ 2; set Y : ℝ := 4 * (a - b) ^ 2; set Z : ℝ := 2 * a ^ 2 + 2 * b ^ 2
    have hX : 1 ≤ X := by dsimp [X]; nlinarith
    have hY : 1 ≤ Y := by dsimp [Y]; nlinarith
    have hZ : 1 ≤ Z := by dsimp [Z]; nlinarith
    rw [show D2 - D1 = (X - 1) * (Y - 1) + (X - 1) * (Z - 1) + (Y - 1) * (Z - 1) +
      (X - 1) + (Y - 1) + (Z - 1) + 1 by rw [hD2_eq]; dsimp [D1, X, Y, Z]; ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
      mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hZ),
      mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hZ)]
  have hsub_eq : antiCornerTerm n m - 1 / (a ^ 2 - b ^ 2) =
      32 * (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) * (D2 - D1) / (D1 * D2) := by
    rw [hanti_eq, div_sub_div _ _ hD1_pos.ne' hsq_diff_pos.ne',
      div_eq_div_iff (mul_ne_zero hD1_pos.ne' hsq_diff_pos.ne')
        (mul_ne_zero hD1_pos.ne' hD2_pos.ne')]; dsimp [D2]; ring
  have hD_diff_le : D2 - D1 ≤ 32 * (a + b) ^ 4 := by
    rw [hD2_eq]; dsimp [D1]
    have h1 : (a - b) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    have h2 : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    have h3 : (a + b) ^ 2 * (a - b) ^ 2 ≤ (a + b) ^ 4 :=
      (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by ring)
    have h4 : (a - b) ^ 2 * (a ^ 2 + b ^ 2) ≤ (a + b) ^ 4 :=
      (mul_le_mul h1 h2 (by positivity) (sq_nonneg _)).trans_eq (by ring)
    have h5 : (a + b) ^ 2 * (a ^ 2 + b ^ 2) ≤ (a + b) ^ 4 :=
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by ring)
    nlinarith
  have hD1_ge : (27 / 2 : ℝ) * (a + b) ^ 2 * (a - b) ^ 2 * (a ^ 2 + b ^ 2) ≤ D1 := by
    dsimp [D1]
    have hprod := mul_le_mul
      (mul_le_mul (by nlinarith : 3 * (a + b) ^ 2 ≤ 4 * (a + b) ^ 2 - 1)
        (by nlinarith : 3 * (a - b) ^ 2 ≤ 4 * (a - b) ^ 2 - 1)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg _)) (by nlinarith))
      (by nlinarith : (3 / 2 : ℝ) * (a ^ 2 + b ^ 2) ≤ 2 * a ^ 2 + 2 * b ^ 2 - 1)
      (by positivity) (mul_nonneg (by nlinarith) (by nlinarith))
    linarith
  have hD1D2 : 432 * (a + b) ^ 4 * (a - b) ^ 4 * (a ^ 2 + b ^ 2) ^ 2 ≤ D1 * D2 := by
    set U : ℝ := (a + b) ^ 2 * (a - b) ^ 2 * (a ^ 2 + b ^ 2)
    have hD2U : D2 = 32 * U := by dsimp [D2, U]; ring
    have hU_eq : 432 * (a + b) ^ 4 * (a - b) ^ 4 * (a ^ 2 + b ^ 2) ^ 2 =
        ((27 / 2 : ℝ) * U) * (32 * U) := by dsimp [U]; ring
    have hD1U : (27 / 2 : ℝ) * U ≤ D1 := by dsimp [U]; linarith [hD1_ge]
    rw [hD2U, hU_eq]; exact mul_le_mul_of_nonneg_right hD1U (by dsimp [U]; positivity)
  clear_value D1 D2
  refine ⟨by rw [hsub_eq]; exact div_nonneg (by positivity) (by positivity), ?_⟩
  rw [hsub_eq]
  have hnum_le : 32 * (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) * (D2 - D1) ≤
      1024 * (a + b) ^ 5 * (a - b) * (a ^ 2 + b ^ 2) := by
    rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring]
    exact (mul_le_mul_of_nonneg_left hD_diff_le (by positivity)).trans_eq (by ring)
  set Q : ℝ := (a + b) ^ 4 * (a - b) ^ 4 * (a ^ 2 + b ^ 2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hden_pos : 0 < 432 * Q * (a ^ 2 + b ^ 2) := by dsimp [Q]; positivity
  have hden_eq : 432 * (a + b) ^ 4 * (a - b) ^ 4 * (a ^ 2 + b ^ 2) ^ 2 =
      432 * Q * (a ^ 2 + b ^ 2) := by
    dsimp [Q]; generalize (a + b) = u; generalize (a - b) = v; generalize (a ^ 2 + b ^ 2) = w; ring
  have hquot : 1024 * (a + b) ^ 5 * (a - b) * (a ^ 2 + b ^ 2) / (432 * Q * (a ^ 2 + b ^ 2)) ≤
      128 / (27 * ((K + 1 : ℕ) : ℝ) * (a - b) ^ 3) := by
    rw [div_le_div_iff₀ hden_pos (mul_pos (by positivity) (pow_pos hab_pos 3))]
    have hstep1 : (a + b) * ((K + 1 : ℕ) : ℝ) ≤ (a + b) ^ 2 :=
      (mul_le_mul_of_nonneg_left hKab hapb_pos.le).trans_eq (sq (a + b)).symm
    set P : ℝ := 27648 * Q
    have hP : 0 ≤ P := by positivity
    have hlhs : 1024 * (a + b) ^ 5 * (a - b) * (a ^ 2 + b ^ 2) *
        (27 * ((K + 1 : ℕ) : ℝ) * (a - b) ^ 3) = P * ((a + b) * ((K + 1 : ℕ) : ℝ)) := by
      dsimp [P, Q]; generalize (a + b) = u; generalize (a - b) = v
      generalize (a ^ 2 + b ^ 2) = w; generalize ((K + 1 : ℕ) : ℝ) = z; ring
    have hrhs : (27648 * Q) * (2 * (a ^ 2 + b ^ 2)) = 128 * (432 * Q * (a ^ 2 + b ^ 2)) := by
      generalize Q = q; generalize (a ^ 2 + b ^ 2) = w; ring
    rw [hlhs]
    exact ((mul_le_mul_of_nonneg_left hstep1 hP).trans (mul_le_mul_of_nonneg_left h2ab hP)).trans_eq
      hrhs
  clear_value Q
  rw [hden_eq] at hD1D2
  exact (div_le_div₀ (by positivity) hnum_le hden_pos hD1D2).trans hquot

private lemma tsum_inv_pow_three_shift_le {r : ℕ} (hr : 1 ≤ r) :
    ∑' k : ℕ, 1 / (((k + r : ℕ) : ℝ) ^ 3) ≤ 3 / (2 * (r : ℝ) ^ 2) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsum : Summable (fun k : ℕ ↦ 1 / (((k + r : ℕ) : ℝ) ^ 3)) := by
    simpa [one_div] using (summable_nat_add_iff r).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, zero_add]
  let G : ℕ → ℝ := fun k ↦ 1 / (2 * (((k + r : ℕ) : ℝ) ^ 2))
  have hstep : ∀ k : ℕ, 1 / (((k + 1 + r : ℕ) : ℝ) ^ 3) ≤ G k - G (k + 1) := by
    intro k; dsimp [G]; push_cast
    set x : ℝ := (k : ℝ) + (r : ℝ)
    have hx : 1 ≤ x := by
      change 1 ≤ (k : ℝ) + (r : ℝ); linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (2 * (x + 1) ^ 2 - 2 * x ^ 2) * (x + 1) ^ 3 - 2 * x ^ 2 * (x + 1) ^ 2 * 2 =
        2 * (3 * x + 1) * (x + 1) ^ 2 := by ring
    nlinarith [show 0 ≤ 2 * (3 * x + 1) * (x + 1) ^ 2 by positivity]
  have htail_le : ∑' k : ℕ, 1 / (((k + 1 + r : ℕ) : ℝ) ^ 3) ≤ 1 / (2 * (r : ℝ) ^ 2) := by
    refine le_of_tendsto ((summable_nat_add_iff 1).mpr hsum).hasSum.tendsto_sum_nat
      (Eventually.of_forall fun K ↦ ?_)
    calc ∑ k ∈ Finset.range K, 1 / (((k + 1 + r : ℕ) : ℝ) ^ 3)
        ≤ ∑ k ∈ Finset.range K, (G k - G (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = G 0 - G K := Finset.sum_range_sub' G K
      _ ≤ 1 / (2 * (r : ℝ) ^ 2) := by simpa [G] using sub_le_self (G 0) (by positivity)
  have h0_le : 1 / (r : ℝ) ^ 3 ≤ 1 / (r : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (r : ℝ)]
  have h32 : 1 / (r : ℝ) ^ 2 + 1 / (2 * (r : ℝ) ^ 2) = 3 / (2 * (r : ℝ) ^ 2) := by ring
  linarith

private lemma finset_Icc_succ {a m : ℕ} (ham : a ≤ m + 1) :
    Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
  ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_inv_sq_Icc_le (K : ℕ) :
    ∑ r ∈ Finset.Icc 1 K, 1 / ((r : ℝ) ^ 2) ≤ 2 := by
  have hbound : ∀ m : ℕ, 1 ≤ m → ∑ r ∈ Finset.Icc 1 m, 1 / ((r : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp; norm_num
    | succ m hm ih =>
      have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      rw [finset_Icc_succ (by omega), Finset.sum_insert (by simp)]; linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · exact (hbound K hK).trans (sub_le_self _ (by positivity))

private lemma hasSum_inv_sq_sub_sq_corner {K n : ℕ} (hn1 : 1 ≤ n) (hnK : n ≤ K) :
    HasSum (fun k : ℕ ↦ 1 / (((k + K + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))
      ((1 / (2 * (n : ℝ))) * ∑ r ∈ Finset.Icc (K + 1 - n) (K + n), 1 / (r : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnK_real : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
  let H : ℕ → ℝ := fun M ↦ ∑ r ∈ Finset.Icc 1 M, 1 / (r : ℝ)
  have hH_succ : ∀ m : ℕ, H (m + 1) = H m + 1 / ((m + 1 : ℕ) : ℝ) := fun m ↦ by
    simp [H, finset_Icc_succ (by omega : 1 ≤ m + 1), Finset.sum_insert, add_comm]
  have hpart : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, 1 / (((k + K + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) =
        (1 / (2 * (n : ℝ))) *
          ((H (K + n) - H (K - n)) - (H (K + M + n) - H (K + M - n))) := by
    intro M; induction M with
    | zero => simp [H]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show K + (M + 1) + n = (K + M + n) + 1 by omega,
        show K + (M + 1) - n = (K + M - n) + 1 by omega, hH_succ, hH_succ]
      push_cast; rw [Nat.cast_sub (show n ≤ K + M by omega)]; push_cast
      set k' : ℝ := (K : ℝ); set m' : ℝ := (M : ℝ); set n' : ℝ := (n : ℝ)
      have hm'_nn : 0 ≤ m' := Nat.cast_nonneg M
      have hd1 : k' + m' - n' + 1 ≠ 0 := by dsimp [k', n'] at *; linarith
      have hd2 : (m' + k' + 1) ^ 2 - n' ^ 2 ≠ 0 := by dsimp [k', n'] at *; nlinarith
      have hd3 : k' + m' + n' + 1 ≠ 0 := by dsimp [k', n'] at *; linarith
      clear_value k' m' n'
      field_simp [hn_pos.ne', hd1, hd2, hd3]; ring
  have hIcc_diff : ∀ a b : ℕ, a ≤ b →
      H b - H a = ∑ r ∈ Finset.Icc (a + 1) b, 1 / (r : ℝ) := fun a b hab ↦ by
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    simp only [H, hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hH_diff : H (K + n) - H (K - n) = ∑ r ∈ Finset.Icc (K + 1 - n) (K + n), 1 / (r : ℝ) := by
    rw [hIcc_diff (K - n) (K + n) (by omega), show K - n + 1 = K + 1 - n by omega]
  have htail0 : Tendsto (fun M : ℕ ↦ H (K + M + n) - H (K + M - n)) atTop (nhds 0) := by
    have hupper : ∀ M : ℕ,
        H (K + M + n) - H (K + M - n) ≤ (2 * (n : ℝ)) / ((M + 1 : ℕ) : ℝ) := fun M ↦ by
      rw [hIcc_diff (K + M - n) (K + M + n) (by omega)]
      have hcard : (Finset.Icc (K + M - n + 1) (K + M + n)).card = 2 * n := by
        rw [Nat.card_Icc]; omega
      calc ∑ r ∈ Finset.Icc (K + M - n + 1) (K + M + n), 1 / (r : ℝ)
          ≤ ∑ _ ∈ Finset.Icc (K + M - n + 1) (K + M + n), 1 / ((M + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun r hr ↦ one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (show M + 1 ≤ r by rw [Finset.mem_Icc] at hr; omega))
        _ = (2 * (n : ℝ)) / ((M + 1 : ℕ) : ℝ) := by
            simp [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
    have hnn : ∀ M : ℕ, 0 ≤ H (K + M + n) - H (K + M - n) := fun M ↦ by
      rw [hIcc_diff (K + M - n) (K + M + n) (by omega)]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have h0 : Tendsto (fun M : ℕ ↦ (2 * (n : ℝ)) / ((M + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := 2 * (n : ℝ))).div_atTop
        (Tendsto.congr (fun M ↦ by push_cast; ring)
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hnn hupper
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) < ((k + K + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2 := by push_cast; nlinarith
    positivity]
  simp_rw [hpart, hH_diff]
  simpa using ((tendsto_const_nhds
    (x := ∑ r ∈ Finset.Icc (K + 1 - n) (K + n), 1 / (r : ℝ))).sub htail0).const_mul
    (1 / (2 * (n : ℝ)))

private noncomputable def mercatorWeight (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.log ((1 + x) / (1 - x)) / (2 * x)

private lemma hasSum_mercatorWeight {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ ↦ x ^ (2 * k) / (2 * (k : ℝ) + 1)) (mercatorWeight x) := by
  by_cases h0 : x = 0
  · subst h0
    have heq : (fun k : ℕ ↦ (0 : ℝ) ^ (2 * k) / (2 * (k : ℝ) + 1)) =
        fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := funext fun k ↦ by cases k <;> simp
    rw [heq, mercatorWeight, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    exact hasSum_single 0 fun k hk ↦ ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)
  · have habs : |x| < 1 := by rw [abs_of_pos (lt_of_le_of_ne hx0 (Ne.symm h0))]; exact hx1
    have hs := (Real.hasSum_log_sub_log_of_abs_lt_one habs).mul_left (1 / (2 * x))
    rw [show (1 / (2 * x)) * (Real.log (1 + x) - Real.log (1 - x)) = mercatorWeight x by
      rw [mercatorWeight, ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim),
        ← Real.log_div (by linarith) (by linarith)]; ring] at hs
    exact hs.congr_fun fun k ↦ by rw [pow_succ']; field_simp [h0]

private lemma sum_pow_even_sandwich {K : ℕ} (hK : 1 ≤ K) (k : ℕ) :
    (((K - 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ≤
      (1 / (K : ℝ)) * ∑ n ∈ Finset.range (K - 1), (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k) ∧
      (1 / (K : ℝ)) * ∑ n ∈ Finset.range (K - 1), (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k) ≤
        1 / (2 * (k : ℝ) + 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmean : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      (2 * (k : ℝ) + 1) * u ^ (2 * k) * (v - u) ≤ v ^ (2 * k + 1) - u ^ (2 * k + 1) ∧
      v ^ (2 * k + 1) - u ^ (2 * k + 1) ≤ (2 * (k : ℝ) + 1) * v ^ (2 * k) * (v - u) := by
    intro u v hu huv; have hv : 0 ≤ v := hu.trans huv
    have hid : v ^ (2 * k + 1) - u ^ (2 * k + 1) =
        (v - u) * ∑ j ∈ Finset.range (2 * k + 1), v ^ j * u ^ (2 * k - j) :=
      ((geom_sum₂_mul v u (2 * k + 1)).symm.trans (mul_comm _ _)).trans (by simp)
    have hconst : ∀ w : ℝ, (2 * (k : ℝ) + 1) * w = ∑ _ ∈ Finset.range (2 * k + 1), w := fun w ↦ by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hid, mul_comm ((2 * (k : ℝ) + 1) * u ^ (2 * k)),
      mul_comm ((2 * (k : ℝ) + 1) * v ^ (2 * k))]
    refine ⟨mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr huv),
      mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr huv)⟩
    · rw [hconst]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc u ^ (2 * k) = u ^ j * u ^ (2 * k - j) := by rw [← pow_add]; congr 1; omega
        _ ≤ v ^ j * u ^ (2 * k - j) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv j) (pow_nonneg hu _)
    · rw [hconst]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc v ^ j * u ^ (2 * k - j) ≤ v ^ j * v ^ (2 * k - j) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv (2 * k - j)) (pow_nonneg hv j)
        _ = v ^ (2 * k) := by rw [← pow_add]; congr 1; omega
  have hstep : ∀ n : ℕ,
      ((((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) -
        ((n : ℝ) / (K : ℝ)) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) ≤
      (1 / (K : ℝ)) * (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k) ∧
      (1 / (K : ℝ)) * (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k) ≤
        ((((n + 2 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) -
          (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) := by
    intro n
    have h1 := (hmean (by positivity) (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) hK_pos.le)).2
    have h2 := (hmean (by positivity) (div_le_div_of_nonneg_right
      (by exact_mod_cast (show n + 1 ≤ n + 2 by omega) :
        ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ)) hK_pos.le)).1
    have hsub1 : ((n + 1 : ℕ) : ℝ) / (K : ℝ) - (n : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
      push_cast; field_simp [hK_pos.ne']; ring
    have hsub2 : ((n + 2 : ℕ) : ℝ) / (K : ℝ) - ((n + 1 : ℕ) : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
      push_cast; field_simp [hK_pos.ne']; ring
    rw [hsub1] at h1; rw [hsub2] at h2
    exact ⟨(div_le_iff₀ (by positivity)).mpr (by nlinarith),
      (le_div_iff₀ (by positivity)).mpr (by nlinarith)⟩
  rw [Finset.mul_sum]; constructor
  · have htel := Finset.sum_range_sub (fun n ↦ ((n : ℝ) / (K : ℝ)) ^ (2 * k + 1)) (K - 1)
    simp only [Nat.cast_zero, zero_div, zero_pow (Nat.succ_ne_zero _), sub_zero] at htel
    calc (((K - 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
        = (∑ n ∈ Finset.range (K - 1), ((((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) -
            ((n : ℝ) / (K : ℝ)) ^ (2 * k + 1))) / (2 * (k : ℝ) + 1) := by rw [htel]
      _ = ∑ n ∈ Finset.range (K - 1), ((((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) -
            ((n : ℝ) / (K : ℝ)) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) := Finset.sum_div _ _ _
      _ ≤ _ := Finset.sum_le_sum fun n _ ↦ (hstep n).1
  · have htel := Finset.sum_range_sub (fun n ↦ (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1)) (K - 1)
    have htel' : ∑ x ∈ Finset.range (K - 1), (((x + 2 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) -
        ∑ x ∈ Finset.range (K - 1), (((x + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) =
        (((K - 1 + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) - ((1 : ℝ) / (K : ℝ)) ^ (2 * k + 1) := by
      simpa [Nat.add_assoc] using htel
    have hdiv : ((K - 1 + 1 : ℕ) : ℝ) / (K : ℝ) = 1 := by
      rw [show K - 1 + 1 = K by omega, div_self hK_pos.ne']
    calc ∑ n ∈ Finset.range (K - 1), (1 / (K : ℝ)) * (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k)
        ≤ ∑ n ∈ Finset.range (K - 1), ((((n + 2 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) -
            (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) :=
          Finset.sum_le_sum fun n _ ↦ (hstep n).2
      _ = ((((K - 1 + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k + 1) -
            ((1 : ℝ) / (K : ℝ)) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1) := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, htel']
      _ ≤ 1 / (2 * (k : ℝ) + 1) := by
          rw [hdiv, one_pow]
          exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg (by positivity) _))
            (by positivity)

private lemma log_diff_le_inv {r : ℕ} (hr : 1 ≤ r) :
    Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) ≤ 1 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div hr1_pos.ne' hr_pos.ne']
  have hle := Real.log_le_sub_one_of_pos (div_pos hr1_pos hr_pos)
  have heq : ((r + 1 : ℕ) : ℝ) / (r : ℝ) - 1 = 1 / (r : ℝ) := by
    push_cast; field_simp [hr_pos.ne']; ring
  linarith

private lemma inv_le_log_diff {r : ℕ} (hr : 2 ≤ r) :
    1 / (r : ℝ) ≤ Real.log (r : ℝ) - Real.log ((r - 1 : ℕ) : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r - 1 by omega)
  have hle := Real.log_le_sub_one_of_pos (div_pos hr1_pos hr_pos)
  rw [Real.log_div hr1_pos.ne' hr_pos.ne'] at hle
  have heq : ((r - 1 : ℕ) : ℝ) / (r : ℝ) - 1 = -(1 / (r : ℝ)) := by
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; field_simp [hr_pos.ne']; ring
  linarith

private lemma sum_Icc_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Icc a b, (f (r + 1) - f r) = f (b + 1) - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [finset_Icc_succ (by omega), Finset.sum_insert (by simp), ih]; ring

private lemma tendsto_antiCornerTerm_corner :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, ∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1))
      atTop (nhds (Real.pi ^ 2 / 8)) := by
  let L : ℕ → ℝ := fun K ↦ ∑ n ∈ Finset.range K,
    ∑' k : ℕ, 1 / (((k + K + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2)
  have happrox : ∀ K : ℕ,
      0 ≤ (∑ n ∈ Finset.range K, ∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1)) - L K ∧
        (∑ n ∈ Finset.range K, ∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1)) - L K ≤
          128 / (9 * ((K + 1 : ℕ) : ℝ)) := by
    intro K; dsimp [L]; rw [← Finset.sum_sub_distrib]
    have hrow : ∀ n ∈ Finset.range K,
        0 ≤ (∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1)) -
            (∑' k : ℕ, 1 / (((k + K + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2)) ∧
          (∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1)) -
            (∑' k : ℕ, 1 / (((k + K + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
            (128 / (27 * ((K + 1 : ℕ) : ℝ))) * (3 / (2 * ((K - n : ℕ) : ℝ) ^ 2)) := by
      intro n hn; have hnK : n + 1 ≤ K := Finset.mem_range.mp hn
      have hsub : ∀ k : ℕ, ((k + K + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = ((k + (K - n) : ℕ) : ℝ) :=
        fun k ↦ by push_cast [Nat.cast_sub (show n ≤ K by omega)]; ring
      have hs2 := (hasSum_inv_sq_sub_sq_corner (Nat.succ_pos n) hnK).summable
      have hs_maj : Summable (fun k : ℕ ↦
          128 / (27 * ((K + 1 : ℕ) : ℝ) * (((k + K + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 3)) := by
        have h3 : Summable (fun k : ℕ ↦ 1 / (((k + (K - n) : ℕ) : ℝ) ^ 3)) := by
          simpa [one_div] using (summable_nat_add_iff (K - n)).mpr
            (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
        exact (h3.mul_left (128 / (27 * ((K + 1 : ℕ) : ℝ)))).congr fun k ↦ by rw [hsub k]; ring
      have hbnd := fun k ↦
        antiCornerTerm_approx_bound (Nat.succ_pos n) hnK (by omega : K + 1 ≤ k + K + 1)
      have hdiff_s := hs_maj.of_nonneg_of_le (fun k ↦ (hbnd k).1) (fun k ↦ (hbnd k).2)
      have hs1 : Summable (fun k : ℕ ↦ antiCornerTerm (n + 1) (k + K + 1)) := by
        simpa using hdiff_s.add hs2
      rw [← Summable.tsum_sub hs1 hs2]; refine ⟨tsum_nonneg fun k ↦ (hbnd k).1, ?_⟩
      calc ∑' k : ℕ, (antiCornerTerm (n + 1) (k + K + 1) -
              1 / (((k + K + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2))
          ≤ ∑' k : ℕ, 128 / (27 * ((K + 1 : ℕ) : ℝ) *
              (((k + K + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 3) :=
            hdiff_s.tsum_le_tsum (fun k ↦ (hbnd k).2) hs_maj
        _ = (128 / (27 * ((K + 1 : ℕ) : ℝ))) * ∑' k : ℕ, 1 / (((k + (K - n) : ℕ) : ℝ) ^ 3) := by
            rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [hsub k]; ring
        _ ≤ (128 / (27 * ((K + 1 : ℕ) : ℝ))) * (3 / (2 * ((K - n : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (tsum_inv_pow_three_shift_le (by omega)) (by positivity)
    refine ⟨Finset.sum_nonneg fun n hn ↦ (hrow n hn).1, ?_⟩
    calc ∑ n ∈ Finset.range K,
          ((∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1)) -
            (∑' k : ℕ, 1 / (((k + K + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2)))
        ≤ (128 / (27 * ((K + 1 : ℕ) : ℝ))) * (3 / 2) *
            ∑ n ∈ Finset.range K, 1 / (((K - n : ℕ) : ℝ) ^ 2) := by
          simp_rw [Finset.mul_sum]
          exact (Finset.sum_le_sum fun n hn ↦ (hrow n hn).2).trans_eq
            (Finset.sum_congr rfl fun n _ ↦ by ring)
      _ = (128 / (27 * ((K + 1 : ℕ) : ℝ))) * (3 / 2) *
            ∑ r ∈ Finset.Icc 1 K, 1 / ((r : ℝ) ^ 2) := by
          congr 1; refine Finset.sum_bij (fun n _ ↦ K - n)
            (fun n hn ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hn; omega, by omega⟩)
            (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_range] at hn₁ hn₂; omega)
            (fun r hr ↦ ⟨K - r, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega),
              by rw [Finset.mem_Icc] at hr; omega⟩) fun _ _ ↦ rfl
      _ ≤ (128 / (27 * ((K + 1 : ℕ) : ℝ))) * (3 / 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le K) (by positivity)
      _ = 128 / (9 * ((K + 1 : ℕ) : ℝ)) := by ring
  have hL_eq : ∀ K : ℕ, L K = ∑ n ∈ Finset.range K,
      (1 / (2 * ((n + 1 : ℕ) : ℝ))) * ∑ r ∈ Finset.Icc (K - n) (K + n + 1), 1 / (r : ℝ) :=
    fun K ↦ Finset.sum_congr rfl fun n hn ↦ by
      rw [(hasSum_inv_sq_sub_sq_corner (Nat.succ_pos n) (Finset.mem_range.mp hn)).tsum_eq]
      congr 2; rw [show K + 1 - (n + 1) = K - n by omega, show K + (n + 1) = K + n + 1 by omega]
  have hlog_div_eq : ∀ {M n : ℕ}, n + 2 ≤ M →
      Real.log (((M + n + 1 : ℕ) : ℝ)) - Real.log (((M - n - 1 : ℕ) : ℝ)) =
        Real.log ((1 + ((n + 1 : ℕ) : ℝ) / (M : ℝ)) /
          (1 - ((n + 1 : ℕ) : ℝ) / (M : ℝ))) := by
    intro M n hnM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hMn_pos : (0 : ℝ) < ((M - n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ M - n - 1 by omega)
    rw [← Real.log_div (by positivity) hMn_pos.ne']; congr 1
    have hMn_sub : ((M - n - 1 : ℕ) : ℝ) = (M : ℝ) - (n : ℝ) - 1 := by
      rw [show M - n - 1 = M - (n + 1) by omega, Nat.cast_sub (show n + 1 ≤ M by omega)]
      push_cast; ring
    have hdiv : (1 + ((n + 1 : ℕ) : ℝ) / (M : ℝ)) / (1 - ((n + 1 : ℕ) : ℝ) / (M : ℝ)) =
        ((M : ℝ) + (n : ℝ) + 1) / ((M : ℝ) - (n : ℝ) - 1) := by
      push_cast
      rw [show 1 + ((n : ℝ) + 1) / (M : ℝ) = ((M : ℝ) + (n : ℝ) + 1) / (M : ℝ) by
          field_simp [hM_pos.ne']; ring,
        show 1 - ((n : ℝ) + 1) / (M : ℝ) = ((M : ℝ) - (n : ℝ) - 1) / (M : ℝ) by
          field_simp [hM_pos.ne']; ring, div_div_div_cancel_right₀ hM_pos.ne']
    rw [hMn_sub, hdiv]; push_cast; ring
  have hcoef_id : ∀ {M x D : ℝ}, M ≠ 0 → x ≠ 0 →
      (1 / M) * (D / (2 * (x / M))) = (1 / (2 * x)) * D := fun hM hx ↦ by field_simp [hM, hx]
  have hL_lower : ∀ K : ℕ, (1 / ((K + 1 : ℕ) : ℝ)) *
      ∑ n ∈ Finset.range K, mercatorWeight (((n + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤ L K := by
    intro K; rw [hL_eq K, Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnK : n + 1 ≤ K := Finset.mem_range.mp hn
    have hlog_sum : Real.log (((K + n + 2 : ℕ) : ℝ)) - Real.log (((K - n : ℕ) : ℝ)) ≤
        ∑ r ∈ Finset.Icc (K - n) (K + n + 1), 1 / (r : ℝ) := by
      have htel := sum_Icc_sub (fun r ↦ Real.log (r : ℝ)) (show K - n ≤ K + n + 1 by omega)
      rw [show K + n + 1 + 1 = K + n + 2 by omega] at htel
      exact htel ▸ Finset.sum_le_sum fun r hr ↦
        log_diff_le_inv (by have := (Finset.mem_Icc.mp hr).1; omega)
    have hlog_id := hlog_div_eq (show n + 2 ≤ K + 1 by omega)
    rw [show K + 1 + n + 1 = K + n + 2 by omega, show K + 1 - n - 1 = K - n by omega] at hlog_id
    have hne : ((n + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mercatorWeight, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), ← hlog_id,
      hcoef_id (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hlog_sum (by positivity)
  have hL_upper : ∀ K : ℕ, 2 ≤ K →
      L K ≤ (1 / (K : ℝ)) *
        ∑ n ∈ Finset.range (K - 1), mercatorWeight (((n + 1 : ℕ) : ℝ) / (K : ℝ)) +
        (1 + Real.log (2 * (K : ℝ))) / (2 * (K : ℝ)) := by
    intro K hK2
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    rw [hL_eq K]
    conv_lhs =>
      rw [show Finset.range K = Finset.range ((K - 1) + 1) by congr 1; omega, Finset.sum_range_succ]
    conv_rhs => rw [Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun n hn ↦ ?_) ?_
    · have hnK : n + 1 ≤ K - 1 := Finset.mem_range.mp hn
      have hlog_sum : ∑ r ∈ Finset.Icc (K - n) (K + n + 1), 1 / (r : ℝ) ≤
          Real.log (((K + n + 1 : ℕ) : ℝ)) - Real.log (((K - n - 1 : ℕ) : ℝ)) := by
        have htel := sum_Icc_sub (fun r ↦ Real.log ((r - 1 : ℕ) : ℝ))
          (show K - n ≤ K + n + 1 by omega)
        simp only [Nat.add_sub_cancel] at htel
        exact htel ▸ Finset.sum_le_sum fun r hr ↦
          inv_le_log_diff (by rw [Finset.mem_Icc] at hr; omega)
      have hne : ((n + 1 : ℕ) : ℝ) / (K : ℝ) ≠ 0 := by positivity
      rw [mercatorWeight, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), ← hlog_div_eq (by omega),
        hcoef_id hK_pos.ne' (by positivity)]
      exact mul_le_mul_of_nonneg_left hlog_sum (by positivity)
    · rw [show K - (K - 1) = 1 by omega, show K + (K - 1) + 1 = 2 * K by omega,
        show K - 1 + 1 = K by omega]
      have hsp : Finset.Icc 1 (2 * K) = insert 1 (Finset.Icc 2 (2 * K)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htel := sum_Icc_sub (fun r ↦ Real.log ((r - 1 : ℕ) : ℝ)) (show 2 ≤ 2 * K by omega)
      simp only [Nat.add_sub_cancel] at htel
      have hrest : ∑ r ∈ Finset.Icc 2 (2 * K), 1 / (r : ℝ) ≤ Real.log (2 * (K : ℝ)) :=
        (Finset.sum_le_sum fun r hr ↦ inv_le_log_diff (Finset.mem_Icc.mp hr).1).trans_eq
          (by rw [htel]; simp)
      rw [hsp, Finset.sum_insert (by simp)]; simp only [Nat.cast_one, div_one]
      calc (1 / (2 * (K : ℝ))) * (1 + ∑ r ∈ Finset.Icc 2 (2 * K), 1 / (r : ℝ))
          ≤ (1 / (2 * (K : ℝ))) * (1 + Real.log (2 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 + Real.log (2 * (K : ℝ))) / (2 * (K : ℝ)) := by ring
  have hriem_upper : ∀ K : ℕ, 2 ≤ K →
      (1 / (K : ℝ)) *
        ∑ n ∈ Finset.range (K - 1), mercatorWeight (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ≤
        Real.pi ^ 2 / 8 := by
    intro K hK2
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have hhs : ∀ n ∈ Finset.range (K - 1),
        HasSum (fun k : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k) / (2 * (k : ℝ) + 1))
          (mercatorWeight (((n + 1 : ℕ) : ℝ) / (K : ℝ))) := fun n hn ↦
      hasSum_mercatorWeight (by positivity) (by
        rw [div_lt_one hK_pos]
        exact_mod_cast (show n + 1 < K by rw [Finset.mem_range] at hn; omega))
    have hsum_fin : Summable (fun k : ℕ ↦
        ∑ n ∈ Finset.range (K - 1),
          (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k) / (2 * (k : ℝ) + 1)) :=
      summable_sum fun n hn ↦ (hhs n hn).summable
    rw [Finset.sum_congr rfl fun n hn ↦ (hhs n hn).tsum_eq.symm,
      ← Summable.tsum_finsetSum fun n hn ↦ (hhs n hn).summable, ← tsum_mul_left]
    calc ∑' k : ℕ, (1 / (K : ℝ)) *
          ∑ n ∈ Finset.range (K - 1),
            (((n + 1 : ℕ) : ℝ) / (K : ℝ)) ^ (2 * k) / (2 * (k : ℝ) + 1)
        ≤ ∑' k : ℕ, 1 / ((2 * (k : ℝ) + 1) ^ 2) := by
          refine (hsum_fin.mul_left _).tsum_le_tsum (fun k ↦ ?_) hasSum_odd_sq.summable
          rw [← Finset.sum_div, ← mul_div_assoc]
          exact (div_le_div_of_nonneg_right (sum_pow_even_sandwich (by omega) k).2
            (by positivity)).trans_eq (by field_simp [show 2 * (k : ℝ) + 1 ≠ 0 by positivity])
      _ = Real.pi ^ 2 / 8 := hasSum_odd_sq.tsum_eq
  let lowerSeq : ℕ → ℕ → ℝ := fun M K ↦ ∑ k ∈ Finset.range M,
    (((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ (2 * k + 1)) / ((2 * (k : ℝ) + 1) ^ 2)
  have hriem_lower : ∀ M K : ℕ, lowerSeq M K ≤ L K := by
    intro M K
    have hpart : ∀ n ∈ Finset.range K,
        ∑ k ∈ Finset.range M,
          (((n + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ (2 * k) / (2 * (k : ℝ) + 1) ≤
        mercatorWeight (((n + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) := fun n hn ↦ by
      have hlt : ((n + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (show n + 1 < K + 1 by rw [Finset.mem_range] at hn; omega)
      exact ((hasSum_mercatorWeight (by positivity) hlt).summable.sum_le_tsum
        (Finset.range M) fun _ _ ↦ by positivity).trans_eq
        (hasSum_mercatorWeight (by positivity) hlt).tsum_eq
    calc lowerSeq M K
        = ∑ k ∈ Finset.range M,
            ((((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ (2 * k + 1)) / (2 * (k : ℝ) + 1)) /
              (2 * (k : ℝ) + 1) := Finset.sum_congr rfl fun k _ ↦ by rw [div_div, ← sq]
      _ ≤ ∑ k ∈ Finset.range M,
            ((1 / ((K + 1 : ℕ) : ℝ)) *
              ∑ n ∈ Finset.range K,
                (((n + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ (2 * k)) / (2 * (k : ℝ) + 1) :=
          Finset.sum_le_sum fun k _ ↦
            div_le_div_of_nonneg_right
              (sum_pow_even_sandwich (Nat.succ_pos K) k).1 (by positivity)
      _ = (1 / ((K + 1 : ℕ) : ℝ)) *
            ∑ n ∈ Finset.range K, ∑ k ∈ Finset.range M,
              (((n + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ (2 * k) / (2 * (k : ℝ) + 1) := by
          simp_rw [Finset.mul_sum, Finset.sum_div]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 / ((K + 1 : ℕ) : ℝ)) *
            ∑ n ∈ Finset.range K, mercatorWeight (((n + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpart) (by positivity)
      _ ≤ L K := hL_lower K
  have hlower_lim : ∀ M : ℕ,
      Tendsto (lowerSeq M) atTop (nhds (∑ k ∈ Finset.range M, 1 / ((2 * (k : ℝ) + 1) ^ 2))) := by
    have hratio : Tendsto (fun K : ℕ ↦ (K : ℝ) / ((K + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h0 : Tendsto (fun K : ℕ ↦ 1 / ((K + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Tendsto.congr (fun K ↦ by push_cast; ring)
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
      rw [show (fun K : ℕ ↦ (K : ℝ) / ((K + 1 : ℕ) : ℝ)) =
        fun K : ℕ ↦ 1 - 1 / ((K + 1 : ℕ) : ℝ) from funext fun K ↦ by
          push_cast; field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]; ring]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    intro M; induction M with
    | zero => simp [lowerSeq]
    | succ M ih =>
      simp only [lowerSeq, Finset.sum_range_succ] at ih ⊢
      exact ih.add (by simpa using (hratio.pow (2 * M + 1)).div_const ((2 * (M : ℝ) + 1) ^ 2))
  have herr_lim : Tendsto (fun K : ℕ ↦ (1 + Real.log (2 * (K : ℝ))) / (2 * (K : ℝ)))
      atTop (nhds 0) := by
    have h2k : Tendsto (fun K : ℕ ↦ 2 * (K : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
    have hdom : Tendsto (fun K : ℕ ↦ 1 / (2 * (K : ℝ)) + 1 / Real.sqrt (2 * (K : ℝ)))
        atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2k).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp h2k))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hlog : 0 ≤ Real.log (2 * (K : ℝ)) := Real.log_nonneg (by linarith); positivity
    · filter_upwards [eventually_ge_atTop 2] with K hK
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
      have hsq_pos : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hlog_sq : Real.log (2 * (K : ℝ)) = 2 * Real.log (Real.sqrt (2 * (K : ℝ))) := by
        rw [show (2 : ℝ) * Real.log (Real.sqrt (2 * (K : ℝ))) =
          ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (2 * (K : ℝ))) by norm_num,
          ← Real.log_pow, Real.sq_sqrt (by positivity)]
      have hlog_half := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (2 * (K : ℝ)) / 2)
      rw [Real.log_div hsq_pos.ne' two_ne_zero] at hlog_half
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
      calc (1 + Real.log (2 * (K : ℝ))) / (2 * (K : ℝ))
          ≤ (1 + Real.sqrt (2 * (K : ℝ))) / (2 * (K : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / (2 * (K : ℝ)) + 1 / Real.sqrt (2 * (K : ℝ)) := by
            have hsq := Real.mul_self_sqrt (show 0 ≤ 2 * (K : ℝ) by positivity)
            have hdist : Real.sqrt (2 * (K : ℝ)) * (1 + Real.sqrt (2 * (K : ℝ))) =
                Real.sqrt (2 * (K : ℝ)) + 2 * (K : ℝ) := by rw [mul_add, mul_one, hsq]
            field_simp [hK_pos.ne', hsq_pos.ne']; linarith
  have hL_lim : Tendsto L atTop (nhds (Real.pi ^ 2 / 8)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hasSum_odd_sq.tendsto_sum_nat) (ε / 3) (by linarith)
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (hlower_lim M)) (ε / 3) (by linarith)
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp herr_lim) ε hε
    refine ⟨max (max K₁ K₂) 2, fun K hK ↦ ?_⟩
    have hm1 := abs_lt.mp (hM M le_rfl)
    have hm2 := abs_lt.mp (hK₁ K (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK)))
    have hm3 := abs_lt.mp (hK₂ K (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)))
    have hK2 : 2 ≤ K := le_trans (le_max_right _ _) hK
    have hlo : Real.pi ^ 2 / 8 - ε < L K := by have := hriem_lower M K; linarith
    have hhi : L K < Real.pi ^ 2 / 8 + ε := by
      have := hL_upper K hK2; have := hriem_upper K hK2; linarith
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hdiff0 : Tendsto
      (fun K : ℕ ↦ (∑ n ∈ Finset.range K, ∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1)) - L K)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (128 : ℝ))).div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 9)
          (Tendsto.congr (fun K ↦ by push_cast; ring)
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))))
      (fun K ↦ (happrox K).1) (fun K ↦ (happrox K).2)
  simpa using hL_lim.add hdiff0

/-- Exact small-$\tau$ slope constant $\sum_{n=1}^\infty \lambda_n r_n^{(X)} = \pi^2 / 4$
(Fig. 1 caption, line 267). -/
theorem hasSum_eigenvalue_mul_comCoeff :
    HasSum (fun k : ℕ ↦ eigenvalue (k + 1) * comCoeff (k + 1)) (Real.pi ^ 2 / 4) := by
  have hs_anti : ∀ n : ℕ, HasSum (fun m : ℕ ↦ antiCornerTerm (n + 1) (m + 1))
      (eigenvalue (n + 1) * comCoeff (n + 1) - 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) -
        ∑' m : ℕ, symCornerTerm (n + 1) (m + 1)) := fun n ↦ by
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hs_diag : HasSum (fun m : ℕ ↦
        -(2 / (4 * (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) ^ 2 - 1)) -
          2 / (4 * (((n + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 - 1))
        (2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
      convert (hasSum_inv_four_add_sq_add_sub_sq hn1).mul_left (-2 : ℝ) using 2 <;> ring
    have h0 : HasSum (fun m : ℕ ↦ eigenvalue (n + 1) * comTerm (n + 1) (m + 1) 0)
        (eigenvalue (n + 1) * comCoeff (n + 1)) := by
      simpa using (hasSum_comTerm hn1 0).mul_left (eigenvalue (n + 1))
    exact ((h0.sub hs_diag).sub (hasSum_symCornerTerm_row hn1).summable.hasSum).congr_fun fun m ↦ by
      rw [eigenvalue_mul_comTerm_split hn1 (Nat.succ_pos m)]; ring
  have hpart_eq : ∀ K : ℕ,
      ∑ n ∈ Finset.range K, eigenvalue (n + 1) * comCoeff (n + 1) =
        (∑ n ∈ Finset.range K, 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1)) +
          (∑ n ∈ Finset.range K, 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) ^ 2) +
          (∑ n ∈ Finset.range K, ∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1)) := by
    intro K
    have hrow : ∀ n ∈ Finset.range K,
        eigenvalue (n + 1) * comCoeff (n + 1) =
          2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) +
            2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1) ^ 2 +
            ((∑ m ∈ Finset.range K, antiCornerTerm (n + 1) (m + 1)) +
              ∑' k : ℕ, antiCornerTerm (n + 1) (k + K + 1)) := by
      intro n _; have heq := (hs_anti n).tsum_eq
      rw [(hasSum_symCornerTerm_row (Nat.succ_pos n)).tsum_eq] at heq
      have hsp := ((hs_anti n).summable.sum_add_tsum_nat_add K).symm; linarith
    rw [Finset.sum_congr rfl hrow]; simp_rw [Finset.sum_add_distrib]
    rw [sum_antiCornerTerm_square K]; ring
  have ht1 : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, 2 / (4 * ((n + 1 : ℕ) : ℝ) ^ 2 - 1))
      atTop (nhds 1) := by
    have h := (hasSum_inv_four_sq_sub_one.mul_left (2 : ℝ)).tendsto_sum_nat
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at h
    exact h.congr fun K ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht_tot := (ht1.add hasSum_two_div_four_sq_sub_one_sq.tendsto_sum_nat).add
    tendsto_antiCornerTerm_corner
  rw [show (1 : ℝ) + (Real.pi ^ 2 / 8 - 1) + Real.pi ^ 2 / 8 = Real.pi ^ 2 / 4 by ring] at ht_tot
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦
    mul_nonneg (eigenvalue_pos (Nat.succ_pos k)).le (comCoeff_pos (Nat.succ_pos k)).le) _).mpr
    (ht_tot.congr fun K ↦ (hpart_eq K).symm)

/-- Right-hand derivative of $N g_X(\tau)$ at $\tau = 0^+$ equals $-\pi^2 / 4$ (Fig. 1 caption). -/
theorem hasDerivWithinAt_comCovariance_zero_right {N : ℝ} (hN : N ≠ 0) :
    HasDerivWithinAt (fun τ : ℝ ↦ N * comCovariance N τ) (-(Real.pi ^ 2 / 4)) (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext x; simp [lt_iff_le_and_ne, ne_comm],
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hs_ce : Summable (fun k : ℕ ↦ comCoeff (k + 1) * eigenvalue (k + 1)) :=
    hasSum_eigenvalue_mul_comCoeff.summable.congr fun k ↦ mul_comm _ _
  let rem : ℕ → ℝ → ℝ := fun k τ ↦
    comCoeff (k + 1) * ((Real.exp (-eigenvalue (k + 1) * τ) - 1 + eigenvalue (k + 1) * τ) / τ)
  have hrem_bounds : ∀ (k : ℕ) {τ : ℝ}, 0 < τ →
      0 ≤ rem k τ ∧ rem k τ ≤ comCoeff (k + 1) * eigenvalue (k + 1) ∧
        rem k τ ≤ comCoeff (k + 1) * eigenvalue (k + 1) ^ 2 * τ := by
    intro k τ hτ; set a : ℝ := eigenvalue (k + 1)
    have ha := eigenvalue_pos (Nat.succ_pos k); have hr := comCoeff_pos (Nat.succ_pos k)
    have hlow : 0 ≤ Real.exp (-a * τ) - 1 + a * τ := by linarith [Real.add_one_le_exp (-a * τ)]
    have hup1 : Real.exp (-a * τ) - 1 + a * τ ≤ a * τ := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -a * τ ≤ 0)]
    have hup2 : Real.exp (-a * τ) - 1 + a * τ ≤ (a * τ) ^ 2 := by
      have h1 : 1 + a * τ ≤ Real.exp (a * τ) := by linarith [Real.add_one_le_exp (a * τ)]
      have h2 : Real.exp (-a * τ) ≤ (1 + a * τ)⁻¹ := by
        rw [show -a * τ = -(a * τ) by ring, Real.exp_neg]; exact inv_anti₀ (by positivity) h1
      have hden : 0 < 1 + a * τ := by positivity
      have h3 : (1 + a * τ)⁻¹ - 1 + a * τ ≤ (a * τ) ^ 2 := by
        rw [inv_eq_one_div, ← le_sub_iff_add_le, div_sub_one hden.ne', div_le_iff₀ hden]
        nlinarith [sq_nonneg (a * τ)]
      linarith
    exact ⟨mul_nonneg hr.le (div_nonneg hlow hτ.le),
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hup1 hτ.le) hr.le).trans_eq
        (by field_simp [hτ.ne']),
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hup2 hτ.le) hr.le).trans_eq
        (by field_simp [hτ.ne'])⟩
  have hslope_eq : ∀ {τ : ℝ}, 0 < τ →
      slope (fun t : ℝ ↦ N * comCovariance N t) 0 τ + Real.pi ^ 2 / 4 = ∑' k : ℕ, rem k τ := by
    intro τ hτ
    have hfτ : N * comCovariance N τ =
        ∑' k : ℕ, comCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * τ) := by
      rw [comCovariance_def, one_div, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
      exact tsum_congr fun k ↦ by rw [abs_of_pos hτ]
    have hf0 : N * comCovariance N 0 = ∑' k : ℕ, comCoeff (k + 1) := by
      rw [comCovariance_def, one_div, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]; simp
    have hs1 : Summable (fun k : ℕ ↦ comCoeff (k + 1) * Real.exp (-eigenvalue (k + 1) * τ)) := by
      simpa [abs_of_pos hτ] using summable_comCoeff_mul_exp τ
    rw [slope_def_field, sub_zero, hfτ, hf0, ← Summable.tsum_sub hs1 summable_comCoeff,
      div_eq_inv_mul, ← tsum_mul_left, ← hasSum_eigenvalue_mul_comCoeff.tsum_eq,
      ← Summable.tsum_add ((hs1.sub summable_comCoeff).mul_left τ⁻¹)
        hasSum_eigenvalue_mul_comCoeff.summable]
    exact tsum_congr fun k ↦ by dsimp [rem]; field_simp [hτ.ne']
  have hrem_sum : ∀ {τ : ℝ}, 0 < τ → Summable (fun k : ℕ ↦ rem k τ) := fun {τ} hτ ↦
    hs_ce.of_nonneg_of_le (fun k ↦ (hrem_bounds k hτ).1) (fun k ↦ (hrem_bounds k hτ).2.1)
  have htail_lim : Tendsto
      (fun M : ℕ ↦ ∑' k : ℕ, comCoeff (k + M + 1) * eigenvalue (k + M + 1)) atTop (nhds 0) := by
    have hsplit : ∀ M : ℕ, ∑' k : ℕ, comCoeff (k + M + 1) * eigenvalue (k + M + 1) =
        (∑' k : ℕ, comCoeff (k + 1) * eigenvalue (k + 1)) -
          ∑ k ∈ Finset.range M, comCoeff (k + 1) * eigenvalue (k + 1) := fun M ↦ by
      simpa [add_assoc, add_left_comm, add_comm] using
        eq_sub_of_add_eq' (hs_ce.sum_add_tsum_nat_add M)
    simp_rw [hsplit]; simpa using (tendsto_const_nhds
      (x := ∑' k : ℕ, comCoeff (k + 1) * eigenvalue (k + 1))).sub hs_ce.hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by linarith)
  have htail_lt : ∑' k : ℕ, comCoeff (k + M + 1) * eigenvalue (k + M + 1) < ε / 2 := by
    have hnn : 0 ≤ ∑' k : ℕ, comCoeff (k + M + 1) * eigenvalue (k + M + 1) := tsum_nonneg fun k ↦
      mul_nonneg (comCoeff_pos (Nat.succ_pos _)).le (eigenvalue_pos (Nat.succ_pos _)).le
    linarith [(abs_lt.mp (hM M le_rfl)).2]
  let C : ℝ := ∑ k ∈ Finset.range M, comCoeff (k + 1) * eigenvalue (k + 1) ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (comCoeff_pos (Nat.succ_pos k)).le (sq_nonneg _)
  refine ⟨ε / (2 * (C + 1)), by positivity, fun τ hτ_mem hτ_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hτ_mem; rw [Real.dist_eq, sub_zero, abs_of_pos hτ_mem] at hτ_dist
  rw [Real.dist_eq, sub_neg_eq_add, hslope_eq hτ_mem,
    abs_of_nonneg (tsum_nonneg fun k ↦ (hrem_bounds k hτ_mem).1),
    ← (hrem_sum hτ_mem).sum_add_tsum_nat_add M]
  have hfin_lt : ∑ k ∈ Finset.range M, rem k τ < ε / 2 := by
    calc ∑ k ∈ Finset.range M, rem k τ
        ≤ C * τ := (Finset.sum_le_sum fun k _ ↦
            (hrem_bounds k hτ_mem).2.2).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ (C + 1) * τ := by nlinarith
      _ < (C + 1) * (ε / (2 * (C + 1))) := mul_lt_mul_of_pos_left hτ_dist (by positivity)
      _ = ε / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
  have htail_le : ∑' k : ℕ, rem (k + M) τ ≤
      ∑' k : ℕ, comCoeff (k + M + 1) * eigenvalue (k + M + 1) := by
    refine ((summable_nat_add_iff M).mpr (hrem_sum hτ_mem)).tsum_le_tsum (fun k ↦ ?_)
      (by simpa [add_assoc, add_left_comm, add_comm] using (summable_nat_add_iff M).mpr hs_ce)
    simpa [add_assoc, add_left_comm, add_comm] using (hrem_bounds (k + M) hτ_mem).2.1
  linarith

/-- Left-hand derivative of $N g_X(\tau)$ at $\tau = 0^-$ equals $+\pi^2 / 4$ (Fig. 1 caption). -/
theorem hasDerivWithinAt_comCovariance_zero_left {N : ℝ} (hN : N ≠ 0) :
    HasDerivWithinAt (fun τ : ℝ ↦ N * comCovariance N τ) (Real.pi ^ 2 / 4) (Set.Iic 0) 0 := by
  have hcomp := (hasDerivWithinAt_comCovariance_zero_right hN).comp_of_eq (0 : ℝ)
    (hasDerivWithinAt_neg (0 : ℝ) (Set.Iic 0))
    (fun x hx ↦ Set.mem_Ici.mpr (neg_nonneg.mpr (Set.mem_Iic.mp hx))) neg_zero.symm
  rw [show ((fun τ : ℝ ↦ N * comCovariance N τ) ∘ Neg.neg) =
    fun τ : ℝ ↦ N * comCovariance N τ from funext fun τ ↦ by simp] at hcomp
  convert hcomp using 1; ring

/-- Certified numerical value of $\pi^2 / 4 = 2.4674\dots$ (Fig. 1 caption). -/
theorem pi_sq_div_four_bounds : (2.4674 : ℝ) < Real.pi ^ 2 / 4 ∧ Real.pi ^ 2 / 4 < 2.4675 := by
  constructor <;> nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]

end Papers.arxiv_2106_11619
