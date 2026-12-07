module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uyen Le, Dmitry E. Pelinovsky, "Green's
   function for the fractional KdV equation on the periodic domain via Mittag-Leffler's
   function", arXiv:2101.02269 (v2), https://arxiv.org/abs/2101.02269, DOI:
   https://doi.org/10.1515/fca-2021-0063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerCosine
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerHankel
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerPollard
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Periodic Green's Function Carriers and Preliminaries on Mittag-Leffler Functions

Formalizes Sections 1 and 2 of Uyen Le and Dmitry E. Pelinovsky, *Green's function for the
fractional KdV equation on the periodic domain via Mittag-Leffler's function*
(`arXiv:2101.02269v2`), under standard Lean axioms:

- **Section 1 (`GreenFunction.tex` Eqs. 1.1–1.4, 3.9)**:
  - `fracLaplacianMultiplier` and `dispersionMultiplier` for $c + (-\Delta)^{\alpha/2}$ on
    $2\pi$-periodic Fourier modes;
  - `greenPartialSum` and `greenPeriodic` defining $G_{\mathbb{T}}(c, \alpha, x)$ via symmetric
    Fourier partial sums so that both the absolutely convergent regime $\alpha > 1$ and the
    conditionally convergent regime $\alpha \in (0, 1]$, $x \notin 2\pi\mathbb{Z}$, are represented
    without totalization artifacts;
  - `criticalSpeed` $c_\alpha = (\cos(\pi / \alpha))^{-\alpha}$ for $\alpha > 2$;
  - unconditional convergence for $\alpha > 1$ (including continuity and strict positivity at
    $x = 0$), Dirichlet conditional convergence for all $\alpha > 0$ and $x \notin 2\pi\mathbb{Z}$,
    divergence to $+\infty$ at $x = 0$ for $\alpha \in (0, 1]$, and the distributional fundamental
    solution identity $[c + (-\Delta)^{\alpha/2}] G_{\mathbb{T}} = \delta$ on trigonometric modes.
- **Section 2 (`GreenFunction.tex:230–355`, Lemmas 2.1–2.4, Remarks 2.1–2.4)**:
  - Lemma 2.1 (`lem_2_1_deriv_mittagLeffler`, `lem_2_1_deriv_mittagLeffler_complex`,
    `\label{deriv E}`, Eq. 2.3 `\label{E-der}`);
  - Lemma 2.2 (`lem_2_2_pollard_complete_monotone`, `rem_2_2_nonneg_self`,
    `\label{complete monotonic}`, Eq. 2.4 `\label{E-positive}`) and Remark 2.1
    (`rem_2_1_bernstein_widder`, Bernstein–Widder Laplace representation);
  - Lemma 2.3 (`lem_2_3_asymptotics_lt_two`, `lem_2_3_asymptotics_ge_two`, `\label{asymptotic-mlf}`,
    Eqs. 2.5–2.6) and Remark 2.2 (`rem_2_2_deriv_asymptotics`, termwise derivative asymptotics and
    uniform growth bounds);
  - Remark 2.3 (`rem_2_3_explicit_cases`, `rem_2_1_exp_and_cos`, `rem_2_3_one_terms_zero`,
    `\label{rem-explicit}`);
  - Lemma 2.4 (`\label{integralE}`, Eq. 2.7 `\label{integral-repr}`): cosine integral
    representation on $x \ge 0$ (`lem_2_4_repaired_nonneg`), even form $E_\alpha(-|x|^\alpha)$ on
    $\mathbb{R}$ (`lem_2_4_repaired_abs`), Statement discrepancy disproof (`GreenFunction.tex:335`,
    Eq. 2.7) of the literal $x \in \mathbb{R}$ phrasing at $\alpha = 1, x = -1$
    (`not_lem_2_4_as_printed`), and Remark 2.4 (`rem_2_4_three_zero_discrepancy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators NNReal Real Topology

/-! ### Section 1: Periodic Green's Function and Spectral Multipliers -/

/-- Fourier symbol $|n|^\alpha$ of the periodic fractional Laplacian $(-\Delta)^{\alpha/2}$ on
$\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$ (`GreenFunction.tex` Eq. 1.2). -/
def fracLaplacianMultiplier (α : ℝ) (n : ℤ) : ℝ :=
  |(n : ℝ)| ^ α

/-- Unfolding formula for `fracLaplacianMultiplier`. -/
theorem fracLaplacianMultiplier_def (α : ℝ) (n : ℤ) :
    fracLaplacianMultiplier α n = |(n : ℝ)| ^ α :=
  (rfl)

/-- Spectral multiplier $c + |n|^\alpha$ of the linear operator $c + (-\Delta)^{\alpha/2}$ on the
$n$-th Fourier mode (`GreenFunction.tex` Eqs. 1.1, 1.3). -/
def dispersionMultiplier (c α : ℝ) (n : ℤ) : ℝ :=
  c + |(n : ℝ)| ^ α

/-- Unfolding formula for `dispersionMultiplier`. -/
theorem dispersionMultiplier_def (c α : ℝ) (n : ℤ) :
    dispersionMultiplier c α n = c + |(n : ℝ)| ^ α :=
  (rfl)

/-- Symmetric $N$-th Fourier partial sum of the periodic Green's function $G_{\mathbb{T}}(x)$:
$$S_N(c, \alpha, x) = \frac{1}{2\pi} \sum_{n = -N}^{N} \frac{\cos(n x)}{c + |n|^\alpha}$$
(`GreenFunction.tex` Eq. 1.4). -/
def greenPartialSum (c α : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.cos ((n : ℝ) * x) / (c + |(n : ℝ)| ^ α)

/-- Unfolding formula for `greenPartialSum`. -/
theorem greenPartialSum_def (c α : ℝ) (N : ℕ) (x : ℝ) :
    greenPartialSum c α N x =
      (1 / (2 * Real.pi)) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.cos ((n : ℝ) * x) / (c + |(n : ℝ)| ^ α) :=
  (rfl)

/-- Periodic Green's function $G_{\mathbb{T}}(c, \alpha, x)$ of $c + (-\Delta)^{\alpha/2}$ on
$\mathbb{T}$, defined as the limit as $N \to \infty$ of the symmetric Fourier partial sums
`greenPartialSum c α N x` (`GreenFunction.tex` Eq. 1.4). -/
def greenPeriodic (c α x : ℝ) : ℝ :=
  limUnder Filter.atTop (fun N : ℕ ↦ greenPartialSum c α N x)

/-- Unfolding formula for `greenPeriodic`. -/
theorem greenPeriodic_def (c α x : ℝ) :
    greenPeriodic c α x = limUnder Filter.atTop (fun N : ℕ ↦ greenPartialSum c α N x) :=
  (rfl)

/-- Critical wave-speed threshold $c_\alpha = (\cos(\pi / \alpha))^{-\alpha}$ for $\alpha > 2$
governing convergence of the Mittag-Leffler integral representation (`GreenFunction.tex` Eq. 3.9).
-/
def criticalSpeed (α : ℝ) : ℝ :=
  (Real.cos (Real.pi / α)) ^ (-α)

/-- Unfolding formula for `criticalSpeed`. -/
theorem criticalSpeed_def (α : ℝ) :
    criticalSpeed α = (Real.cos (Real.pi / α)) ^ (-α) :=
  (rfl)

/-- For $\alpha > 2$, $\cos(\pi / \alpha) \in (0, 1)$ and $c_\alpha > 1 > 0$. -/
theorem criticalSpeed_gt_one {α : ℝ} (hα : 2 < α) :
    1 < criticalSpeed α := by
  have hα0 : 0 < α := by linarith
  have hcos_pos : 0 < Real.cos (Real.pi / α) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [div_pos Real.pi_pos hα0, Real.pi_pos]
    · rw [div_lt_div_iff₀ hα0 two_pos]; nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos (Real.pi / α) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨(div_pos Real.pi_pos hα0).le, (div_le_iff₀ hα0).mpr (by nlinarith [Real.pi_pos])⟩
      (div_pos Real.pi_pos hα0)
  rw [criticalSpeed_def, Real.rpow_neg hcos_pos.le, ← one_div]
  exact one_lt_one_div (Real.rpow_pos_of_pos hcos_pos α) (Real.rpow_lt_one hcos_pos.le hcos_lt hα0)

/-- At $\alpha = 4$, $c_4 = (\cos(\pi / 4))^{-4} = (1 / \sqrt{2})^{-4} = 4$. -/
theorem criticalSpeed_four : criticalSpeed 4 = 4 := by
  rw [criticalSpeed_def, Real.cos_pi_div_four]
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    div_pow]
  have hsq4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt two_pos.le]; norm_num
  rw [hsq4]
  norm_num

/-- One-sided cosine form of `greenPartialSum` for $\alpha > 0$:
$$S_N(c, \alpha, x) = \frac{1}{2\pi}\left(\frac{1}{c}
  + 2 \sum_{n=1}^{N} \frac{\cos(n x)}{c + n^\alpha}\right)$$
(`GreenFunction.tex` Eq. 1.4). -/
theorem greenPartialSum_eq_Icc_nat {c α : ℝ} (hα : 0 < α) (N : ℕ) (x : ℝ) :
    greenPartialSum c α N x =
      (1 / (2 * Real.pi)) *
        (1 / c + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * x) / (c + (n : ℝ) ^ α)) := by
  rw [greenPartialSum_def]
  congr 1
  induction N with
  | zero =>
    simp [Real.zero_rpow hα.ne']
  | succ m ih =>
    have hsplit_int :
        Finset.Icc (-(((m + 1 : ℕ) : ℤ))) ((m + 1 : ℕ) : ℤ) =
          insert (-(((m + 1 : ℕ) : ℤ)))
            (insert (((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : -(((m + 1 : ℕ) : ℤ)) ∉
        insert (((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : (((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit_int, Finset.sum_insert h1, Finset.sum_insert h2, ih]
    have hnat : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h3 : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hnat, Finset.sum_insert h3]
    have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hm_nn, neg_mul,
      Real.cos_neg]
    ring

/-- Evenness of `greenPartialSum`. -/
@[simp]
theorem greenPartialSum_neg (c α : ℝ) (N : ℕ) (x : ℝ) :
    greenPartialSum c α N (-x) = greenPartialSum c α N x := by
  simp only [greenPartialSum_def, mul_neg, Real.cos_neg]

/-- `2π`-periodicity of `greenPartialSum`. -/
@[simp]
theorem greenPartialSum_add_two_pi (c α : ℝ) (N : ℕ) (x : ℝ) :
    greenPartialSum c α N (x + 2 * Real.pi) = greenPartialSum c α N x := by
  rw [greenPartialSum_def, greenPartialSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hper : Real.cos ((n : ℝ) * (x + 2 * Real.pi)) = Real.cos ((n : ℝ) * x) := by
    rw [mul_add]
    exact Real.cos_periodic.int_mul n ((n : ℝ) * x)
  rw [hper]

/-- Evenness of `greenPeriodic`. -/
@[simp]
theorem greenPeriodic_neg (c α x : ℝ) :
    greenPeriodic c α (-x) = greenPeriodic c α x := by
  simp only [greenPeriodic_def, greenPartialSum_neg]

/-- `2π`-periodicity of `greenPeriodic`. -/
@[simp]
theorem greenPeriodic_add_two_pi (c α x : ℝ) :
    greenPeriodic c α (x + 2 * Real.pi) = greenPeriodic c α x := by
  simp only [greenPeriodic_def, greenPartialSum_add_two_pi]

/-- Periodicity of `greenPeriodic` in `Function.Periodic` form. -/
theorem greenPeriodic_periodic (c α : ℝ) :
    Function.Periodic (greenPeriodic c α) (2 * Real.pi) :=
  greenPeriodic_add_two_pi c α

/-! #### Absolute Convergence for $\alpha > 1$ -/

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, g k) = ∑ k ∈ Finset.range M, g (k + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih, Finset.sum_range_succ]
    ring

/-- For $\alpha > 1$ and $c > 0$, $\sum_{n=0}^\infty \frac{1}{c + (n+1)^\alpha} < \infty$. -/
theorem summable_inv_add_rpow_succ {c α : ℝ} (hc : 0 < c) (hα : 1 < α) :
    Summable fun n : ℕ ↦ 1 / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
  have hp : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ α := by
    have h0 := (Real.summable_one_div_nat_rpow (p := α)).mpr hα
    exact (summable_nat_add_iff 1).mpr h0
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hp
  have hn_pos : 0 < ((n + 1 : ℕ) : ℝ) ^ α := by positivity
  exact one_div_le_one_div_of_le hn_pos (by linarith)

/-- For $\alpha > 1$ and $c > 0$, the bi-infinite Fourier series of $G_{\mathbb{T}}$ is absolutely
summable for every $x \in \mathbb{R}$. -/
theorem summable_greenTerm_int {c α : ℝ} (hc : 0 < c) (hα : 1 < α) (x : ℝ) :
    Summable fun n : ℤ ↦ Real.cos ((n : ℝ) * x) / (c + |(n : ℝ)| ^ α) := by
  have hα0 : 0 < α := by linarith
  have hnat : Summable fun n : ℕ ↦ ‖Real.cos ((n : ℝ) * x) / (c + |(n : ℝ)| ^ α)‖ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_inv_add_rpow_succ hc hα)
    have hn_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    have hden_pos : 0 < c + ((n + 1 : ℕ) : ℝ) ^ α := by positivity
    rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
      abs_of_nonneg hn_nn, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
  refine Summable.of_norm (Summable.of_nat_of_neg hnat ?_)
  refine hnat.congr fun n ↦ ?_
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, abs_neg]

/-- For $\alpha > 1$ and $c > 0$, `greenPartialSum c α N x` converges to `greenPeriodic c α x` and
equals the genuine bi-infinite `tsum` over $\mathbb{Z}$ as well as the one-sided `tsum` over
$\mathbb{N}$. -/
theorem hasSum_and_tendsto_greenPeriodic_of_one_lt {c α : ℝ} (hc : 0 < c) (hα : 1 < α) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ greenPartialSum c α N x) atTop (𝓝 (greenPeriodic c α x)) ∧
    greenPeriodic c α x =
      (1 / (2 * Real.pi)) *
        ∑' n : ℤ, Real.cos ((n : ℝ) * x) / (c + |(n : ℝ)| ^ α) ∧
    greenPeriodic c α x =
      (1 / (2 * Real.pi)) *
        (1 / c + 2 * ∑' n : ℕ,
          Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) := by
  have hα0 : 0 < α := by linarith
  have hsum_nat : Summable fun n : ℕ ↦
      Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
    refine Summable.of_norm_bounded (summable_inv_add_rpow_succ hc hα) fun n ↦ ?_
    have hden_pos : 0 < c + ((n + 1 : ℕ) : ℝ) ^ α := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
  have htend_one_sided : Tendsto (fun N : ℕ ↦ greenPartialSum c α N x) atTop
      (𝓝 ((1 / (2 * Real.pi)) *
        (1 / c + 2 * ∑' n : ℕ,
          Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α)))) := by
    simp_rw [greenPartialSum_eq_Icc_nat hα0]
    refine tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul ?_))
    have hpartial := hsum_nat.hasSum.tendsto_sum_nat
    refine hpartial.congr fun N ↦ ?_
    exact (sum_Icc_one_eq_sum_range
      (fun n ↦ Real.cos ((n : ℝ) * x) / (c + (n : ℝ) ^ α)) N).symm
  have heq_lim : greenPeriodic c α x =
      (1 / (2 * Real.pi)) *
        (1 / c + 2 * ∑' n : ℕ,
          Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) := by
    rw [greenPeriodic_def]
    exact htend_one_sided.limUnder_eq
  have hint_tsum : (∑' n : ℤ, Real.cos ((n : ℝ) * x) / (c + |(n : ℝ)| ^ α)) =
      1 / c + 2 * ∑' n : ℕ,
        Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
    let f : ℤ → ℝ := fun n ↦ Real.cos ((n : ℝ) * x) / (c + |(n : ℝ)| ^ α)
    have hf_int : Summable f := summable_greenTerm_int hc hα x
    have hf_nat : Summable (fun n : ℕ ↦ f n) := hf_int.comp_injective Nat.cast_injective
    have hf_neg : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
      hf_int.comp_injective (fun a b h ↦ by omega)
    change (∑' n : ℤ, f n) = _
    rw [tsum_of_nat_of_neg_add_one hf_nat hf_neg, hf_nat.tsum_eq_zero_add]
    have h0 : f 0 = 1 / c := by
      dsimp only [f]
      simp only [Int.cast_zero, abs_zero, Real.zero_rpow hα0.ne', add_zero, zero_mul, Real.cos_zero]
    have hpos_eq : ∀ n : ℕ,
        f ((n + 1 : ℕ) : ℤ) = Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
      intro n
      dsimp only [f]
      have hn_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      simp only [Int.cast_natCast, abs_of_nonneg hn_nn]
    have hneg_eq : ∀ n : ℕ,
        f (-((n : ℤ) + 1)) = Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α) := by
      intro n
      dsimp only [f]
      have hn_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, neg_mul, Real.cos_neg, abs_neg, abs_of_nonneg hn_nn]
    rw [Nat.cast_zero, h0, tsum_congr hpos_eq, tsum_congr hneg_eq]
    ring
  refine ⟨?_, ?_, heq_lim⟩
  · rwa [← heq_lim] at htend_one_sided
  · rw [heq_lim, hint_tsum]

/-- For $\alpha > 1$ and $c > 0$, `greenPeriodic c α` is continuous on all of $\mathbb{R}$. -/
theorem continuous_greenPeriodic_of_one_lt {c α : ℝ} (hc : 0 < c) (hα : 1 < α) :
    Continuous (greenPeriodic c α) := by
  have hfun : greenPeriodic c α = fun x : ℝ ↦
      (1 / (2 * Real.pi)) *
        (1 / c + 2 * ∑' n : ℕ,
          Real.cos (((n + 1 : ℕ) : ℝ) * x) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) :=
    funext fun x ↦ (hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα x).2.2
  rw [hfun]
  refine continuous_const.mul (continuous_const.add (continuous_const.mul ?_))
  refine continuous_tsum (fun n ↦ by fun_prop) (summable_inv_add_rpow_succ hc hα) fun n x ↦ ?_
  have hden_pos : 0 < c + ((n + 1 : ℕ) : ℝ) ^ α := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le

/-- For $\alpha > 1$ and $c > 0$, $G_{\mathbb{T}}(c, \alpha, 0) > 0$ (`GreenFunction.tex` p. 1516).
-/
theorem greenPeriodic_zero_pos_of_one_lt {c α : ℝ} (hc : 0 < c) (hα : 1 < α) :
    0 < greenPeriodic c α 0 := by
  rw [(hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα 0).2.2]
  have hnn : 0 ≤ ∑' n : ℕ,
      Real.cos (((n + 1 : ℕ) : ℝ) * 0) / (c + ((n + 1 : ℕ) : ℝ) ^ α) :=
    tsum_nonneg fun n ↦ by rw [mul_zero, Real.cos_zero]; positivity
  have hc_inv : 0 < 1 / c := one_div_pos.mpr hc
  exact mul_pos (by positivity) (by linarith)

/-! #### Conditional Convergence Away from $2\pi\mathbb{Z}$ and Blowup at $0$ -/

private lemma two_mul_sin_half_mul_sum_cos (x : ℝ) (N : ℕ) :
    2 * Real.sin (x / 2) * (∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * x)) =
      Real.sin (((N : ℝ) + 1 / 2) * x) - Real.sin (x / 2) := by
  induction N with
  | zero =>
    simp only [Nat.zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, mul_zero,
      Nat.cast_zero, zero_add]
    rw [show (1 / 2 : ℝ) * x = x / 2 by ring, sub_self]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    have htrig : 2 * Real.sin (x / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * x) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * x) - Real.sin (((m : ℝ) + 1 / 2) * x) := by
      have h1 : (((m + 1 : ℕ) : ℝ) + 1 / 2) * x = ((m + 1 : ℕ) : ℝ) * x + x / 2 := by
        push_cast; ring
      have h2 : ((m : ℝ) + 1 / 2) * x = ((m + 1 : ℕ) : ℝ) * x - x / 2 := by
        push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    linarith

private lemma abs_sum_cos_le {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) (N : ℕ) :
    |∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * x)| ≤ 1 / |Real.sin (x / 2)| := by
  have hpos : 0 < |Real.sin (x / 2)| := abs_pos.mpr hx
  rw [le_div_iff₀ hpos, mul_comm]
  have hid := congrArg abs (two_mul_sin_half_mul_sum_cos x N)
  rw [abs_mul, abs_mul, abs_of_pos (two_pos (α := ℝ)), mul_assoc] at hid
  have htri : |Real.sin (((N : ℝ) + 1 / 2) * x) - Real.sin (x / 2)| ≤ 2 := by
    calc |Real.sin (((N : ℝ) + 1 / 2) * x) - Real.sin (x / 2)|
        ≤ |Real.sin (((N : ℝ) + 1 / 2) * x)| + |Real.sin (x / 2)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  linarith

private lemma sum_Icc_by_parts_one (a D : ℕ → ℝ) (hD0 : D 0 = 0) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, a k * (D k - D (k - 1))) =
      a N * D N + ∑ k ∈ Finset.Icc 1 (N - 1), (a k - a (k + 1)) * D k := by
  induction N with
  | zero =>
    simp [hD0]
  | succ m ih =>
    cases m with
    | zero =>
      simp [hD0]
    | succ r =>
      have hsplit1 : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : r + 2 ∉ Finset.Icc 1 (r + 1) := by simp
      have hsplit2 : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : r + 1 ∉ Finset.Icc 1 r := by simp
      rw [hsplit1, Finset.sum_insert hnot1, ih]
      simp only [Nat.add_sub_cancel]
      have hr2 : r + 2 - 1 = r + 1 := by omega
      rw [hr2, hsplit2, Finset.sum_insert hnot2]
      ring

/-- **Dirichlet conditional convergence of $G_{\mathbb{T}}$**: for ALL $\alpha > 0$, $c > 0$, and
$x \in \mathbb{R}$ with $\sin(x / 2) \neq 0$ (equivalently $x \notin 2\pi\mathbb{Z}$, in particular
every $x \in [-\pi, \pi] \setminus \{0\}$), the symmetric Fourier partial sums
`greenPartialSum c α N x` converge as $N \to \infty$ to `greenPeriodic c α x`. -/
theorem tendsto_greenPartialSum_of_sin_half_ne_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    Tendsto (fun N : ℕ ↦ greenPartialSum c α N x) atTop (𝓝 (greenPeriodic c α x)) := by
  let a : ℕ → ℝ := fun k ↦ 1 / (c + (k : ℝ) ^ α)
  let D : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, Real.cos ((j : ℝ) * x)
  have hD0 : D 0 = 0 := by simp [D]
  have hD_diff : ∀ k : ℕ, 1 ≤ k → D k - D (k - 1) = Real.cos ((k : ℝ) * x) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp only [D]
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert hnot]
    ring
  have ha_anti : AntitoneOn a (Set.Ici 1) := by
    intro i hi j hj hij
    dsimp only [a]
    have hi_pos : (0 : ℝ) ≤ (i : ℝ) := by positivity
    have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hrpow : (i : ℝ) ^ α ≤ (j : ℝ) ^ α := Real.rpow_le_rpow hi_pos hij_r hα.le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.add_atTop tendsto_const_nhds
        ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop))
  have hD_bdd : ∀ k : ℕ, |D k| ≤ 1 / |Real.sin (x / 2)| := abs_sum_cos_le hx
  have hsum_byparts : Summable fun m : ℕ ↦ (a (m + 1) - a (m + 2)) * D (m + 1) := by
    refine Summable.of_norm ?_
    rw [summable_iff_not_tendsto_nat_atTop_of_nonneg (fun _ ↦ norm_nonneg _)]
    intro hdiv
    have hle : ∀ M : ℕ, (∑ m ∈ Finset.range M, ‖(a (m + 1) - a (m + 2)) * D (m + 1)‖) ≤
        (1 / |Real.sin (x / 2)|) * a 1 := by
      intro M
      calc ∑ m ∈ Finset.range M, ‖(a (m + 1) - a (m + 2)) * D (m + 1)‖
          ≤ ∑ m ∈ Finset.range M, (a (m + 1) - a (m + 2)) * (1 / |Real.sin (x / 2)|) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hdiff_nn : 0 ≤ a (m + 1) - a (m + 2) :=
              sub_nonneg.mpr (ha_anti (Set.mem_Ici.mpr (by omega))
                (Set.mem_Ici.mpr (by omega)) (by omega))
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hD_bdd (m + 1)) hdiff_nn
        _ = (1 / |Real.sin (x / 2)|) * ∑ m ∈ Finset.range M, (a (m + 1) - a (m + 2)) := by
            rw [← Finset.sum_mul, mul_comm]
        _ = (1 / |Real.sin (x / 2)|) * (a 1 - a (M + 1)) := by
            congr 1
            exact Finset.sum_range_sub' (fun m ↦ a (m + 1)) M
        _ ≤ (1 / |Real.sin (x / 2)|) * a 1 := by
            have ha_nn : 0 ≤ a (M + 1) := by dsimp only [a]; positivity
            have hsin_pos : 0 < 1 / |Real.sin (x / 2)| :=
              one_div_pos.mpr (abs_pos.mpr hx)
            nlinarith
    obtain ⟨M, hM⟩ := (hdiv.eventually_gt_atTop ((1 / |Real.sin (x / 2)|) * a 1)).exists
    exact not_le_of_gt hM (hle M)
  have htend_cos : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * x) / (c + (k : ℝ) ^ α)) atTop
      (𝓝 (∑' m : ℕ, (a (m + 1) - a (m + 2)) * D (m + 1))) := by
    have haD : Tendsto (fun N : ℕ ↦ a N * D N) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ |a N| * (1 / |Real.sin (x / 2)|)) ?_ ?_
      · exact Eventually.of_forall fun N ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hD_bdd N) (abs_nonneg _)
      · have h0 := ha_tendsto.abs.mul_const (1 / |Real.sin (x / 2)|)
        simpa using h0
    have htail : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N - 1), (a k - a (k + 1)) * D k)
        atTop (𝓝 (∑' m : ℕ, (a (m + 1) - a (m + 2)) * D (m + 1))) := by
      have h1 := hsum_byparts.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
      refine h1.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      exact (sum_Icc_one_eq_sum_range (fun k ↦ (a k - a (k + 1)) * D k) (N - 1)).symm
    have hcomb := haD.add htail
    rw [zero_add] at hcomb
    refine hcomb.congr fun N ↦ ?_
    rw [← sum_Icc_by_parts_one a D hD0 N]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hD_diff k (Finset.mem_Icc.mp hk).1]
    dsimp only [a]; ring
  have htend_full : Tendsto (fun N : ℕ ↦ greenPartialSum c α N x) atTop
      (𝓝 ((1 / (2 * Real.pi)) *
        (1 / c + 2 * ∑' m : ℕ, (a (m + 1) - a (m + 2)) * D (m + 1)))) := by
    simp_rw [greenPartialSum_eq_Icc_nat hα]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul htend_cos))
  rw [greenPeriodic_def, htend_full.limUnder_eq]
  exact htend_full

/-- On $[-\pi, \pi] \setminus \{0\}$, $\sin(x / 2) \neq 0$, so `greenPartialSum c α N x` converges
to `greenPeriodic c α x` for every $\alpha > 0$ and $c > 0$. -/
theorem tendsto_greenPartialSum_of_mem_Icc_ne_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hne : x ≠ 0) :
    Tendsto (fun N : ℕ ↦ greenPartialSum c α N x) atTop (𝓝 (greenPeriodic c α x)) := by
  refine tendsto_greenPartialSum_of_sin_half_ne_zero hc hα ?_
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hsin : Real.sin ((-x) / 2) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1])
    rw [neg_div, Real.sin_neg] at hsin
    linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.2])).ne'

/-- For $\alpha \in (0, 1]$ and $c > 0$, the symmetric partial sums at $x = 0$ diverge to $+\infty$
(`GreenFunction.tex` p. 1515, 1516). -/
theorem tendsto_greenPartialSum_zero_atTop {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N : ℕ ↦ greenPartialSum c α N 0) atTop atTop := by
  simp_rw [greenPartialSum_eq_Icc_nat hα0]
  have hdiv_harm : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + (Nat.ceil c + 1 : ℝ)))
      atTop atTop := by
    let m : ℕ := Nat.ceil c + 1
    have hns : ¬ Summable (fun k : ℕ ↦ 1 / ((k + m : ℕ) : ℝ)) := by
      rw [summable_nat_add_iff m (f := fun n : ℕ ↦ 1 / (n : ℝ))]
      exact Real.not_summable_one_div_natCast
    have hmono := not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ by positivity) |>.mp hns
    refine hmono.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast [m]; ring
  have hdiv_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      Real.cos ((n : ℝ) * 0) / (c + (n : ℝ) ^ α)) atTop atTop := by
    refine Filter.tendsto_atTop_mono (fun N ↦ ?_) hdiv_harm
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_zero, Real.cos_zero]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ α ≤ ((k + 1 : ℕ) : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 hα1
    have hc_le : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have hden : c + ((k + 1 : ℕ) : ℝ) ^ α ≤ (k : ℝ) + (Nat.ceil c + 1 : ℝ) := by
      push_cast at hrpow ⊢; linarith
    exact one_div_le_one_div_of_le (by positivity) hden
  exact (Filter.Tendsto.add_atTop tendsto_const_nhds
    (Filter.Tendsto.const_mul_atTop two_pos hdiv_sum)).const_mul_atTop (by positivity)

/-! #### Distributional Fundamental Solution Identity (`GreenFunction.tex` Eq. 1.3) -/

private lemma integral_cos_mul_cos_Icc (n m : ℤ) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x)) =
      if n = 0 ∧ m = 0 then 2 * Real.pi
      else if |n| = |m| then Real.pi
      else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hprod : ∀ x : ℝ, Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) =
      (1 / 2) * (Real.cos (((n - m : ℤ) : ℝ) * x) + Real.cos (((n + m : ℤ) : ℝ) * x)) := by
    intro x
    have h1 : (((n - m : ℤ) : ℝ) * x) = (n : ℝ) * x - (m : ℝ) * x := by push_cast; ring
    have h2 : (((n + m : ℤ) : ℝ) * x) = (n : ℝ) * x + (m : ℝ) * x := by push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  have hint_mode : ∀ k : ℤ,
      (∫ x in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * x)) =
        if k = 0 then 2 * Real.pi else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, ↓reduceIte,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    · simp only [hk, ↓reduceIte]
      have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hd : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t) / (k : ℝ))
            (Real.cos ((k : ℝ) * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) (k : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (k : ℝ)
        exact (h1.sin.div_const (k : ℝ)).congr_deriv (mul_div_cancel_right₀ _ hk_r)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      rw [mul_neg, Real.sin_neg, Real.sin_int_mul_pi k, neg_zero, zero_div, sub_self]
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    hint_mode (n - m), hint_mode (n + m)]
  by_cases hz : n = 0 ∧ m = 0
  · rcases hz with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, sub_self, add_zero]
    ring
  · simp only [hz, ↓reduceIte]
    by_cases habs : |n| = |m|
    · simp only [habs, ↓reduceIte]
      rcases abs_eq_abs.mp habs with rfl | rfl
      · have hne : n + n ≠ 0 := by omega
        simp only [sub_self, ↓reduceIte, hne, add_zero]
        ring
      · have hne : -m - m ≠ 0 := by omega
        simp only [hne, ↓reduceIte, neg_add_cancel, zero_add]
        ring
    · simp only [habs, ↓reduceIte]
      have h1 : n - m ≠ 0 := fun h ↦ habs (by rw [sub_eq_zero.mp h])
      have h2 : n + m ≠ 0 := fun h ↦ habs (by rw [eq_neg_of_add_eq_zero_left h, abs_neg])
      simp [h1, h2]

/-- **Distributional fundamental solution identity on Fourier modes** (`GreenFunction.tex` Eq. 1.3):
for every $c > 0$, $\alpha > 0$, and $m \in \mathbb{Z}$, as $N \to \infty$ (with equality for every
$N \ge |m|$),
$$\int_{-\pi}^{\pi} S_N(c, \alpha, x)\, (c + |m|^\alpha) \cos(m x)\,\mathrm{d}x
  = 1 = \cos(m \cdot 0).$$
In particular, when $\alpha > 1$,
$$\int_{-\pi}^{\pi} G_{\mathbb{T}}(c, \alpha, x)\, (c + |m|^\alpha) \cos(m x)\,\mathrm{d}x = 1.$$ -/
theorem greenPartialSum_fundamental_mode {c α : ℝ} (hc : 0 < c) (_hα : 0 < α)
    (m : ℤ) {N : ℕ} (hN : m.natAbs ≤ N) :
    (∫ x in Set.Icc (-Real.pi) Real.pi,
      greenPartialSum c α N x * (dispersionMultiplier c α m * Real.cos ((m : ℝ) * x))) = 1 := by
  rw [dispersionMultiplier_def]
  have hm_den : c + |(m : ℝ)| ^ α ≠ 0 := by positivity [Real.rpow_nonneg (abs_nonneg (m : ℝ)) α]
  have hexpand : ∀ x : ℝ,
      greenPartialSum c α N x * ((c + |(m : ℝ)| ^ α) * Real.cos ((m : ℝ) * x)) =
        ((c + |(m : ℝ)| ^ α) / (2 * Real.pi)) *
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (1 / (c + |(n : ℝ)| ^ α)) * (Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x)) := by
    intro x
    rw [greenPartialSum_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  simp_rw [hexpand]
  have hint_sum : (∫ x in Set.Icc (-Real.pi) Real.pi,
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / (c + |(n : ℝ)| ^ α)) * (Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x))) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∫ x in Set.Icc (-Real.pi) Real.pi,
          (1 / (c + |(n : ℝ)| ^ α)) * (Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x)) := by
    refine Finset.induction_on (Finset.Icc (-(N : ℤ)) (N : ℤ)) (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc)
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc), ih]
  rw [integral_const_mul, hint_sum]
  have hterm : ∀ n : ℤ,
      (∫ x in Set.Icc (-Real.pi) Real.pi,
        (1 / (c + |(n : ℝ)| ^ α)) * (Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x))) =
        (1 / (c + |(n : ℝ)| ^ α)) *
          (if n = 0 ∧ m = 0 then 2 * Real.pi else if |n| = |m| then Real.pi else 0) := by
    intro n
    rw [integral_const_mul, integral_cos_mul_cos_Icc]
  simp_rw [hterm]
  by_cases hm0 : m = 0
  · subst hm0
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
    have hsum0 : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / (c + |(n : ℝ)| ^ α)) *
          (if n = 0 ∧ (0 : ℤ) = 0 then 2 * Real.pi else if |n| = |(0 : ℤ)| then Real.pi else 0)) =
        (1 / (c + |(0 : ℝ)| ^ α)) * (2 * Real.pi) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro n _ hn0
        simp [hn0]
      · intro hnot; exact False.elim (hnot h0_mem)
    rw [hsum0]
    simp only [Int.cast_zero] at hm_den ⊢
    field_simp [Real.pi_ne_zero, hm_den]
  · have hm_mem : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have hnm_mem : -m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have hpair : ({m, -m} : Finset ℤ) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hm_mem
      · exact hnm_mem
    have hsum_pair : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / (c + |(n : ℝ)| ^ α)) *
          (if n = 0 ∧ m = 0 then 2 * Real.pi else if |n| = |m| then Real.pi else 0)) =
        ∑ n ∈ ({m, -m} : Finset ℤ),
          (1 / (c + |(n : ℝ)| ^ α)) *
            (if n = 0 ∧ m = 0 then 2 * Real.pi else if |n| = |m| then Real.pi else 0) := by
      refine (Finset.sum_subset hpair fun n _ hnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have habs : |n| ≠ |m| := fun heq ↦ by
        rcases abs_eq_abs.mp heq with rfl | rfl
        · exact hnot.1 rfl
        · exact hnot.2 rfl
      simp [hm0, habs]
    have hne_neg : m ≠ -m := by omega
    rw [hsum_pair, Finset.sum_pair hne_neg]
    simp only [hm0, and_false, ↓reduceIte, abs_neg, Int.cast_neg]
    field_simp [Real.pi_ne_zero, hm_den]
    ring

/-- For $\alpha > 1$ and $c > 0$, `greenPeriodic c α` satisfies the distributional fundamental
solution equation
$\int_{-\pi}^\pi G_{\mathbb{T}}(c, \alpha, x) (c + |m|^\alpha)\cos(mx)\,\mathrm{d}x = 1$
for every mode $m \in \mathbb{Z}$ (`GreenFunction.tex` Eq. 1.3). -/
theorem greenPeriodic_fundamental_mode_of_one_lt {c α : ℝ} (hc : 0 < c) (hα : 1 < α) (m : ℤ) :
    (∫ x in Set.Icc (-Real.pi) Real.pi,
      greenPeriodic c α x * (dispersionMultiplier c α m * Real.cos ((m : ℝ) * x))) = 1 := by
  have hα0 : 0 < α := by linarith
  let S : ℝ := ∑' n : ℕ, 1 / (c + ((n + 1 : ℕ) : ℝ) ^ α)
  let B : ℝ := (1 / (2 * Real.pi)) * (1 / c + 2 * S) * |dispersionMultiplier c α m|
  have hlim : Tendsto (fun N : ℕ ↦ ∫ x in Set.Icc (-Real.pi) Real.pi,
      greenPartialSum c α N x * (dispersionMultiplier c α m * Real.cos ((m : ℝ) * x)))
      atTop
      (𝓝 (∫ x in Set.Icc (-Real.pi) Real.pi,
        greenPeriodic c α x * (dispersionMultiplier c α m * Real.cos ((m : ℝ) * x)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B) ?_ ?_ (continuousOn_const.integrableOn_Icc) ?_
    · exact Eventually.of_forall fun N ↦
        ((by dsimp [greenPartialSum]; fun_prop : Continuous _).continuousOn.integrableOn_Icc)
          |>.aestronglyMeasurable
    · exact Eventually.of_forall fun N ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, greenPartialSum_eq_Icc_nat hα0]
        have hpartial_le : |∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * x) / (c + (n : ℝ) ^ α)| ≤
            S := by
          rw [sum_Icc_one_eq_sum_range]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
            ((summable_inv_add_rpow_succ hc hα).sum_le_tsum (Finset.range N)
              (fun _ _ ↦ by positivity))
          have hden_pos : 0 < c + ((k + 1 : ℕ) : ℝ) ^ α := by positivity
          rw [abs_div, abs_of_pos hden_pos]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
        have hg_le : |(1 / (2 * Real.pi)) *
            (1 / c + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * x) / (c + (n : ℝ) ^ α))| ≤
            (1 / (2 * Real.pi)) * (1 / c + 2 * S) := by
          rw [abs_mul, abs_of_pos (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_pos (one_div_pos.mpr hc), abs_mul, abs_of_pos two_pos]
          linarith
        have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
        calc _ ≤ ((1 / (2 * Real.pi)) * (1 / c + 2 * S)) *
              (|dispersionMultiplier c α m| * 1) :=
              mul_le_mul hg_le
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
                (by positivity) (by positivity)
          _ = B := by dsimp only [B]; ring
    · exact Eventually.of_forall fun x ↦
        ((hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα x).1).mul_const _
  have hconst : Tendsto (fun N : ℕ ↦ ∫ x in Set.Icc (-Real.pi) Real.pi,
      greenPartialSum c α N x * (dispersionMultiplier c α m * Real.cos ((m : ℝ) * x)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m.natAbs] with N hN
    exact (greenPartialSum_fundamental_mode hc hα0 m hN).symm
  exact tendsto_nhds_unique hlim hconst

private lemma integral_even_mul_exp_Icc_eq_cos {f : ℝ → ℝ}
    (hf_even : ∀ x : ℝ, f (-x) = f x)
    (hf_int : IntegrableOn f (Set.Icc (-Real.pi) Real.pi))
    (c α : ℝ) (m : ℤ) :
    (∫ x in Set.Icc (-Real.pi) Real.pi,
      (f x : ℂ) * ((dispersionMultiplier c α m : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) =
      ((∫ x in Set.Icc (-Real.pi) Real.pi,
        f x * (dispersionMultiplier c α m * Real.cos ((m : ℝ) * x)) : ℝ) : ℂ) := by
  let fc : ℝ → ℝ := fun x ↦ f x * (dispersionMultiplier c α m * Real.cos ((m : ℝ) * x))
  let fs : ℝ → ℝ := fun x ↦ f x * (dispersionMultiplier c α m * Real.sin ((m : ℝ) * x))
  have hfc_int : IntegrableOn fc (Set.Icc (-Real.pi) Real.pi) :=
    hf_int.mul_continuousOn ((by fun_prop : Continuous _).continuousOn) isCompact_Icc
  have hfs_int : IntegrableOn fs (Set.Icc (-Real.pi) Real.pi) :=
    hf_int.mul_continuousOn ((by fun_prop : Continuous _).continuousOn) isCompact_Icc
  have hexp_split : ∀ x : ℝ,
      (f x : ℂ) * ((dispersionMultiplier c α m : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
        (fc x : ℂ) + (fs x : ℂ) * Complex.I := by
    intro x
    have harg : Complex.I * (m : ℂ) * (x : ℂ) = (((m : ℝ) * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I]
    dsimp only [fc, fs]
    push_cast
    ring
  simp_rw [hexp_split]
  have hfc_c : Integrable (fun x ↦ (fc x : ℂ)) (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    hfc_int.ofReal
  have hfs_c : Integrable (fun x ↦ (fs x : ℂ) * Complex.I)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    hfs_int.ofReal.mul_const Complex.I
  have hint_fc : (∫ x in Set.Icc (-Real.pi) Real.pi, (fc x : ℂ)) =
      ((∫ x in Set.Icc (-Real.pi) Real.pi, fc x : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hfc_int
  have hint_fs : (∫ x in Set.Icc (-Real.pi) Real.pi, (fs x : ℂ)) =
      ((∫ x in Set.Icc (-Real.pi) Real.pi, fs x : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hfs_int
  rw [integral_add hfc_c hfs_c, MeasureTheory.integral_mul_const, hint_fc, hint_fs]
  have hfs_zero : (∫ x in Set.Icc (-Real.pi) Real.pi, fs x) = 0 := by
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hodd : ∀ x : ℝ, fs (-x) = -fs x := by
      intro x
      dsimp only [fs]
      rw [hf_even x, mul_neg, Real.sin_neg]
      ring
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) (f := fs)
    simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp
    linarith
  rw [hfs_zero, Complex.ofReal_zero, zero_mul, add_zero]

/-- **Complex exponential form of the distributional fundamental solution identity**
(`GreenFunction.tex` Eq. 1.3): for every $c > 0$, $\alpha > 0$, $m \in \mathbb{Z}$, and
$N \ge |m|$,
$$\int_{-\pi}^{\pi} S_N(c, \alpha, x)\, (c + |m|^\alpha) \mathrm{e}^{\mathrm{i} m x}\,\mathrm{d}x
  = 1.$$ -/
theorem greenPartialSum_fundamental_mode_exp {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (m : ℤ) {N : ℕ} (hN : m.natAbs ≤ N) :
    (∫ x in Set.Icc (-Real.pi) Real.pi,
      (greenPartialSum c α N x : ℂ) * ((dispersionMultiplier c α m : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) = 1 := by
  have hcont : Continuous (greenPartialSum c α N) := by
    unfold greenPartialSum
    fun_prop
  have hint : IntegrableOn (greenPartialSum c α N) (Set.Icc (-Real.pi) Real.pi) :=
    hcont.continuousOn.integrableOn_Icc
  rw [integral_even_mul_exp_Icc_eq_cos (greenPartialSum_neg c α N) hint c α m,
    greenPartialSum_fundamental_mode hc hα m hN, Complex.ofReal_one]

/-- For $\alpha > 1$ and $c > 0$, `greenPeriodic c α` satisfies the complex exponential
distributional fundamental solution equation
$\int_{-\pi}^\pi G_{\mathbb{T}}(c, \alpha, x) (c + |m|^\alpha)\mathrm{e}^{\mathrm{i}mx}\,\mathrm{d}x
= 1$
for every mode $m \in \mathbb{Z}$ (`GreenFunction.tex` Eq. 1.3). -/
theorem greenPeriodic_fundamental_mode_exp_of_one_lt {c α : ℝ} (hc : 0 < c) (hα : 1 < α) (m : ℤ) :
    (∫ x in Set.Icc (-Real.pi) Real.pi,
      (greenPeriodic c α x : ℂ) * ((dispersionMultiplier c α m : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))) = 1 := by
  have hint : IntegrableOn (greenPeriodic c α) (Set.Icc (-Real.pi) Real.pi) :=
    (continuous_greenPeriodic_of_one_lt hc hα).continuousOn.integrableOn_Icc
  rw [integral_even_mul_exp_Icc_eq_cos (greenPeriodic_neg c α) hint c α m,
    greenPeriodic_fundamental_mode_of_one_lt hc hα m, Complex.ofReal_one]

/-! ### Section 2: Preliminaries on Mittag-Leffler Functions (`GreenFunction.tex` §2) -/

/-- **Remark 2.3 ($\alpha = 1, 2$ specialization, `\label{rem-explicit}`,
`GreenFunction.tex:322–326`)**: classical exponential and cosine specializations
$E_1(-x) = \mathrm{e}^{-x}$ and $E_2(-x^2) = \cos x$ for all $x \in \mathbb{R}$. -/
theorem rem_2_1_exp_and_cos (x : ℝ) :
    Real.mittagLefflerOne 1 (-x) = Real.exp (-x) ∧
    Real.mittagLefflerOne 2 (-(x ^ 2)) = Real.cos x :=
  ⟨Real.mittagLefflerOne_one (-x), by
    rw [Real.mittagLefflerOne_def, ← Real.mittagLeffler_two_one_neg_sq]⟩

/-- **Lemma 2.1 (`\label{deriv E}`, Eq. 2.3 `\label{E-der}`, `GreenFunction.tex:252–259`,
real variable)**: for every $\alpha > 0$ and $z \in \mathbb{R}$,
$\alpha E_\alpha'(z) = E_{\alpha, \alpha}(z)$. -/
theorem lem_2_1_deriv_mittagLeffler {α : ℝ} (hα : 0 < α) (z : ℝ) :
    HasDerivAt (Real.mittagLefflerOne α) (Real.mittagLeffler α α z / α) z ∧
    α * deriv (Real.mittagLefflerOne α) z = Real.mittagLeffler α α z :=
  ⟨Real.hasDerivAt_mittagLefflerOne hα z, Real.mul_deriv_mittagLefflerOne hα z⟩

/-- **Lemma 2.1 (`\label{deriv E}`, Eq. 2.3 `\label{E-der}`, `GreenFunction.tex:252–259`,
complex variable)**: for every $\alpha > 0$ and $z \in \mathbb{C}$,
$\alpha E_\alpha'(z) = E_{\alpha, \alpha}(z)$. -/
theorem lem_2_1_deriv_mittagLeffler_complex {α : ℝ} (hα : 0 < α) (z : ℂ) :
    HasDerivAt (Complex.mittagLefflerOne (α : ℂ))
      (Complex.mittagLeffler (α : ℂ) (α : ℂ) z / (α : ℂ)) z ∧
    (α : ℂ) * deriv (Complex.mittagLefflerOne (α : ℂ)) z =
      Complex.mittagLeffler (α : ℂ) (α : ℂ) z := by
  have hα_re : 0 < (α : ℂ).re := by simpa using hα
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hd0 : HasDerivAt (Complex.mittagLefflerOne (α : ℂ))
      (Complex.prabhakar (α : ℂ) ((α : ℂ) + 1) 2 z) z := by
    rw [show Complex.mittagLefflerOne (α : ℂ) = Complex.mittagLeffler (α : ℂ) 1 from
      funext fun w ↦ Complex.mittagLefflerOne_def (α : ℂ) w]
    exact Complex.hasDerivAt_mittagLeffler hα_re 1 z
  have hrel : Complex.prabhakar (α : ℂ) ((α : ℂ) + 1) 2 z =
      Complex.mittagLeffler (α : ℂ) (α : ℂ) z / (α : ℂ) := by
    by_cases hz : z = 0
    · subst hz
      rw [Complex.prabhakar_zero, Complex.mittagLeffler_zero,
        Complex.Gamma_add_one (α : ℂ) hα_ne, mul_inv, div_eq_mul_inv, mul_comm]
    · have h1 := Complex.sub_one_mul_prabhakar_add hα_re 1 1 z
      have h2 := Complex.mul_mittagLeffler_add_left hα_re 0 z
      rw [sub_self, zero_mul, zero_add, mul_one, one_add_one_eq_two,
        Complex.prabhakar_one_gamma] at h1
      rw [add_zero, Complex.Gamma_zero, inv_zero, sub_zero] at h2
      have h3 : (α : ℂ) * z * Complex.prabhakar (α : ℂ) ((α : ℂ) + 1) 2 z =
          z * Complex.mittagLeffler (α : ℂ) (α : ℂ) z := h1.trans h2.symm
      have h4 : (α : ℂ) * Complex.prabhakar (α : ℂ) ((α : ℂ) + 1) 2 z =
          Complex.mittagLeffler (α : ℂ) (α : ℂ) z :=
        mul_right_cancel₀ hz (by linear_combination h3)
      rw [← h4, mul_div_cancel_left₀ _ hα_ne]
  have hd := hd0.congr_deriv hrel
  exact ⟨hd, by rw [hd.deriv, mul_div_cancel₀ _ hα_ne]⟩

/-- **Lemma 2.2 (`\label{complete monotonic}`, Eq. 2.4 `\label{E-positive}`,
`GreenFunction.tex:270–281`, Pollard 1948)**: for every $\alpha \in (0, 1]$,
$x \mapsto E_\alpha(-x)$ is completely monotone on $[0, \infty)$ (satisfying
$(-1)^m \frac{\mathrm{d}^m}{\mathrm{d}x^m} [E_\alpha(-x)] \ge 0$ for all $m \in \mathbb{N}$ and
$x \ge 0$), and $E_\alpha(-x) > 0$ for all $x \ge 0$. -/
theorem lem_2_2_pollard_complete_monotone {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) ∧
    (∀ m : ℕ, ∀ x : ℝ, 0 ≤ x →
      0 ≤ (-1 : ℝ) ^ m * iteratedDeriv m (fun y : ℝ ↦ Real.mittagLefflerOne α (-y)) x) ∧
    (∀ x : ℝ, 0 ≤ x → 0 < Real.mittagLefflerOne α (-x)) := by
  have hcm := Real.isCompletelyMonotone_mittagLefflerOne_neg hα0 hα1
  refine ⟨hcm, fun m x hx ↦ ?_, fun x _ ↦ Real.mittagLefflerOne_neg_pos hα0 hα1 x⟩
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ Real.mittagLefflerOne α (-y)) := by
    rw [show (fun y : ℝ ↦ Real.mittagLefflerOne α (-y)) =
        fun y : ℝ ↦ Real.mittagLeffler α 1 (-y) from
      funext fun y ↦ Real.mittagLefflerOne_def α (-y)]
    exact (Real.contDiff_mittagLeffler hα0 1).comp contDiff_neg
  have hwithin := (TauCeti.isCompletelyMonotone_iff.mp hcm).2 m x hx
  have heq : iteratedDerivWithin m (fun y : ℝ ↦ Real.mittagLefflerOne α (-y)) (Set.Ici 0) x =
      iteratedDeriv m (fun y : ℝ ↦ Real.mittagLefflerOne α (-y)) x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ((hsmooth.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).contDiffAt) hx
  rwa [heq] at hwithin

/-- **Lemma 2.2 consequence (`\label{complete monotonic}`, `GreenFunction.tex:280`)**: for
$\alpha \in (0, 1]$ and $x \ge 0$, $E_{\alpha, \alpha}(-x) > 0$ (and hence
$E_{\alpha, \alpha}(-x) \ge 0$). -/
theorem rem_2_2_nonneg_self {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {x : ℝ} (_hx : 0 ≤ x) :
    0 < Real.mittagLeffler α α (-x) ∧ 0 ≤ Real.mittagLeffler α α (-x) :=
  ⟨Real.mittagLeffler_self_neg_pos hα0 hα1 x, Real.mittagLeffler_self_neg_nonneg hα0 hα1 x⟩

/-- **Remark 2.1 (`GreenFunction.tex:283–294`)**: for every $\alpha \in (0, 1]$,
$x \mapsto E_\alpha(-x)$ is continuous on $[0, \infty)$ and completely monotone on $(0, \infty)$,
and admits a unique representing probability measure $\mu$ on $[0, \infty)$ (namely
`TauCeti.bernsteinMeasure`) such that
$E_\alpha(-x) = \int_0^\infty \mathrm{e}^{-xt}\,\mathrm{d}\mu(t)$ for $x \ge 0$. -/
theorem rem_2_1_bernstein_widder {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) ∧
    (∃! μ : Measure ℝ≥0,
      IsProbabilityMeasure μ ∧
      TauCeti.RepresentsLaplace μ (fun x : ℝ ↦ Real.mittagLefflerOne α (-x))) ∧
    IsProbabilityMeasure
      (TauCeti.bernsteinMeasure (fun x : ℝ ↦ Real.mittagLefflerOne α (-x))) ∧
    TauCeti.RepresentsLaplace
      (TauCeti.bernsteinMeasure (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)))
      (fun x : ℝ ↦ Real.mittagLefflerOne α (-x)) := by
  let f : ℝ → ℝ := fun x : ℝ ↦ Real.mittagLefflerOne α (-x)
  have hf_cm : TauCeti.IsCompletelyMonotone f :=
    Real.isCompletelyMonotone_mittagLefflerOne_neg hα.1 hα.2
  have hf_ccm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f :=
    TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone hf_cm
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [neg_zero, Real.mittagLefflerOne_zero]
  have hprob : IsProbabilityMeasure (TauCeti.bernsteinMeasure f) :=
    TauCeti.isProbabilityMeasure_bernsteinMeasure hf_ccm hf0
  have hrep : TauCeti.RepresentsLaplace (TauCeti.bernsteinMeasure f) f :=
    TauCeti.representsLaplace_bernsteinMeasure hf_ccm
  obtain ⟨_, _, huniq⟩ := (TauCeti.hausdorff_bernstein_widder_existsUnique f).mp hf_ccm
  refine ⟨hf_ccm, ?_, hprob, hrep⟩
  refine ⟨TauCeti.bernsteinMeasure f, ⟨hprob, hrep⟩, fun μ hμ ↦ ?_⟩
  exact (huniq μ hμ.2).trans (huniq (TauCeti.bernsteinMeasure f) hrep).symm

/-- **Lemma 2.3(i) (`\label{asymptotic-mlf}`, Eq. 2.5 `\label{mfl-asymp-1}`,
`GreenFunction.tex:297–305`)**: algebraic asymptotic expansion of $E_\alpha(-x^\alpha)$ as
$x \to +\infty$ for $\alpha \in (0, 2)$ and truncation order $N \in \mathbb{N}$. -/
theorem lem_2_3_asymptotics_lt_two {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (N : ℕ) :
    (fun x : ℝ ↦ Real.mittagLefflerOne α (-(x ^ α)) +
      ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k) / (Real.Gamma (1 - α * (k : ℝ)) * x ^ (α * (k : ℝ))))
      =O[Filter.atTop] (fun x : ℝ ↦ |x| ^ (-(α * (N : ℝ) + α))) :=
  Real.mittagLefflerOne_neg_rpow_asymptotics_lt_two hα0 hα2 N

/-- **Lemma 2.3(ii) (`\label{asymptotic-mlf}`, Eq. 2.6 `\label{mfl-asymp-2}`,
`GreenFunction.tex:306–315`)**: exponential-sum plus $O(|x|^{-\alpha})$ asymptotic expansion
of $E_\alpha(-x^\alpha)$ as $x \to +\infty$ for $\alpha \ge 2$ with
$N = \lfloor (\alpha + 2) / 4 \rfloor$. -/
theorem lem_2_3_asymptotics_ge_two {α : ℝ} (hα2 : 2 ≤ α) :
    (fun x : ℝ ↦ (Real.mittagLefflerOne α (-(x ^ α)) : ℂ) -
      (1 / (α : ℂ)) *
        ∑ n ∈ Finset.Icc (1 - (Nat.floor ((α + 2) / 4) : ℤ))
            (Nat.floor ((α + 2) / 4) : ℤ),
          Complex.exp
            (Complex.exp (Complex.I * Real.pi * (2 * (n : ℂ) - 1) / (α : ℂ)) * (x : ℂ)))
      =O[Filter.atTop] (fun x : ℝ ↦ |x| ^ (-α)) :=
  Real.mittagLefflerOne_neg_rpow_asymptotics_ge_two hα2

private lemma inv_Gamma_eq_mul_inv_Gamma_add_one (s : ℝ) :
    (Real.Gamma s)⁻¹ = s * (Real.Gamma (s + 1))⁻¹ := by
  by_cases hs0 : s = 0
  · subst hs0
    simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hs0, mul_inv]
    calc (Real.Gamma s)⁻¹ = (s * s⁻¹) * (Real.Gamma s)⁻¹ := by rw [mul_inv_cancel₀ hs0, one_mul]
      _ = s * (s⁻¹ * (Real.Gamma s)⁻¹) := by ring

/-- **Remark 2.2 (`GreenFunction.tex:317–319`)**: termwise differentiation of Eq. (2.5) for
$\alpha \in (0, 2)$ and truncation order $N \in \mathbb{N}$, together with the differentiated
uniform upper bounds used in Eqs. (3.7) and (3.10) across $0 < \alpha \le 2$ and $\alpha > 2$. -/
theorem rem_2_2_deriv_asymptotics :
    (∀ α ∈ Set.Ioo (0 : ℝ) 2, ∀ N : ℕ,
      (fun x : ℝ ↦ deriv (fun y : ℝ ↦ Real.mittagLefflerOne α (-(y ^ α))) x -
        ∑ k ∈ Finset.Icc 1 N,
          ((-1 : ℝ) ^ k * (α * (k : ℝ))) /
            (Real.Gamma (1 - α * (k : ℝ)) * x ^ (α * (k : ℝ) + 1)))
        =O[Filter.atTop] (fun x : ℝ ↦ |x| ^ (-(α * (N : ℝ) + α + 1)))) ∧
    (∀ α ∈ Set.Icc (1 : ℝ) 2, ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))| ≤ C) ∧
    (∀ α ∈ Set.Ioc (0 : ℝ) 2, ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))| ≤ C) ∧
    (∀ α : ℝ, 2 < α → ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      Real.exp (-(t * Real.cos (Real.pi / α))) *
        (t ^ (α - 1) * |Real.mittagLeffler α α (-(t ^ α))|) ≤ C) := by
  refine ⟨fun α hα N ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_, fun α hα2 ↦ ?_⟩
  · obtain ⟨C, hC, hbd⟩ :=
      Real.exists_abs_mittagLeffler_neg_sub_sum_le_div_pow hα.1 hα.2 0 N
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx_pos : 0 < x := by linarith
    have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
    have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα.1 (-1) hx_pos
    have hfn : (fun y : ℝ ↦ Real.mittagLefflerOne α (-(y ^ α))) =
        fun y : ℝ ↦ Real.mittagLefflerOne α (-1 * y ^ α) := by
      ext y; ring_nf
    have hderiv : deriv (fun y : ℝ ↦ Real.mittagLefflerOne α (-(y ^ α))) x =
        x⁻¹ * Real.mittagLeffler α 0 (-(x ^ α)) := by
      rw [hfn, hd.deriv]
      have hrpow : x ^ (α - 1) = x⁻¹ * x ^ α := by
        rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_mul_inv, mul_comm]
      calc -1 * x ^ (α - 1) * Real.mittagLeffler α α (-1 * x ^ α)
          = x⁻¹ * ((-(x ^ α)) * Real.mittagLeffler α α (-(x ^ α))) := by
              rw [hrpow]; ring_nf
        _ = x⁻¹ * Real.mittagLeffler α 0 (-(x ^ α)) := by
              rw [Real.mul_mittagLeffler_self hα.1 (-(x ^ α))]
    have hsum :
        (∑ k ∈ Finset.Icc 1 N,
          ((-1 : ℝ) ^ k * (α * (k : ℝ))) /
            (Real.Gamma (1 - α * (k : ℝ)) * x ^ (α * (k : ℝ) + 1))) =
        x⁻¹ * ∑ l ∈ Finset.Icc 1 N,
          (-1 : ℝ) ^ (l + 1) * (Real.Gamma (0 - α * (l : ℝ)))⁻¹ * (x ^ α) ^ (-(l : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hgamma : (Real.Gamma (0 - α * (k : ℝ)))⁻¹ =
          (-(α * (k : ℝ))) * (Real.Gamma (1 - α * (k : ℝ)))⁻¹ := by
        rw [zero_sub, show (1 : ℝ) - α * (k : ℝ) = -(α * (k : ℝ)) + 1 by ring]
        exact inv_Gamma_eq_mul_inv_Gamma_add_one (-(α * (k : ℝ)))
      have hxpow : x⁻¹ * (x ^ α) ^ (-(k : ℝ)) = (x ^ (α * (k : ℝ) + 1))⁻¹ := by
        rw [← Real.rpow_mul hx_pos.le, mul_neg, Real.rpow_neg hx_pos.le, ← mul_inv]
        congr 1
        rw [Real.rpow_add hx_pos, Real.rpow_one, mul_comm]
      have hsign : (-1 : ℝ) ^ (k + 1) * (-(α * (k : ℝ))) = (-1 : ℝ) ^ k * (α * (k : ℝ)) := by
        rw [pow_succ]; ring
      rw [hgamma, div_eq_mul_inv, mul_inv, ← hsign, ← hxpow]
      ring
    have hbound := hbd (x ^ α) hxα_pos
    rw [hderiv, hsum, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
    have hrhs : C * ‖|x| ^ (-(α * (N : ℝ) + α + 1))‖ =
        x⁻¹ * (C / (x ^ α) ^ (N + 1)) := by
      have hnn : 0 ≤ |x| ^ (-(α * (N : ℝ) + α + 1)) := Real.rpow_nonneg (abs_nonneg x) _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_pos hx_pos,
        Real.rpow_neg hx_pos.le, div_eq_mul_inv, ← Real.rpow_natCast (x ^ α),
        ← Real.rpow_mul hx_pos.le]
      have hpow_eq : x ^ (α * (N : ℝ) + α + 1) = x * x ^ (α * ((N + 1 : ℕ) : ℝ)) := by
        have hexp : α * (N : ℝ) + α + 1 = 1 + α * ((N + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_add hx_pos, Real.rpow_one]
      rw [hpow_eq, mul_inv]
      ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hx_pos.le)
  · exact Real.exists_bound_rpow_mul_abs_mittagLeffler_self hα.1 hα.2
  · exact Real.exists_bound_rpow_mul_abs_mittagLeffler_self_of_ge_one hα.1 hα.2
  · exact Real.exists_bound_exp_neg_cos_mul_rpow_mittagLeffler_self hα2

/-- **Remark 2.3 (`\label{rem-explicit}`, `GreenFunction.tex:321–333`)**: exact closed forms of
$E_\alpha(-x^\alpha)$ at integer orders $\alpha = 1, 2, 3, 4$. -/
theorem rem_2_3_explicit_cases (x : ℝ) :
    Real.mittagLefflerOne 1 (-x) = Real.exp (-x) ∧
    Real.mittagLefflerOne 2 (-(x ^ 2)) = Real.cos x ∧
    Real.mittagLefflerOne 3 (-(x ^ 3)) =
      (1 / 3) * Real.exp (-x) + (2 / 3) * Real.exp (x / 2) * Real.cos (Real.sqrt 3 * x / 2) ∧
    Real.mittagLefflerOne 4 (-(x ^ 4)) =
      Real.cos (x / Real.sqrt 2) * Real.cosh (x / Real.sqrt 2) :=
  ⟨Real.mittagLefflerOne_one (-x),
   (rem_2_1_exp_and_cos x).2,
   Real.mittagLefflerOne_three_neg_cube x,
   Real.mittagLefflerOne_four_neg_pow_four x⟩

/-- **Remark 2.3 (`\label{rem-explicit}`, `GreenFunction.tex:331`)**: at $\alpha = 1$, every
algebraic term in Eq. (2.5) for $k \in \{1, \dots, N\}$ has a non-positive integer argument
$1 - k \le 0$ in $\Gamma(1 - k)$ and therefore vanishes identically (together with the finite
sum over $1 \le k \le N$). -/
theorem rem_2_3_one_terms_zero (N : ℕ) :
    (∀ k ∈ Finset.Icc 1 N, ∀ x : ℝ,
      ((-1 : ℝ) ^ k) /
        (Real.Gamma (1 - (1 : ℝ) * (k : ℝ)) * x ^ ((1 : ℝ) * (k : ℝ))) = 0) ∧
    (∀ x : ℝ,
      (∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k) /
          (Real.Gamma (1 - (1 : ℝ) * (k : ℝ)) * x ^ ((1 : ℝ) * (k : ℝ)))) = 0) := by
  have hterm : ∀ k ∈ Finset.Icc 1 N, ∀ x : ℝ,
      ((-1 : ℝ) ^ k) /
        (Real.Gamma (1 - (1 : ℝ) * (k : ℝ)) * x ^ ((1 : ℝ) * (k : ℝ))) = 0 := by
    intro k hk x
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have harg : (1 : ℝ) - (1 : ℝ) * (k : ℝ) = -((k - 1 : ℕ) : ℝ) := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      rw [hk_eq]
      push_cast
      ring
    rw [harg, Real.Gamma_neg_nat_eq_zero, zero_mul, div_zero]
  exact ⟨hterm, fun x ↦ Finset.sum_eq_zero fun k hk ↦ hterm k hk x⟩

/-- **Lemma 2.4 (`\label{integralE}`, Eq. 2.7 `\label{integral-repr}`,
`GreenFunction.tex:335–342`, restricted to $x \ge 0$)**: for every $\alpha \in (0, 2)$ and
$x \ge 0$, $E_\alpha(-x^\alpha)$ admits the convergent real-line cosine integral representation and
satisfies $\lim_{x \to +\infty} E_\alpha(-x^\alpha) = 0$. -/
theorem lem_2_4_repaired_nonneg {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (∀ x : ℝ, 0 ≤ x →
      IntegrableOn
        (fun t : ℝ ↦
          t ^ (α - 1) * Real.cos (x * t) /
            (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)))
        (Set.Ioi 0) ∧
      Real.mittagLefflerOne α (-(x ^ α)) =
        (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (α - 1) * Real.cos (x * t) /
              (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))) ∧
    Tendsto (fun x : ℝ ↦ Real.mittagLefflerOne α (-(x ^ α))) atTop (𝓝 0) :=
  ⟨fun x hx ↦ ⟨Real.integrableOn_mittagLeffler_cosineKernel hα0 hα2 x,
    Real.mittagLefflerOne_neg_rpow_eq_integral hα0 hα2 hx⟩,
   Real.tendsto_mittagLefflerOne_neg_rpow_atTop hα0 hα2⟩

/-- **Lemma 2.4 (`\label{integralE}`, Eq. 2.7 `\label{integral-repr}`, even form on
$\mathbb{R}$ via $|x|^\alpha$)**: for every $\alpha \in (0, 2)$ and $x \in \mathbb{R}$, the
even cosine integral equals $E_\alpha(-|x|^\alpha)$. -/
theorem lem_2_4_repaired_abs {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (x : ℝ) :
    Real.mittagLefflerOne α (-(|x| ^ α)) =
      (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (α - 1) * Real.cos (x * t) /
            (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α)) :=
  Real.mittagLefflerOne_neg_abs_rpow_eq_integral hα0 hα2 x

/-- **Statement discrepancy disproof (`GreenFunction.tex:335`, Eq. 2.7)**: the literal phrasing
"for every $x \in \mathbb{R}$" in Eq. (2.7) fails at the integer exponent $\alpha = 1 \in (0, 2)$
and $x = -1 < 0$, where $E_1(-(-1)^1) = \mathrm{e} \neq \mathrm{e}^{-1}$ (since the cosine integral
is even in $x$ and equals $E_\alpha(-|x|^\alpha)$). -/
theorem not_lem_2_4_as_printed :
    ¬ (∀ α ∈ Set.Ioo (0 : ℝ) 2, ∀ x : ℝ,
      Real.mittagLefflerOne α (-(x ^ α)) =
        (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (α - 1) * Real.cos (x * t) /
              (1 + 2 * t ^ α * Real.cos (Real.pi * α / 2) + t ^ (2 * α))) := by
  intro hall
  have h1 := hall 1 ⟨zero_lt_one, one_lt_two⟩ (-1)
  have hrhs := Real.mittagLefflerOne_neg_abs_rpow_eq_integral (α := 1) zero_lt_one one_lt_two (-1)
  rw [← hrhs] at h1
  rw [Real.rpow_one, Real.rpow_one, abs_neg, abs_one, neg_neg,
    Real.mittagLefflerOne_one, Real.mittagLefflerOne_one] at h1
  have hgt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- **Remark 2.4 (`GreenFunction.tex:343–354`)**: at $\alpha = 3 > 2$ and $x = 0$, the formal
cosine integral evaluates to $-1/3$, whereas $E_3(0) = 1$, confirming the breakdown of Eq. (2.7)
beyond $\alpha = 2$. -/
theorem rem_2_4_three_zero_discrepancy :
    Real.mittagLefflerOne 3 0 = 1 ∧
    (2 / Real.pi) * Real.sin (Real.pi * 3 / 2) *
      (∫ t in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) /
        (1 + 2 * t ^ (3 : ℝ) * Real.cos (Real.pi * 3 / 2) + t ^ (2 * (3 : ℝ)))) = -(1 / 3) ∧
    Real.mittagLefflerOne 3 0 ≠
      (2 / Real.pi) * Real.sin (Real.pi * 3 / 2) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) /
          (1 + 2 * t ^ (3 : ℝ) * Real.cos (Real.pi * 3 / 2) + t ^ (2 * (3 : ℝ))) := by
  have he3 : Real.mittagLefflerOne 3 0 = 1 := by
    rw [Real.mittagLefflerOne_def, Real.mittagLeffler_zero, Real.Gamma_one, inv_one]
  have hint := Real.integral_mittagLeffler_kernel_three_zero
  exact ⟨he3, hint, by rw [he3, hint]; norm_num⟩

end Papers.arxiv_2101_02269
