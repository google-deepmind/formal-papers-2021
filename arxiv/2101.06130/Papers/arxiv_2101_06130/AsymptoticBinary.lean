module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky, "Random
   and quasi-random designs in group testing", arXiv:2101.06130,
   https://arxiv.org/abs/2101.06130. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Colex
public import «Papers».arxiv_2101_06130.AsymptoticBinomial
public import «Papers».arxiv_2101_06130.AsymptoticNoisy
public import «Papers».arxiv_2101_06130.AsymptoticTech
public import «Papers».arxiv_2101_06130.DiscreteSearchLies
public import «Papers».arxiv_2101_06130.GroupTestingBinary

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Existence Thresholds for Binary Exact Group Testing

This module formalizes the exact-recovery asymptotic threshold expansions of Section 5.3
(`\label{sec:bin_exact}`) of `arXiv:2101.06130v2` for binary (disjunctive) group testing on
$\mathcal{P}_n^d$ and $\mathcal{P}_n^{\le d}$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.06130».binaryLimRatio`,
  `Papers.«arxiv-2101.06130».isBigO_qNormBinary_sub_binaryLimRatio`,
  `Papers.«arxiv-2101.06130».isLittleO_qNormBinary_sub_binaryLimRatio`:
  limiting binary collision probability $1 - (1 - \lambda)^l - (1 - \lambda)^m +
  2(1 - \lambda)^{l+m-p}$ and $O(1/n)$ / $o(1/\log n)$ convergence of `qNormBinary`.
- `Papers.«arxiv-2101.06130».binaryDenomG`, `Papers.«arxiv-2101.06130».binaryDenomH`,
  `Papers.«arxiv-2101.06130».BinaryLeProfile`,
  `Papers.«arxiv-2101.06130».maximizerSet_binaryExact_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».maximizerSet_binaryExact_subsetsLeCard`,
  `Papers.«arxiv-2101.06130».tendsto_thresholdReal_binaryExact_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».eventually_exactThresholdN_binary_subsetsOfCard`,
  `Papers.«arxiv-2101.06130».tendsto_thresholdReal_binaryExact_subsetsLeCard`,
  `Papers.«arxiv-2101.06130».eventually_exactThresholdN_binary_subsetsLeCard`:
  exact-recovery thresholds `\eqref{eq:Nas01}` ($\lambda = 1/(d+1)$ on $\mathcal{P}_n^d$) and
  `\eqref{eq:Nas05}` ($\lambda = 1/d$ on $\mathcal{P}_n^{\le d}$ for $d \ge 3$).

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`),
Section 5.3 (`\label{sec:bin_exact}`, `\eqref{eq:Nas01}`, `\eqref{eq:Nas05}`).
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology Asymptotics MeasureTheory

/-! ### Limiting binary collision probability and $O(1/n)$ convergence -/

/-- Limiting binary collision probability
$1 - (1 - \lambda)^l - (1 - \lambda)^m + 2 (1 - \lambda)^{l + m - p}$ for target subsets of
sizes $l, m$ intersecting in $p$ elements under test density $\lambda$. -/
def binaryLimRatio (lam : ℝ) (l m p : ℕ) : ℝ :=
  1 - (1 - lam) ^ l - (1 - lam) ^ m + 2 * (1 - lam) ^ (l + m - p)

/-- Unfolding lemma for `binaryLimRatio`. -/
lemma binaryLimRatio_def (lam : ℝ) (l m p : ℕ) :
    binaryLimRatio lam l m p =
      1 - (1 - lam) ^ l - (1 - lam) ^ m + 2 * (1 - lam) ^ (l + m - p) := by rfl

/-- Diagonal target-size specialization of `binaryLimRatio`. -/
@[simp, grind =]
lemma binaryLimRatio_diag_sizes (lam : ℝ) (d p : ℕ) :
    binaryLimRatio lam d d p = 1 - 2 * (1 - lam) ^ d + 2 * (1 - lam) ^ (2 * d - p) := by
  rw [binaryLimRatio_def, show d + d = 2 * d by omega]
  ring

/-- Strict positivity of `binaryLimRatio` for profiles with `p ≤ m` and `0 < lam < 1`. -/
theorem binaryLimRatio_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {l m p : ℕ}
    (hpm : p ≤ m) :
    0 < binaryLimRatio lam l m p := by
  let q : ℝ := 1 - lam
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hql : q ^ l ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hqm : q ^ m ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hqp : q ^ p ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hpow : q ^ (l + m - p) * q ^ p = q ^ l * q ^ m := by
    rw [← pow_add, ← pow_add, show l + m - p + p = l + m by omega]
  have hid : binaryLimRatio lam l m p =
      (1 - q ^ l) * (1 - q ^ m) + q ^ (l + m - p) * (2 - q ^ p) := by
    rw [binaryLimRatio_def]
    dsimp only [q] at hpow ⊢
    linear_combination hpow
  rw [hid]
  have h1 : 0 ≤ (1 - q ^ l) * (1 - q ^ m) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < q ^ (l + m - p) * (2 - q ^ p) := mul_pos (pow_pos hq0 _) (by linarith)
  linarith

/-- Strict upper bound `binaryLimRatio lam l m p < 1` for off-diagonal profiles
(`p ≤ m`, `p < l`) and `0 < lam < 1`. -/
theorem binaryLimRatio_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {l m p : ℕ}
    (hpm : p ≤ m) (hpl : p < l) :
    binaryLimRatio lam l m p < 1 := by
  let q : ℝ := 1 - lam
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hle_l : q ^ (l + m - p) ≤ q ^ l := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have hlt_m : q ^ (l + m - p) < q ^ m := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
  rw [binaryLimRatio_def]
  change 1 - q ^ l - q ^ m + 2 * q ^ (l + m - p) < 1
  linarith

/-- Combined `(0, 1)` membership for `binaryLimRatio`. -/
theorem binaryLimRatio_mem_Ioo {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {l m p : ℕ}
    (hpm : p ≤ m) (hpl : p < l) :
    0 < binaryLimRatio lam l m p ∧ binaryLimRatio lam l m p < 1 :=
  ⟨binaryLimRatio_pos hlam0 hlam1 hpm, binaryLimRatio_lt_one hlam0 hlam1 hpm hpl⟩

/-- Quantitative $O(1/n)$ convergence of `qNormBinary n (s n) l m p` to
`binaryLimRatio lam l m p` when $s(n) = \lambda n + O(1)$ with $0 < \lambda < 1$ and $p < l$. -/
theorem isBigO_qNormBinary_sub_binaryLimRatio {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {s : ℕ → ℕ} (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    {l m p : ℕ} (hpl : p < l) :
    (fun n : ℕ ↦ qNormBinary n (s n) l m p - binaryLimRatio lam l m p) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hterm : ∀ w : ℕ,
      (fun n : ℕ ↦ ((intChoose ((n : ℤ) - w) (s n) : ℝ) / (n.choose (s n) : ℝ)) -
        (1 - lam) ^ w) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := fun w ↦ by
    simpa using intChoose_div_choose_isBigO_inv (Nat.zero_le w) hlam0 hlam1 hs
  have hne : ¬ (l = m ∧ p = l) := by omega
  have hcomb := ((hterm l).add (hterm m)).sub ((hterm (l + m - p)).const_mul_left 2)
  refine hcomb.neg_left.congr (fun n ↦ ?_) (fun _ ↦ rfl)
  rw [qNormBinary_of_ne hne, binaryLimRatio_def]
  have harg : (n : ℤ) - l - m + p = (n : ℤ) - ((l + m - p : ℕ) : ℤ) := by omega
  rw [harg]
  ring

/-- Logarithmic $o(1 / \log n)$ convergence of `qNormBinary n (s n) l m p` to
`binaryLimRatio lam l m p` when $s(n) = \lambda n + O(1)$ with $0 < \lambda < 1$ and $p < l$. -/
theorem isLittleO_qNormBinary_sub_binaryLimRatio {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {s : ℕ → ℕ} (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    {l m p : ℕ} (hpl : p < l) :
    (fun n : ℕ ↦ qNormBinary n (s n) l m p - binaryLimRatio lam l m p) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
  isLittleO_inv_log (isBigO_qNormBinary_sub_binaryLimRatio hlam0 hlam1 hs hpl)

/-! ### Elementary analytic inequalities and linear-order bridges -/

private lemma one_sub_pow_mul_lt_opt {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hne : lam ≠ 1 / (m + 1 : ℝ)) :
    (1 - lam) ^ m * lam < (m : ℝ) ^ m / ((m + 1 : ℝ) ^ (m + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have h1mlam : 0 < 1 - lam := by linarith
  let x : ℝ := (m + 1 : ℝ) * (1 - lam) / (m : ℝ)
  let y : ℝ := (m + 1 : ℝ) * lam
  have hx_pos : 0 < x := by positivity
  have hy_pos : 0 < y := by positivity
  have hy_ne : y ≠ 1 := by
    intro hy1
    apply hne
    dsimp only [y] at hy1
    field_simp [hm1_pos.ne']
    linarith
  have hlog_x : (m : ℝ) * Real.log x ≤ (m : ℝ) * (x - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx_pos) hm_pos.le
  have hlog_y : Real.log y < y - 1 := Real.log_lt_sub_one_of_pos hy_pos hy_ne
  have hsum_xy : (m : ℝ) * (x - 1) + (y - 1) = 0 := by
    dsimp only [x, y]
    field_simp [hm_pos.ne']
    ring
  have hlog_lt : (m : ℝ) * Real.log x + Real.log y < 0 := by linarith
  have hexp_lt : x ^ m * y < 1 := by
    have h := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_zero, Real.exp_add, Real.exp_nat_mul, Real.exp_log hx_pos,
      Real.exp_log hy_pos] at h
  have hprod : x ^ m * y =
      ((m + 1 : ℝ) ^ (m + 1) / (m : ℝ) ^ m) * ((1 - lam) ^ m * lam) := by
    dsimp only [x, y]
    rw [div_pow, mul_pow, pow_succ]
    field_simp [hm_pos.ne']
  rw [hprod] at hexp_lt
  have hscale_pos : 0 < (m : ℝ) ^ m / ((m + 1 : ℝ) ^ (m + 1)) := by positivity
  have hmul := mul_lt_mul_of_pos_left hexp_lt hscale_pos
  have hcancel : ((m : ℝ) ^ m / ((m + 1 : ℝ) ^ (m + 1))) *
      (((m + 1 : ℝ) ^ (m + 1) / (m : ℝ) ^ m) * ((1 - lam) ^ m * lam)) =
      (1 - lam) ^ m * lam := by
    have h1 : (m : ℝ) ^ m ≠ 0 := by positivity
    have h2 : (m + 1 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    field_simp [h1, h2]
  rwa [hcancel, mul_one] at hmul

private lemma div_neg_log_one_sub_strictAnti {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hb1 : b < 1) :
    b / (- Real.log (1 - b)) < a / (- Real.log (1 - a)) := by
  let r : ℝ := a / b
  let u : ℝ := 1 - b
  have hb0 : 0 < b := lt_trans ha0 hab
  have hr0 : 0 < r := div_pos ha0 hb0
  have hr1 : r < 1 := (div_lt_one hb0).mpr hab
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have hu1 : u < 1 := by dsimp only [u]; linarith
  let M : ℝ := 1 - r + r * u
  have hM_eq : M = 1 - a := by
    dsimp only [M, r, u]
    field_simp [hb0.ne']
    ring
  have hM0 : 0 < M := by rw [hM_eq]; linarith
  have hM1 : M < 1 := by rw [hM_eq]; linarith
  have h1M_ne : 1 / M ≠ 1 := by
    intro h
    have : M = 1 := by field_simp [hM0.ne'] at h; linarith
    linarith
  have h1 : (1 - r) * Real.log (1 / M) < (1 - r) * (1 / M - 1) :=
    mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos zero_lt_one hM0) h1M_ne)
      (by linarith)
  have h2 : r * Real.log (u / M) ≤ r * (u / M - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu0 hM0)) hr0.le
  have hrhs0 : (1 - r) * (1 / M - 1) + r * (u / M - 1) = 0 := by
    have hnum : (1 - r) + r * u = M := rfl
    field_simp [hM0.ne']
    linarith
  have hlhs : (1 - r) * Real.log (1 / M) + r * Real.log (u / M) =
      r * Real.log u - Real.log M := by
    rw [Real.log_div one_ne_zero hM0.ne', Real.log_one, Real.log_div hu0.ne' hM0.ne']
    ring
  have hlog_lt : r * Real.log (1 - b) < Real.log (1 - a) := by
    have : r * Real.log u - Real.log M < 0 := by linarith
    rwa [hM_eq, sub_lt_zero] at this
  have hlog_a_pos : 0 < - Real.log (1 - a) :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hlog_b_pos : 0 < - Real.log (1 - b) := neg_pos.mpr (Real.log_neg hu0 hu1)
  rw [div_lt_div_iff₀ hlog_b_pos hlog_a_pos]
  dsimp only [r] at hlog_lt
  have hmul := mul_lt_mul_of_pos_left hlog_lt hb0
  have hcancel : b * (a / b * Real.log (1 - b)) = a * Real.log (1 - b) := by
    field_simp [hb0.ne']
  rw [hcancel] at hmul
  linarith

private lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (j : ℕ) :
    1 - (j : ℝ) * x ≤ (1 - x) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (j : ℝ) * x) * (1 - x) ≤ (1 - x) ^ j * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (j : ℝ) * x ^ 2 := by positivity
    linarith [show (1 - (j : ℝ) * x) * (1 - x) =
      1 - ((j : ℝ) + 1) * x + (j : ℝ) * x ^ 2 by ring]

private lemma two_mul_sum_range_cast (k : ℕ) :
    2 * (∑ j ∈ Finset.range k, (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma geom_sum_one_sub {q : ℝ} (k : ℕ) :
    (∑ j ∈ Finset.range k, q ^ j) * (1 - q) = 1 - q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private lemma maximizerSet_eq_singleton_of_strict {ι : Type*} [Fintype ι] [Nonempty ι]
    {α rLim : ι → ℝ} {j₀ : ι}
    (hstrict : ∀ i : ι, i ≠ j₀ → α i / (- Real.log (rLim i)) < α j₀ / (- Real.log (rLim j₀))) :
    maximizerSet α rLim = {j₀} := by
  have hC : leadingExpC α rLim = α j₀ / (- Real.log (rLim j₀)) := by
    rw [leadingExpC_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (fun i ↦ α i / (- Real.log (rLim i))) (Finset.mem_univ j₀))
    by_cases hi : i = j₀
    · rw [hi]
    · exact (hstrict i hi).le
  ext i
  rw [mem_maximizerSet_iff, Finset.mem_singleton, hC]
  exact ⟨fun heq ↦ by by_contra hi; exact (hstrict i hi).ne heq, fun hi ↦ by rw [hi]⟩

private lemma eventually_pos_and_range {ι : Type*} [Finite ι] {cCoeff rLim α : ι → ℝ}
    {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i) (hr : ∀ i, 0 < rLim i ∧ rLim i < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i,
      (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) :
    (∀ᶠ n in atTop, ∀ i, 0 < qSeq i n) ∧
      (∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1) := by
  constructor
  · rw [Filter.eventually_all]
    intro i
    have hev := (hq_asymp i).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hden_pos : 0 < cCoeff i * (n : ℝ) ^ (α i) :=
      mul_pos (hc i) (Real.rpow_pos_of_pos hn_pos _)
    have hmul := (lt_div_iff₀ hden_pos).mp hn
    linarith
  · rw [Filter.eventually_all]
    intro i
    have hinv0 : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsub0 : Tendsto (fun n : ℕ ↦ rSeq i n - rLim i) atTop (nhds 0) :=
      (isLittleO_const_iff (one_ne_zero (α := ℝ))).mp
        ((hr_asymp i).trans ((isLittleO_const_iff (one_ne_zero (α := ℝ))).mpr hinv0))
    have htend : Tendsto (rSeq i) atTop (nhds (rLim i)) := by
      simpa using hsub0.add_const (rLim i)
    exact (htend.eventually (lt_mem_nhds (hr i).1)).and
      (htend.eventually (gt_mem_nhds (hr i).2))

private lemma eventually_design_bounds (d : ℕ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {s : ℕ → ℕ} (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, 2 * d ≤ n ∧ 1 ≤ s n ∧ s n ≤ n - d := by
  obtain ⟨C, hC⟩ := hs.bound
  have hlo : Tendsto (fun n : ℕ ↦ (lam / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hhi : Tendsto (fun n : ℕ ↦ ((1 - lam) / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  filter_upwards [eventually_ge_atTop (2 * d + 1), hC,
    hlo.eventually_ge_atTop (|C| + 2), hhi.eventually_ge_atTop (|C| + (d : ℝ) + 1)]
    with n hn hbd h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hbd
  have hbd_lo : lam * (n : ℝ) - |C| ≤ (s n : ℝ) := by
    linarith [neg_abs_le ((s n : ℝ) - lam * (n : ℝ)), le_abs_self C]
  have hbd_hi : (s n : ℝ) ≤ lam * (n : ℝ) + |C| := by
    linarith [le_abs_self ((s n : ℝ) - lam * (n : ℝ)), le_abs_self C]
  have hs1_real : (1 : ℝ) ≤ (s n : ℝ) := by linarith
  have hsn_real : (s n : ℝ) + (d : ℝ) ≤ (n : ℝ) := by linarith
  have hsn_nat : s n + d ≤ n := by exact_mod_cast hsn_real
  exact ⟨by omega, by exact_mod_cast hs1_real, by omega⟩

private lemma finset_filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) : @Finset.filter α p d₁ s = @Finset.filter α p d₂ s := by
  rw [Subsingleton.elim d₁ d₂]

/-- Canonical colexicographic linear order on `Finset (Fin n)` instantiating `[LinearOrder τ]` in
`exactThresholdN` and `exactLiesThresholdN` (whose unordered `Sym2` sums do not depend on the
choice of linear order). -/
@[instance_reducible]
def binaryFinsetLinearOrder (n : ℕ) : LinearOrder (Finset (Fin n)) :=
  LinearOrder.lift' toColex toColex.injective

/-- Independence of `exactThresholdN` on `Finset (Fin n)` from the `[LinearOrder]` instance. -/
theorem exactThresholdN_binary_congr {χ υ : Type*} [MeasurableSpace χ] {n : ℕ}
    (inst₁ inst₂ : LinearOrder (Finset (Fin n))) (f : χ → Finset (Fin n) → υ)
    (Tset : Finset (Finset (Fin n))) (R : Measure χ) :
    @exactThresholdN χ (Finset (Fin n)) υ _ inst₁ f Tset R =
      @exactThresholdN χ (Finset (Fin n)) υ _ inst₂ f Tset R := by
  rw [@exactThresholdN_def _ _ _ _ inst₁, @exactThresholdN_def _ _ _ _ inst₂]
  congr 1; ext N; simp only [Set.mem_ofPred_eq]
  rw [finset_filter_congr_dec Tset.sym2 (fun z ↦ ¬ z.IsDiag) _ _]

/-! ### Section 5.3 Part 1: Binary exact recovery on $\mathcal{P}_n^d$ (`\eqref{eq:Nas01}`) -/

/-- Binary exact-recovery denominator
$G(d) = -\log_2\bigl(1 - 2 d^d / (d + 1)^{d + 1}\bigr)$ on $\mathcal{P}_n^d$
(`\eqref{eq:Nas01}`, line 2573). -/
noncomputable def binaryDenomG (d : ℕ) : ℝ :=
  - Real.logb 2 (1 - 2 * (d : ℝ) ^ d / ((d + 1 : ℝ) ^ (d + 1)))

/-- Unfolding lemma for `binaryDenomG`. -/
lemma binaryDenomG_def (d : ℕ) :
    binaryDenomG d = - Real.logb 2 (1 - 2 * (d : ℝ) ^ d / ((d + 1 : ℝ) ^ (d + 1))) := by rfl

private lemma binaryLimRatio_opt_card_pred {d : ℕ} (hd : 1 ≤ d) :
    binaryLimRatio (1 / (d + 1 : ℝ)) d d (d - 1) =
      1 - 2 * (d : ℝ) ^ d / ((d + 1 : ℝ) ^ (d + 1)) := by
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hsub : 1 - 1 / (d + 1 : ℝ) = (d : ℝ) / (d + 1 : ℝ) := by
    field_simp [hd1_pos.ne']
    ring
  rw [binaryLimRatio_diag_sizes, hsub, show 2 * d - (d - 1) = d + 1 by omega]
  rw [div_pow, div_pow, pow_succ (d : ℝ) d, pow_succ (d + 1 : ℝ) d]
  field_simp [hd1_pos.ne']
  ring

/-- Strict positivity of `binaryDenomG d` for $d \ge 1$. -/
theorem binaryDenomG_pos {d : ℕ} (hd : 1 ≤ d) : 0 < binaryDenomG d := by
  have hlam0 : 0 < 1 / (d + 1 : ℝ) := by positivity
  have hlam1 : 1 / (d + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨hr0, hr1⟩ := binaryLimRatio_mem_Ioo hlam0 hlam1 (l := d) (m := d) (p := d - 1)
    (by omega) (by omega)
  rw [binaryLimRatio_opt_card_pred hd] at hr0 hr1
  rw [binaryDenomG_def, Real.logb, neg_div']
  exact div_pos (neg_pos.mpr (Real.log_neg hr0 hr1)) (Real.log_pos (by norm_num))

/-- Profile collision-probability sequence $r_{p,n} = q_{\mathcal{P}_n^{s(n)}, n, d, d, p}$ on
`Fin d`. -/
noncomputable def binaryCardRSeq (d : ℕ) (s : ℕ → ℕ) (p : Fin d) (n : ℕ) : ℝ :=
  qNormBinary n (s n) d d p.1

/-- Unfolding lemma for `binaryCardRSeq`. -/
lemma binaryCardRSeq_def (d : ℕ) (s : ℕ → ℕ) (p : Fin d) (n : ℕ) :
    binaryCardRSeq d s p n = qNormBinary n (s n) d d p.1 := by rfl

/-- Unordered pair-count sequence $q_{p,n} = Q(n, d, d, p)$ on `Fin d` for exact recovery on
$\mathcal{P}_n^d$. -/
noncomputable def binaryExactCardQSeq (d : ℕ) (p : Fin d) (n : ℕ) : ℝ :=
  (pairProfileCount n d d p.1 : ℝ)

/-- Unfolding lemma for `binaryExactCardQSeq`. -/
lemma binaryExactCardQSeq_def (d : ℕ) (p : Fin d) (n : ℕ) :
    binaryExactCardQSeq d p n = (pairProfileCount n d d p.1 : ℝ) := by rfl

/-- Closed-form asymptotic approximation
$\bigl((d + 1)\log_2 n - \log_2((d - 1)!) - 1\bigr) / G(d)$ of `\eqref{eq:Nas01}`. -/
noncomputable def binaryExactCardApprox (n d : ℕ) : ℝ :=
  ((d + 1 : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d - 1).factorial : ℝ) - 1) /
    binaryDenomG d

/-- Unfolding lemma for `binaryExactCardApprox`. -/
lemma binaryExactCardApprox_def (n d : ℕ) :
    binaryExactCardApprox n d =
      ((d + 1 : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d - 1).factorial : ℝ) - 1) /
        binaryDenomG d := by rfl

/-- Strict maximization of $(1 - \lambda)^d \lambda$ at $\lambda = 1 / (d + 1)$, yielding a
strictly larger limiting collision probability at $p = d - 1$ for every
$\lambda \in (0, 1) \setminus \{1 / (d + 1)\}$ (Section 5.3, line 2566). -/
theorem binaryLimRatio_exact_subsetsOfCard_gt_of_ne {d : ℕ} (hd : 1 ≤ d) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ 1 / (d + 1 : ℝ)) :
    (1 - lam) ^ d * lam < (d : ℝ) ^ d / ((d + 1 : ℝ) ^ (d + 1)) ∧
      binaryLimRatio (1 / (d + 1 : ℝ)) d d (d - 1) < binaryLimRatio lam d d (d - 1) := by
  have hlt := one_sub_pow_mul_lt_opt hd hlam0 hlam1 hne
  refine ⟨hlt, ?_⟩
  rw [binaryLimRatio_opt_card_pred hd, binaryLimRatio_diag_sizes,
    show 2 * d - (d - 1) = d + 1 by omega, pow_succ (1 - lam) d]
  have hexp : (1 - lam) ^ d * (1 - lam) = (1 - lam) ^ d - (1 - lam) ^ d * lam := by ring
  rw [hexp]
  linarith [show 2 * (d : ℝ) ^ d / ((d + 1 : ℝ) ^ (d + 1)) =
    2 * ((d : ℝ) ^ d / ((d + 1 : ℝ) ^ (d + 1))) by ring]

/-- For $d \ne 0$ and $\lambda = 1 / (d + 1)$, the maximizing index set $\mathcal{J}$ on `Fin d`
for exact recovery on $\mathcal{P}_n^d$ is the singleton $\{d - 1\}$ (Section 5.3, line 2566). -/
theorem maximizerSet_binaryExact_subsetsOfCard {d : ℕ} [NeZero d] :
    maximizerSet (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ))
      (fun p : Fin d ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1) =
      {⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩} := by
  have hd : 1 ≤ d := NeZero.pos d
  let α : Fin d → ℝ := fun p ↦ ((2 * d - p.1 : ℕ) : ℝ)
  let rLim : Fin d → ℝ := fun p ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1
  let p₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hlam0 : 0 < 1 / (d + 1 : ℝ) := by positivity
  have hlam1 : 1 / (d + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine maximizerSet_eq_singleton_of_strict fun p hp_ne ↦ ?_
  have hp_lt : p.1 < d - 1 := by
    have : p.1 ≠ d - 1 := fun h ↦ hp_ne (Fin.ext h)
    omega
  let k : ℕ := d - p.1
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hkd : k ≤ d := Nat.sub_le d p.1
  let q : ℝ := (d : ℝ) / (d + 1 : ℝ)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hq_eq : 1 - 1 / (d + 1 : ℝ) = q := by dsimp only [q]; field_simp [hd1_pos.ne']; ring
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one hd1_pos]; linarith
  let t₀ : ℝ := 2 * q ^ d * (1 - q)
  let t : ℝ := 2 * q ^ d * (1 - q ^ k)
  have hrp₀ : rLim p₀ = 1 - t₀ := by
    dsimp only [rLim, p₀, t₀]
    rw [binaryLimRatio_diag_sizes, hq_eq, show 2 * d - (d - 1) = d + 1 by omega, pow_succ]
    ring
  have hrp : rLim p = 1 - t := by
    dsimp only [rLim, t]
    rw [binaryLimRatio_diag_sizes, hq_eq, show 2 * d - p.1 = d + k by omega, pow_add]
    ring
  have ht₀_pos : 0 < t₀ := mul_pos (mul_pos zero_lt_two (pow_pos hq0 d)) (by linarith)
  have ht_lt_one : t < 1 := by
    have hrp_pos := binaryLimRatio_pos hlam0 hlam1 (l := d) (m := d) (p := p.1) p.2.le
    change 0 < rLim p at hrp_pos
    linarith
  have ht₀_lt_t : t₀ < t := by
    dsimp only [t₀, t]
    have hqk : q ^ k < q ^ 1 := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
    rw [pow_one] at hqk
    have hqd : 0 < 2 * q ^ d := by positivity
    nlinarith
  have hlog_anti := div_neg_log_one_sub_strictAnti ht₀_pos ht₀_lt_t ht_lt_one
  have hsum_ge : 2 * (d + k : ℝ) < 2 * (d + 1 : ℝ) * (∑ j ∈ Finset.range k, q ^ j) := by
    have hbern : ∀ j ∈ Finset.range k,
        (d + 1 : ℝ) - (j : ℝ) ≤ (d + 1 : ℝ) * q ^ j := fun j _ ↦ by
      have hb := one_sub_mul_le_pow (x := 1 / (d + 1 : ℝ)) (by linarith) j
      rw [hq_eq] at hb
      have hm := mul_le_mul_of_nonneg_left hb hd1_pos.le
      have hlin : (d + 1 : ℝ) * (1 - (j : ℝ) * (1 / (d + 1 : ℝ))) = (d + 1 : ℝ) - (j : ℝ) := by
        field_simp [hd1_pos.ne']
      rwa [hlin] at hm
    have hsum_b := Finset.sum_le_sum hbern
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum_b
    have h2sum := two_mul_sum_range_cast k
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk_le_d : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
    have hquad : 0 < (2 * (d : ℝ) - (k : ℝ)) * ((k : ℝ) - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  have ht_pos : 0 < t := lt_trans ht₀_pos ht₀_lt_t
  have hrat_lt : ((d + k : ℝ) / t) < ((d + 1 : ℝ) / t₀) := by
    rw [div_lt_div_iff₀ ht_pos ht₀_pos]
    have ht_rel : t = t₀ * (∑ j ∈ Finset.range k, q ^ j) := by
      dsimp only [t, t₀]
      have hg := geom_sum_one_sub (q := q) k
      linear_combination 2 * q ^ d * hg.symm
    rw [ht_rel]
    nlinarith
  have hα₀ : α p₀ = (d + 1 : ℝ) := by
    dsimp only [α, p₀]
    have : 2 * d - (d - 1) = d + 1 := by omega
    exact_mod_cast this
  have hαp : α p = (d + k : ℝ) := by
    dsimp only [α]
    have : 2 * d - p.1 = d + k := by omega
    exact_mod_cast this
  change α p / (- Real.log (rLim p)) < α p₀ / (- Real.log (rLim p₀))
  rw [hαp, hα₀, hrp, hrp₀]
  have hlog_t_pos : 0 < t / (- Real.log (1 - t)) :=
    div_pos ht_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
  have hprod := mul_lt_mul'' hrat_lt hlog_anti (div_nonneg (by positivity) ht_pos.le)
    hlog_t_pos.le
  have hc1 : ((d + k : ℝ) / t) * (t / (- Real.log (1 - t))) =
      (d + k : ℝ) / (- Real.log (1 - t)) := by field_simp [ht_pos.ne']
  have hc2 : ((d + 1 : ℝ) / t₀) * (t₀ / (- Real.log (1 - t₀))) =
      (d + 1 : ℝ) / (- Real.log (1 - t₀)) := by field_simp [ht₀_pos.ne']
  rwa [hc1, hc2] at hprod

/-- Strict optimality of $\lambda = 1 / (d + 1)$ for the leading asymptotic test-count exponent
`leadingExpC` on $\mathcal{P}_n^d$ ($d \ne 0$, Section 5.3 line 2566). -/
theorem leadingExpC_binaryExact_subsetsOfCard_lt_of_ne {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ 1 / (d + 1 : ℝ)) :
    leadingExpC (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1) <
      leadingExpC (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ))
        (fun p : Fin d ↦ binaryLimRatio lam d d p.1) := by
  have hd : 1 ≤ d := NeZero.pos d
  let p₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hJ := maximizerSet_binaryExact_subsetsOfCard (d := d)
  rw [leadingExpC_eq_of_maximizerSet_singleton hJ]
  have hlt_r := (binaryLimRatio_exact_subsetsOfCard_gt_of_ne hd hlam0 hlam1 hne).2
  have hr₀_pos : 0 < binaryLimRatio (1 / (d + 1 : ℝ)) d d p₀.1 :=
    binaryLimRatio_pos (by positivity) (by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith) p₀.2.le
  have hr_lt1 : binaryLimRatio lam d d p₀.1 < 1 :=
    binaryLimRatio_lt_one hlam0 hlam1 p₀.2.le p₀.2
  have hr_pos : 0 < binaryLimRatio lam d d p₀.1 := lt_trans hr₀_pos hlt_r
  have hlog_lt : - Real.log (binaryLimRatio lam d d p₀.1) <
      - Real.log (binaryLimRatio (1 / (d + 1 : ℝ)) d d p₀.1) :=
    neg_lt_neg (Real.log_lt_log hr₀_pos hlt_r)
  have hlog_pos : 0 < - Real.log (binaryLimRatio lam d d p₀.1) :=
    neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
  have hα_pos : (0 : ℝ) < ((2 * d - p₀.1 : ℕ) : ℝ) := by
    have : 0 < 2 * d - p₀.1 := by dsimp only [p₀]; omega
    exact_mod_cast this
  have hdiv_lt : ((2 * d - p₀.1 : ℕ) : ℝ) /
        (- Real.log (binaryLimRatio (1 / (d + 1 : ℝ)) d d p₀.1)) <
      ((2 * d - p₀.1 : ℕ) : ℝ) / (- Real.log (binaryLimRatio lam d d p₀.1)) :=
    div_lt_div_of_pos_left hα_pos hlog_pos hlog_lt
  rw [leadingExpC_def]
  exact lt_of_lt_of_le hdiv_lt
    (Finset.le_sup' (fun p : Fin d ↦ ((2 * d - p.1 : ℕ) : ℝ) /
      (- Real.log (binaryLimRatio lam d d p.1))) (Finset.mem_univ p₀))

private lemma binaryExactCardQSeq_asymp (d : ℕ) (p : Fin d) :
    Tendsto (fun n : ℕ ↦ binaryExactCardQSeq d p n /
        (pairProfileAsympCoeff d d p.1 * (n : ℝ) ^ (((2 * d - p.1 : ℕ) : ℝ))))
      atTop (nhds 1) := by
  refine (pairProfileCount_div_tendsto_one p.2.le le_rfl p.2).congr fun n ↦ ?_
  rw [binaryExactCardQSeq_def, Real.rpow_natCast, show d + d - p.1 = 2 * d - p.1 by omega]

/-- Asymptotic expansion `\eqref{eq:Nas01}` for exact recovery in the binary model on
$\mathcal{P}_n^d$ with $s(n) = \frac{1}{d + 1} n + O(1)$ ($d \ge 1$):
$M_0(n) = \bigl((d + 1)\log_2 n - \log_2((d - 1)!) - 1\bigr) / G(d) + o(1)$. -/
theorem tendsto_thresholdReal_binaryExact_subsetsOfCard {d : ℕ} (hd : 1 ≤ d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / (d + 1 : ℝ)) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦
        thresholdReal (binaryExactCardQSeq d) (binaryCardRSeq d s) n -
          binaryExactCardApprox n d)
      atTop (nhds 0) := by
  have : NeZero d := ⟨by omega⟩
  let cCoeff : Fin d → ℝ := fun p ↦ pairProfileAsympCoeff d d p.1
  let rLim : Fin d → ℝ := fun p ↦ binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1
  let α : Fin d → ℝ := fun p ↦ ((2 * d - p.1 : ℕ) : ℝ)
  let p₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hlam0 : 0 < 1 / (d + 1 : ℝ) := by positivity
  have hlam1 : 1 / (d + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hc : ∀ p : Fin d, 0 < cCoeff p := fun p ↦ pairProfileAsympCoeff_pos d d p.1
  have hr : ∀ p : Fin d, 0 < rLim p ∧ rLim p < 1 :=
    fun p ↦ binaryLimRatio_mem_Ioo hlam0 hlam1 p.2.le p.2
  have hα : ∃ p : Fin d, 0 < α p := ⟨p₀, by
    dsimp only [α, p₀]; exact_mod_cast (by omega : 0 < 2 * d - (d - 1))⟩
  have hq_asymp := binaryExactCardQSeq_asymp d
  have hr_asymp : ∀ p : Fin d,
      (fun n : ℕ ↦ binaryCardRSeq d s p n - rLim p) =o[atTop]
        (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    fun p ↦ isLittleO_qNormBinary_sub_binaryLimRatio hlam0 hlam1 hs p.2
  obtain ⟨hq_pos, hr_range⟩ := eventually_pos_and_range hc hr hq_asymp hr_asymp
  have hmain := tendsto_thresholdReal_sub_logb2 hc hr hα hq_pos hr_range hq_asymp hr_asymp
  have hJ : maximizerSet α rLim = {p₀} := maximizerSet_binaryExact_subsetsOfCard
  have hsup := sup'_div_neg_logb2_eq_of_maximizerSet_singleton hr hJ
  have hc_lim := limitConst_eq_logb2_of_maximizerSet_singleton hc hr hJ
  have hden : - Real.logb 2 (rLim p₀) = binaryDenomG d := by
    dsimp only [rLim, p₀]
    rw [binaryLimRatio_opt_card_pred hd, binaryDenomG_def]
  have hα₀ : α p₀ = (d + 1 : ℝ) := by
    dsimp only [α, p₀]
    have : 2 * d - (d - 1) = d + 1 := by omega
    exact_mod_cast this
  have hc₀_log : Real.logb 2 (cCoeff p₀) = - Real.logb 2 ((d - 1).factorial : ℝ) - 1 := by
    dsimp only [cCoeff, p₀]
    rw [pairProfileAsympCoeff_diag, show d - (d - 1) = 1 by omega, Nat.factorial_one,
      Nat.cast_one, one_pow, mul_one,
      Real.logb_div one_ne_zero (by positivity), Real.logb_one, zero_sub,
      Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]
    ring
  have hG_ne : binaryDenomG d ≠ 0 := (binaryDenomG_pos hd).ne'
  refine hmain.congr fun n ↦ ?_
  rw [hsup, hc_lim, hden, hα₀, hc₀_log, binaryExactCardApprox_def]
  field_simp [hG_ne]
  ring

/-- Non-asymptotic identity equating `exactThresholdN` for `binaryTestFun` on `subsetsOfCard n d`
(`d ≤ n`, `s n ≤ n`) with `thresholdNat (binaryExactCardQSeq d) (binaryCardRSeq d s) n`. -/
theorem exactThresholdN_binary_subsetsOfCard_eq_thresholdNat {n d : ℕ} (hd : d ≤ n)
    {s : ℕ → ℕ} (hs : s n ≤ n) :
    @exactThresholdN _ _ _ _ (binaryFinsetLinearOrder n) binaryTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) =
      thresholdNat (binaryExactCardQSeq d) (binaryCardRSeq d s) n := by
  rw [@exactThresholdN_def _ _ _ _ (binaryFinsetLinearOrder n), thresholdNat_def]
  congr 1; ext N
  simp only [Set.mem_ofPred_eq]
  rw [finset_filter_congr_dec (subsetsOfCard n d).sym2 (fun z ↦ ¬ z.IsDiag) _ inferInstance]
  refine and_congr_right fun _ ↦ ?_
  rw [sym2_sum_collisionProb_binaryTestFun_subsetsOfCard_explicit hd hs N, thresholdSum_def]
  simp only [binaryExactCardQSeq_def, binaryCardRSeq_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun p ↦ (pairProfileCount n d d p : ℝ) * (qNormBinary n (s n) d d p) ^ (N : ℝ))]
  have hsum_eq : (∑ p ∈ Finset.range d,
        (pairProfileCount n d d p : ℝ) *
          (1 - 2 * ((intChoose ((n : ℤ) - d) (s n) : ℝ) -
            (intChoose ((n : ℤ) - 2 * d + p) (s n) : ℝ)) / (n.choose (s n) : ℝ)) ^ N) =
      ∑ p ∈ Finset.range d,
        (pairProfileCount n d d p : ℝ) * (qNormBinary n (s n) d d p) ^ (N : ℝ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpd : p < d := Finset.mem_range.mp hp
    rw [Real.rpow_natCast, qNormBinary_of_ne (by omega)]
    congr 2
    have harg : (n : ℤ) - d - d + p = (n : ℤ) - 2 * d + p := by ring
    rw [harg]; ring
  rw [hsum_eq]

/-- Direct bridge from `exactThresholdN` on $\mathcal{P}_n^d$ to $\lfloor M_0(n) \rfloor + 1$
eventually as $n \to \infty$ (Section 5.3 `\eqref{eq:Nas01}`). -/
theorem eventually_exactThresholdN_binary_subsetsOfCard {d : ℕ} (hd : 1 ≤ d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / (d + 1 : ℝ)) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop,
      @exactThresholdN _ _ _ _ (binaryFinsetLinearOrder n) binaryTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n (s n))) =
        Nat.floor (thresholdReal (binaryExactCardQSeq d) (binaryCardRSeq d s) n) + 1 := by
  have : NeZero d := ⟨by omega⟩
  have hlam0 : 0 < 1 / (d + 1 : ℝ) := by positivity
  have hlam1 : 1 / (d + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hc : ∀ p : Fin d, 0 < pairProfileAsympCoeff d d p.1 :=
    fun p ↦ pairProfileAsympCoeff_pos d d p.1
  have hr : ∀ p : Fin d, 0 < binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1 ∧
      binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1 < 1 :=
    fun p ↦ binaryLimRatio_mem_Ioo hlam0 hlam1 p.2.le p.2
  have hq_asymp := binaryExactCardQSeq_asymp d
  have hr_asymp : ∀ p : Fin d,
      (fun n : ℕ ↦ binaryCardRSeq d s p n - binaryLimRatio (1 / (d + 1 : ℝ)) d d p.1) =o[atTop]
        (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    fun p ↦ isLittleO_qNormBinary_sub_binaryLimRatio hlam0 hlam1 hs p.2
  obtain ⟨hq_pos, hr_range⟩ := eventually_pos_and_range hc hr hq_asymp hr_asymp
  have hev_fl := eventually_thresholdNat_eq_floor_add_one hc hr
    ⟨⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, by exact_mod_cast (by omega : 0 < 2 * d - (d - 1))⟩
    hq_pos hr_range hq_asymp hr_asymp
  filter_upwards [hev_fl, eventually_design_bounds d hlam0 hlam1 hs] with n hfl ⟨h2d, _, hsn_le⟩
  rw [exactThresholdN_binary_subsetsOfCard_eq_thresholdNat (by omega) (by omega), hfl]

/-! ### Section 5.3 Part 2: Binary exact recovery on $\mathcal{P}_n^{\le d}$ (`\eqref{eq:Nas05}`) -/

/-- Off-diagonal intersection-profile index $(l, m, p)$ with $p \le m \le l \le d$ and $p < l$
for target pairs in $\mathcal{P}_n^{\le d}$. -/
abbrev BinaryLeProfile (d : ℕ) : Type :=
  {t : Fin (d + 1) × Fin (d + 1) × Fin (d + 1) //
    t.2.2.1 ≤ t.2.1.1 ∧ t.2.1.1 ≤ t.1.1 ∧ t.2.2.1 < t.1.1}

/-- First target-size coordinate $l$ of `t : BinaryLeProfile d`. -/
abbrev binaryProfileL {d : ℕ} (t : BinaryLeProfile d) : ℕ := t.1.1.1

/-- Second target-size coordinate $m$ of `t : BinaryLeProfile d`. -/
abbrev binaryProfileM {d : ℕ} (t : BinaryLeProfile d) : ℕ := t.1.2.1.1

/-- Intersection-size coordinate $p$ of `t : BinaryLeProfile d`. -/
abbrev binaryProfileP {d : ℕ} (t : BinaryLeProfile d) : ℕ := t.1.2.2.1

/-- Constructor for `BinaryLeProfile d` from natural-number profile coordinates $(l, m, p)$. -/
def mkBinaryLeProfile {d : ℕ} (l m p : ℕ) (hld : l ≤ d) (hpm : p ≤ m) (hml : m ≤ l)
    (hpl : p < l) : BinaryLeProfile d :=
  ⟨(⟨l, Nat.lt_succ_of_le hld⟩, ⟨m, Nat.lt_succ_of_le (hml.trans hld)⟩,
    ⟨p, Nat.lt_succ_of_le ((hpm.trans hml).trans hld)⟩), ⟨hpm, hml, hpl⟩⟩

@[simp, grind =]
lemma binaryProfileL_mk {d : ℕ} (l m p : ℕ) (hld : l ≤ d) (hpm : p ≤ m) (hml : m ≤ l)
    (hpl : p < l) :
    binaryProfileL (mkBinaryLeProfile l m p hld hpm hml hpl) = l := by rfl

@[simp, grind =]
lemma binaryProfileM_mk {d : ℕ} (l m p : ℕ) (hld : l ≤ d) (hpm : p ≤ m) (hml : m ≤ l)
    (hpl : p < l) :
    binaryProfileM (mkBinaryLeProfile l m p hld hpm hml hpl) = m := by rfl

@[simp, grind =]
lemma binaryProfileP_mk {d : ℕ} (l m p : ℕ) (hld : l ≤ d) (hpm : p ≤ m) (hml : m ≤ l)
    (hpl : p < l) :
    binaryProfileP (mkBinaryLeProfile l m p hld hpm hml hpl) = p := by rfl

private lemma binaryProfile_bounds {d : ℕ} (t : BinaryLeProfile d) :
    binaryProfileP t ≤ binaryProfileM t ∧
      binaryProfileM t ≤ binaryProfileL t ∧
      binaryProfileL t ≤ d ∧
      binaryProfileP t < binaryProfileL t :=
  ⟨t.2.1, t.2.2.1, Nat.lt_succ_iff.mp t.1.1.2, t.2.2.2⟩

private lemma binaryLeProfile_ext {d : ℕ} {x y : BinaryLeProfile d}
    (hl : binaryProfileL x = binaryProfileL y)
    (hm : binaryProfileM x = binaryProfileM y)
    (hp : binaryProfileP x = binaryProfileP y) : x = y :=
  Subtype.ext (Prod.ext (Fin.ext hl) (Prod.ext (Fin.ext hm) (Fin.ext hp)))

private lemma triple_sum_eq_sum_binaryLeProfile (d : ℕ) (g : ℕ → ℕ → ℕ → ℝ)
    (hdiag : ∀ l, g l l l = 0) :
    (∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (l + 1), ∑ p ∈ Finset.range (m + 1),
        g l m p) =
      ∑ t : BinaryLeProfile d, g (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) := by
  let S₁ := (Finset.range (d + 1)).sigma fun l ↦
    (Finset.range (l + 1)).sigma fun m ↦ Finset.range (m + 1)
  have hflat : (∑ l ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (l + 1),
      ∑ p ∈ Finset.range (m + 1), g l m p) =
      ∑ x ∈ S₁, g x.1 x.2.1 x.2.2 := by
    dsimp only [S₁]
    have hinner : ∀ l, (∑ m ∈ Finset.range (l + 1), ∑ p ∈ Finset.range (m + 1), g l m p) =
        ∑ y ∈ (Finset.range (l + 1)).sigma (fun m ↦ Finset.range (m + 1)), g l y.1 y.2 :=
      fun l ↦ Finset.sum_sigma' _ _ _
    simp_rw [hinner]
    exact Finset.sum_sigma' _ _ _
  rw [hflat, ← Finset.sum_filter_add_sum_filter_not S₁ (fun x ↦ x.2.2 < x.1)]
  have hzero : (∑ x ∈ S₁.filter (fun x ↦ ¬ x.2.2 < x.1), g x.1 x.2.1 x.2.2) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
    have hm_eq : x.2.1 = x.1 := by omega
    have hp_eq : x.2.2 = x.1 := by omega
    rw [hm_eq, hp_eq, hdiag]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun x hx ↦ mkBinaryLeProfile (d := d) x.1 x.2.1 x.2.2
      (by simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx; omega)
      (by simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx; omega)
      (by simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx; omega)
      (Finset.mem_filter.mp hx).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ hEq ↦ by
      have hl : x₁.1 = x₂.1 := congrArg binaryProfileL hEq
      have hm : x₁.2.1 = x₂.2.1 := congrArg binaryProfileM hEq
      have hp : x₁.2.2 = x₂.2.2 := congrArg binaryProfileP hEq
      exact Sigma.ext hl (heq_of_eq (Sigma.ext hm (heq_of_eq hp))))
    (fun t _ ↦ by
      obtain ⟨hpm, hml, hld, hpl⟩ := binaryProfile_bounds t
      refine ⟨⟨binaryProfileL t, ⟨binaryProfileM t, binaryProfileP t⟩⟩, ?_,
        binaryLeProfile_ext rfl rfl rfl⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
      omega)
    (fun _ _ ↦ rfl)

/-- Binary exact-recovery denominator
$H(d) = -\log_2\bigl(1 - (d - 1)^{d - 1} / d^d\bigr)$ on $\mathcal{P}_n^{\le d}$
(`\eqref{eq:Nas05}`, line 2602). -/
noncomputable def binaryDenomH (d : ℕ) : ℝ :=
  - Real.logb 2 (1 - ((d - 1 : ℕ) : ℝ) ^ (d - 1) / ((d : ℝ) ^ d))

/-- Unfolding lemma for `binaryDenomH`. -/
lemma binaryDenomH_def (d : ℕ) :
    binaryDenomH d = - Real.logb 2 (1 - ((d - 1 : ℕ) : ℝ) ^ (d - 1) / ((d : ℝ) ^ d)) := by rfl

private lemma binaryLimRatio_opt_le_pred {d : ℕ} (hd : 2 ≤ d) :
    binaryLimRatio (1 / (d : ℝ)) d (d - 1) (d - 1) =
      1 - ((d - 1 : ℕ) : ℝ) ^ (d - 1) / ((d : ℝ) ^ d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hcast : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hsub : 1 - 1 / (d : ℝ) = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
    rw [← hcast]
    field_simp [hd_pos.ne']
  rw [binaryLimRatio_def, hsub, show d + (d - 1) - (d - 1) = d by omega, div_pow, div_pow]
  have hd_pow : (d : ℝ) ^ d = (d : ℝ) ^ (d - 1) * (d : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hq_pow : ((d - 1 : ℕ) : ℝ) ^ d = ((d - 1 : ℕ) : ℝ) ^ (d - 1) * ((d - 1 : ℕ) : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [hd_pow, hq_pow]
  have hpow_ne : (d : ℝ) ^ (d - 1) ≠ 0 := by positivity
  field_simp [hd_pos.ne', hpow_ne]
  rw [← hcast]
  ring

/-- Strict positivity of `binaryDenomH d` for $d \ge 2$. -/
theorem binaryDenomH_pos {d : ℕ} (hd : 2 ≤ d) : 0 < binaryDenomH d := by
  have hlam0 : 0 < 1 / (d : ℝ) := by positivity
  have hlam1 : 1 / (d : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : 1 < d)
  obtain ⟨hr0, hr1⟩ := binaryLimRatio_mem_Ioo hlam0 hlam1 (l := d) (m := d - 1) (p := d - 1)
    le_rfl (by omega)
  rw [binaryLimRatio_opt_le_pred hd] at hr0 hr1
  rw [binaryDenomH_def, Real.logb, neg_div']
  exact div_pos (neg_pos.mpr (Real.log_neg hr0 hr1)) (Real.log_pos (by norm_num))

/-- Profile collision-probability sequence $r_{(l,m,p),n} = q_{\mathcal{P}_n^{s(n)}, n, l, m, p}$
on `BinaryLeProfile d`. -/
noncomputable def binaryLeRSeq (d : ℕ) (s : ℕ → ℕ) (t : BinaryLeProfile d) (n : ℕ) : ℝ :=
  qNormBinary n (s n) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)

/-- Unfolding lemma for `binaryLeRSeq`. -/
lemma binaryLeRSeq_def (d : ℕ) (s : ℕ → ℕ) (t : BinaryLeProfile d) (n : ℕ) :
    binaryLeRSeq d s t n =
      qNormBinary n (s n) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) := by rfl

/-- Unordered pair-count sequence $q_{(l,m,p),n} = Q(n, l, m, p)$ on `BinaryLeProfile d` for exact
recovery on $\mathcal{P}_n^{\le d}$. -/
noncomputable def binaryExactLeQSeq (d : ℕ) (t : BinaryLeProfile d) (n : ℕ) : ℝ :=
  (pairProfileCount n (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) : ℝ)

/-- Unfolding lemma for `binaryExactLeQSeq`. -/
lemma binaryExactLeQSeq_def (d : ℕ) (t : BinaryLeProfile d) (n : ℕ) :
    binaryExactLeQSeq d t n =
      (pairProfileCount n (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) : ℝ) := by rfl

/-- Closed-form asymptotic approximation
$\bigl(d \log_2 n - \log_2((d - 1)!)\bigr) / H(d)$ of `\eqref{eq:Nas05}`. -/
noncomputable def binaryExactLeApprox (n d : ℕ) : ℝ :=
  ((d : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d - 1).factorial : ℝ)) / binaryDenomH d

/-- Unfolding lemma for `binaryExactLeApprox`. -/
lemma binaryExactLeApprox_def (n d : ℕ) :
    binaryExactLeApprox n d =
      ((d : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d - 1).factorial : ℝ)) /
        binaryDenomH d := by rfl

/-- Strict maximization of $(1 - \lambda)^{d - 1} \lambda$ at $\lambda = 1 / d$, yielding a
strictly larger limiting collision probability at $(l, m, p) = (d, d - 1, d - 1)$ for every
$\lambda \in (0, 1) \setminus \{1 / d\}$ ($d \ge 2$, Section 5.3 line 2595). -/
theorem binaryLimRatio_exact_subsetsLeCard_gt_of_ne {d : ℕ} (hd : 2 ≤ d) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ 1 / (d : ℝ)) :
    (1 - lam) ^ (d - 1) * lam < ((d - 1 : ℕ) : ℝ) ^ (d - 1) / ((d : ℝ) ^ d) ∧
      binaryLimRatio (1 / (d : ℝ)) d (d - 1) (d - 1) < binaryLimRatio lam d (d - 1) (d - 1) := by
  have hd_succ : (((d - 1 : ℕ) : ℝ) + 1) = (d : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hne' : lam ≠ 1 / (((d - 1 : ℕ) : ℝ) + 1) := by rwa [hd_succ]
  have hlt := one_sub_pow_mul_lt_opt (m := d - 1) (by omega) hlam0 hlam1 hne'
  rw [hd_succ, show (d - 1) + 1 = d by omega] at hlt
  refine ⟨hlt, ?_⟩
  rw [binaryLimRatio_opt_le_pred hd, binaryLimRatio_def,
    show d + (d - 1) - (d - 1) = d by omega]
  have hpow : (1 - lam) ^ d = (1 - lam) ^ (d - 1) * (1 - lam) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
  have hexp : (1 - lam) ^ (d - 1) * (1 - lam) =
      (1 - lam) ^ (d - 1) - (1 - lam) ^ (d - 1) * lam := by ring
  rw [hpow]
  linarith

/-- For $d \ge 3$ ($d > 2$) and $\lambda = 1 / d$, the maximizing index set $\mathcal{J}$ on
`BinaryLeProfile d` for exact recovery on $\mathcal{P}_n^{\le d}$ is the singleton
$\{(d, d - 1, d - 1)\}$ (Section 5.3, line 2595). -/
theorem maximizerSet_binaryExact_subsetsLeCard {d : ℕ} (hd : 3 ≤ d) :
    let j₀ : BinaryLeProfile d := mkBinaryLeProfile d (d - 1) (d - 1) le_rfl le_rfl
      (by omega) (by omega)
    have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
    maximizerSet
      (fun t : BinaryLeProfile d ↦
        ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ))
      (fun t : BinaryLeProfile d ↦
        binaryLimRatio (1 / (d : ℝ)) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) =
      {j₀} := by
  intro j₀
  dsimp only
  have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
  let α : BinaryLeProfile d → ℝ :=
    fun t ↦ ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ)
  let rLim : BinaryLeProfile d → ℝ :=
    fun t ↦ binaryLimRatio (1 / (d : ℝ)) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlam0 : 0 < 1 / (d : ℝ) := by positivity
  have hlam1 : 1 / (d : ℝ) < 1 := by
    rw [div_lt_one hd_pos]; exact_mod_cast (by omega : 1 < d)
  let q : ℝ := ((d - 1 : ℕ) : ℝ) / (d : ℝ)
  have hq_eq : 1 - 1 / (d : ℝ) = q := by
    dsimp only [q]; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; field_simp [hd_pos.ne']
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hd_pos
  have hq1 : q < 1 := by
    dsimp only [q]; rw [div_lt_one hd_pos]; exact_mod_cast (by omega : d - 1 < d)
  let t₀ : ℝ := q ^ (d - 1) * (1 - q)
  have hr₀ : rLim j₀ = 1 - t₀ := by
    dsimp only [rLim, j₀, t₀]
    rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk, binaryLimRatio_def, hq_eq,
      show d + (d - 1) - (d - 1) = d by omega]
    have hqd : q ^ d = q ^ (d - 1) * q := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
    rw [hqd]; ring
  have ht₀_pos : 0 < t₀ := mul_pos (pow_pos hq0 (d - 1)) (by linarith)
  have ht₀_lt1 : t₀ < 1 := by
    have hr₀_pos := binaryLimRatio_pos hlam0 hlam1 (l := d) (m := d - 1) (p := d - 1) le_rfl
    change 0 < rLim j₀ at hr₀_pos
    linarith
  have hα₀ : α j₀ = (d : ℝ) := by
    dsimp only [α, j₀]
    rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk]
    exact_mod_cast (by omega : d + (d - 1) - (d - 1) = d)
  refine maximizerSet_eq_singleton_of_strict fun x hx_ne ↦ ?_
  let l := binaryProfileL x
  let m := binaryProfileM x
  let p := binaryProfileP x
  obtain ⟨hpm, hml, hld, hpl⟩ := binaryProfile_bounds x
  have hmd : m ≤ d := le_trans hml hld
  let k : ℕ := l + m - p
  let tx : ℝ := q ^ l + q ^ m - 2 * q ^ k
  have hrx : rLim x = 1 - tx := by
    dsimp only [rLim, tx, l, m, p, k]
    rw [binaryLimRatio_def, hq_eq]; ring
  have hrx_pos : 0 < rLim x := binaryLimRatio_pos hlam0 hlam1 hpm
  have hrx_lt1 : rLim x < 1 := binaryLimRatio_lt_one hlam0 hlam1 hpm hpl
  have htx_pos : 0 < tx := by linarith
  have htx_lt1 : tx < 1 := by linarith
  have hαx : α x = (k : ℝ) := rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k by dsimp only [k]; omega)
  have ht₀_lt_tx : t₀ < tx := by
    rcases eq_or_lt_of_le hpm with hp_eq | hpm_lt
    · have hkl : k = l := by dsimp only [k]; omega
      have hm_lt_d1 : m < d - 1 := by
        by_contra! hm_ge
        have hmeq : m = d - 1 := by omega
        have hleq : l = d := by omega
        exact hx_ne (binaryLeProfile_ext hleq hmeq (hp_eq.trans hmeq))
      have htx_eq : tx = q ^ m * (1 - q ^ (l - m)) := by
        dsimp only [tx]
        rw [hkl, show q ^ l = q ^ m * q ^ (l - m) by rw [← pow_add, Nat.add_sub_of_le hml]]
        ring
      have hqm_gt : q ^ (d - 1) < q ^ m := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hm_lt_d1
      have hqlm_le : q ^ (l - m) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      rw [pow_one] at hqlm_le
      rw [htx_eq]
      dsimp only [t₀]
      calc
        q ^ (d - 1) * (1 - q) < q ^ m * (1 - q) :=
          mul_lt_mul_of_pos_right hqm_gt (by linarith)
        _ ≤ q ^ m * (1 - q ^ (l - m)) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq0.le m)
    · have htx_split : tx = q ^ l * (1 - q ^ (k - l)) + q ^ m * (1 - q ^ (k - m)) := by
        dsimp only [tx]
        have h1 : q ^ k = q ^ l * q ^ (k - l) := by
          rw [← pow_add, show l + (k - l) = k by dsimp only [k]; omega]
        have h2 : q ^ k = q ^ m * q ^ (k - m) := by
          rw [← pow_add, show m + (k - m) = k by dsimp only [k]; omega]
        linear_combination -h1 - h2
      have hql_ge : q ^ d ≤ q ^ l := pow_le_pow_of_le_one hq0.le hq1.le hld
      have hqm_ge : q ^ d ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le hmd
      have h1kl : 1 - q ≤ 1 - q ^ (k - l) := by
        have := pow_le_pow_of_le_one hq0.le hq1.le (show 1 ≤ k - l by dsimp only [k]; omega)
        rw [pow_one] at this; linarith
      have h1km : 1 - q ≤ 1 - q ^ (k - m) := by
        have := pow_le_pow_of_le_one hq0.le hq1.le (show 1 ≤ k - m by dsimp only [k]; omega)
        rw [pow_one] at this; linarith
      have htx_ge : 2 * q ^ d * (1 - q) ≤ tx := by
        rw [htx_split]
        have ha := mul_le_mul hql_ge h1kl (by linarith) (pow_nonneg hq0.le l)
        have hb := mul_le_mul hqm_ge h1km (by linarith) (pow_nonneg hq0.le m)
        linarith
      have ht₀_lt2 : t₀ < 2 * q ^ d * (1 - q) := by
        dsimp only [t₀]
        have hqd : q ^ d = q ^ (d - 1) * q := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
        rw [hqd]
        have h2q : 1 < 2 * q := by
          dsimp only [q]
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
            show 2 * (((d : ℝ) - 1) / (d : ℝ)) = (2 * (d : ℝ) - 2) / (d : ℝ) by ring,
            one_lt_div hd_pos]
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        nlinarith [ht₀_pos]
      exact lt_of_lt_of_le ht₀_lt2 htx_ge
  change α x / (- Real.log (rLim x)) < α j₀ / (- Real.log (rLim j₀))
  by_cases hkd : k ≤ d
  · rw [hαx, hα₀, hrx, hr₀]
    have hkd_real : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
    have hlog0_pos : 0 < - Real.log (1 - t₀) :=
      neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    have hlogx_pos : 0 < - Real.log (1 - tx) :=
      neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    have hlog_lt : - Real.log (1 - t₀) < - Real.log (1 - tx) :=
      neg_lt_neg (Real.log_lt_log (by linarith) (by linarith))
    calc
      (k : ℝ) / (- Real.log (1 - tx)) ≤ (d : ℝ) / (- Real.log (1 - tx)) :=
        div_le_div_of_nonneg_right hkd_real hlogx_pos.le
      _ < (d : ℝ) / (- Real.log (1 - t₀)) :=
        div_lt_div_of_pos_left hd_pos hlog0_pos hlog_lt
  · let r : ℕ := k - d
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hrd : r ≤ d := by dsimp only [r, k]; omega
    have htx_ge_geom : 2 * q ^ d * (1 - q) * (∑ j ∈ Finset.range r, q ^ j) ≤ tx := by
      have htx_split : tx = q ^ l * (1 - q ^ (k - l)) + q ^ m * (1 - q ^ (k - m)) := by
        dsimp only [tx]
        have h1 : q ^ k = q ^ l * q ^ (k - l) := by
          rw [← pow_add, show l + (k - l) = k by dsimp only [k]; omega]
        have h2 : q ^ k = q ^ m * q ^ (k - m) := by
          rw [← pow_add, show m + (k - m) = k by dsimp only [k]; omega]
        linear_combination -h1 - h2
      have hql_ge : q ^ d ≤ q ^ l := pow_le_pow_of_le_one hq0.le hq1.le hld
      have hqm_ge : q ^ d ≤ q ^ m := pow_le_pow_of_le_one hq0.le hq1.le hmd
      have h1r : 1 - q ^ r ≤ 1 - q ^ (k - l) := by
        linarith [pow_le_pow_of_le_one hq0.le hq1.le (show r ≤ k - l by dsimp only [r]; omega)]
      have h2r : 1 - q ^ r ≤ 1 - q ^ (k - m) := by
        linarith [pow_le_pow_of_le_one hq0.le hq1.le (show r ≤ k - m by dsimp only [r]; omega)]
      have h1qr_nn : 0 ≤ 1 - q ^ r := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
      have ha := mul_le_mul hql_ge h1r h1qr_nn (pow_nonneg hq0.le l)
      have hb := mul_le_mul hqm_ge h2r h1qr_nn (pow_nonneg hq0.le m)
      have hg := geom_sum_one_sub (q := q) r
      have hmul_hg : 2 * q ^ d * (1 - q) * (∑ j ∈ Finset.range r, q ^ j) =
          2 * q ^ d * (1 - q ^ r) := by linear_combination 2 * q ^ d * hg
      rw [htx_split]
      linarith [ha, hb, hmul_hg]
    have hrat_le : (k : ℝ) / tx ≤ (d : ℝ) / t₀ := by
      rw [div_le_div_iff₀ htx_pos ht₀_pos]
      have hbern : ∀ j ∈ Finset.range r,
          (d : ℝ) - (j : ℝ) ≤ (d : ℝ) * q ^ j := fun j _ ↦ by
        have hb := one_sub_mul_le_pow (x := 1 / (d : ℝ)) hlam1.le j
        rw [hq_eq] at hb
        have hm := mul_le_mul_of_nonneg_left hb hd_pos.le
        have hlin : (d : ℝ) * (1 - (j : ℝ) * (1 / (d : ℝ))) = (d : ℝ) - (j : ℝ) := by
          field_simp [hd_pos.ne']
        rwa [hlin] at hm
      have hsum_b := Finset.sum_le_sum hbern
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hsum_b
      have h2sum := two_mul_sum_range_cast r
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hr_le_d : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrd
      let P_val : ℝ := ((d : ℝ) - 1) * (2 * (d : ℝ) * (r : ℝ) - (r : ℝ) * ((r : ℝ) - 1)) -
          (d : ℝ) * ((d : ℝ) + (r : ℝ))
      have hP_id : ((d : ℝ) - 1) * P_val =
          ((d : ℝ) - (r : ℝ)) * ((d : ℝ) * ((d : ℝ) - 3)) +
            ((r : ℝ) - 1) * ((d : ℝ) * (((d : ℝ) - 3) * (d : ℝ) + ((d : ℝ) - 1))) +
            ((d : ℝ) - 1) ^ 2 * ((r : ℝ) - 1) * ((d : ℝ) - (r : ℝ)) := by
        dsimp only [P_val]; ring
      have hP_nn : 0 ≤ P_val := by
        have hrhs_nn : 0 ≤ ((d : ℝ) - 1) * P_val := by
          rw [hP_id]
          have h1 : 0 ≤ ((d : ℝ) - (r : ℝ)) * ((d : ℝ) * ((d : ℝ) - 3)) :=
            mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
          have h2 : 0 ≤ ((r : ℝ) - 1) *
              ((d : ℝ) * (((d : ℝ) - 3) * (d : ℝ) + ((d : ℝ) - 1))) :=
            mul_nonneg (by linarith) (mul_nonneg (by linarith)
              (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)))
          have h3 : 0 ≤ ((d : ℝ) - 1) ^ 2 * ((r : ℝ) - 1) * ((d : ℝ) - (r : ℝ)) :=
            mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
          linarith
        exact nonneg_of_mul_nonneg_right hrhs_nn (by linarith)
      have hk_cast : (k : ℝ) = (d : ℝ) + (r : ℝ) := by
        exact_mod_cast (show k = d + r by dsimp only [r]; omega)
      have hdq : (d : ℝ) * q = (d : ℝ) - 1 := by
        dsimp only [q]
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        field_simp [hd_pos.ne']
      have hqd_eq : (d : ℝ) * (2 * q ^ d * (1 - q) * (∑ j ∈ Finset.range r, q ^ j)) =
          t₀ * (((d : ℝ) - 1) * (2 * (∑ j ∈ Finset.range r, q ^ j))) := by
        dsimp only [t₀]
        have hpow : q ^ d = q ^ (d - 1) * q := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ]
        rw [hpow, ← hdq]; ring
      have hsum_ge_k : (d : ℝ) + (r : ℝ) ≤
          ((d : ℝ) - 1) * (2 * (∑ j ∈ Finset.range r, q ^ j)) := by
        have h2b : 2 * (d : ℝ) * (r : ℝ) - (r : ℝ) * ((r : ℝ) - 1) ≤
            (d : ℝ) * (2 * (∑ j ∈ Finset.range r, q ^ j)) := by linarith
        have hmul_d1 := mul_le_mul_of_nonneg_left h2b (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1)
        dsimp only [P_val] at hP_nn
        exact le_of_mul_le_mul_left (by linarith) hd_pos
      calc
        (k : ℝ) * t₀ = t₀ * ((d : ℝ) + (r : ℝ)) := by rw [hk_cast, mul_comm]
        _ ≤ t₀ * (((d : ℝ) - 1) * (2 * (∑ j ∈ Finset.range r, q ^ j))) :=
          mul_le_mul_of_nonneg_left hsum_ge_k ht₀_pos.le
        _ = (d : ℝ) * (2 * q ^ d * (1 - q) * (∑ j ∈ Finset.range r, q ^ j)) := hqd_eq.symm
        _ ≤ (d : ℝ) * tx := mul_le_mul_of_nonneg_left htx_ge_geom hd_pos.le
    have hlog_anti := div_neg_log_one_sub_strictAnti ht₀_pos ht₀_lt_tx htx_lt1
    rw [hαx, hα₀, hrx, hr₀]
    have hc1 : (k : ℝ) / (- Real.log (1 - tx)) =
        ((k : ℝ) / tx) * (tx / (- Real.log (1 - tx))) := by field_simp [htx_pos.ne']
    have hc2 : (d : ℝ) / (- Real.log (1 - t₀)) =
        ((d : ℝ) / t₀) * (t₀ / (- Real.log (1 - t₀))) := by field_simp [ht₀_pos.ne']
    rw [hc1, hc2]
    have hpos1 : 0 < (k : ℝ) / tx := div_pos hk_pos htx_pos
    have hpos2 : 0 < t₀ / (- Real.log (1 - t₀)) :=
      div_pos ht₀_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
    calc
      ((k : ℝ) / tx) * (tx / (- Real.log (1 - tx)))
          < ((k : ℝ) / tx) * (t₀ / (- Real.log (1 - t₀))) :=
            mul_lt_mul_of_pos_left hlog_anti hpos1
      _ ≤ ((d : ℝ) / t₀) * (t₀ / (- Real.log (1 - t₀))) :=
            mul_le_mul_of_nonneg_right hrat_le hpos2.le

/-- Strict optimality of $\lambda = 1 / d$ for `leadingExpC` on `BinaryLeProfile d` ($d \ge 3$,
Section 5.3 line 2595). -/
theorem leadingExpC_binaryExact_subsetsLeCard_lt_of_ne {d : ℕ} (hd : 3 ≤ d) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ 1 / (d : ℝ)) :
    let j₀ : BinaryLeProfile d := mkBinaryLeProfile d (d - 1) (d - 1) le_rfl le_rfl
      (by omega) (by omega)
    have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
    leadingExpC
        (fun t : BinaryLeProfile d ↦
          ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ))
        (fun t : BinaryLeProfile d ↦
          binaryLimRatio (1 / (d : ℝ)) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) <
      leadingExpC
        (fun t : BinaryLeProfile d ↦
          ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ))
        (fun t : BinaryLeProfile d ↦
          binaryLimRatio lam (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) := by
  intro j₀
  dsimp only
  have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
  have hJ := maximizerSet_binaryExact_subsetsLeCard hd
  dsimp only at hJ
  rw [leadingExpC_eq_of_maximizerSet_singleton hJ]
  have hlt_r := (binaryLimRatio_exact_subsetsLeCard_gt_of_ne (by omega) hlam0 hlam1 hne).2
  have hr₀_pos : 0 < binaryLimRatio (1 / (d : ℝ)) d (d - 1) (d - 1) :=
    binaryLimRatio_pos (by positivity) (by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < d)) le_rfl
  have hr_lt1 : binaryLimRatio lam d (d - 1) (d - 1) < 1 :=
    binaryLimRatio_lt_one hlam0 hlam1 le_rfl (by omega)
  have hr_pos : 0 < binaryLimRatio lam d (d - 1) (d - 1) := lt_trans hr₀_pos hlt_r
  have hlog_lt : - Real.log (binaryLimRatio lam d (d - 1) (d - 1)) <
      - Real.log (binaryLimRatio (1 / (d : ℝ)) d (d - 1) (d - 1)) :=
    neg_lt_neg (Real.log_lt_log hr₀_pos hlt_r)
  have hlog_pos : 0 < - Real.log (binaryLimRatio lam d (d - 1) (d - 1)) :=
    neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
  have hjL : binaryProfileL j₀ = d := by dsimp only [j₀]; simp
  have hjM : binaryProfileM j₀ = d - 1 := by dsimp only [j₀]; simp
  have hjP : binaryProfileP j₀ = d - 1 := by dsimp only [j₀]; simp
  have hdiv_lt : ((binaryProfileL j₀ + binaryProfileM j₀ - binaryProfileP j₀ : ℕ) : ℝ) /
        (- Real.log (binaryLimRatio (1 / (d : ℝ))
          (binaryProfileL j₀) (binaryProfileM j₀) (binaryProfileP j₀))) <
      ((binaryProfileL j₀ + binaryProfileM j₀ - binaryProfileP j₀ : ℕ) : ℝ) /
        (- Real.log (binaryLimRatio lam
          (binaryProfileL j₀) (binaryProfileM j₀) (binaryProfileP j₀))) := by
    rw [hjL, hjM, hjP]
    exact div_lt_div_of_pos_left (by exact_mod_cast (by omega : 0 < d + (d - 1) - (d - 1)))
      hlog_pos hlog_lt
  rw [leadingExpC_def]
  exact lt_of_lt_of_le hdiv_lt
    (Finset.le_sup' (fun t : BinaryLeProfile d ↦
      ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ) /
        (- Real.log (binaryLimRatio lam (binaryProfileL t) (binaryProfileM t) (binaryProfileP t))))
      (Finset.mem_univ j₀))

private lemma binaryExactLeQSeq_asymp (d : ℕ) (t : BinaryLeProfile d) :
    Tendsto (fun n : ℕ ↦ binaryExactLeQSeq d t n /
        (pairProfileAsympCoeff (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) *
          (n : ℝ) ^ (((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ))))
      atTop (nhds 1) := by
  obtain ⟨hpm, hml, _, hpl⟩ := binaryProfile_bounds t
  refine (pairProfileCount_div_tendsto_one hpm hml hpl).congr fun n ↦ ?_
  rw [binaryExactLeQSeq_def, Real.rpow_natCast]

/-- Asymptotic expansion `\eqref{eq:Nas05}` for exact recovery in the binary model on
$\mathcal{P}_n^{\le d}$ ($d \ge 3$) with $s(n) = \frac{1}{d} n + O(1)$:
$M_0(n) = \bigl(d \log_2 n - \log_2((d - 1)!)\bigr) / H(d) + o(1)$. -/
theorem tendsto_thresholdReal_binaryExact_subsetsLeCard {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / (d : ℝ)) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦
        thresholdReal (binaryExactLeQSeq d) (binaryLeRSeq d s) n -
          binaryExactLeApprox n d)
      atTop (nhds 0) := by
  let j₀ : BinaryLeProfile d := mkBinaryLeProfile d (d - 1) (d - 1) le_rfl le_rfl
    (by omega) (by omega)
  have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
  let cCoeff : BinaryLeProfile d → ℝ :=
    fun t ↦ pairProfileAsympCoeff (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)
  let rLim : BinaryLeProfile d → ℝ :=
    fun t ↦ binaryLimRatio (1 / (d : ℝ)) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)
  let α : BinaryLeProfile d → ℝ :=
    fun t ↦ ((binaryProfileL t + binaryProfileM t - binaryProfileP t : ℕ) : ℝ)
  have hlam0 : 0 < 1 / (d : ℝ) := by positivity
  have hlam1 : 1 / (d : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < d)
  have hc : ∀ t : BinaryLeProfile d, 0 < cCoeff t :=
    fun t ↦ pairProfileAsympCoeff_pos _ _ _
  have hr : ∀ t : BinaryLeProfile d, 0 < rLim t ∧ rLim t < 1 :=
    fun t ↦ binaryLimRatio_mem_Ioo hlam0 hlam1 (binaryProfile_bounds t).1
      (binaryProfile_bounds t).2.2.2
  have hα : ∃ t : BinaryLeProfile d, 0 < α t := ⟨j₀, by
    dsimp only [α, j₀]
    rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk]
    exact_mod_cast (by omega : 0 < d + (d - 1) - (d - 1))⟩
  have hq_asymp := binaryExactLeQSeq_asymp d
  have hr_asymp : ∀ t : BinaryLeProfile d,
      (fun n : ℕ ↦ binaryLeRSeq d s t n - rLim t) =o[atTop]
        (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    fun t ↦ isLittleO_qNormBinary_sub_binaryLimRatio hlam0 hlam1 hs (binaryProfile_bounds t).2.2.2
  obtain ⟨hq_pos, hr_range⟩ := eventually_pos_and_range hc hr hq_asymp hr_asymp
  have hmain := tendsto_thresholdReal_sub_logb2 hc hr hα hq_pos hr_range hq_asymp hr_asymp
  have hJ : maximizerSet α rLim = {j₀} := by
    have h := maximizerSet_binaryExact_subsetsLeCard hd
    dsimp only at h
    exact h
  have hsup := sup'_div_neg_logb2_eq_of_maximizerSet_singleton hr hJ
  have hc_lim := limitConst_eq_logb2_of_maximizerSet_singleton hc hr hJ
  have hden : - Real.logb 2 (rLim j₀) = binaryDenomH d := by
    dsimp only [rLim, j₀]
    rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk,
      binaryLimRatio_opt_le_pred (by omega), binaryDenomH_def]
  have hα₀ : α j₀ = (d : ℝ) := by
    dsimp only [α, j₀]
    rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk]
    exact_mod_cast (by omega : d + (d - 1) - (d - 1) = d)
  have hc₀_log : Real.logb 2 (cCoeff j₀) = - Real.logb 2 ((d - 1).factorial : ℝ) := by
    dsimp only [cCoeff, j₀]
    rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk,
      pairProfileAsympCoeff_of_ne (by omega), Nat.sub_self, show d - (d - 1) = 1 by omega,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, mul_one,
      Real.logb_div one_ne_zero (by positivity), Real.logb_one, zero_sub]
  have hH_ne : binaryDenomH d ≠ 0 := (binaryDenomH_pos (by omega)).ne'
  refine hmain.congr fun n ↦ ?_
  rw [hsup, hc_lim, hden, hα₀, hc₀_log, binaryExactLeApprox_def]
  field_simp [hH_ne]
  ring

/-- Non-asymptotic identity equating `exactThresholdN` for `binaryTestFun` on `subsetsLeCard n d`
(`d ≤ n`, `s n ≤ n`) with `thresholdNat (binaryExactLeQSeq d) (binaryLeRSeq d s) n`. -/
theorem exactThresholdN_binary_subsetsLeCard_eq_thresholdNat {n d : ℕ} (hd : d ≤ n)
    {s : ℕ → ℕ} (hs : s n ≤ n) :
    @exactThresholdN _ _ _ _ (binaryFinsetLinearOrder n) binaryTestFun (subsetsLeCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) =
      thresholdNat (binaryExactLeQSeq d) (binaryLeRSeq d s) n := by
  rw [@exactThresholdN_def _ _ _ _ (binaryFinsetLinearOrder n), thresholdNat_def]
  congr 1; ext N
  simp only [Set.mem_ofPred_eq]
  rw [finset_filter_congr_dec (subsetsLeCard n d).sym2 (fun z ↦ ¬ z.IsDiag) _ inferInstance]
  refine and_congr_right fun hN1 ↦ ?_
  rw [sym2_sum_collisionProb_binaryTestFun_subsetsLeCard hd hs hN1,
    triple_sum_eq_sum_binaryLeProfile d
      (fun l m p ↦ (pairProfileCount n l m p : ℝ) * (qNormBinary n (s n) l m p) ^ N)
      (fun l ↦ by rw [qNormBinary_diag, zero_pow (by omega), mul_zero]),
    thresholdSum_def]
  have hsum_eq : (∑ t : BinaryLeProfile d,
        (pairProfileCount n (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) : ℝ) *
          (qNormBinary n (s n) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t)) ^ N) =
      ∑ t : BinaryLeProfile d, binaryExactLeQSeq d t n * (binaryLeRSeq d s t n) ^ (N : ℝ) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [Real.rpow_natCast, binaryExactLeQSeq_def, binaryLeRSeq_def]
  rw [hsum_eq]

/-- Direct bridge from `exactThresholdN` on $\mathcal{P}_n^{\le d}$ ($d \ge 3$) to
$\lfloor M_0(n) \rfloor + 1$ eventually as $n \to \infty$ (Section 5.3 `\eqref{eq:Nas05}`). -/
theorem eventually_exactThresholdN_binary_subsetsLeCard {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / (d : ℝ)) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop,
      @exactThresholdN _ _ _ _ (binaryFinsetLinearOrder n) binaryTestFun (subsetsLeCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n (s n))) =
        Nat.floor (thresholdReal (binaryExactLeQSeq d) (binaryLeRSeq d s) n) + 1 := by
  let j₀ : BinaryLeProfile d := mkBinaryLeProfile d (d - 1) (d - 1) le_rfl le_rfl
    (by omega) (by omega)
  have : Nonempty (BinaryLeProfile d) := ⟨j₀⟩
  have hlam0 : 0 < 1 / (d : ℝ) := by positivity
  have hlam1 : 1 / (d : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < d)
  have hc : ∀ t : BinaryLeProfile d,
      0 < pairProfileAsympCoeff (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) :=
    fun _ ↦ pairProfileAsympCoeff_pos _ _ _
  have hr : ∀ t : BinaryLeProfile d,
      0 < binaryLimRatio (1 / (d : ℝ)) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) ∧
      binaryLimRatio (1 / (d : ℝ)) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t) < 1 :=
    fun t ↦ binaryLimRatio_mem_Ioo hlam0 hlam1 (binaryProfile_bounds t).1
      (binaryProfile_bounds t).2.2.2
  have hq_asymp := binaryExactLeQSeq_asymp d
  have hr_asymp : ∀ t : BinaryLeProfile d,
      (fun n : ℕ ↦ binaryLeRSeq d s t n -
        binaryLimRatio (1 / (d : ℝ)) (binaryProfileL t) (binaryProfileM t) (binaryProfileP t))
          =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
    fun t ↦ isLittleO_qNormBinary_sub_binaryLimRatio hlam0 hlam1 hs (binaryProfile_bounds t).2.2.2
  obtain ⟨hq_pos, hr_range⟩ := eventually_pos_and_range hc hr hq_asymp hr_asymp
  have hev_fl := eventually_thresholdNat_eq_floor_add_one hc hr ⟨j₀, by
      dsimp only [j₀]; rw [binaryProfileL_mk, binaryProfileM_mk, binaryProfileP_mk]
      exact_mod_cast (by omega : 0 < d + (d - 1) - (d - 1))⟩
    hq_pos hr_range hq_asymp hr_asymp
  filter_upwards [hev_fl, eventually_design_bounds d hlam0 hlam1 hs] with n hfl ⟨h2d, _, hsn_le⟩
  rw [exactThresholdN_binary_subsetsLeCard_eq_thresholdNat (by omega) (by omega), hfl]

end Papers.arxiv_2101_06130
