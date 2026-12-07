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

public import «Papers».arxiv_2101_06130.AsymptoticTech

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Threshold Expansion for Noisy Group Testing with up to $L$ Lies

This module formalizes Section 5.5 (`\label{sec:noisy_as}`, `\eqref{eq:51dn}`) of
`arXiv:2101.06130v2`, proving under standard Lean axioms that when up to $L$ lies are permitted in
the group testing model, the existence threshold
$$N(n) = \min\left\{k \ge \max(1, 2L) :
  \sum_i q_{i,n} \sum_{l=0}^{2L} \binom{k}{l} r_{i,n}^{k-l} (1 - r_{i,n})^l < 1\right\}$$
admits the two-scale asymptotic expansion
$$N(n) = C \log n + c_1 \log \log n + c_0(n),$$
where $C = \max_i \alpha_i / (-\log r_i)$ coincides with the noiseless leading constant,
$c_1 = \max_{j \in \mathcal{J}} 2L / (-\log r_j)$, and the remainder $c_0(n)$ is bounded
($c_0(n) = O(1)$ as $n \to \infty$, hence uniformly bounded on all $n \ge 3$).

## Main declarations

- `Papers.«arxiv-2101.06130».thresholdLiesSum`,
  `Papers.«arxiv-2101.06130».thresholdLiesNat`:
  finite $L$-lie binomial-tail sum and integer threshold $N(n)$ (agreeing with `\eqref{eq:N_0L}`
  for $L \ge 1$ and with `thresholdNat` for $L = 0$).
- `Papers.«arxiv-2101.06130».thresholdLiesSum_antitone_of_ge`:
  exact monotonicity of the $L$-lie sum in $k \ge 2L$ via a Pascal telescoping identity.
- `Papers.«arxiv-2101.06130».noisyLogLogCoeff`,
  `Papers.«arxiv-2101.06130».noisyRemainder`:
  iterated-logarithm coefficient $c_1$ and remainder $c_0(n)$ in `\eqref{eq:51dn}`.
- `Papers.«arxiv-2101.06130».thresholdLiesNat_eq_expansion`,
  `Papers.«arxiv-2101.06130».isBigO_noisyRemainder_one`,
  `Papers.«arxiv-2101.06130».exists_abs_noisyRemainder_le_of_ge_three`:
  expansion `\eqref{eq:51dn}` and $O(1)$ boundedness of $c_0(n)$.
- `Papers.«arxiv-2101.06130».noisyLogLogCoeff_zero`,
  `Papers.«arxiv-2101.06130».noisyLogLogCoeff_eq_of_maximizerSet_singleton`,
  `Papers.«arxiv-2101.06130».leadingExpC_lt_noisyLogLogCoeff_iff_of_maximizerSet_singleton`:
  $L = 0$ reduction, singleton-maximizer closed form, and $C < c_1 \iff \alpha_{j_0} < 2L$.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 2.3 (`\label{sec:exist}`, `\label{eq:N_0L}`) and Section 5.5 (`\label{sec:noisy_as}`,
  `\label{eq:51dn}`) — `thresholdLiesSum`, `thresholdLiesNat`, `noisyLogLogCoeff`,
  `noisyRemainder`, `thresholdLiesNat_eq_expansion`, `isBigO_noisyRemainder_one`,
  `exists_abs_noisyRemainder_le_of_ge_three`, `noisyLogLogCoeff_eq_of_maximizerSet_singleton`,
  `leadingExpC_lt_noisyLogLogCoeff_iff_of_maximizerSet_singleton`.
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology Asymptotics

/-! ### $L$-lie threshold sum, Pascal monotonicity, and integer threshold API -/

private def binomTail (m k : ℕ) (p : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), (k.choose l : ℝ) * p ^ (k - l) * (1 - p) ^ l

private lemma binomTail_nonneg {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomTail m k p := by
  refine Finset.sum_nonneg fun l _ ↦ ?_
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

private lemma binomTail_succ_sub {m k : ℕ} (hmk : m ≤ k) (p : ℝ) :
    binomTail m (k + 1) p - binomTail m k p =
      -((1 - p) * (k.choose m : ℝ) * p ^ (k - m) * (1 - p) ^ m) := by
  dsimp only [binomTail]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
  have hsplit : ∀ r ∈ Finset.range m,
      (((k + 1).choose (r + 1) : ℝ) * p ^ (k + 1 - (r + 1)) * (1 - p) ^ (r + 1)) =
        p * ((k.choose (r + 1) : ℝ) * p ^ (k - (r + 1)) * (1 - p) ^ (r + 1)) +
          (1 - p) * ((k.choose r : ℝ) * p ^ (k - r) * (1 - p) ^ r) := by
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    have hsub1 : k + 1 - (r + 1) = k - r := by omega
    have hsub2 : k - r = (k - (r + 1)) + 1 := by omega
    rw [Nat.choose_succ_succ, Nat.cast_add, hsub1]
    have hp_pow : p ^ (k - r) = p * p ^ (k - (r + 1)) := by
      rw [hsub2, pow_succ']
    have h1p_pow : (1 - p) ^ (r + 1) = (1 - p) * (1 - p) ^ r := pow_succ' (1 - p) r
    calc
      ((k.choose r : ℝ) + (k.choose (r + 1) : ℝ)) * p ^ (k - r) * (1 - p) ^ (r + 1)
          = (k.choose (r + 1) : ℝ) * p ^ (k - r) * (1 - p) ^ (r + 1) +
              (k.choose r : ℝ) * p ^ (k - r) * (1 - p) ^ (r + 1) := by ring
      _ = (k.choose (r + 1) : ℝ) * (p * p ^ (k - (r + 1))) * (1 - p) ^ (r + 1) +
            (k.choose r : ℝ) * p ^ (k - r) * ((1 - p) * (1 - p) ^ r) := by
            rw [hp_pow, h1p_pow]
      _ = p * ((k.choose (r + 1) : ℝ) * p ^ (k - (r + 1)) * (1 - p) ^ (r + 1)) +
            (1 - p) * ((k.choose r : ℝ) * p ^ (k - r) * (1 - p) ^ r) := by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : (∑ x ∈ Finset.range m,
        (k.choose (x + 1) : ℝ) * p ^ (k - (x + 1)) * (1 - p) ^ (x + 1)) =
      (∑ l ∈ Finset.range (m + 1), (k.choose l : ℝ) * p ^ (k - l) * (1 - p) ^ l) - p ^ k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
    ring
  have h2 : (∑ x ∈ Finset.range m, (k.choose x : ℝ) * p ^ (k - x) * (1 - p) ^ x) =
      (∑ l ∈ Finset.range (m + 1), (k.choose l : ℝ) * p ^ (k - l) * (1 - p) ^ l) -
        (k.choose m : ℝ) * p ^ (k - m) * (1 - p) ^ m := by
    rw [Finset.sum_range_succ]
    ring
  rw [h1, h2, pow_succ']
  ring

private lemma binomTail_le_of_le {m k k' : ℕ} (hmk : m ≤ k) (hkk' : k ≤ k') {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail m k' p ≤ binomTail m k p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  induction d with
  | zero => simp
  | succ d ih =>
    have hih := ih (Nat.le_add_right k d)
    have hstep := binomTail_succ_sub (m := m) (k := k + d) (by omega) p
    have h1p : 0 ≤ 1 - p := by linarith
    have hterm_nn : 0 ≤ (1 - p) * ((k + d).choose m : ℝ) * p ^ (k + d - m) * (1 - p) ^ m := by
      positivity
    have hadd : k + (d + 1) = k + d + 1 := by omega
    rw [hadd]
    linarith

private lemma nat_choose_le_pow_local (k l : ℕ) : k.choose l ≤ k ^ l := by
  by_cases hlk : l ≤ k
  · have hnat : k.choose l * l.factorial = k.descFactorial l := by
      have hpos : 0 < (k - l).factorial := Nat.factorial_pos _
      apply Nat.mul_right_cancel hpos
      rw [Nat.choose_mul_factorial_mul_factorial hlk, mul_comm (k.descFactorial l),
        Nat.factorial_mul_descFactorial hlk]
    have hle1 : k.choose l ≤ k.choose l * l.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos l)
    exact le_trans (hnat ▸ hle1) (Nat.descFactorial_le_pow k l)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma tendsto_pow_mul_pow_of_lt_one (l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ l * p ^ k) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk0 : k ≠ 0 := by omega
    simp [zero_pow hk0]
  · have hlog_neg : Real.log p < 0 := Real.log_neg hp_pos hp1
    have hneg_pos : 0 < -Real.log p := neg_pos.mpr hlog_neg
    have hlog_o : (fun k : ℕ ↦ Real.log (k : ℝ)) =o[atTop] (fun k : ℕ ↦ (k : ℝ)) :=
      Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
    have hε : 0 < (-Real.log p) / (2 * ((l : ℝ) + 1)) := by positivity
    have hev_o := (isLittleO_iff.mp hlog_o) hε
    have hexp_bot : Tendsto
        (fun k : ℕ ↦ (l : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log p) atTop atBot := by
      have hhalf : Tendsto (fun k : ℕ ↦ (Real.log p / 2) * (k : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      refine tendsto_atTop_atBot.mpr fun B ↦ ?_
      obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atBot.mp hhalf B
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_o
      refine ⟨max (max N₁ N₂) 1, fun k hk ↦ ?_⟩
      have hk1 : 1 ≤ k := le_of_max_le_right hk
      have hkN₁ : N₁ ≤ k := le_of_max_le_left (le_of_max_le_left hk)
      have hkN₂ : N₂ ≤ k := le_of_max_le_right (le_of_max_le_left hk)
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hb := hN₂ k hkN₂
      rw [Real.norm_of_nonneg hlogk_nn, Real.norm_of_nonneg hk_nn] at hb
      have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      have hllog : (l : ℝ) * Real.log (k : ℝ) ≤ (-Real.log p / 2) * (k : ℝ) := by
        calc
          (l : ℝ) * Real.log (k : ℝ)
              ≤ ((l : ℝ) + 1) * Real.log (k : ℝ) := by nlinarith
          _ ≤ ((l : ℝ) + 1) * ((-Real.log p / (2 * ((l : ℝ) + 1))) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hb hl1_pos.le
          _ = (-Real.log p / 2) * (k : ℝ) := by
              field_simp [hl1_pos.ne']
      linarith [hN₁ k hkN₁]
    refine (Real.tendsto_exp_atBot.comp hexp_bot).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    dsimp only [Function.comp_def]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hk_pos, Real.exp_nat_mul, Real.exp_log hp_pos]

private lemma tendsto_binomTail_atTop_zero (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Tendsto (fun k : ℕ ↦ binomTail m k p) atTop (nhds 0) := by
  dsimp only [binomTail]
  rw [show (0 : ℝ) = ∑ _l ∈ Finset.range (m + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum (Finset.range (m + 1)) fun l _ ↦ ?_
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (l + 1)] with k hk
    have hsub : k - l ≠ 0 := by omega
    simp [zero_pow hsub]
  · have hmaj : Tendsto (fun k : ℕ ↦ ((1 - p) ^ l / p ^ l) * ((k : ℝ) ^ l * p ^ k))
        atTop (nhds 0) := by
      simpa using (tendsto_pow_mul_pow_of_lt_one l hp0 hp1).const_mul ((1 - p) ^ l / p ^ l)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
    · filter_upwards with k
      have h1p : 0 ≤ 1 - p := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop l] with k hlk
      have hcl : (k.choose l : ℝ) ≤ (k : ℝ) ^ l := by
        exact_mod_cast nat_choose_le_pow_local k l
      have hpow : p ^ k = p ^ (k - l) * p ^ l := by
        rw [← pow_add, Nat.sub_add_cancel hlk]
      have hpl_pos : 0 < p ^ l := by positivity
      have h1p : 0 ≤ 1 - p := by linarith
      calc
        (k.choose l : ℝ) * p ^ (k - l) * (1 - p) ^ l
            ≤ (k : ℝ) ^ l * p ^ (k - l) * (1 - p) ^ l := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcl (by positivity)) (by positivity)
        _ = ((1 - p) ^ l / p ^ l) * ((k : ℝ) ^ l * (p ^ (k - l) * p ^ l)) := by
              field_simp [hpl_pos.ne']
        _ = ((1 - p) ^ l / p ^ l) * ((k : ℝ) ^ l * p ^ k) := by rw [← hpow]

/-- The finite $L$-lie binomial-tail sum
$\sum_i q_{i,n} \sum_{l=0}^{2L} \binom{k}{l} r_{i,n}^{k-l} (1 - r_{i,n})^l$. -/
noncomputable def thresholdLiesSum {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ)
    (L n k : ℕ) : ℝ :=
  ∑ i : ι, qSeq i n *
    ∑ l ∈ Finset.range (2 * L + 1),
      (k.choose l : ℝ) * (rSeq i n) ^ (k - l) * (1 - rSeq i n) ^ l

lemma thresholdLiesSum_def {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (L n k : ℕ) :
    thresholdLiesSum qSeq rSeq L n k =
      ∑ i : ι, qSeq i n *
        ∑ l ∈ Finset.range (2 * L + 1),
          (k.choose l : ℝ) * (rSeq i n) ^ (k - l) * (1 - rSeq i n) ^ l := by rfl

private lemma thresholdLiesSum_eq_sum_binomTail {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ)
    (L n k : ℕ) :
    thresholdLiesSum qSeq rSeq L n k = ∑ i : ι, qSeq i n * binomTail (2 * L) k (rSeq i n) := by
  rfl

/-- At $L = 0$ (noiseless group testing), `thresholdLiesSum` coincides with `thresholdSum` at
integer $k$. -/
@[simp, grind =]
lemma thresholdLiesSum_zero_eq_thresholdSum {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ)
    (n k : ℕ) :
    thresholdLiesSum qSeq rSeq 0 n k = thresholdSum qSeq rSeq n (k : ℝ) := by
  rw [thresholdLiesSum_def, thresholdSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.rpow_natCast]

/-- Restricting `thresholdLiesSum` to an active subset `S : Finset ι` outside which
`qSeq i n = 0`. -/
lemma thresholdLiesSum_subtype {ι : Type*} [Fintype ι] (S : Finset ι) {qSeq rSeq : ι → ℕ → ℝ}
    {L n : ℕ} (hq0 : ∀ i, i ∉ S → qSeq i n = 0) (k : ℕ) :
    thresholdLiesSum qSeq rSeq L n k =
      thresholdLiesSum (fun j : S ↦ qSeq j.1) (fun j : S ↦ rSeq j.1) L n k := by
  classical
  rw [thresholdLiesSum_def, thresholdLiesSum_def]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by rw [hq0 i hiS, zero_mul]]
  exact (Finset.sum_coe_sort S fun i ↦ qSeq i n *
    ∑ l ∈ Finset.range (2 * L + 1),
      (k.choose l : ℝ) * (rSeq i n) ^ (k - l) * (1 - rSeq i n) ^ l).symm

/-- Monotonicity of `thresholdLiesSum` in the number of tests $k \ge 2L$ whenever $q_{i,n} \ge 0$
and $0 \le r_{i,n} \le 1$. -/
theorem thresholdLiesSum_antitone_of_ge {ι : Type*} [Fintype ι] {qSeq rSeq : ι → ℕ → ℝ}
    {L n k k' : ℕ} (hq : ∀ i, 0 ≤ qSeq i n) (hr : ∀ i, 0 ≤ rSeq i n ∧ rSeq i n ≤ 1)
    (hLk : 2 * L ≤ k) (hkk' : k ≤ k') :
    thresholdLiesSum qSeq rSeq L n k' ≤ thresholdLiesSum qSeq rSeq L n k := by
  rw [thresholdLiesSum_eq_sum_binomTail, thresholdLiesSum_eq_sum_binomTail]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hq i)
  exact binomTail_le_of_le hLk hkk' (hr i).1 (hr i).2

/-- Integer existence threshold $N(n) = \min\{k \ge \max(1, 2L) : \text{thresholdLiesSum} < 1\}$
when up to $L$ lies are allowed. -/
noncomputable def thresholdLiesNat {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ)
    (L n : ℕ) : ℕ :=
  sInf {k : ℕ | max 1 (2 * L) ≤ k ∧ thresholdLiesSum qSeq rSeq L n k < 1}

lemma thresholdLiesNat_def {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ) (L n : ℕ) :
    thresholdLiesNat qSeq rSeq L n =
      sInf {k : ℕ | max 1 (2 * L) ≤ k ∧ thresholdLiesSum qSeq rSeq L n k < 1} := by rfl

/-- When $L \ge 1$, $\max(1, 2L) = 2L$, so `thresholdLiesNat` matches `\eqref{eq:N_0L}` verbatim:
$\min\{k \ge 2L : \text{thresholdLiesSum} < 1\}$. -/
theorem thresholdLiesNat_eq_sInf_two_mul_le {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ)
    {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    thresholdLiesNat qSeq rSeq L n =
      sInf {k : ℕ | 2 * L ≤ k ∧ thresholdLiesSum qSeq rSeq L n k < 1} := by
  rw [thresholdLiesNat_def, max_eq_right (by omega)]

/-- At $L = 0$, `thresholdLiesNat` coincides with the noiseless threshold `thresholdNat`. -/
@[simp, grind =]
theorem thresholdLiesNat_zero_eq_thresholdNat {ι : Type*} [Fintype ι] (qSeq rSeq : ι → ℕ → ℝ)
    (n : ℕ) :
    thresholdLiesNat qSeq rSeq 0 n = thresholdNat qSeq rSeq n := by
  rw [thresholdLiesNat_def, thresholdNat_def]
  simp

/-- Restricting `thresholdLiesNat` to an active subset `S : Finset ι` outside which
`qSeq i n = 0`. -/
lemma thresholdLiesNat_subtype {ι : Type*} [Fintype ι] (S : Finset ι) {qSeq rSeq : ι → ℕ → ℝ}
    {L n : ℕ} (hq0 : ∀ i, i ∉ S → qSeq i n = 0) :
    thresholdLiesNat qSeq rSeq L n =
      thresholdLiesNat (fun j : S ↦ qSeq j.1) (fun j : S ↦ rSeq j.1) L n := by
  simp only [thresholdLiesNat_def, thresholdLiesSum_subtype S hq0]

/-- Achieving property of `thresholdLiesNat`: whenever $0 \le r_{i,n} < 1$, the threshold
satisfies $\max(1, 2L) \le N(n)$ and $\text{thresholdLiesSum}(N(n)) < 1$. -/
theorem thresholdLiesNat_spec {ι : Type*} [Fintype ι] {qSeq rSeq : ι → ℕ → ℝ} {L n : ℕ}
    (hr : ∀ i, 0 ≤ rSeq i n ∧ rSeq i n < 1) :
    max 1 (2 * L) ≤ thresholdLiesNat qSeq rSeq L n ∧
      thresholdLiesSum qSeq rSeq L n (thresholdLiesNat qSeq rSeq L n) < 1 := by
  have hlim : Tendsto (fun k : ℕ ↦ thresholdLiesSum qSeq rSeq L n k) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hi := (tendsto_binomTail_atTop_zero (2 * L) (hr i).1 (hr i).2).const_mul (qSeq i n)
    rw [mul_zero] at hi
    exact hi
  have hev : ∀ᶠ k : ℕ in atTop,
      max 1 (2 * L) ≤ k ∧ thresholdLiesSum qSeq rSeq L n k < 1 :=
    (eventually_ge_atTop (max 1 (2 * L))).and
      (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let S : Set ℕ := {k : ℕ | max 1 (2 * L) ≤ k ∧ thresholdLiesSum qSeq rSeq L n k < 1}
  have hne : S.Nonempty := hev.exists
  exact Nat.sInf_mem hne

/-- Upper bound criterion for `thresholdLiesNat`: any $k \ge \max(1, 2L)$ with
`thresholdLiesSum < 1` satisfies `thresholdLiesNat ≤ k`. -/
lemma thresholdLiesNat_le_of_lt_one {ι : Type*} [Fintype ι] {qSeq rSeq : ι → ℕ → ℝ}
    {L n k : ℕ} (hk : max 1 (2 * L) ≤ k) (hsum : thresholdLiesSum qSeq rSeq L n k < 1) :
    thresholdLiesNat qSeq rSeq L n ≤ k :=
  Nat.sInf_le ⟨hk, hsum⟩

/-- Lower bound criterion for `thresholdLiesNat` via Pascal monotonicity: if
$\text{thresholdLiesSum}(k) \ge 1$, then $k < \text{thresholdLiesNat}$. -/
lemma lt_thresholdLiesNat_of_one_le {ι : Type*} [Fintype ι] {qSeq rSeq : ι → ℕ → ℝ}
    {L n k : ℕ} (hq : ∀ i, 0 ≤ qSeq i n) (hr : ∀ i, 0 ≤ rSeq i n ∧ rSeq i n < 1)
    (hsum : 1 ≤ thresholdLiesSum qSeq rSeq L n k) :
    k < thresholdLiesNat qSeq rSeq L n := by
  obtain ⟨hN_ge, hN_lt⟩ := thresholdLiesNat_spec (qSeq := qSeq) (L := L) hr
  by_contra! hle
  have hmono := thresholdLiesSum_antitone_of_ge hq (fun i ↦ ⟨(hr i).1, (hr i).2.le⟩)
    (le_trans (le_max_right 1 (2 * L)) hN_ge) hle
  linarith

/-! ### Iterated-logarithm coefficient $c_1$ and remainder $c_0(n)$ (`\eqref{eq:51dn}`) -/

/-- Iterated-logarithm coefficient $c_1 = \max_{j \in \mathcal{J}} 2L / (-\log r_j)$ in the noisy
asymptotic expansion `\eqref{eq:51dn}`. -/
noncomputable def noisyLogLogCoeff {ι : Type*} [Fintype ι] [Nonempty ι]
    (α rLim : ι → ℝ) (L : ℕ) : ℝ :=
  (maximizerSet α rLim).sup' (maximizerSet_nonempty α rLim) fun j ↦
    (2 * L : ℝ) / (- Real.log (rLim j))

lemma noisyLogLogCoeff_def {ι : Type*} [Fintype ι] [Nonempty ι] (α rLim : ι → ℝ) (L : ℕ) :
    noisyLogLogCoeff α rLim L =
      (maximizerSet α rLim).sup' (maximizerSet_nonempty α rLim) fun j ↦
        (2 * L : ℝ) / (- Real.log (rLim j)) := by rfl

@[simp, grind =]
lemma noisyLogLogCoeff_zero {ι : Type*} [Fintype ι] [Nonempty ι] (α rLim : ι → ℝ) :
    noisyLogLogCoeff α rLim 0 = 0 := by
  simp [noisyLogLogCoeff]

lemma noisyLogLogCoeff_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {α rLim : ι → ℝ}
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (L : ℕ) :
    0 ≤ noisyLogLogCoeff α rLim L := by
  obtain ⟨j, hj⟩ := maximizerSet_nonempty α rLim
  have hlog : 0 < - Real.log (rLim j) := neg_pos.mpr (Real.log_neg (hr j).1 (hr j).2)
  have hnn : 0 ≤ (2 * L : ℝ) / (- Real.log (rLim j)) := div_nonneg (by positivity) hlog.le
  exact le_trans hnn (Finset.le_sup' (fun i ↦ (2 * L : ℝ) / (- Real.log (rLim i))) hj)

lemma noisyLogLogCoeff_pos {ι : Type*} [Fintype ι] [Nonempty ι] {α rLim : ι → ℝ}
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) {L : ℕ} (hL : 1 ≤ L) :
    0 < noisyLogLogCoeff α rLim L := by
  obtain ⟨j, hj⟩ := maximizerSet_nonempty α rLim
  have hlog : 0 < - Real.log (rLim j) := neg_pos.mpr (Real.log_neg (hr j).1 (hr j).2)
  have h2L : (0 : ℝ) < (2 * L : ℝ) := by
    have : 0 < 2 * L := by omega
    exact_mod_cast this
  exact lt_of_lt_of_le (div_pos h2L hlog)
    (Finset.le_sup' (fun i ↦ (2 * L : ℝ) / (- Real.log (rLim i))) hj)

/-- Closed-form evaluation of `noisyLogLogCoeff` when $\mathcal{J} = \{j_0\}$. -/
theorem noisyLogLogCoeff_eq_div_of_maximizerSet_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    {α rLim : ι → ℝ} {j₀ : ι} (hJ : maximizerSet α rLim = {j₀}) (L : ℕ) :
    noisyLogLogCoeff α rLim L = (2 * L : ℝ) / (- Real.log (rLim j₀)) := by
  simp [noisyLogLogCoeff, hJ]

/-- Proportional singleton-maximizer formula $c_1 = (2L / \alpha_{j_0}) C$ when
$\mathcal{J} = \{j_0\}$ and $\alpha_{j_0} > 0$. -/
theorem noisyLogLogCoeff_eq_of_maximizerSet_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    {α rLim : ι → ℝ} {j₀ : ι} (hr : ∀ i, 0 < rLim i ∧ rLim i < 1)
    (hJ : maximizerSet α rLim = {j₀}) (hα₀ : 0 < α j₀) (L : ℕ) :
    noisyLogLogCoeff α rLim L = ((2 * L : ℝ) / α j₀) * leadingExpC α rLim := by
  rw [noisyLogLogCoeff_eq_div_of_maximizerSet_singleton hJ,
    leadingExpC_eq_of_maximizerSet_singleton hJ]
  have hlog_ne : - Real.log (rLim j₀) ≠ 0 :=
    (neg_pos.mpr (Real.log_neg (hr j₀).1 (hr j₀).2)).ne'
  field_simp [hα₀.ne', hlog_ne]

/-- Singleton-maximizer comparison $C < c_1 \iff \alpha_{j_0} < 2L$ (Section 5.5 discussion of
when the $\log \log n$ coefficient exceeds the leading $\log n$ coefficient). -/
theorem leadingExpC_lt_noisyLogLogCoeff_iff_of_maximizerSet_singleton {ι : Type*} [Fintype ι]
    [Nonempty ι] {α rLim : ι → ℝ} {j₀ : ι} (hr : ∀ i, 0 < rLim i ∧ rLim i < 1)
    (hJ : maximizerSet α rLim = {j₀}) (hα₀ : 0 < α j₀) (L : ℕ) :
    leadingExpC α rLim < noisyLogLogCoeff α rLim L ↔ α j₀ < (2 * L : ℝ) := by
  have hC_pos : 0 < leadingExpC α rLim := by
    rw [leadingExpC_eq_of_maximizerSet_singleton hJ]
    exact div_pos hα₀ (neg_pos.mpr (Real.log_neg (hr j₀).1 (hr j₀).2))
  rw [noisyLogLogCoeff_eq_of_maximizerSet_singleton hr hJ hα₀ L]
  constructor
  · intro hlt
    have h1 : 1 < (2 * L : ℝ) / α j₀ := by
      by_contra! hle
      have := mul_le_mul_of_nonneg_right hle hC_pos.le
      linarith
    exact (one_lt_div hα₀).mp h1
  · intro hlt
    have h1 : 1 < (2 * L : ℝ) / α j₀ := (one_lt_div hα₀).mpr hlt
    nlinarith

/-- Remainder term $c_0(n) = N(n) - C \log n - c_1 \log \log n$ in `\eqref{eq:51dn}`. -/
noncomputable def noisyRemainder {ι : Type*} [Fintype ι] [Nonempty ι]
    (α rLim : ι → ℝ) (qSeq rSeq : ι → ℕ → ℝ) (L n : ℕ) : ℝ :=
  (thresholdLiesNat qSeq rSeq L n : ℝ) -
    leadingExpC α rLim * Real.log (n : ℝ) -
    noisyLogLogCoeff α rLim L * Real.log (Real.log (n : ℝ))

lemma noisyRemainder_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (α rLim : ι → ℝ) (qSeq rSeq : ι → ℕ → ℝ) (L n : ℕ) :
    noisyRemainder α rLim qSeq rSeq L n =
      (thresholdLiesNat qSeq rSeq L n : ℝ) -
        leadingExpC α rLim * Real.log (n : ℝ) -
        noisyLogLogCoeff α rLim L * Real.log (Real.log (n : ℝ)) := by rfl

/-- Decomposition `\eqref{eq:51dn}`:
$N(n) = C \log n + c_1 \log \log n + c_0(n)$ for all $n \in \mathbb{N}$. -/
theorem thresholdLiesNat_eq_expansion {ι : Type*} [Fintype ι] [Nonempty ι]
    (α rLim : ι → ℝ) (qSeq rSeq : ι → ℕ → ℝ) (L n : ℕ) :
    (thresholdLiesNat qSeq rSeq L n : ℝ) =
      leadingExpC α rLim * Real.log (n : ℝ) +
        noisyLogLogCoeff α rLim L * Real.log (Real.log (n : ℝ)) +
        noisyRemainder α rLim qSeq rSeq L n := by
  rw [noisyRemainder_def]
  ring

/-! ### Two-scale test-sequence asymptotics and boundedness of `noisyRemainder` -/

private noncomputable def xSeq (C c₁ K : ℝ) (n : ℕ) : ℝ :=
  C * Real.log (n : ℝ) + c₁ * Real.log (Real.log (n : ℝ)) + K

private noncomputable def kSeq (C c₁ K : ℝ) (n : ℕ) : ℕ :=
  (⌊xSeq C c₁ K n⌋).toNat

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho : (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto hlog_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (isLittleO_iff.mp ho (half_pos hε)).and (hlog_top.eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos, div_lt_iff₀ hlog_pos]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_pos.le] at h1
  linarith [mul_pos hε hlog_pos]

private lemma eventually_kSeq_bounds {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 ≤ c₁) (K : ℝ) (m : ℕ) :
    Tendsto (kSeq C c₁ K) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop,
        max 1 m < kSeq C c₁ K n ∧
          xSeq C c₁ K n - 1 < (kSeq C c₁ K n : ℝ) ∧
          (kSeq C c₁ K n : ℝ) ≤ xSeq C c₁ K n := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase_top : Tendsto (fun n : ℕ ↦ C * Real.log (n : ℝ) + K) atTop atTop :=
    (hlog_top.const_mul_atTop hC).atTop_add tendsto_const_nhds
  have hx_top : Tendsto (xSeq C c₁ K) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hbase_top
    filter_upwards [hlog_top.eventually_ge_atTop 1] with n hln1
    dsimp only [xSeq]
    have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hln1
    nlinarith
  have hev_bounds : ∀ᶠ n : ℕ in atTop,
      max 1 m < kSeq C c₁ K n ∧
        xSeq C c₁ K n - 1 < (kSeq C c₁ K n : ℝ) ∧
        (kSeq C c₁ K n : ℝ) ≤ xSeq C c₁ K n := by
    filter_upwards [hx_top.eventually_ge_atTop (((max 1 m : ℕ) : ℝ) + 1)] with n hxn
    have hmax_nn : (0 : ℝ) ≤ ((max 1 m : ℕ) : ℝ) + 1 := by positivity
    have hx_nn : 0 ≤ xSeq C c₁ K n := le_trans hmax_nn hxn
    have hfl_nn : 0 ≤ ⌊xSeq C c₁ K n⌋ := Int.floor_nonneg.mpr hx_nn
    have hcast : (kSeq C c₁ K n : ℝ) = (⌊xSeq C c₁ K n⌋ : ℝ) := by
      dsimp only [kSeq]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
    have hle : (kSeq C c₁ K n : ℝ) ≤ xSeq C c₁ K n := by
      rw [hcast]
      exact Int.floor_le _
    have hgt : xSeq C c₁ K n - 1 < (kSeq C c₁ K n : ℝ) := by
      rw [hcast]
      linarith [Int.lt_floor_add_one (xSeq C c₁ K n)]
    have hmk_real : ((max 1 m : ℕ) : ℝ) < (kSeq C c₁ K n : ℝ) := by linarith
    exact ⟨by exact_mod_cast hmk_real, hgt, hle⟩
  refine ⟨?_, hev_bounds⟩
  rw [tendsto_atTop_atTop]
  intro B
  have hevB := (hx_top.eventually_ge_atTop ((B : ℝ) + 1)).and hev_bounds
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevB
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hB, _, hgt, _⟩ := hN n hn
  have : (B : ℝ) < (kSeq C c₁ K n : ℝ) := by linarith
  exact le_of_lt (by exact_mod_cast this)

private lemma tendsto_kSeq_div_log {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 ≤ c₁) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ (kSeq C c₁ K n : ℝ) / Real.log (n : ℝ)) atTop (nhds C) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hx_div : Tendsto (fun n : ℕ ↦ xSeq C c₁ K n / Real.log (n : ℝ)) atTop (nhds C) := by
    have h1 := tendsto_const_nhds (x := C) |>.add
      (tendsto_log_log_div_log.const_mul c₁) |>.add (hinv_log.const_mul K)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    dsimp only [xSeq]
    field_simp [hlog_pos.ne']
  have hdiff0 : Tendsto
      (fun n : ℕ ↦ (kSeq C c₁ K n : ℝ) / Real.log (n : ℝ) - xSeq C c₁ K n / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have hlo : Tendsto (fun n : ℕ ↦ -(1 / Real.log (n : ℝ))) atTop (nhds 0) := by
      simpa using hinv_log.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [(eventually_kSeq_bounds hC hc₁ K 0).2, eventually_ge_atTop 2]
        with n ⟨_, hgt, _⟩ hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [← sub_div, neg_div', div_le_div_iff_of_pos_right hlog_pos]
      linarith
    · filter_upwards [(eventually_kSeq_bounds hC hc₁ K 0).2, eventually_ge_atTop 2]
        with n ⟨_, _, hle⟩ hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [← sub_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlog_pos.le
  simpa using hx_div.add hdiff0

private lemma tendsto_descFactorial_div_pow_one (m : ℕ) :
    Tendsto (fun k : ℕ ↦ (k.descFactorial m : ℝ) / (k : ℝ) ^ m) atTop (nhds 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac : Tendsto (fun k : ℕ ↦ 1 - (m : ℝ) / (k : ℝ)) atTop (nhds 1) := by
      have hj : Tendsto (fun k : ℕ ↦ (m : ℝ) / (k : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_nhds_zero_nat.const_mul (m : ℝ))
      simpa using tendsto_const_nhds.sub hj
    have hmul := ih.mul hfac
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (max m 1)] with k hk
    have hmk : m ≤ k := le_of_max_le_left hk
    have hk1 : 1 ≤ k := le_of_max_le_right hk
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hkm_ne : (k : ℝ) ^ m ≠ 0 := by positivity
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hmk, pow_succ]
    field_simp [hk_ne, hkm_ne]

private lemma tendsto_binomTail_scaled (m : ℕ) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    {r : ℕ → ℝ} {r₀ : ℝ} (hr_tend : Tendsto r atTop (nhds r₀))
    (hr_range : ∀ᶠ n in atTop, 0 < r n ∧ r n < 1) :
    Tendsto (fun n : ℕ ↦ binomTail m (k n) (r n) / ((r n) ^ (k n - m) * (k n : ℝ) ^ m))
      atTop (nhds ((1 - r₀) ^ m / (m.factorial : ℝ))) := by
  have hrew : ∀ᶠ n : ℕ in atTop,
      binomTail m (k n) (r n) / ((r n) ^ (k n - m) * (k n : ℝ) ^ m) =
        (∑ l ∈ Finset.range m,
          (((k n).choose l : ℝ) / (k n : ℝ) ^ m) * (r n) ^ (m - l) * (1 - r n) ^ l) +
          (((k n).choose m : ℝ) / (k n : ℝ) ^ m) * (1 - r n) ^ m := by
    filter_upwards [hk_top.eventually_ge_atTop (max m 1), hr_range] with n hkn ⟨hr0, _⟩
    have hmk : m ≤ k n := le_of_max_le_left hkn
    have hk1 : 1 ≤ k n := le_of_max_le_right hkn
    have hr_ne : (r n) ^ (k n - m) ≠ 0 := by positivity
    have hk_ne : (k n : ℝ) ^ m ≠ 0 := by positivity
    dsimp only [binomTail]
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l ≤ m := (Finset.mem_range.mp hl).le
      have hpow : (r n) ^ (k n - l) = (r n) ^ (k n - m) * (r n) ^ (m - l) := by
        rw [← pow_add, show k n - m + (m - l) = k n - l by omega]
      rw [hpow]
      field_simp [hr_ne, hk_ne]
    · field_simp [hr_ne, hk_ne]
  have hsub_zero : Tendsto (fun n : ℕ ↦ ∑ l ∈ Finset.range m,
      (((k n).choose l : ℝ) / (k n : ℝ) ^ m) * (r n) ^ (m - l) * (1 - r n) ^ l)
      atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _l ∈ Finset.range m, (0 : ℝ) by simp]
    refine tendsto_finsetSum (Finset.range m) fun l hl ↦ ?_
    have hlm : l + 1 ≤ m := Finset.mem_range.mp hl
    have hratio0 : Tendsto (fun n : ℕ ↦ ((k n).choose l : ℝ) / (k n : ℝ) ^ m) atTop (nhds 0) := by
      have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (k n : ℝ)) atTop (nhds 0) :=
        (tendsto_inv_atTop_nhds_zero_nat.comp hk_top).congr fun n ↦ by simp [one_div]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv0 ?_ ?_
      · filter_upwards with n
        positivity
      · filter_upwards [hk_top.eventually_ge_atTop 1] with n hk1
        have hk_pos : (0 : ℝ) < (k n : ℝ) := by positivity
        have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1
        have hcl : ((k n).choose l : ℝ) ≤ (k n : ℝ) ^ l := by
          exact_mod_cast nat_choose_le_pow_local (k n) l
        have hpow_le : (k n : ℝ) ^ l ≤ (k n : ℝ) ^ (m - 1) :=
          pow_le_pow_right₀ hk_ge1 (by omega)
        have hpow_m : (k n : ℝ) ^ m = (k n : ℝ) ^ (m - 1) * (k n : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
        rw [hpow_m]
        have hkm1_pos : (0 : ℝ) < (k n : ℝ) ^ (m - 1) := by positivity
        calc
          ((k n).choose l : ℝ) / ((k n : ℝ) ^ (m - 1) * (k n : ℝ))
              ≤ (k n : ℝ) ^ (m - 1) / ((k n : ℝ) ^ (m - 1) * (k n : ℝ)) :=
                div_le_div_of_nonneg_right (le_trans hcl hpow_le) (by positivity)
          _ = (1 : ℝ) / (k n : ℝ) := by field_simp [hkm1_pos.ne', hk_pos.ne']
    have hfac_lim : Tendsto (fun n : ℕ ↦ (r n) ^ (m - l) * (1 - r n) ^ l)
        atTop (nhds (r₀ ^ (m - l) * (1 - r₀) ^ l)) :=
      (hr_tend.pow (m - l)).mul ((tendsto_const_nhds.sub hr_tend).pow l)
    have hmul := hratio0.mul hfac_lim
    rw [zero_mul] at hmul
    exact hmul.congr fun n ↦ by ring
  have hmain_lim : Tendsto
      (fun n : ℕ ↦ (((k n).choose m : ℝ) / (k n : ℝ) ^ m) * (1 - r n) ^ m)
      atTop (nhds ((1 - r₀) ^ m / (m.factorial : ℝ))) := by
    have hchoose_lim : Tendsto (fun n : ℕ ↦ ((k n).choose m : ℝ) / (k n : ℝ) ^ m)
        atTop (nhds (1 / (m.factorial : ℝ))) := by
      have hdesc := ((tendsto_descFactorial_div_pow_one m).comp hk_top).const_mul
        (1 / (m.factorial : ℝ))
      rw [mul_one] at hdesc
      refine hdesc.congr' ?_
      filter_upwards [hk_top.eventually_ge_atTop (max m 1)] with n hkn
      have hmk : m ≤ k n := le_of_max_le_left hkn
      have hk1 : 1 ≤ k n := le_of_max_le_right hkn
      have hk_ne : (k n : ℝ) ^ m ≠ 0 := by positivity
      have hmf_ne : (m.factorial : ℝ) ≠ 0 := by positivity
      have hnat : (k n).choose m * m.factorial = (k n).descFactorial m := by
        have hpos : 0 < (k n - m).factorial := Nat.factorial_pos _
        apply Nat.mul_right_cancel hpos
        rw [Nat.choose_mul_factorial_mul_factorial hmk, mul_comm ((k n).descFactorial m),
          Nat.factorial_mul_descFactorial hmk]
      have hreal : ((k n).choose m : ℝ) * (m.factorial : ℝ) = ((k n).descFactorial m : ℝ) := by
        exact_mod_cast hnat
      dsimp only [Function.comp_def]
      field_simp [hmf_ne, hk_ne]
      linarith
    have hprod := hchoose_lim.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hr_tend).pow m)
    simpa [div_eq_mul_inv, mul_comm] using hprod
  have hsum := hsub_zero.add hmain_lim
  rw [zero_add] at hsum
  exact hsum.congr' (hrew.mono fun _ h ↦ h.symm)

private noncomputable def noisyAsympConst {ι : Type*} (cCoeff rLim : ι → ℝ) (C : ℝ) (m : ℕ)
    (i : ι) : ℝ :=
  cCoeff i * ((1 - rLim i) ^ m / (m.factorial : ℝ)) * C ^ m * (rLim i) ^ (-(m : ℝ))

private lemma noisyAsympConst_pos {ι : Type*} {cCoeff rLim : ι → ℝ} {C : ℝ}
    (hc : ∀ i, 0 < cCoeff i) (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hC : 0 < C) (m : ℕ) (i : ι) :
    0 < noisyAsympConst cCoeff rLim C m i := by
  dsimp only [noisyAsympConst]
  have hci : 0 < cCoeff i := hc i
  have h1r : 0 < 1 - rLim i := by linarith [(hr i).2]
  have hrpow : 0 < (rLim i) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos (hr i).1 _
  positivity

private lemma tendsto_summand_div_scale {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hα : ∃ i, 0 < α i)
    (hr_range : ∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i, (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)))
    (L : ℕ) (K : ℝ) (i : ι) :
    let C := leadingExpC α rLim
    let c₁ := noisyLogLogCoeff α rLim L
    let m := 2 * L
    Tendsto (fun n : ℕ ↦
        (qSeq i n * binomTail m (kSeq C c₁ K n) (rSeq i n)) /
          ((n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m * (rLim i) ^ (kSeq C c₁ K n : ℝ)))
      atTop (nhds (noisyAsympConst cCoeff rLim C m i)) := by
  intro C c₁ m
  have hC : 0 < C := leadingExpC_pos hr hα
  have hc₁ : 0 ≤ c₁ := noisyLogLogCoeff_nonneg hr L
  obtain ⟨hk_top, hk_bounds⟩ := eventually_kSeq_bounds hC hc₁ K m
  have hr_i_range : ∀ᶠ n in atTop, 0 < rSeq i n ∧ rSeq i n < 1 :=
    hr_range.mono fun _ h ↦ h i
  obtain ⟨hr_tend, hlog_diff_o⟩ :=
    isLittleO_log_sub_of_isLittleO (hr i).1 (hr_i_range.mono fun _ h ↦ h.1) (hr_asymp i)
  have hk_div_log : Tendsto (fun n : ℕ ↦ (kSeq C c₁ K n : ℝ) / Real.log (n : ℝ))
      atTop (nhds C) := tendsto_kSeq_div_log hC hc₁ K
  have hexp_arg_zero : Tendsto (fun n : ℕ ↦
      ((kSeq C c₁ K n - m : ℕ) : ℝ) * (Real.log (rSeq i n) - Real.log (rLim i)))
      atTop (nhds 0) := by
    have hk_bigO : (fun n : ℕ ↦ ((kSeq C c₁ K n - m : ℕ) : ℝ)) =O[atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ)) := by
      have hev_lt : ∀ᶠ n : ℕ in atTop,
          (kSeq C c₁ K n : ℝ) / Real.log (n : ℝ) < C + 1 :=
        hk_div_log.eventually (gt_mem_nhds (by linarith))
      refine IsBigO.of_bound (C + 1) ?_
      filter_upwards [hev_lt, eventually_ge_atTop 2] with n hlt hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hsub_le : ((kSeq C c₁ K n - m : ℕ) : ℝ) ≤ (kSeq C c₁ K n : ℝ) := by
        exact_mod_cast Nat.sub_le (kSeq C c₁ K n) m
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlog_pos.le]
      exact le_trans hsub_le ((div_lt_iff₀ hlog_pos).mp hlt).le
    have hprod_o := hk_bigO.mul_isLittleO hlog_diff_o
    have hinv_eq : (fun n : ℕ ↦ Real.log (n : ℝ) * (1 / Real.log (n : ℝ))) =ᶠ[atTop]
        fun _ : ℕ ↦ (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      field_simp [hlog_pos.ne']
    exact (isLittleO_const_iff one_ne_zero).mp (hprod_o.congr' EventuallyEq.rfl hinv_eq)
  have hbt := tendsto_binomTail_scaled m hk_top hr_tend hr_i_range
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (((kSeq C c₁ K n - m : ℕ) : ℝ) * (Real.log (rSeq i n) - Real.log (rLim i))))
      atTop (nhds 1) := by
    have h0 := (Real.continuous_exp.tendsto 0).comp hexp_arg_zero
    rw [Real.exp_zero] at h0
    exact h0.congr fun _ ↦ rfl
  have hcomb := ((((hq_asymp i).mul_const (cCoeff i)).mul hbt).mul (hk_div_log.pow m)).mul
    (tendsto_const_nhds (x := (rLim i) ^ (-(m : ℝ)))) |>.mul hexp_lim
  have htarget_eq : (1 * cCoeff i * ((1 - rLim i) ^ m / (m.factorial : ℝ)) * C ^ m *
      (rLim i) ^ (-(m : ℝ)) * 1) = noisyAsympConst cCoeff rLim C m i := by
    dsimp only [noisyAsympConst]
    ring
  rw [htarget_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hk_bounds, hr_i_range, eventually_ge_atTop 2] with n ⟨hmk, _, _⟩ ⟨hrn0, _⟩ hn2
  have hm_le : m ≤ kSeq C c₁ K n := le_trans (le_max_right 1 m) hmk.le
  have hk_pos : (0 : ℝ) < (kSeq C c₁ K n : ℝ) := by
    have : 1 ≤ kSeq C c₁ K n := le_trans (le_max_left 1 m) hmk.le
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc_ne : cCoeff i ≠ 0 := (hc i).ne'
  have hna_ne : (n : ℝ) ^ (α i) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hlogm_ne : (Real.log (n : ℝ)) ^ m ≠ 0 := by positivity
  have hkm_ne : (kSeq C c₁ K n : ℝ) ^ m ≠ 0 := by positivity
  have hrkm_ne : (rSeq i n) ^ (kSeq C c₁ K n - m) ≠ 0 := by positivity
  have hrk_ne : (rLim i) ^ (kSeq C c₁ K n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hr i).1 _).ne'
  have hrpow_id : (rLim i) ^ (-(m : ℝ)) *
      Real.exp (((kSeq C c₁ K n - m : ℕ) : ℝ) * (Real.log (rSeq i n) - Real.log (rLim i))) *
      (rLim i) ^ (kSeq C c₁ K n : ℝ) = (rSeq i n) ^ (kSeq C c₁ K n - m) := by
    rw [Real.rpow_def_of_pos (hr i).1, Real.rpow_def_of_pos (hr i).1,
      ← Real.rpow_natCast (rSeq i n), Real.rpow_def_of_pos hrn0,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [Nat.cast_sub hm_le]
    ring
  rw [div_pow]
  field_simp [hc_ne, hna_ne, hlogm_ne, hkm_ne, hrkm_ne, hrk_ne]
  calc
    qSeq i n * binomTail m (kSeq C c₁ K n) (rSeq i n) * (rLim i) ^ (-(m : ℝ)) *
        Real.exp (((kSeq C c₁ K n - m : ℕ) : ℝ) * (Real.log (rSeq i n) - Real.log (rLim i))) *
        (rLim i) ^ (kSeq C c₁ K n : ℝ)
        = (qSeq i n * binomTail m (kSeq C c₁ K n) (rSeq i n)) *
            ((rLim i) ^ (-(m : ℝ)) *
              Real.exp (((kSeq C c₁ K n - m : ℕ) : ℝ) *
                (Real.log (rSeq i n) - Real.log (rLim i))) *
              (rLim i) ^ (kSeq C c₁ K n : ℝ)) := by ring
    _ = qSeq i n * binomTail m (kSeq C c₁ K n) (rSeq i n) *
          (rSeq i n) ^ (kSeq C c₁ K n - m) := by rw [hrpow_id]

private lemma scale_eq_exp_form {ι : Type*} {α rLim : ι → ℝ} (hr : ∀ i, 0 < rLim i ∧ rLim i < 1)
    {C c₁ K : ℝ} {m n : ℕ} (hn2 : 2 ≤ n) (hn_log : 1 < Real.log (n : ℝ)) (i : ι) (t : ℝ) :
    (n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m * (rLim i) ^ (xSeq C c₁ K n + t) =
      Real.exp ((α i + C * Real.log (rLim i)) * Real.log (n : ℝ) +
        ((m : ℝ) + c₁ * Real.log (rLim i)) * Real.log (Real.log (n : ℝ))) *
        (rLim i) ^ (K + t) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (hr i).1,
    Real.rpow_def_of_pos (hr i).1]
  have hlogm : (Real.log (n : ℝ)) ^ m = Real.exp ((m : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hlog_pos]
  rw [hlogm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  dsimp only [xSeq]
  ring

/-- Asymptotic boundedness $c_0(n) = O(1)$ of the remainder term in the noisy group testing
threshold expansion `\eqref{eq:51dn}` under the hypotheses of Theorem 6. -/
theorem isBigO_noisyRemainder_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hα : ∃ i, 0 < α i)
    (hq_pos : ∀ᶠ n in atTop, ∀ i, 0 < qSeq i n)
    (hr_range : ∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i, (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)))
    (L : ℕ) :
    noisyRemainder α rLim qSeq rSeq L =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  classical
  let C := leadingExpC α rLim
  let c₁ := noisyLogLogCoeff α rLim L
  let m := 2 * L
  have hC : 0 < C := leadingExpC_pos hr hα
  have hc₁ : 0 ≤ c₁ := noisyLogLogCoeff_nonneg hr L
  let A : ι → ℝ := noisyAsympConst cCoeff rLim C m
  have hA_pos : ∀ i, 0 < A i := noisyAsympConst_pos hc hr hC m
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- 1. Non-maximizer terms tend to 0 for any K : ℝ.
  have hnonmax_zero : ∀ (K : ℝ) (i : ι), i ∉ maximizerSet α rLim →
      Tendsto (fun n : ℕ ↦ qSeq i n * binomTail m (kSeq C c₁ K n) (rSeq i n))
        atTop (nhds 0) := by
    intro K i hiJ
    have hneg : α i + C * Real.log (rLim i) < 0 := by
      have hle := alpha_le_leadingExpC_mul (α := α) hr i
      have hne : α i / (- Real.log (rLim i)) ≠ C := by
        simpa [mem_maximizerSet_iff, C] using hiJ
      have hlog : 0 < - Real.log (rLim i) := neg_pos.mpr (Real.log_neg (hr i).1 (hr i).2)
      have hlt : α i / (- Real.log (rLim i)) < C :=
        lt_of_le_of_ne ((div_le_iff₀ hlog).mpr hle) hne
      have := (div_lt_iff₀ hlog).mp hlt
      linarith
    have hratio := tendsto_summand_div_scale hc hr hα hr_range hq_asymp hr_asymp L K i
    have hscale_zero : Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m * (rLim i) ^ (xSeq C c₁ K n - 1))
        atTop (nhds 0) := by
      have hll_div := tendsto_log_log_div_log
      have hlin_bot : Tendsto (fun n : ℕ ↦
          ((α i + C * Real.log (rLim i)) +
            ((m : ℝ) + c₁ * Real.log (rLim i)) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) *
          Real.log (n : ℝ)) atTop atBot := by
        have hcoeff_tend : Tendsto (fun n : ℕ ↦
            (α i + C * Real.log (rLim i)) +
              ((m : ℝ) + c₁ * Real.log (rLim i)) *
                (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
            atTop (nhds (α i + C * Real.log (rLim i))) := by
          simpa using tendsto_const_nhds.add
            (hll_div.const_mul ((m : ℝ) + c₁ * Real.log (rLim i)))
        have hev_half : ∀ᶠ n : ℕ in atTop,
            (α i + C * Real.log (rLim i)) +
              ((m : ℝ) + c₁ * Real.log (rLim i)) *
                (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) <
              (α i + C * Real.log (rLim i)) / 2 :=
          hcoeff_tend.eventually (gt_mem_nhds (by linarith))
        refine tendsto_atTop_atBot.mpr fun B ↦ ?_
        have hhalf_bot := hlog_top.const_mul_atTop_of_neg (by linarith :
          (α i + C * Real.log (rLim i)) / 2 < 0)
        obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atBot.mp hhalf_bot B
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hev_half.and (hlog_top.eventually_ge_atTop 1))
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        obtain ⟨hc_lt, hln1⟩ := hN₂ n (le_of_max_le_right hn)
        have hmul_le := mul_le_mul_of_nonneg_right hc_lt.le (by linarith : 0 ≤ Real.log (n : ℝ))
        linarith [hN₁ n (le_of_max_le_left hn)]
      have hexp0 := (Real.tendsto_exp_atBot.comp hlin_bot).mul_const ((rLim i) ^ (K - 1))
      rw [ zero_mul] at hexp0
      refine hexp0.congr' ?_
      filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_gt_atTop 1] with n hn2 hln1
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hform :=
        scale_eq_exp_form (α := α) hr hn2 hln1 i (-1) (C := C) (c₁ := c₁) (K := K) (m := m)
      rw [show xSeq C c₁ K n + -1 = xSeq C c₁ K n - 1 by ring,
        show K + -1 = K - 1 by ring] at hform
      rw [hform]
      dsimp only [Function.comp_def]
      have hexp_eq : ((α i + C * Real.log (rLim i)) +
          ((m : ℝ) + c₁ * Real.log (rLim i)) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) *
          Real.log (n : ℝ) =
          (α i + C * Real.log (rLim i)) * Real.log (n : ℝ) +
            ((m : ℝ) + c₁ * Real.log (rLim i)) * Real.log (Real.log (n : ℝ)) := by
        field_simp [hlog_pos.ne']
      rw [hexp_eq]
    have hmaj0 : Tendsto (fun n : ℕ ↦ (2 * A i) *
        ((n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m * (rLim i) ^ (xSeq C c₁ K n - 1)))
        atTop (nhds 0) := by
      simpa using hscale_zero.const_mul (2 * A i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj0 ?_ ?_
    · filter_upwards [hq_pos, hr_range] with n hqn hrn
      exact mul_nonneg (hqn i).le (binomTail_nonneg (hrn i).1.le (hrn i).2.le)
    · filter_upwards [eventually_ge_atTop 2, (eventually_kSeq_bounds hC hc₁ K m).2,
        hratio.eventually (gt_mem_nhds (by linarith [hA_pos i] : A i < 2 * A i)),
        hlog_top.eventually_gt_atTop 1] with n hn2 ⟨_, hgt, _⟩ hrat hln1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hden_pos : 0 < (n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m *
          (rLim i) ^ (kSeq C c₁ K n : ℝ) := by
        have := Real.rpow_pos_of_pos hn_pos (α i)
        have := Real.rpow_pos_of_pos (hr i).1 (kSeq C c₁ K n : ℝ)
        positivity
      have hstep1 : qSeq i n * binomTail m (kSeq C c₁ K n) (rSeq i n) ≤
          (2 * A i) * ((n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m *
            (rLim i) ^ (kSeq C c₁ K n : ℝ)) :=
        ((div_lt_iff₀ hden_pos).mp hrat).le
      have hrpow_le : (rLim i) ^ (kSeq C c₁ K n : ℝ) ≤ (rLim i) ^ (xSeq C c₁ K n - 1) := by
        rw [Real.rpow_def_of_pos (hr i).1, Real.rpow_def_of_pos (hr i).1, Real.exp_le_exp]
        nlinarith [Real.log_neg (hr i).1 (hr i).2]
      refine le_trans hstep1 (mul_le_mul_of_nonneg_left ?_ (by linarith [hA_pos i]))
      refine mul_le_mul_of_nonneg_left hrpow_le ?_
      have := Real.rpow_pos_of_pos hn_pos (α i)
      positivity
  -- 2. Choose K₂ : ℝ large so thresholdLiesSum(kSeq C c₁ K₂ n) < 1 eventually.
  have hex_K₂ : ∃ K₂ : ℝ, ∀ j ∈ maximizerSet α rLim,
      (Fintype.card ι : ℝ) * (2 * A j * (rLim j) ^ (K₂ - 1)) < 1 / 4 := by
    have hlim_each : ∀ j ∈ maximizerSet α rLim,
        Tendsto (fun K : ℝ ↦ (Fintype.card ι : ℝ) * (2 * A j * (rLim j) ^ (K - 1)))
          atTop (nhds 0) := by
      intro j _
      have hexp0 : Tendsto (fun K : ℝ ↦ Real.exp (Real.log (rLim j) * (K - 1)))
          atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hneg : Real.log (rLim j) < 0 := Real.log_neg (hr j).1 (hr j).2
        have hid_sub : Tendsto (fun K : ℝ ↦ (K + (-1)) * Real.log (rLim j)) atTop atBot :=
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const_of_neg hneg
        exact hid_sub.congr fun K ↦ by ring
      have hmul := (hexp0.const_mul (2 * A j)).const_mul (Fintype.card ι : ℝ)
      simp only [mul_zero] at hmul
      refine hmul.congr fun K ↦ ?_
      rw [Real.rpow_def_of_pos (hr j).1]
    have hev_all : ∀ᶠ K : ℝ in atTop, ∀ j ∈ maximizerSet α rLim,
        (Fintype.card ι : ℝ) * (2 * A j * (rLim j) ^ (K - 1)) < 1 / 4 := by
      rw [Filter.eventually_all_finset]
      intro j hj
      exact (hlim_each j hj).eventually (gt_mem_nhds (by norm_num))
    exact hev_all.exists
  obtain ⟨K₂, hK₂⟩ := hex_K₂
  have hm_cast : (m : ℝ) = (2 * L : ℝ) := by
    dsimp only [m]
    push_cast
    rfl
  have hev_upper : ∀ᶠ n : ℕ in atTop, noisyRemainder α rLim qSeq rSeq L n ≤ K₂ := by
    have hev_summands : ∀ᶠ n : ℕ in atTop, ∀ i : ι,
        qSeq i n * binomTail m (kSeq C c₁ K₂ n) (rSeq i n) <
          (1 / 2 : ℝ) / (Fintype.card ι : ℝ) := by
      rw [Filter.eventually_all]
      intro i
      have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
      by_cases hiJ : i ∈ maximizerSet α rLim
      · have hzero_α : α i + C * Real.log (rLim i) = 0 := by
          have hmem := mem_maximizerSet_iff.mp hiJ
          have hlog : - Real.log (rLim i) ≠ 0 :=
            (neg_pos.mpr (Real.log_neg (hr i).1 (hr i).2)).ne'
          have hmul : α i = C * (- Real.log (rLim i)) := (div_eq_iff hlog).mp hmem
          linarith
        have hle_c₁ : (m : ℝ) + c₁ * Real.log (rLim i) ≤ 0 := by
          have hlog : 0 < - Real.log (rLim i) := neg_pos.mpr (Real.log_neg (hr i).1 (hr i).2)
          have hsup : (m : ℝ) / (- Real.log (rLim i)) ≤ c₁ := by
            rw [hm_cast]
            exact Finset.le_sup' (fun j ↦ (2 * L : ℝ) / (- Real.log (rLim j))) hiJ
          have := (div_le_iff₀ hlog).mp hsup
          linarith
        have hratio := tendsto_summand_div_scale hc hr hα hr_range hq_asymp hr_asymp L K₂ i
        filter_upwards [eventually_ge_atTop 2, (eventually_kSeq_bounds hC hc₁ K₂ m).2,
          hratio.eventually (gt_mem_nhds (by linarith [hA_pos i] : A i < 2 * A i)),
          hlog_top.eventually_gt_atTop 1] with n hn2 ⟨_, hgt, _⟩ hrat hln1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hden_pos : 0 < (n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m *
            (rLim i) ^ (kSeq C c₁ K₂ n : ℝ) := by
          have := Real.rpow_pos_of_pos hn_pos (α i)
          have := Real.rpow_pos_of_pos (hr i).1 (kSeq C c₁ K₂ n : ℝ)
          positivity
        have hstep1 : qSeq i n * binomTail m (kSeq C c₁ K₂ n) (rSeq i n) <
            (2 * A i) * ((n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m *
              (rLim i) ^ (kSeq C c₁ K₂ n : ℝ)) := (div_lt_iff₀ hden_pos).mp hrat
        have hrpow_le : (rLim i) ^ (kSeq C c₁ K₂ n : ℝ) ≤ (rLim i) ^ (xSeq C c₁ K₂ n - 1) := by
          rw [Real.rpow_def_of_pos (hr i).1, Real.rpow_def_of_pos (hr i).1, Real.exp_le_exp]
          nlinarith [Real.log_neg (hr i).1 (hr i).2]
        have hscale_le : (n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m *
            (rLim i) ^ (xSeq C c₁ K₂ n - 1) ≤ (rLim i) ^ (K₂ - 1) := by
          have hform :=
            scale_eq_exp_form (α := α) hr hn2 hln1 i (-1) (C := C) (c₁ := c₁) (K := K₂) (m := m)
          rw [show xSeq C c₁ K₂ n + -1 = xSeq C c₁ K₂ n - 1 by ring,
            show K₂ + -1 = K₂ - 1 by ring] at hform
          rw [hform, hzero_α, zero_mul, zero_add]
          have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hln1.le
          have hexp_le1 : Real.exp (((m : ℝ) + c₁ * Real.log (rLim i)) *
              Real.log (Real.log (n : ℝ))) ≤ 1 := by
            rw [← Real.exp_zero, Real.exp_le_exp]
            exact mul_nonpos_of_nonpos_of_nonneg hle_c₁ hll_nn
          have hrK_pos : 0 < (rLim i) ^ (K₂ - 1) := Real.rpow_pos_of_pos (hr i).1 _
          nlinarith
        have h2Ai_le : (2 * A i) * ((n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m *
            (rLim i) ^ (kSeq C c₁ K₂ n : ℝ)) ≤ 2 * A i * (rLim i) ^ (K₂ - 1) := by
          have hna_nn : 0 ≤ (n : ℝ) ^ (α i) * (Real.log (n : ℝ)) ^ m := by
            have := Real.rpow_pos_of_pos hn_pos (α i)
            have : 0 < Real.log (n : ℝ) := by linarith
            positivity
          have := mul_le_mul_of_nonneg_left hrpow_le hna_nn
          have := le_trans this hscale_le
          have := mul_le_mul_of_nonneg_left this (by linarith [hA_pos i] : 0 ≤ 2 * A i)
          linarith
        have hquarter := hK₂ i hiJ
        have hlt_div : 2 * A i * (rLim i) ^ (K₂ - 1) < (1 / 2 : ℝ) / (Fintype.card ι : ℝ) := by
          rw [lt_div_iff₀ hcard_pos]
          linarith
        linarith
      · exact (hnonmax_zero K₂ i hiJ).eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev_summands, (eventually_kSeq_bounds hC hc₁ K₂ m).2]
      with n hsum_i ⟨hmk, _, hle⟩
    have hsum_lt1 : thresholdLiesSum qSeq rSeq L n (kSeq C c₁ K₂ n) < 1 := by
      rw [thresholdLiesSum_eq_sum_binomTail]
      have hle_sum : ∑ i : ι, qSeq i n * binomTail m (kSeq C c₁ K₂ n) (rSeq i n) <
          ∑ _i : ι, (1 / 2 : ℝ) / (Fintype.card ι : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hsum_i i
      have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := by positivity
      have hconst_sum : (∑ _i : ι, (1 / 2 : ℝ) / (Fintype.card ι : ℝ)) = 1 / 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hcard_ne]
      linarith
    have hN_le : thresholdLiesNat qSeq rSeq L n ≤ kSeq C c₁ K₂ n :=
      thresholdLiesNat_le_of_lt_one hmk.le hsum_lt1
    have hN_real : (thresholdLiesNat qSeq rSeq L n : ℝ) ≤ (kSeq C c₁ K₂ n : ℝ) := by
      exact_mod_cast hN_le
    rw [noisyRemainder_def]
    dsimp only [xSeq, C, c₁] at hle
    linarith
  -- 3. Choose j₀ ∈ maximizerSet achieving c₁ and K₁ : ℝ negative so thresholdLiesSum ≥ 1.
  obtain ⟨j₀, hj₀J, hj₀_eq⟩ := Finset.exists_mem_eq_sup' (maximizerSet_nonempty α rLim)
    fun j ↦ (2 * L : ℝ) / (- Real.log (rLim j))
  have hzero_α₀ : α j₀ + C * Real.log (rLim j₀) = 0 := by
    have hmem := mem_maximizerSet_iff.mp hj₀J
    have hlog : - Real.log (rLim j₀) ≠ 0 :=
      (neg_pos.mpr (Real.log_neg (hr j₀).1 (hr j₀).2)).ne'
    have hmul : α j₀ = C * (- Real.log (rLim j₀)) := (div_eq_iff hlog).mp hmem
    linarith
  have hzero_c₁ : (m : ℝ) + c₁ * Real.log (rLim j₀) = 0 := by
    have hlog : - Real.log (rLim j₀) ≠ 0 :=
      (neg_pos.mpr (Real.log_neg (hr j₀).1 (hr j₀).2)).ne'
    have hc1_eq : (m : ℝ) / (- Real.log (rLim j₀)) = c₁ := by
      rw [hm_cast]
      exact hj₀_eq.symm
    have hmul : (m : ℝ) = c₁ * (- Real.log (rLim j₀)) := (div_eq_iff hlog).mp hc1_eq
    linarith
  have hex_K₁ : ∃ K₁ : ℝ, 1 < (A j₀ / 2) * (rLim j₀) ^ K₁ := by
    have hexp_top : Tendsto (fun K : ℝ ↦ (A j₀ / 2) * (rLim j₀) ^ K) atBot atTop := by
      have hexp : Tendsto (fun K : ℝ ↦ Real.exp (K * Real.log (rLim j₀))) atBot atTop := by
        refine Real.tendsto_exp_atTop.comp ?_
        exact tendsto_id.atBot_mul_const_of_neg (Real.log_neg (hr j₀).1 (hr j₀).2)
      have hmul := Tendsto.const_mul_atTop (half_pos (hA_pos j₀)) hexp
      refine hmul.congr fun K ↦ ?_
      rw [Real.rpow_def_of_pos (hr j₀).1, mul_comm (Real.log (rLim j₀)) K]
    exact (hexp_top.eventually_gt_atTop 1).exists
  obtain ⟨K₁, hK₁⟩ := hex_K₁
  have hev_lower : ∀ᶠ n : ℕ in atTop, K₁ - 1 ≤ noisyRemainder α rLim qSeq rSeq L n := by
    have hratio := tendsto_summand_div_scale hc hr hα hr_range hq_asymp hr_asymp L K₁ j₀
    filter_upwards [eventually_ge_atTop 2, hq_pos, hr_range,
      (eventually_kSeq_bounds hC hc₁ K₁ m).2,
      hratio.eventually (lt_mem_nhds (half_lt_self (hA_pos j₀))),
      hlog_top.eventually_gt_atTop 1] with n hn2 hqn hrn ⟨_, hgt, hle⟩ hrat hln1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hden_pos : 0 < (n : ℝ) ^ (α j₀) * (Real.log (n : ℝ)) ^ m *
        (rLim j₀) ^ (kSeq C c₁ K₁ n : ℝ) := by
      have := Real.rpow_pos_of_pos hn_pos (α j₀)
      have := Real.rpow_pos_of_pos (hr j₀).1 (kSeq C c₁ K₁ n : ℝ)
      positivity
    have hstep1 : (A j₀ / 2) * ((n : ℝ) ^ (α j₀) * (Real.log (n : ℝ)) ^ m *
        (rLim j₀) ^ (kSeq C c₁ K₁ n : ℝ)) <
        qSeq j₀ n * binomTail m (kSeq C c₁ K₁ n) (rSeq j₀ n) :=
      (lt_div_iff₀ hden_pos).mp hrat
    have hrpow_ge : (rLim j₀) ^ (xSeq C c₁ K₁ n) ≤ (rLim j₀) ^ (kSeq C c₁ K₁ n : ℝ) := by
      rw [Real.rpow_def_of_pos (hr j₀).1, Real.rpow_def_of_pos (hr j₀).1, Real.exp_le_exp]
      nlinarith [Real.log_neg (hr j₀).1 (hr j₀).2]
    have hscale_eq : (n : ℝ) ^ (α j₀) * (Real.log (n : ℝ)) ^ m *
        (rLim j₀) ^ (xSeq C c₁ K₁ n) = (rLim j₀) ^ K₁ := by
      have hform :=
        scale_eq_exp_form (α := α) hr hn2 hln1 j₀ 0 (C := C) (c₁ := c₁) (K := K₁) (m := m)
      simp only [add_zero] at hform
      simp [hform, hzero_α₀, hzero_c₁]
    have hterm_gt1 : 1 < qSeq j₀ n * binomTail m (kSeq C c₁ K₁ n) (rSeq j₀ n) := by
      have hna_nn : 0 ≤ (n : ℝ) ^ (α j₀) * (Real.log (n : ℝ)) ^ m := by
        have := Real.rpow_pos_of_pos hn_pos (α j₀)
        have : 0 < Real.log (n : ℝ) := by linarith
        positivity
      have h1 := mul_le_mul_of_nonneg_left hrpow_ge hna_nn
      rw [hscale_eq] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (half_pos (hA_pos j₀)).le
      linarith
    have hsum_ge1 : 1 ≤ thresholdLiesSum qSeq rSeq L n (kSeq C c₁ K₁ n) := by
      rw [thresholdLiesSum_eq_sum_binomTail]
      have hsingle : qSeq j₀ n * binomTail m (kSeq C c₁ K₁ n) (rSeq j₀ n) ≤
          ∑ i : ι, qSeq i n * binomTail m (kSeq C c₁ K₁ n) (rSeq i n) :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hqn i).le
          (binomTail_nonneg (hrn i).1.le (hrn i).2.le)) (Finset.mem_univ j₀)
      linarith
    have hk_lt_N : kSeq C c₁ K₁ n < thresholdLiesNat qSeq rSeq L n :=
      lt_thresholdLiesNat_of_one_le (fun i ↦ (hqn i).le)
        (fun i ↦ ⟨(hrn i).1.le, (hrn i).2⟩) hsum_ge1
    have hk_lt_real : (kSeq C c₁ K₁ n : ℝ) < (thresholdLiesNat qSeq rSeq L n : ℝ) := by
      exact_mod_cast hk_lt_N
    rw [noisyRemainder_def]
    dsimp only [xSeq, C, c₁] at hgt
    linarith
  -- 4. Combine upper and lower bounds into O(1).
  refine IsBigO.of_bound (max |K₁ - 1| |K₂|) ?_
  filter_upwards [hev_lower, hev_upper] with n hlo hhi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
  have h1 : -(max |K₁ - 1| |K₂|) ≤ K₁ - 1 := by
    have : -( |K₁ - 1| ) ≤ K₁ - 1 := neg_abs_le _
    linarith [le_max_left |K₁ - 1| |K₂|]
  have h2 : K₂ ≤ max |K₁ - 1| |K₂| := le_trans (le_abs_self K₂) (le_max_right _ _)
  exact ⟨le_trans h1 hlo, le_trans hhi h2⟩

/-- Explicit uniform bound on $|c_0(n)|$ for all $n \ge 3$ (where $\log \log n > 0$), deduced from
`isBigO_noisyRemainder_one`. -/
theorem exists_abs_noisyRemainder_le_of_ge_three {ι : Type*} [Fintype ι] [Nonempty ι]
    {cCoeff rLim α : ι → ℝ} {qSeq rSeq : ι → ℕ → ℝ} (hc : ∀ i, 0 < cCoeff i)
    (hr : ∀ i, 0 < rLim i ∧ rLim i < 1) (hα : ∃ i, 0 < α i)
    (hq_pos : ∀ᶠ n in atTop, ∀ i, 0 < qSeq i n)
    (hr_range : ∀ᶠ n in atTop, ∀ i, 0 < rSeq i n ∧ rSeq i n < 1)
    (hq_asymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1))
    (hr_asymp : ∀ i, (fun n : ℕ ↦ rSeq i n - rLim i) =o[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ)))
    (L : ℕ) :
    ∃ B > 0, ∀ n ≥ 3, |noisyRemainder α rLim qSeq rSeq L n| ≤ B := by
  obtain ⟨C₀, hC₀⟩ :=
    (isBigO_noisyRemainder_one hc hr hα hq_pos hr_range hq_asymp hr_asymp L).bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC₀
  let S : Finset ℕ := Finset.range (max N 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let B₁ : ℝ := S.sup' hS fun n ↦ |noisyRemainder α rLim qSeq rSeq L n|
  refine ⟨max (|C₀| + 1) B₁, ?_, fun n _ ↦ ?_⟩
  · have : 0 < |C₀| + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  · by_cases hnN : N ≤ n
    · have hb := hN n hnN
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hb
      have hle1 : C₀ ≤ |C₀| + 1 := by linarith [le_abs_self C₀]
      exact le_trans (le_trans hb hle1) (le_max_left _ _)
    · have hmem : n ∈ S := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup' (fun m ↦ |noisyRemainder α rLim qSeq rSeq L m|) hmem)
        (le_max_right _ _)

end Papers.arxiv_2101_06130
