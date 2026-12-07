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

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import «Papers».arxiv_2101_06130.AsymptoticTech
public import «Papers».arxiv_2101_06130.TargetPairs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Ratio Expansions, Pair-Profile Asymptotics, and Stirling Bounds

This module formalizes items (a) and (b) of Section 5.1 in `arXiv:2101.06130v2` — the $O(1/n)$
asymptotic expansions for binomial ratios $\binom{n - w}{s(n) - u} / \binom{n}{s(n)}$ (both for
$u \le w$ and for arbitrary $u, w \in \mathbb{N}$ via integer powers
$\lambda^u (1 - \lambda)^{w-u}$), unordered target-pair counts $Q(n, l, m, p)$, and subset-family
cardinalities $|\mathcal{P}_n^d|$ and $|\mathcal{P}_n^{\le d}|$ — together with quantitative
$O(1/d)$ Stirling and exponential rate bounds used across Sections 5.2–5.4.

## Main declarations

- `Papers.«arxiv-2101.06130».choose_div_choose_isBigO_inv`,
  `Papers.«arxiv-2101.06130».intChoose_div_choose_isBigO_inv`,
  `Papers.«arxiv-2101.06130».choose_div_choose_zpow_isBigO_inv`,
  `Papers.«arxiv-2101.06130».intChoose_div_choose_zpow_isBigO_inv`,
  `Papers.«arxiv-2101.06130».choose_div_choose_tendsto`,
  `Papers.«arxiv-2101.06130».intChoose_div_choose_zpow_tendsto`:
  $O(1/n)$ expansions and limits of $\binom{n - w}{s(n) - u} / \binom{n}{s(n)}$ for
  $s(n) = \lambda n + O(1)$, both for $u \le w$ and unrestricted $u, w \in \mathbb{N}$.
- `Papers.«arxiv-2101.06130».choose_div_pow_isBigO_inv`,
  `Papers.«arxiv-2101.06130».subsetsOfCard_card_div_pow_isBigO_inv`,
  `Papers.«arxiv-2101.06130».subsetsLeCard_card_div_pow_isBigO_inv`:
  $O(1/n)$ polynomial expansions for $\binom{n}{d}$, $|\mathcal{P}_n^d|$, and
  $|\mathcal{P}_n^{\le d}|$.
- `Papers.«arxiv-2101.06130».pairProfileAsympCoeff`,
  `Papers.«arxiv-2101.06130».pairProfileCount_div_isBigO_inv`,
  `Papers.«arxiv-2101.06130».pairProfileCount_div_tendsto_one`:
  asymptotics $Q(n, l, m, p) = c_{l,m,p} n^{l+m-p}(1 + O(1/n))$ (with the repaired factorial
  $(l - p)!$ when $m < l$).
- `Papers.«arxiv-2101.06130».abs_log_stirlingSeq_sub_le`,
  `Papers.«arxiv-2101.06130».isBigO_log_factorial_sub`,
  `Papers.«arxiv-2101.06130».isBigO_logb2_factorial_sub`,
  `Papers.«arxiv-2101.06130».isBigO_logb2_pred_factorial_sub`,
  `Papers.«arxiv-2101.06130».isBigO_one_sub_inv_pow_sub_exp_neg_one`,
  `Papers.«arxiv-2101.06130».isBigO_div_succ_pow_sub_exp_neg_one`:
  quantitative Robbins–Stirling bounds and $(1 - 1/d)^d$, $(d / (d + 1))^d$ $O(1/d)$ rates.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 5.1, item (a) — `choose_div_choose_isBigO_inv`, `intChoose_div_choose_isBigO_inv`,
  `choose_div_choose_zpow_isBigO_inv`, `intChoose_div_choose_zpow_isBigO_inv`,
  `choose_div_choose_tendsto`, `intChoose_div_choose_zpow_tendsto`.
- Section 5.1, item (b) (`\label{eq:Q}`) — `pairProfileAsympCoeff`,
  `pairProfileCount_div_isBigO_inv`, `pairProfileCount_div_tendsto_one`,
  `choose_div_pow_isBigO_inv`, `subsetsLeCard_card_div_pow_isBigO_inv`.
- Sections 5.2–5.3 Stirling and `(1 - 1/d)^d` rates — `abs_log_stirlingSeq_sub_le`,
  `isBigO_log_factorial_sub`, `isBigO_logb2_factorial_sub`,
  `isBigO_logb2_pred_factorial_sub`, `isBigO_one_sub_inv_pow_sub_exp_neg_one`,
  `isBigO_div_succ_pow_sub_exp_neg_one`.
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology Asymptotics

/-! ### Algebraic $O(1/n)$ combinators and descending factorial expansions -/

private lemma isBigO_div_nat_of_isBigO_one {f : ℕ → ℝ}
    (hf : f =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ f n / (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [norm_div, norm_div, Real.norm_eq_abs (1 : ℝ), abs_one, Real.norm_of_nonneg hn_pos.le]
  rw [Real.norm_eq_abs (1 : ℝ), abs_one, mul_one] at hn
  calc
    ‖f n‖ / (n : ℝ) ≤ C / (n : ℝ) := div_le_div_of_nonneg_right hn hn_pos.le
    _ = C * (1 / (n : ℝ)) := by ring

private lemma tendsto_of_sub_isBigO_inv {f : ℕ → ℝ} {L : ℝ}
    (hf : (fun n : ℕ ↦ f n - L) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    Tendsto f atTop (nhds L) := by
  have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_nhds_zero_nat
  have ho : (fun n : ℕ ↦ f n - L) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    hf.trans_isLittleO ((isLittleO_const_iff one_ne_zero).mpr hinv0)
  have h0 : Tendsto (fun n : ℕ ↦ f n - L) atTop (nhds 0) :=
    (isLittleO_const_iff one_ne_zero).mp ho
  simpa using h0.add_const L

private lemma isBigO_one_of_sub_isBigO_inv {f : ℕ → ℝ} {L : ℝ}
    (hf : (fun n : ℕ ↦ f n - L) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    f =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hinv_le : (fun n : ℕ ↦ (1 : ℝ) / n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs (1 : ℝ), abs_one, one_mul]
    exact div_le_one_of_le₀ h1n hn_pos.le
  have h0 : (fun n : ℕ ↦ f n - L) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := hf.trans hinv_le
  exact (h0.add (isBigO_const_one ℝ L atTop)).congr (fun n ↦ by ring) (fun _ ↦ rfl)

private lemma mul_sub_mul_isBigO_inv {A B : ℕ → ℝ} {a b : ℝ}
    (hA : (fun n : ℕ ↦ A n - a) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n))
    (hB : (fun n : ℕ ↦ B n - b) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    (fun n : ℕ ↦ A n * B n - a * b) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hBbdd := isBigO_one_of_sub_isBigO_inv hB
  have h1 : (fun n : ℕ ↦ (A n - a) * B n) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) :=
    (hA.mul hBbdd).congr (fun _ ↦ rfl) (fun _ ↦ mul_one _)
  have h2 : (fun n : ℕ ↦ a * (B n - b)) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) :=
    hB.const_mul_left a
  exact (h1.add h2).congr (fun n ↦ by ring) (fun _ ↦ rfl)

private lemma div_sub_div_isBigO_inv {A B : ℕ → ℝ} {a b : ℝ} (hb : 0 < b)
    (hA : (fun n : ℕ ↦ A n - a) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n))
    (hB : (fun n : ℕ ↦ B n - b) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    (fun n : ℕ ↦ A n / B n - a / b) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hB_tend := tendsto_of_sub_isBigO_inv hB
  have hB_half : ∀ᶠ n : ℕ in atTop, b / 2 < B n :=
    hB_tend.eventually (lt_mem_nhds (by linarith))
  have hcomb : (fun n : ℕ ↦ (A n - a) - (a / b) * (B n - b)) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) :=
    hA.sub (hB.const_mul_left (a / b))
  obtain ⟨C, hC⟩ := hcomb.bound
  refine IsBigO.of_bound (2 * |C| / b) ?_
  filter_upwards [hC, hB_half] with n hn hBh
  have hBn_pos : 0 < B n := by linarith
  have hratio : A n / B n - a / b = ((A n - a) - (a / b) * (B n - b)) / B n := by
    field_simp [hb.ne', hBn_pos.ne']
    ring
  rw [hratio, norm_div, Real.norm_of_nonneg hBn_pos.le, div_le_iff₀ hBn_pos]
  have hnorm_nn : 0 ≤ ‖(1 : ℝ) / (n : ℝ)‖ := norm_nonneg _
  have hn' : ‖(A n - a) - (a / b) * (B n - b)‖ ≤ |C| * ‖(1 : ℝ) / (n : ℝ)‖ :=
    le_trans hn (mul_le_mul_of_nonneg_right (le_abs_self C) hnorm_nn)
  have hprod_nn : 0 ≤ (|C| * ‖(1 : ℝ) / (n : ℝ)‖) / b :=
    div_nonneg (mul_nonneg (abs_nonneg C) hnorm_nn) hb.le
  have hscale : |C| * ‖(1 : ℝ) / (n : ℝ)‖ ≤ (2 * |C| / b) * ‖(1 : ℝ) / (n : ℝ)‖ * B n := by
    calc
      |C| * ‖(1 : ℝ) / (n : ℝ)‖
          = ((|C| * ‖(1 : ℝ) / (n : ℝ)‖) / b) * (2 * (b / 2)) := by
            field_simp [hb.ne']
      _ ≤ ((|C| * ‖(1 : ℝ) / (n : ℝ)‖) / b) * (2 * B n) :=
        mul_le_mul_of_nonneg_left (by linarith) hprod_nn
      _ = (2 * |C| / b) * ‖(1 : ℝ) / (n : ℝ)‖ * B n := by ring
  exact le_trans hn' hscale

private lemma isBigO_finset_range_prod {k : ℕ} {f : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ j < k, (fun n : ℕ ↦ f j n - L j) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n)) :
    (fun n : ℕ ↦ (∏ j ∈ Finset.range k, f j n) - ∏ j ∈ Finset.range k, L j) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  induction k with
  | zero =>
    simpa using (isBigO_zero (fun n : ℕ ↦ (1 : ℝ) / n) atTop)
  | succ k ih =>
    have hf' := ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have hlast := hf k (Nat.lt_succ_self k)
    have hmul := mul_sub_mul_isBigO_inv hf' hlast
    refine hmul.congr (fun n ↦ ?_) (fun _ ↦ rfl)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]

private lemma descFactorial_seq_div_pow_isBigO_inv (k : ℕ) {μ : ℝ} (hμ : 0 < μ) {t : ℕ → ℕ}
    (ht : (fun n : ℕ ↦ (t n : ℝ) - μ * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ ((t n).descFactorial k : ℝ) / (n : ℝ) ^ k - μ ^ k) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have ht_ratio : (fun n : ℕ ↦ (t n : ℝ) / n - μ) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
    refine (isBigO_div_nat_of_isBigO_one ht).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have ht_tend := tendsto_of_sub_isBigO_inv ht_ratio
  have hlow : ∀ᶠ n : ℕ in atTop, μ / 2 < (t n : ℝ) / n :=
    ht_tend.eventually (lt_mem_nhds (by linarith))
  have hnk : ∀ᶠ n : ℕ in atTop, (k : ℝ) ≤ (μ / 2) * (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < μ / 2)).eventually_ge_atTop (k : ℝ)
  have hprod := isBigO_finset_range_prod (k := k)
    (f := fun j n ↦ ((t n : ℝ) - j) / (n : ℝ)) (L := fun _ ↦ μ) fun j _ ↦ by
      have hsub : (fun n : ℕ ↦ ((t n : ℝ) - j) - μ * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
        (ht.sub (isBigO_const_one ℝ (j : ℝ) atTop)).congr (fun n ↦ by ring) (fun _ ↦ rfl)
      refine (isBigO_div_nat_of_isBigO_one hsub).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1, hlow, hnk] with n hn1 hlo hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htn_gt : (μ / 2) * (n : ℝ) < (t n : ℝ) := (lt_div_iff₀ hn_pos).mp hlo
  have hkt : k ≤ t n := by exact_mod_cast (lt_of_le_of_lt hkn htn_gt).le
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_div_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_range]
  congr 2
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_sub (le_trans (Finset.mem_range.mp hj).le hkt)]

private lemma descFactorial_div_pow_sub_one_isBigO_inv (k : ℕ) :
    (fun n : ℕ ↦ (n.descFactorial k : ℝ) / (n : ℝ) ^ k - 1) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hid : (fun n : ℕ ↦ (n : ℝ) - (1 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [one_mul] using (isBigO_zero (E' := ℝ) (fun _ : ℕ ↦ (1 : ℝ)) atTop)
  simpa using descFactorial_seq_div_pow_isBigO_inv k zero_lt_one hid

/-! ### Section 5.1 item (a): binomial ratio expansions -/

private lemma choose_ratio_eq_descFactorial {n s w u : ℕ} (huw : u ≤ w) (hw : w ≤ n)
    (hsn : s ≤ n) (hus : u ≤ s) (hwus : w - u ≤ n - s) :
    ((n - w).choose (s - u) : ℝ) / (n.choose s : ℝ) =
      ((s.descFactorial u : ℝ) * ((n - s).descFactorial (w - u) : ℝ)) /
        (n.descFactorial w : ℝ) := by
  have hchoose_pos : 0 < n.choose s := Nat.choose_pos hsn
  have hdesc_pos : 0 < n.descFactorial w := Nat.descFactorial_pos.mpr hw
  have hnat : (n - w).choose (s - u) * n.descFactorial w =
      n.choose s * (s.descFactorial u * (n - s).descFactorial (w - u)) := by
    have hpos : 0 < (n - w).factorial * s.factorial * (n - s).factorial := by positivity
    apply Nat.mul_right_cancel hpos
    have h1 : (n - w).choose (s - u) * (s - u).factorial * (n - w - (s - u)).factorial =
        (n - w).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    have h2 : n.choose s * s.factorial * (n - s).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hsn
    have h3 : (n - w).factorial * n.descFactorial w = n.factorial :=
      Nat.factorial_mul_descFactorial hw
    have h4 : (s - u).factorial * s.descFactorial u = s.factorial :=
      Nat.factorial_mul_descFactorial hus
    have h5 : (n - s - (w - u)).factorial * (n - s).descFactorial (w - u) = (n - s).factorial :=
      Nat.factorial_mul_descFactorial hwus
    have hsub : n - w - (s - u) = n - s - (w - u) := by omega
    rw [hsub] at h1
    calc
      (n - w).choose (s - u) * n.descFactorial w *
          ((n - w).factorial * s.factorial * (n - s).factorial)
          = (n - w).choose (s - u) * ((n - w).factorial * n.descFactorial w) *
              (s.factorial * (n - s).factorial) := by ring
      _ = (n - w).choose (s - u) * n.factorial *
            (((s - u).factorial * s.descFactorial u) *
              ((n - s - (w - u)).factorial * (n - s).descFactorial (w - u))) := by
          rw [h3, ← h4, ← h5]
      _ = ((n - w).choose (s - u) * (s - u).factorial * (n - s - (w - u)).factorial) *
            n.factorial * (s.descFactorial u * (n - s).descFactorial (w - u)) := by ring
      _ = (n - w).factorial * (n.choose s * s.factorial * (n - s).factorial) *
            (s.descFactorial u * (n - s).descFactorial (w - u)) := by rw [h1, h2]
      _ = n.choose s * (s.descFactorial u * (n - s).descFactorial (w - u)) *
            ((n - w).factorial * s.factorial * (n - s).factorial) := by ring
  have hreal : ((n - w).choose (s - u) : ℝ) * (n.descFactorial w : ℝ) =
      (n.choose s : ℝ) * ((s.descFactorial u : ℝ) * ((n - s).descFactorial (w - u) : ℝ)) := by
    exact_mod_cast hnat
  have h1 : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have h2 : (n.descFactorial w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdesc_pos.ne'
  field_simp [h1, h2]
  linarith

private lemma choose_ratio_eq_descFactorial_of_ge {n s w u : ℕ} (hwu : w ≤ u) (hus : u ≤ s)
    (hsn : s ≤ n) :
    ((n - w).choose (s - u) : ℝ) / (n.choose s : ℝ) =
      (s.descFactorial u : ℝ) /
        (((n - s + (u - w)).descFactorial (u - w) : ℝ) * (n.descFactorial w : ℝ)) := by
  have hw : w ≤ n := by omega
  have hchoose_pos : 0 < n.choose s := Nat.choose_pos hsn
  have hdesc1_pos : 0 < (n - s + (u - w)).descFactorial (u - w) :=
    Nat.descFactorial_pos.mpr (by omega)
  have hdesc2_pos : 0 < n.descFactorial w := Nat.descFactorial_pos.mpr hw
  have hnat : (n - w).choose (s - u) *
      ((n - s + (u - w)).descFactorial (u - w) * n.descFactorial w) =
      n.choose s * s.descFactorial u := by
    have hpos : 0 < (n - w).factorial * s.factorial * (n - s).factorial := by positivity
    apply Nat.mul_right_cancel hpos
    have h1 : (n - w).choose (s - u) * (s - u).factorial * (n - w - (s - u)).factorial =
        (n - w).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    have h2 : n.choose s * s.factorial * (n - s).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hsn
    have h3 : (n - w).factorial * n.descFactorial w = n.factorial :=
      Nat.factorial_mul_descFactorial hw
    have h4 : (s - u).factorial * s.descFactorial u = s.factorial :=
      Nat.factorial_mul_descFactorial hus
    have h5 : (n - s).factorial * (n - s + (u - w)).descFactorial (u - w) =
        (n - s + (u - w)).factorial := by
      have hsub : n - s + (u - w) - (u - w) = n - s := by omega
      simpa [hsub] using Nat.factorial_mul_descFactorial (n := n - s + (u - w)) (k := u - w)
        (by omega)
    have hsub : n - w - (s - u) = n - s + (u - w) := by omega
    rw [hsub] at h1
    calc
      (n - w).choose (s - u) *
          ((n - s + (u - w)).descFactorial (u - w) * n.descFactorial w) *
          ((n - w).factorial * s.factorial * (n - s).factorial)
          = (n - w).choose (s - u) * ((n - w).factorial * n.descFactorial w) *
              s.factorial * ((n - s).factorial *
                (n - s + (u - w)).descFactorial (u - w)) := by ring
      _ = (n - w).choose (s - u) * n.factorial *
            ((s - u).factorial * s.descFactorial u) *
            (n - s + (u - w)).factorial := by rw [h3, ← h4, h5]
      _ = ((n - w).choose (s - u) * (s - u).factorial * (n - s + (u - w)).factorial) *
            n.factorial * s.descFactorial u := by ring
      _ = (n - w).factorial * (n.choose s * s.factorial * (n - s).factorial) *
            s.descFactorial u := by rw [h1, h2]
      _ = n.choose s * s.descFactorial u *
            ((n - w).factorial * s.factorial * (n - s).factorial) := by ring
  have hreal : ((n - w).choose (s - u) : ℝ) *
      (((n - s + (u - w)).descFactorial (u - w) : ℝ) * (n.descFactorial w : ℝ)) =
      (n.choose s : ℝ) * (s.descFactorial u : ℝ) := by
    exact_mod_cast hnat
  have h1 : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have h2 : (((n - s + (u - w)).descFactorial (u - w) : ℝ) * (n.descFactorial w : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hdesc1_pos.ne') (Nat.cast_ne_zero.mpr hdesc2_pos.ne')
  field_simp [h1, h2]
  linarith

private lemma eventually_binomial_bounds (u w : ℕ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {s : ℕ → ℕ} (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n : ℕ in atTop, w ≤ n ∧ s n ≤ n ∧ u ≤ s n ∧ w - u ≤ n - s n := by
  have hs_ratio : (fun n : ℕ ↦ (s n : ℝ) / n - lam) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
    refine (isBigO_div_nat_of_isBigO_one hs).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have hs_tend := tendsto_of_sub_isBigO_inv hs_ratio
  have hlow : ∀ᶠ n : ℕ in atTop, lam / 2 < (s n : ℝ) / n :=
    hs_tend.eventually (lt_mem_nhds (by linarith))
  have hhigh : ∀ᶠ n : ℕ in atTop, (s n : ℝ) / n < (1 + lam) / 2 :=
    hs_tend.eventually (gt_mem_nhds (by linarith))
  have hn_u : ∀ᶠ n : ℕ in atTop, (u : ℝ) ≤ (lam / 2) * (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < lam / 2)).eventually_ge_atTop (u : ℝ)
  have hn_wu : ∀ᶠ n : ℕ in atTop, ((w - u : ℕ) : ℝ) ≤ ((1 - lam) / 2) * (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by linarith : 0 < (1 - lam) / 2)).eventually_ge_atTop ((w - u : ℕ) : ℝ)
  filter_upwards [eventually_ge_atTop (max w 1), hlow, hhigh, hn_u, hn_wu]
    with n hnw hlo hhi hnu hnwu
  have hn1 : 1 ≤ n := le_of_max_le_right hnw
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsn_gt : (lam / 2) * (n : ℝ) < (s n : ℝ) := (lt_div_iff₀ hn_pos).mp hlo
  have hsn_lt : (s n : ℝ) < ((1 + lam) / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hhi
  have hus_real : (u : ℝ) < (s n : ℝ) := lt_of_le_of_lt hnu hsn_gt
  have hsn_le_n : s n ≤ n := by
    have : (s n : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this.le
  have hwus_real : ((w - u : ℕ) : ℝ) < ((n - s n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hsn_le_n]
    nlinarith
  exact ⟨le_of_max_le_left hnw, hsn_le_n, by exact_mod_cast hus_real.le,
    by exact_mod_cast hwus_real.le⟩

/-- For fixed $u \le w$ and $s(n) = \lambda n + O(1)$ with $0 < \lambda < 1$, the binomial ratio
satisfies $\binom{n - w}{s(n) - u} / \binom{n}{s(n)} = \lambda^u (1 - \lambda)^{w - u} + O(1/n)$.
-/
theorem choose_div_choose_isBigO_inv {u w : ℕ} (huw : u ≤ w) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (((n - w).choose (s n - u) : ℝ) / (n.choose (s n) : ℝ)) -
        lam ^ u * (1 - lam) ^ (w - u)) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hev := eventually_binomial_bounds u w hlam0 hlam1 hs
  have hns : (fun n : ℕ ↦ ((n - s n : ℕ) : ℝ) - (1 - lam) * n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine hs.neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev] with n ⟨_, hsn, _, _⟩
    rw [Nat.cast_sub hsn]
    ring
  have hnum := mul_sub_mul_isBigO_inv
    (descFactorial_seq_div_pow_isBigO_inv u hlam0 hs)
    (descFactorial_seq_div_pow_isBigO_inv (w - u) (by linarith) hns)
  have hquot := div_sub_div_isBigO_inv zero_lt_one hnum (descFactorial_div_pow_sub_one_isBigO_inv w)
  refine hquot.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev, eventually_ge_atTop 1] with n ⟨hw, hsn, hus, hwus⟩ hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_w : (n : ℝ) ^ w = (n : ℝ) ^ u * (n : ℝ) ^ (w - u) := by
    rw [← pow_add, Nat.add_sub_of_le huw]
  rw [choose_ratio_eq_descFactorial huw hw hsn hus hwus, div_one, hpow_w]
  have hdesc_ne : (n.descFactorial w : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hw).ne'
  have hnu_ne : (n : ℝ) ^ u ≠ 0 := by positivity
  have hnwu_ne : (n : ℝ) ^ (w - u) ≠ 0 := by positivity
  field_simp [hdesc_ne, hnu_ne, hnwu_ne]

/-- Unrestricted integer-power form of the binomial ratio expansion (Section 5.1, item (a)):
for arbitrary $u, w \in \mathbb{N}$ (without requiring $u \le w$) and $s(n) = \lambda n + O(1)$
with $0 < \lambda < 1$,
$\binom{n - w}{s(n) - u} / \binom{n}{s(n)} = \lambda^u (1 - \lambda)^{w - u} + O(1/n)$. -/
theorem choose_div_choose_zpow_isBigO_inv (u w : ℕ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (((n - w).choose (s n - u) : ℝ) / (n.choose (s n) : ℝ)) -
        lam ^ u * (1 - lam) ^ ((w : ℤ) - u)) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  by_cases huw : u ≤ w
  · have hzpow : (1 - lam) ^ ((w : ℤ) - u) = (1 - lam) ^ (w - u) := by
      have hsub : ((w : ℤ) - (u : ℤ)) = ((w - u : ℕ) : ℤ) := by omega
      rw [hsub, zpow_natCast]
    simpa only [hzpow] using choose_div_choose_isBigO_inv huw hlam0 hlam1 hs
  · have hwu : w ≤ u := by omega
    have hev := eventually_binomial_bounds u w hlam0 hlam1 hs
    have hns : (fun n : ℕ ↦ ((n - s n + (u - w) : ℕ) : ℝ) - (1 - lam) * n) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine (hs.neg_left.add (isBigO_const_one ℝ ((u - w : ℕ) : ℝ) atTop)).congr' ?_
        EventuallyEq.rfl
      filter_upwards [hev] with n ⟨_, hsn, _, _⟩
      rw [Nat.cast_add, Nat.cast_sub hsn]
      ring
    have hden := mul_sub_mul_isBigO_inv
      (descFactorial_seq_div_pow_isBigO_inv (u - w) (by linarith) hns)
      (descFactorial_div_pow_sub_one_isBigO_inv w)
    have h1mlam_pos : 0 < (1 - lam) ^ (u - w) * 1 := by
      have : 0 < 1 - lam := by linarith
      positivity
    have hquot := div_sub_div_isBigO_inv h1mlam_pos
      (descFactorial_seq_div_pow_isBigO_inv u hlam0 hs) hden
    have hlim_eq : lam ^ u / ((1 - lam) ^ (u - w) * 1) =
        lam ^ u * (1 - lam) ^ ((w : ℤ) - u) := by
      have hsub : ((w : ℤ) - (u : ℤ)) = -((u - w : ℕ) : ℤ) := by omega
      rw [mul_one, hsub, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [hlim_eq] at hquot
    refine hquot.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev, eventually_ge_atTop 1] with n ⟨hw, hsn, hus, _⟩ hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow_u : (n : ℝ) ^ u = (n : ℝ) ^ (u - w) * (n : ℝ) ^ w := by
      rw [← pow_add, Nat.sub_add_cancel hwu]
    rw [choose_ratio_eq_descFactorial_of_ge hwu hus hsn, hpow_u]
    have hd1_ne : ((n - s n + (u - w)).descFactorial (u - w) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
    have hd2_ne : (n.descFactorial w : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr hw).ne'
    have hnuw_ne : (n : ℝ) ^ (u - w) ≠ 0 := by positivity
    have hnw_ne : (n : ℝ) ^ w ≠ 0 := by positivity
    field_simp [hd1_ne, hd2_ne, hnuw_ne, hnw_ne]

/-- Guarded `intChoose` form of the binomial ratio expansion for $u \le w$ and
$s(n) = \lambda n + O(1)$ with $0 < \lambda < 1$. -/
theorem intChoose_div_choose_isBigO_inv {u w : ℕ} (huw : u ≤ w) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ ((intChoose ((n : ℤ) - w) ((s n : ℤ) - u) : ℝ) / (n.choose (s n) : ℝ)) -
        lam ^ u * (1 - lam) ^ (w - u)) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hev := eventually_binomial_bounds u w hlam0 hlam1 hs
  refine (choose_div_choose_isBigO_inv huw hlam0 hlam1 hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with n ⟨hw, _, hus, _⟩
  have h1 : ((n : ℤ) - (w : ℤ)) = ((n - w : ℕ) : ℤ) := by omega
  have h2 : ((s n : ℤ) - (u : ℤ)) = ((s n - u : ℕ) : ℤ) := by omega
  rw [h1, h2, intChoose_natCast]

/-- Unrestricted guarded `intChoose` form of the binomial ratio expansion (Section 5.1, item (a)):
for arbitrary $u, w \in \mathbb{N}$ and $s(n) = \lambda n + O(1)$ with $0 < \lambda < 1$,
`intChoose (n - w) (s n - u) / n.choose (s n) = lam^u * (1 - lam)^(w - u) + O(1/n)`. -/
theorem intChoose_div_choose_zpow_isBigO_inv (u w : ℕ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ ((intChoose ((n : ℤ) - w) ((s n : ℤ) - u) : ℝ) / (n.choose (s n) : ℝ)) -
        lam ^ u * (1 - lam) ^ ((w : ℤ) - u)) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hev := eventually_binomial_bounds u w hlam0 hlam1 hs
  refine (choose_div_choose_zpow_isBigO_inv u w hlam0 hlam1 hs).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with n ⟨hw, _, hus, _⟩
  have h1 : ((n : ℤ) - (w : ℤ)) = ((n - w : ℕ) : ℤ) := by omega
  have h2 : ((s n : ℤ) - (u : ℤ)) = ((s n - u : ℕ) : ℤ) := by omega
  rw [h1, h2, intChoose_natCast]

/-- Limit form $\binom{n - w}{s(n) - u} / \binom{n}{s(n)} \to \lambda^u (1 - \lambda)^{w - u}$ for
$u \le w$ and $s(n) = \lambda n + O(1)$ with $0 < \lambda < 1$. -/
theorem choose_div_choose_tendsto {u w : ℕ} (huw : u ≤ w) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦ ((n - w).choose (s n - u) : ℝ) / (n.choose (s n) : ℝ))
      atTop (nhds (lam ^ u * (1 - lam) ^ (w - u))) :=
  tendsto_of_sub_isBigO_inv (choose_div_choose_isBigO_inv huw hlam0 hlam1 hs)

/-- Unrestricted limit form for arbitrary $u, w \in \mathbb{N}$ and $s(n) = \lambda n + O(1)$ with
$0 < \lambda < 1$: `intChoose (n - w) (s n - u) / n.choose (s n) → lam^u * (1 - lam)^(w - u)`. -/
theorem intChoose_div_choose_zpow_tendsto (u w : ℕ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦ (intChoose ((n : ℤ) - w) ((s n : ℤ) - u) : ℝ) / (n.choose (s n) : ℝ))
      atTop (nhds (lam ^ u * (1 - lam) ^ ((w : ℤ) - u))) :=
  tendsto_of_sub_isBigO_inv (intChoose_div_choose_zpow_isBigO_inv u w hlam0 hlam1 hs)

/-! ### Subset-family polynomial asymptotics and Section 5.1 item (b) -/

/-- Polynomial expansion $\binom{n}{d} / (n^d / d!) - 1 = O(1/n)$ as $n \to \infty$ for fixed
$d \in \mathbb{N}$. -/
theorem choose_div_pow_isBigO_inv (d : ℕ) :
    (fun n : ℕ ↦ (n.choose d : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ)) - 1) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  refine (descFactorial_div_pow_sub_one_isBigO_inv d).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  have hnd : d ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnd_ne : (n : ℝ) ^ d ≠ 0 := by positivity
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  have hnat : n.choose d * d.factorial = n.descFactorial d := by
    have hpos : 0 < (n - d).factorial := Nat.factorial_pos _
    apply Nat.mul_right_cancel hpos
    rw [Nat.choose_mul_factorial_mul_factorial hnd, mul_comm (n.descFactorial d),
      Nat.factorial_mul_descFactorial hnd]
  have hreal : (n.choose d : ℝ) * (d.factorial : ℝ) = (n.descFactorial d : ℝ) := by
    exact_mod_cast hnat
  congr 1
  field_simp [hnd_ne, hdf_ne]
  linarith

/-- Ratio limit $\binom{n}{d} / (n^d / d!) \to 1$ as $n \to \infty$. -/
theorem choose_div_pow_tendsto_one (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose d : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ))) atTop (nhds 1) :=
  tendsto_of_sub_isBigO_inv (choose_div_pow_isBigO_inv d)

/-- Polynomial expansion $|\mathcal{P}_n^d| / (n^d / d!) - 1 = O(1/n)$ as $n \to \infty$. -/
theorem subsetsOfCard_card_div_pow_isBigO_inv (d : ℕ) :
    (fun n : ℕ ↦ ((subsetsOfCard n d).card : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ)) - 1) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  simpa [card_subsetsOfCard] using choose_div_pow_isBigO_inv d

private lemma nat_choose_le_pow (n j : ℕ) : n.choose j ≤ n ^ j := by
  by_cases hjn : j ≤ n
  · have hnat : n.choose j * j.factorial = n.descFactorial j := by
      have hpos : 0 < (n - j).factorial := Nat.factorial_pos _
      apply Nat.mul_right_cancel hpos
      rw [Nat.choose_mul_factorial_mul_factorial hjn, mul_comm (n.descFactorial j),
        Nat.factorial_mul_descFactorial hjn]
    have hle1 : n.choose j ≤ n.choose j * j.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
    exact le_trans (hnat ▸ hle1) (Nat.descFactorial_le_pow n j)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Polynomial expansion $|\mathcal{P}_n^{\le d}| / (n^d / d!) - 1 = O(1/n)$ as $n \to \infty$ for
fixed $d \ge 1$. -/
theorem subsetsLeCard_card_div_pow_isBigO_inv {d : ℕ} (hd : 1 ≤ d) :
    (fun n : ℕ ↦ ((subsetsLeCard n d).card : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ)) - 1) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hlower :
      (fun n : ℕ ↦ (d.factorial : ℝ) *
        (∑ j ∈ Finset.range d, (n.choose j : ℝ)) / (n : ℝ) ^ d) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
    refine IsBigO.of_bound ((d.factorial : ℝ) * (d : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsum_le : ∑ j ∈ Finset.range d, (n.choose j : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (d - 1) := by
      calc
        ∑ j ∈ Finset.range d, (n.choose j : ℝ)
            ≤ ∑ _j ∈ Finset.range d, (n : ℝ) ^ (d - 1) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjd : j ≤ d - 1 := by
                have := Finset.mem_range.mp hj
                omega
              have hcj : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by
                exact_mod_cast nat_choose_le_pow n j
              exact le_trans hcj (pow_le_pow_right₀ h1n hjd)
        _ = (d : ℝ) * (n : ℝ) ^ (d - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hpow_d : (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [hpow_d]
    have hnd1_pos : (0 : ℝ) < (n : ℝ) ^ (d - 1) := by positivity
    calc
      (d.factorial : ℝ) * (∑ j ∈ Finset.range d, (n.choose j : ℝ)) /
          ((n : ℝ) ^ (d - 1) * (n : ℝ))
          ≤ (d.factorial : ℝ) * ((d : ℝ) * (n : ℝ) ^ (d - 1)) /
              ((n : ℝ) ^ (d - 1) * (n : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((d.factorial : ℝ) * (d : ℝ)) * ((1 : ℝ) / n) := by
            field_simp [hnd1_pos.ne', hn_pos.ne']
  refine ((choose_div_pow_isBigO_inv d).add hlower).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnd_ne : (n : ℝ) ^ d ≠ 0 := by positivity
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [card_subsetsLeCard, Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum]
  field_simp [hnd_ne, hdf_ne]
  ring

/-- Ratio limit $|\mathcal{P}_n^{\le d}| / (n^d / d!) \to 1$ as $n \to \infty$ for $d \ge 1$. -/
theorem subsetsLeCard_card_div_tendsto_one {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ ((subsetsLeCard n d).card : ℝ) / ((n : ℝ) ^ d / (d.factorial : ℝ)))
      atTop (nhds 1) :=
  tendsto_of_sub_isBigO_inv (subsetsLeCard_card_div_pow_isBigO_inv hd)

/-- Leading asymptotic coefficient $c_{l,m,p}$ of the unordered pair count $Q(n, l, m, p)$, equal
to $1 / (2 p! ((m - p)!)^2)$ when $m = l$ and $1 / (p! (m - p)! (l - p)!)$ when $m \ne l$. -/
noncomputable def pairProfileAsympCoeff (l m p : ℕ) : ℝ :=
  if m = l then 1 / (2 * (p.factorial : ℝ) * ((m - p).factorial : ℝ) ^ 2)
  else 1 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ) * ((l - p).factorial : ℝ))

lemma pairProfileAsympCoeff_def (l m p : ℕ) :
    pairProfileAsympCoeff l m p =
      if m = l then 1 / (2 * (p.factorial : ℝ) * ((m - p).factorial : ℝ) ^ 2)
      else 1 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ) * ((l - p).factorial : ℝ)) := by rfl

@[simp, grind =]
lemma pairProfileAsympCoeff_diag (m p : ℕ) :
    pairProfileAsympCoeff m m p = 1 / (2 * (p.factorial : ℝ) * ((m - p).factorial : ℝ) ^ 2) := by
  simp [pairProfileAsympCoeff]

@[simp, grind =]
lemma pairProfileAsympCoeff_of_ne {l m p : ℕ} (h : m ≠ l) :
    pairProfileAsympCoeff l m p =
      1 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ) * ((l - p).factorial : ℝ)) := by
  simp [pairProfileAsympCoeff, h]

/-- Positivity of the asymptotic coefficient $c_{l,m,p}$ for all $l, m, p \in \mathbb{N}$. -/
lemma pairProfileAsympCoeff_pos (l m p : ℕ) : 0 < pairProfileAsympCoeff l m p := by
  rw [pairProfileAsympCoeff_def]
  split_ifs <;> positivity

/-- Asymptotic expansion $Q(n, l, m, p) / (c_{l,m,p} n^{l+m-p}) - 1 = O(1/n)$ for fixed
$p \le m \le l$ with $p < l$. -/
theorem pairProfileCount_div_isBigO_inv {l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l) (hpl : p < l) :
    (fun n : ℕ ↦
        (pairProfileCount n l m p : ℝ) /
          (pairProfileAsympCoeff l m p * (n : ℝ) ^ (l + m - p)) - 1) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  refine (descFactorial_div_pow_sub_one_isBigO_inv (l + m - p)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max (l + m - p) 1)] with n hn
  have hnk : l + m - p ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ^ (l + m - p) ≠ 0 := by positivity
  have hsum_k : p + (m - p) + (l - p) = l + m - p := by omega
  have hmult_nat :
      fourMultinomial n p (m - p) (l - p) *
        (p.factorial * (m - p).factorial * (l - p).factorial) =
      n.descFactorial (l + m - p) := by
    have hpos : 0 < (n - (l + m - p)).factorial := Nat.factorial_pos _
    apply Nat.mul_right_cancel hpos
    have hsub : n - p - (m - p) - (l - p) = n - (l + m - p) := by omega
    have hf1 := fourMultinomial_mul_factorials (n := n) (p := p) (a := m - p) (b := l - p)
      (by omega)
    rw [hsub, ← mul_assoc] at hf1
    have hf2 := Nat.factorial_mul_descFactorial hnk
    linarith
  have hmult_real :
      (fourMultinomial n p (m - p) (l - p) : ℝ) *
        ((p.factorial : ℝ) * ((m - p).factorial : ℝ) * ((l - p).factorial : ℝ)) =
      (n.descFactorial (l + m - p) : ℝ) := by
    exact_mod_cast hmult_nat
  have hpf : (p.factorial : ℝ) ≠ 0 := by positivity
  have hmpf : ((m - p).factorial : ℝ) ≠ 0 := by positivity
  have hlpf : ((l - p).factorial : ℝ) ≠ 0 := by positivity
  rw [pairProfileCount_cast_real hml hpl]
  rcases lt_or_eq_of_le hml with hlt | rfl
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), pairProfileAsympCoeff_of_ne hlt.ne]
    congr 1
    field_simp [hn_ne, hpf, hmpf, hlpf]
    linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl m h).elim), pairProfileAsympCoeff_diag]
    congr 1
    field_simp [hn_ne, hpf, hmpf]
    linarith

/-- Ratio limit $Q(n, l, m, p) / (c_{l,m,p} n^{l+m-p}) \to 1$ as $n \to \infty$ for fixed
$p \le m \le l$ with $p < l$. -/
theorem pairProfileCount_div_tendsto_one {l m p : ℕ} (hpm : p ≤ m) (hml : m ≤ l) (hpl : p < l) :
    Tendsto (fun n : ℕ ↦
        (pairProfileCount n l m p : ℝ) /
          (pairProfileAsympCoeff l m p * (n : ℝ) ^ (l + m - p)))
      atTop (nhds 1) :=
  tendsto_of_sub_isBigO_inv (pairProfileCount_div_isBigO_inv hpm hml hpl)

/-! ### Quantitative Stirling and `(1 - 1/d)^d` / `(d / (d + 1))^d` bounds (Sections 5.2–5.3) -/

/-- Non-asymptotic Robbins bound on the logarithm of Stirling's sequence: for all $d \ne 0$,
$0 \le \log(\mathrm{stirlingSeq}(d)) - \frac{1}{2} \log \pi \le \frac{1}{12 d}$. -/
theorem abs_log_stirlingSeq_sub_le {d : ℕ} (hd : d ≠ 0) :
    |Real.log (Stirling.stirlingSeq d) - (1 / 2 : ℝ) * Real.log Real.pi| ≤
      1 / (12 * (d : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlog_sqrt : Real.log (Real.sqrt Real.pi) = (1 / 2 : ℝ) * Real.log Real.pi := by
    rw [Real.log_sqrt Real.pi_pos.le]
    ring
  have hlo : 0 ≤ Real.log (Stirling.stirlingSeq d) - (1 / 2 : ℝ) * Real.log Real.pi := by
    rw [← hlog_sqrt, sub_nonneg]
    exact Real.log_le_log hsqrt_pos (Stirling.sqrt_pi_le_stirlingSeq hd)
  have htel : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq d) - Real.log (Stirling.stirlingSeq (d + m)) ≤
        1 / (12 * (d : ℝ)) - 1 / (12 * ((d + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hk_pos : (0 : ℝ) < ((d + m : ℕ) : ℝ) := by
        have : 0 < d + m := by omega
        positivity
      have hk1_pos : (0 : ℝ) < ((d + m + 1 : ℕ) : ℝ) := by positivity
      have hstep := Stirling.log_stirlingSeq_sdiff_le (d + m)
      have hfrac : 1 / (12 * ((d + m : ℕ) : ℝ) * (((d + m : ℕ) : ℝ) + 1)) =
          1 / (12 * ((d + m : ℕ) : ℝ)) - 1 / (12 * ((d + m + 1 : ℕ) : ℝ)) := by
        have hcast : ((d + m + 1 : ℕ) : ℝ) = ((d + m : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [hk_pos.ne', (by positivity : (((d + m : ℕ) : ℝ) + 1) ≠ 0)]
        ring
      rw [hfrac] at hstep
      have hadd : d + (m + 1) = d + m + 1 := by omega
      rw [hadd]
      linarith
  have hlim : Tendsto
      (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq d) - Real.log (Stirling.stirlingSeq (d + m)))
      atTop (nhds (Real.log (Stirling.stirlingSeq d) - Real.log (Real.sqrt Real.pi))) := by
    have hseq : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (d + m)) atTop
        (nhds (Real.sqrt Real.pi)) :=
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat d)).congr
        fun m ↦ by simp [Nat.add_comm]
    have hlog_seq : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (d + m))) atTop
        (nhds (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log hsqrt_pos.ne').tendsto.comp hseq
    exact tendsto_const_nhds.sub hlog_seq
  have hup_sqrt :
      Real.log (Stirling.stirlingSeq d) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (d : ℝ)) := by
    refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
    have hnn : 0 ≤ 1 / (12 * ((d + m : ℕ) : ℝ)) := by positivity
    linarith [htel m]
  rw [abs_of_nonneg hlo]
  linarith [hlog_sqrt]

private lemma log_factorial_sub_eq_log_stirlingSeq {d : ℕ} (hd : d ≠ 0) :
    Real.log (d.factorial : ℝ) -
        ((d : ℝ) * Real.log (d : ℝ) - (d : ℝ) +
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * (d : ℝ))) =
      Real.log (Stirling.stirlingSeq d) - (1 / 2 : ℝ) * Real.log Real.pi := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hform := Stirling.log_stirlingSeq_formula d
  have hlog_div : Real.log ((d : ℝ) / Real.exp 1) = Real.log (d : ℝ) - 1 := by
    rw [Real.log_div hd_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_2pid :
      Real.log (2 * Real.pi * (d : ℝ)) = Real.log (2 * (d : ℝ)) + Real.log Real.pi := by
    rw [show 2 * Real.pi * (d : ℝ) = (2 * (d : ℝ)) * Real.pi by ring,
      Real.log_mul (by positivity) hpi_pos.ne']
  rw [hform, hlog_div, hlog_2pid]
  ring

/-- Natural-logarithm Stirling expansion with $O(1/d)$ remainder:
$\log(d!) = d \log d - d + \frac{1}{2} \log(2\pi d) + O(1/d)$ as $d \to \infty$. -/
theorem isBigO_log_factorial_sub :
    (fun d : ℕ ↦
        Real.log (d.factorial : ℝ) -
          ((d : ℝ) * Real.log (d : ℝ) - (d : ℝ) +
            (1 / 2 : ℝ) * Real.log (2 * Real.pi * (d : ℝ)))) =O[atTop]
      (fun d : ℕ ↦ (1 : ℝ) / d) := by
  refine IsBigO.of_bound (1 / 12 : ℝ) ?_
  filter_upwards [eventually_ge_atTop 1] with d hd1
  have hd0 : d ≠ 0 := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [log_factorial_sub_eq_log_stirlingSeq hd0, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)]
  calc
    |Real.log (Stirling.stirlingSeq d) - (1 / 2 : ℝ) * Real.log Real.pi|
        ≤ 1 / (12 * (d : ℝ)) := abs_log_stirlingSeq_sub_le hd0
    _ = (1 / 12 : ℝ) * ((1 : ℝ) / d) := by ring

/-- Base-2 Stirling expansion with $O(1/d)$ remainder:
$\log_2(d!) = d \log_2(d / e) + \frac{1}{2} \log_2(2\pi d) + O(1/d)$ as $d \to \infty$. -/
theorem isBigO_logb2_factorial_sub :
    (fun d : ℕ ↦
        Real.logb 2 (d.factorial : ℝ) -
          ((d : ℝ) * Real.logb 2 ((d : ℝ) / Real.exp 1) +
            (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * (d : ℝ)))) =O[atTop]
      (fun d : ℕ ↦ (1 : ℝ) / d) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  refine (isBigO_log_factorial_sub.const_mul_left (1 / Real.log 2)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  simp only [Real.logb]
  rw [Real.log_div hd_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  field_simp [hlog2]

/-- Base-2 Stirling expansion for $(d - 1)!$ with $O(1/d)$ remainder:
$\log_2((d - 1)!) = d \log_2(d / e) + \frac{1}{2} \log_2(2\pi / d) + O(1/d)$ as $d \to \infty$.
-/
theorem isBigO_logb2_pred_factorial_sub :
    (fun d : ℕ ↦
        Real.logb 2 ((d - 1).factorial : ℝ) -
          ((d : ℝ) * Real.logb 2 ((d : ℝ) / Real.exp 1) +
            (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / (d : ℝ)))) =O[atTop]
      (fun d : ℕ ↦ (1 : ℝ) / d) := by
  refine isBigO_logb2_factorial_sub.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hfac : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    rcases d with _ | k
    · omega
    · simp [Nat.factorial_succ]
  have hlog_fac : Real.logb 2 (d.factorial : ℝ) =
      Real.logb 2 (d : ℝ) + Real.logb 2 ((d - 1).factorial : ℝ) := by
    rw [hfac, Real.logb_mul hd_pos.ne' (by positivity)]
  have hlog_mul : Real.logb 2 (2 * Real.pi * (d : ℝ)) =
      Real.logb 2 (2 * Real.pi) + Real.logb 2 (d : ℝ) :=
    Real.logb_mul hpi_pos.ne' hd_pos.ne'
  have hlog_div : Real.logb 2 (2 * Real.pi / (d : ℝ)) =
      Real.logb 2 (2 * Real.pi) - Real.logb 2 (d : ℝ) :=
    Real.logb_div hpi_pos.ne' hd_pos.ne'
  rw [hlog_fac, hlog_mul, hlog_div]
  ring

/-- Quantitative $O(1/d)$ convergence of $(1 - 1/d)^d$ to $e^{-1}$ as $d \to \infty$. -/
theorem isBigO_one_sub_inv_pow_sub_exp_neg_one :
    (fun d : ℕ ↦ (1 - (1 : ℝ) / d) ^ d - Real.exp (-1)) =O[atTop]
      (fun d : ℕ ↦ (1 : ℝ) / d) := by
  refine IsBigO.of_bound (2 * Real.exp (-1)) ?_
  filter_upwards [eventually_ge_atTop 2] with d hd2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  let x : ℝ := (1 : ℝ) / d
  have hx_pos : 0 < x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ hd_pos (by norm_num)]
    linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hlog_up : Real.log (1 - x) ≤ -x := by
    have h := Real.log_le_sub_one_of_pos h1x_pos
    linarith
  have hlog_lo : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
    have hinv_pos : 0 < 1 / (1 - x) := div_pos zero_lt_one h1x_pos
    have h := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_div one_ne_zero h1x_pos.ne', Real.log_one, zero_sub] at h
    have hfrac : 1 / (1 - x) - 1 = x + x ^ 2 / (1 - x) := by
      field_simp [h1x_pos.ne']
      ring
    have hsq : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ h1x_pos]
      have hx2_nn : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    linarith
  have hdx : (d : ℝ) * x = 1 := by
    dsimp only [x]
    field_simp [hd_pos.ne']
  have hd_up : (d : ℝ) * Real.log (1 - x) ≤ -1 := by
    have := mul_le_mul_of_nonneg_left hlog_up hd_pos.le
    linarith
  have hd_lo : -1 - 2 * x ≤ (d : ℝ) * Real.log (1 - x) := by
    have := mul_le_mul_of_nonneg_left hlog_lo hd_pos.le
    have hdx2 : (d : ℝ) * (2 * x ^ 2) = 2 * x := by
      calc
        (d : ℝ) * (2 * x ^ 2) = 2 * ((d : ℝ) * x) * x := by ring
        _ = 2 * x := by rw [hdx, mul_one]
    linarith
  have hpow_eq : (1 - x) ^ d = Real.exp ((d : ℝ) * Real.log (1 - x)) := by
    rw [Real.exp_nat_mul, Real.exp_log h1x_pos]
  have hpow_le : (1 - x) ^ d ≤ Real.exp (-1) := by
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr hd_up
  have hpow_ge : Real.exp (-1) * (1 - 2 * x) ≤ (1 - x) ^ d := by
    rw [hpow_eq]
    calc
      Real.exp (-1) * (1 - 2 * x)
          ≤ Real.exp (-1) * Real.exp (-2 * x) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-2 * x)])
              (Real.exp_pos _).le
      _ = Real.exp (-1 - 2 * x) := by
            rw [← Real.exp_add]
            congr 1
            ring
      _ ≤ Real.exp ((d : ℝ) * Real.log (1 - x)) := Real.exp_le_exp.mpr hd_lo
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hx_pos.le, abs_of_nonpos (sub_nonpos.mpr hpow_le)]
  dsimp only [x] at hpow_ge
  linarith

/-- Quantitative $O(1/d)$ convergence of $(d / (d + 1))^d$ to $e^{-1}$ as $d \to \infty$. -/
theorem isBigO_div_succ_pow_sub_exp_neg_one :
    (fun d : ℕ ↦ ((d : ℝ) / (d + 1)) ^ d - Real.exp (-1)) =O[atTop]
      (fun d : ℕ ↦ (1 : ℝ) / d) := by
  refine IsBigO.of_bound (2 * Real.exp (-1)) ?_
  filter_upwards [eventually_ge_atTop 2] with d hd2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let x : ℝ := (1 : ℝ) / d
  have hx_pos : 0 < x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ hd_pos (by norm_num)]
    linarith
  have hratio_eq : (d : ℝ) / (d + 1) = 1 / (1 + x) := by
    dsimp only [x]
    field_simp [hd_pos.ne', hd1_pos.ne']
  have h1x_pos : 0 < 1 + x := by positivity
  have hdiv_pos : 0 < 1 / (1 + x) := div_pos zero_lt_one h1x_pos
  have hlog_lo : -x ≤ Real.log (1 / (1 + x)) := by
    rw [Real.log_div one_ne_zero h1x_pos.ne', Real.log_one, zero_sub, neg_le_neg_iff]
    linarith [Real.log_le_sub_one_of_pos h1x_pos]
  have hlog_up : Real.log (1 / (1 + x)) ≤ -x + x ^ 2 := by
    have h := Real.log_le_sub_one_of_pos hdiv_pos
    have hfrac : 1 / (1 + x) - 1 = -x + x ^ 2 / (1 + x) := by
      field_simp [h1x_pos.ne']
      ring
    have hsq : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
    linarith
  have hdx : (d : ℝ) * x = 1 := by
    dsimp only [x]
    field_simp [hd_pos.ne']
  have hd_lo : -1 ≤ (d : ℝ) * Real.log (1 / (1 + x)) := by
    have := mul_le_mul_of_nonneg_left hlog_lo hd_pos.le
    linarith
  have hd_up : (d : ℝ) * Real.log (1 / (1 + x)) ≤ -1 + x := by
    have := mul_le_mul_of_nonneg_left hlog_up hd_pos.le
    have hdx2 : (d : ℝ) * x ^ 2 = x := by
      calc
        (d : ℝ) * x ^ 2 = ((d : ℝ) * x) * x := by ring
        _ = x := by rw [hdx, one_mul]
    linarith
  have hpow_eq : ((d : ℝ) / (d + 1)) ^ d = Real.exp ((d : ℝ) * Real.log (1 / (1 + x))) := by
    rw [hratio_eq, Real.exp_nat_mul, Real.exp_log hdiv_pos]
  have hpow_ge : Real.exp (-1) ≤ ((d : ℝ) / (d + 1)) ^ d := by
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr hd_lo
  have hexp_x_le : Real.exp x ≤ 1 + 2 * x := by
    have h1mx_pos : 0 < 1 - x := by linarith
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    rw [Real.exp_neg] at h1
    have h2 : Real.exp x ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ h1mx_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      rwa [mul_inv_cancel₀ (Real.exp_pos x).ne'] at hmul
    have h3 : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ h1mx_pos]
      nlinarith [sq_nonneg x]
    exact le_trans h2 h3
  have hpow_le : ((d : ℝ) / (d + 1)) ^ d ≤ Real.exp (-1) * (1 + 2 * x) := by
    rw [hpow_eq]
    calc
      Real.exp ((d : ℝ) * Real.log (1 / (1 + x)))
          ≤ Real.exp (-1 + x) := Real.exp_le_exp.mpr hd_up
      _ = Real.exp (-1) * Real.exp x := Real.exp_add (-1) x
      _ ≤ Real.exp (-1) * (1 + 2 * x) :=
        mul_le_mul_of_nonneg_left hexp_x_le (Real.exp_pos _).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hx_pos.le, abs_of_nonneg (sub_nonneg.mpr hpow_ge)]
  dsimp only [x] at hpow_le
  linarith

end Papers.arxiv_2101_06130
