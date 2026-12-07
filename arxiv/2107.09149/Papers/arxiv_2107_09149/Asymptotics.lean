module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09149.IntervalDecomp
public import Papers.arxiv_2107_09149.Recursion
public import Papers.arxiv_2107_09149.Schubert
public import Papers.arxiv_2107_09149.Singularities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics of Partition Intervals, Proof of Theorem 2.3, and Schubert Homology Corollaries

This module completes Section 4 and Section 2 of Azam and Richmond (`arXiv:2107.09149v1`), proving
the asymptotic growth of $C_{k, n}^m$ and $C_{k, n}$, Proposition 4.7 ($\widetilde{B}(k, m) =
B(k, m)$), Equation (4.4), Theorem 2.3 ($A_{k, n} \sim G_k \cdot n^k$), Remark 2.6
($A_{\le k, n} \sim G_k \cdot n^k$), and the asymptotic geometric and homological corollaries for
Schubert varieties in complex Grassmannians $\mathrm{Gr}(k, \mathbb{C}^N)$, under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».isEquivalent_shiftedSumIntervals`,
  `Papers.«arxiv-2107.09149».isEquivalent_shiftedSumIntervals_of_two_le`,
  `Papers.«arxiv-2107.09149».isEquivalent_sumIntervals`,
  `Papers.«arxiv-2107.09149».erratum_not_isEquivalent_shiftedSumIntervals_one_one`:
  asymptotic equivalence $C_{k, n}^m \sim \frac{B(k, m) n^{2k - 1}}{(2k - 1)!}$ whenever
  $k \ge 2$ or $(k = 1 \land m = 0)$, $C_{k, n} \sim \frac{B(k, 0) n^{2k - 1}}{(2k - 1)!}$ for all
  $k \ge 1$, and the parity-obstruction witness at $k = 1, m = 1$.
- `Papers.«arxiv-2107.09149».tildeB_eq_poleResidueB`,
  `Papers.«arxiv-2107.09149».tildeB_eq_poleResidueBRat`,
  `Papers.«arxiv-2107.09149».poleResidueB_zero_right`,
  `Papers.«arxiv-2107.09149».growthConstReal_eq_mul_poleResidueB`:
  Proposition 4.7 ($\widetilde{B}(k, m) = B(k, m)$ for all $k, m \ge 0$) and the bridge from
  $B(k, 0)$ to the Catalan staircase constant $G_k$.
- `Papers.«arxiv-2107.09149».isEquivalent_avgIntervalCard_poleResidueB`,
  `Papers.«arxiv-2107.09149».isEquivalent_avgIntervalCard`,
  `Papers.«arxiv-2107.09149».isEquivalent_avgIntervalCard_three`:
  Equation (4.4), Theorem 2.3 ($A_{k, n} \sim G_k n^k$ for $k \ge 1$), and the worked $k = 3$
  asymptotic $A_{3, n} \sim \frac{49}{6480} n^3$.
- `Papers.«arxiv-2107.09149».isEquivalent_avgIntervalCardLe`,
  `Papers.«arxiv-2107.09149».isEquivalent_avg_schubertCellCount`,
  `Papers.«arxiv-2107.09149».isEquivalent_avg_totalHomologyRank`:
  Remark 2.6 ($A_{\le k, n} \sim G_k n^k$) and its Schubert-variety cell-count and singular
  homology rank asymptotic corollaries in $\mathrm{Gr}(k, \mathbb{C}^{N(n)})$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 2 (pp. 3–5, lines 270–310, 330–337, `\label{T:main2}`, `\label{Rem:At_most_k}`,
  `\label{SS:Grassmannian}`): `isEquivalent_avgIntervalCard`,
  `isEquivalent_avgIntervalCard_three`, `isEquivalent_avgIntervalCardLe`,
  `isEquivalent_avg_schubertCellCount`, `isEquivalent_avg_totalHomologyRank`.
- Section 4 (pp. 10–14, lines 661–665, 691–698, 935–963, `\label{Eq:A_km_calculation}`,
  `\label{P:tildeBkm}`): `isEquivalent_shiftedSumIntervals`, `isEquivalent_sumIntervals`,
  `tildeB_eq_poleResidueB`, `poleResidueB_zero_right`, `isEquivalent_avgIntervalCard_poleResidueB`.

## Formalization notes

- On line 664 of `arXiv:2107.09149v1`, the asymptotic formula
  $C_{k, n}^m \sim \frac{B(k, m) n^{2k - 1}}{(2k - 1)!}$ is written without repeating Proposition
  4.3(2)'s hypothesis $k \ge 2$ (or $m = 0$). For $k = 1$ and $m \ge 1$, every $(m + 1)$-st root
  of unity is a pole of equal order $2$ (`poleOrderAt_singleVarRatFunc_one_root_of_unity`); at
  $k = 1, m = 1$, $C_{1, 2n + 1}^1 = 0$ (`shiftedSumIntervals_one_one_odd`), refuting the
  unstated $k = 1, m = 1$ case (`erratum_not_isEquivalent_shiftedSumIntervals_one_one`). The paper
  only applies this asymptotic at $m = 0$ (`isEquivalent_sumIntervals`, line 697), which holds for
  all $k \ge 1$.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries

namespace Papers.arxiv_2107_09149

/-! ### 1. Asymptotics of $C_{k, n}^m$ and $C_{k, n}$, plus the $k = 1, m = 1$ Parity Witness -/

/-- **Dominant-pole asymptotics of $C_{k, n}^m$**: whenever `2 ≤ k ∨ (k = 1 ∧ m = 0)`,
$$C_{k, n}^m \sim \frac{B(k, m) \cdot n^{2k - 1}}{(2k - 1)!} \quad (n \to \infty).$$ -/
theorem isEquivalent_shiftedSumIntervals {k m : ℕ} (hkm : 2 ≤ k ∨ (k = 1 ∧ m = 0)) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (shiftedSumIntervals k m n : ℝ))
      (fun n : ℕ ↦
        poleResidueB k m * (n : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ))) := by
  have hk : 1 ≤ k := by rcases hkm with h2 | ⟨rfl, _⟩ <;> omega
  have hd : 1 ≤ 2 * k := by omega
  have hdom := (isEquivalent_coeff_of_dominant_pole_one_of_cleared_denom
    (F := singleVarGenSeries ℝ k m)
    (R := singleVarRatFunc ℝ k m)
    (D := singleVarDenPoly ℝ k m)
    (N := singleVarNumPoly ℝ k m)
    (d := 2 * k)
    hd
    (singleVarDenPoly_ne_zero ℝ k m)
    (fun _ hz ↦ norm_eq_one_of_aeval_singleVarDenPoly_eq_zero hz)
    (singleVarDenPoly_mul_singleVarGenSeries ℝ k m)
    (singleVarRatFunc_mul_singleVarDenPoly ℝ k m)
    (poleOrderAt_singleVarRatFunc_one k m)
    (fun _ hz ↦ poleOrderAt_singleVarRatFunc_lt_of_ne_one hkm hz)).2
  refine (hdom.congr_left
    (Filter.Eventually.of_forall fun n ↦ coeff_singleVarGenSeries ℝ k m n)).congr_right
    (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [← poleResidueB_def]

/-- Specialization of `isEquivalent_shiftedSumIntervals` to `2 ≤ k` and arbitrary `m : ℕ`. -/
theorem isEquivalent_shiftedSumIntervals_of_two_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (shiftedSumIntervals k m n : ℝ))
      (fun n : ℕ ↦
        poleResidueB k m * (n : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ))) :=
  isEquivalent_shiftedSumIntervals (Or.inl hk)

/-- **Asymptotics of $C_{k, n} = C_{k, n}^0$**: for every `1 ≤ k`,
$$C_{k, n} \sim \frac{B(k, 0) \cdot n^{2k - 1}}{(2k - 1)!} \quad (n \to \infty).$$ -/
theorem isEquivalent_sumIntervals {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (sumIntervals k n : ℝ))
      (fun n : ℕ ↦
        poleResidueB k 0 * (n : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ))) := by
  have hkm : 2 ≤ k ∨ (k = 1 ∧ (0 : ℕ) = 0) := by omega
  simpa only [shiftedSumIntervals_zero] using isEquivalent_shiftedSumIntervals hkm

/-- At $k = 1, m = 1$, every odd-indexed coefficient $C_{1, 2n + 1}^1$ vanishes because
$|\lambda| + \lambda_1 = 2\lambda_1$ is even for every $\lambda \in \Lambda(1)$. -/
theorem shiftedSumIntervals_one_one_odd (n : ℕ) :
    shiftedSumIntervals 1 1 (2 * n + 1) = 0 := by
  rw [shiftedSumIntervals_def]
  refine Finset.sum_eq_zero fun lam hlam ↦ ?_
  obtain ⟨hlen, hsum⟩ := mem_shiftedPartitionFinset_iff.mp hlam
  have hcard : lam.card = lam.rowLen 0 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen lam hlen.le, Finset.sum_range_one]
  omega

/-- At $k = 1, m = 1$, the sequence $C_{1, n}^1$ is not asymptotically equivalent to
$\frac{B(1, 1) \cdot n^{2 \cdot 1 - 1}}{(2 \cdot 1 - 1)!} = \frac{n}{4}$, because the poles at
$x = 1$ and $x = -1$ both have order $2$ and cancel on all odd indices $2n + 1$. -/
theorem erratum_not_isEquivalent_shiftedSumIntervals_one_one :
    ¬ Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (shiftedSumIntervals 1 1 n : ℝ))
      (fun n : ℕ ↦
        poleResidueB 1 1 * (n : ℝ) ^ (2 * 1 - 1) / (((2 * 1 - 1).factorial : ℝ))) := by
  intro heq
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(shiftedSumIntervals 1 1 n : ℝ) -
          poleResidueB 1 1 * (n : ℝ) ^ (2 * 1 - 1) / (((2 * 1 - 1).factorial : ℝ))‖ ≤
        (1 / 2 : ℝ) *
          ‖poleResidueB 1 1 * (n : ℝ) ^ (2 * 1 - 1) / (((2 * 1 - 1).factorial : ℝ))‖ :=
    heq.def (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨N, hN⟩ := hbound
  have hodd := hN (2 * N + 1) (by omega)
  rw [shiftedSumIntervals_one_one_odd, Nat.cast_zero, zero_sub, norm_neg] at hodd
  have hB : poleResidueB 1 1 = 1 / 4 := by
    rw [poleResidueB_one_left]; norm_num
  have hv_pos : 0 <
      ‖poleResidueB 1 1 * ((2 * N + 1 : ℕ) : ℝ) ^ (2 * 1 - 1) /
        (((2 * 1 - 1).factorial : ℝ))‖ := by
    rw [hB, show 2 * 1 - 1 = 1 from rfl, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
      Real.norm_eq_abs, abs_of_pos (by push_cast; positivity)]
    push_cast
    positivity
  linarith

/-! ### 2. Proposition 4.7: $\widetilde{B}(k, m) = B(k, m)$ and Growth-Constant Bridge -/

/-- For all `k, m : ℕ`, the combinatorial staircase sum $\widetilde{B}(k, m)$ equals the analytic
pole residue $B(k, m)$. -/
theorem tildeB_eq_poleResidueB (k m : ℕ) : (tildeB k m : ℝ) = poleResidueB k m := by
  induction k using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [tildeB_recursion hk m, poleResidueB_recursion hk m, Rat.cast_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
      push_cast
      rw [ih (k - r) (by omega) (r + m), ih (r - 1) (by omega) m]

/-- Rational equality $\widetilde{B}(k, m) = B_{\mathbb{Q}}(k, m)$ in `ℚ`. -/
@[grind =]
theorem tildeB_eq_poleResidueBRat (k m : ℕ) : tildeB k m = poleResidueBRat k m :=
  Rat.cast_injective (α := ℝ) (by rw [tildeB_eq_poleResidueB, cast_poleResidueBRat])

/-- Staircase-interval formula for $B(k, 0)$:
$$B(k, 0) = \frac{1}{k!} \sum_{\lambda \in I_k} \prod_{i=1}^k \lambda_i^{-1}.$$ -/
theorem poleResidueB_zero_right (k : ℕ) :
    poleResidueB k 0 =
      (k.factorial : ℝ)⁻¹ *
        ∑ lam ∈ baseStaircaseInterval k, ∏ i : Fin k, (lam.rowLen i : ℝ)⁻¹ := by
  rw [← tildeB_eq_poleResidueB, tildeB_zero_right]
  push_cast
  rfl

/-- Bridge from $B(k, 0)$ to the first-order growth constant $G_k$:
$$G_k = \frac{k! (k - 1)!}{(2k - 1)!} B(k, 0).$$ -/
theorem growthConstReal_eq_mul_poleResidueB (k : ℕ) :
    growthConstReal k =
      ((k.factorial : ℝ) * ((k - 1).factorial : ℝ) / ((2 * k - 1).factorial : ℝ)) *
        poleResidueB k 0 := by
  rw [growthConstReal_def, growthConst_eq_mul_tildeB, ← tildeB_eq_poleResidueB]
  push_cast
  rfl

/-! ### 3. Equation (4.4) and Theorem 2.3: $A_{k, n} \sim G_k \cdot n^k$ -/

private theorem tendsto_div_one_of_isEquivalent {u v : ℕ → ℝ}
    (h : Asymptotics.IsEquivalent Filter.atTop u v)
    (hv : ∀ᶠ n : ℕ in Filter.atTop, v n ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ u n / v n) Filter.atTop (nhds 1) := by
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (u n - v n) / v n) Filter.atTop (nhds 0) :=
    Asymptotics.IsLittleO.tendsto_div_nhds_zero h
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + (u n - v n) / v n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hzero
  refine h1.congr' ?_
  filter_upwards [hv] with n hvn
  field_simp [hvn]
  ring

private theorem isEquivalent_div_of_isEquivalent {u₁ v₁ u₂ v₂ : ℕ → ℝ}
    (h₁ : Asymptotics.IsEquivalent Filter.atTop u₁ v₁)
    (h₂ : Asymptotics.IsEquivalent Filter.atTop u₂ v₂)
    (hv₁ : ∀ᶠ n : ℕ in Filter.atTop, v₁ n ≠ 0)
    (hv₂ : ∀ᶠ n : ℕ in Filter.atTop, v₂ n ≠ 0) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ u₁ n / u₂ n)
      (fun n : ℕ ↦ v₁ n / v₂ n) := by
  have ht₁ := tendsto_div_one_of_isEquivalent h₁ hv₁
  have ht₂ := tendsto_div_one_of_isEquivalent h₂ hv₂
  have hu₂_ev : ∀ᶠ n : ℕ in Filter.atTop, u₂ n ≠ 0 := by
    have hpos : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < u₂ n / v₂ n :=
      ht₂.eventually (lt_mem_nhds zero_lt_one)
    filter_upwards [hpos] with n hn h0
    rw [h0, zero_div] at hn
    exact lt_irrefl 0 hn
  have hquot : Filter.Tendsto
      (fun n : ℕ ↦ (u₁ n / v₁ n) / (u₂ n / v₂ n)) Filter.atTop (nhds 1) := by
    have hd := ht₁.div ht₂ one_ne_zero
    rwa [div_self one_ne_zero] at hd
  refine Asymptotics.isEquivalent_of_tendsto_one (hquot.congr' ?_)
  filter_upwards [hv₁, hv₂, hu₂_ev] with n h1n h2n hu2n
  rw [Pi.div_apply]
  field_simp [h1n, h2n, hu2n]

/-- For every `1 ≤ k`, the average interval cardinality $A_{k, n} = C_{k, n} / c_{k, n}$ satisfies
$$A_{k, n} \sim \frac{k! (k - 1)!}{(2k - 1)!} \cdot B(k, 0) \cdot n^k \quad (n \to \infty).$$ -/
theorem isEquivalent_avgIntervalCard_poleResidueB {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ avgIntervalCard k n)
      (fun n : ℕ ↦
        ((k.factorial : ℝ) * ((k - 1).factorial : ℝ) / ((2 * k - 1).factorial : ℝ)) *
          poleResidueB k 0 * (n : ℝ) ^ k) := by
  have hB_pos := poleResidueB_pos k 0
  have hv₁ : ∀ᶠ n : ℕ in Filter.atTop,
      poleResidueB k 0 * (n : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdf_pos : (0 : ℝ) < ((2 * k - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact (div_pos (mul_pos hB_pos (pow_pos hn_pos _)) hdf_pos).ne'
  have hv₂ : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hk1f_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact (div_pos (pow_pos hn_pos _) (mul_pos hkf_pos hk1f_pos)).ne'
  have hdiv := isEquivalent_div_of_isEquivalent
    (isEquivalent_sumIntervals hk) (isEquivalent_countPartitionsOfLen hk) hv₁ hv₂
  refine (hdiv.congr_left
    (Filter.Eventually.of_forall fun n ↦ (avgIntervalCard_def k n).symm)).congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdf0 : (((2 * k - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkf0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1f0 : (((k - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show (n : ℝ) ^ (2 * k - 1) = (n : ℝ) ^ (k - 1) * (n : ℝ) ^ k by
    rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega]]
  field_simp [hn0, hdf0, hkf0, hk1f0]

/-- For every `1 ≤ k`, the average cardinality $A_{k, n}$ of lower order ideals $[\emptyset,
\lambda]$ over partitions $\lambda \in \Lambda(k)$ of rank $n$ satisfies
$$A_{k, n} \sim G_k \cdot n^k \quad (n \to \infty).$$ -/
theorem isEquivalent_avgIntervalCard {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ avgIntervalCard k n)
      (fun n : ℕ ↦ growthConstReal k * (n : ℝ) ^ k) := by
  simpa only [← growthConstReal_eq_mul_poleResidueB k] using
    isEquivalent_avgIntervalCard_poleResidueB hk

/-- Worked $k = 3$ specialization of `isEquivalent_avgIntervalCard`:
$$A_{3, n} \sim \frac{49}{6480} \cdot n^3 \quad (n \to \infty).$$ -/
theorem isEquivalent_avgIntervalCard_three :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ avgIntervalCard 3 n)
      (fun n : ℕ ↦ (49 / 6480 : ℝ) * (n : ℝ) ^ 3) := by
  have h3 : growthConstReal 3 = 49 / 6480 := by
    rw [growthConstReal_def, growthConst_three]; norm_num
  simpa only [h3] using isEquivalent_avgIntervalCard (k := 3) (by decide)

/-! ### 4. Remark 2.6 ($A_{\le k, n} \sim G_k \cdot n^k$) and Schubert Homology Asymptotics -/

private theorem tendsto_inv_pow_natCast_zero {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ d)⁻¹) Filter.atTop (nhds 0) := by
  refine tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact le_self_pow₀ (by exact_mod_cast hn) (by omega)

private theorem tendsto_finset_sum_real_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Asymptotic dominance of the $j = k$ term in $\sum_{j=1}^k C_{j, n}$ (`1 ≤ k`). -/
theorem isEquivalent_sum_sumIntervals_Icc {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, (sumIntervals j n : ℝ))
      (fun n : ℕ ↦
        poleResidueB k 0 * (n : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ))) := by
  let scale : ℕ → ℕ → ℝ := fun j n ↦
    poleResidueB j 0 * (n : ℝ) ^ (2 * j - 1) / (((2 * j - 1).factorial : ℝ))
  have hscale_ne : ∀ j, 1 ≤ j → ∀ᶠ n : ℕ in Filter.atTop, scale j n ≠ 0 := fun j _ ↦ by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [scale]
    have hB := poleResidueB_pos j 0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdf : (0 : ℝ) < ((2 * j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact (div_pos (mul_pos hB (pow_pos hn_pos _)) hdf).ne'
  have htop : Filter.Tendsto
      (fun n : ℕ ↦ (sumIntervals k n : ℝ) / scale k n) Filter.atTop (nhds 1) :=
    tendsto_div_one_of_isEquivalent (isEquivalent_sumIntervals hk) (hscale_ne k hk)
  have hlow : ∀ j ∈ Finset.Icc 1 (k - 1),
      Filter.Tendsto
        (fun n : ℕ ↦ (sumIntervals j n : ℝ) / scale k n) Filter.atTop (nhds 0) := fun j hj ↦ by
    obtain ⟨hj1, hjk1⟩ := Finset.mem_Icc.mp hj
    have hjk : j < k := by omega
    have hj_one := tendsto_div_one_of_isEquivalent (isEquivalent_sumIntervals hj1) (hscale_ne j hj1)
    have hrat_zero : Filter.Tendsto
        (fun n : ℕ ↦
          (poleResidueB j 0 * ((2 * k - 1).factorial : ℝ) /
            (poleResidueB k 0 * ((2 * j - 1).factorial : ℝ))) *
          ((n : ℝ) ^ (2 * k - 2 * j))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_pow_natCast_zero (by omega))
    have hprod_zero : Filter.Tendsto
        (fun n : ℕ ↦ ((sumIntervals j n : ℝ) / scale j n) * (scale j n / scale k n))
        Filter.atTop (nhds 0) := by
      have hscale_rat : Filter.Tendsto
          (fun n : ℕ ↦ scale j n / scale k n) Filter.atTop (nhds 0) := by
        refine hrat_zero.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [scale]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hBk : poleResidueB k 0 ≠ 0 := (poleResidueB_pos k 0).ne'
        have hdfj : (((2 * j - 1).factorial : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hdfk : (((2 * k - 1).factorial : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [show (n : ℝ) ^ (2 * k - 1) = (n : ℝ) ^ (2 * j - 1) * (n : ℝ) ^ (2 * k - 2 * j) by
          rw [← pow_add, show 2 * j - 1 + (2 * k - 2 * j) = 2 * k - 1 by omega]]
        field_simp [hn0, hBk, hdfj, hdfk]
      simpa using hj_one.mul hscale_rat
    refine hprod_zero.congr' ?_
    filter_upwards [hscale_ne j hj1, hscale_ne k hk] with n hjn hkn
    field_simp [hjn, hkn]
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_one : Filter.Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 k, (sumIntervals j n : ℝ)) / scale k n)
      Filter.atTop (nhds 1) := by
    have hnot_mem : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    simp_rw [hsplit, Finset.sum_insert hnot_mem, add_div, Finset.sum_div]
    simpa using htop.add (tendsto_finset_sum_real_zero _ _ hlow)
  exact Asymptotics.isEquivalent_of_tendsto_one hsum_one

/-- Asymptotic dominance of the $j = k$ term in $\sum_{j=1}^k c_{j, n}$ (`1 ≤ k`). -/
theorem isEquivalent_sum_countPartitionsOfLen_Icc {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 k, (countPartitionsOfLen j n : ℝ))
      (fun n : ℕ ↦
        (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ))) := by
  let scale : ℕ → ℕ → ℝ := fun j n ↦
    (n : ℝ) ^ (j - 1) / ((j.factorial : ℝ) * ((j - 1).factorial : ℝ))
  have hscale_ne : ∀ j, 1 ≤ j → ∀ᶠ n : ℕ in Filter.atTop, scale j n ≠ 0 := fun j _ ↦ by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [scale]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjf : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hj1f : (0 : ℝ) < ((j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact (div_pos (pow_pos hn_pos _) (mul_pos hjf hj1f)).ne'
  have htop : Filter.Tendsto
      (fun n : ℕ ↦ (countPartitionsOfLen k n : ℝ) / scale k n) Filter.atTop (nhds 1) :=
    tendsto_div_one_of_isEquivalent (isEquivalent_countPartitionsOfLen hk) (hscale_ne k hk)
  have hlow : ∀ j ∈ Finset.Icc 1 (k - 1),
      Filter.Tendsto
        (fun n : ℕ ↦ (countPartitionsOfLen j n : ℝ) / scale k n) Filter.atTop (nhds 0) :=
    fun j hj ↦ by
      obtain ⟨hj1, hjk1⟩ := Finset.mem_Icc.mp hj
      have hjk : j < k := by omega
      have hj_one :=
        tendsto_div_one_of_isEquivalent (isEquivalent_countPartitionsOfLen hj1) (hscale_ne j hj1)
      have hrat_zero : Filter.Tendsto
          (fun n : ℕ ↦
            (((k.factorial : ℝ) * ((k - 1).factorial : ℝ)) /
              ((j.factorial : ℝ) * ((j - 1).factorial : ℝ))) *
            ((n : ℝ) ^ (k - j))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_inv_pow_natCast_zero (by omega))
      have hscale_rat : Filter.Tendsto
          (fun n : ℕ ↦ scale j n / scale k n) Filter.atTop (nhds 0) := by
        refine hrat_zero.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [scale]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hj1f : (((j - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk1f : (((k - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [show (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (j - 1) * (n : ℝ) ^ (k - j) by
          rw [← pow_add, show j - 1 + (k - j) = k - 1 by omega]]
        field_simp [hn0, hjf, hj1f, hkf, hk1f]
      have hprod_zero : Filter.Tendsto
          (fun n : ℕ ↦ ((countPartitionsOfLen j n : ℝ) / scale j n) * (scale j n / scale k n))
          Filter.atTop (nhds 0) := by
        simpa using hj_one.mul hscale_rat
      refine hprod_zero.congr' ?_
      filter_upwards [hscale_ne j hj1, hscale_ne k hk] with n hjn hkn
      field_simp [hjn, hkn]
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_one : Filter.Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 k, (countPartitionsOfLen j n : ℝ)) / scale k n)
      Filter.atTop (nhds 1) := by
    have hnot_mem : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    simp_rw [hsplit, Finset.sum_insert hnot_mem, add_div, Finset.sum_div]
    simpa using htop.add (tendsto_finset_sum_real_zero _ _ hlow)
  exact Asymptotics.isEquivalent_of_tendsto_one hsum_one

/-- For every `1 ≤ k`, the average cardinality $A_{\le k, n}$ of lower order ideals over partitions
of length at most $k$ and rank $n$ satisfies
$$A_{\le k, n} \sim G_k \cdot n^k \quad (n \to \infty).$$ -/
theorem isEquivalent_avgIntervalCardLe {k : ℕ} (hk : 1 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ avgIntervalCardLe k n)
      (fun n : ℕ ↦ growthConstReal k * (n : ℝ) ^ k) := by
  have hB_pos := poleResidueB_pos k 0
  have hv₁ : ∀ᶠ n : ℕ in Filter.atTop,
      poleResidueB k 0 * (n : ℝ) ^ (2 * k - 1) / (((2 * k - 1).factorial : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdf_pos : (0 : ℝ) < ((2 * k - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact (div_pos (mul_pos hB_pos (pow_pos hn_pos _)) hdf_pos).ne'
  have hv₂ : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (k - 1) / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hk1f_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact (div_pos (pow_pos hn_pos _) (mul_pos hkf_pos hk1f_pos)).ne'
  have hdiv := isEquivalent_div_of_isEquivalent
    (isEquivalent_sum_sumIntervals_Icc hk) (isEquivalent_sum_countPartitionsOfLen_Icc hk) hv₁ hv₂
  refine (hdiv.congr_left
    (Filter.Eventually.of_forall fun n ↦ (avgIntervalCardLe_def k n).symm)).congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdf0 : (((2 * k - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkf0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1f0 : (((k - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [growthConstReal_eq_mul_poleResidueB k,
    show (n : ℝ) ^ (2 * k - 1) = (n : ℝ) ^ (k - 1) * (n : ℝ) ^ k by
      rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega]]
  field_simp [hn0, hdf0, hkf0, hk1f0]

/-- For `1 ≤ k` and any ambient dimension sequence `N : ℕ → ℕ` with `∀ n, k ≤ N n` and eventually
`n + k ≤ N n`, the average number of Schubert cells in the closure of a complex-dimension-$n$
Schubert variety in $\mathrm{Gr}(k, \mathbb{C}^{N(n)})$ is asymptotically $G_k \cdot n^k$. -/
theorem isEquivalent_avg_schubertCellCount {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ}
    (hkn : ∀ n : ℕ, k ≤ N n) (hN : ∀ᶠ n : ℕ in Filter.atTop, n + k ≤ N n) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦
        (∑ lam ∈ schubertVarietiesOfDim k (N n) n,
          (Nat.card {μ : YoungDiagram.BoxDiagram k (N n - k) //
            schubertCell (hkn n) μ ⊆ schubertVariety (hkn n) lam} : ℝ)) /
          (schubertVarietiesOfDim k (N n) n).card)
      (fun n : ℕ ↦ growthConstReal k * (n : ℝ) ^ k) := by
  refine (isEquivalent_avgIntervalCardLe hk).congr_left ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hN] with n hn hNn
  exact avgIntervalCardLe_eq_avg_schubertCellCount hn hNn

/-- For `1 ≤ k` and any ambient dimension sequence `N : ℕ → ℕ` with `∀ n, k ≤ N n` and eventually
`n + k ≤ N n`, the average total integral singular homology rank
$\mathrm{rank}_{\mathbb{Z}}(H_*(X_\lambda; \mathbb{Z}))$ over complex-dimension-$n$ Schubert
varieties in $\mathrm{Gr}(k, \mathbb{C}^{N(n)})$ is asymptotically $G_k \cdot n^k$. -/
theorem isEquivalent_avg_totalHomologyRank {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ}
    (hkn : ∀ n : ℕ, k ≤ N n) (hN : ∀ᶠ n : ℕ in Filter.atTop, n + k ≤ N n) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦
        (∑ lam ∈ schubertVarietiesOfDim k (N n) n,
          (Module.finrank ℤ (totalHomologySchubertVariety (hkn n) lam) : ℝ)) /
          (schubertVarietiesOfDim k (N n) n).card)
      (fun n : ℕ ↦ growthConstReal k * (n : ℝ) ^ k) := by
  refine (isEquivalent_avgIntervalCardLe hk).congr_left ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hN] with n hn hNn
  exact avgIntervalCardLe_eq_avg_totalHomologyRank hn hNn

/-! ### 5. Joint Intended-Domain Non-Vacuity Verification ($k = 3$) -/

/-- Joint intended-domain witness at $k = 3$: verifies simultaneous instantiation of the rational
generating function recursion, exact $G_3 = 49 / 6480$ and $B(3, 0) = 49 / 648$ evaluations,
Catalan staircase cardinality $|I_3| = 5$, asymptotic equivalence
$A_{3, n} \sim \frac{49}{6480} n^3$, and the singular homology asymptotic on
$\mathrm{Gr}(3, \mathbb{C}^{n + 3})$. -/
theorem nonvacuity_joint_three :
    (baseStaircaseInterval 3).card = 5 ∧
    poleResidueB 3 0 = 49 / 648 ∧
    growthConst 3 = 49 / 6480 ∧
    (let alg := algebraMap (MvPolynomial (Fin 4) ℚ) (FractionRing (MvPolynomial (Fin 4) ℚ));
      (1 - alg (polySquareFreeMonomial ℚ 3 3)) * genRatFunc ℚ 3 =
        alg (MvPolynomial.X (Fin.castSucc ⟨2, by omega⟩)) *
            renameRatFunc ℚ (Nat.sub_le 3 1) (genRatFunc ℚ 2) +
          ∑ r ∈ Finset.Icc 1 3,
            if h : 1 ≤ r ∧ r ≤ 3 then
              (alg (MvPolynomial.X (Fin.last 3) ^ r * polySquareFreeMonomial ℚ 3 3) /
                  alg (1 - MvPolynomial.X (Fin.last 3) ^ r * polySquareFreeMonomial ℚ 3 r)) *
                (∑ i ∈ Finset.range r,
                  if hik : i ≤ 3 then renameRatFunc ℚ hik (genRatFunc ℚ i) else 0) *
                substParamZRatFunc ℚ h.1 h.2 (genRatFunc ℚ (3 - r))
            else 0) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ avgIntervalCard 3 n)
      (fun n : ℕ ↦ (49 / 6480 : ℝ) * (n : ℝ) ^ 3) ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦
        (∑ lam ∈ schubertVarietiesOfDim 3 (n + 3) n,
          (Module.finrank ℤ (totalHomologySchubertVariety (Nat.le_add_left 3 n) lam) : ℝ)) /
          (schubertVarietiesOfDim 3 (n + 3) n).card)
      (fun n : ℕ ↦ growthConstReal 3 * (n : ℝ) ^ 3) := by
  have hcard : (baseStaircaseInterval 3).card = 5 := by
    rw [card_baseStaircaseInterval]
    norm_num [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose]
  have hB3 : poleResidueB 3 0 = 49 / 648 := by
    have hg := growthConstReal_eq_mul_poleResidueB 3
    rw [growthConstReal_def, growthConst_three] at hg
    norm_num [Nat.factorial] at hg
    linarith
  exact ⟨hcard, hB3, growthConst_three,
    genRatFunc_recursion ℚ (k := 3) (by decide),
    isEquivalent_avgIntervalCard_three,
    isEquivalent_avg_totalHomologyRank (k := 3) (by decide) (N := fun n ↦ n + 3)
      (fun n ↦ Nat.le_add_left 3 n) (Filter.Eventually.of_forall fun _ ↦ le_rfl)⟩

end Papers.arxiv_2107_09149
