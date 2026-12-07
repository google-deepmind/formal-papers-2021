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
public import «Papers».arxiv_2101_06130.AsymptoticTech
public import «Papers».arxiv_2101_06130.DiscreteSearchLies
public import «Papers».arxiv_2101_06130.GroupTestingAdditive
public import «Papers».arxiv_2101_06130.GroupTestingBinary

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Thresholds for Additive Group Testing

This module formalizes Section 5.2 (`\label{sec:add_exact}`) of `arXiv:2101.06130v2`: limiting
collision ratios and strict optimality of $\lambda = 1/2$ for constant-weight additive group
testing, the denominator function $F(d) = 2d - \log_2((2d)!) + 2\log_2(d!)$ and its monotonicity
and $O(1/d)$ Stirling asymptotics, unique maximizing intersection indices for weak and exact
recovery on $\mathcal{P}_n^d$, the asymptotic threshold formulas `\eqref{eq:Nasympta}` and
`\eqref{eq:51}` wired directly to `exactThresholdN` and `thresholdN`, and repaired sparse-regime
Stirling expansions for $0 < \beta < 1$.

## Main declarations

- `Papers.«arxiv-2101.06130».additiveLimRatio`, `Papers.«arxiv-2101.06130».additiveGenLimRatio`,
  `Papers.«arxiv-2101.06130».additiveLimRatio_lt_additiveGenLimRatio`,
  `Papers.«arxiv-2101.06130».leadingExpC_additiveExact_lt_of_ne_half`,
  `Papers.«arxiv-2101.06130».leadingExpC_additiveWeak_lt_of_ne_half`: limiting additive collision
  ratios at $\lambda = 1/2$ and general $\lambda \in (0, 1)$, and strict optimality of
  $\lambda = 1/2$.
- `Papers.«arxiv-2101.06130».additiveDenomF`,
  `Papers.«arxiv-2101.06130».strictMonoOn_additiveDenomF`,
  `Papers.«arxiv-2101.06130».isBigO_additiveDenomF_sub`,
  `Papers.«arxiv-2101.06130».tendsto_additiveDenomF_atTop`: properties and $O(1/d)$ Stirling
  expansion of $F(d) = -\log_2(\binom{2d}{d} / 4^d)$.
- `Papers.«arxiv-2101.06130».maximizerSet_additiveWeak`,
  `Papers.«arxiv-2101.06130».maximizerSet_additiveExact`: singleton maximizing index sets $\{0\}$
  (weak recovery) and $\{d - 1\}$ (exact recovery).
- `Papers.«arxiv-2101.06130».tendsto_thresholdReal_additiveExact`,
  `Papers.«arxiv-2101.06130».eventually_exactThresholdN_additive`,
  `Papers.«arxiv-2101.06130».tendsto_thresholdReal_additiveWeak`,
  `Papers.«arxiv-2101.06130».eventually_thresholdN_additiveWeak`: asymptotic exact and weak recovery
  thresholds wired to `exactThresholdN` and `thresholdN`.
- `Papers.«arxiv-2101.06130».isBigO_additiveWeak_sparse`,
  `Papers.«arxiv-2101.06130».isBigO_additiveExact_sparse`,
  `Papers.«arxiv-2101.06130».isBigO_additiveExact_sparse_floor`: repaired $O(1)$ sparse-regime
  Stirling expansions for weak and exact recovery.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 5.2 (`\label{sec:add_exact}`), line 2515 — `additiveLimRatio`, `additiveGenLimRatio`,
  `additiveLimRatio_lt_additiveGenLimRatio`, `leadingExpC_additiveExact_lt_of_ne_half`,
  `leadingExpC_additiveWeak_lt_of_ne_half`, `maximizerSet_additiveWeak`,
  `maximizerSet_additiveExact`.
- Section 5.2, `\label{eq:Nasympta}` and `\label{eq:51}` — `additiveExactQ`, `additiveWeakQ`,
  `additiveColRatio`, `tendsto_thresholdReal_additiveExact`, `eventually_exactThresholdN_additive`,
  `tendsto_thresholdReal_additiveWeak`, `eventually_thresholdN_gammaStar_additiveWeak`,
  `eventually_thresholdN_additiveWeak`.
- Section 5.2, lines 2535–2558 — `additiveDenomF`, `strictMonoOn_additiveDenomF`,
  `tendsto_additiveDenomF_atTop`, `tendsto_additiveLeadingRatio_atTop`, `isBigO_additiveDenomF_sub`,
  `isBigO_additiveWeak_sparse`, `isBigO_additiveExact_sparse`, `isBigO_additiveExact_sparse_floor`,
  `tendsto_additiveWeak_sparse_atTop`, `tendsto_additiveExact_sparse_floor_atTop`.

## Formalization notes

- In Section 5.2 (line 2515), the prose states that for $\lambda = 1/2$ the maximizing set
  $\mathcal{J}$ consists of $p = 0$ for both weak and exact recovery; in fact $p = 0$ is the unique
  maximizer for weak recovery (`maximizerSet_additiveWeak`), whereas $p = d - 1$ is the unique
  maximizer for exact recovery (`maximizerSet_additiveExact`) and yields `\eqref{eq:Nasympta}`.
- In Section 5.2 (lines 2544 and 2554), the unnumbered sparse-regime displays omit a factor of $2$
  on the constant term inside $2 + 2(1 - \beta)\log n$ and omit the
  $-\beta \lfloor n^\beta \rfloor \log_2 n + \lfloor n^\beta \rfloor \log_2 e$ terms from Stirling's
  expansion of $\log_2((d - 1)!)$. Counterexamples are in `Papers/arxiv-2101.06130/Errata.lean`, and
  the sharp $O(1)$ expansions are `isBigO_additiveWeak_sparse` and
  `isBigO_additiveExact_sparse_floor`.
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology Asymptotics MeasureTheory

/-! ### Limiting additive collision ratios and strict optimality of $\lambda = 1/2$ -/

/-- Limiting additive collision probability $\binom{2k}{k} / 4^k$ at $\lambda = 1/2$ for target
pairs with symmetric-difference half-size $k = d - p$. -/
noncomputable def additiveLimRatio (k : ℕ) : ℝ := ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k

lemma additiveLimRatio_def (k : ℕ) :
    additiveLimRatio k = ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k := by rfl

@[simp, grind =]
lemma additiveLimRatio_zero : additiveLimRatio 0 = 1 := by simp [additiveLimRatio]

@[simp, grind =]
lemma additiveLimRatio_one : additiveLimRatio 1 = 1 / 2 := by norm_num [additiveLimRatio]

/-- General limiting additive collision probability
$\sum_{u=0}^k \binom{k}{u}^2 \lambda^{2u} (1 - \lambda)^{2(k - u)}$ for test density $\lambda$ and
$k = d - p$. -/
noncomputable def additiveGenLimRatio (lam : ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (k + 1), (k.choose u : ℝ) ^ 2 * lam ^ (2 * u) * (1 - lam) ^ (2 * (k - u))

lemma additiveGenLimRatio_def (lam : ℝ) (k : ℕ) :
    additiveGenLimRatio lam k =
      ∑ u ∈ Finset.range (k + 1),
        (k.choose u : ℝ) ^ 2 * lam ^ (2 * u) * (1 - lam) ^ (2 * (k - u)) := by rfl

@[simp, grind =]
lemma additiveGenLimRatio_zero (lam : ℝ) : additiveGenLimRatio lam 0 = 1 := by
  simp [additiveGenLimRatio]

private lemma sum_choose_sq_eq_two_mul_choose (k : ℕ) :
    ∑ u ∈ Finset.range (k + 1), (k.choose u : ℝ) ^ 2 = ((2 * k).choose k : ℝ) := by
  have hv := sum_choose_mul_intChoose k k (k : ℤ)
  rw [show ((k : ℤ) + (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, intChoose_natCast] at hv
  have hnat : ∑ u ∈ Finset.range (k + 1), k.choose u ^ 2 = (2 * k).choose k := by
    rw [← hv]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huk : u ≤ k := Finset.mem_range_succ_iff.mp hu
    rw [show ((k : ℤ) - (u : ℤ)) = ((k - u : ℕ) : ℤ) by omega, intChoose_natCast,
      Nat.choose_symm huk, sq]
  exact_mod_cast hnat

/-- At $\lambda = 1/2$, `additiveGenLimRatio` simplifies via Vandermonde's identity to
`additiveLimRatio`. -/
theorem additiveGenLimRatio_half (k : ℕ) :
    additiveGenLimRatio (1 / 2 : ℝ) k = additiveLimRatio k := by
  rw [additiveGenLimRatio_def, additiveLimRatio_def]
  have hterm : ∀ u ∈ Finset.range (k + 1),
      (k.choose u : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 * u) * (1 - 1 / 2 : ℝ) ^ (2 * (k - u)) =
        (k.choose u : ℝ) ^ 2 * ((4 : ℝ) ^ k)⁻¹ := fun u hu ↦ by
    have huk : u ≤ k := Finset.mem_range_succ_iff.mp hu
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      show 2 * u + 2 * (k - u) = 2 * k by omega, pow_mul,
      show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_choose_sq_eq_two_mul_choose, div_eq_mul_inv]

@[simp, grind =]
lemma additiveGenLimRatio_inv_two (k : ℕ) :
    additiveGenLimRatio (2⁻¹ : ℝ) k = additiveLimRatio k := by
  simpa [one_div] using additiveGenLimRatio_half k

/-- Multiplicative step recurrence
$\mathrm{additiveLimRatio}(k + 1) = \frac{2k + 1}{2k + 2}\,\mathrm{additiveLimRatio}(k)$. -/
theorem additiveLimRatio_succ (k : ℕ) :
    additiveLimRatio (k + 1) = ((2 * (k : ℝ) + 1) / (2 * k + 2)) * additiveLimRatio k := by
  rw [additiveLimRatio_def, additiveLimRatio_def]
  have hnat : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    apply Nat.mul_right_cancel (by positivity : 0 < k.factorial * (k + 1).factorial)
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * (k + 1)) (k := k + 1) (by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at h1
    rw [show 2 * k - k = k by omega] at h2
    have hf_succ : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hf_2k : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
    calc
      (k + 1) * (2 * (k + 1)).choose (k + 1) * (k.factorial * (k + 1).factorial)
          = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * (k + 1).factorial := by ring
      _ = (2 * (k + 1)).factorial := by rw [← hf_succ, h1]
      _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by
          rw [hf_2k, ← h2]
      _ = 2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * (k + 1).factorial) := by
          rw [hf_succ]; ring
  have hreal : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by exact_mod_cast hnat
  have hpos1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hpos4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [pow_succ, show (2 * (k : ℝ) + 2) = 2 * ((k : ℝ) + 1) by ring]
  field_simp [hpos1, hpos4]; linarith

/-- Strict positivity of `additiveLimRatio k` for every $k \in \mathbb{N}$. -/
theorem additiveLimRatio_pos (k : ℕ) : 0 < additiveLimRatio k := by
  rw [additiveLimRatio_def]
  have hc : 0 < ((2 * k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

/-- `additiveLimRatio` is strictly decreasing on $\mathbb{N}$. -/
theorem strictAnti_additiveLimRatio : StrictAnti additiveLimRatio := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [additiveLimRatio_succ]
  have hpos := additiveLimRatio_pos k
  have hfrac : (2 * (k : ℝ) + 1) / (2 * k + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  nlinarith

/-- For every $k \ge 1$, the limiting collision ratio satisfies $\mathrm{additiveLimRatio}(k) < 1$.
-/
theorem additiveLimRatio_lt_one {k : ℕ} (hk : 1 ≤ k) : additiveLimRatio k < 1 := by
  simpa using strictAnti_additiveLimRatio hk

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (u : ℕ) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℝ u) f s

private lemma poly_coeff_linear_pow (a b : ℝ) (k u : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k).coeff u =
      if u ≤ k then (k.choose u : ℝ) * a ^ u * b ^ (k - u) else 0 := by
  rw [add_pow, coeff_finset_sum]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ((Polynomial.C a * Polynomial.X) ^ i * Polynomial.C b ^ (k - i) *
        (k.choose i : Polynomial ℝ)).coeff u =
        if u = i then (k.choose i : ℝ) * a ^ i * b ^ (k - i) else 0 := fun i _ ↦ by
    have hrew : (Polynomial.C a * Polynomial.X) ^ i * Polynomial.C b ^ (k - i) *
        (k.choose i : Polynomial ℝ) =
        Polynomial.C ((k.choose i : ℝ) * a ^ i * b ^ (k - i)) * Polynomial.X ^ i := by
      rw [mul_pow, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast,
        show Polynomial.C (a ^ i) * Polynomial.X ^ i * Polynomial.C (b ^ (k - i)) *
          Polynomial.C (k.choose i : ℝ) =
          (Polynomial.C (k.choose i : ℝ) * Polynomial.C (a ^ i) * Polynomial.C (b ^ (k - i))) *
            Polynomial.X ^ i by ring,
        ← map_mul, ← map_mul]
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases huk : u ≤ k
  · rw [ite_eq_left huk, ite_eq_left (Finset.mem_range_succ_iff.mpr huk)]
  · rw [ite_eq_right huk, ite_eq_right (by simpa using huk)]

private lemma poly_coeff_one_add_X_pow_mul_X_pow (j m : ℕ) :
    (((Polynomial.X + 1 : Polynomial ℝ) ^ (2 * j)) * Polynomial.X ^ m).coeff (j + m) =
      ((2 * j).choose j : ℝ) := by
  rw [Polynomial.coeff_mul_X_pow', ite_eq_left (Nat.le_add_left m j), add_tsub_cancel_right]
  have hlin := poly_coeff_linear_pow 1 1 (2 * j) j
  rw [ite_eq_left (by omega)] at hlin; simpa using hlin

/-- Convex-combination identity expressing `additiveGenLimRatio lam k` as a binomial-weighted
average of `additiveLimRatio j` for $0 \le j \le k$ with weights summing to $1$. -/
theorem additiveGenLimRatio_eq_sum (lam : ℝ) (k : ℕ) :
    additiveGenLimRatio lam k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((2 * lam - 1) ^ 2) ^ (k - j) *
          (4 * lam * (1 - lam)) ^ j * additiveLimRatio j := by
  let A : Polynomial ℝ := Polynomial.C lam * Polynomial.X + Polynomial.C (1 - lam)
  let B : Polynomial ℝ := Polynomial.C (1 - lam) * Polynomial.X + Polynomial.C lam
  have hlhs : (A ^ k * B ^ k).coeff k = additiveGenLimRatio lam k := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      additiveGenLimRatio_def]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huk : u ≤ k := Finset.mem_range_succ_iff.mp hu
    dsimp only [A, B]
    rw [poly_coeff_linear_pow lam (1 - lam) k u, poly_coeff_linear_pow (1 - lam) lam k (k - u),
      ite_eq_left huk, ite_eq_left (Nat.sub_le k u), Nat.choose_symm huk, Nat.sub_sub_self huk]
    ring
  have hab : A * B =
      Polynomial.C (lam * (1 - lam)) * (Polynomial.X + 1) ^ 2 +
        Polynomial.C ((2 * lam - 1) ^ 2) * Polynomial.X := by
    dsimp only [A, B]
    have h1 : Polynomial.C (1 - lam) = 1 - Polynomial.C lam := by rw [map_sub, map_one]
    have h2 : Polynomial.C (lam * (1 - lam)) = Polynomial.C lam * (1 - Polynomial.C lam) := by
      rw [map_mul, h1]
    have h3 : Polynomial.C ((2 * lam - 1) ^ 2) = (2 * Polynomial.C lam - 1) ^ 2 := by
      rw [map_pow, map_sub, map_mul, map_ofNat, map_one]
    rw [h1, h2, h3]; ring
  rw [← hlhs, ← mul_pow, hab, add_pow, coeff_finset_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
  let α : ℝ := (2 * lam - 1) ^ 2
  let β : ℝ := lam * (1 - lam)
  have hrew : (Polynomial.C β * (Polynomial.X + 1) ^ 2) ^ j *
      (Polynomial.C α * Polynomial.X) ^ (k - j) * (k.choose j : Polynomial ℝ) =
      Polynomial.C ((k.choose j : ℝ) * β ^ j * α ^ (k - j)) *
        ((Polynomial.X + 1) ^ (2 * j) * Polynomial.X ^ (k - j)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← map_pow, ← map_pow, ← Polynomial.C_eq_natCast,
      show Polynomial.C (β ^ j) * (Polynomial.X + 1) ^ (2 * j) *
        (Polynomial.C (α ^ (k - j)) * Polynomial.X ^ (k - j)) * Polynomial.C (k.choose j : ℝ) =
        (Polynomial.C (k.choose j : ℝ) * Polynomial.C (β ^ j) * Polynomial.C (α ^ (k - j))) *
          ((Polynomial.X + 1) ^ (2 * j) * Polynomial.X ^ (k - j)) by ring,
      ← map_mul, ← map_mul]
  change ((Polynomial.C β * (Polynomial.X + 1) ^ 2) ^ j *
    (Polynomial.C α * Polynomial.X) ^ (k - j) * (k.choose j : Polynomial ℝ)).coeff k = _
  have hc_eq := poly_coeff_one_add_X_pow_mul_X_pow j (k - j)
  rw [Nat.add_sub_of_le hjk] at hc_eq
  rw [hrew, Polynomial.coeff_C_mul, hc_eq, additiveLimRatio_def]
  dsimp only [α, β]
  have hpos4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hpos4]
  have h4' : (lam * (1 - lam)) ^ j * (4 : ℝ) ^ j = (4 * lam * (1 - lam)) ^ j := by
    rw [← mul_pow]; ring_nf
  linear_combination (k.choose j : ℝ) * ((2 * lam - 1) ^ 2) ^ (k - j) *
    ((2 * j).choose j : ℝ) * h4'

private lemma sum_additive_convex_weights (lam : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((2 * lam - 1) ^ 2) ^ (k - j) * (4 * lam * (1 - lam)) ^ j = 1 := by
  have h := add_pow (4 * lam * (1 - lam)) ((2 * lam - 1) ^ 2) k
  rw [show 4 * lam * (1 - lam) + (2 * lam - 1) ^ 2 = 1 by ring, one_pow] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h.symm

/-- Strict optimality of $\lambda = 1/2$ for every $k \ge 1$: for all $\lambda \in (0, 1)$ with
$\lambda \ne 1/2$, `additiveLimRatio k < additiveGenLimRatio lam k`. -/
theorem additiveLimRatio_lt_additiveGenLimRatio {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hne : lam ≠ 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    additiveLimRatio k < additiveGenLimRatio lam k := by
  rw [additiveGenLimRatio_eq_sum]
  have hlhs : additiveLimRatio k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((2 * lam - 1) ^ 2) ^ (k - j) * (4 * lam * (1 - lam)) ^ j *
          additiveLimRatio k := by
    rw [← Finset.sum_mul, sum_additive_convex_weights, one_mul]
  rw [hlhs]
  refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  · have h1m : 0 ≤ 1 - lam := by linarith
    exact mul_le_mul_of_nonneg_left
      (strictAnti_additiveLimRatio.antitone (Finset.mem_range_succ_iff.mp hj)) (by positivity)
  · have h2lam : 2 * lam - 1 ≠ 0 := fun h ↦ hne (by linarith)
    have hw0_pos : 0 < (k.choose 0 : ℝ) * ((2 * lam - 1) ^ 2) ^ (k - 0) *
        (4 * lam * (1 - lam)) ^ 0 := by
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, one_mul, mul_one]
      exact pow_pos (sq_pos_of_ne_zero h2lam) k
    exact mul_lt_mul_of_pos_left (strictAnti_additiveLimRatio hk) hw0_pos

/-- Positivity of `additiveGenLimRatio lam k` for all $\lambda \in (0, 1)$ and $k \in \mathbb{N}$.
-/
theorem additiveGenLimRatio_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℕ) :
    0 < additiveGenLimRatio lam k := by
  rw [additiveGenLimRatio_def]
  have h1m : 0 < 1 - lam := by linarith
  refine Finset.sum_pos (fun u hu ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hc : 0 < (k.choose u : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_range_succ_iff.mp hu))
  positivity

/-- For $\lambda \in (0, 1)$ and $k \ge 1$, the limiting collision ratio satisfies
`additiveGenLimRatio lam k < 1`. -/
theorem additiveGenLimRatio_lt_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    additiveGenLimRatio lam k < 1 := by
  rw [additiveGenLimRatio_eq_sum]
  conv_rhs => rw [← sum_additive_convex_weights lam k]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
  · have h1m : 0 ≤ 1 - lam := by linarith
    have hw_nn : 0 ≤ (k.choose j : ℝ) * ((2 * lam - 1) ^ 2) ^ (k - j) *
        (4 * lam * (1 - lam)) ^ j := by positivity
    have hr_le : additiveLimRatio j ≤ 1 := by
      simpa using strictAnti_additiveLimRatio.antitone (Nat.zero_le j)
    nlinarith
  · have h1m : 0 < 1 - lam := by linarith
    have hwk_pos : 0 < (k.choose k : ℝ) * ((2 * lam - 1) ^ 2) ^ (k - k) *
        (4 * lam * (1 - lam)) ^ k := by
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      positivity
    nlinarith [additiveLimRatio_lt_one hk]

/-- For any positive exponent family $\alpha : \mathrm{Fin}\,d \to \mathbb{R}$ (`d ≠ 0`) and any
$\lambda \in (0, 1)$ with $\lambda \ne 1/2$, the leading logarithmic threshold coefficient
`leadingExpC` is strictly smaller at $\lambda = 1/2$ than at $\lambda$. -/
theorem leadingExpC_additive_lt_of_ne_half {d : ℕ} [NeZero d] {α : Fin d → ℝ}
    (hα : ∀ p : Fin d, 0 < α p) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hne : lam ≠ 1 / 2) :
    leadingExpC α (fun p : Fin d ↦ additiveLimRatio (d - p.1)) <
      leadingExpC α (fun p : Fin d ↦ additiveGenLimRatio lam (d - p.1)) := by
  rw [leadingExpC_def, leadingExpC_def, Finset.sup'_lt_iff]
  intro p _
  have hk : 1 ≤ d - p.1 := by omega
  have hr_half_pos : 0 < additiveLimRatio (d - p.1) := additiveLimRatio_pos _
  have hr_lt := additiveLimRatio_lt_additiveGenLimRatio hlam0 hlam1 hne hk
  have hlog_lt := Real.log_lt_log hr_half_pos hr_lt
  have hlog_neg :=
    Real.log_neg (lt_trans hr_half_pos hr_lt) (additiveGenLimRatio_lt_one hlam0 hlam1 hk)
  have hdiv_lt : α p / (- Real.log (additiveLimRatio (d - p.1))) <
      α p / (- Real.log (additiveGenLimRatio lam (d - p.1))) :=
    div_lt_div_of_pos_left (hα p) (by linarith) (by linarith)
  exact lt_of_lt_of_le hdiv_lt
    (Finset.le_sup' (fun q : Fin d ↦ α q / (- Real.log (additiveGenLimRatio lam (d - q.1))))
      (Finset.mem_univ p))

/-- Strict optimality of $\lambda = 1/2$ for the leading asymptotic threshold coefficient in
additive exact recovery ($\alpha_p = 2d - p$). -/
theorem leadingExpC_additiveExact_lt_of_ne_half {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ 1 / 2) :
    leadingExpC (fun p : Fin d ↦ (2 * (d : ℝ) - p.1))
        (fun p : Fin d ↦ additiveLimRatio (d - p.1)) <
      leadingExpC (fun p : Fin d ↦ (2 * (d : ℝ) - p.1))
        (fun p : Fin d ↦ additiveGenLimRatio lam (d - p.1)) :=
  leadingExpC_additive_lt_of_ne_half
    (fun p ↦ by
      have hp : (p.1 : ℝ) < (d : ℝ) := Nat.cast_lt.mpr p.2
      linarith)
    hlam0 hlam1 hne

/-- Strict optimality of $\lambda = 1/2$ for the leading asymptotic threshold coefficient in
additive weak recovery ($\alpha_p = d - p$). -/
theorem leadingExpC_additiveWeak_lt_of_ne_half {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hne : lam ≠ 1 / 2) :
    leadingExpC (fun p : Fin d ↦ ((d : ℝ) - p.1))
        (fun p : Fin d ↦ additiveLimRatio (d - p.1)) <
      leadingExpC (fun p : Fin d ↦ ((d : ℝ) - p.1))
        (fun p : Fin d ↦ additiveGenLimRatio lam (d - p.1)) :=
  leadingExpC_additive_lt_of_ne_half
    (fun p ↦ by
      have hp : (p.1 : ℝ) < (d : ℝ) := Nat.cast_lt.mpr p.2
      linarith)
    hlam0 hlam1 hne

/-- $O(1/n)$ convergence of the off-diagonal additive collision ratio `qNormAdditive n (s n) d d p`
to `additiveGenLimRatio lam (d - p)` when $s(n) = \lambda n + O(1)$ with $0 < \lambda < 1$ and
$p < d$. -/
theorem qNormAdditive_sub_additiveGenLimRatio_isBigO_inv {d p : ℕ} (hpd : p < d) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - lam * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ qNormAdditive n (s n) d d p - additiveGenLimRatio lam (d - p)) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  have hne : ¬ (d = d ∧ p = d) := by omega
  have hsum :
      (∑ u ∈ Finset.range (d - p + 1), fun n : ℕ ↦
          ((d - p).choose u : ℝ) ^ 2 *
            (((intChoose ((n : ℤ) - (2 * (d - p) : ℕ)) ((s n : ℤ) - (2 * u : ℕ)) : ℝ) /
              (n.choose (s n) : ℝ)) -
              lam ^ (2 * u) * (1 - lam) ^ (2 * (d - p) - 2 * u))) =O[atTop]
        (fun n : ℕ ↦ (1 : ℝ) / n) := by
    refine IsBigO.sum fun u hu ↦ ?_
    have hud : u ≤ d - p := Finset.mem_range_succ_iff.mp hu
    exact (intChoose_div_choose_isBigO_inv (u := 2 * u) (w := 2 * (d - p)) (by omega)
      hlam0 hlam1 hs).const_mul_left (((d - p).choose u : ℝ) ^ 2)
  refine hsum.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  rw [Finset.sum_apply]; dsimp only
  rw [qNormAdditive_of_ne hne, additiveGenLimRatio_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hud : u ≤ d - p := Finset.mem_range_succ_iff.mp hu
  rw [show (n : ℤ) - ((2 * (d - p) : ℕ) : ℤ) = (n : ℤ) - d - d + 2 * p by omega,
    show (s n : ℤ) - ((2 * u : ℕ) : ℤ) = (s n : ℤ) - 2 * u by push_cast; rfl,
    show 2 * (d - p) - 2 * u = 2 * (d - p - u) by omega]; ring

/-- $O(1/n)$ convergence of `qNormAdditive n (s n) d d p` to `additiveLimRatio (d - p)` when
$s(n) = \frac{1}{2} n + O(1)$ and $p < d$. -/
theorem qNormAdditive_sub_additiveLimRatio_isBigO_inv {d p : ℕ} (hpd : p < d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / 2 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ qNormAdditive n (s n) d d p - additiveLimRatio (d - p)) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  simpa only [additiveGenLimRatio_half] using
    qNormAdditive_sub_additiveGenLimRatio_isBigO_inv hpd (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hs

/-- $o(1 / \log n)$ rate for `qNormAdditive n (s n) d d p - additiveLimRatio (d - p)` when
$s(n) = \frac{1}{2} n + O(1)$ and $p < d$. -/
theorem qNormAdditive_sub_additiveLimRatio_isLittleO_inv_log {d p : ℕ} (hpd : p < d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / 2 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ qNormAdditive n (s n) d d p - additiveLimRatio (d - p)) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) :=
  isLittleO_inv_log (qNormAdditive_sub_additiveLimRatio_isBigO_inv hpd hs)

/-! ### Denominator $F(d)$, monotonicity, and $O(1/d)$ Stirling asymptotics -/

/-- Denominator function $F(d) = 2d - \log_2((2d)!) + 2\log_2(d!)$ appearing in the weak-recovery
additive threshold formula. -/
noncomputable def additiveDenomF (d : ℕ) : ℝ :=
  2 * (d : ℝ) - Real.logb 2 ((2 * d).factorial : ℝ) + 2 * Real.logb 2 (d.factorial : ℝ)

lemma additiveDenomF_def (d : ℕ) :
    additiveDenomF d =
      2 * (d : ℝ) - Real.logb 2 ((2 * d).factorial : ℝ) + 2 * Real.logb 2 (d.factorial : ℝ) := by
  rfl

/-- Exact identity $F(d) = -\log_2(\mathrm{additiveLimRatio}(d))$. -/
theorem additiveDenomF_eq_neg_logb2 (d : ℕ) :
    additiveDenomF d = - Real.logb 2 (additiveLimRatio d) := by
  rw [additiveDenomF_def, additiveLimRatio_def]
  have hc_pos : 0 < ((2 * d).choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
  have hf_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  have hnat := Nat.choose_mul_factorial_mul_factorial (n := 2 * d) (k := d) (by omega)
  rw [show 2 * d - d = d by omega] at hnat
  have hreal : ((2 * d).factorial : ℝ) =
      ((2 * d).choose d : ℝ) * (d.factorial : ℝ) * (d.factorial : ℝ) := by exact_mod_cast hnat.symm
  have hlog_fac : Real.logb 2 ((2 * d).factorial : ℝ) =
      Real.logb 2 ((2 * d).choose d : ℝ) + 2 * Real.logb 2 (d.factorial : ℝ) := by
    rw [hreal, Real.logb_mul (mul_pos hc_pos hf_pos).ne' hf_pos.ne',
      Real.logb_mul hc_pos.ne' hf_pos.ne']; ring
  have hlog_4 : Real.logb 2 ((4 : ℝ) ^ d) = 2 * (d : ℝ) := by
    rw [show (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * d) by rw [pow_mul]; norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  rw [Real.logb_div hc_pos.ne' h4_pos.ne', hlog_fac, hlog_4]; ring

@[simp, grind =]
lemma additiveDenomF_zero : additiveDenomF 0 = 0 := by
  rw [additiveDenomF_eq_neg_logb2, additiveLimRatio_zero, Real.logb_one, neg_zero]

@[simp, grind =]
lemma additiveDenomF_one : additiveDenomF 1 = 1 := by
  rw [additiveDenomF_eq_neg_logb2, additiveLimRatio_one, one_div, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num), neg_neg]

/-- Evaluation $F(2) = 3 - \log_2 3$. -/
theorem additiveDenomF_two : additiveDenomF 2 = 3 - Real.logb 2 3 := by
  rw [additiveDenomF_eq_neg_logb2, additiveLimRatio_def]
  have hc42 : Nat.choose (2 * 2) 2 = 6 := by decide
  rw [hc42, show (((6 : ℕ) : ℝ) / (4 : ℝ) ^ 2) = 3 / (2 : ℝ) ^ 3 by norm_num,
    Real.logb_div (by norm_num) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]; ring

/-- Forward difference identity $F(k + 1) - F(k) = \log_2\bigl(\frac{2k + 2}{2k + 1}\bigr)$. -/
theorem additiveDenomF_succ_sub (k : ℕ) :
    additiveDenomF (k + 1) - additiveDenomF k =
      Real.logb 2 ((2 * (k : ℝ) + 2) / (2 * k + 1)) := by
  rw [additiveDenomF_eq_neg_logb2, additiveDenomF_eq_neg_logb2, additiveLimRatio_succ,
    Real.logb_mul (by positivity) (additiveLimRatio_pos k).ne',
    show ((2 * (k : ℝ) + 1) / (2 * k + 2)) = ((2 * (k : ℝ) + 2) / (2 * k + 1))⁻¹ by rw [inv_div],
    Real.logb_inv]; ring

/-- `additiveDenomF` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_additiveDenomF : StrictMono additiveDenomF := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hdiff := additiveDenomF_succ_sub k
  have hpos : 0 < Real.logb 2 ((2 * (k : ℝ) + 2) / (2 * k + 1)) :=
    Real.logb_pos (by norm_num) ((one_lt_div (by positivity)).mpr (by linarith))
  linarith

/-- `additiveDenomF` is strictly increasing on $\{d \in \mathbb{N} : 1 \le d\}$. -/
theorem strictMonoOn_additiveDenomF : StrictMonoOn additiveDenomF (Set.Ici 1) :=
  strictMono_additiveDenomF.strictMonoOn _

/-- For every $d \ge 1$, $1 \le F(d)$. -/
theorem one_le_additiveDenomF {d : ℕ} (hd : 1 ≤ d) : 1 ≤ additiveDenomF d := by
  simpa using strictMono_additiveDenomF.monotone hd

/-- Strict positivity of $F(d)$ for every $d \ge 1$. -/
theorem additiveDenomF_pos {d : ℕ} (hd : 1 ≤ d) : 0 < additiveDenomF d :=
  lt_of_lt_of_le zero_lt_one (one_le_additiveDenomF hd)

/-- Quantitative Stirling expansion $F(d) = \frac{1}{2} \log_2(\pi d) + O(1/d)$ as $d \to \infty$.
-/
theorem isBigO_additiveDenomF_sub :
    (fun d : ℕ ↦ additiveDenomF d - (1 / 2 : ℝ) * Real.logb 2 (Real.pi * d)) =O[atTop]
      (fun d : ℕ ↦ (1 : ℝ) / d) := by
  let g : ℕ → ℝ := fun d ↦
    Real.logb 2 (d.factorial : ℝ) -
      ((d : ℝ) * Real.logb 2 ((d : ℝ) / Real.exp 1) +
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * (d : ℝ)))
  have hg : g =O[atTop] (fun d : ℕ ↦ (1 : ℝ) / d) := isBigO_logb2_factorial_sub
  have hg2 : (fun d : ℕ ↦ g (2 * d)) =O[atTop] (fun d : ℕ ↦ (1 : ℝ) / d) := by
    obtain ⟨C, hC⟩ := hg.bound
    refine IsBigO.of_bound (|C| / 2) ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    filter_upwards [eventually_ge_atTop (max N 1)] with d hd
    have hdN : N ≤ 2 * d := by have := le_of_max_le_left hd; omega
    have hd1 : 1 ≤ d := le_of_max_le_right hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hbound := hN (2 * d) hdN
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((2 * d : ℕ) : ℝ))] at hbound
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ))]
    calc
      ‖g (2 * d)‖ ≤ |C| * ((1 : ℝ) / ((2 * d : ℕ) : ℝ)) :=
        le_trans hbound (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      _ = (|C| / 2) * ((1 : ℝ) / (d : ℝ)) := by push_cast; field_simp [hd_pos.ne']
  refine ((hg.const_mul_left 2).sub hg2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_one : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog_2d_e : Real.logb 2 (((2 * d : ℕ) : ℝ) / Real.exp 1) =
      1 + Real.logb 2 ((d : ℝ) / Real.exp 1) := by
    rw [show ((2 * d : ℕ) : ℝ) / Real.exp 1 = 2 * ((d : ℝ) / Real.exp 1) by push_cast; ring,
      Real.logb_mul two_ne_zero (div_pos hd_pos (Real.exp_pos 1)).ne', hlog2_one]
  have hlog_4pid : Real.logb 2 (2 * Real.pi * ((2 * d : ℕ) : ℝ)) =
      2 + Real.logb 2 (Real.pi * (d : ℝ)) := by
    rw [show 2 * Real.pi * ((2 * d : ℕ) : ℝ) = (2 ^ 2 : ℝ) * (Real.pi * (d : ℝ)) by
        push_cast; ring,
      Real.logb_mul (by positivity) (mul_pos hpi_pos hd_pos).ne', Real.logb_pow, hlog2_one]; ring
  have hlog_2pid : Real.logb 2 (2 * Real.pi * (d : ℝ)) =
      1 + Real.logb 2 (Real.pi * (d : ℝ)) := by
    rw [show 2 * Real.pi * (d : ℝ) = 2 * (Real.pi * (d : ℝ)) by ring,
      Real.logb_mul two_ne_zero (mul_pos hpi_pos hd_pos).ne', hlog2_one]
  dsimp only [g]
  rw [additiveDenomF_def, hlog_2d_e, hlog_4pid, hlog_2pid]; push_cast; ring

/-- Divergence $F(d) \to \infty$ as $d \to \infty$. -/
theorem tendsto_additiveDenomF_atTop : Tendsto additiveDenomF atTop atTop := by
  have hinv0 : Tendsto (fun d : ℕ ↦ (1 : ℝ) / d) atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_nhds_zero_nat
  have hone_ne : (1 : ℝ) ≠ 0 := one_ne_zero
  have hrem_tend := (isLittleO_const_iff hone_ne).mp
    (isBigO_additiveDenomF_sub.trans_isLittleO ((isLittleO_const_iff hone_ne).mpr hinv0))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi_d := tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  have hlogb : Tendsto (fun d : ℕ ↦ Real.logb 2 (Real.pi * (d : ℝ))) atTop atTop :=
    ((Real.tendsto_log_atTop.comp hpi_d).const_mul_atTop (inv_pos.mpr hlog2_pos)).congr
      fun d ↦ by simp [Real.logb, div_eq_inv_mul]
  exact ((hlogb.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add hrem_tend).congr
    fun d ↦ by ring

/-! ### Unique maximizing intersection indices at $\lambda = 1/2$ -/

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hcube : (8 / 27 : ℝ) ≤ Real.exp (-1) := by
    calc
      (8 / 27 : ℝ) = (2 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp (-1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hcube (Real.exp_pos 1).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith

/-- Strict monotonicity of $k \mapsto k / F(k)$ on $\{k \in \mathbb{N} : 1 \le k\}$. -/
theorem strictMonoOn_div_additiveDenomF :
    StrictMonoOn (fun k : ℕ ↦ (k : ℝ) / additiveDenomF k) (Set.Ici 1) := by
  intro a ha b hb hab
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) / additiveDenomF k < ((k + 1 : ℕ) : ℝ) / additiveDenomF (k + 1) := fun k hk ↦ by
    have hFk : 1 ≤ additiveDenomF k := one_le_additiveDenomF hk
    have hFk_pos : 0 < additiveDenomF k := lt_of_lt_of_le zero_lt_one hFk
    have hFk1_pos : 0 < additiveDenomF (k + 1) := additiveDenomF_pos (by omega)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2log2 : 1 < 2 * Real.log 2 := by
      have hlog4 := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_four
      rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog4
      simpa using hlog4
    have harg_eq : (2 * (k : ℝ) + 2) / (2 * k + 1) = 1 + 1 / (2 * (k : ℝ) + 1) := by
      have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hlog_le : Real.log (1 + 1 / (2 * (k : ℝ) + 1)) ≤ 1 / (2 * (k : ℝ) + 1) := by
      linarith [Real.log_le_sub_one_of_pos (x := 1 + 1 / (2 * (k : ℝ) + 1)) (by positivity)]
    have hk_diff : (k : ℝ) * (additiveDenomF (k + 1) - additiveDenomF k) < 1 := by
      rw [additiveDenomF_succ_sub k, harg_eq, Real.logb]
      calc
        (k : ℝ) * (Real.log (1 + 1 / (2 * (k : ℝ) + 1)) / Real.log 2)
            ≤ (k : ℝ) * ((1 / (2 * (k : ℝ) + 1)) / Real.log 2) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hlog_le hlog2_pos.le) (by positivity)
        _ = ((k : ℝ) / (2 * (k : ℝ) + 1)) / Real.log 2 := by ring
        _ < (1 / 2 : ℝ) / Real.log 2 :=
              div_lt_div_of_pos_right
                ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)) hlog2_pos
        _ = 1 / (2 * Real.log 2) := by ring
        _ < 1 := (div_lt_one (by positivity)).mpr h2log2
    rw [div_lt_div_iff₀ hFk_pos hFk1_pos]; push_cast; linarith
  obtain ⟨m, _, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab hb
  induction m with
  | zero => simpa [Nat.add_assoc] using hstep a ha
  | succ m ih => exact lt_trans ih (by simpa [Nat.add_assoc] using hstep (a + m + 1) (by omega))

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

private lemma neg_log_additiveLimRatio_eq (k : ℕ) :
    - Real.log (additiveLimRatio k) = additiveDenomF k * Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := additiveDenomF_eq_neg_logb2 k
  rw [Real.logb] at h; field_simp [hlog2_pos.ne'] at h ⊢; linarith

/-- For weak recovery at $\lambda = 1/2$ ($\alpha_p = d - p$), the maximizing index set
$\mathcal{J}$ on `Fin d` (`d ≠ 0`) is the singleton $\{0\}$. -/
theorem maximizerSet_additiveWeak {d : ℕ} [NeZero d] :
    maximizerSet (fun p : Fin d ↦ ((d : ℝ) - p.1))
      (fun p : Fin d ↦ additiveLimRatio (d - p.1)) = {⟨0, NeZero.pos d⟩} := by
  let j₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine maximizerSet_eq_singleton_of_strict fun p hp ↦ ?_
  have hval : ∀ q : Fin d, ((d : ℝ) - q.1) / (- Real.log (additiveLimRatio (d - q.1))) =
      (((d - q.1 : ℕ) : ℝ) / additiveDenomF (d - q.1)) / Real.log 2 := fun q ↦ by
    have hFk_pos : 0 < additiveDenomF (d - q.1) := additiveDenomF_pos (by omega)
    rw [neg_log_additiveLimRatio_eq, Nat.cast_sub q.2.le]; field_simp [hFk_pos.ne', hlog2_pos.ne']
  rw [hval p, hval j₀]
  refine div_lt_div_of_pos_right ?_ hlog2_pos
  have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h0 ↦ hp (Fin.ext h0)
  have hj₀_val : j₀.1 = 0 := rfl
  rw [hj₀_val, Nat.sub_zero]
  exact strictMonoOn_div_additiveDenomF (show 1 ≤ d - p.1 by omega)
    (show 1 ≤ d from NeZero.pos d) (by omega)

private lemma two_mul_lt_succ_mul_additiveDenomF {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) < ((k : ℝ) + 1) * additiveDenomF k := by
  have hpow_iff : ∀ m : ℕ,
      (additiveLimRatio m) ^ (m + 1) < (1 / 2 : ℝ) ^ (2 * m) →
        2 * (m : ℝ) < ((m : ℝ) + 1) * additiveDenomF m := fun m hlt ↦ by
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num)
      (pow_pos (additiveLimRatio_pos m) (m + 1)) hlt
    rw [Real.logb_pow, Real.logb_pow, one_div, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num)] at hlog
    rw [additiveDenomF_eq_neg_logb2]; push_cast at hlog; linarith
  rcases eq_or_lt_of_le hk with rfl | hk3
  · apply hpow_iff 2
    rw [additiveLimRatio_def, show Nat.choose (2 * 2) 2 = 6 by decide]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4
    · apply hpow_iff 3
      rw [additiveLimRatio_def, show Nat.choose (2 * 3) 3 = 20 by decide]; norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk4) with rfl | hk5
      · apply hpow_iff 4
        rw [additiveLimRatio_def, show Nat.choose (2 * 4) 4 = 70 by decide]; norm_num
      · have h5_gt_2 : 2 < additiveDenomF 5 := by
          rw [additiveDenomF_eq_neg_logb2]
          have hr5 : additiveLimRatio 5 < (1 / 2 : ℝ) ^ 2 := by
            rw [additiveLimRatio_def, show Nat.choose (2 * 5) 5 = 252 by decide]; norm_num
          have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (additiveLimRatio_pos 5) hr5
          rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hlog
          push_cast at hlog; linarith
        have hFk_ge := strictMono_additiveDenomF.monotone (Nat.succ_le_of_lt hk5)
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
        nlinarith

/-- For all integers $2 \le k \le d$, $(d + k) / F(k) < d + 1$. -/
theorem add_div_additiveDenomF_lt_add_one {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) :
    ((d : ℝ) + k) / additiveDenomF k < (d : ℝ) + 1 := by
  have hFk_gt1 : 1 < additiveDenomF k := by
    simpa using strictMono_additiveDenomF (show 1 < k by omega)
  rw [div_lt_iff₀ (by linarith)]
  have h2k := two_mul_lt_succ_mul_additiveDenomF hk
  have hkd_real : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  have hmul := mul_le_mul_of_nonneg_right hkd_real (show 0 ≤ additiveDenomF k - 1 by linarith)
  linarith

/-- For exact recovery at $\lambda = 1/2$ ($\alpha_p = 2d - p$), the maximizing index set
$\mathcal{J}$ on `Fin d` (`d ≠ 0`) is the singleton $\{d - 1\}$. -/
theorem maximizerSet_additiveExact {d : ℕ} [NeZero d] :
    maximizerSet (fun p : Fin d ↦ (2 * (d : ℝ) - p.1))
      (fun p : Fin d ↦ additiveLimRatio (d - p.1)) =
      {⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩} := by
  let j₀ : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  have hd_pos : 1 ≤ d := NeZero.pos d
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine maximizerSet_eq_singleton_of_strict fun p hp ↦ ?_
  have hval : ∀ q : Fin d, (2 * (d : ℝ) - q.1) / (- Real.log (additiveLimRatio (d - q.1))) =
      (((d : ℝ) + ((d - q.1 : ℕ) : ℝ)) / additiveDenomF (d - q.1)) / Real.log 2 := fun q ↦ by
    have hFk_pos : 0 < additiveDenomF (d - q.1) := additiveDenomF_pos (by omega)
    rw [neg_log_additiveLimRatio_eq, Nat.cast_sub q.2.le,
      show 2 * (d : ℝ) - (q.1 : ℝ) = (d : ℝ) + ((d : ℝ) - (q.1 : ℝ)) by ring]
    field_simp [hFk_pos.ne', hlog2_pos.ne']
  rw [hval p, hval j₀]
  refine div_lt_div_of_pos_right ?_ hlog2_pos
  have hj₀_fst : j₀.1 = d - 1 := rfl
  rw [hj₀_fst, show d - (d - 1) = 1 by omega, additiveDenomF_one, Nat.cast_one, div_one]
  have hp_ne : p.1 ≠ d - 1 := fun hEq ↦ hp (Fin.ext hEq)
  exact add_div_additiveDenomF_lt_add_one (by have := p.2; omega) (Nat.sub_le d p.1)

/-! ### Exact and weak recovery asymptotic thresholds (`\eqref{eq:Nasympta}`, `\eqref{eq:51}`) -/

private lemma finset_filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) : @Finset.filter α p d₁ s = @Finset.filter α p d₂ s := by
  rw [Subsingleton.elim d₁ d₂]

/-- Canonical colexicographic linear order on `Finset (Fin n)` instantiating `[LinearOrder τ]` in
`exactThresholdN` (whose unordered `Sym2` sum is independent of the choice of linear order). -/
@[instance_reducible]
def additiveFinsetLinearOrder (n : ℕ) : LinearOrder (Finset (Fin n)) :=
  LinearOrder.lift' toColex toColex.injective

/-- Independence of `exactThresholdN` on `Finset (Fin n)` from the `[LinearOrder]` instance. -/
theorem exactThresholdN_additive_congr {χ υ : Type*} [MeasurableSpace χ] {n : ℕ}
    (inst₁ inst₂ : LinearOrder (Finset (Fin n))) (f : χ → Finset (Fin n) → υ)
    (Tset : Finset (Finset (Fin n))) (R : Measure χ) :
    @exactThresholdN χ (Finset (Fin n)) υ _ inst₁ f Tset R =
      @exactThresholdN χ (Finset (Fin n)) υ _ inst₂ f Tset R := by
  rw [@exactThresholdN_def _ _ _ _ inst₁, @exactThresholdN_def _ _ _ _ inst₂]
  congr 1; ext N; simp only [Set.mem_ofPred_eq]
  rw [finset_filter_congr_dec Tset.sym2 (fun z ↦ ¬ z.IsDiag) _ _]

/-- Exact-recovery pair-count sequence $q_{p,n} = Q(n, d, d, p)$ indexed by `p : Fin d`. -/
noncomputable def additiveExactQ (d : ℕ) (p : Fin d) (n : ℕ) : ℝ :=
  (pairProfileCount n d d p.1 : ℝ)

lemma additiveExactQ_def (d : ℕ) (p : Fin d) (n : ℕ) :
    additiveExactQ d p n = (pairProfileCount n d d p.1 : ℝ) := by rfl

/-- Additive collision-ratio sequence $r_{p,n} = q_{\mathcal{P}_n^{s(n)}, n, d, d, p}$ indexed by
`p : Fin d`. -/
noncomputable def additiveColRatio (s : ℕ → ℕ) (d : ℕ) (p : Fin d) (n : ℕ) : ℝ :=
  qNormAdditive n (s n) d d p.1

lemma additiveColRatio_def (s : ℕ → ℕ) (d : ℕ) (p : Fin d) (n : ℕ) :
    additiveColRatio s d p n = qNormAdditive n (s n) d d p.1 := by rfl

/-- Weak-recovery normalized pair-count sequence
$q_{p,n} = 2 Q(n, d, d, p) / \bigl(\gamma \binom{n}{d}\bigr)$ indexed by `p : Fin d`. -/
noncomputable def additiveWeakQ (d : ℕ) (γ : ℝ) (p : Fin d) (n : ℕ) : ℝ :=
  2 * (pairProfileCount n d d p.1 : ℝ) / (γ * (n.choose d : ℝ))

lemma additiveWeakQ_def (d : ℕ) (γ : ℝ) (p : Fin d) (n : ℕ) :
    additiveWeakQ d γ p n = 2 * (pairProfileCount n d d p.1 : ℝ) / (γ * (n.choose d : ℝ)) := by
  rfl

private lemma renyiCoeffAdditive_div_choose_eq_qNormAdditive (n s : ℕ) {d p : ℕ} (hpd : p < d) :
    (renyiCoeffAdditive n s d d p : ℝ) / (n.choose s : ℝ) = qNormAdditive n s d d p := by
  have hne : ¬ (d = d ∧ p = d) := by omega
  rw [qNormAdditive_of_ne hne, renyiCoeffAdditive_diag_sizes, Nat.cast_sum, div_eq_inv_mul, one_div]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  push_cast; rw [show (n : ℤ) - 2 * d + 2 * p = (n : ℤ) - d - d + 2 * p by ring]; ring

private lemma eventually_additiveColRatio_range {d : ℕ} {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / 2 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop, ∀ p : Fin d,
      0 < additiveColRatio s d p n ∧ additiveColRatio s d p n < 1 := by
  rw [eventually_all]; intro p
  have hr_pos : 0 < additiveLimRatio (d - p.1) := additiveLimRatio_pos _
  have hr_lt1 : additiveLimRatio (d - p.1) < 1 := additiveLimRatio_lt_one (by omega)
  have hinv0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_nhds_zero_nat
  have hone_ne : (1 : ℝ) ≠ 0 := one_ne_zero
  have ho := (qNormAdditive_sub_additiveLimRatio_isBigO_inv p.2 hs).trans_isLittleO
    ((isLittleO_const_iff hone_ne).mpr hinv0)
  have htend : Tendsto (additiveColRatio s d p) atTop (nhds (additiveLimRatio (d - p.1))) := by
    rw [funext (additiveColRatio_def s d p)]
    simpa using ((isLittleO_const_iff hone_ne).mp ho).add_const (additiveLimRatio (d - p.1))
  exact (htend.eventually (lt_mem_nhds hr_pos)).and (htend.eventually (gt_mem_nhds hr_lt1))

private lemma eventually_qSeq_pos_of_asymp {ι : Type*} [Finite ι] {qSeq : ι → ℕ → ℝ}
    {cCoeff α : ι → ℝ} (hc : ∀ i, 0 < cCoeff i)
    (hasymp : ∀ i, Tendsto (fun n : ℕ ↦ qSeq i n / (cCoeff i * (n : ℝ) ^ (α i))) atTop (nhds 1)) :
    ∀ᶠ n in atTop, ∀ i : ι, 0 < qSeq i n := by
  rw [eventually_all]; intro i
  filter_upwards [(hasymp i).eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop 1]
    with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact (div_pos_iff_of_pos_right (mul_pos (hc i) (Real.rpow_pos_of_pos hn_pos _))).mp hn

/-- Non-asymptotic agreement between `exactThresholdN` for `additiveTestFun` on `subsetsOfCard n d`
(`d ≤ n`) and `thresholdNat (additiveExactQ d) (additiveColRatio s d) n`. -/
theorem exactThresholdN_additive_eq_thresholdNat {n d : ℕ} (hd : d ≤ n) (s : ℕ → ℕ) :
    @exactThresholdN _ _ _ _ (additiveFinsetLinearOrder n) additiveTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) =
      thresholdNat (additiveExactQ d) (additiveColRatio s d) n := by
  rw [@exactThresholdN_def _ _ _ _ (additiveFinsetLinearOrder n), thresholdNat_def]
  congr 1; ext N; simp only [Set.mem_ofPred_eq]
  rw [finset_filter_congr_dec (subsetsOfCard n d).sym2 (fun z ↦ ¬ z.IsDiag) _ inferInstance,
    sym2_sum_collisionProb_additiveTestFun_subsetsOfCard hd (s n) N, thresholdSum_def,
    ← Fin.sum_univ_eq_sum_range]
  have hsum : (∑ p : Fin d,
      (pairProfileCount n d d p.1 : ℝ) *
        ((renyiCoeffAdditive n (s n) d d p.1 : ℝ) / (n.choose (s n) : ℝ)) ^ N) =
      ∑ p : Fin d, additiveExactQ d p n * (additiveColRatio s d p n) ^ (N : ℝ) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [additiveExactQ_def, additiveColRatio_def,
        renyiCoeffAdditive_div_choose_eq_qNormAdditive n (s n) p.2, Real.rpow_natCast]
  rw [hsum]

private lemma additiveExactQ_asymp (d : ℕ) (p : Fin d) :
    Tendsto (fun n : ℕ ↦ additiveExactQ d p n /
        (pairProfileAsympCoeff d d p.1 * (n : ℝ) ^ (2 * (d : ℝ) - p.1)))
      atTop (nhds 1) := by
  refine (pairProfileCount_div_tendsto_one p.2.le le_rfl p.2).congr fun n ↦ ?_
  have hexp : (2 * (d : ℝ) - (p.1 : ℝ)) = ((d + d - p.1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : p.1 ≤ d + d)]; push_cast; ring
  rw [additiveExactQ_def, hexp, Real.rpow_natCast]

/-- Asymptotic exact-recovery real threshold expansion (`\eqref{eq:Nasympta}`): for $d \ge 1$ and
$s(n) = \frac{1}{2} n + O(1)$,
$M_0(n) = (d + 1)\log_2 n - \log_2((d - 1)!) - 1 + o(1)$ as $n \to \infty$. -/
theorem tendsto_thresholdReal_additiveExact {d : ℕ} (hd : 1 ≤ d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / 2 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦ thresholdReal (additiveExactQ d) (additiveColRatio s d) n -
        (((d : ℝ) + 1) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d - 1).factorial : ℝ) - 1))
      atTop (nhds 0) := by
  have hne_d : NeZero d := ⟨by omega⟩
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let cCoeff : Fin d → ℝ := fun p ↦ pairProfileAsympCoeff d d p.1
  let rLim : Fin d → ℝ := fun p ↦ additiveLimRatio (d - p.1)
  let α : Fin d → ℝ := fun p ↦ 2 * (d : ℝ) - p.1
  let j₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hc : ∀ p : Fin d, 0 < cCoeff p := fun p ↦ pairProfileAsympCoeff_pos d d p.1
  have hr : ∀ p : Fin d, 0 < rLim p ∧ rLim p < 1 := fun p ↦
    ⟨additiveLimRatio_pos _, additiveLimRatio_lt_one (by omega)⟩
  have hα : ∃ p : Fin d, 0 < α p := ⟨⟨0, hd⟩, by simp only [α, Nat.cast_zero]; linarith⟩
  have hJ : maximizerSet α rLim = {j₀} := maximizerSet_additiveExact
  have hmain := tendsto_thresholdReal_sub_logb2 hc hr hα
    (eventually_qSeq_pos_of_asymp hc (additiveExactQ_asymp d))
    (eventually_additiveColRatio_range hs) (additiveExactQ_asymp d)
    (fun p ↦ qNormAdditive_sub_additiveLimRatio_isLittleO_inv_log p.2 hs)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun p ↦ α p / (- Real.logb 2 (rLim p))) =
      (d : ℝ) + 1 := by
    rw [sup'_div_neg_logb2_eq_of_maximizerSet_singleton hr hJ]
    dsimp only [α, rLim, j₀]
    rw [← additiveDenomF_eq_neg_logb2, show d - (d - 1) = 1 by omega, additiveDenomF_one, div_one,
      Nat.cast_sub hd, Nat.cast_one]; ring
  have hconst : limitConst cCoeff rLim α = - Real.logb 2 ((d - 1).factorial : ℝ) - 1 := by
    rw [limitConst_eq_logb2_of_maximizerSet_singleton hc hr hJ]
    dsimp only [cCoeff, rLim, j₀]
    rw [← additiveDenomF_eq_neg_logb2, pairProfileAsympCoeff_diag,
      show d - (d - 1) = 1 by omega, additiveDenomF_one, div_one,
      show ((1 : ℕ).factorial : ℝ) ^ 2 = 1 by norm_num, mul_one, one_div, Real.logb_inv,
      Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]; ring
  exact hmain.congr fun n ↦ by rw [hsup, hconst]; ring

/-- Eventual exact-recovery threshold formula wiring `exactThresholdN` for `additiveTestFun` on
`subsetsOfCard n d` (`d ≥ 1`, $s(n) = \frac{1}{2} n + O(1)$) directly to
`Nat.floor (thresholdReal (additiveExactQ d) (additiveColRatio s d) n) + 1`. -/
theorem eventually_exactThresholdN_additive {d : ℕ} (hd : 1 ≤ d) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / 2 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop,
      @exactThresholdN _ _ _ _ (additiveFinsetLinearOrder n) additiveTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n (s n))) =
        Nat.floor (thresholdReal (additiveExactQ d) (additiveColRatio s d) n) + 1 := by
  have hne_d : NeZero d := ⟨by omega⟩
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc : ∀ p : Fin d, 0 < pairProfileAsympCoeff d d p.1 :=
    fun p ↦ pairProfileAsympCoeff_pos d d p.1
  have hev := eventually_thresholdNat_eq_floor_add_one
    (cCoeff := fun p : Fin d ↦ pairProfileAsympCoeff d d p.1)
    (rLim := fun p : Fin d ↦ additiveLimRatio (d - p.1))
    (α := fun p : Fin d ↦ 2 * (d : ℝ) - p.1) hc
    (fun p ↦ ⟨additiveLimRatio_pos _, additiveLimRatio_lt_one (by omega)⟩)
    ⟨⟨0, hd⟩, by simp only [Nat.cast_zero]; linarith⟩
    (eventually_qSeq_pos_of_asymp hc (additiveExactQ_asymp d))
    (eventually_additiveColRatio_range hs) (additiveExactQ_asymp d)
    (fun p ↦ qNormAdditive_sub_additiveLimRatio_isLittleO_inv_log p.2 hs)
  filter_upwards [eventually_ge_atTop d, hev] with n hdn hfl
  rw [exactThresholdN_additive_eq_thresholdNat hdn s, hfl]

private lemma gammaStar_additive_eq_mul_thresholdSum {n d : ℕ} (hd : d ≤ n) {γ : ℝ}
    (hγ : γ ≠ 0) (s : ℕ → ℕ) (N : ℕ) :
    gammaStar additiveTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) N =
      γ * thresholdSum (additiveWeakQ d γ) (additiveColRatio s d) n (N : ℝ) := by
  have hchoose_ne : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  rw [gammaStar_additiveTestFun_subsetsOfCard hd (s n) N, thresholdSum_def,
    ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcast := pairProfileCount_cast_real (n := n) le_rfl p.2
  rw [ite_eq_right (lt_irrefl d)] at hcast
  have hmult : (fourMultinomial n p.1 (d - p.1) (d - p.1) : ℝ) =
      2 * (pairProfileCount n d d p.1 : ℝ) := by linarith
  rw [hmult, additiveWeakQ_def, additiveColRatio_def,
    renyiCoeffAdditive_div_choose_eq_qNormAdditive n (s n) p.2, Real.rpow_natCast]
  field_simp [hγ, hchoose_ne]

/-- Non-asymptotic agreement between `thresholdN (gammaStar ...)` for `additiveTestFun` on
`subsetsOfCard n d` (`d ≤ n`, `0 < γ`) and `thresholdNat (additiveWeakQ d γ) ...`. -/
theorem thresholdN_gammaStar_additive_eq_thresholdNat {n d : ℕ} (hd : d ≤ n) {γ : ℝ}
    (hγ : 0 < γ) (s : ℕ → ℕ) :
    thresholdN
        (gammaStar additiveTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
      thresholdNat (additiveWeakQ d γ) (additiveColRatio s d) n := by
  rw [thresholdN_def, thresholdNat_def]; congr 1; ext N
  simp only [Set.mem_ofPred_eq, gammaStar_additive_eq_mul_thresholdSum hd hγ.ne' s N]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Non-asymptotic agreement between `thresholdN (gammaStarMin ...)` for `additiveTestFun` on
`subsetsOfCard n d` (`d ≤ n`, `0 < γ ≤ 1`) and `thresholdNat (additiveWeakQ d γ) ...`. -/
theorem thresholdN_gammaStarMin_additive_eq_thresholdNat {n d : ℕ} (hd : d ≤ n) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (s : ℕ → ℕ) :
    thresholdN
        (gammaStarMin additiveTestFun (subsetsOfCard n d)
          (Measure.uniformOfFinset (subsetsOfCard n d))
          (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
      thresholdNat (additiveWeakQ d γ) (additiveColRatio s d) n := by
  rw [← thresholdN_gammaStar_additive_eq_thresholdNat hd hγ0 s, thresholdN_def, thresholdN_def]
  congr 1; ext N; simp only [Set.mem_ofPred_eq]
  have hmin_eq : gammaStarMin additiveTestFun (subsetsOfCard n d)
      (Measure.uniformOfFinset (subsetsOfCard n d))
      (Measure.uniformOfFinset (subsetsOfCard n (s n))) N =
      min 1 (gammaStar additiveTestFun (subsetsOfCard n d)
        (Measure.uniformOfFinset (subsetsOfCard n d))
        (Measure.uniformOfFinset (subsetsOfCard n (s n))) N) := by
    rw [gammaStarMin_additiveTestFun_subsetsOfCard hd (s n) N,
      gammaStar_additiveTestFun_subsetsOfCard hd (s n) N]
    congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [renyiCoeffAdditive_diag_sizes]; push_cast; rfl
  rw [hmin_eq, min_lt_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) id, Or.inr⟩

private lemma additiveWeakQ_asymp (d : ℕ) {γ : ℝ} (hγ : 0 < γ) (p : Fin d) :
    Tendsto (fun n : ℕ ↦ additiveWeakQ d γ p n /
        (((2 * (d.factorial : ℝ) / γ) * pairProfileAsympCoeff d d p.1) *
          (n : ℝ) ^ ((d : ℝ) - p.1)))
      atTop (nhds 1) := by
  have hdiv := (pairProfileCount_div_tendsto_one p.2.le le_rfl p.2).div
    (choose_div_pow_tendsto_one d) one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  have hdn : d ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hchoose_ne : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := by positivity
  have hc_ne : pairProfileAsympCoeff d d p.1 ≠ 0 := (pairProfileAsympCoeff_pos d d p.1).ne'
  have hpow_split : (n : ℝ) ^ (d + d - p.1) = (n : ℝ) ^ d * (n : ℝ) ^ (d - p.1) := by
    rw [← pow_add]; congr 1; omega
  dsimp only [Pi.div_apply]
  rw [additiveWeakQ_def, (Nat.cast_sub p.2.le).symm, Real.rpow_natCast, hpow_split]
  have hnd_ne : (n : ℝ) ^ d ≠ 0 := by positivity
  have hndp_ne : (n : ℝ) ^ (d - p.1) ≠ 0 := by positivity
  field_simp [hγ.ne', hchoose_ne, hdf_ne, hc_ne, hnd_ne, hndp_ne]

/-- Asymptotic weak-recovery real threshold expansion (`\eqref{eq:51}`): for $d \ge 1$,
$0 < \gamma$, and $s(n) = \frac{1}{2} n + O(1)$,
$M_\gamma(n) = \bigl(d\log_2 n - \log_2(d!\gamma)\bigr) / F(d) + o(1)$ as $n \to \infty$. -/
theorem tendsto_thresholdReal_additiveWeak {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / 2 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦ thresholdReal (additiveWeakQ d γ) (additiveColRatio s d) n -
        ((d : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d.factorial : ℝ) * γ)) / additiveDenomF d)
      atTop (nhds 0) := by
  have hne_d : NeZero d := ⟨by omega⟩
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let cCoeff : Fin d → ℝ := fun p ↦ (2 * (d.factorial : ℝ) / γ) * pairProfileAsympCoeff d d p.1
  let rLim : Fin d → ℝ := fun p ↦ additiveLimRatio (d - p.1)
  let α : Fin d → ℝ := fun p ↦ (d : ℝ) - p.1
  let j₀ : Fin d := ⟨0, hd⟩
  have hc : ∀ p : Fin d, 0 < cCoeff p := fun p ↦
    mul_pos (by positivity) (pairProfileAsympCoeff_pos d d p.1)
  have hr : ∀ p : Fin d, 0 < rLim p ∧ rLim p < 1 := fun p ↦
    ⟨additiveLimRatio_pos _, additiveLimRatio_lt_one (by omega)⟩
  have hα : ∃ p : Fin d, 0 < α p := ⟨j₀, by simp only [α, j₀, Nat.cast_zero]; linarith⟩
  have hJ : maximizerSet α rLim = {j₀} := maximizerSet_additiveWeak
  have hmain := tendsto_thresholdReal_sub_logb2 hc hr hα
    (eventually_qSeq_pos_of_asymp hc (additiveWeakQ_asymp d hγ))
    (eventually_additiveColRatio_range hs) (additiveWeakQ_asymp d hγ)
    (fun p ↦ qNormAdditive_sub_additiveLimRatio_isLittleO_inv_log p.2 hs)
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun p ↦ α p / (- Real.logb 2 (rLim p))) =
      (d : ℝ) / additiveDenomF d := by
    rw [sup'_div_neg_logb2_eq_of_maximizerSet_singleton hr hJ]
    dsimp only [α, rLim, j₀]
    rw [Nat.sub_zero, Nat.cast_zero, sub_zero, ← additiveDenomF_eq_neg_logb2]
  have hconst : limitConst cCoeff rLim α =
      - Real.logb 2 ((d.factorial : ℝ) * γ) / additiveDenomF d := by
    rw [limitConst_eq_logb2_of_maximizerSet_singleton hc hr hJ]
    dsimp only [cCoeff, rLim, j₀]
    rw [Nat.sub_zero, ← additiveDenomF_eq_neg_logb2, pairProfileAsympCoeff_diag, Nat.sub_zero]
    have hdf_ne : (d.factorial : ℝ) ≠ 0 := by positivity
    have hc0 : (2 * (d.factorial : ℝ) / γ) *
        (1 / (2 * ((0 : ℕ).factorial : ℝ) * (d.factorial : ℝ) ^ 2)) =
        (((d.factorial : ℝ) * γ))⁻¹ := by
      rw [show ((0 : ℕ).factorial : ℝ) = 1 by norm_num]; field_simp [hγ.ne', hdf_ne]
    rw [hc0, Real.logb_inv]
  have hFd_ne : additiveDenomF d ≠ 0 := (additiveDenomF_pos hd).ne'
  exact hmain.congr fun n ↦ by rw [hsup, hconst]; field_simp [hFd_ne]; ring

/-- Eventual weak-recovery threshold formula wiring `thresholdN (gammaStar ...)` for
`additiveTestFun` on `subsetsOfCard n d` (`d ≥ 1`, `0 < γ`, $s(n) = \frac{1}{2} n + O(1)$) directly
to `Nat.floor (thresholdReal (additiveWeakQ d γ) (additiveColRatio s d) n) + 1`. -/
theorem eventually_thresholdN_gammaStar_additiveWeak {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / 2 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop,
      thresholdN
          (gammaStar additiveTestFun (subsetsOfCard n d)
            (Measure.uniformOfFinset (subsetsOfCard n d))
            (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
        Nat.floor (thresholdReal (additiveWeakQ d γ) (additiveColRatio s d) n) + 1 := by
  have hne_d : NeZero d := ⟨by omega⟩
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc : ∀ p : Fin d, 0 < (2 * (d.factorial : ℝ) / γ) * pairProfileAsympCoeff d d p.1 :=
    fun p ↦ mul_pos (by positivity) (pairProfileAsympCoeff_pos d d p.1)
  have hev := eventually_thresholdNat_eq_floor_add_one
    (cCoeff := fun p : Fin d ↦ (2 * (d.factorial : ℝ) / γ) * pairProfileAsympCoeff d d p.1)
    (rLim := fun p : Fin d ↦ additiveLimRatio (d - p.1))
    (α := fun p : Fin d ↦ (d : ℝ) - p.1) hc
    (fun p ↦ ⟨additiveLimRatio_pos _, additiveLimRatio_lt_one (by omega)⟩)
    ⟨⟨0, hd⟩, by simp only [Nat.cast_zero]; linarith⟩
    (eventually_qSeq_pos_of_asymp hc (additiveWeakQ_asymp d hγ))
    (eventually_additiveColRatio_range hs) (additiveWeakQ_asymp d hγ)
    (fun p ↦ qNormAdditive_sub_additiveLimRatio_isLittleO_inv_log p.2 hs)
  filter_upwards [eventually_ge_atTop d, hev] with n hdn hfl
  rw [thresholdN_gammaStar_additive_eq_thresholdNat hdn hγ s, hfl]

/-- Eventual weak-recovery threshold formula wiring `thresholdN (gammaStarMin ...)` for
`additiveTestFun` on `subsetsOfCard n d` (`d ≥ 1`, `0 < γ < 1`, $s(n) = \frac{1}{2} n + O(1)$)
directly to `Nat.floor (thresholdReal (additiveWeakQ d γ) (additiveColRatio s d) n) + 1`. -/
theorem eventually_thresholdN_additiveWeak {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {s : ℕ → ℕ}
    (hs : (fun n : ℕ ↦ (s n : ℝ) - (1 / 2 : ℝ) * n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    ∀ᶠ n in atTop,
      thresholdN
          (gammaStarMin additiveTestFun (subsetsOfCard n d)
            (Measure.uniformOfFinset (subsetsOfCard n d))
            (Measure.uniformOfFinset (subsetsOfCard n (s n)))) γ =
        Nat.floor (thresholdReal (additiveWeakQ d γ) (additiveColRatio s d) n) + 1 := by
  filter_upwards [eventually_ge_atTop d, eventually_thresholdN_gammaStar_additiveWeak hd hγ0 hs]
    with n hdn hfl
  rw [thresholdN_gammaStarMin_additive_eq_thresholdNat hdn hγ0 hγ1.le s,
    ← thresholdN_gammaStar_additive_eq_thresholdNat hdn hγ0 s, hfl]

/-- The ratio $(d + 1) / (d / F(d))$ of leading $\log_2 n$ coefficients between exact and weak
additive recovery diverges to $\infty$ as $d \to \infty$. -/
theorem tendsto_additiveLeadingRatio_atTop :
    Tendsto (fun d : ℕ ↦ ((d : ℝ) + 1) / ((d : ℝ) / additiveDenomF d)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_additiveDenomF_atTop
  filter_upwards [eventually_ge_atTop 1] with d hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hFd_pos : 0 < additiveDenomF d := additiveDenomF_pos hd1
  rw [show ((d : ℝ) + 1) / ((d : ℝ) / additiveDenomF d) =
    (1 + 1 / (d : ℝ)) * additiveDenomF d by field_simp [hd_pos.ne', hFd_pos.ne']]
  have hnn : 0 ≤ 1 / (d : ℝ) := by positivity
  nlinarith

/-! ### Repaired sparse-regime Stirling expansions ($0 < \beta < 1$) -/

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu_bounds := abs_le.mp hu
  have h1u_pos : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hlo : -(2 * |u|) ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h1u_pos)
    rw [Real.log_div one_ne_zero h1u_pos.ne', Real.log_one, zero_sub] at h
    have hfrac : 1 / (1 + u) - 1 = (-u) / (1 + u) := by field_simp [h1u_pos.ne']; ring
    have hle_abs : (-u) / (1 + u) ≤ 2 * |u| := by
      rw [div_le_iff₀ h1u_pos]; nlinarith [neg_le_abs u, abs_nonneg u]
    linarith
  exact abs_le.mpr ⟨hlo, le_trans hup (le_trans (le_abs_self u) (by linarith [abs_nonneg u]))⟩

private lemma tendsto_nat_seq_of_sub_rpow_isBigO_one {β : ℝ} (hβ : 0 < β) {d : ℕ → ℕ}
    (hd : (fun n : ℕ ↦ (d n : ℝ) - (n : ℝ) ^ β) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto d atTop atTop := by
  obtain ⟨C, hC⟩ := hd.bound
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  rw [tendsto_atTop]
  intro M
  filter_upwards [hC, hrpow.eventually_ge_atTop ((M : ℝ) + |C| + 1)] with n hn hge
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hn
  have hdn_ge : (M : ℝ) ≤ (d n : ℝ) := by linarith [(abs_le.mp hn).1, le_abs_self C]
  exact_mod_cast hdn_ge

private lemma isBigO_inv_of_sub_rpow_isBigO_one {β : ℝ} (hβ : 0 < β) {d : ℕ → ℕ}
    (hd : (fun n : ℕ ↦ (d n : ℝ) - (n : ℝ) ^ β) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ (1 : ℝ) / (d n : ℝ)) =O[atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ β) := by
  obtain ⟨C, hC⟩ := hd.bound
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hC, hrpow.eventually_ge_atTop (2 * |C| + 2)] with n hn hge
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hn
  have hdn_ge : (1 / 2 : ℝ) * (n : ℝ) ^ β ≤ (d n : ℝ) := by
    linarith [(abs_le.mp hn).1, le_abs_self C]
  have hx_pos : 0 < (n : ℝ) ^ β := by linarith [abs_nonneg C]
  have hdn_pos : (0 : ℝ) < (d n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_le_iff₀ hdn_pos]
  calc
    (1 : ℝ) = (2 * (1 / (n : ℝ) ^ β)) * ((1 / 2 : ℝ) * (n : ℝ) ^ β) := by field_simp [hx_pos.ne']
    _ ≤ (2 * (1 / (n : ℝ) ^ β)) * (d n : ℝ) := mul_le_mul_of_nonneg_left hdn_ge (by positivity)

private lemma isBigO_log_sub_rpow_inv {β : ℝ} (hβ : 0 < β) {d : ℕ → ℕ}
    (hd : (fun n : ℕ ↦ (d n : ℝ) - (n : ℝ) ^ β) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦ Real.log (d n : ℝ) - β * Real.log (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ β) ∧
    (fun n : ℕ ↦ (d n : ℝ) * (Real.log (d n : ℝ) - β * Real.log (n : ℝ))) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := hd.bound
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n in atTop,
      |Real.log (d n : ℝ) - β * Real.log (n : ℝ)| ≤ 2 * |C| * ((1 : ℝ) / (n : ℝ) ^ β) ∧
      |(d n : ℝ) * (Real.log (d n : ℝ) - β * Real.log (n : ℝ))| ≤ 3 * |C| := by
    filter_upwards [hC, eventually_ge_atTop 2, hrpow.eventually_ge_atTop (2 * |C| + 2)]
      with n hn hn2 hx_ge
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hx_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    have hC_ge : |(d n : ℝ) - (n : ℝ) ^ β| ≤ |C| := le_trans hn (le_abs_self C)
    let u : ℝ := ((d n : ℝ) - (n : ℝ) ^ β) / (n : ℝ) ^ β
    have hu_abs : |u| ≤ |C| / (n : ℝ) ^ β := by
      dsimp only [u]; rw [abs_div, abs_of_pos hx_pos]
      exact div_le_div_of_nonneg_right hC_ge hx_pos.le
    have hu_half : |u| ≤ 1 / 2 :=
      le_trans hu_abs ((div_le_div_iff₀ hx_pos (by norm_num)).mpr (by linarith [abs_nonneg C]))
    have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu_half).1]
    have hdn_eq : (d n : ℝ) = (n : ℝ) ^ β * (1 + u) := by
      dsimp only [u]; field_simp [hx_pos.ne']; ring
    have hlog_eq : Real.log (d n : ℝ) - β * Real.log (n : ℝ) = Real.log (1 + u) := by
      rw [hdn_eq, Real.log_mul hx_pos.ne' h1u_pos.ne', Real.log_rpow hn_pos]; ring
    have hlog_u := abs_log_one_add_le hu_half
    refine ⟨?_, ?_⟩
    · rw [hlog_eq]
      calc
        |Real.log (1 + u)| ≤ 2 * (|C| / (n : ℝ) ^ β) :=
          le_trans hlog_u (mul_le_mul_of_nonneg_left hu_abs zero_le_two)
        _ = 2 * |C| * ((1 : ℝ) / (n : ℝ) ^ β) := by ring
    · rw [hlog_eq, hdn_eq, abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_pos h1u_pos]
      have h1u_le : 1 + u ≤ 3 / 2 := by linarith [(abs_le.mp hu_half).2]
      calc
        (n : ℝ) ^ β * (1 + u) * |Real.log (1 + u)|
            ≤ (n : ℝ) ^ β * (3 / 2) * (2 * (|C| / (n : ℝ) ^ β)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1u_le hx_pos.le)
                (le_trans hlog_u (mul_le_mul_of_nonneg_left hu_abs zero_le_two))
                (abs_nonneg _) (by positivity)
        _ = 3 * |C| := by field_simp [hx_pos.ne']
  refine ⟨IsBigO.of_bound (2 * |C|) ?_, IsBigO.of_bound (3 * |C|) ?_⟩
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hx_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; exact hn.1
  · filter_upwards [hev] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]; exact hn.2

private lemma isBigO_rpow_inv_one {β : ℝ} (hβ : 0 < β) :
    (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ β) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hrpow.eventually_ge_atTop 1] with n hn1
  have hx_pos : 0 < (n : ℝ) ^ β := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_one, one_mul]
  exact div_le_one_of_le₀ hn1 hx_pos.le

private lemma isBigO_nat_floor_rpow_sub (β : ℝ) :
    (fun n : ℕ ↦ (Nat.floor ((n : ℝ) ^ β) : ℝ) - (n : ℝ) ^ β) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  have hle := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) β)
  have hlt : (n : ℝ) ^ β - 1 < (Nat.floor ((n : ℝ) ^ β) : ℝ) := Nat.sub_one_lt_floor _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Repaired sparse-regime Stirling expansion for weak additive recovery (Section 5.2, lines
2540–2548): for any $d(n) = n^\beta + O(1)$ with $\beta > 0$ and any $\gamma > 0$,
$\bigl(d(n)\log_2 n - \log_2(d(n)!\gamma)\bigr) / F(d(n)) =
n^\beta (2 + 2(1 - \beta)\log n) / \log(\pi n^\beta) + O(1)$ as $n \to \infty$ (supplying the
factor of $2$ omitted on the constant term in line 2544). -/
theorem isBigO_additiveWeak_sparse {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {d : ℕ → ℕ}
    (hd : (fun n : ℕ ↦ (d n : ℝ) - (n : ℝ) ^ β) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦
        (((d n : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 (((d n).factorial : ℝ) * γ)) /
          additiveDenomF (d n)) -
        ((n : ℝ) ^ β * (2 + 2 * (1 - β) * Real.log (n : ℝ)) /
          Real.log (Real.pi * (n : ℝ) ^ β))) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hd_top := tendsto_nat_seq_of_sub_rpow_isBigO_one hβ hd
  have hinv_d := isBigO_inv_of_sub_rpow_isBigO_one hβ hd
  have hinv_one := isBigO_rpow_inv_one hβ
  obtain ⟨hlog_inv, hmul_log_one⟩ := isBigO_log_sub_rpow_inv hβ hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstirl_d := (isBigO_log_factorial_sub.comp_tendsto hd_top).trans (hinv_d.trans hinv_one)
  have hFd_diff : (fun n : ℕ ↦
      2 * Real.log 2 * additiveDenomF (d n) - Real.log (Real.pi * (n : ℝ) ^ β)) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ β) := by
    have h1 := ((isBigO_additiveDenomF_sub.comp_tendsto hd_top).const_mul_left
      (2 * Real.log 2)).trans hinv_d
    refine (h1.add hlog_inv).congr' ?_ EventuallyEq.rfl
    filter_upwards [hd_top.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hdn1 hn1
    have hdn_pos : (0 : ℝ) < (d n : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hx_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    dsimp only [Function.comp_def]
    rw [Real.logb, Real.log_mul Real.pi_pos.ne' hdn_pos.ne',
      Real.log_mul Real.pi_pos.ne' hx_pos.ne', Real.log_rpow hn_pos]
    field_simp [hlog2_pos.ne']; ring
  let A₁ : ℕ → ℝ := fun n ↦
    2 * ((d n : ℝ) * Real.log (n : ℝ) - Real.log (((d n).factorial : ℝ) * γ))
  let A₂ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ β * (2 + 2 * (1 - β) * Real.log (n : ℝ))
  let B₁ : ℕ → ℝ := fun n ↦ 2 * Real.log 2 * additiveDenomF (d n)
  let B₂ : ℕ → ℝ := fun n ↦ Real.log (Real.pi * (n : ℝ) ^ β)
  have hA_diff : (fun n : ℕ ↦ A₁ n - A₂ n) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
    have hlog_1 : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
      (Real.isLittleO_const_log_atTop.comp_tendsto tendsto_natCast_atTop_atTop).isBigO
    have hbdd := (((((hstirl_d.const_mul_left (-2)).sub (hmul_log_one.const_mul_left 2)).add
      (hd.const_mul_left 2)).sub (hlog_inv.trans hinv_one)).sub
      (isBigO_const_one ℝ (Real.log (2 * Real.pi) + 2 * Real.log γ) atTop)).trans hlog_1
    have hlin_log : (fun n : ℕ ↦
        (2 * (1 - β) * ((d n : ℝ) - (n : ℝ) ^ β) - β) * Real.log (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ)) := by
      have hcoef := (hd.const_mul_left (2 * (1 - β))).sub (isBigO_const_one ℝ β atTop)
      exact (hcoef.mul (isBigO_refl (fun n : ℕ ↦ Real.log (n : ℝ)) atTop)).congr
        (fun _ ↦ rfl) (fun _ ↦ one_mul _)
    refine (hlin_log.add hbdd).congr' ?_ EventuallyEq.rfl
    filter_upwards [hd_top.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hdn1 hn2
    have hdn_pos : (0 : ℝ) < (d n : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < ((d n).factorial : ℝ) := by positivity
    have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    dsimp only [A₁, A₂, Function.comp_def]
    rw [Real.log_mul hfac_pos.ne' hγ.ne',
      show 2 * Real.pi * (d n : ℝ) = (2 * Real.pi) * (d n : ℝ) by ring,
      Real.log_mul h2pi_pos.ne' hdn_pos.ne']; ring
  have hB₂_low : ∀ᶠ n : ℕ in atTop, β * Real.log (n : ℝ) ≤ B₂ n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hx_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    have hlog_pi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
    dsimp only [B₂]
    rw [Real.log_mul Real.pi_pos.ne' hx_pos.ne', Real.log_rpow hn_pos]; linarith
  have hB₁_low : ∀ᶠ n : ℕ in atTop, (β / 2) * Real.log (n : ℝ) ≤ B₁ n := by
    obtain ⟨C_B, hCB⟩ := (hFd_diff.trans hinv_one).bound
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hB₂_low, hCB, hlog_top.eventually_ge_atTop (2 * (|C_B| + 1) / β)]
      with n hB2 hnB hlog_ge
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hnB
    have hhalf : |C_B| + 1 ≤ (β / 2) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hβ).mp hlog_ge; linarith
    dsimp only [B₁, B₂] at hB2 ⊢; linarith [(abs_le.mp hnB).1, le_abs_self C_B]
  have hpart1 : (fun n : ℕ ↦ (A₁ n - A₂ n) / B₁ n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    obtain ⟨C_A, hCA⟩ := hA_diff.bound
    refine IsBigO.of_bound (2 * |C_A| / β) ?_
    filter_upwards [hCA, hB₁_low, eventually_ge_atTop 2] with n hnA hB1 hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hB1_pos : 0 < B₁ n := lt_of_lt_of_le (by positivity) hB1
    rw [Real.norm_of_nonneg hlog_pos.le] at hnA
    rw [norm_div, Real.norm_of_nonneg hB1_pos.le, Real.norm_eq_abs (1 : ℝ), abs_one, mul_one,
      div_le_iff₀ hB1_pos]
    calc
      ‖A₁ n - A₂ n‖ ≤ |C_A| * Real.log (n : ℝ) :=
        le_trans hnA (mul_le_mul_of_nonneg_right (le_abs_self C_A) hlog_pos.le)
      _ = (2 * |C_A| / β) * ((β / 2) * Real.log (n : ℝ)) := by field_simp [hβ.ne']
      _ ≤ (2 * |C_A| / β) * B₁ n := mul_le_mul_of_nonneg_left hB1 (by positivity)
  have hpart2 : (fun n : ℕ ↦ A₂ n * (B₂ n - B₁ n) / (B₁ n * B₂ n)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    obtain ⟨C_B, hCB⟩ := hFd_diff.bound
    refine IsBigO.of_bound ((4 + 4 * |1 - β|) * |C_B| / β ^ 2) ?_
    filter_upwards [hCB, hB₁_low, hB₂_low, eventually_ge_atTop 4] with n hnB hB1 hB2 hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hx_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have he_le : Real.exp 1 ≤ (n : ℝ) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith [exp_one_lt_four]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_le
    have hB1_pos : 0 < B₁ n := lt_of_lt_of_le (by positivity) hB1
    have hB2_ge_beta : β ≤ B₂ n := le_trans (le_mul_of_one_le_right hβ.le hlog_ge1) hB2
    have hB2_pos : 0 < B₂ n := lt_of_lt_of_le hβ hB2_ge_beta
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hnB
    have hB_diff_le : |B₂ n - B₁ n| ≤ |C_B| * ((1 : ℝ) / (n : ℝ) ^ β) := by
      rw [abs_sub_comm]
      exact le_trans hnB (mul_le_mul_of_nonneg_right (le_abs_self C_B) (by positivity))
    have hA2_le : |A₂ n| ≤ (n : ℝ) ^ β * ((2 + 2 * |1 - β|) * Real.log (n : ℝ)) := by
      dsimp only [A₂]; rw [abs_mul, abs_of_pos hx_pos]
      refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
      have h1 : |2 + 2 * (1 - β) * Real.log (n : ℝ)| ≤
          |2| + |2 * (1 - β) * Real.log (n : ℝ)| := abs_add_le _ _
      have h2 : |2 * (1 - β) * Real.log (n : ℝ)| = 2 * |1 - β| * Real.log (n : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two,
          abs_of_pos (lt_of_lt_of_le zero_lt_one hlog_ge1)]
      have h3 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
      nlinarith [abs_nonneg (1 - β)]
    have hnum_le : |A₂ n * (B₂ n - B₁ n)| ≤
        ((2 + 2 * |1 - β|) * |C_B|) * Real.log (n : ℝ) := by
      rw [abs_mul]
      calc
        |A₂ n| * |B₂ n - B₁ n|
            ≤ ((n : ℝ) ^ β * ((2 + 2 * |1 - β|) * Real.log (n : ℝ))) *
                (|C_B| * ((1 : ℝ) / (n : ℝ) ^ β)) :=
              mul_le_mul hA2_le hB_diff_le (abs_nonneg _) (by positivity)
        _ = ((2 + 2 * |1 - β|) * |C_B|) * Real.log (n : ℝ) := by field_simp [hx_pos.ne']
    have hden_ge : (β ^ 2 / 2) * Real.log (n : ℝ) ≤ B₁ n * B₂ n := by
      calc
        (β ^ 2 / 2) * Real.log (n : ℝ) = ((β / 2) * Real.log (n : ℝ)) * β := by ring
        _ ≤ B₁ n * B₂ n := mul_le_mul hB1 hB2_ge_beta hβ.le hB1_pos.le
    have hden_pos : 0 < B₁ n * B₂ n := mul_pos hB1_pos hB2_pos
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hden_pos.le, Real.norm_eq_abs (1 : ℝ),
      abs_one, mul_one, div_le_iff₀ hden_pos]
    calc
      |A₂ n * (B₂ n - B₁ n)| ≤ ((2 + 2 * |1 - β|) * |C_B|) * Real.log (n : ℝ) := hnum_le
      _ = ((4 + 4 * |1 - β|) * |C_B| / β ^ 2) * ((β ^ 2 / 2) * Real.log (n : ℝ)) := by
            field_simp [hβ.ne']; ring
      _ ≤ ((4 + 4 * |1 - β|) * |C_B| / β ^ 2) * (B₁ n * B₂ n) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
  refine (hpart1.add hpart2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hB₁_low, hB₂_low, eventually_ge_atTop 2] with n hB1 hB2 hn2
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hB1_ne : B₁ n ≠ 0 := (lt_of_lt_of_le (by positivity) hB1).ne'
  have hB2_ne : B₂ n ≠ 0 := (lt_of_lt_of_le (by positivity) hB2).ne'
  have hFd_ne : additiveDenomF (d n) ≠ 0 := right_ne_zero_of_mul hB1_ne
  rw [show (A₁ n - A₂ n) / B₁ n + A₂ n * (B₂ n - B₁ n) / (B₁ n * B₂ n) =
    A₁ n / B₁ n - A₂ n / B₂ n by field_simp [hB1_ne, hB2_ne]; ring]
  dsimp only [A₁, A₂, B₁, B₂]; simp only [Real.logb]; field_simp [hlog2_pos.ne', hFd_ne, hB2_ne]

/-- Divergence to $\infty$ of the weak-recovery sparse threshold expression when $0 < \beta < 1$,
$\gamma > 0$, and $d(n) = n^\beta + O(1)$. -/
theorem tendsto_additiveWeak_sparse_atTop {β γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ)
    {d : ℕ → ℕ} (hd : (fun n : ℕ ↦ (d n : ℝ) - (n : ℝ) ^ β) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦
        ((d n : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 (((d n).factorial : ℝ) * γ)) /
          additiveDenomF (d n))
      atTop atTop := by
  obtain ⟨C, hC⟩ := (isBigO_additiveWeak_sparse hβ0 hγ hd).bound
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  have h1mb : 0 < 1 - β := by linarith
  refine tendsto_atTop_mono' atTop ?_
    ((hrpow.const_mul_atTop (show 0 < 2 * (1 - β) / (β + 1) by positivity)).atTop_add
      (tendsto_const_nhds (x := -|C|)))
  filter_upwards [hC, eventually_ge_atTop 16] with n hn hn16
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hx_pos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
  have hlog_pi_pos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
  have hlog_pi_lt : Real.log Real.pi < Real.log (n : ℝ) := by
    refine Real.log_lt_log Real.pi_pos ?_
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith [Real.pi_le_four]
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans hlog_pi_pos hlog_pi_lt
  have hden_pos : 0 < Real.log (Real.pi * (n : ℝ) ^ β) := by
    rw [Real.log_mul Real.pi_pos.ne' hx_pos.ne', Real.log_rpow hn_pos]; positivity
  have hden_le : Real.log (Real.pi * (n : ℝ) ^ β) ≤ (β + 1) * Real.log (n : ℝ) := by
    rw [Real.log_mul Real.pi_pos.ne' hx_pos.ne', Real.log_rpow hn_pos, add_mul, one_mul]; linarith
  have hmain_ge : (2 * (1 - β) / (β + 1)) * (n : ℝ) ^ β ≤
      (n : ℝ) ^ β * (2 + 2 * (1 - β) * Real.log (n : ℝ)) / Real.log (Real.pi * (n : ℝ) ^ β) := by
    rw [le_div_iff₀ hden_pos]
    calc
      (2 * (1 - β) / (β + 1)) * (n : ℝ) ^ β * Real.log (Real.pi * (n : ℝ) ^ β)
          ≤ (2 * (1 - β) / (β + 1)) * (n : ℝ) ^ β * ((β + 1) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (n : ℝ) ^ β * (2 * (1 - β) * Real.log (n : ℝ)) := by
            field_simp [(by positivity : β + 1 ≠ 0)]
      _ ≤ (n : ℝ) ^ β * (2 + 2 * (1 - β) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
  linarith [(abs_le.mp hn).1, le_abs_self C]

/-- Repaired sparse-regime Stirling expansion for exact additive recovery (Section 5.2, lines
2549–2558): for any $d(n) = n^\beta + O(1)$ with $\beta > 0$,
$(d(n) + 1)\log_2 n - \log_2((d(n) - 1)!) - 1 =
((1 - \beta) d(n) + 1 + \beta / 2)\log_2 n + d(n)\log_2 e + O(1)$ as $n \to \infty$. -/
theorem isBigO_additiveExact_sparse {β : ℝ} (hβ : 0 < β) {d : ℕ → ℕ}
    (hd : (fun n : ℕ ↦ (d n : ℝ) - (n : ℝ) ^ β) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun n : ℕ ↦
        (((d n : ℝ) + 1) * Real.logb 2 (n : ℝ) -
          Real.logb 2 (((d n - 1).factorial : ℝ)) - 1) -
        (((1 - β) * (d n : ℝ) + 1 + β / 2) * Real.logb 2 (n : ℝ) +
          (d n : ℝ) * Real.logb 2 (Real.exp 1))) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hd_top := tendsto_nat_seq_of_sub_rpow_isBigO_one hβ hd
  have hinv_d := isBigO_inv_of_sub_rpow_isBigO_one hβ hd
  have hinv_one := isBigO_rpow_inv_one hβ
  obtain ⟨hlog_inv, hmul_log_one⟩ := isBigO_log_sub_rpow_inv hβ hd
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hstirl :=
    (isBigO_logb2_pred_factorial_sub.comp_tendsto hd_top).trans (hinv_d.trans hinv_one)
  refine ((((hstirl.neg_left.sub (hmul_log_one.const_mul_left (1 / Real.log 2))).add
    ((hlog_inv.trans hinv_one).const_mul_left (1 / (2 * Real.log 2)))).sub
    (isBigO_const_one ℝ ((1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi) + 1) atTop))).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [hd_top.eventually_ge_atTop 1] with n hdn1
  have hdn_pos : (0 : ℝ) < (d n : ℝ) := by positivity
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  dsimp only [Function.comp_def]
  rw [Real.logb_div hdn_pos.ne' (Real.exp_pos 1).ne', Real.logb_div h2pi_pos.ne' hdn_pos.ne']
  have hlogb_d : Real.logb 2 (d n : ℝ) = Real.log (d n : ℝ) / Real.log 2 := rfl
  have hlogb_n : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  rw [hlogb_d, hlogb_n]; field_simp [hlog2_ne]; ring

/-- Floor specialization $d(n) = \lfloor n^\beta \rfloor$ of the repaired sparse-regime exact
additive recovery expansion (Section 5.2, lines 2550–2558). -/
theorem isBigO_additiveExact_sparse_floor {β : ℝ} (hβ : 0 < β) :
    (fun n : ℕ ↦
        (((Nat.floor ((n : ℝ) ^ β) : ℝ) + 1) * Real.logb 2 (n : ℝ) -
          Real.logb 2 (((Nat.floor ((n : ℝ) ^ β) - 1).factorial : ℝ)) - 1) -
        (((1 - β) * (Nat.floor ((n : ℝ) ^ β) : ℝ) + 1 + β / 2) * Real.logb 2 (n : ℝ) +
          (Nat.floor ((n : ℝ) ^ β) : ℝ) * Real.logb 2 (Real.exp 1))) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  isBigO_additiveExact_sparse hβ (isBigO_nat_floor_rpow_sub β)

/-- Divergence to $\infty$ of the exact-recovery sparse threshold expression at
$d(n) = \lfloor n^\beta \rfloor$ when $0 < \beta < 1$. -/
theorem tendsto_additiveExact_sparse_floor_atTop {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n : ℕ ↦
        ((Nat.floor ((n : ℝ) ^ β) : ℝ) + 1) * Real.logb 2 (n : ℝ) -
          Real.logb 2 (((Nat.floor ((n : ℝ) ^ β) - 1).factorial : ℝ)) - 1)
      atTop atTop := by
  obtain ⟨C, hC⟩ := (isBigO_additiveExact_sparse_floor hβ0).bound
  have hd_top := tendsto_nat_seq_of_sub_rpow_isBigO_one hβ0 (isBigO_nat_floor_rpow_sub β)
  have h1mb : 0 ≤ 1 - β := by linarith
  have hloge_pos : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hfloor_top : Tendsto (fun n : ℕ ↦ (Nat.floor ((n : ℝ) ^ β) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd_top
  refine tendsto_atTop_mono' atTop ?_
    ((hfloor_top.const_mul_atTop hloge_pos).atTop_add (tendsto_const_nhds (x := -|C|)))
  filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hn
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))).le
  have hcoef_nn : 0 ≤ (1 - β) * (Nat.floor ((n : ℝ) ^ β) : ℝ) + 1 + β / 2 := by positivity
  have hprod_nn : 0 ≤ ((1 - β) * (Nat.floor ((n : ℝ) ^ β) : ℝ) + 1 + β / 2) *
      Real.logb 2 (n : ℝ) := mul_nonneg hcoef_nn hlogn_nn
  linarith [(abs_le.mp hn).1, le_abs_self C]

end Papers.arxiv_2101_06130
