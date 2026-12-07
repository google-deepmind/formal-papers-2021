module

/- Source paper attribution (adapted work):
   Adapted from: Meysam Mahjoob, Seyed Sajjad Fazeli, Soodabeh Milanlouei, and Leyla Sadat
   Tavassoli, "A Modified Adaptive Genetic Algorithm for Multi-product Multi-period Inventory
   Routing Problem", arXiv:2104.09031 (v2), https://arxiv.org/abs/2104.09031.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2104_09031.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Genetic Operators for the Modified Adaptive Genetic Algorithm (`arXiv:2104.09031v2`)

Formalization of the genetic operators and adaptive parameter rules in Sections 3.1.3–3.1.6 of
Mahjoob, Fazeli, Milanlouei, and Tavassoli (`arXiv:2104.09031v2`):

1. Complementary-cost roulette-wheel selection (``, Algorithm 1), establishing
   probability distribution axioms under explicit population non-degeneracy (`2 ≤ n`,
   `∀ c, 0 ≤ f c`, `0 < totalFitness f`, with initial cumulative boundary `g_0 = 0` and prefix sum
   $\sum_{j=1}^c p_j$), finite `PMF` lifting, minimization cost-order reversal, cumulative
   distribution monotonicity, and Lebesgue measure equivalence on `(0, 1]`.
2. Row and column matrix crossover and swap mutation operators (``,
   ``), establishing involution laws, active-gene count conservation,
   row-local and first-period feasibility preservation under crossover, row swap, and non-zero
   column swap, and an explicit counterexample showing that column swap involving period `0` can
   violate first-period service feasibility.
3. Adaptive Genetic Algorithm Operators (``, Algorithm 2), formalizing both the
   literal pseudocode rule and a repaired Mak–Wong–Wang rule with unit-interval clamping,
   proving the literal rule's unreachable `else` branch, inversion on moderate improvements,
   mutation-rate jump independent of `mr`, and monotonicity and ratio-conservation properties of
   the repaired step.

## Main declarations (`namespace Papers.arxiv_2104_09031`)

- **Roulette-wheel selection**:
  `totalFitness`, `rouletteProb`, `rouletteCDF`, `rouletteInterval`,
  `rouletteProb_nonneg`, `sum_rouletteProb_eq_one`, `isProbDist_rouletteProb`, `roulettePMF`,
  `rouletteProb_le_rouletteProb_iff`, `rouletteProb_lt_rouletteProb_iff`, `rouletteProb_const`,
  `rouletteCDF_zero`, `rouletteCDF_succ`, `rouletteCDF_last`, `monotone_rouletteCDF`,
  `pairwise_disjoint_rouletteInterval`, `iUnion_rouletteInterval`,
  `existsUnique_mem_rouletteInterval`, `rouletteProb_pos_of_mem_rouletteInterval`,
  `volume_rouletteInterval_eq`, `volume_rouletteInterval_eq_roulettePMF`.
- **Crossover and swap mutation**:
  `rowCrossover`, `colCrossover`, `rowSwapMutation`, `colSwapMutation`, `activeGeneCount`,
  `rowCrossover_involutive`, `colCrossover_involutive`, `rowSwapMutation_involutive`,
  `colSwapMutation_involutive`, `activeGeneCount_rowCrossover`, `activeGeneCount_colCrossover`,
  `activeGeneCount_rowSwapMutation`, `activeGeneCount_colSwapMutation`,
  `isFirstPeriodServed_rowCrossover`, `isFirstPeriodServed_colCrossover`,
  `isFirstPeriodServed_rowSwapMutation`, `rowLocal_rowCrossover`,
  `isFirstPeriodServed_colSwapMutation_of_ne_zero`,
  `exists_not_isFirstPeriodServed_colSwapMutation`.
- **Adaptive GA operators**:
  `fitnessImprovementRatio`, `literalAGOStep`, `repairedAGOStep`, `clampUnit`,
  `clampedAGOStep`, `agoTrajectory`, `mem_Icc_agoTrajectory`, `literalAGOStep_dichotomy`,
  `literalAGOStep_ne_else`, `literalAGOStep_default_ne_else`,
  `literalAGOStep_decreases_cr_on_strict_improvement`, `literalAGOStep_independent_of_mr`,
  `literalAGOStep_mr_jump`, `repairedAGOStep_branches_achieved`,
  `repairedAGOStep_mono_offspring`, `clampedAGOStep_mono_offspring`,
  `repairedAGOStep_ratio_conserved`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2104.09031v2`):

- Section 3.1.3 (``, Algorithm 1): `totalFitness`, `rouletteProb`,
  `rouletteCDF`, `rouletteInterval`, `isProbDist_rouletteProb`, `roulettePMF`,
  `rouletteProb_le_rouletteProb_iff`, `rouletteProb_lt_rouletteProb_iff`, `rouletteProb_const`,
  `iUnion_rouletteInterval`, `existsUnique_mem_rouletteInterval`, `volume_rouletteInterval_eq`.
- Section 3.1.4 (``): `rowCrossover`, `colCrossover`,
  `rowCrossover_involutive`, `colCrossover_involutive`, `activeGeneCount_rowCrossover`,
  `activeGeneCount_colCrossover`, `isFirstPeriodServed_rowCrossover`,
  `isFirstPeriodServed_colCrossover`, `rowLocal_rowCrossover`.
- Section 3.1.5 (``): `rowSwapMutation`, `colSwapMutation`, `activeGeneCount`,
  `rowSwapMutation_involutive`, `colSwapMutation_involutive`,
  `activeGeneCount_rowSwapMutation`, `activeGeneCount_colSwapMutation`,
  `isFirstPeriodServed_rowSwapMutation`, `isFirstPeriodServed_colSwapMutation_of_ne_zero`,
  `exists_not_isFirstPeriodServed_colSwapMutation`.
- Section 3.1.6 (``, Algorithm 2): `fitnessImprovementRatio`, `literalAGOStep`,
  `repairedAGOStep`, `clampUnit`, `clampedAGOStep`, `agoTrajectory`, `mem_Icc_agoTrajectory`,
  `literalAGOStep_dichotomy`, `literalAGOStep_ne_else`, `literalAGOStep_default_ne_else`,
  `literalAGOStep_decreases_cr_on_strict_improvement`, `literalAGOStep_independent_of_mr`,
  `literalAGOStep_mr_jump`, `repairedAGOStep_branches_achieved`,
  `repairedAGOStep_mono_offspring`, `clampedAGOStep_mono_offspring`,
  `repairedAGOStep_ratio_conserved`.

## Formalization Notes

Statement discrepancy in `arXiv:2104.09031v2` Section 3.1.6 (``, Algorithm 2):
Algorithm 2 checks `elif` $\bar{F}_{pr}/\bar{F}_{of} - 1 \le 0.1$ (rather than $\le -0.1$), making
its `else` branch unreachable (`literalAGOStep_dichotomy`, `literalAGOStep_ne_else`) and decreasing
rates even when offspring strictly improve by less than $10\%$
(`literalAGOStep_decreases_cr_on_strict_improvement`). Moreover, every branch assigns $mr^{k+1}$ in
terms of $cr^k$ instead of $mr^k$, ignoring `r.mr` (`literalAGOStep_independent_of_mr`,
`literalAGOStep_mr_jump`). Both the literal rule (`literalAGOStep`) and the repaired rule
(`repairedAGOStep`) with unit-interval clamping (`clampedAGOStep`) are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2104_09031

/-! ### Section 3.1.3: Complementary-Cost Roulette-Wheel Selection -/

section RouletteSelection

/-- Total population fitness $F = \sum_{c=1}^{psize} f_c$ for a population of size `n` with
objective cost vector `f : Fin n → ℝ`. -/
def totalFitness {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  ∑ c : Fin n, f c

lemma totalFitness_def {n : ℕ} (f : Fin n → ℝ) :
    totalFitness f = ∑ c : Fin n, f c := rfl

@[simp, grind =]
lemma totalFitness_apply {n : ℕ} (f : Fin n → ℝ) :
    totalFitness f = ∑ c : Fin n, f c := rfl

/-- Complementary-cost roulette-wheel selection probability
$p_c = \frac{F - f_c}{F \times (psize - 1)}$ for chromosome `c : Fin n`. -/
noncomputable def rouletteProb {n : ℕ} (f : Fin n → ℝ) (c : Fin n) : ℝ :=
  (totalFitness f - f c) / (totalFitness f * ((n : ℝ) - 1))

lemma rouletteProb_def {n : ℕ} (f : Fin n → ℝ) (c : Fin n) :
    rouletteProb f c = (totalFitness f - f c) / (totalFitness f * ((n : ℝ) - 1)) := rfl

@[simp, grind =]
lemma rouletteProb_apply {n : ℕ} (f : Fin n → ℝ) (c : Fin n) :
    rouletteProb f c = (totalFitness f - f c) / (totalFitness f * ((n : ℝ) - 1)) := rfl

/-- Cumulative roulette-wheel probability $g_k = \sum_{c < k} p_c$ indexed by `k : Fin (n + 1)`,
with `g_0 = 0` and `g_n = ∑ c, p_c`. -/
noncomputable def rouletteCDF {n : ℕ} (f : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ c : Fin n with c.val < k.val, rouletteProb f c

lemma rouletteCDF_def {n : ℕ} (f : Fin n → ℝ) (k : Fin (n + 1)) :
    rouletteCDF f k = ∑ c : Fin n with c.val < k.val, rouletteProb f c := rfl

lemma rouletteCDF_apply {n : ℕ} (f : Fin n → ℝ) (k : Fin (n + 1)) :
    rouletteCDF f k = ∑ c : Fin n with c.val < k.val, rouletteProb f c := rfl

/-- Half-open selection interval $(g_{c}, g_{c+1}]$ assigned to chromosome `c : Fin n` on the
unit interval. -/
noncomputable def rouletteInterval {n : ℕ} (f : Fin n → ℝ) (c : Fin n) : Set ℝ :=
  Set.Ioc (rouletteCDF f c.castSucc) (rouletteCDF f c.succ)

lemma rouletteInterval_def {n : ℕ} (f : Fin n → ℝ) (c : Fin n) :
    rouletteInterval f c = Set.Ioc (rouletteCDF f c.castSucc) (rouletteCDF f c.succ) := rfl

@[simp, grind =]
lemma mem_rouletteInterval_iff {n : ℕ} (f : Fin n → ℝ) (c : Fin n) (r : ℝ) :
    r ∈ rouletteInterval f c ↔ rouletteCDF f c.castSucc < r ∧ r ≤ rouletteCDF f c.succ :=
  Iff.rfl

private lemma sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Each roulette-wheel selection probability is nonnegative when `2 ≤ n`, every objective cost is
nonnegative, and the total fitness is strictly positive. -/
theorem rouletteProb_nonneg {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n) (hf_nonneg : ∀ c, 0 ≤ f c)
    (hF_pos : 0 < totalFitness f) (c : Fin n) :
    0 ≤ rouletteProb f c := by
  rw [rouletteProb_apply]
  have hfc_le : f c ≤ totalFitness f := by
    rw [totalFitness_apply]
    exact Finset.single_le_sum (fun i _ ↦ hf_nonneg i) (Finset.mem_univ c)
  exact div_nonneg (sub_nonneg.mpr hfc_le) (mul_pos hF_pos (sub_one_pos_of_two_le hn)).le

/-- The complementary-cost roulette-wheel probabilities sum to `1` whenever `2 ≤ n` and the total
fitness is strictly positive. -/
theorem sum_rouletteProb_eq_one {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hF_pos : 0 < totalFitness f) :
    ∑ c : Fin n, rouletteProb f c = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hF_ne : totalFitness f ≠ 0 := hF_pos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn_pos.ne'
  simp_rw [rouletteProb_apply]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← totalFitness_apply]
  field_simp

/-- The complementary-cost roulette-wheel probability vector satisfies
`ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_rouletteProb {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hf_nonneg : ∀ c, 0 ≤ f c) (hF_pos : 0 < totalFitness f) :
    ProbabilityTheory.IsProbDist (rouletteProb f) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨rouletteProb_nonneg hn hf_nonneg hF_pos, sum_rouletteProb_eq_one hn hF_pos⟩

/-- The probability mass function `PMF (Fin n)` associated with complementary-cost roulette-wheel
selection. -/
noncomputable def roulettePMF {n : ℕ} (f : Fin n → ℝ) (hn : 2 ≤ n)
    (hf_nonneg : ∀ c, 0 ≤ f c) (hF_pos : 0 < totalFitness f) : PMF (Fin n) :=
  (isProbDist_rouletteProb hn hf_nonneg hF_pos).toPMF

lemma roulettePMF_def {n : ℕ} (f : Fin n → ℝ) (hn : 2 ≤ n) (hf_nonneg : ∀ c, 0 ≤ f c)
    (hF_pos : 0 < totalFitness f) :
    roulettePMF f hn hf_nonneg hF_pos =
      (isProbDist_rouletteProb hn hf_nonneg hF_pos).toPMF := rfl

@[simp, grind =]
lemma roulettePMF_apply {n : ℕ} (f : Fin n → ℝ) (hn : 2 ≤ n) (hf_nonneg : ∀ c, 0 ≤ f c)
    (hF_pos : 0 < totalFitness f) (c : Fin n) :
    roulettePMF f hn hf_nonneg hF_pos c = ENNReal.ofReal (rouletteProb f c) :=
  (isProbDist_rouletteProb hn hf_nonneg hF_pos).toPMF_apply c

/-- Cost-order reversal for minimization: chromosome `c₁` has at least as large a selection
probability as `c₂` if and only if its objective cost is at most that of `c₂`. -/
theorem rouletteProb_le_rouletteProb_iff {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hF_pos : 0 < totalFitness f) (c₁ c₂ : Fin n) :
    rouletteProb f c₂ ≤ rouletteProb f c₁ ↔ f c₁ ≤ f c₂ := by
  have hden_pos : 0 < totalFitness f * ((n : ℝ) - 1) :=
    mul_pos hF_pos (sub_one_pos_of_two_le hn)
  rw [rouletteProb_apply, rouletteProb_apply, div_le_div_iff_of_pos_right hden_pos,
    sub_le_sub_iff_left]

/-- Strict cost-order reversal for minimization: strictly lower objective cost yields strictly
higher selection probability. -/
theorem rouletteProb_lt_rouletteProb_iff {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hF_pos : 0 < totalFitness f) (c₁ c₂ : Fin n) :
    rouletteProb f c₂ < rouletteProb f c₁ ↔ f c₁ < f c₂ := by
  have hden_pos : 0 < totalFitness f * ((n : ℝ) - 1) :=
    mul_pos hF_pos (sub_one_pos_of_two_le hn)
  rw [rouletteProb_apply, rouletteProb_apply, div_lt_div_iff_of_pos_right hden_pos,
    sub_lt_sub_iff_left]

/-- Equal positive objective costs across the population produce the uniform selection
probability `1 / n`. -/
theorem rouletteProb_const {n : ℕ} {f : Fin n → ℝ} {v : ℝ} (hn : 2 ≤ n) (hv : 0 < v)
    (hf : ∀ c, f c = v) (c : Fin n) :
    rouletteProb f c = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hF : totalFitness f = (n : ℝ) * v := by
    rw [totalFitness_apply]
    simp [hf]
  rw [rouletteProb_apply, hF, hf c]
  have hv_ne : v ≠ 0 := hv.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  field_simp

@[simp, grind =]
lemma rouletteCDF_zero {n : ℕ} (f : Fin n → ℝ) : rouletteCDF f 0 = 0 := by
  rw [rouletteCDF_apply]
  simp

@[simp, grind =]
lemma rouletteCDF_succ {n : ℕ} (f : Fin n → ℝ) (c : Fin n) :
    rouletteCDF f c.succ = rouletteCDF f c.castSucc + rouletteProb f c := by
  rw [rouletteCDF_apply, rouletteCDF_apply]
  have hsub :
      Finset.univ.filter (fun i : Fin n ↦ i.val < c.succ.val) =
        insert c (Finset.univ.filter (fun i : Fin n ↦ i.val < c.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
    rw [le_iff_lt_or_eq, Fin.ext_iff, or_comm]
  have hnotmem : c ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < c.castSucc.val) := by
    simp [Fin.val_castSucc]
  rw [hsub, Finset.sum_insert hnotmem, add_comm]

/-- The final cumulative roulette-wheel probability equals `1` when `2 ≤ n` and
`0 < totalFitness f`. -/
theorem rouletteCDF_last {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hF_pos : 0 < totalFitness f) :
    rouletteCDF f (Fin.last n) = 1 := by
  rw [rouletteCDF_apply]
  have hfilt : Finset.univ.filter (fun c : Fin n ↦ c.val < (Fin.last n).val) = Finset.univ := by
    ext c
    simp [Fin.val_last]
  rw [hfilt]
  exact sum_rouletteProb_eq_one hn hF_pos

/-- The cumulative roulette-wheel distribution is monotone on `Fin (n + 1)`. -/
theorem monotone_rouletteCDF {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n) (hf_nonneg : ∀ c, 0 ≤ f c)
    (hF_pos : 0 < totalFitness f) :
    Monotone (rouletteCDF f) := by
  intro j k hjk
  rw [rouletteCDF_apply, rouletteCDF_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact lt_of_lt_of_le hc hjk
  · intro c _ _
    exact rouletteProb_nonneg hn hf_nonneg hF_pos c

/-- Distinct chromosomes receive pairwise disjoint roulette-wheel intervals. -/
theorem pairwise_disjoint_rouletteInterval {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hf_nonneg : ∀ c, 0 ≤ f c) (hF_pos : 0 < totalFitness f) :
    Pairwise (Function.onFun Disjoint (rouletteInterval f)) := by
  intro c₁ c₂ hne
  have hmono := monotone_rouletteCDF hn hf_nonneg hF_pos
  rw [Function.onFun, Set.disjoint_left]
  intro r hr₁ hr₂
  rw [mem_rouletteInterval_iff] at hr₁ hr₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : c₁.succ ≤ c₂.castSucc := hlt
    have hc : rouletteCDF f c₁.succ ≤ rouletteCDF f c₂.castSucc := hmono hle
    linarith
  · have hle : c₂.succ ≤ c₁.castSucc := hgt
    have hc : rouletteCDF f c₂.succ ≤ rouletteCDF f c₁.castSucc := hmono hle
    linarith

/-- The roulette-wheel intervals partition the half-open unit interval `(0, 1]`. -/
theorem iUnion_rouletteInterval {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hf_nonneg : ∀ c, 0 ≤ f c) (hF_pos : 0 < totalFitness f) :
    (⋃ c : Fin n, rouletteInterval f c) = Set.Ioc 0 1 := by
  have hmono := monotone_rouletteCDF hn hf_nonneg hF_pos
  have hlast := rouletteCDF_last hn hF_pos
  ext r
  simp only [Set.mem_iUnion, mem_rouletteInterval_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨c, hlo, hhi⟩
    have h0 : 0 ≤ rouletteCDF f c.castSucc := by
      simpa only [rouletteCDF_zero] using hmono (Fin.zero_le c.castSucc)
    have h1 : rouletteCDF f c.succ ≤ 1 := by
      simpa only [hlast] using hmono (Fin.le_last c.succ)
    exact ⟨lt_of_le_of_lt h0 hlo, le_trans hhi h1⟩
  · rintro ⟨hr0, hr1⟩
    let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k : Fin (n + 1) ↦ r ≤ rouletteCDF f k)
    have hS_nonempty : S.Nonempty := ⟨Fin.last n, by simp [S, hlast, hr1]⟩
    obtain ⟨k, hk_mem, hk_le⟩ : ∃ k ∈ S, ∀ j ∈ S, k ≤ j :=
      ⟨S.min' hS_nonempty, S.min'_mem hS_nonempty, fun j hj ↦ S.min'_le j hj⟩
    have hk_cdf : r ≤ rouletteCDF f k := (Finset.mem_filter.mp hk_mem).2
    revert hk_le hk_cdf
    cases k using Fin.cases with
    | zero =>
      intro _ hk_cdf
      rw [rouletteCDF_zero] at hk_cdf
      linarith
    | succ c =>
      intro hk_le hk_cdf
      refine ⟨c, ?_, hk_cdf⟩
      by_contra hnot
      push Not at hnot
      have hc_mem : c.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle : c.succ ≤ c.castSucc := hk_le c.castSucc hc_mem
      have hval : c.val + 1 ≤ c.val := hle
      omega

/-- Any chromosome whose roulette-wheel interval contains a point `r` has strictly positive
selection probability. -/
lemma rouletteProb_pos_of_mem_rouletteInterval {n : ℕ} {f : Fin n → ℝ} {c : Fin n} {r : ℝ}
    (hr : r ∈ rouletteInterval f c) :
    0 < rouletteProb f c := by
  rw [mem_rouletteInterval_iff, rouletteCDF_succ] at hr
  linarith

/-- Every `r ∈ (0, 1]` belongs to `rouletteInterval f c` for a unique chromosome `c : Fin n`. -/
theorem existsUnique_mem_rouletteInterval {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hf_nonneg : ∀ c, 0 ≤ f c) (hF_pos : 0 < totalFitness f) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! c : Fin n, r ∈ rouletteInterval f c := by
  have hr' : r ∈ ⋃ c : Fin n, rouletteInterval f c := by
    rwa [iUnion_rouletteInterval hn hf_nonneg hF_pos]
  rcases Set.mem_iUnion.mp hr' with ⟨c, hc⟩
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  by_contra hne
  exact (pairwise_disjoint_rouletteInterval hn hf_nonneg hF_pos hne).notMem_of_mem_left hc' hc

/-- The Lebesgue measure of chromosome `c`'s roulette-wheel interval equals
`ENNReal.ofReal (p_c)`. -/
theorem volume_rouletteInterval_eq {n : ℕ} (f : Fin n → ℝ) (c : Fin n) :
    MeasureTheory.volume (rouletteInterval f c) = ENNReal.ofReal (rouletteProb f c) := by
  rw [rouletteInterval_def, Real.volume_Ioc, rouletteCDF_succ, add_sub_cancel_left]

/-- Under valid roulette-wheel conditions, the Lebesgue measure of `rouletteInterval f c` agrees
exactly with the mass assigned by `roulettePMF`. -/
theorem volume_rouletteInterval_eq_roulettePMF {n : ℕ} {f : Fin n → ℝ} (hn : 2 ≤ n)
    (hf_nonneg : ∀ c, 0 ≤ f c) (hF_pos : 0 < totalFitness f) (c : Fin n) :
    MeasureTheory.volume (rouletteInterval f c) = roulettePMF f hn hf_nonneg hF_pos c := by
  rw [volume_rouletteInterval_eq, roulettePMF_apply]

end RouletteSelection

/-! ### Sections 3.1.4 & 3.1.5: Matrix Crossover and Swap Mutation Operators -/

section CrossoverAndMutation

/-- Row crossover exchanging row `i₀` between parent chromosomes `A` and `B`. -/
def rowCrossover {I : Type*} [DecidableEq I] {H : ℕ} (A B : Chromosome I H) (i₀ : I) :
    Chromosome I H × Chromosome I H :=
  (fun i t ↦ if i = i₀ then B i t else A i t, fun i t ↦ if i = i₀ then A i t else B i t)

lemma rowCrossover_def {I : Type*} [DecidableEq I] {H : ℕ} (A B : Chromosome I H) (i₀ : I) :
    rowCrossover A B i₀ =
      (fun i t ↦ if i = i₀ then B i t else A i t,
        fun i t ↦ if i = i₀ then A i t else B i t) := rfl

@[simp, grind =]
lemma rowCrossover_fst {I : Type*} [DecidableEq I] {H : ℕ} (A B : Chromosome I H) (i₀ i : I)
    (t : Fin H) :
    (rowCrossover A B i₀).1 i t = if i = i₀ then B i t else A i t := rfl

@[simp, grind =]
lemma rowCrossover_snd {I : Type*} [DecidableEq I] {H : ℕ} (A B : Chromosome I H) (i₀ i : I)
    (t : Fin H) :
    (rowCrossover A B i₀).2 i t = if i = i₀ then A i t else B i t := rfl

/-- Column crossover exchanging column `t₀` between parent chromosomes `A` and `B`. -/
def colCrossover {I : Type*} {H : ℕ} (A B : Chromosome I H) (t₀ : Fin H) :
    Chromosome I H × Chromosome I H :=
  (fun i t ↦ if t = t₀ then B i t else A i t, fun i t ↦ if t = t₀ then A i t else B i t)

lemma colCrossover_def {I : Type*} {H : ℕ} (A B : Chromosome I H) (t₀ : Fin H) :
    colCrossover A B t₀ =
      (fun i t ↦ if t = t₀ then B i t else A i t,
        fun i t ↦ if t = t₀ then A i t else B i t) := rfl

@[simp, grind =]
lemma colCrossover_fst {I : Type*} {H : ℕ} (A B : Chromosome I H) (t₀ : Fin H) (i : I)
    (t : Fin H) :
    (colCrossover A B t₀).1 i t = if t = t₀ then B i t else A i t := rfl

@[simp, grind =]
lemma colCrossover_snd {I : Type*} {H : ℕ} (A B : Chromosome I H) (t₀ : Fin H) (i : I)
    (t : Fin H) :
    (colCrossover A B t₀).2 i t = if t = t₀ then A i t else B i t := rfl

/-- Row swap mutation flipping rows `i₁` and `i₂` of chromosome `A`. -/
def rowSwapMutation {I : Type*} [DecidableEq I] {H : ℕ} (A : Chromosome I H) (i₁ i₂ : I) :
    Chromosome I H :=
  fun i t ↦ A (Equiv.swap i₁ i₂ i) t

lemma rowSwapMutation_def {I : Type*} [DecidableEq I] {H : ℕ} (A : Chromosome I H) (i₁ i₂ : I) :
    rowSwapMutation A i₁ i₂ = fun i t ↦ A (Equiv.swap i₁ i₂ i) t := rfl

@[simp, grind =]
lemma rowSwapMutation_apply {I : Type*} [DecidableEq I] {H : ℕ} (A : Chromosome I H)
    (i₁ i₂ i : I) (t : Fin H) :
    rowSwapMutation A i₁ i₂ i t = A (Equiv.swap i₁ i₂ i) t := rfl

/-- Column swap mutation flipping columns `t₁` and `t₂` of chromosome `A`. -/
def colSwapMutation {I : Type*} {H : ℕ} (A : Chromosome I H) (t₁ t₂ : Fin H) :
    Chromosome I H :=
  fun i t ↦ A i (Equiv.swap t₁ t₂ t)

lemma colSwapMutation_def {I : Type*} {H : ℕ} (A : Chromosome I H) (t₁ t₂ : Fin H) :
    colSwapMutation A t₁ t₂ = fun i t ↦ A i (Equiv.swap t₁ t₂ t) := rfl

@[simp, grind =]
lemma colSwapMutation_apply {I : Type*} {H : ℕ} (A : Chromosome I H) (t₁ t₂ : Fin H) (i : I)
    (t : Fin H) :
    colSwapMutation A t₁ t₂ i t = A i (Equiv.swap t₁ t₂ t) := rfl

/-- Number of active delivery genes (`true` entries) in chromosome `A`. -/
def activeGeneCount {I : Type*} [Fintype I] {H : ℕ} (A : Chromosome I H) : ℕ :=
  ((Finset.univ : Finset (I × Fin H)).filter (fun p ↦ A p.1 p.2 = true)).card

lemma activeGeneCount_def {I : Type*} [Fintype I] {H : ℕ} (A : Chromosome I H) :
    activeGeneCount A =
      ((Finset.univ : Finset (I × Fin H)).filter (fun p ↦ A p.1 p.2 = true)).card := rfl

@[simp, grind =]
lemma activeGeneCount_apply {I : Type*} [Fintype I] {H : ℕ} (A : Chromosome I H) :
    activeGeneCount A =
      ((Finset.univ : Finset (I × Fin H)).filter (fun p ↦ A p.1 p.2 = true)).card := rfl

/-- Applying `rowCrossover` twice on the same row `i₀` recovers `(A, B)`. -/
theorem rowCrossover_involutive {I : Type*} [DecidableEq I] {H : ℕ} (A B : Chromosome I H)
    (i₀ : I) :
    rowCrossover (rowCrossover A B i₀).1 (rowCrossover A B i₀).2 i₀ = (A, B) := by
  ext i t <;> simp <;> split_ifs <;> rfl

/-- Applying `colCrossover` twice on the same column `t₀` recovers `(A, B)`. -/
theorem colCrossover_involutive {I : Type*} {H : ℕ} (A B : Chromosome I H) (t₀ : Fin H) :
    colCrossover (colCrossover A B t₀).1 (colCrossover A B t₀).2 t₀ = (A, B) := by
  ext i t <;> simp <;> split_ifs <;> rfl

/-- Applying `rowSwapMutation` twice on the same row pair `(i₁, i₂)` recovers `A`. -/
theorem rowSwapMutation_involutive {I : Type*} [DecidableEq I] {H : ℕ} (A : Chromosome I H)
    (i₁ i₂ : I) :
    rowSwapMutation (rowSwapMutation A i₁ i₂) i₁ i₂ = A := by
  ext i t
  simp

/-- Applying `colSwapMutation` twice on the same column pair `(t₁, t₂)` recovers `A`. -/
theorem colSwapMutation_involutive {I : Type*} {H : ℕ} (A : Chromosome I H) (t₁ t₂ : Fin H) :
    colSwapMutation (colSwapMutation A t₁ t₂) t₁ t₂ = A := by
  ext i t
  simp

private lemma activeGeneCount_eq_sum {I : Type*} [Fintype I] {H : ℕ} (A : Chromosome I H) :
    activeGeneCount A = ∑ p : I × Fin H, if A p.1 p.2 = true then 1 else 0 := by
  rw [activeGeneCount_apply, Finset.card_filter]

/-- Row crossover conserves total active delivery genes across the parent and offspring pairs. -/
theorem activeGeneCount_rowCrossover {I : Type*} [Fintype I] [DecidableEq I] {H : ℕ}
    (A B : Chromosome I H) (i₀ : I) :
    activeGeneCount (rowCrossover A B i₀).1 + activeGeneCount (rowCrossover A B i₀).2 =
      activeGeneCount A + activeGeneCount B := by
  simp only [activeGeneCount_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 = i₀ <;> simp [hp, add_comm]

/-- Column crossover conserves total active delivery genes across the parent and offspring
pairs. -/
theorem activeGeneCount_colCrossover {I : Type*} [Fintype I] {H : ℕ} (A B : Chromosome I H)
    (t₀ : Fin H) :
    activeGeneCount (colCrossover A B t₀).1 + activeGeneCount (colCrossover A B t₀).2 =
      activeGeneCount A + activeGeneCount B := by
  simp only [activeGeneCount_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.2 = t₀ <;> simp [hp, add_comm]

/-- Row swap mutation preserves the active gene count of `A`. -/
theorem activeGeneCount_rowSwapMutation {I : Type*} [Fintype I] [DecidableEq I] {H : ℕ}
    (A : Chromosome I H) (i₁ i₂ : I) :
    activeGeneCount (rowSwapMutation A i₁ i₂) = activeGeneCount A := by
  rw [activeGeneCount_eq_sum, activeGeneCount_eq_sum]
  simp_rw [rowSwapMutation_apply]
  let e : I × Fin H ≃ I × Fin H := (Equiv.swap i₁ i₂).prodCongr (Equiv.refl (Fin H))
  exact Equiv.sum_comp e (fun p : I × Fin H ↦ if A p.1 p.2 = true then 1 else 0)

/-- Column swap mutation preserves the active gene count of `A`. -/
theorem activeGeneCount_colSwapMutation {I : Type*} [Fintype I] {H : ℕ} (A : Chromosome I H)
    (t₁ t₂ : Fin H) :
    activeGeneCount (colSwapMutation A t₁ t₂) = activeGeneCount A := by
  rw [activeGeneCount_eq_sum, activeGeneCount_eq_sum]
  simp_rw [colSwapMutation_apply]
  let e : I × Fin H ≃ I × Fin H := (Equiv.refl I).prodCongr (Equiv.swap t₁ t₂)
  exact Equiv.sum_comp e (fun p : I × Fin H ↦ if A p.1 p.2 = true then 1 else 0)

/-- Row crossover preserves first-period service feasibility `IsFirstPeriodServed` in both
offspring. -/
theorem isFirstPeriodServed_rowCrossover {I : Type*} [DecidableEq I] {H : ℕ}
    {A B : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (hB : IsFirstPeriodServed B)
    (i₀ : I) :
    IsFirstPeriodServed (rowCrossover A B i₀).1 ∧
      IsFirstPeriodServed (rowCrossover A B i₀).2 := by
  rw [isFirstPeriodServed_iff] at hA hB
  simp only [isFirstPeriodServed_iff, rowCrossover_fst, rowCrossover_snd]
  constructor <;> intro i <;> split_ifs <;> simp [hA i, hB i]

/-- Column crossover preserves first-period service feasibility `IsFirstPeriodServed` in both
offspring. -/
theorem isFirstPeriodServed_colCrossover {I : Type*} {H : ℕ} {A B : Chromosome I (H + 1)}
    (hA : IsFirstPeriodServed A) (hB : IsFirstPeriodServed B) (t₀ : Fin (H + 1)) :
    IsFirstPeriodServed (colCrossover A B t₀).1 ∧
      IsFirstPeriodServed (colCrossover A B t₀).2 := by
  rw [isFirstPeriodServed_iff] at hA hB
  simp only [isFirstPeriodServed_iff, colCrossover_fst, colCrossover_snd]
  constructor <;> intro i <;> split_ifs <;> simp [hA i, hB i]

/-- Row swap mutation preserves first-period service feasibility `IsFirstPeriodServed` for every
pair of rows `(i₁, i₂)`. -/
theorem isFirstPeriodServed_rowSwapMutation {I : Type*} [DecidableEq I] {H : ℕ}
    {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) (i₁ i₂ : I) :
    IsFirstPeriodServed (rowSwapMutation A i₁ i₂) := by
  rw [isFirstPeriodServed_iff] at hA ⊢
  intro i
  rw [rowSwapMutation_apply]
  exact hA (Equiv.swap i₁ i₂ i)

/-- Row crossover preserves any row-local customer property `P` satisfied by both parents in both
offspring. -/
theorem rowLocal_rowCrossover {I : Type*} [DecidableEq I] {H : ℕ}
    (P : I → (Fin H → Bool) → Prop) {A B : Chromosome I H} (hA : ∀ i, P i (A i))
    (hB : ∀ i, P i (B i)) (i₀ : I) :
    (∀ i, P i ((rowCrossover A B i₀).1 i)) ∧ (∀ i, P i ((rowCrossover A B i₀).2 i)) := by
  constructor <;> intro i <;> by_cases hi : i = i₀
  · have hrow : (rowCrossover A B i₀).1 i = B i := by
      ext t
      simp [hi]
    rw [hrow]
    exact hB i
  · have hrow : (rowCrossover A B i₀).1 i = A i := by
      ext t
      simp [hi]
    rw [hrow]
    exact hA i
  · have hrow : (rowCrossover A B i₀).2 i = A i := by
      ext t
      simp [hi]
    rw [hrow]
    exact hA i
  · have hrow : (rowCrossover A B i₀).2 i = B i := by
      ext t
      simp [hi]
    rw [hrow]
    exact hB i

/-- Column swap mutation preserves first-period service feasibility `IsFirstPeriodServed` whenever
neither swapped column is the initial period `0`. -/
theorem isFirstPeriodServed_colSwapMutation_of_ne_zero {I : Type*} {H : ℕ}
    {A : Chromosome I (H + 1)} (hA : IsFirstPeriodServed A) {t₁ t₂ : Fin (H + 1)}
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    IsFirstPeriodServed (colSwapMutation A t₁ t₂) := by
  rw [isFirstPeriodServed_iff] at hA ⊢
  intro i
  rw [colSwapMutation_apply, Equiv.swap_apply_of_ne_of_ne ht₁.symm ht₂.symm]
  exact hA i

/-- Column swap mutation can violate first-period service feasibility `IsFirstPeriodServed` on a
four-customer four-period chromosome. -/
theorem exists_not_isFirstPeriodServed_colSwapMutation :
    ∃ A : Chromosome (Fin 4) 4,
      IsFirstPeriodServed A ∧ ¬ IsFirstPeriodServed (colSwapMutation A 0 1) := by
  refine ⟨fun _ t ↦ decide (t = 0), ?_, ?_⟩
  · rw [isFirstPeriodServed_iff]
    intro i
    simp
  · rw [isFirstPeriodServed_iff]
    push Not
    refine ⟨0, ?_⟩
    simp [colSwapMutation_apply]

end CrossoverAndMutation

/-! ### Section 3.1.6: Adaptive GA Operators (Algorithm 2) -/

section AdaptiveGA

/-- Relative fitness improvement ratio $\bar{F}_{pr} / \bar{F}_{of} - 1$ comparing average parent
and offspring objective costs. -/
noncomputable def fitnessImprovementRatio (avgParent avgOffspring : ℝ) : ℝ :=
  avgParent / avgOffspring - 1

lemma fitnessImprovementRatio_def (avgParent avgOffspring : ℝ) :
    fitnessImprovementRatio avgParent avgOffspring = avgParent / avgOffspring - 1 := rfl

@[simp, grind =]
lemma fitnessImprovementRatio_apply (avgParent avgOffspring : ℝ) :
    fitnessImprovementRatio avgParent avgOffspring = avgParent / avgOffspring - 1 := rfl

/-- Literal adaptive operator update rule testing `0.1 ≤ fitnessImprovementRatio` in the first
branch, `fitnessImprovementRatio ≤ 0.1` in the second branch, and updating both output rates from
the input crossover rate `r.cr`. -/
noncomputable def literalAGOStep (r : AGORates) (avgParent avgOffspring : ℝ) : AGORates :=
  if 0.1 ≤ fitnessImprovementRatio avgParent avgOffspring then
    ⟨r.cr + 0.005, r.cr + 0.05⟩
  else if fitnessImprovementRatio avgParent avgOffspring ≤ 0.1 then
    ⟨r.cr - 0.005, r.cr - 0.05⟩
  else
    ⟨r.cr, r.cr⟩

lemma literalAGOStep_def (r : AGORates) (avgParent avgOffspring : ℝ) :
    literalAGOStep r avgParent avgOffspring =
      if 0.1 ≤ fitnessImprovementRatio avgParent avgOffspring then
        ⟨r.cr + 0.005, r.cr + 0.05⟩
      else if fitnessImprovementRatio avgParent avgOffspring ≤ 0.1 then
        ⟨r.cr - 0.005, r.cr - 0.05⟩
      else
        ⟨r.cr, r.cr⟩ := rfl

@[simp, grind =]
lemma literalAGOStep_apply (r : AGORates) (avgParent avgOffspring : ℝ) :
    literalAGOStep r avgParent avgOffspring =
      if 0.1 ≤ fitnessImprovementRatio avgParent avgOffspring then
        ⟨r.cr + 0.005, r.cr + 0.05⟩
      else if fitnessImprovementRatio avgParent avgOffspring ≤ 0.1 then
        ⟨r.cr - 0.005, r.cr - 0.05⟩
      else
        ⟨r.cr, r.cr⟩ := rfl

/-- Repaired Mak–Wong–Wang adaptive GA operator rate update step, adjusting `mr` relative to `r.mr`
and using symmetric `± 0.1` thresholds. -/
noncomputable def repairedAGOStep (r : AGORates) (avgParent avgOffspring : ℝ) : AGORates :=
  if 0.1 ≤ fitnessImprovementRatio avgParent avgOffspring then
    ⟨r.mr + 0.005, r.cr + 0.05⟩
  else if fitnessImprovementRatio avgParent avgOffspring ≤ -0.1 then
    ⟨r.mr - 0.005, r.cr - 0.05⟩
  else
    r

lemma repairedAGOStep_def (r : AGORates) (avgParent avgOffspring : ℝ) :
    repairedAGOStep r avgParent avgOffspring =
      if 0.1 ≤ fitnessImprovementRatio avgParent avgOffspring then
        ⟨r.mr + 0.005, r.cr + 0.05⟩
      else if fitnessImprovementRatio avgParent avgOffspring ≤ -0.1 then
        ⟨r.mr - 0.005, r.cr - 0.05⟩
      else
        r := rfl

@[simp, grind =]
lemma repairedAGOStep_apply (r : AGORates) (avgParent avgOffspring : ℝ) :
    repairedAGOStep r avgParent avgOffspring =
      if 0.1 ≤ fitnessImprovementRatio avgParent avgOffspring then
        ⟨r.mr + 0.005, r.cr + 0.05⟩
      else if fitnessImprovementRatio avgParent avgOffspring ≤ -0.1 then
        ⟨r.mr - 0.005, r.cr - 0.05⟩
      else
        r := rfl

/-- Projection of a real number onto the unit interval `[0, 1]`. -/
noncomputable def clampUnit (x : ℝ) : ℝ :=
  min 1 (max 0 x)

lemma clampUnit_def (x : ℝ) : clampUnit x = min 1 (max 0 x) := rfl

@[simp, grind =]
lemma clampUnit_apply (x : ℝ) : clampUnit x = min 1 (max 0 x) := rfl

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clampUnit_apply, Set.mem_Icc]
  exact ⟨le_min zero_le_one (le_max_left 0 x), min_le_left 1 _⟩

/-- Unit-interval clamped version of the repaired AGO step. -/
noncomputable def clampedAGOStep (r : AGORates) (avgParent avgOffspring : ℝ) : AGORates :=
  ⟨clampUnit (repairedAGOStep r avgParent avgOffspring).mr,
    clampUnit (repairedAGOStep r avgParent avgOffspring).cr⟩

lemma clampedAGOStep_def (r : AGORates) (avgParent avgOffspring : ℝ) :
    clampedAGOStep r avgParent avgOffspring =
      ⟨clampUnit (repairedAGOStep r avgParent avgOffspring).mr,
        clampUnit (repairedAGOStep r avgParent avgOffspring).cr⟩ := rfl

@[simp, grind =]
lemma clampedAGOStep_apply (r : AGORates) (avgParent avgOffspring : ℝ) :
    clampedAGOStep r avgParent avgOffspring =
      ⟨clampUnit (repairedAGOStep r avgParent avgOffspring).mr,
        clampUnit (repairedAGOStep r avgParent avgOffspring).cr⟩ := rfl

/-- Iterative adaptive rate trajectory generated by `clampedAGOStep` along a sequence of parent and
offspring average fitness pairs `hist : ℕ → ℝ × ℝ`. -/
noncomputable def agoTrajectory (r₀ : AGORates) (hist : ℕ → ℝ × ℝ) : ℕ → AGORates
  | 0 => r₀
  | k + 1 => clampedAGOStep (agoTrajectory r₀ hist k) (hist k).1 (hist k).2

@[simp, grind =]
lemma agoTrajectory_zero (r₀ : AGORates) (hist : ℕ → ℝ × ℝ) :
    agoTrajectory r₀ hist 0 = r₀ := rfl

@[simp, grind =]
lemma agoTrajectory_succ (r₀ : AGORates) (hist : ℕ → ℝ × ℝ) (k : ℕ) :
    agoTrajectory r₀ hist (k + 1) =
      clampedAGOStep (agoTrajectory r₀ hist k) (hist k).1 (hist k).2 := rfl

/-- Every rate pair along `agoTrajectory` remains in `[0, 1] × [0, 1]` provided the initial rates
`r₀` lie in `[0, 1]`. -/
theorem mem_Icc_agoTrajectory {r₀ : AGORates} (hmr : r₀.mr ∈ Set.Icc (0 : ℝ) 1)
    (hcr : r₀.cr ∈ Set.Icc (0 : ℝ) 1) (hist : ℕ → ℝ × ℝ) (k : ℕ) :
    (agoTrajectory r₀ hist k).mr ∈ Set.Icc (0 : ℝ) 1 ∧
      (agoTrajectory r₀ hist k).cr ∈ Set.Icc (0 : ℝ) 1 := by
  cases k with
  | zero => exact ⟨hmr, hcr⟩
  | succ k =>
    rw [agoTrajectory_succ, clampedAGOStep_apply]
    exact ⟨clampUnit_mem_Icc _, clampUnit_mem_Icc _⟩

/-- Every evaluation of `literalAGOStep` returns either `⟨r.cr + 0.005, r.cr + 0.05⟩` or
`⟨r.cr - 0.005, r.cr - 0.05⟩`. -/
theorem literalAGOStep_dichotomy (r : AGORates) (avgParent avgOffspring : ℝ) :
    literalAGOStep r avgParent avgOffspring = ⟨r.cr + 0.005, r.cr + 0.05⟩ ∨
      literalAGOStep r avgParent avgOffspring = ⟨r.cr - 0.005, r.cr - 0.05⟩ := by
  rw [literalAGOStep_apply]
  split_ifs with h1 h2
  · left; rfl
  · right; rfl
  · linarith

/-- The third branch value `⟨r.cr, r.cr⟩` of `literalAGOStep` is never attained for any rate pair
or fitness inputs. -/
theorem literalAGOStep_ne_else (r : AGORates) (avgParent avgOffspring : ℝ) :
    literalAGOStep r avgParent avgOffspring ≠ ⟨r.cr, r.cr⟩ := by
  rcases literalAGOStep_dichotomy r avgParent avgOffspring with h | h <;> rw [h] <;>
    intro heq <;> have hcr := congrArg AGORates.cr heq <;> dsimp at hcr <;> linarith

/-- On `defaultAGORates`, `literalAGOStep` never attains `⟨defaultAGORates.cr,
defaultAGORates.cr⟩` for any fitness inputs. -/
theorem literalAGOStep_default_ne_else (avgParent avgOffspring : ℝ) :
    literalAGOStep defaultAGORates avgParent avgOffspring ≠
      ⟨defaultAGORates.cr, defaultAGORates.cr⟩ :=
  literalAGOStep_ne_else defaultAGORates avgParent avgOffspring

/-- On a strict $5\%$ minimization improvement (`avgParent = 105`, `avgOffspring = 100`),
`literalAGOStep` reduces `cr` from `0.8` to `0.75`, whereas `repairedAGOStep` preserves
`defaultAGORates`. -/
theorem literalAGOStep_decreases_cr_on_strict_improvement :
    (literalAGOStep defaultAGORates 105 100).cr = 0.75 ∧
      (literalAGOStep defaultAGORates 105 100).cr < defaultAGORates.cr ∧
      repairedAGOStep defaultAGORates 105 100 = defaultAGORates := by
  refine ⟨?_, ?_, ?_⟩
  · rw [literalAGOStep_apply, fitnessImprovementRatio_apply, defaultAGORates_cr]
    split_ifs with h1 h2 <;> norm_num at *
  · rw [literalAGOStep_apply, fitnessImprovementRatio_apply, defaultAGORates_cr]
    split_ifs with h1 h2 <;> norm_num at *
  · rw [repairedAGOStep_apply, fitnessImprovementRatio_apply]
    split_ifs with h1 h2 <;> norm_num at *

/-- `literalAGOStep` is independent of its input mutation rate `mr`. -/
theorem literalAGOStep_independent_of_mr (mr₁ mr₂ cr avgParent avgOffspring : ℝ) :
    literalAGOStep ⟨mr₁, cr⟩ avgParent avgOffspring =
      literalAGOStep ⟨mr₂, cr⟩ avgParent avgOffspring := by
  simp [literalAGOStep_apply]

/-- Starting from `defaultAGORates` (`mr = 0.02`, `cr = 0.8`), `literalAGOStep` always produces an
output mutation rate strictly above `0.79` for every pair of parent and offspring costs. -/
theorem literalAGOStep_mr_jump (avgParent avgOffspring : ℝ) :
    0.79 < (literalAGOStep defaultAGORates avgParent avgOffspring).mr := by
  rcases literalAGOStep_dichotomy defaultAGORates avgParent avgOffspring with h | h <;>
    rw [h, defaultAGORates_cr] <;> norm_num

/-- All three branches of `repairedAGOStep` (increase, decrease, and unchanged) are realized on the
positive fitness pairs `(120, 100)`, `(90, 105)`, and `(105, 100)`. -/
theorem repairedAGOStep_branches_achieved (r : AGORates) :
    repairedAGOStep r 120 100 = ⟨r.mr + 0.005, r.cr + 0.05⟩ ∧
      repairedAGOStep r 90 105 = ⟨r.mr - 0.005, r.cr - 0.05⟩ ∧
      repairedAGOStep r 105 100 = r := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [repairedAGOStep_apply, fitnessImprovementRatio_apply]
    split_ifs with h1 h2 <;> norm_num at *

/-- For fixed `0 < avgParent`, smaller positive offspring cost `of₁ ≤ of₂` (stronger minimization
improvement) yields greater or equal updated mutation and crossover rates under
`repairedAGOStep`. -/
theorem repairedAGOStep_mono_offspring (r : AGORates) {avgParent of₁ of₂ : ℝ}
    (hp : 0 < avgParent) (hof₁ : 0 < of₁) (hof : of₁ ≤ of₂) :
    (repairedAGOStep r avgParent of₂).mr ≤ (repairedAGOStep r avgParent of₁).mr ∧
      (repairedAGOStep r avgParent of₂).cr ≤ (repairedAGOStep r avgParent of₁).cr := by
  have hratio :
      fitnessImprovementRatio avgParent of₂ ≤ fitnessImprovementRatio avgParent of₁ := by
    rw [fitnessImprovementRatio_apply, fitnessImprovementRatio_apply]
    exact sub_le_sub_right (div_le_div_of_nonneg_left hp.le hof₁ hof) 1
  rw [repairedAGOStep_apply, repairedAGOStep_apply]
  constructor <;> split_ifs <;> linarith

/-- For fixed `0 < avgParent`, smaller positive offspring cost `of₁ ≤ of₂` yields greater or equal
clamped rates under `clampedAGOStep`. -/
theorem clampedAGOStep_mono_offspring (r : AGORates) {avgParent of₁ of₂ : ℝ}
    (hp : 0 < avgParent) (hof₁ : 0 < of₁) (hof : of₁ ≤ of₂) :
    (clampedAGOStep r avgParent of₂).mr ≤ (clampedAGOStep r avgParent of₁).mr ∧
      (clampedAGOStep r avgParent of₂).cr ≤ (clampedAGOStep r avgParent of₁).cr := by
  obtain ⟨hmr, hcr⟩ := repairedAGOStep_mono_offspring r hp hof₁ hof
  rw [clampedAGOStep_apply, clampedAGOStep_apply]
  exact ⟨min_le_min le_rfl (max_le_max le_rfl hmr), min_le_min le_rfl (max_le_max le_rfl hcr)⟩

/-- Every `repairedAGOStep` update preserves the affine combination `10 * mr - cr`. -/
theorem repairedAGOStep_ratio_conserved (r : AGORates) (avgParent avgOffspring : ℝ) :
    10 * (repairedAGOStep r avgParent avgOffspring).mr -
        (repairedAGOStep r avgParent avgOffspring).cr =
      10 * r.mr - r.cr := by
  rw [repairedAGOStep_apply]
  split_ifs <;> ring

end AdaptiveGA

end Papers.arxiv_2104_09031
