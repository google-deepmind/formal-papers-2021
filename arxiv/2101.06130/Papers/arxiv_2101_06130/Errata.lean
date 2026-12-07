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

public import «Papers».arxiv_2101_06130.AsymptoticBinomial
public import «Papers».arxiv_2101_06130.AsymptoticNoisy
public import «Papers».arxiv_2101_06130.GroupTestingBinary

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Counterexamples and Sharp Repairs for `arXiv:2101.06130v2`

This module formalizes genuine domain counterexamples and sharp mathematical repairs for five
statements in `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`), verified under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.06130».IsUniquelyIdentifiedFixedValueLLies`,
  `Papers.«arxiv-2101.06130».isUniquelyIdentifiedFixedValueLLies_iff`,
  `Papers.«arxiv-2101.06130».errata_isUniquelyIdentifiedFixedValueLLies_iff_erasure`,
  `Papers.«arxiv-2101.06130».errata_fixedValueLLies_minHammingDist_counterexample`,
  `Papers.«arxiv-2101.06130».errata_fixedValueLLies_probBound_counterexample`:
  fixed-value $L$-lie identifiability when wrong answers equal $y \in \mathcal{Y}$, counterexamples
  to $d_H \ge L + 1$ and `\eqref{eq:lie_red0}` on $\mathcal{P}_3^1$ with $y = 1$, the sharp
  asymmetric Z-channel characterization, and reduction to `IsUniquelyIdentifiedErasureLLies` when
  $y$ does not occur among correct answers.
- `Papers.«arxiv-2101.06130».errata_diagonalRenyi_subsetsLeCard`:
  diagonal evaluation $K(\mathcal{P}_4^2, 4, 2, 2, 2) = 6 \ne 0$ for truncated, additive, and
  binary Rényi formulas versus the off-diagonal zero convention (`qNormBinary 4 2 2 2 2 = 0`)
  required in `\eqref{eq:binomial_sample1}`.
- `Papers.«arxiv-2101.06130».literalPairCoeff`,
  `Papers.«arxiv-2101.06130».errata_pairProfileCoeff_counterexample`:
  comparison of the literal formula $1 / (p! (m - p)! (l - p))$ against the repaired factorial
  coefficient `pairProfileAsympCoeff` at $(l, m, p) = (3, 1, 0)$.
- `Papers.«arxiv-2101.06130».errata_additiveExactMaximizer_d2`,
  `Papers.«arxiv-2101.06130».errata_sparseWeakConstant_not_isBigO_one`,
  `Papers.«arxiv-2101.06130».errata_sparseExactStirling_not_isBigO_one`,
  `Papers.«arxiv-2101.06130».errata_sparseBinaryExactStirling_not_isBigO_one`:
  exact-recovery maximizer $p = d - 1$ (versus weak-recovery $p = 0$) in the additive model at
  $d = 2, \lambda = 1/2$, and sparse-regime Stirling expansions with their sharp $O(1)$ repairs.
- `Papers.«arxiv-2101.06130».errata_noisyLogLogCoeff_lt_leadingExpC_d2_L1`:
  comparison of $c_1$ and $C$ in `\eqref{eq:51dn}` at $d = 2$, showing $c_1 = \frac{2}{3} C < C$
  for $L = 1$ in both additive and binary exact recovery while $C < c_1 \iff 2 \le L$.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 2.3, lines 674–691 (`\eqref{eq:lie_red0}`).
- Section 3.1 (line 1092), Section 3.2 (`\eqref{q_n}`, line 1207), and Section 4.1
  (`\eqref{q_n2}`, line 1517; line 1671).
- Section 5.1, item (b), line 2496 (`\label{eq:Q}`).
- Section 5.2 (lines 2515, 2543–2558) and Section 5.3 (`\eqref{eq:Nas01a}`, line 2583;
  `\eqref{eq:Nas05a}`, line 2610).
- Section 5.5, line 2710 (`\eqref{eq:51dn}`).

## Formalization notes

Documents and repairs five statement discrepancies in `arXiv:2101.06130v2`: (1) fixed-value $L$-lie
identifiability when $y \in \mathcal{Y}$ is obtainable by correct answers; (2) diagonal $l = m = p$
evaluation in closed-form Rényi ratios on $\mathcal{P}_n^{\le d}$; (3) omitted factorial $(l - p)!$
for $m < l$ in Section 5.1(b); (4) exact-recovery maximizer index $p = d - 1$ and sparse-regime
Stirling terms in Sections 5.2–5.3; and (5) the regime $C < c_1 \iff \alpha_{j_0} < 2L$ in
`\eqref{eq:51dn}`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology Asymptotics MeasureTheory
open scoped ENNReal

/-! ### 1. Section 2.3 (`\eqref{eq:lie_red0}`): Fixed-value lies when $y \in \mathcal{Y}$ -/

/-- Unique identifiability of target `T` within `Tset` by design `D` when at most `L` test answers
may be erroneous and every erroneous answer takes the fixed value `y : υ`. -/
def IsUniquelyIdentifiedFixedValueLLies {χ τ υ : Type*} [DecidableEq υ] {N : ℕ}
    (f : χ → τ → υ) (Tset : Finset τ) (D : Fin N → χ) (y : υ) (L : ℕ) (T : τ) : Prop :=
  ∀ Y : Fin N → υ,
    hammingDist Y (fun i ↦ f (D i) T) ≤ L →
    (∀ i : Fin N, Y i ≠ f (D i) T → Y i = y) →
    ∀ T' ∈ Tset,
      hammingDist Y (fun i ↦ f (D i) T') ≤ L →
      (∀ i : Fin N, Y i ≠ f (D i) T' → Y i = y) →
      T' = T

lemma isUniquelyIdentifiedFixedValueLLies_def {χ τ υ : Type*} [DecidableEq υ] {N : ℕ}
    (f : χ → τ → υ) (Tset : Finset τ) (D : Fin N → χ) (y : υ) (L : ℕ) (T : τ) :
    IsUniquelyIdentifiedFixedValueLLies f Tset D y L T =
      (∀ Y : Fin N → υ,
        hammingDist Y (fun i ↦ f (D i) T) ≤ L →
        (∀ i : Fin N, Y i ≠ f (D i) T → Y i = y) →
        ∀ T' ∈ Tset,
          hammingDist Y (fun i ↦ f (D i) T') ≤ L →
          (∀ i : Fin N, Y i ≠ f (D i) T' → Y i = y) →
          T' = T) := by rfl

/-- Sharp asymmetric (Z-channel) characterization of fixed-value $L$-lie identifiability: `T` is
uniquely identifiable within `Tset` under at most `L` errors equal to `y` if and only if for every
distinct `T' ∈ Tset`, either `T` produces a non-`y` outcome disagreeing with `T'` on at least
`L + 1` tests, or `T'` produces a non-`y` outcome disagreeing with `T` on at least `L + 1` tests. -/
theorem isUniquelyIdentifiedFixedValueLLies_iff {χ τ υ : Type*} [DecidableEq υ] {N : ℕ}
    {f : χ → τ → υ} {Tset : Finset τ} {D : Fin N → χ} {y : υ} {L : ℕ} {T : τ} :
    IsUniquelyIdentifiedFixedValueLLies f Tset D y L T ↔
      ∀ T' ∈ Tset, T' ≠ T →
        L + 1 ≤
          (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T ≠ y).card ∨
        L + 1 ≤
          (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T' ≠ y).card := by
  constructor
  · intro hId T' hT' hne
    by_contra! hlt
    obtain ⟨hlt₁, hlt₂⟩ := hlt
    let Y : Fin N → υ := fun i ↦ if f (D i) T = f (D i) T' then f (D i) T else y
    have hY_T_val : ∀ i : Fin N, Y i ≠ f (D i) T → Y i = y := fun i hneY ↦ by
      dsimp only [Y] at hneY ⊢; split_ifs at hneY ⊢ with hEq <;> [exact False.elim (hneY rfl); rfl]
    have hY_T'_val : ∀ i : Fin N, Y i ≠ f (D i) T' → Y i = y := fun i hneY ↦ by
      dsimp only [Y] at hneY ⊢; split_ifs at hneY ⊢ with hEq <;> [exact False.elim (hneY hEq); rfl]
    have hdist_T : hammingDist Y (fun i ↦ f (D i) T) ≤ L := by
      have hset : (Finset.univ.filter fun i : Fin N ↦ Y i ≠ f (D i) T) =
          Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T ≠ y := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y]
        split_ifs with hEq <;> simp [hEq, ne_comm]
      have hhd : hammingDist Y (fun i ↦ f (D i) T) =
          (Finset.univ.filter fun i : Fin N ↦ Y i ≠ f (D i) T).card := by simp [hammingDist]
      rw [hhd, hset]; omega
    have hdist_T' : hammingDist Y (fun i ↦ f (D i) T') ≤ L := by
      have hset : (Finset.univ.filter fun i : Fin N ↦ Y i ≠ f (D i) T') =
          Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T' ≠ y := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y]
        split_ifs with hEq <;> simp [hEq, ne_comm]
      have hhd : hammingDist Y (fun i ↦ f (D i) T') =
          (Finset.univ.filter fun i : Fin N ↦ Y i ≠ f (D i) T').card := by simp [hammingDist]
      rw [hhd, hset]; omega
    exact hne (hId Y hdist_T hY_T_val T' hT' hdist_T' hY_T'_val)
  · intro hCond Y hdist_T hY_T_val T' hT' hdist_T' hY_T'_val
    by_contra hne
    rcases hCond T' hT' hne with h1 | h2
    · have hsub :
          (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T ≠ y) ⊆
            Finset.univ.filter fun i : Fin N ↦ Y i ≠ f (D i) T := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact fun hEq ↦ hi.2 (hEq.symm.trans (hY_T'_val i (hEq ▸ hi.1)))
      have hle : (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T ≠ y).card ≤
          hammingDist Y (fun i ↦ f (D i) T) := by simpa [hammingDist] using Finset.card_le_card hsub
      omega
    · have hsub :
          (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T' ≠ y) ⊆
            Finset.univ.filter fun i : Fin N ↦ Y i ≠ f (D i) T' := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact fun hEq ↦ hi.2 (hEq.symm.trans (hY_T_val i (hEq ▸ hi.1.symm)))
      have hle :
          (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T' ≠ y).card ≤
            hammingDist Y (fun i ↦ f (D i) T') := by
        simpa [hammingDist] using Finset.card_le_card hsub
      omega

/-- When `y` cannot be obtained as a correct answer on `Tset` (`∀ i, ∀ T' ∈ Tset, f (D i) T' ≠ y`),
`IsUniquelyIdentifiedFixedValueLLies` reduces to `IsUniquelyIdentifiedErasureLLies` (and hence to
`d_H(F_T, F_{T'}) ≥ L + 1`). -/
theorem errata_isUniquelyIdentifiedFixedValueLLies_iff_erasure {χ τ υ : Type*} [DecidableEq υ]
    {N : ℕ} {f : χ → τ → υ} {Tset : Finset τ} {D : Fin N → χ} {y : υ} {L : ℕ} {T : τ}
    (hT : T ∈ Tset) (hy : ∀ i : Fin N, ∀ T' ∈ Tset, f (D i) T' ≠ y) :
    IsUniquelyIdentifiedFixedValueLLies f Tset D y L T ↔
      IsUniquelyIdentifiedErasureLLies f Tset D L T := by
  rw [isUniquelyIdentifiedFixedValueLLies_iff, isUniquelyIdentifiedErasureLLies_iff_minHammingDist]
  refine forall₂_congr fun T' hT' ↦ forall_congr' fun _ ↦ ?_
  have h1 : (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T ≠ y).card =
      hammingDist (fun i ↦ f (D i) T) (fun i ↦ f (D i) T') := by
    simp only [hammingDist]; congr 1; ext i; simp [hy i T hT]
  have h2 : (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' ∧ f (D i) T' ≠ y).card =
      hammingDist (fun i ↦ f (D i) T) (fun i ↦ f (D i) T') := by
    simp only [hammingDist]; congr 1; ext i; simp [hy i T' hT']
  rw [h1, h2, or_self]

/-- Counterexample to pairwise minimum-Hamming-distance sufficiency when the fixed error value
$y \in \mathcal{Y}$ is obtainable by correct answers: on $n = 3$ items with
$\mathcal{T} = \mathcal{X} = \mathcal{P}_3^1$, $f = f_1$ (`binaryTestFun`), $y = 1$, $L = 1$, and
$D_3 = (\{0\}, \{1\}, \{2\})$, every distinct target pair has Hamming distance $2 \ge L + 1$, yet
$T = \{0\}$ is not uniquely identifiable because observation $(1, 1, 0)$ is produced by one lie
from both $\{0\}$ and $\{1\}$. -/
theorem errata_fixedValueLLies_minHammingDist_counterexample :
    let Tset : Finset (Finset (Fin 3)) := subsetsOfCard 3 1
    let D₃ : Fin 3 → Finset (Fin 3) := ![{0}, {1}, {2}]
    IsSolvableSearch (binaryTestFun (n := 3)) Tset Tset ∧
      (∃ X ∈ Tset, ∃ T ∈ Tset, binaryTestFun X T = 1) ∧
      (∀ i : Fin 3, D₃ i ∈ Tset) ∧
      ({0} : Finset (Fin 3)) ∈ Tset ∧
      (∀ T₁ ∈ Tset, ∀ T₂ ∈ Tset, T₁ ≠ T₂ →
        hammingDist (fun i ↦ binaryTestFun (D₃ i) T₁)
          (fun i ↦ binaryTestFun (D₃ i) T₂) = 2) ∧
      ¬ IsUniquelyIdentifiedFixedValueLLies (binaryTestFun (n := 3)) Tset D₃ 1 1
          ({0} : Finset (Fin 3)) := by
  intro Tset D₃
  refine ⟨?_, ⟨{0}, by decide, {0}, by decide, by decide⟩, ?_, by decide, by decide, ?_⟩
  · rw [isSolvableSearch_iff]
    intro T₁ hT₁ T₂ hT₂ hne
    exact exists_mem_subsetsOfCard_binaryTestFun_ne_of_mem_subsetsOfCard
      (by norm_num) (by norm_num) hT₁ hT₂ hne
  · intro i; fin_cases i <;> decide
  · rw [isUniquelyIdentifiedFixedValueLLies_iff]
    intro h; have h1 := h ({1} : Finset (Fin 3)) (by decide) (by decide); revert h1; decide

/-- Counterexample showing that `gammaErasureLieStar` does not upper-bound the fixed-value $L$-lie
failure probability when $y \in \mathcal{Y}$ is obtainable by correct answers: on $n = 3$ items
with $\mathcal{T} = \{\{0\}, \{1\}\}$, $\mathcal{X} = \{\{0, 2\}, \{1, 2\}\}$, uniform
distributions $Q, R$, $f = f_1$, $y = 1$, $L = 1$, and $N = 2$, the search problem is solvable and
`gammaErasureLieStar` evaluates to `0`, whereas the actual failure probability equals `1 / 2`. -/
theorem errata_fixedValueLLies_probBound_counterexample :
    let Tset : Finset (Finset (Fin 3)) := {{0}, {1}}
    let Xset : Finset (Finset (Fin 3)) := {{0, 2}, {1, 2}}
    let Q : Measure (Finset (Fin 3)) := Measure.uniformOfFinset Tset
    let R : Measure (Finset (Fin 3)) := Measure.uniformOfFinset Xset
    IsSolvableSearch (binaryTestFun (n := 3)) Xset Tset ∧
      (∃ X ∈ Xset, ∃ T ∈ Tset, binaryTestFun X T = 1) ∧
      gammaErasureLieStar (binaryTestFun (n := 3)) Tset Q R 1 2 = 0 ∧
      (Q.prod (Measure.pi fun _ : Fin 2 ↦ R)).real
        {P : Finset (Fin 3) × (Fin 2 → Finset (Fin 3)) |
          ¬ IsUniquelyIdentifiedFixedValueLLies (binaryTestFun (n := 3)) Tset P.2 1 1 P.1} =
        1 / 2 := by
  intro Tset Xset Q R
  have hT_ne : Tset.Nonempty := ⟨{0}, by simp [Tset]⟩
  have hX_ne : Xset.Nonempty := ⟨{0, 2}, by simp [Xset]⟩
  have hprobQ : IsProbabilityMeasure Q := isProbabilityMeasure_uniformOfFinset hT_ne
  have hprobR : IsProbabilityMeasure R := isProbabilityMeasure_uniformOfFinset hX_ne
  have hT_card : Tset.card = 2 := by decide
  have hX_card : Xset.card = 2 := by decide
  refine ⟨by rw [isSolvableSearch_iff]; decide,
    ⟨{0, 2}, by decide, {0}, by decide, by decide⟩, ?_, ?_⟩
  · have hcoll_zero : ∀ T₁ ∈ Tset, ∀ T₂ ∈ Tset.erase T₁,
        collisionProb (binaryTestFun (n := 3)) R T₁ T₂ = 0 := by
      intro T₁ hT₁ T₂ hT₂
      rw [collisionProb_def, measureReal_def, Measure.uniformOfFinset_apply,
        ENNReal.toReal_eq_zero_iff]
      left
      rw [ENNReal.div_eq_zero_iff]; left
      apply Nat.cast_eq_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro X hmem
      simp only [Finset.mem_filter] at hmem
      rcases hmem with ⟨hX, hmem⟩
      change binaryTestFun X T₁ = binaryTestFun X T₂ at hmem
      revert T₁ T₂ X hT₁ hT₂ hX hmem; decide
    rw [gammaErasureLieStar_def]
    refine Finset.sum_eq_zero fun T₁ hT₁ ↦ ?_
    suffices hinner : (∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (1 + 1),
        ((2 : ℕ).choose l : ℝ) * (collisionProb (binaryTestFun (n := 3)) R T₁ T₂) ^ (2 - l) *
          (1 - collisionProb (binaryTestFun (n := 3)) R T₁ T₂) ^ l) = 0 by rw [hinner, mul_zero]
    refine Finset.sum_eq_zero fun T₂ hT₂ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have hne0 : 2 - l ≠ 0 := by have := Finset.mem_range.mp hl; omega
    rw [hcoll_zero T₁ hT₁ T₂ hT₂, zero_pow hne0, mul_zero, zero_mul]
  · let μ : Measure (Fin 2 → Finset (Fin 3)) := Measure.pi fun _ : Fin 2 ↦ R
    let E : Set (Finset (Fin 3) × (Fin 2 → Finset (Fin 3))) :=
      {P | ¬ IsUniquelyIdentifiedFixedValueLLies (binaryTestFun (n := 3)) Tset P.2 1 1 P.1}
    rw [prod_real_eq_sum_finset Tset Q (ae_mem_uniformOfFinset hT_ne) μ E
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    let allD : Finset (Fin 2 → Finset (Fin 3)) := Fintype.piFinset fun _ : Fin 2 ↦ Xset
    let badD : Finset (Fin 2 → Finset (Fin 3)) := {![{0, 2}, {1, 2}], ![{1, 2}, {0, 2}]}
    have hR_Xset : R (Xset : Set (Finset (Fin 3))) = 1 := by
      rw [Measure.uniformOfFinset_apply]
      have hne : (Xset.card : ℝ≥0∞) ≠ 0 := by simp [hX_card]
      simp [ENNReal.div_self hne (ENNReal.natCast_ne_top _)]
    have hμ_all : μ (allD : Set (Fin 2 → Finset (Fin 3))) = 1 := by
      have hpi : (allD : Set (Fin 2 → Finset (Fin 3))) =
          Set.univ.pi fun _ : Fin 2 ↦ (Xset : Set (Finset (Fin 3))) := by ext D; simp [allD]
      rw [hpi, Measure.pi_pi]; simp [hR_Xset]
    have hμ_compl : μ (allD : Set (Fin 2 → Finset (Fin 3)))ᶜ = 0 := by
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top μ _), hμ_all, measure_univ,
        tsub_self]
    have hR_mem : ∀ X ∈ Xset, R.real {X} = 1 / 2 := fun X hX ↦ by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hX, hX_card]; norm_num
    have hμ_bad_singleton : ∀ D ∈ badD, μ.real {D} = 1 / 4 := by
      intro D hD
      have hpi : ({D} : Set (Fin 2 → Finset (Fin 3))) = Set.univ.pi fun i : Fin 2 ↦ {D i} := by
        ext D'; simp [funext_iff]
      have hD_mem : ∀ i : Fin 2, D i ∈ Xset := by
        simp only [badD, Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with rfl | rfl <;> intro i <;> fin_cases i <;> simp [Xset]
      rw [hpi, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, hR_mem (D 0) (hD_mem 0), hR_mem (D 1) (hD_mem 1)]
      norm_num
    have hbad_card : badD.card = 2 := Finset.card_pair fun hEq ↦ by
      have h0 := congr_fun hEq 0; revert h0; decide
    have hμ_bad : μ.real (badD : Set (Fin 2 → Finset (Fin 3))) = 1 / 2 := by
      rw [← sum_measureReal_singleton, Finset.sum_congr rfl hμ_bad_singleton, Finset.sum_const,
        hbad_card, nsmul_eq_mul]; norm_num
    have hslice : ∀ T ∈ Tset, μ.real (Prod.mk T ⁻¹' E) = 1 / 2 := by
      intro T hT
      have hinter : (Prod.mk T ⁻¹' E) ∩ (allD : Set (Fin 2 → Finset (Fin 3))) =
          (badD : Set (Fin 2 → Finset (Fin 3))) := by
        ext D
        simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, allD, Fintype.mem_piFinset,
          E, isUniquelyIdentifiedFixedValueLLies_iff, badD, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hnot, hDall⟩
          have h0 := hDall 0; have h1 := hDall 1
          simp only [Xset, Finset.mem_insert, Finset.mem_singleton] at h0 h1
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
          · exfalso
            have hDeq : D = ![{0, 2}, {0, 2}] := by funext i; fin_cases i <;> [exact h0; exact h1]
            subst hDeq; apply hnot; revert T hT; decide
          · left; funext i; fin_cases i <;> [exact h0; exact h1]
          · right; funext i; fin_cases i <;> [exact h0; exact h1]
          · exfalso
            have hDeq : D = ![{1, 2}, {1, 2}] := by funext i; fin_cases i <;> [exact h0; exact h1]
            subst hDeq; apply hnot; revert T hT; decide
        · rintro (rfl | rfl) <;>
            (refine ⟨?_, fun i ↦ by fin_cases i <;> simp [Xset]⟩; revert T hT; decide)
      have hEq_meas : μ (Prod.mk T ⁻¹' E) = μ (badD : Set (Fin 2 → Finset (Fin 3))) := by
        rw [← hinter]
        refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
        calc μ (Prod.mk T ⁻¹' E)
            ≤ μ (((Prod.mk T ⁻¹' E) ∩ (allD : Set _)) ∪ (allD : Set _)ᶜ) :=
              measure_mono fun D hD ↦ if h : D ∈ (allD : Set _) then Or.inl ⟨hD, h⟩ else Or.inr h
          _ ≤ μ ((Prod.mk T ⁻¹' E) ∩ (allD : Set _)) + μ (allD : Set _)ᶜ := measure_union_le _ _
          _ = μ ((Prod.mk T ⁻¹' E) ∩ (allD : Set _)) := by rw [hμ_compl, add_zero]
      rw [measureReal_def, hEq_meas, ← measureReal_def, hμ_bad]
    have hQ_mem : ∀ T ∈ Tset, Q.real {T} = 1 / 2 := fun T hT ↦ by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hT, hT_card]; norm_num
    have hterm : ∀ T ∈ Tset, Q.real {T} * μ.real (Prod.mk T ⁻¹' E) = 1 / 4 := fun T hT ↦ by
      rw [hQ_mem T hT, hslice T hT]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hT_card, nsmul_eq_mul]; norm_num

/-! ### 2. Sections 3.1, 3.2, and 4.1: Diagonal Rényi counts and guarded `q` ratios -/

/-- On $n = 4, d = 2, s = 2$ ($n \ge 2$, $1 \le d < n$, $1 \le s < n$), the diagonal Rényi count
and the closed-form truncated, additive, and binary Rényi coefficients at $l = m = p = 2$ all
evaluate to $\binom{4}{2} = 6 \ne 0$, so the unguarded ratio equals `1` and forces the $b = 2$
min-capped summand to equal `1` for every $N \ge 1$; with the off-diagonal zero convention
(`qNormBinary 4 2 2 2 2 = 0`), `gammaStarMin` on $\mathcal{P}_4^{\le 2}$ at $N = 6$ is strictly
less than `1`. -/
theorem errata_diagonalRenyi_subsetsLeCard :
    (∀ T ∈ subsetsOfCard 4 2, renyiCount (truncTestFun 1) (subsetsOfCard 4 2) T T = 6) ∧
      renyiCoeffTrunc 1 4 2 2 2 2 = 6 ∧
      renyiCoeffAdditive 4 2 2 2 2 = 6 ∧
      renyiCoeffBinary 4 2 2 2 2 = 6 ∧
      (renyiCoeffBinary 4 2 2 2 2 : ℝ) / ((4 : ℕ).choose 2 : ℝ) = 1 ∧
      qNormBinary 4 2 2 2 2 = 0 ∧
      (∀ N ≥ 1,
        min 1 ((1 / ((4 : ℕ).choose 2 : ℝ)) *
          ∑ m ∈ Finset.range (2 + 1), ∑ p ∈ Finset.range (min 2 m + 1),
            (fourMultinomial 4 p (m - p) (2 - p) : ℝ) *
              ((renyiCoeffBinary 4 2 (max 2 m) (min 2 m) p : ℝ) /
                ((4 : ℕ).choose 2 : ℝ)) ^ N) = 1) ∧
      gammaStarMin binaryTestFun (subsetsLeCard 4 2)
        (Measure.uniformOfFinset (subsetsLeCard 4 2))
        (Measure.uniformOfFinset (subsetsOfCard 4 2)) 6 < 1 := by
  have h6 : renyiCoeffBinary 4 2 2 2 2 = 6 := by
    rw [← renyiCoeffTrunc_one_eq_renyiCoeffBinary (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), renyiCoeffTrunc_diag 1 4 2 (by norm_num)]; decide
  have hc : (4 : ℕ).choose 2 = 6 := by decide
  refine ⟨fun T _ ↦ by rw [renyiCount_self, card_subsetsOfCard]; decide,
    by rw [renyiCoeffTrunc_diag 1 4 2 (by norm_num)]; decide, ?_, h6, by rw [h6, hc]; norm_num,
    qNormBinary_diag 4 2 2, ?_, ?_⟩
  · rw [← renyiCoeffTrunc_eq_renyiCoeffAdditive (h := 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), renyiCoeffTrunc_diag 4 4 2 (by norm_num)]; decide
  · intro N _
    have hfm : fourMultinomial 4 2 0 0 = 6 := by
      rw [fourMultinomial_self 4 2 (by norm_num)]; decide
    refine min_eq_left ?_
    have hterm_le :
        (fourMultinomial 4 2 (2 - 2) (2 - 2) : ℝ) *
            ((renyiCoeffBinary 4 2 (max 2 2) (min 2 2) 2 : ℝ) / ((4 : ℕ).choose 2 : ℝ)) ^ N ≤
          ∑ m ∈ Finset.range (2 + 1), ∑ p ∈ Finset.range (min 2 m + 1),
            (fourMultinomial 4 p (m - p) (2 - p) : ℝ) *
              ((renyiCoeffBinary 4 2 (max 2 m) (min 2 m) p : ℝ) / ((4 : ℕ).choose 2 : ℝ)) ^ N := by
      refine le_trans (Finset.single_le_sum
          (f := fun p ↦ (fourMultinomial 4 p (2 - p) (2 - p) : ℝ) *
            ((renyiCoeffBinary 4 2 (max 2 2) (min 2 2) p : ℝ) / ((4 : ℕ).choose 2 : ℝ)) ^ N)
          (fun p _ ↦ by positivity) (Finset.mem_range.mpr (by simp)))
        (Finset.single_le_sum
          (f := fun m ↦ ∑ p ∈ Finset.range (min 2 m + 1),
            (fourMultinomial 4 p (m - p) (2 - p) : ℝ) *
              ((renyiCoeffBinary 4 2 (max 2 m) (min 2 m) p : ℝ) / ((4 : ℕ).choose 2 : ℝ)) ^ N)
          (fun m _ ↦ Finset.sum_nonneg fun p _ ↦ by positivity)
          (Finset.mem_range.mpr (by omega : 2 < 2 + 1)))
    have hdiag_val : (fourMultinomial 4 2 (2 - 2) (2 - 2) : ℝ) *
        ((renyiCoeffBinary 4 2 (max 2 2) (min 2 2) 2 : ℝ) / ((4 : ℕ).choose 2 : ℝ)) ^ N = 6 := by
      simp [hfm, h6, hc]
    rw [hdiag_val, hc] at hterm_le; rw [hc]; push_cast at hterm_le ⊢; linarith
  · refine lt_of_le_of_lt (gammaStarMin_le_gammaStar _ _ _ _ 6) ?_
    rw [gammaStar_uniform_eq_of_decidableEq binaryTestFun (subsetsLeCard 4 2)
        (subsetsLeCard_nonempty 4 2) _ 6,
      sym2_sum_collisionProb_binaryTestFun_subsetsLeCard (by norm_num) (by norm_num) (by norm_num)]
    have hcard : (subsetsLeCard 4 2).card = 11 := by rw [card_subsetsLeCard]; decide
    have hp_lt : ∀ l m p : ℕ, m < l → p ≤ m → l ≤ 4 →
        pairProfileCount 4 l m p = Nat.choose 4 l * (l.choose p * (4 - l).choose (m - p)) :=
      fun l m p hml _ hl4 ↦ by
        rw [pairProfileCount_of_lt hml, fourMultinomial_eq_choose_mul m (by omega) hl4]
    have hp_eq : ∀ l p : ℕ, p ≤ l → l ≤ 4 →
        pairProfileCount 4 l l p =
          (Nat.choose 4 l * (l.choose p * (4 - l).choose (l - p))) / 2 :=
      fun l p hpl hl4 ↦ by
        rw [pairProfileCount_diag, fourMultinomial_eq_choose_mul l hpl hl4]
    rw [hcard]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hp_lt 1 0 0 (by omega) (by omega) (by omega), hp_eq 1 0 (by omega) (by omega),
      hp_lt 2 0 0 (by omega) (by omega) (by omega), hp_lt 2 1 0 (by omega) (by omega) (by omega),
      hp_lt 2 1 1 (by omega) (by omega) (by omega), hp_eq 2 0 (by omega) (by omega),
      hp_eq 2 1 (by omega) (by omega)]
    simp only [qNormBinary_diag, qNormBinary_def, intChoose_def]
    norm_num [Nat.choose]

/-! ### 3. Section 5.1 item (b): Omitted factorial on $(l - p)$ when $m < l$ -/

/-- Literal pair-profile coefficient formula writing $(l - p)$ without a factorial in the
$m \ne l$ branch. -/
noncomputable def literalPairCoeff (l m p : ℕ) : ℝ :=
  if m = l then 1 / (2 * (p.factorial : ℝ) * ((m - p).factorial : ℝ) ^ 2)
  else 1 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ) * (l - p : ℝ))

lemma literalPairCoeff_def (l m p : ℕ) :
    literalPairCoeff l m p =
      if m = l then 1 / (2 * (p.factorial : ℝ) * ((m - p).factorial : ℝ) ^ 2)
      else 1 / ((p.factorial : ℝ) * ((m - p).factorial : ℝ) * (l - p : ℝ)) := by rfl

/-- At $(l, m, p) = (3, 1, 0)$ ($0 \le p \le m < l$), `literalPairCoeff 3 1 0 = 1 / 3` whereas
`pairProfileAsympCoeff 3 1 0 = 1 / 6`, so $Q(n, 3, 1, 0) / (\mathrm{literalPairCoeff}(3, 1, 0)\,
n^4) \to 1 / 2 \ne 1$, while the repaired factorial coefficient `pairProfileAsympCoeff` gives
limit `1`. -/
theorem errata_pairProfileCoeff_counterexample :
    literalPairCoeff 3 1 0 = 1 / 3 ∧
      pairProfileAsympCoeff 3 1 0 = 1 / 6 ∧
      Tendsto
        (fun n : ℕ ↦ (pairProfileCount n 3 1 0 : ℝ) / (literalPairCoeff 3 1 0 * (n : ℝ) ^ 4))
        atTop (nhds (1 / 2)) ∧
      ¬ Tendsto
        (fun n : ℕ ↦ (pairProfileCount n 3 1 0 : ℝ) / (literalPairCoeff 3 1 0 * (n : ℝ) ^ 4))
        atTop (nhds 1) ∧
      Tendsto
        (fun n : ℕ ↦
          (pairProfileCount n 3 1 0 : ℝ) / (pairProfileAsympCoeff 3 1 0 * (n : ℝ) ^ 4))
        atTop (nhds 1) := by
  have hlit : literalPairCoeff 3 1 0 = 1 / 3 := by rw [literalPairCoeff_def]; norm_num
  have hrep : pairProfileAsympCoeff 3 1 0 = 1 / 6 := by
    rw [pairProfileAsympCoeff_def]; norm_num [Nat.factorial]
  have htend1 : Tendsto
      (fun n : ℕ ↦ (pairProfileCount n 3 1 0 : ℝ) / (pairProfileAsympCoeff 3 1 0 * (n : ℝ) ^ 4))
      atTop (nhds 1) :=
    pairProfileCount_div_tendsto_one (l := 3) (m := 1) (p := 0) (by omega) (by omega) (by omega)
  have htend_half : Tendsto
      (fun n : ℕ ↦ (pairProfileCount n 3 1 0 : ℝ) / (literalPairCoeff 3 1 0 * (n : ℝ) ^ 4))
      atTop (nhds (1 / 2)) := by
    have hmul := htend1.const_mul (1 / 2 : ℝ)
    rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [hlit, hrep]; ring
  refine ⟨hlit, hrep, htend_half, fun h1 ↦ ?_, htend1⟩
  have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique htend_half h1
  norm_num at heq

/-! ### 4. Sections 5.2 and 5.3: Additive maximizer remark and sparse-regime Stirling bounds -/

private noncomputable def alpha2Exact (p : Fin 2) : ℝ := (4 - p.1 : ℝ)

private noncomputable def alpha2Weak (p : Fin 2) : ℝ := (2 - p.1 : ℝ)

private noncomputable def rLim2Add (p : Fin 2) : ℝ :=
  ((2 * (2 - p.1)).choose (2 - p.1) : ℝ) / (4 : ℝ) ^ (2 - p.1)

private noncomputable def rLim2Bin (p : Fin 2) : ℝ :=
  1 - 2 * (2 / 3 : ℝ) ^ 2 + 2 * (2 / 3 : ℝ) ^ (4 - p.1)

private lemma rLim2Add_eval : rLim2Add 0 = 3 / 8 ∧ rLim2Add 1 = 1 / 2 := by
  have hc4 : (4 : ℕ).choose 2 = 6 := by decide
  have hc2 : (2 : ℕ).choose 1 = 2 := by decide
  constructor
  · dsimp [rLim2Add]; rw [hc4]; norm_num
  · dsimp [rLim2Add]; rw [hc2]; norm_num

private lemma rLim2Bin_eval : rLim2Bin 0 = 41 / 81 ∧ rLim2Bin 1 = 19 / 27 := by
  constructor <;> (dsimp [rLim2Bin]; norm_num)

private lemma rLim2Add_range (p : Fin 2) : 0 < rLim2Add p ∧ rLim2Add p < 1 := by
  fin_cases p <;> [change 0 < rLim2Add 0 ∧ rLim2Add 0 < 1; change 0 < rLim2Add 1 ∧ rLim2Add 1 < 1]
  · rw [rLim2Add_eval.1]; norm_num
  · rw [rLim2Add_eval.2]; norm_num

private lemma rLim2Bin_range (p : Fin 2) : 0 < rLim2Bin p ∧ rLim2Bin p < 1 := by
  fin_cases p <;> [change 0 < rLim2Bin 0 ∧ rLim2Bin 0 < 1; change 0 < rLim2Bin 1 ∧ rLim2Bin 1 < 1]
  · rw [rLim2Bin_eval.1]; norm_num
  · rw [rLim2Bin_eval.2]; norm_num

private lemma maximizerSet_fin2_eq_one {α rLim : Fin 2 → ℝ}
    (hlt : α 0 / (-Real.log (rLim 0)) < α 1 / (-Real.log (rLim 1))) :
    maximizerSet α rLim = {(1 : Fin 2)} ∧ leadingExpC α rLim = α 1 / (-Real.log (rLim 1)) := by
  have hC : leadingExpC α rLim = α 1 / (-Real.log (rLim 1)) := by
    rw [leadingExpC_def]
    refine le_antisymm (Finset.sup'_le_iff _ _ |>.mpr fun p _ ↦ ?_)
      (Finset.le_sup' (fun p : Fin 2 ↦ α p / (-Real.log (rLim p))) (Finset.mem_univ 1))
    fin_cases p <;> [exact hlt.le; exact le_rfl]
  refine ⟨?_, hC⟩
  ext p; rw [mem_maximizerSet_iff, Finset.mem_singleton, hC]
  fin_cases p
  · change α 0 / (-Real.log (rLim 0)) = α 1 / (-Real.log (rLim 1)) ↔ (0 : Fin 2) = 1; simp [hlt.ne]
  · simp

private lemma maximizerSet_alpha2Exact_rLim2Add :
    maximizerSet alpha2Exact rLim2Add = {(1 : Fin 2)} ∧
      leadingExpC alpha2Exact rLim2Add = 3 / Real.log 2 := by
  have hr0 : -Real.log (rLim2Add 0) = Real.log (8 / 3) := by
    rw [rLim2Add_eval.1, ← Real.log_inv]; norm_num
  have hr1 : -Real.log (rLim2Add 1) = Real.log 2 := by
    rw [rLim2Add_eval.2, ← Real.log_inv]; norm_num
  have hpow_lt : Real.log ((2 : ℝ) ^ 4) < Real.log ((8 / 3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow_lt
  have hlt : alpha2Exact 0 / (-Real.log (rLim2Add 0)) <
      alpha2Exact 1 / (-Real.log (rLim2Add 1)) := by
    rw [hr0, hr1]; dsimp [alpha2Exact]
    rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))]
    norm_num at hpow_lt ⊢; linarith
  obtain ⟨hJ, hC⟩ := maximizerSet_fin2_eq_one hlt
  exact ⟨hJ, by rw [hC, hr1]; dsimp [alpha2Exact]; norm_num⟩

private lemma maximizerSet_alpha2Exact_rLim2Bin :
    maximizerSet alpha2Exact rLim2Bin = {(1 : Fin 2)} := by
  have hr0 : -Real.log (rLim2Bin 0) = Real.log (81 / 41) := by
    rw [rLim2Bin_eval.1, ← Real.log_inv]; norm_num
  have hr1 : -Real.log (rLim2Bin 1) = Real.log (27 / 19) := by
    rw [rLim2Bin_eval.2, ← Real.log_inv]; norm_num
  have hpow_lt : Real.log ((27 / 19 : ℝ) ^ 4) < Real.log ((81 / 41 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow_lt
  have hlt : alpha2Exact 0 / (-Real.log (rLim2Bin 0)) <
      alpha2Exact 1 / (-Real.log (rLim2Bin 1)) := by
    rw [hr0, hr1]; dsimp [alpha2Exact]
    rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))]
    norm_num at hpow_lt ⊢; linarith
  exact (maximizerSet_fin2_eq_one hlt).1

/-- For $d = 2$ and $\lambda = 1/2$ in the additive model, the maximizing index set $\mathcal{J}$
for exact recovery ($\alpha_p = 2d - p = 4 - p$) is $\{1\}$ ($p = d - 1$) rather than $\{0\}$,
whereas for weak recovery ($\alpha_p = d - p = 2 - p$) it is $\{0\}$. -/
theorem errata_additiveExactMaximizer_d2 :
    let α₂ : Fin 2 → ℝ := fun p ↦ (4 - p.1 : ℝ)
    let α₂_weak : Fin 2 → ℝ := fun p ↦ (2 - p.1 : ℝ)
    let r₂ : Fin 2 → ℝ := fun p ↦ ((2 * (2 - p.1)).choose (2 - p.1) : ℝ) / (4 : ℝ) ^ (2 - p.1)
    (0 : Fin 2) ∉ maximizerSet α₂ r₂ ∧
      maximizerSet α₂ r₂ = {(1 : Fin 2)} ∧
      leadingExpC α₂ r₂ = 3 / Real.log 2 ∧
      maximizerSet α₂_weak r₂ = {(0 : Fin 2)} := by
  intro α₂ α₂_weak r₂
  change (0 : Fin 2) ∉ maximizerSet alpha2Exact rLim2Add ∧
    maximizerSet alpha2Exact rLim2Add = {(1 : Fin 2)} ∧
    leadingExpC alpha2Exact rLim2Add = 3 / Real.log 2 ∧
    maximizerSet alpha2Weak rLim2Add = {(0 : Fin 2)}
  obtain ⟨hJ_ex, hC_ex⟩ := maximizerSet_alpha2Exact_rLim2Add
  refine ⟨by simp [hJ_ex], hJ_ex, hC_ex, ?_⟩
  have hr0 : -Real.log (rLim2Add 0) = Real.log (8 / 3) := by
    rw [rLim2Add_eval.1, ← Real.log_inv]; norm_num
  have hr1 : -Real.log (rLim2Add 1) = Real.log 2 := by
    rw [rLim2Add_eval.2, ← Real.log_inv]; norm_num
  have hpow_lt : Real.log (8 / 3 : ℝ) < Real.log ((2 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hpow_lt
  have hlt : alpha2Weak 1 / (-Real.log (rLim2Add 1)) <
      alpha2Weak 0 / (-Real.log (rLim2Add 0)) := by
    rw [hr0, hr1]; dsimp [alpha2Weak]
    rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))]
    norm_num at hpow_lt ⊢; linarith
  have hC : leadingExpC alpha2Weak rLim2Add = alpha2Weak 0 / (-Real.log (rLim2Add 0)) := by
    rw [leadingExpC_def]
    refine le_antisymm (Finset.sup'_le_iff _ _ |>.mpr fun p _ ↦ ?_)
      (Finset.le_sup' (fun p : Fin 2 ↦ alpha2Weak p / (-Real.log (rLim2Add p)))
        (Finset.mem_univ 0))
    fin_cases p <;> [exact le_rfl; exact hlt.le]
  ext p; rw [mem_maximizerSet_iff, Finset.mem_singleton, hC]
  fin_cases p
  · simp
  · change alpha2Weak 1 / (-Real.log (rLim2Add 1)) =
      alpha2Weak 0 / (-Real.log (rLim2Add 0)) ↔ (1 : Fin 2) = 0; simp [hlt.ne]

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private lemma not_isBigO_one_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ¬ f =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro hO; obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨n, hn_le, hn_gt⟩ := (hC.and (hf.eventually_gt_atTop (max C 0 + 1))).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hn_le
  linarith [le_abs_self (f n), le_max_left C 0]

private lemma not_isBigO_one_of_tendsto_atBot {f : ℕ → ℝ} (hf : Tendsto f atTop atBot) :
    ¬ f =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := fun hO ↦
  not_isBigO_one_of_tendsto_atTop (Filter.tendsto_neg_atBot_atTop.comp hf) hO.neg_left

private lemma tendsto_atTop_add_isBigO_one {f g : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hg : g =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) : Tendsto (fun n ↦ f n + g n) atTop atTop := by
  obtain ⟨C, hC⟩ := hg.bound; rw [Filter.tendsto_atTop]; intro B
  filter_upwards [hf.eventually_ge_atTop (B + |C|), hC] with n hfn hgn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hgn
  linarith [neg_abs_le (g n), le_abs_self C]

private noncomputable def dHalf (n : ℕ) : ℕ := Nat.floor (Real.sqrt (n : ℝ))

private lemma tendsto_dHalf_atTop : Tendsto dHalf atTop atTop := by
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [eventually_ge_atTop (b ^ 2)] with n hn
  exact Nat.le_floor ((Real.sqrt_sq (Nat.cast_nonneg b)).symm.trans_le
    (Real.sqrt_le_sqrt (by exact_mod_cast hn)))

private noncomputable def stirlingRemLogb2 (m : ℕ) : ℝ :=
  Real.logb 2 (m.factorial : ℝ) -
    ((m : ℝ) * Real.logb 2 ((m : ℝ) / Real.exp 1) +
      (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * (m : ℝ)))

private noncomputable def denomWeakF (d : ℕ) : ℝ :=
  2 * (d : ℝ) - Real.logb 2 ((2 * d).factorial : ℝ) + 2 * Real.logb 2 (d.factorial : ℝ)

private noncomputable def weakSparseLhs (n : ℕ) : ℝ :=
  ((dHalf n : ℝ) * Real.logb 2 (n : ℝ) -
    Real.logb 2 (((dHalf n).factorial : ℝ) * (1 / 2))) / denomWeakF (dHalf n)

private noncomputable def weakSparsePaper (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * (1 + 2 * (1 - 1 / 2) * Real.log (n : ℝ)) /
    Real.log (Real.pi * Real.sqrt (n : ℝ))

private noncomputable def weakSparseRepaired (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * (2 + 2 * (1 - 1 / 2) * Real.log (n : ℝ)) /
    Real.log (Real.pi * Real.sqrt (n : ℝ))

private lemma log_two_gt_two_thirds_and_lt_one :
    (2 / 3 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 ∧ 2 ≤ Real.log 16 ∧ Real.log Real.pi ≤ 2 := by
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hexp2_lt8 : Real.exp 2 < 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hexp2_gt_pi : Real.pi ≤ Real.exp 2 := by
    nlinarith [Real.exp_one_gt_d9, Real.pi_lt_four, Real.exp_pos 1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hl := Real.log_lt_log (Real.exp_pos 2) hexp2_lt8
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_exp, h8] at hl; linarith
  · rw [← Real.log_exp 1]; exact Real.log_lt_log two_pos (by linarith [Real.exp_one_gt_d9])
  · rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) (by linarith)
  · rw [← Real.log_exp 2]; exact Real.log_le_log Real.pi_pos hexp2_gt_pi

private lemma two_log2_mul_denomWeakF_eq {d : ℕ} (hd : 1 ≤ d) :
    (2 * Real.log 2) * denomWeakF d =
      Real.log (Real.pi * (d : ℝ)) +
        (2 * Real.log 2) * (2 * stirlingRemLogb2 d - stirlingRemLogb2 (2 * d)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hfac : ∀ m : ℕ, Real.logb 2 (m.factorial : ℝ) =
      (m : ℝ) * Real.logb 2 ((m : ℝ) / Real.exp 1) +
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * (m : ℝ)) + stirlingRemLogb2 m := fun m ↦ by
    dsimp only [stirlingRemLogb2]; ring
  dsimp only [denomWeakF]; rw [hfac (2 * d), hfac d]; push_cast; simp only [Real.logb]
  have h1 : Real.log (2 * (d : ℝ) / Real.exp 1) = Real.log 2 + Real.log (d : ℝ) - 1 := by
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul two_ne_zero hd_pos.ne', Real.log_exp]
  have h2 : Real.log ((d : ℝ) / Real.exp 1) = Real.log (d : ℝ) - 1 := by
    rw [Real.log_div hd_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h3 : Real.log (2 * Real.pi * (2 * (d : ℝ))) =
      2 * Real.log 2 + Real.log (Real.pi * (d : ℝ)) := by
    rw [show 2 * Real.pi * (2 * (d : ℝ)) = (2 : ℝ) ^ 2 * (Real.pi * (d : ℝ)) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have h4 : Real.log (2 * Real.pi * (d : ℝ)) = Real.log 2 + Real.log (Real.pi * (d : ℝ)) := by
    rw [show 2 * Real.pi * (d : ℝ) = 2 * (Real.pi * (d : ℝ)) by ring,
      Real.log_mul two_ne_zero (by positivity)]
  rw [h1, h2, h3, h4]; field_simp [hlog2_ne]; ring

private lemma two_log2_mul_denomWeakF_ge {n d : ℕ} (hn16 : 16 ≤ n) (hd4 : 4 ≤ d)
    (hd_half : Real.sqrt (n : ℝ) / 2 ≤ (d : ℝ)) :
    (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (2 * Real.log 2) * denomWeakF d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨_, hlog2_lt1, hlog16_ge2, _⟩ := log_two_gt_two_thirds_and_lt_one
  have hlogn_ge2 : 2 ≤ Real.log (n : ℝ) :=
    hlog16_ge2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn16))
  have hrem_sr : ∀ m : ℕ, m ≠ 0 → Real.log 2 * stirlingRemLogb2 m =
      Real.log (Stirling.stirlingSeq m) - (1 / 2 : ℝ) * Real.log Real.pi := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    dsimp only [stirlingRemLogb2]; simp only [Real.logb]
    rw [Stirling.log_stirlingSeq_formula m, Real.log_div hm_pos.ne' (Real.exp_pos 1).ne',
      Real.log_exp, show 2 * Real.pi * (m : ℝ) = (2 * (m : ℝ)) * Real.pi by ring,
      Real.log_mul (by positivity) hpi_pos.ne']
    field_simp [hlog2_pos.ne']; ring
  have hd0 : d ≠ 0 := by omega
  have h2d0 : 2 * d ≠ 0 := by omega
  have hB_sr : (2 * Real.log 2) * denomWeakF d =
      Real.log (Real.pi * (d : ℝ)) +
        4 * (Real.log (Stirling.stirlingSeq d) - (1 / 2 : ℝ) * Real.log Real.pi) -
        2 * (Real.log (Stirling.stirlingSeq (2 * d)) - (1 / 2 : ℝ) * Real.log Real.pi) := by
    rw [two_log2_mul_denomWeakF_eq (by omega), ← hrem_sr d hd0, ← hrem_sr (2 * d) h2d0]; ring
  have hsr_d_nn : 0 ≤ Real.log (Stirling.stirlingSeq d) - (1 / 2 : ℝ) * Real.log Real.pi := by
    have hsq_pi : Real.log (Real.sqrt Real.pi) = (1 / 2 : ℝ) * Real.log Real.pi := by
      rw [Real.log_sqrt hpi_pos.le]; ring
    rw [← hsq_pi, sub_nonneg]
    exact Real.log_le_log (Real.sqrt_pos.mpr hpi_pos) (Stirling.sqrt_pi_le_stirlingSeq hd0)
  have hsr2d_le : 2 * (Real.log (Stirling.stirlingSeq (2 * d)) -
      (1 / 2 : ℝ) * Real.log Real.pi) ≤ 1 / 12 := by
    have h1 := (le_abs_self _).trans (abs_log_stirlingSeq_sub_le h2d0)
    rw [show ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) by push_cast; ring] at h1
    have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hdiv : 1 / (12 * (2 * (d : ℝ))) ≤ 1 / 24 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hlogpid_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log 2 + Real.log Real.pi ≤
      Real.log (Real.pi * (d : ℝ)) := by
    have hle1 := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hd_half hpi_pos.le)
    rw [Real.log_mul hpi_pos.ne' (by positivity), Real.log_div hsq_pos.ne' two_ne_zero,
      Real.log_sqrt hn_pos.le] at hle1; linarith
  have hlogpi_gt1 : 1 < Real.log Real.pi := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.trans (by linarith [Real.pi_gt_three]))
  linarith

private lemma two_log2_mul_weakNum_eq {n d : ℕ} (hn1 : 1 ≤ n) (hd1 : 1 ≤ d) :
    (2 * Real.log 2) *
        ((d : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d.factorial : ℝ) * (1 / 2))) =
      (d : ℝ) * Real.log (n : ℝ) + 2 * (d : ℝ) * Real.log (Real.sqrt (n : ℝ) / (d : ℝ)) +
        2 * (d : ℝ) - Real.log (Real.pi * (d : ℝ)) + Real.log 2 -
        (2 * Real.log 2) * stirlingRemLogb2 d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hfac_d : Real.logb 2 (d.factorial : ℝ) =
      (d : ℝ) * Real.logb 2 ((d : ℝ) / Real.exp 1) +
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * (d : ℝ)) + stirlingRemLogb2 d := by
    dsimp only [stirlingRemLogb2]; ring
  have hlog_half :
      Real.logb 2 ((d.factorial : ℝ) * (1 / 2)) = Real.logb 2 (d.factorial : ℝ) - 1 := by
    rw [Real.logb_mul (by positivity) (by norm_num), one_div, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num)]; ring
  rw [hlog_half, hfac_d]; simp only [Real.logb]
  rw [Real.log_div hd_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
    show 2 * Real.pi * (d : ℝ) = 2 * (Real.pi * (d : ℝ)) by ring,
    Real.log_mul two_ne_zero (by positivity), Real.log_div hsq_pos.ne' hd_pos.ne',
    Real.log_sqrt hn_pos.le]
  field_simp [hlog2_ne]; ring

private lemma div_sub_div_decomp {A B Q L : ℝ} (hB : B ≠ 0) (hL : L ≠ 0) :
    A / B - Q / L = (A - Q) / B + Q * (L - B) / (B * L) := by
  field_simp; ring

private lemma isBigO_weakSparseLhs_sub_repaired :
    (fun n : ℕ ↦ weakSparseLhs n - weakSparseRepaired n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨Cs, hCs⟩ := isBigO_logb2_factorial_sub.bound
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp hCs
  have hd_ev : ∀ᶠ n : ℕ in atTop, max D₀ 4 ≤ dHalf n := tendsto_dHalf_atTop.eventually_ge_atTop _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨_, hlog2_lt1, hlog16_ge2, hlogpi_le2⟩ := log_two_gt_two_thirds_and_lt_one
  refine IsBigO.of_bound (24 * (6 * |Cs| + 2) + 32) ?_
  filter_upwards [eventually_ge_atTop 16, hd_ev] with n hn16 hdn
  have hd_ge4 : 4 ≤ dHalf n := le_of_max_le_right hdn
  have hd_geD : D₀ ≤ dHalf n := le_of_max_le_left hdn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hd_pos : (0 : ℝ) < (dHalf n : ℝ) := by positivity
  have hd_le_sq : (dHalf n : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le hsq_pos.le
  have hsq_lt_d1 : Real.sqrt (n : ℝ) < (dHalf n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd_ge4_r : (4 : ℝ) ≤ (dHalf n : ℝ) := by exact_mod_cast hd_ge4
  have hd_half_sq : Real.sqrt (n : ℝ) / 2 ≤ (dHalf n : ℝ) := by linarith
  have hrem_bound : ∀ m : ℕ, D₀ ≤ m → 1 ≤ m → |stirlingRemLogb2 m| ≤ |Cs| / (m : ℝ) := by
    intro m hmD _
    have hb := hD₀ m hmD
    change ‖stirlingRemLogb2 m‖ ≤ Cs * ‖(1 : ℝ) / m‖ at hb
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
    exact hb.trans
      ((mul_le_mul_of_nonneg_right (le_abs_self Cs) (by positivity)).trans_eq (by ring))
  have hrem_d : |stirlingRemLogb2 (dHalf n)| ≤ |Cs| / (dHalf n : ℝ) :=
    hrem_bound (dHalf n) hd_geD (by omega)
  have hrem_2d : |stirlingRemLogb2 (2 * dHalf n)| ≤ |Cs| / (dHalf n : ℝ) := by
    have h1 := hrem_bound (2 * dHalf n) (by omega) (by omega)
    rw [show ((2 * dHalf n : ℕ) : ℝ) = 2 * (dHalf n : ℝ) by push_cast; ring] at h1
    exact h1.trans ((div_le_div_iff₀ (by positivity) hd_pos).mpr (by nlinarith [abs_nonneg Cs]))
  have hlogn_ge2 : 2 ≤ Real.log (n : ℝ) :=
    hlog16_ge2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn16))
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  let A : ℝ := (2 * Real.log 2) *
    ((dHalf n : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 (((dHalf n).factorial : ℝ) * (1 / 2)))
  let B : ℝ := (2 * Real.log 2) * denomWeakF (dHalf n)
  let Q : ℝ := Real.sqrt (n : ℝ) * (2 + 2 * (1 - 1 / 2) * Real.log (n : ℝ))
  let L : ℝ := Real.log (Real.pi * Real.sqrt (n : ℝ))
  have hL_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ L := by
    dsimp only [L]; rw [Real.log_mul Real.pi_pos.ne' hsq_pos.ne', Real.log_sqrt hn_pos.le]
    linarith [Real.log_nonneg (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])]
  have hB_ge : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ B :=
    two_log2_mul_denomWeakF_ge hn16 hd_ge4 hd_half_sq
  have hB_pos : 0 < B := by linarith
  have hL_pos : 0 < L := by linarith
  have hlog_ratio_nn : 0 ≤ Real.log (Real.sqrt (n : ℝ) / (dHalf n : ℝ)) :=
    Real.log_nonneg ((one_le_div hd_pos).mpr hd_le_sq)
  have hlog_ratio_le : Real.log (Real.sqrt (n : ℝ) / (dHalf n : ℝ)) ≤ 1 / (dHalf n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsq_pos hd_pos)
    have h2 : Real.sqrt (n : ℝ) / (dHalf n : ℝ) - 1 ≤ 1 / (dHalf n : ℝ) := by
      rw [div_sub_one hd_pos.ne', div_le_div_iff_of_pos_right hd_pos]; linarith
    linarith
  have hLB_abs : |L - B| ≤ (6 * |Cs| + 2) / (dHalf n : ℝ) := by
    have hsub : L - B = Real.log (Real.sqrt (n : ℝ) / (dHalf n : ℝ)) -
        (2 * Real.log 2) * (2 * stirlingRemLogb2 (dHalf n) - stirlingRemLogb2 (2 * dHalf n)) := by
      dsimp only [L, B]; rw [two_log2_mul_denomWeakF_eq (by omega)]
      have hl : Real.log (Real.pi * Real.sqrt (n : ℝ)) - Real.log (Real.pi * (dHalf n : ℝ)) =
          Real.log (Real.sqrt (n : ℝ) / (dHalf n : ℝ)) := by
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp [Real.pi_pos.ne']
      linarith
    rw [hsub]
    have h1 := abs_sub_le_add_abs (Real.log (Real.sqrt (n : ℝ) / (dHalf n : ℝ)))
      ((2 * Real.log 2) * (2 * stirlingRemLogb2 (dHalf n) - stirlingRemLogb2 (2 * dHalf n)))
    rw [abs_of_nonneg hlog_ratio_nn, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.log 2)] at h1
    have h2 : |2 * stirlingRemLogb2 (dHalf n) - stirlingRemLogb2 (2 * dHalf n)| ≤
        3 * |Cs| / (dHalf n : ℝ) := by
      calc |2 * stirlingRemLogb2 (dHalf n) - stirlingRemLogb2 (2 * dHalf n)|
          ≤ |2 * stirlingRemLogb2 (dHalf n)| + |stirlingRemLogb2 (2 * dHalf n)| :=
            abs_sub_le_add_abs _ _
        _ = 2 * |stirlingRemLogb2 (dHalf n)| + |stirlingRemLogb2 (2 * dHalf n)| := by
            rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (|Cs| / (dHalf n : ℝ)) + |Cs| / (dHalf n : ℝ) := by linarith
        _ = 3 * |Cs| / (dHalf n : ℝ) := by ring
    have h3 : (2 * Real.log 2) * |2 * stirlingRemLogb2 (dHalf n) - stirlingRemLogb2 (2 * dHalf n)| ≤
        6 * |Cs| / (dHalf n : ℝ) := by
      calc (2 * Real.log 2) * |2 * stirlingRemLogb2 (dHalf n) - stirlingRemLogb2 (2 * dHalf n)|
          ≤ 2 * |2 * stirlingRemLogb2 (dHalf n) - stirlingRemLogb2 (2 * dHalf n)| :=
            mul_le_mul_of_nonneg_right (by linarith : 2 * Real.log 2 ≤ 2) (abs_nonneg _)
        _ ≤ 2 * (3 * |Cs| / (dHalf n : ℝ)) := by linarith
        _ = 6 * |Cs| / (dHalf n : ℝ) := by ring
    have h4 : 1 / (dHalf n : ℝ) + 6 * |Cs| / (dHalf n : ℝ) ≤ (6 * |Cs| + 2) / (dHalf n : ℝ) := by
      rw [← add_div, div_le_div_iff_of_pos_right hd_pos]; linarith
    linarith
  have hAQ_abs : |A - Q| ≤ (2 * (6 * |Cs| + 2) + 8) * Real.log (n : ℝ) := by
    dsimp only [A, Q]; rw [two_log2_mul_weakNum_eq (by omega) (by omega)]
    let t1 := ((dHalf n : ℝ) - Real.sqrt (n : ℝ)) * Real.log (n : ℝ)
    let t2 := 2 * ((dHalf n : ℝ) - Real.sqrt (n : ℝ))
    let t3 := 2 * (dHalf n : ℝ) * Real.log (Real.sqrt (n : ℝ) / (dHalf n : ℝ))
    let t4 := Real.log (Real.pi * (dHalf n : ℝ))
    let t5 := Real.log 2 - (2 * Real.log 2) * stirlingRemLogb2 (dHalf n)
    have hrew : (dHalf n : ℝ) * Real.log (n : ℝ) +
          2 * (dHalf n : ℝ) * Real.log (Real.sqrt (n : ℝ) / (dHalf n : ℝ)) +
          2 * (dHalf n : ℝ) - Real.log (Real.pi * (dHalf n : ℝ)) + Real.log 2 -
          (2 * Real.log 2) * stirlingRemLogb2 (dHalf n) -
          Real.sqrt (n : ℝ) * (2 + 2 * (1 - 1 / 2) * Real.log (n : ℝ)) =
        t1 + t2 + t3 - t4 + t5 := by dsimp only [t1, t2, t3, t4, t5]; ring
    rw [hrew]
    have hd_sub : |(dHalf n : ℝ) - Real.sqrt (n : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 : |t1| ≤ Real.log (n : ℝ) := by
      dsimp only [t1]; rw [abs_mul, abs_of_pos hlogn_pos]
      exact (mul_le_mul_of_nonneg_right hd_sub hlogn_pos.le).trans_eq (one_mul _)
    have ht2 : |t2| ≤ 2 := by dsimp only [t2]; rw [abs_mul, abs_of_pos two_pos]; linarith
    have ht3 : |t3| ≤ 2 := by
      dsimp only [t3]; rw [abs_of_nonneg (mul_nonneg (by positivity) hlog_ratio_nn)]
      have := mul_le_mul_of_nonneg_left hlog_ratio_le (by positivity : 0 ≤ 2 * (dHalf n : ℝ))
      have hc : 2 * (dHalf n : ℝ) * (1 / (dHalf n : ℝ)) = 2 := by field_simp [hd_pos.ne']
      linarith
    have ht4 : |t4| ≤ 2 + (1 / 2 : ℝ) * Real.log (n : ℝ) := by
      dsimp only [t4]
      rw [abs_of_nonneg (Real.log_nonneg (by nlinarith [Real.pi_gt_three]))]
      have hle1 := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hd_le_sq Real.pi_pos.le)
      rw [Real.log_mul Real.pi_pos.ne' hsq_pos.ne', Real.log_sqrt hn_pos.le] at hle1; linarith
    have ht5 : |t5| ≤ 6 * |Cs| + 2 := by
      dsimp only [t5]
      have h1 := abs_sub_le_add_abs (Real.log 2) ((2 * Real.log 2) * stirlingRemLogb2 (dHalf n))
      rw [abs_of_pos hlog2_pos, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.log 2)] at h1
      have hrd1 : |stirlingRemLogb2 (dHalf n)| ≤ |Cs| :=
        hrem_d.trans (div_le_self (abs_nonneg Cs) (by linarith))
      have hmul2 : (2 * Real.log 2) * |stirlingRemLogb2 (dHalf n)| ≤ 2 * |Cs| :=
        (mul_le_mul_of_nonneg_right (by linarith : 2 * Real.log 2 ≤ 2) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hrd1 two_pos.le)
      linarith [abs_nonneg Cs]
    have hCs_log : 2 * |Cs| ≤ |Cs| * Real.log (n : ℝ) := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hlogn_ge2 (abs_nonneg Cs)
    have hrhs_exp : (2 * (6 * |Cs| + 2) + 8) * Real.log (n : ℝ) =
        12 * (|Cs| * Real.log (n : ℝ)) + 12 * Real.log (n : ℝ) := by ring
    rw [hrhs_exp]
    linarith [abs_add_le (t1 + t2 + t3 - t4) t5, abs_sub_le_add_abs (t1 + t2 + t3) t4,
      abs_add_le (t1 + t2) t3, abs_add_le t1 t2, mul_nonneg (abs_nonneg Cs) hlogn_pos.le]
  have hlhs_eq : weakSparseLhs n = A / B := by
    dsimp only [weakSparseLhs, A, B]
    exact (mul_div_mul_left _ _ (by positivity : (2 * Real.log 2) ≠ 0)).symm
  have hrhs_eq : weakSparseRepaired n = Q / L := rfl
  rw [hlhs_eq, hrhs_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
    div_sub_div_decomp hB_pos.ne' hL_pos.ne']
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hQ_le : Q ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    dsimp only [Q]
    have hlin : 2 + 2 * (1 - (1 / 2 : ℝ)) * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_left hlin hsq_pos.le).trans_eq (by ring)
  have hp1 : |(A - Q) / B| ≤ 8 * (6 * |Cs| + 2) + 32 := by
    rw [abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]
    exact (hAQ_abs.trans_eq (by ring : (2 * (6 * |Cs| + 2) + 8) * Real.log (n : ℝ) =
      (8 * (6 * |Cs| + 2) + 32) * ((1 / 4 : ℝ) * Real.log (n : ℝ)))).trans
      (mul_le_mul_of_nonneg_left hB_ge (by positivity))
  have hp2 : |Q * (L - B) / (B * L)| ≤ 16 * (6 * |Cs| + 2) := by
    rw [abs_div, abs_mul, abs_of_pos hQ_pos, abs_of_pos (mul_pos hB_pos hL_pos),
      div_le_iff₀ (mul_pos hB_pos hL_pos)]
    have hQLB : Q * |L - B| ≤ 4 * (6 * |Cs| + 2) * Real.log (n : ℝ) := by
      calc Q * |L - B|
          ≤ (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) * ((6 * |Cs| + 2) / (dHalf n : ℝ)) :=
            mul_le_mul hQ_le hLB_abs (abs_nonneg _) (by positivity)
        _ = 2 * (6 * |Cs| + 2) * Real.log (n : ℝ) *
            (Real.sqrt (n : ℝ) / (dHalf n : ℝ)) := by ring
        _ ≤ 2 * (6 * |Cs| + 2) * Real.log (n : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hd_pos).mpr (by linarith)) (by positivity)
        _ = 4 * (6 * |Cs| + 2) * Real.log (n : ℝ) := by ring
    have hBL_ge : (1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ B * L := by
      have := mul_le_mul hB_ge hL_ge (by positivity) hB_pos.le; linarith
    have hlog_sq : 2 * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_right hlogn_ge2 hlogn_pos.le
    have hC_log : 4 * (6 * |Cs| + 2) * Real.log (n : ℝ) ≤
        16 * (6 * |Cs| + 2) * ((1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
      calc 4 * (6 * |Cs| + 2) * Real.log (n : ℝ)
          = (2 * (6 * |Cs| + 2)) * (2 * Real.log (n : ℝ)) := by ring
        _ ≤ (2 * (6 * |Cs| + 2)) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 16 * (6 * |Cs| + 2) * ((1 / 8 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
    exact (hQLB.trans hC_log).trans (mul_le_mul_of_nonneg_left hBL_ge (by positivity))
  exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))

/-- At $\beta = 1/2$ ($d = \lfloor \sqrt{n} \rfloor$) and $\gamma = 1/2$, the difference between
the additive weak-recovery main term and $\sqrt{n}(1 + 2(1 - \beta)\log n) / \log(\pi \sqrt{n})$
tends to $+\infty$ (hence is not $O(1)$), whereas replacing the constant `1` by `2` yields an
$O(1)$ remainder. -/
theorem errata_sparseWeakConstant_not_isBigO_one :
    let d_half : ℕ → ℕ := fun n ↦ Nat.floor (Real.sqrt (n : ℝ))
    let F_local : ℕ → ℝ := fun d ↦
      2 * (d : ℝ) - Real.logb 2 ((2 * d).factorial : ℝ) + 2 * Real.logb 2 (d.factorial : ℝ)
    let lhs : ℕ → ℝ := fun n ↦
      ((d_half n : ℝ) * Real.logb 2 (n : ℝ) -
        Real.logb 2 (((d_half n).factorial : ℝ) * (1 / 2))) / F_local (d_half n)
    let rhsPaper : ℕ → ℝ := fun n ↦
      Real.sqrt (n : ℝ) * (1 + 2 * (1 - 1 / 2) * Real.log (n : ℝ)) /
        Real.log (Real.pi * Real.sqrt (n : ℝ))
    let rhsRepaired : ℕ → ℝ := fun n ↦
      Real.sqrt (n : ℝ) * (2 + 2 * (1 - 1 / 2) * Real.log (n : ℝ)) /
        Real.log (Real.pi * Real.sqrt (n : ℝ))
    Tendsto (fun n : ℕ ↦ lhs n - rhsPaper n) atTop atTop ∧
      ¬ (fun n : ℕ ↦ lhs n - rhsPaper n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (fun n : ℕ ↦ lhs n - rhsRepaired n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro d_half F_local lhs rhsPaper rhsRepaired
  change Tendsto (fun n : ℕ ↦ weakSparseLhs n - weakSparsePaper n) atTop atTop ∧
    ¬ (fun n : ℕ ↦ weakSparseLhs n - weakSparsePaper n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
    (fun n : ℕ ↦ weakSparseLhs n - weakSparseRepaired n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))
  have hRepaired := isBigO_weakSparseLhs_sub_repaired
  have hdiff_tendsto : Tendsto (fun n : ℕ ↦ weakSparseRepaired n - weakSparsePaper n)
      atTop atTop := by
    have h_arg_top : Tendsto (fun n : ℕ ↦ Real.pi * Real.sqrt (n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos
    have h_little : (fun n : ℕ ↦ Real.log (Real.pi * Real.sqrt (n : ℝ))) =o[atTop]
        (fun n : ℕ ↦ Real.pi * Real.sqrt (n : ℝ)) :=
      Real.isLittleO_log_id_atTop.comp_tendsto h_arg_top
    rw [Filter.tendsto_atTop]
    intro M
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    filter_upwards [(isLittleO_iff.mp h_little) (by positivity : 0 < 1 / (Real.pi * M')),
      eventually_ge_atTop 1] with n hn_o hn1
    have h1_le_sq : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
    have hlog_pos : 0 < Real.log (Real.pi * Real.sqrt (n : ℝ)) :=
      Real.log_pos (by nlinarith [Real.pi_gt_three])
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (by positivity)] at hn_o
    have hsimpl : weakSparseRepaired n - weakSparsePaper n =
        Real.sqrt (n : ℝ) / Real.log (Real.pi * Real.sqrt (n : ℝ)) := by
      dsimp only [weakSparseRepaired, weakSparsePaper]; field_simp [hlog_pos.ne']; ring
    rw [hsimpl]
    have h1 : M' * Real.log (Real.pi * Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hn_o hM'_pos.le
      have hc : M' * (1 / (Real.pi * M') * (Real.pi * Real.sqrt (n : ℝ))) = Real.sqrt (n : ℝ) := by
        field_simp [Real.pi_pos.ne', hM'_pos.ne']
      linarith
    exact (le_max_left M 1).trans ((le_div_iff₀ hlog_pos).mpr h1)
  have hAtTop : Tendsto (fun n : ℕ ↦ weakSparseLhs n - weakSparsePaper n) atTop atTop :=
    (tendsto_atTop_add_isBigO_one hdiff_tendsto hRepaired).congr fun _ ↦ by ring
  exact ⟨hAtTop, not_isBigO_one_of_tendsto_atTop hAtTop, hRepaired⟩

/-- At $\beta = 1/2$ ($d = \lfloor \sqrt{n} \rfloor$), the difference between
$(d + 1)\log_2 n - \log_2((d - 1)!) - 1$ and $(d + 1 + 1/4)\log_2 n$ tends to $-\infty$ (hence is
not $O(1)$), whereas subtracting the Stirling term $d \log_2(d / e)$ yields an $O(1)$ remainder. -/
theorem errata_sparseExactStirling_not_isBigO_one :
    let d_half : ℕ → ℕ := fun n ↦ Nat.floor (Real.sqrt (n : ℝ))
    let lhs : ℕ → ℝ := fun n ↦
      (d_half n + 1 : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d_half n - 1).factorial : ℝ) - 1
    let rhsPaper : ℕ → ℝ := fun n ↦
      ((d_half n : ℝ) + 1 + 1 / 4) * Real.logb 2 (n : ℝ)
    let rhsRepaired : ℕ → ℝ := fun n ↦
      ((d_half n : ℝ) + 1 + 1 / 4) * Real.logb 2 (n : ℝ) -
        (d_half n : ℝ) * Real.logb 2 ((d_half n : ℝ) / Real.exp 1)
    Tendsto (fun n : ℕ ↦ lhs n - rhsPaper n) atTop atBot ∧
      ¬ (fun n : ℕ ↦ lhs n - rhsPaper n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (fun n : ℕ ↦ lhs n - rhsRepaired n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro d_half lhs rhsPaper rhsRepaired
  obtain ⟨Cp, hCp⟩ := isBigO_logb2_pred_factorial_sub.bound
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp hCp
  have hd_ev : ∀ᶠ n : ℕ in atTop, max D₀ 4 ≤ d_half n :=
    tendsto_dHalf_atTop.eventually_ge_atTop _
  have hRepaired : (fun n : ℕ ↦ lhs n - rhsRepaired n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (|Cp| + 4) ?_
    filter_upwards [eventually_ge_atTop 16, hd_ev] with n _ hdn
    have hd_ge4 : 4 ≤ d_half n := le_of_max_le_right hdn
    have hd_geD : D₀ ≤ d_half n := le_of_max_le_left hdn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hd_pos : (0 : ℝ) < (d_half n : ℝ) := by positivity
    have hd_le_sq : (d_half n : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le hsq_pos.le
    have hsq_lt_d1 : Real.sqrt (n : ℝ) < (d_half n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hd_ge4_r : (4 : ℝ) ≤ (d_half n : ℝ) := by exact_mod_cast hd_ge4
    let rem : ℝ := Real.logb 2 ((d_half n - 1).factorial : ℝ) -
      ((d_half n : ℝ) * Real.logb 2 ((d_half n : ℝ) / Real.exp 1) +
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / (d_half n : ℝ)))
    have hrem_le : |rem| ≤ |Cp| := by
      have hb := hD₀ (d_half n) hd_geD
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
      calc
        |rem| ≤ Cp * ((1 : ℝ) / (d_half n)) := hb
        _ ≤ |Cp| * ((1 : ℝ) / (d_half n)) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cp) (by positivity)
        _ ≤ |Cp| := by rw [mul_one_div]; exact div_le_self (abs_nonneg Cp) (by linarith)
    have hlog_sq : Real.logb 2 (Real.sqrt (n : ℝ)) = (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) := by
      simp only [Real.logb]; rw [Real.log_sqrt hn_pos.le]; ring
    have hdiff : lhs n - rhsRepaired n =
        -(1 / 2 : ℝ) * Real.logb 2 (Real.sqrt (n : ℝ) / (d_half n : ℝ)) -
          (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi) - 1 - rem := by
      have hfac : Real.logb 2 ((d_half n - 1).factorial : ℝ) =
          (d_half n : ℝ) * Real.logb 2 ((d_half n : ℝ) / Real.exp 1) +
            (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / (d_half n : ℝ)) + rem := by
        dsimp only [rem]; ring
      dsimp only [lhs, rhsRepaired]
      rw [hfac, Real.logb_div (by positivity) hd_pos.ne',
        Real.logb_div hsq_pos.ne' hd_pos.ne', hlog_sq]
      ring
    have hratio_ge1 : 1 ≤ Real.sqrt (n : ℝ) / (d_half n : ℝ) := (one_le_div hd_pos).mpr hd_le_sq
    have hratio_le2 : Real.sqrt (n : ℝ) / (d_half n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]; linarith
    have hlogb_ratio_nn : 0 ≤ Real.logb 2 (Real.sqrt (n : ℝ) / (d_half n : ℝ)) :=
      Real.logb_nonneg (by norm_num) hratio_ge1
    have hlogb_ratio_le1 : Real.logb 2 (Real.sqrt (n : ℝ) / (d_half n : ℝ)) ≤ 1 := by
      calc
        Real.logb 2 (Real.sqrt (n : ℝ) / (d_half n : ℝ)) ≤ Real.logb 2 2 :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio_le2
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    have hlogb_2pi_nn : 0 ≤ Real.logb 2 (2 * Real.pi) :=
      Real.logb_nonneg (by norm_num) (by linarith [Real.pi_gt_three])
    have hlogb_2pi_le3 : Real.logb 2 (2 * Real.pi) ≤ 3 := by
      calc
        Real.logb 2 (2 * Real.pi) ≤ Real.logb 2 ((2 : ℝ) ^ 3) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ (2 : ℝ) ^ 3)
        _ = 3 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
    constructor <;> linarith [neg_abs_le rem, le_abs_self rem]
  have hstirling_top : Tendsto
      (fun n : ℕ ↦ (d_half n : ℝ) * Real.logb 2 ((d_half n : ℝ) / Real.exp 1))
      atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [tendsto_dHalf_atTop.eventually_ge_atTop (max 6 (Nat.ceil |B|))]
      with n hdn
    have hd6 : (6 : ℝ) ≤ (d_half n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hdn
    have h2e : 2 ≤ (d_half n : ℝ) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
    have hlog_ge1 : 1 ≤ Real.logb 2 ((d_half n : ℝ) / Real.exp 1) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((d_half n : ℝ) / Real.exp 1) :=
          Real.logb_le_logb_of_le (by norm_num) two_pos h2e
    have hB_le_d : B ≤ (d_half n : ℝ) := by
      have h1 : (Nat.ceil |B| : ℝ) ≤ (d_half n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hdn
      linarith [le_abs_self B, Nat.le_ceil |B|]
    nlinarith [show (0 : ℝ) ≤ (d_half n : ℝ) by positivity]
  have hneg_top : Tendsto (fun n : ℕ ↦ rhsPaper n - lhs n) atTop atTop :=
    (tendsto_atTop_add_isBigO_one hstirling_top hRepaired.neg_left).congr fun n ↦ by
      dsimp only [rhsPaper, rhsRepaired]; ring
  have hAtBot : Tendsto (fun n : ℕ ↦ lhs n - rhsPaper n) atTop atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp hneg_top).congr fun _ ↦ by
      dsimp only [Function.comp_def]; ring
  exact ⟨hAtBot, not_isBigO_one_of_tendsto_atBot hAtBot, hRepaired⟩

private noncomputable def dThird (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))

private lemma tendsto_dThird_atTop : Tendsto dThird atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (b ^ 3)] with n hn
  have hbn : (b : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb_le : (b : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : ((b : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = (b : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg b)]; norm_num
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) (by simpa using hbn) (by positivity)
  exact Nat.le_floor hb_le

private lemma div_succ_pow_ge_exp_neg_one {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-1) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog : -(1 / (m : ℝ)) ≤ Real.log ((m : ℝ) / ((m : ℝ) + 1)) := by
    have hinv : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
    rw [Real.log_div hm1_pos.ne' hm_pos.ne', hinv] at h
    rw [Real.log_div hm_pos.ne' hm1_pos.ne']
    linarith
  have hm_log : -1 ≤ (m : ℝ) * Real.log ((m : ℝ) / ((m : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_left hlog hm_pos.le
    have hc : (m : ℝ) * (-(1 / (m : ℝ))) = -1 := by field_simp [hm_pos.ne']
    linarith
  rw [← Real.exp_log (pow_pos (div_pos hm_pos hm1_pos) m), Real.log_pow]
  exact Real.exp_le_exp.mpr hm_log

private lemma inv_neg_logb2_one_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < -Real.logb 2 (1 - x) ∧ 1 / (-Real.logb 2 (1 - x)) ≤ Real.log 2 / x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le : x ≤ -Real.log (1 - x) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x)]
  have hneg_eq : -Real.logb 2 (1 - x) = (-Real.log (1 - x)) / Real.log 2 := by
    simp [Real.logb, neg_div]
  have hneg_pos : 0 < -Real.logb 2 (1 - x) := by
    rw [hneg_eq]; exact div_pos (by linarith) hlog2_pos
  refine ⟨hneg_pos, ?_⟩
  rw [hneg_eq, one_div_div]
  exact div_le_div_of_nonneg_left hlog2_pos.le hx0 h_le

private lemma eventually_quarter_d_logb2_le_pred_factorial :
    ∀ᶠ n : ℕ in atTop,
      (1 / 4 : ℝ) * (dThird n : ℝ) * Real.logb 2 (n : ℝ) ≤
        Real.logb 2 ((dThird n - 1).factorial : ℝ) := by
  obtain ⟨Cp, hCp⟩ := isBigO_logb2_pred_factorial_sub.bound
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp hCp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_top : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop := by
    refine ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (inv_pos.mpr hlog2_pos)).congr fun n ↦ by simp [Real.logb, div_eq_mul_inv]
  have hlog_o : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto
      tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_dThird_atTop.eventually_ge_atTop (max D₀ 16),
    hlogn_top.eventually_ge_atTop (48 + 12 * |Cp|),
    (isLittleO_iff.mp hlog_o) (by positivity : 0 < Real.log 2 / 2),
    eventually_ge_atTop 2] with n hdn hln_big hlo hn2
  have hd16 : 16 ≤ dThird n := le_of_max_le_right hdn
  have hdD : D₀ ≤ dThird n := le_of_max_le_left hdn
  have hd_pos : (0 : ℝ) < (dThird n : ℝ) := by positivity
  have hd16_r : (16 : ℝ) ≤ (dThird n : ℝ) := by exact_mod_cast hd16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcbrt_lt : (n : ℝ) ^ (1 / 3 : ℝ) < (dThird n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcbrt_le_2d : (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (dThird n : ℝ) := by linarith
  have hlogn_le_d : Real.logb 2 (n : ℝ) ≤ (dThird n : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hlo
    simp only [Real.logb]
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  have hlogd_ge : (1 / 3 : ℝ) * Real.logb 2 (n : ℝ) - 1 ≤ Real.logb 2 (dThird n : ℝ) := by
    have hn_le_8d3 : (n : ℝ) ≤ 8 * (dThird n : ℝ) ^ 3 := by
      have h1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_mul hn_pos.le]; norm_num
      have h2 := Real.rpow_le_rpow (by positivity) hcbrt_le_2d (by norm_num : (0 : ℝ) ≤ 3)
      have h3 : (2 * (dThird n : ℝ)) ^ (3 : ℝ) = 8 * (dThird n : ℝ) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h1, h3] at h2
      exact h2
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hn_le_8d3
    have h8d3 : Real.logb 2 (8 * (dThird n : ℝ) ^ 3) =
        3 + 3 * Real.logb 2 (dThird n : ℝ) := by
      rw [Real.logb_mul (by norm_num) (by positivity),
        show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h8d3] at hle
    linarith
  let rem : ℝ := Real.logb 2 ((dThird n - 1).factorial : ℝ) -
    ((dThird n : ℝ) * Real.logb 2 ((dThird n : ℝ) / Real.exp 1) +
      (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / (dThird n : ℝ)))
  have hrem_ge : -|Cp| ≤ rem := by
    have hb := hD₀ (dThird n) hdD
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
    have h1 : |rem| ≤ |Cp| :=
      hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cp) (by positivity)).trans
        (by rw [mul_one_div]; exact div_le_self (abs_nonneg Cp) (by linarith)))
    linarith [neg_abs_le rem]
  have hlogb_e_le2 : Real.logb 2 (Real.exp 1) ≤ 2 := by
    calc
      Real.logb 2 (Real.exp 1) ≤ Real.logb 2 ((2 : ℝ) ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (Real.exp_pos 1)
          (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (2 : ℝ) ^ 2)
      _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hlog_de_ge : (1 / 3 : ℝ) * Real.logb 2 (n : ℝ) - 3 ≤
      Real.logb 2 ((dThird n : ℝ) / Real.exp 1) := by
    rw [Real.logb_div hd_pos.ne' (Real.exp_pos 1).ne']
    linarith
  have hlog_2pid_ge : -(1 / 2 : ℝ) * Real.logb 2 (n : ℝ) ≤
      (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / (dThird n : ℝ)) := by
    rw [Real.logb_div (by positivity) hd_pos.ne']
    have h2pi_nn : 0 ≤ Real.logb 2 (2 * Real.pi) :=
      Real.logb_nonneg (by norm_num) (by linarith [Real.pi_gt_three])
    have hd_le_n : (dThird n : ℝ) ≤ (n : ℝ) := by
      have h1 : (dThird n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h2 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      simpa using h1.trans h2
    have hld_le_ln : Real.logb 2 (dThird n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hd_pos hd_le_n
    linarith
  have hfac_eq : Real.logb 2 ((dThird n - 1).factorial : ℝ) =
      (dThird n : ℝ) * Real.logb 2 ((dThird n : ℝ) / Real.exp 1) +
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / (dThird n : ℝ)) + rem := by
    dsimp only [rem]; ring
  rw [hfac_eq]
  have hmul_d := mul_le_mul_of_nonneg_left hlog_de_ge hd_pos.le
  nlinarith [abs_nonneg Cp]

private noncomputable def binSparseLhs01 (n : ℕ) : ℝ :=
  ((dThird n + 1 : ℝ) * Real.logb 2 (n : ℝ) -
      Real.logb 2 ((dThird n - 1).factorial : ℝ) - 1) /
    (-Real.logb 2 (1 - 2 * (dThird n : ℝ) ^ (dThird n) /
      ((dThird n : ℝ) + 1) ^ (dThird n + 1)))

private noncomputable def binSparseRhs01a (n : ℕ) : ℝ :=
  (dThird n : ℝ) * Real.exp 1 * Real.log (Real.sqrt 2) *
    (((dThird n : ℝ) + 1 + 1 / 6) * Real.logb 2 (n : ℝ))

private noncomputable def binSparseLhs05 (n : ℕ) : ℝ :=
  ((dThird n : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((dThird n - 1).factorial : ℝ)) /
    (-Real.logb 2 (1 - ((dThird n : ℝ) - 1) ^ (dThird n - 1) /
      (dThird n : ℝ) ^ (dThird n)))

private noncomputable def binSparseRhs05a (n : ℕ) : ℝ :=
  (Int.floor ((n : ℝ) ^ (1 / 3 : ℝ) - 1) : ℝ) * Real.exp 1 * Real.log 2 *
    (((dThird n : ℝ) + 1 / 6) * Real.logb 2 (n : ℝ))

private lemma div_neg_logb2_pow_ratio_le {m : ℕ} {c N U : ℝ} (hm : 2 ≤ m) (hc0 : 0 < c)
    (hc2 : c ≤ 2) (hU : 0 ≤ U) (hN : N ≤ U) :
    N / (-Real.logb 2 (1 - c * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1))) ≤
      U * (((m : ℝ) + 1) * Real.exp 1 * Real.log 2 / c) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  let z : ℝ := c * (m : ℝ) ^ m / ((m : ℝ) + 1) ^ (m + 1)
  have hz_eq : z = (c / ((m : ℝ) + 1)) * ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
    dsimp only [z]; rw [pow_succ, div_pow]
    field_simp [hm1_pos.ne', (pow_pos hm1_pos m).ne']
  have hz_pos : 0 < z := by rw [hz_eq]; positivity
  have hz_lt1 : z < 1 := by
    rw [hz_eq]
    have hp : ((m : ℝ) / ((m : ℝ) + 1)) ^ m ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hm1_pos).mpr (by linarith))
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hp)
      ((div_lt_one hm1_pos).mpr (by linarith))
  have hz_ge : c / (((m : ℝ) + 1) * Real.exp 1) ≤ z := by
    rw [hz_eq]
    have hge := div_succ_pow_ge_exp_neg_one (m := m) (by omega)
    rw [Real.exp_neg] at hge
    calc c / (((m : ℝ) + 1) * Real.exp 1)
        = (c / ((m : ℝ) + 1)) * (Real.exp 1)⁻¹ := by field_simp [hm1_pos.ne', he_pos.ne']
      _ ≤ (c / ((m : ℝ) + 1)) * ((m : ℝ) / ((m : ℝ) + 1)) ^ m :=
        mul_le_mul_of_nonneg_left hge (by positivity)
  obtain ⟨hden_pos, hinv_le⟩ := inv_neg_logb2_one_sub_le hz_pos hz_lt1
  have hinv_le2 : 1 / (-Real.logb 2 (1 - z)) ≤ ((m : ℝ) + 1) * Real.exp 1 * Real.log 2 / c := by
    refine hinv_le.trans
      ((div_le_div_of_nonneg_left hlog2_pos.le (by positivity) hz_ge).trans_eq ?_)
    field_simp [hm1_pos.ne', he_pos.ne', hc0.ne']
  change N / (-Real.logb 2 (1 - z)) ≤ _
  by_cases hN0 : 0 ≤ N
  · rw [div_eq_mul_one_div]
    exact mul_le_mul hN hinv_le2 (by positivity) hU
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hN0) hden_pos.le).trans (by positivity)

private lemma tendsto_binSparse01_sub_atBot :
    Tendsto (fun n : ℕ ↦ binSparseLhs01 n - binSparseRhs01a n) atTop atBot := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_sq2 : Real.log (Real.sqrt 2) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.log_sqrt two_pos.le]; ring
  obtain ⟨h23, _, _, _⟩ := log_two_gt_two_thirds_and_lt_one
  have he_log_ge : 1 ≤ Real.exp 1 * Real.log 2 := by nlinarith [Real.exp_one_gt_d9]
  rw [tendsto_atBot]
  intro B
  filter_upwards [tendsto_dThird_atTop.eventually_ge_atTop (max 16 (Nat.ceil (8 * |B|))),
    eventually_quarter_d_logb2_le_pred_factorial, eventually_ge_atTop 4] with n hdn hfac hn4
  have hd16 : 16 ≤ dThird n := le_of_max_le_left hdn
  have hdB : Nat.ceil (8 * |B|) ≤ dThird n := le_of_max_le_right hdn
  have hd_pos : (0 : ℝ) < (dThird n : ℝ) := by positivity
  have hd16_r : (16 : ℝ) ≤ (dThird n : ℝ) := by exact_mod_cast hd16
  have hln_ge1 : 1 ≤ Real.logb 2 (n : ℝ) :=
    (Real.logb_self_eq_one (b := 2) (by norm_num)).symm.trans_le
      (Real.logb_le_logb_of_le (by norm_num) two_pos (by exact_mod_cast (by omega : 2 ≤ n)))
  have hlhs_le : binSparseLhs01 n ≤
      (7 / 8 : ℝ) * (dThird n : ℝ) *
        (((dThird n : ℝ) + 1) * Real.exp 1 * Real.log (Real.sqrt 2)) * Real.logb 2 (n : ℝ) := by
    dsimp only [binSparseLhs01]
    refine (div_neg_logb2_pow_ratio_le (m := dThird n) (c := 2)
      (U := (7 / 8 : ℝ) * (dThird n : ℝ) * Real.logb 2 (n : ℝ)) (by omega) two_pos le_rfl
      (by positivity) (by nlinarith)).trans_eq ?_
    rw [hlog_sq2]; ring
  have hrhs_ge : (dThird n : ℝ) * (((dThird n : ℝ) + 1) * Real.exp 1 * Real.log (Real.sqrt 2)) *
      Real.logb 2 (n : ℝ) ≤ binSparseRhs01a n := by
    dsimp only [binSparseRhs01a]; rw [hlog_sq2]
    have : 0 ≤ (dThird n : ℝ) * Real.exp 1 * ((1 / 2 : ℝ) * Real.log 2) *
        Real.logb 2 (n : ℝ) := by positivity
    nlinarith
  have hprod_ge1 : 1 ≤ ((dThird n : ℝ) + 1) * Real.exp 1 * Real.log (Real.sqrt 2) *
      Real.logb 2 (n : ℝ) := by
    rw [hlog_sq2]
    have h1 := one_le_mul_of_one_le_of_one_le
      (show 1 ≤ ((dThird n : ℝ) + 1) * (1 / 2 : ℝ) by linarith) he_log_ge
    linarith [one_le_mul_of_one_le_of_one_le h1 hln_ge1]
  have hd_mul_ge : (dThird n : ℝ) ≤ (dThird n : ℝ) *
      (((dThird n : ℝ) + 1) * Real.exp 1 * Real.log (Real.sqrt 2)) * Real.logb 2 (n : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hprod_ge1 hd_pos.le]
  have hd_ge_8B : 8 * |B| ≤ (dThird n : ℝ) :=
    (Nat.le_ceil (8 * |B|)).trans (by exact_mod_cast hdB)
  linarith [neg_abs_le B]

private lemma tendsto_binSparse05_sub_atBot :
    Tendsto (fun n : ℕ ↦ binSparseLhs05 n - binSparseRhs05a n) atTop atBot := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h23, _, _, _⟩ := log_two_gt_two_thirds_and_lt_one
  have he_log_ge : 1 ≤ Real.exp 1 * Real.log 2 := by nlinarith [Real.exp_one_gt_d9]
  rw [tendsto_atBot]
  intro B
  filter_upwards [tendsto_dThird_atTop.eventually_ge_atTop (max 16 (Nat.ceil (8 * |B|))),
    eventually_quarter_d_logb2_le_pred_factorial, eventually_ge_atTop 4] with n hdn hfac hn4
  have hd16 : 16 ≤ dThird n := le_of_max_le_left hdn
  have hdB : Nat.ceil (8 * |B|) ≤ dThird n := le_of_max_le_right hdn
  have hd_pos : (0 : ℝ) < (dThird n : ℝ) := by positivity
  have hd16_r : (16 : ℝ) ≤ (dThird n : ℝ) := by exact_mod_cast hd16
  have hln_ge1 : 1 ≤ Real.logb 2 (n : ℝ) :=
    (Real.logb_self_eq_one (b := 2) (by norm_num)).symm.trans_le
      (Real.logb_le_logb_of_le (by norm_num) two_pos (by exact_mod_cast (by omega : 2 ≤ n)))
  have hlhs_le : binSparseLhs05 n ≤
      (3 / 4 : ℝ) * (dThird n : ℝ) ^ 2 * Real.exp 1 * Real.log 2 * Real.logb 2 (n : ℝ) := by
    have hm_sub : ((dThird n - 1 : ℕ) : ℝ) = (dThird n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hlhs_rw : binSparseLhs05 n =
        ((dThird n : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((dThird n - 1).factorial : ℝ)) /
          (-Real.logb 2 (1 - 1 * ((dThird n - 1 : ℕ) : ℝ) ^ (dThird n - 1) /
            (((dThird n - 1 : ℕ) : ℝ) + 1) ^ (dThird n - 1 + 1))) := by
      dsimp only [binSparseLhs05]
      rw [hm_sub, sub_add_cancel, one_mul, Nat.sub_add_cancel (by omega)]
    rw [hlhs_rw]
    refine (div_neg_logb2_pow_ratio_le (m := dThird n - 1) (c := 1)
      (U := (3 / 4 : ℝ) * (dThird n : ℝ) * Real.logb 2 (n : ℝ)) (by omega) zero_lt_one
      (by norm_num) (by positivity) (by linarith)).trans_eq ?_
    rw [hm_sub, sub_add_cancel]; ring
  have hint_floor : (dThird n : ℝ) - 1 ≤ (Int.floor ((n : ℝ) ^ (1 / 3 : ℝ) - 1) : ℝ) := by
    dsimp only [dThird]
    exact_mod_cast Int.le_floor.mpr (by
      push_cast; linarith [Nat.floor_le (a := (n : ℝ) ^ (1 / 3 : ℝ)) (by positivity)])
  have hrhs_ge : (7 / 8 : ℝ) * (dThird n : ℝ) ^ 2 * Real.exp 1 * Real.log 2 *
      Real.logb 2 (n : ℝ) ≤ binSparseRhs05a n := by
    dsimp only [binSparseRhs05a]
    have hprod1 : (7 / 8 : ℝ) * (dThird n : ℝ) ^ 2 ≤
        (Int.floor ((n : ℝ) ^ (1 / 3 : ℝ) - 1) : ℝ) * ((dThird n : ℝ) + 1 / 6) := by
      calc (7 / 8 : ℝ) * (dThird n : ℝ) ^ 2
          = ((7 / 8 : ℝ) * (dThird n : ℝ)) * (dThird n : ℝ) := by ring
        _ ≤ (Int.floor ((n : ℝ) ^ (1 / 3 : ℝ) - 1) : ℝ) * ((dThird n : ℝ) + 1 / 6) :=
          mul_le_mul (by linarith) (by linarith) hd_pos.le (by linarith)
    linarith [mul_le_mul_of_nonneg_right hprod1
      (by positivity : 0 ≤ Real.exp 1 * Real.log 2 * Real.logb 2 (n : ℝ))]
  have hprod_ge1 : 1 ≤ (dThird n : ℝ) * Real.exp 1 * Real.log 2 * Real.logb 2 (n : ℝ) := by
    have h1 := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ (dThird n : ℝ)) he_log_ge
    linarith [one_le_mul_of_one_le_of_one_le h1 hln_ge1]
  have hsq_ge : (dThird n : ℝ) ≤
      (dThird n : ℝ) ^ 2 * Real.exp 1 * Real.log 2 * Real.logb 2 (n : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hprod_ge1 hd_pos.le]
  have hd_ge_8B : 8 * |B| ≤ (dThird n : ℝ) :=
    (Nat.le_ceil (8 * |B|)).trans (by exact_mod_cast hdB)
  linarith [neg_abs_le B]

/-- In the binary exact-recovery sparse regime $0 < \beta < 1/2$ (instantiated at $\beta = 1/3$,
$d = \lfloor n^{1/3} \rfloor$), the differences between the binary exact-recovery main terms and
the displayed sparse-regime polynomial-logarithmic expressions both tend to $-\infty$ (hence are
not $O(1)$) due to the omitted $-d \log_2(d / e)$ Stirling term. -/
theorem errata_sparseBinaryExactStirling_not_isBigO_one :
    let d_third : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ (1 / 3 : ℝ))
    let lhs01 : ℕ → ℝ := fun n ↦
      ((d_third n + 1 : ℝ) * Real.logb 2 (n : ℝ) -
          Real.logb 2 ((d_third n - 1).factorial : ℝ) - 1) /
        (-Real.logb 2 (1 - 2 * (d_third n : ℝ) ^ (d_third n) /
          ((d_third n : ℝ) + 1) ^ (d_third n + 1)))
    let rhs01a : ℕ → ℝ := fun n ↦
      (d_third n : ℝ) * Real.exp 1 * Real.log (Real.sqrt 2) *
        (((d_third n : ℝ) + 1 + 1 / 6) * Real.logb 2 (n : ℝ))
    let lhs05 : ℕ → ℝ := fun n ↦
      ((d_third n : ℝ) * Real.logb 2 (n : ℝ) - Real.logb 2 ((d_third n - 1).factorial : ℝ)) /
        (-Real.logb 2 (1 - ((d_third n : ℝ) - 1) ^ (d_third n - 1) /
          (d_third n : ℝ) ^ (d_third n)))
    let rhs05a : ℕ → ℝ := fun n ↦
      (Int.floor ((n : ℝ) ^ (1 / 3 : ℝ) - 1) : ℝ) * Real.exp 1 * Real.log 2 *
        (((d_third n : ℝ) + 1 / 6) * Real.logb 2 (n : ℝ))
    Tendsto (fun n : ℕ ↦ lhs01 n - rhs01a n) atTop atBot ∧
      ¬ (fun n : ℕ ↦ lhs01 n - rhs01a n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ lhs05 n - rhs05a n) atTop atBot ∧
      ¬ (fun n : ℕ ↦ lhs05 n - rhs05a n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro d_third lhs01 rhs01a lhs05 rhs05a
  exact ⟨tendsto_binSparse01_sub_atBot,
    not_isBigO_one_of_tendsto_atBot tendsto_binSparse01_sub_atBot,
    tendsto_binSparse05_sub_atBot,
    not_isBigO_one_of_tendsto_atBot tendsto_binSparse05_sub_atBot⟩

/-! ### 5. Section 5.5 (`\eqref{eq:51dn}`): Comparison of $c_1$ and $C$ -/

/-- For $d = 2$ (`Fin 2`) in exact recovery ($\alpha_p = 4 - p$), both in the additive model (`r₂`
at $\lambda = 1/2$) and in the binary model (`r_bin₂` at $\lambda = 1 / 3$), the maximizing index
set is $\mathcal{J} = \{1\}$ with $\alpha_1 = 3$, so for $L = 1$ lie we have
$c_1 = \frac{2}{3} C < C$ (refuting $C < c_1$ for all $L \ge 1$), whereas $C < c_1 \iff 2 \le L$
(with $c_1 = \frac{10}{3} C > C$ at $L = 5$). -/
theorem errata_noisyLogLogCoeff_lt_leadingExpC_d2_L1 :
    let α₂ : Fin 2 → ℝ := fun p ↦ (4 - p.1 : ℝ)
    let r₂ : Fin 2 → ℝ := fun p ↦ ((2 * (2 - p.1)).choose (2 - p.1) : ℝ) / (4 : ℝ) ^ (2 - p.1)
    let r_bin₂ : Fin 2 → ℝ := fun p ↦ 1 - 2 * (2 / 3 : ℝ) ^ 2 + 2 * (2 / 3 : ℝ) ^ (4 - p.1)
    noisyLogLogCoeff α₂ r₂ 1 = (2 / 3 : ℝ) * leadingExpC α₂ r₂ ∧
      noisyLogLogCoeff α₂ r₂ 1 < leadingExpC α₂ r₂ ∧
      (∀ L : ℕ, leadingExpC α₂ r₂ < noisyLogLogCoeff α₂ r₂ L ↔ 2 ≤ L) ∧
      noisyLogLogCoeff α₂ r₂ 5 = (10 / 3 : ℝ) * leadingExpC α₂ r₂ ∧
      leadingExpC α₂ r₂ < noisyLogLogCoeff α₂ r₂ 5 ∧
      noisyLogLogCoeff α₂ r_bin₂ 1 = (2 / 3 : ℝ) * leadingExpC α₂ r_bin₂ ∧
      noisyLogLogCoeff α₂ r_bin₂ 1 < leadingExpC α₂ r_bin₂ ∧
      (∀ L : ℕ, leadingExpC α₂ r_bin₂ < noisyLogLogCoeff α₂ r_bin₂ L ↔ 2 ≤ L) := by
  intro α₂ r₂ r_bin₂
  have hα : α₂ = alpha2Exact := rfl
  have hrA : r₂ = rLim2Add := rfl
  have hrB : r_bin₂ = rLim2Bin := rfl
  rw [hα, hrA, hrB]
  obtain ⟨hJ_add, _⟩ := maximizerSet_alpha2Exact_rLim2Add
  have hJ_bin := maximizerSet_alpha2Exact_rLim2Bin
  have hα1 : alpha2Exact 1 = 3 := by dsimp [alpha2Exact]; norm_num
  have hα1_pos : 0 < alpha2Exact 1 := by rw [hα1]; norm_num
  have hC_add_pos : 0 < leadingExpC alpha2Exact rLim2Add :=
    leadingExpC_pos rLim2Add_range ⟨1, hα1_pos⟩
  have hC_bin_pos : 0 < leadingExpC alpha2Exact rLim2Bin :=
    leadingExpC_pos rLim2Bin_range ⟨1, hα1_pos⟩
  have hc1_add_1 : noisyLogLogCoeff alpha2Exact rLim2Add 1 =
      (2 / 3 : ℝ) * leadingExpC alpha2Exact rLim2Add := by
    rw [noisyLogLogCoeff_eq_of_maximizerSet_singleton rLim2Add_range hJ_add hα1_pos 1, hα1]
    norm_num
  have hc1_add_5 : noisyLogLogCoeff alpha2Exact rLim2Add 5 =
      (10 / 3 : ℝ) * leadingExpC alpha2Exact rLim2Add := by
    rw [noisyLogLogCoeff_eq_of_maximizerSet_singleton rLim2Add_range hJ_add hα1_pos 5, hα1]
    norm_num
  have hc1_bin_1 : noisyLogLogCoeff alpha2Exact rLim2Bin 1 =
      (2 / 3 : ℝ) * leadingExpC alpha2Exact rLim2Bin := by
    rw [noisyLogLogCoeff_eq_of_maximizerSet_singleton rLim2Bin_range hJ_bin hα1_pos 1, hα1]
    norm_num
  have hiff_two : ∀ {rL : Fin 2 → ℝ}, (∀ p, 0 < rL p ∧ rL p < 1) →
      maximizerSet alpha2Exact rL = {1} →
      ∀ L : ℕ, leadingExpC alpha2Exact rL < noisyLogLogCoeff alpha2Exact rL L ↔ 2 ≤ L := by
    intro rL hrL hJ L
    rw [leadingExpC_lt_noisyLogLogCoeff_iff_of_maximizerSet_singleton hrL hJ hα1_pos L, hα1]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : 3 < 2 * L := by exact_mod_cast h
      omega
    · have h' : (4 : ℝ) ≤ (2 * L : ℝ) := by exact_mod_cast (show 4 ≤ 2 * L by omega)
      linarith
  exact ⟨hc1_add_1, by linarith, hiff_two rLim2Add_range hJ_add, hc1_add_5, by linarith,
    hc1_bin_1, by linarith, hiff_two rLim2Bin_range hJ_bin⟩

end Papers.arxiv_2101_06130
