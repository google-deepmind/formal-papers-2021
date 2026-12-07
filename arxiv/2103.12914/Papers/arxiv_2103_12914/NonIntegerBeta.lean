module

/-
Source paper attribution (adapted work):
- Author: Kan Jiang
- Title: "On some fractal sets only containing irrationals"
- Source: arXiv:2103.12914 (v6), https://arxiv.org/abs/2103.12914
- Copyright: Copyright © 2021 Kan Jiang. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind; see Section 5
  (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- Adaptation notice: This file is an AI-generated Lean 4 formalization adapted and modified
  from the mathematical content of arXiv:2103.12914v6.
- Non-endorsement: No endorsement by the original author is implied.
-/

public import PaperLib.Dynamics.IntervalMap.BetaUnivoque
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import PaperLib.NumberTheory.Equidistribution.NormalNumber
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Non-Integer $\beta$-Transformations, Univoque Orbits, and Irrational Rescalings

This module formalizes the dynamical and Diophantine properties of nowhere dense invariant sets and
univoque sets under non-integer Rényi–Parry $\beta$-transformations $G(x) = \mathrm{fract}(\beta x)$
from `arXiv:2103.12914v6`.

For $1 < \beta < 2$, we establish forward invariance of
$U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ under `Dynamics.betaMap` across $(1, 2)$ and prove
that every point of $U_\beta \cap (0, 1]$ eventually enters and remains in
$[(2 - \beta) / (\beta - 1), 1]$ across the full interval $1 < \beta < 2$ (directly for
$(1 + \sqrt{5}) / 2 < \beta < 2$ and via $U_\beta \cap (0, 1] = \emptyset$ for
$1 < \beta \le (1 + \sqrt{5}) / 2$).

We then address both sides of the multiplicative scaling statement (`` in
`arXiv:2103.12914v6`):
1. Using the invariant period-$2$ univoque set $\{1 / (\beta^2 - 1), \beta / (\beta^2 - 1)\}$ and a
   nested-interval construction on $\beta = \sqrt{u} \in (\beta_*, 2)$, we construct compiling
   counterexamples refuting the universal pointwise quantifiers over orbit-dense multipliers $t$ for
   $t A \subseteq \mathbb{Q}^c$, $(1 / t) A \subseteq \mathbb{Q}^c$, and
   $t^{-1} A \subseteq \mathbb{Q}^c$, lift the first two to the uncountable truncated univoque set
   $A = U_\beta \cap [(2 - \beta) / (\beta - 1), 1)$, and derive direct universal-negation disproofs
   for Clauses 1 and 2 of Theorem 1.9.
2. We prove almost-everywhere orbit density of $\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ in $[0, 1)$
   for all $\beta > 1$, prove the sharp Lebesgue almost-everywhere irrationality theorems on
   $(0, 1)$ and $(1, \infty)$ for nowhere dense `Dynamics.betaMap`-invariant sets
   $A \subseteq [0, 1)$, and establish the uncountable univoque scaling conclusion for
   $A = U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ whenever $\beta_* < \beta < 2$.

## Main declarations

- `Papers.arxiv_2103_12914.mapsTo_betaMap_univoqueSet_inter_Icc_of_lt_two`,
  `Papers.arxiv_2103_12914.eventually_iterate_betaMap_mem_Icc_of_mem_univoqueSet_inter_Ioc`,
  `eventually_iterate_betaMap_mem_Icc_of_mem_univoqueSet_inter_Ioc_of_lt_two`:
  forward invariance of
  $U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ for $1 < \beta < 2$ and eventual trapping of
  iterates on $U_\beta \cap (0, 1]$ for $(1 + \sqrt{5}) / 2 < \beta < 2$ and across all
  $1 < \beta < 2$.
- `Papers.arxiv_2103_12914.periodTwoUnivoquePair`,
  `Papers.arxiv_2103_12914.periodTwoUnivoquePair_subset_univoqueSet_inter_Ico`,
  `Papers.arxiv_2103_12914.mapsTo_betaMap_periodTwoUnivoquePair`,
  `Papers.arxiv_2103_12914.isNowhereDense_periodTwoUnivoquePair`,
  `Papers.arxiv_2103_12914.komornikLoretiConst_lt_nineteen_tenths`: the period-$2$ univoque pair
  $\{1 / (\beta^2 - 1), \beta / (\beta^2 - 1)\}$ and the numerical bound $\beta_* < 19 / 10$.
- `Papers.arxiv_2103_12914.exists_counterexample_beta_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_counterexample_beta_inv_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_counterexample_beta_div_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_uncountable_counterexample_beta_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_uncountable_counterexample_beta_inv_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.not_forall_beta_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.not_forall_beta_inv_mul_subset_irrational`: counterexamples (including
  uncountable univoque-set counterexamples) and direct universal-negation disproofs for the
  universal pointwise quantifiers over orbit-dense multipliers $t$.
- `Papers.arxiv_2103_12914.ae_restrict_Ioo_denseRange_fract_pow_mul`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioo_beta_mul_div_subset_irrational`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioi_beta_inv_mul_subset_irrational`: almost-everywhere
  density of
  $\{\mathrm{fract}(\beta^k t)\}_{k \ge 0}$ and simultaneous irrationality of $t A$, $A / t$, and
  $A \pm t$ for nowhere dense `Dynamics.betaMap`-invariant sets $A \subseteq [0, 1)$.
- `Papers.arxiv_2103_12914.ae_restrict_Ioo_univoqueSet_inter_Icc_mul_div_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_univoqueSet_inter_Icc_mul_and_div_subset_irrational`:
  uncountable irrational
  rescalings $t A$ and $(1 / t) A$ of $A = U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ for
  $\beta_* < \beta < 2$.

## Source correspondence

- `arXiv:2103.12914v6`, Section 2, proof of Theorem 1.9 (``, lines 338–342):
  `Papers.arxiv_2103_12914.mapsTo_betaMap_univoqueSet_inter_Icc_of_lt_two`,
  `Papers.arxiv_2103_12914.eventually_iterate_betaMap_mem_Icc_of_mem_univoqueSet_inter_Ioc`,
  `eventually_iterate_betaMap_mem_Icc_of_mem_univoqueSet_inter_Ioc_of_lt_two`.
- `arXiv:2103.12914v6`, Section 1, Theorem 1.9 Clauses 1–2 (``, lines
  176–185): `Papers.arxiv_2103_12914.exists_counterexample_beta_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_counterexample_beta_inv_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_uncountable_counterexample_beta_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_uncountable_counterexample_beta_inv_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.not_forall_beta_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.not_forall_beta_inv_mul_subset_irrational`.
- `arXiv:2103.12914v6`, Section 1, Theorem 1.9 (``, lines 176–189) and
  Section 2 (lines 312–343): `Papers.arxiv_2103_12914.ae_restrict_Ioo_denseRange_fract_pow_mul`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioo_beta_mul_div_subset_irrational`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioi_beta_inv_mul_subset_irrational`,
  `Papers.arxiv_2103_12914.ae_restrict_Ioo_univoqueSet_inter_Icc_mul_div_subset_irrational`,
  `Papers.arxiv_2103_12914.exists_univoqueSet_inter_Icc_mul_and_div_subset_irrational`.

## Formalization Notes

In `arXiv:2103.12914v6`, Theorem 1.9 (``, lines 180–185) states that *every*
$t \in (0, 1)$ whose $\beta$-orbit $\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ is dense in $[0, 1)$
satisfies $t A \subseteq \mathbb{Q}^c$ (and similarly $(1 / t) A \subseteq \mathbb{Q}^c$ for every
$t \in (1, \infty)$ with $\{\mathrm{fract}(\beta^k (1 / t)) : k \ge 0\}$ dense), while the proof
(lines 324–331) argues for $t^{-1} A \subseteq \mathbb{Q}^c$ by treating the prefix sum
$\sum_{i=1}^k \beta^{k-i} x_i$ as a positive integer despite $1 < \beta < 2$ being non-integral.
The theorems `Papers.arxiv_2103_12914.exists_counterexample_beta_mul_subset_irrational`,
`Papers.arxiv_2103_12914.exists_counterexample_beta_inv_mul_subset_irrational`, and
`Papers.arxiv_2103_12914.exists_counterexample_beta_div_subset_irrational` provide explicit
counterexamples to all three universal pointwise claims on
$A \subseteq U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ with $\beta \in (\beta_*, 2)$, while
`Papers.arxiv_2103_12914.exists_uncountable_counterexample_beta_mul_subset_irrational` and
`Papers.arxiv_2103_12914.exists_uncountable_counterexample_beta_inv_mul_subset_irrational`
strengthen Clauses 1 and 2 to the uncountable truncated univoque set
$A = U_\beta \cap [(2 - \beta) / (\beta - 1), 1)$ and yield the direct universal-negation disproofs
`Papers.arxiv_2103_12914.not_forall_beta_mul_subset_irrational` and
`Papers.arxiv_2103_12914.not_forall_beta_inv_mul_subset_irrational`. Replacing the universal
quantifier over orbit-dense $t$ by full Lebesgue measure on $(0, 1)$ and $(1, \infty)$ yields the
sharp repaired theorems `Papers.arxiv_2103_12914.ae_restrict_Ioo_beta_mul_div_subset_irrational`
and `Papers.arxiv_2103_12914.ae_restrict_Ioi_beta_inv_mul_subset_irrational`, and confirms the
existential univoque application in Clause 3
(`Papers.arxiv_2103_12914.exists_univoqueSet_inter_Icc_mul_and_div_subset_irrational`).
-/

public section

namespace Papers.arxiv_2103_12914

open Dynamics

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Univoque set forward invariance and eventual trapping -/

section UnivoqueDynamics

private lemma mul_sub_one_le_one_of_le_goldenRatio {β : ℝ} (hβ₁ : 1 < β)
    (hle : β ≤ (1 + Real.sqrt 5) / 2) : β * (β - 1) ≤ 1 := by
  have hsq : (2 * β - 1) ^ 2 ≤ (Real.sqrt 5) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma one_lt_mul_sub_one_of_goldenRatio_lt' {β : ℝ}
    (hβ : (1 + Real.sqrt 5) / 2 < β) : 1 < β * (β - 1) := by
  have hsq : (Real.sqrt 5) ^ 2 < (2 * β - 1) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- For every $1 < \beta < 2$, the set $U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ is forward
invariant under `betaMap β`. -/
theorem mapsTo_betaMap_univoqueSet_inter_Icc_of_lt_two {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2) :
    MapsTo (betaMap β) (univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1)
      (univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1) := by
  rcases lt_or_ge ((1 + Real.sqrt 5) / 2) β with hgt | hle
  · exact mapsTo_betaMap_univoqueSet_inter_Icc hgt hβ₂
  · rintro x ⟨hxU, hx_lo, hx_hi⟩
    exfalso
    have hβ0 : 0 < β := zero_lt_one.trans hβ₁
    have hβm1 : 0 < β - 1 := sub_pos.mpr hβ₁
    have hquad : β * (β - 1) ≤ 1 := mul_sub_one_le_one_of_le_goldenRatio hβ₁ hle
    have hsw_lo : 1 / β ≤ x :=
      le_trans (by rw [div_le_div_iff₀ hβ0 hβm1]; nlinarith) hx_lo
    have hsw_hi : x ≤ 1 / (β * (β - 1)) :=
      hx_hi.trans ((one_le_div (mul_pos hβ0 hβm1)).mpr hquad)
    exact notMem_univoqueSet_of_mem_Icc_switch hβ₁ hβ₂.le ⟨hsw_lo, hsw_hi⟩ hxU

/-- For $(1 + \sqrt{5}) / 2 < \beta < 2$ and every $x \in U_\beta \cap (0, 1]$, all sufficiently
large iterates `(betaMap β)^[i] x` lie in $[(2 - \beta) / (\beta - 1), 1]$. -/
theorem eventually_iterate_betaMap_mem_Icc_of_mem_univoqueSet_inter_Ioc {β : ℝ}
    (hβ₁ : (1 + Real.sqrt 5) / 2 < β) (hβ₂ : β < 2) {x : ℝ}
    (hx : x ∈ univoqueSet β ∩ Ioc 0 1) :
    ∃ k : ℕ, ∀ i ≥ k, (betaMap β)^[i] x ∈ Icc ((2 - β) / (β - 1)) 1 := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1lt : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  have hβm1 : 0 < β - 1 := sub_pos.mpr h1lt
  have hquad : 1 < β * (β - 1) := one_lt_mul_sub_one_of_goldenRatio_lt' hβ₁
  have hlo_lt_inv : (2 - β) / (β - 1) < 1 / β := by rw [div_lt_div_iff₀ hβm1 hβ0]; nlinarith
  have hit_enter : ∃ k : ℕ, (betaMap β)^[k] x ∈ univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1 := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ k : ℕ, (betaMap β)^[k] x = β ^ k * x ∧
        β ^ k * x ∈ univoqueSet β ∧ β ^ k * x < (2 - β) / (β - 1) := fun k ↦ by
      induction k with
      | zero =>
        exact ⟨by simp, by simpa using hx.1,
          by simpa using lt_of_not_ge fun hge ↦ hno 0 ⟨hx.1, hge, hx.2.2⟩⟩
      | succ k ih =>
        obtain ⟨heq, hu, hlt⟩ := ih
        have hlt_inv : β ^ k * x < 1 / β := hlt.trans hlo_lt_inv
        have hbx_pos : 0 < β * (β ^ k * x) := mul_pos hβ0 (mul_pos (pow_pos hβ0 k) hx.2.1)
        have hbx_lt : β * (β ^ k * x) < 1 := (lt_div_iff₀' hβ0).mp hlt_inv
        have hiter : (betaMap β)^[k + 1] x = β ^ (k + 1) * x := by
          rw [Function.iterate_succ_apply', heq, betaMap_apply,
            Int.fract_eq_self.mpr ⟨hbx_pos.le, hbx_lt⟩, pow_succ', mul_assoc]
        have hu_next : β ^ (k + 1) * x ∈ univoqueSet β := by
          rw [pow_succ', mul_assoc]; exact betaEval_mul_mem_univoqueSet h1lt hlt_inv hu
        refine ⟨hiter, hu_next, lt_of_not_ge fun hge ↦ ?_⟩
        have hle1 : β ^ (k + 1) * x ≤ 1 := by rw [pow_succ', mul_assoc]; exact hbx_lt.le
        exact hno (k + 1) (hiter ▸ ⟨hu_next, hge, hle1⟩)
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt h1lt)
      (((2 - β) / (β - 1)) / x)).exists
    exact (hgrow k).2.2.not_ge ((div_le_iff₀ hx.2.1).mp hk)
  obtain ⟨k, hk⟩ := hit_enter
  refine ⟨k, fun i hi ↦ ?_⟩
  have hmaps := (mapsTo_betaMap_univoqueSet_inter_Icc hβ₁ hβ₂).iterate (i - k) hk
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi] at hmaps
  exact hmaps.2

/-- For every $1 < \beta < 2$ and every $x \in U_\beta \cap (0, 1]$, all sufficiently large
iterates `(betaMap β)^[i] x` lie in $[(2 - \beta) / (\beta - 1), 1]$. -/
theorem eventually_iterate_betaMap_mem_Icc_of_mem_univoqueSet_inter_Ioc_of_lt_two {β : ℝ}
    (hβ₁ : 1 < β) (hβ₂ : β < 2) {x : ℝ} (hx : x ∈ univoqueSet β ∩ Ioc 0 1) :
    ∃ k : ℕ, ∀ i ≥ k, (betaMap β)^[i] x ∈ Icc ((2 - β) / (β - 1)) 1 := by
  rcases lt_or_ge ((1 + Real.sqrt 5) / 2) β with hgt | hle
  · exact eventually_iterate_betaMap_mem_Icc_of_mem_univoqueSet_inter_Ioc hgt hβ₂ hx
  · classical
    exfalso
    have hβ0 : 0 < β := zero_lt_one.trans hβ₁
    have hβm1 : 0 < β - 1 := sub_pos.mpr hβ₁
    have hquad : β * (β - 1) ≤ 1 := mul_sub_one_le_one_of_le_goldenRatio hβ₁ hle
    have hex : ∃ k : ℕ, 1 / β ≤ β ^ k * x := by
      obtain ⟨k, hk⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ₁)
        ((1 / β) / x)).exists
      exact ⟨k, (div_le_iff₀ hx.2.1).mp hk⟩
    let k : ℕ := Nat.find hex
    have hk_ge : 1 / β ≤ β ^ k * x := Nat.find_spec hex
    have hk_lt : ∀ j < k, β ^ j * x < 1 / β := fun j hj ↦ not_le.mp (Nat.find_min hex hj)
    have hmem : ∀ j ≤ k, β ^ j * x ∈ univoqueSet β := fun j hj ↦ by
      induction j with
      | zero => simpa using hx.1
      | succ j ih =>
        have hj_lt : j < k := hj
        rw [pow_succ', mul_assoc]
        exact betaEval_mul_mem_univoqueSet hβ₁ (hk_lt j hj_lt) (ih hj_lt.le)
    have hk_le_one : β ^ k * x ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simpa [hk0] using hx.2.2
      · have hprev : β ^ (k - 1) * x < 1 / β := hk_lt (k - 1) (by omega)
        have hmul : β * (β ^ (k - 1) * x) < 1 := (lt_div_iff₀' hβ0).mp hprev
        have heq : β ^ k * x = β * (β ^ (k - 1) * x) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ', mul_assoc]
        linarith
    have hone_le : 1 ≤ 1 / (β * (β - 1)) := (one_le_div (mul_pos hβ0 hβm1)).mpr hquad
    exact notMem_univoqueSet_of_mem_Icc_switch hβ₁ hβ₂.le
      ⟨hk_ge, hk_le_one.trans hone_le⟩ (hmem k le_rfl)

end UnivoqueDynamics

/-! ### Period-2 univoque orbit and Komornik–Loreti numerical bound -/

section PeriodTwoAndKomornikLoretiBound

/-- The two-point period-$2$ orbit $\{1 / (\beta^2 - 1), \beta / (\beta^2 - 1)\}$ of `betaMap β`
associated with the alternating binary sequences $(0, 1, 0, 1, \dots)$ and
$(1, 0, 1, 0, \dots)$. -/
noncomputable def periodTwoUnivoquePair (β : ℝ) : Set ℝ :=
  {1 / (β ^ 2 - 1), β / (β ^ 2 - 1)}

theorem periodTwoUnivoquePair_def (β : ℝ) :
    periodTwoUnivoquePair β = {1 / (β ^ 2 - 1), β / (β ^ 2 - 1)} := by rfl

@[simp, grind =]
theorem mem_periodTwoUnivoquePair_iff {β x : ℝ} :
    x ∈ periodTwoUnivoquePair β ↔ x = 1 / (β ^ 2 - 1) ∨ x = β / (β ^ 2 - 1) := by
  simp [periodTwoUnivoquePair_def]

private def altDigitsOneZero (n : ℕ) : Fin 2 := if n % 2 = 0 then 1 else 0
private def altDigitsZeroOne (n : ℕ) : Fin 2 := if n % 2 = 0 then 0 else 1

private lemma betaEval_altDigits {β : ℝ} (hβ : 1 < β) :
    betaEval β altDigitsOneZero = β / (β ^ 2 - 1) ∧
      betaEval β altDigitsZeroOne = 1 / (β ^ 2 - 1) := by
  have hsh0 := betaEval_shift hβ altDigitsOneZero
  have hsh1 := betaEval_shift hβ altDigitsZeroOne
  have hf0 : (fun i ↦ altDigitsOneZero (i + 1)) = altDigitsZeroOne := by
    have hm : ∀ i : ℕ, (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := fun i ↦ by omega
    ext i; by_cases h : i % 2 = 0 <;> simp [altDigitsOneZero, altDigitsZeroOne, hm, h]
  have hf1 : (fun i ↦ altDigitsZeroOne (i + 1)) = altDigitsOneZero := by
    have hm : ∀ i : ℕ, (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := fun i ↦ by omega
    ext i; by_cases h : i % 2 = 0 <;> simp [altDigitsOneZero, altDigitsZeroOne, hm, h]
  have hc0 : (altDigitsOneZero 0 : ℝ) = 1 := by simp [altDigitsOneZero]
  have hc1 : (altDigitsZeroOne 0 : ℝ) = 0 := by simp [altDigitsZeroOne]
  rw [hf0, hc0] at hsh0
  rw [hf1, hc1, sub_zero] at hsh1
  have hsq_pos : 0 < β ^ 2 - 1 := by nlinarith
  have h1_eq : betaEval β altDigitsZeroOne = 1 / (β ^ 2 - 1) :=
    eq_div_of_mul_eq hsq_pos.ne' (by nlinarith)
  exact ⟨by rw [hsh1, h1_eq, mul_one_div], h1_eq⟩

/-- For $(1 + \sqrt{5}) / 2 < \beta$, both points of `periodTwoUnivoquePair β` belong to
`univoqueSet β ∩ [(2 - β) / (β - 1), 1)`. -/
theorem periodTwoUnivoquePair_subset_univoqueSet_inter_Ico {β : ℝ}
    (hβ : (1 + Real.sqrt 5) / 2 < β) :
    periodTwoUnivoquePair β ⊆ univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1 := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1lt : 1 < β := by linarith
  have hβm1 : 0 < β - 1 := sub_pos.mpr h1lt
  have hquad : 1 < β * (β - 1) := one_lt_mul_sub_one_of_goldenRatio_lt' hβ
  have hsq_pos : 0 < β ^ 2 - 1 := by nlinarith
  obtain ⟨heval0, heval1⟩ := betaEval_altDigits h1lt
  have hhi0 : β / (β ^ 2 - 1) < 1 := (div_lt_one hsq_pos).mpr (by nlinarith)
  have hhi1 : 1 / (β ^ 2 - 1) < 1 := (div_lt_div_of_pos_right h1lt hsq_pos).trans hhi0
  have hlo1 : (2 - β) / (β - 1) ≤ 1 / (β ^ 2 - 1) := by
    rw [div_le_div_iff₀ hβm1 hsq_pos]; nlinarith
  have hlo0 : (2 - β) / (β - 1) ≤ β / (β ^ 2 - 1) :=
    hlo1.trans (div_le_div_of_nonneg_right h1lt.le hsq_pos.le)
  have huniv0 : β / (β ^ 2 - 1) ∈ univoqueSet β := by
    rw [← heval0]
    refine betaEval_mem_univoqueSet_of_tail_lt_one h1lt altDigitsOneZero (fun n hn ↦ ?_)
      (fun n hn ↦ ?_)
    · have hodd : n % 2 ≠ 0 := fun hev ↦ by simp [altDigitsOneZero, hev] at hn
      have hm : ∀ j : ℕ, (n + 1 + j) % 2 = 0 ↔ j % 2 = 0 := fun j ↦ by omega
      have htl : (fun j ↦ altDigitsOneZero (n + 1 + j)) = altDigitsOneZero := by
        ext j; by_cases hj : j % 2 = 0 <;> simp [altDigitsOneZero, hm, hj]
      rw [htl, heval0]; exact hhi0
    · have hev : n % 2 = 0 := by by_contra hodd; simp [altDigitsOneZero, hodd] at hn
      have hm : ∀ j : ℕ, (n + 1 + j) % 2 = 0 ↔ ¬ j % 2 = 0 := fun j ↦ by omega
      have htl : (fun j ↦ flipDigit (altDigitsOneZero (n + 1 + j))) = altDigitsOneZero := by
        ext j; by_cases hj : j % 2 = 0 <;> simp [altDigitsOneZero, hm, hj]
      rw [htl, heval0]; exact hhi0
  have huniv1 : 1 / (β ^ 2 - 1) ∈ univoqueSet β := by
    rw [← heval1]
    refine betaEval_mem_univoqueSet_of_tail_lt_one h1lt altDigitsZeroOne (fun n hn ↦ ?_)
      (fun n hn ↦ ?_)
    · have hev : n % 2 = 0 := by by_contra hodd; simp [altDigitsZeroOne, hodd] at hn
      have hm : ∀ j : ℕ, (n + 1 + j) % 2 = 0 ↔ ¬ j % 2 = 0 := fun j ↦ by omega
      have htl : (fun j ↦ altDigitsZeroOne (n + 1 + j)) = altDigitsOneZero := by
        ext j; by_cases hj : j % 2 = 0 <;> simp [altDigitsZeroOne, altDigitsOneZero, hm, hj]
      rw [htl, heval0]; exact hhi0
    · have hodd : n % 2 ≠ 0 := fun hev ↦ by simp [altDigitsZeroOne, hev] at hn
      have hm : ∀ j : ℕ, (n + 1 + j) % 2 = 0 ↔ j % 2 = 0 := fun j ↦ by omega
      have htl : (fun j ↦ flipDigit (altDigitsZeroOne (n + 1 + j))) = altDigitsOneZero := by
        ext j; by_cases hj : j % 2 = 0 <;> simp [altDigitsZeroOne, altDigitsOneZero, hm, hj]
      rw [htl, heval0]; exact hhi0
  intro x hx
  rcases mem_periodTwoUnivoquePair_iff.mp hx with rfl | rfl
  · exact ⟨huniv1, hlo1, hhi1⟩
  · exact ⟨huniv0, hlo0, hhi0⟩

/-- For $(1 + \sqrt{5}) / 2 < \beta$, `periodTwoUnivoquePair β` is forward invariant under
`betaMap β`. -/
theorem mapsTo_betaMap_periodTwoUnivoquePair {β : ℝ} (hβ : (1 + Real.sqrt 5) / 2 < β) :
    MapsTo (betaMap β) (periodTwoUnivoquePair β) (periodTwoUnivoquePair β) := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1lt : 1 < β := by linarith
  have hquad : 1 < β * (β - 1) := one_lt_mul_sub_one_of_goldenRatio_lt' hβ
  have hsq_pos : 0 < β ^ 2 - 1 := by nlinarith
  have h0_lt : β / (β ^ 2 - 1) < 1 := (div_lt_one hsq_pos).mpr (by nlinarith)
  have h1_lt : 1 / (β ^ 2 - 1) < 1 := (div_lt_div_of_pos_right h1lt hsq_pos).trans h0_lt
  intro x hx
  rcases mem_periodTwoUnivoquePair_iff.mp hx with rfl | rfl
  · rw [mem_periodTwoUnivoquePair_iff, betaMap_apply, mul_one_div]
    exact .inr (Int.fract_eq_self.mpr ⟨by positivity, h0_lt⟩)
  · rw [mem_periodTwoUnivoquePair_iff, betaMap_apply]
    refine .inl (Int.fract_eq_iff.mpr ⟨by positivity, h1_lt, ⟨1, ?_⟩⟩)
    push_cast; field_simp [hsq_pos.ne']

/-- For every $\beta \in \mathbb{R}$, the two-point set `periodTwoUnivoquePair β` is nowhere dense
in $\mathbb{R}$. -/
theorem isNowhereDense_periodTwoUnivoquePair (β : ℝ) :
    IsNowhereDense (periodTwoUnivoquePair β) := by
  have hfin : (periodTwoUnivoquePair β).Finite := by
    rw [periodTwoUnivoquePair_def]; exact (finite_singleton _).insert _
  rw [IsNowhereDense, hfin.isClosed.closure_eq, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : ∀ δ : ℝ, 0 ≤ δ → δ < ε →
      x + δ = 1 / (β ^ 2 - 1) ∨ x + δ = β / (β ^ 2 - 1) := fun δ hδ0 hδε ↦ by
    refine mem_periodTwoUnivoquePair_iff.mp (interior_subset (hball ?_))
    rw [Metric.mem_ball, Real.dist_eq, show x + δ - x = δ by ring, abs_of_nonneg hδ0]
    exact hδε
  have h0 := hmem 0 le_rfl hε
  have h1 := hmem (ε / 3) (by linarith) (by linarith)
  have h2 := hmem (2 * ε / 3) (by linarith) (by linarith)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- The Komornik–Loreti constant $\beta_*$ is strictly less than $19 / 10$. -/
theorem komornikLoretiConst_lt_nineteen_tenths : komornikLoretiConst < 19 / 10 := by
  have h19 : (1 : ℝ) < 19 / 10 := by norm_num
  rw [komornikLoretiConst_lt_iff h19]
  have hdecomp := betaEval_eq_sum_add_tail h19 thueMorseShiftDigits 3
  have hs0 : (thueMorseShiftDigits 0 : ℝ) = 1 := by
    rw [thueMorseShiftDigits_apply, thueMorseDigit_one]; simp
  have hs1 : (thueMorseShiftDigits 1 : ℝ) = 1 := by
    rw [thueMorseShiftDigits_apply, show (1 + 1 : ℕ) = 2 ^ 1 from rfl, thueMorseDigit_two_pow]; simp
  have hs2 : (thueMorseShiftDigits 2 : ℝ) = 0 := by
    rw [thueMorseShiftDigits_apply, show (2 + 1 : ℕ) = 2 * 1 + 1 from rfl,
      thueMorseDigit_two_mul_add_one, thueMorseDigit_one, flipDigit_one]; simp
  have htail_div : betaEval (19 / 10) (fun i ↦ thueMorseShiftDigits (3 + i)) /
      ((19 : ℝ) / 10) ^ 3 ≤ (1 / ((19 : ℝ) / 10 - 1)) / ((19 : ℝ) / 10) ^ 3 :=
    div_le_div_of_nonneg_right ((betaEval_mem_Icc h19 _).2) (by positivity)
  rw [hdecomp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1, hs2]
  linarith

private lemma sqrt_mem_Ioo_komornikLoretiConst_two {u : ℝ}
    (hu : u ∈ Icc (361 / 100 : ℝ) (380 / 100)) :
    Real.sqrt u ∈ Ioo komornikLoretiConst 2 := by
  have hlo : (19 / 10 : ℝ) ≤ Real.sqrt u := by
    rw [show (19 / 10 : ℝ) = Real.sqrt ((19 / 10 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [hu.1])
  exact ⟨komornikLoretiConst_lt_nineteen_tenths.trans_le hlo,
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hu.2])⟩

end PeriodTwoAndKomornikLoretiBound

/-! ### Nested-interval counterexamples to the universal pointwise quantifiers -/

section Counterexamples

private lemma exists_nat_grid_Ioo_subset {v w : ℝ} (hv : 0 ≤ v) (hvw : v < w) (hw : w ≤ 1) :
    ∃ p q : ℕ, 0 < ((p + 1 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) ∧
      ((p + 1 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) < ((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) ∧
      ((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) < 1 ∧
      Ioo (((p + 1 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ))
        (((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ)) ⊆ Ioo v w := by
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / (w - v))
  let M : ℕ := q + 3
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hgap : 2 < (w - v) * (M : ℝ) := by
    have hq_lt : 2 / (w - v) < (M : ℝ) := hq.trans (by dsimp [M]; push_cast; linarith)
    linarith [(div_lt_iff₀ (sub_pos.mpr hvw)).mp hq_lt]
  let p : ℕ := ⌊v * (M : ℝ)⌋₊
  have hp_lo : v < ((p + 1 : ℕ) : ℝ) / (M : ℝ) := by
    rw [lt_div_iff₀ hM_pos]; simpa [p] using Nat.lt_floor_add_one (v * (M : ℝ))
  have hp_hi : ((p + 2 : ℕ) : ℝ) / (M : ℝ) < w := by
    rw [div_lt_iff₀ hM_pos]
    have hfl : (p : ℝ) ≤ v * (M : ℝ) := Nat.floor_le (mul_nonneg hv hM_pos.le)
    push_cast; linarith
  have hmid : ((p + 1 : ℕ) : ℝ) / (M : ℝ) < ((p + 2 : ℕ) : ℝ) / (M : ℝ) :=
    div_lt_div_of_pos_right (by push_cast; linarith) hM_pos
  exact ⟨p, q, by positivity, hmid, hp_hi.trans_le hw,
    fun x hx ↦ ⟨hp_lo.trans hx.1, hx.2.trans hp_hi⟩⟩

private lemma denseRange_fract_Ico_of_forall_Ioo {s : ℕ → ℝ}
    (hIoo : ∀ v w : ℝ, 0 ≤ v → v < w → w ≤ 1 → ∃ k : ℕ, Int.fract (s k) ∈ Ioo v w) :
    DenseRange (fun k : ℕ ↦
      (⟨Int.fract (s k), Int.fract_nonneg _, Int.fract_lt_one _⟩ : Ico (0 : ℝ) 1)) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨k, hk⟩ := hIoo (x : ℝ) (min ((x : ℝ) + ε / 2) 1) x.2.1
    (lt_min (by linarith) x.2.2) (min_le_right _ _)
  refine ⟨k, ?_⟩
  change |(x : ℝ) - Int.fract (s k)| < ε
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hk.1)]
  linarith [hk.2, min_le_left ((x : ℝ) + ε / 2) 1]

private lemma exists_subinterval_fract_mem_Ioo {a₀ b₀ : ℝ} {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ j ≥ 4, ContinuousOn (g j) (Icc a₀ b₀))
    (hg_exp : ∀ j ≥ 4, ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc a₀ b₀, x ≤ y →
      (3 : ℝ) ^ (j - 4) * (y - x) ≤ g j y - g j x)
    {a b v w : ℝ} (ha : a₀ ≤ a) (hab : a < b) (hb : b ≤ b₀)
    (hv : 0 ≤ v) (hvw : v < w) (hw : w ≤ 1) :
    ∃ a' b' : ℝ, ∃ j : ℕ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      ∀ u ∈ Icc a' b', Int.fract (g j u) ∈ Ioo v w := by
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 3)) (2 / (b - a))).exists
  let j : ℕ := m + 4
  have hj : 4 ≤ j := by omega
  have hspan : 2 ≤ g j b - g j a := by
    have h1 : 2 ≤ (3 : ℝ) ^ (j - 4) * (b - a) := by
      simpa [j] using (div_le_iff₀ (sub_pos.mpr hab)).mp hm
    exact h1.trans (hg_exp j hj a ⟨ha, hab.le.trans hb⟩ b ⟨ha.trans hab.le, hb⟩ hab.le)
  let k : ℤ := ⌊g j a⌋ + 1
  have hk_gt : g j a < (k : ℝ) := by dsimp [k]; push_cast; exact Int.lt_floor_add_one (g j a)
  have hk_le : (k : ℝ) + 1 ≤ g j b := by
    have hfl : (⌊g j a⌋ : ℝ) ≤ g j a := Int.floor_le (g j a)
    dsimp [k]; push_cast; linarith
  let y₁ : ℝ := (k : ℝ) + (2 * v + w) / 3
  let y₂ : ℝ := (k : ℝ) + (v + 2 * w) / 3
  have hy₁_ge : g j a ≤ y₁ := by dsimp [y₁]; linarith
  have hy₂_le : y₂ ≤ g j b := by dsimp [y₂]; linarith
  have hy₁_lt_y₂ : y₁ < y₂ := by dsimp [y₁, y₂]; linarith
  obtain ⟨a', ha'_mem, ha'_eq⟩ := intermediate_value_Icc hab.le
    ((hg_cont j hj).mono (Icc_subset_Icc ha hb)) ⟨hy₁_ge, hy₁_lt_y₂.le.trans hy₂_le⟩
  have ha'_lt_b : a' < b := lt_of_le_of_ne ha'_mem.2 fun heq ↦ by rw [heq] at ha'_eq; linarith
  obtain ⟨b', hb'_mem, hb'_eq⟩ := intermediate_value_Icc ha'_lt_b.le
    ((hg_cont j hj).mono (Icc_subset_Icc (ha.trans ha'_mem.1) hb))
    ⟨ha'_eq.symm ▸ hy₁_lt_y₂.le, hy₂_le⟩
  have ha'_lt_b' : a' < b' := lt_of_le_of_ne hb'_mem.1 fun heq ↦ by
    rw [heq, hb'_eq] at ha'_eq; linarith
  refine ⟨a', b', j, ha'_mem.1, ha'_lt_b', hb'_mem.2, fun u hu ↦ ?_⟩
  have ha'I : a' ∈ Icc a₀ b₀ := ⟨ha.trans ha'_mem.1, ha'_lt_b.le.trans hb⟩
  have hb'I : b' ∈ Icc a₀ b₀ := ⟨ha'I.1.trans hb'_mem.1, hb'_mem.2.trans hb⟩
  have huI : u ∈ Icc a₀ b₀ := ⟨ha'I.1.trans hu.1, hu.2.trans hb'I.2⟩
  have hgu_lo : y₁ ≤ g j u := by
    have h := hg_exp j hj a' ha'I u huI hu.1
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (j - 4)) (sub_nonneg.mpr hu.1)]
  have hgu_hi : g j u ≤ y₂ := by
    have h := hg_exp j hj u huI b' hb'I hu.2
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (j - 4)) (sub_nonneg.mpr hu.2)]
  have hfract : Int.fract (g j u) = g j u - (k : ℝ) :=
    Int.fract_eq_iff.mpr ⟨by dsimp [y₁] at hgu_lo; linarith,
      by dsimp [y₂] at hgu_hi; linarith, ⟨k, by ring⟩⟩
  rw [hfract]
  exact ⟨by dsimp [y₁] at hgu_lo; linarith, by dsimp [y₂] at hgu_hi; linarith⟩

private lemma exists_mem_Icc_forall_Ioo_fract {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) {g : ℕ → ℝ → ℝ}
    (hg_cont : ∀ j ≥ 4, ContinuousOn (g j) (Icc a₀ b₀))
    (hg_exp : ∀ j ≥ 4, ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc a₀ b₀, x ≤ y →
      (3 : ℝ) ^ (j - 4) * (y - x) ≤ g j y - g j x) :
    ∃ u ∈ Icc a₀ b₀, ∀ v w : ℝ, 0 ≤ v → v < w → w ≤ 1 →
      ∃ j : ℕ, Int.fract (g j u) ∈ Ioo v w := by
  classical
  let Iv := {p : ℝ × ℝ // a₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b₀}
  let vOf (n : ℕ) : ℝ := (((Nat.unpair n).1 + 1 : ℕ) : ℝ) / (((Nat.unpair n).2 + 3 : ℕ) : ℝ)
  let wOf (n : ℕ) : ℝ := (((Nat.unpair n).1 + 2 : ℕ) : ℝ) / (((Nat.unpair n).2 + 3 : ℕ) : ℝ)
  have hstep : ∀ (n : ℕ) (iv : Iv),
      ∃ iv' : Iv, iv.1.1 ≤ iv'.1.1 ∧ iv'.1.2 ≤ iv.1.2 ∧
        (wOf n ≤ 1 → ∃ j : ℕ, ∀ u ∈ Icc iv'.1.1 iv'.1.2,
          Int.fract (g j u) ∈ Ioo (vOf n) (wOf n)) := fun n iv ↦ by
    by_cases hw : wOf n ≤ 1
    · have hv : 0 ≤ vOf n := by dsimp [vOf]; positivity
      have hvw : vOf n < wOf n :=
        div_lt_div_of_pos_right (by push_cast; linarith) (by positivity)
      obtain ⟨a', b', j, ha', hab', hb', hmem⟩ :=
        exists_subinterval_fract_mem_Ioo hg_cont hg_exp iv.2.1 iv.2.2.1 iv.2.2.2 hv hvw hw
      exact ⟨⟨(a', b'), iv.2.1.trans ha', hab', hb'.trans iv.2.2.2⟩, ha', hb',
        fun _ ↦ ⟨j, hmem⟩⟩
    · exact ⟨iv, le_rfl, le_rfl, fun h ↦ (hw h).elim⟩
  let seq : ℕ → Iv := fun n ↦ Nat.rec ⟨(a₀, b₀), le_rfl, hab₀, le_rfl⟩
    (fun k iv ↦ Classical.choose (hstep k iv)) n
  have hseq_spec : ∀ n : ℕ, (seq n).1.1 ≤ (seq (n + 1)).1.1 ∧
      (seq (n + 1)).1.2 ≤ (seq n).1.2 ∧
      (wOf n ≤ 1 → ∃ j : ℕ, ∀ u ∈ Icc (seq (n + 1)).1.1 (seq (n + 1)).1.2,
        Int.fract (g j u) ∈ Ioo (vOf n) (wOf n)) :=
    fun n ↦ Classical.choose_spec (hstep n (seq n))
  let uStar : ℝ := ⨆ n : ℕ, (seq n).1.1
  have hu_mem : ∀ m : ℕ, uStar ∈ Icc (seq m).1.1 (seq m).1.2 :=
    iSup_mem_Icc_of_nested (fun n ↦ (seq n).2.2.1.le)
      (fun n ↦ (hseq_spec n).1) (fun n ↦ (hseq_spec n).2.1)
  refine ⟨uStar, hu_mem 0, fun v w hv hvw hw ↦ ?_⟩
  obtain ⟨p, q, _, _, hw_lt, hsub⟩ := exists_nat_grid_Ioo_subset hv hvw hw
  let n : ℕ := Nat.pair p q
  have hv_eq : vOf n = ((p + 1 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) := by
    dsimp [vOf, n]; rw [Nat.unpair_pair]
  have hw_eq : wOf n = ((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) := by
    dsimp [wOf, n]; rw [Nat.unpair_pair]
  obtain ⟨j, hj⟩ := (hseq_spec n).2.2 (hw_eq ▸ hw_lt.le)
  refine ⟨j, hsub ?_⟩
  rw [← hv_eq, ← hw_eq]; exact hj uStar (hu_mem (n + 1))

private lemma natCast_mul_pow_mul_sub_le_pow_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ m * (y - x) ≤ y ^ (m + 1) - x ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := natCast_mul_pow_mul_sub_le_pow_sub hx hxy m
    have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * x ^ m * (y - x) :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx m)) (sub_nonneg.mpr hxy)
    have hmul : x * (((m + 1 : ℕ) : ℝ) * x ^ m * (y - x)) ≤
        y * (y ^ (m + 1) - x ^ (m + 1)) := mul_le_mul hxy ih hnn (hx.trans hxy)
    have hid : y ^ (m + 2) - x ^ (m + 2) =
        y * (y ^ (m + 1) - x ^ (m + 1)) + x ^ (m + 1) * (y - x) := by
      rw [pow_succ', pow_succ']; ring
    have hlhs : ((m + 1 + 1 : ℕ) : ℝ) * x ^ (m + 1) * (y - x) =
        x * (((m + 1 : ℕ) : ℝ) * x ^ m * (y - x)) + x ^ (m + 1) * (y - x) := by
      push_cast; rw [pow_succ']; ring
    linarith

/-- Counterexample to the universal quantifier over $t \in (0, 1)$ for $t A \subseteq \mathbb{Q}^c$:
there exist $\beta \in (\beta_*, 2)$, a nonempty nowhere dense `betaMap β`-invariant subset
$A \subseteq U_\beta \cap [(2 - \beta) / (\beta - 1), 1) \subseteq [0, 1)$, and $t \in (0, 1)$
whose $\beta$-orbit $\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ is dense in $[0, 1)$ such that
$(t \cdot) '' (A \setminus \{0\})$ contains the rational number $1 / 4$. -/
theorem exists_counterexample_beta_mul_subset_irrational :
    ∃ β ∈ Ioo komornikLoretiConst 2, ∃ A ⊆ Ico (0 : ℝ) 1,
      A.Nonempty ∧ IsNowhereDense A ∧ MapsTo (betaMap β) A A ∧
      A ⊆ univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1 ∧
      ∃ t ∈ Ioo (0 : ℝ) 1,
        DenseRange (fun k : ℕ ↦
          (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Ico (0 : ℝ) 1)) ∧
        ¬ ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  let a₀ : ℝ := 361 / 100
  let b₀ : ℝ := 380 / 100
  let g₁ : ℕ → ℝ → ℝ := fun j u ↦ u ^ j * (u - 1) / 4
  have hg₁_cont : ∀ j ≥ 4, ContinuousOn (g₁ j) (Icc a₀ b₀) := fun j _ ↦ by
    dsimp [g₁]; fun_prop
  have hg₁_exp : ∀ j ≥ 4, ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc a₀ b₀, x ≤ y →
      (3 : ℝ) ^ (j - 4) * (y - x) ≤ g₁ j y - g₁ j x := fun j hj x hx y hy hxy ↦ by
    have hx3 : (3 : ℝ) ≤ x := by dsimp [a₀] at hx; linarith [hx.1]
    have hy1 : 0 ≤ y - 1 := by dsimp [a₀] at hx; linarith [hx.1, hxy]
    have hterm1 : 0 ≤ (y ^ j - x ^ j) * (y - 1) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hxy j)) hy1
    have hx4 : (4 : ℝ) ≤ x ^ 4 := by
      have h361 : (361 / 100 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx.1 4
      linarith [show (4 : ℝ) ≤ (361 / 100 : ℝ) ^ 4 by norm_num]
    have hxj : (3 : ℝ) ^ (j - 4) * 4 ≤ x ^ j := by
      conv_rhs => rw [show j = (j - 4) + 4 by omega, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hx3 (j - 4)) hx4
        (by norm_num) (by positivity)
    have hprod : 4 * ((3 : ℝ) ^ (j - 4) * (y - x)) ≤ x ^ j * (y - x) := by
      calc
        4 * ((3 : ℝ) ^ (j - 4) * (y - x)) = ((3 : ℝ) ^ (j - 4) * 4) * (y - x) := by ring
        _ ≤ x ^ j * (y - x) := mul_le_mul_of_nonneg_right hxj (sub_nonneg.mpr hxy)
    have hdiff : g₁ j y - g₁ j x = ((y ^ j - x ^ j) * (y - 1) + x ^ j * (y - x)) / 4 := by
      dsimp [g₁]; ring
    rw [hdiff]; linarith
  obtain ⟨u, hu, hu_dense⟩ := exists_mem_Icc_forall_Ioo_fract (by dsimp [a₀, b₀]; norm_num)
    hg₁_cont hg₁_exp
  let β : ℝ := Real.sqrt u
  have hβ : β ∈ Ioo komornikLoretiConst 2 := sqrt_mem_Ioo_komornikLoretiConst_two hu
  have hφ_lt : (1 + Real.sqrt 5) / 2 < β := goldenRatio_lt_komornikLoretiConst.trans hβ.1
  have h1lt : 1 < β := one_lt_komornikLoretiConst.trans hβ.1
  have hβ_sq : β ^ 2 = u := Real.sq_sqrt (by dsimp [a₀] at hu; linarith [hu.1])
  let A : Set ℝ := periodTwoUnivoquePair β
  have hA_Ico : A ⊆ univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1 :=
    periodTwoUnivoquePair_subset_univoqueSet_inter_Ico hφ_lt
  have hlo_pos : 0 < (2 - β) / (β - 1) := div_pos (by linarith [hβ.2]) (sub_pos.mpr h1lt)
  have hA_sub01 : A ⊆ Ico (0 : ℝ) 1 := fun x hx ↦
    ⟨hlo_pos.le.trans (hA_Ico hx).2.1, (hA_Ico hx).2.2⟩
  have hA_Icc : A ⊆ univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1 :=
    fun x hx ↦ ⟨(hA_Ico hx).1, (hA_Ico hx).2.1, (hA_Ico hx).2.2.le⟩
  let t : ℝ := (β ^ 2 - 1) / 4
  have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := by
    dsimp [t]; rw [hβ_sq]
    exact ⟨by dsimp [a₀] at hu; linarith [hu.1], by dsimp [b₀] at hu; linarith [hu.2]⟩
  have hdense : DenseRange (fun k : ℕ ↦
      (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ : Ico (0 : ℝ) 1)) := by
    refine denseRange_fract_Ico_of_forall_Ioo fun v w hv hvw hw ↦ ?_
    obtain ⟨j, hj⟩ := hu_dense v w hv hvw hw
    refine ⟨2 * j, ?_⟩
    have heq : β ^ (2 * j) * t = g₁ j u := by dsimp [t, g₁]; rw [pow_mul, hβ_sq]; ring
    rwa [heq]
  have hnot_irr : ¬ ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := fun hsub ↦ by
    have hsq_ne : β ^ 2 - 1 ≠ 0 := by rw [hβ_sq]; dsimp [a₀] at hu; linarith [hu.1]
    have hx_mem : 1 / (β ^ 2 - 1) ∈ A \ {0} :=
      ⟨mem_periodTwoUnivoquePair_iff.mpr (.inl rfl), one_div_ne_zero hsq_ne⟩
    have hquarter : (1 / 4 : ℝ) ∈ (t * ·) '' (A \ {0}) :=
      ⟨1 / (β ^ 2 - 1), hx_mem, by dsimp [t]; field_simp [hsq_ne]⟩
    exact hsub hquarter ⟨(1 / 4 : ℚ), by norm_num⟩
  exact ⟨β, hβ, A, hA_sub01, ⟨1 / (β ^ 2 - 1), mem_periodTwoUnivoquePair_iff.mpr (.inl rfl)⟩,
    isNowhereDense_periodTwoUnivoquePair β, mapsTo_betaMap_periodTwoUnivoquePair hφ_lt,
    hA_Icc, t, ht_Ioo, hdense, hnot_irr⟩

/-- Counterexample to the universal quantifier over $t \in (1, \infty)$ for
$(1 / t) A \subseteq \mathbb{Q}^c$: there exist $\beta \in (\beta_*, 2)$, a nonempty nowhere dense
`betaMap β`-invariant subset $A \subseteq U_\beta \cap [(2 - \beta) / (\beta - 1), 1] \subseteq
[0, 1)$, and $t \in (1, \infty)$ with $\{\mathrm{fract}(\beta^k (1 / t)) : k \ge 0\}$ dense in
$[0, 1)$ such that $((1 / t) \cdot) '' (A \setminus \{0\})$ is not contained in the irrationals. -/
theorem exists_counterexample_beta_inv_mul_subset_irrational :
    ∃ β ∈ Ioo komornikLoretiConst 2, ∃ A ⊆ Ico (0 : ℝ) 1,
      A.Nonempty ∧ IsNowhereDense A ∧ MapsTo (betaMap β) A A ∧
      A ⊆ univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1 ∧
      ∃ t ∈ Ioi (1 : ℝ),
        DenseRange (fun k : ℕ ↦
          (⟨Int.fract (β ^ k * (1 / t)), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Ico (0 : ℝ) 1)) ∧
        ¬ (((1 / t) * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  obtain ⟨β, hβ, A, hA_sub, hA_ne, hA_nd, hA_inv, hA_Icc, t₀, ht₀, hdense, hnot_irr⟩ :=
    exists_counterexample_beta_mul_subset_irrational
  refine ⟨β, hβ, A, hA_sub, hA_ne, hA_nd, hA_inv, hA_Icc, 1 / t₀,
    (one_lt_div ht₀.1).mpr ht₀.2, ?_, ?_⟩
  · simpa only [one_div_one_div] using hdense
  · simpa only [one_div_one_div] using hnot_irr

/-- Counterexample to the universal quantifier over $t \in (0, 1)$ for
$t^{-1} A \subseteq \mathbb{Q}^c$: there exist $\beta \in (\beta_*, 2)$, a nonempty nowhere dense
`betaMap β`-invariant subset $A \subseteq U_\beta \cap [(2 - \beta) / (\beta - 1), 1] \subseteq
[0, 1)$, and $t \in (0, 1)$ with $\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ dense in $[0, 1)$ such
that $(\cdot / t) '' (A \setminus \{0\})$ contains the rational number $2$. -/
theorem exists_counterexample_beta_div_subset_irrational :
    ∃ β ∈ Ioo komornikLoretiConst 2, ∃ A ⊆ Ico (0 : ℝ) 1,
      A.Nonempty ∧ IsNowhereDense A ∧ MapsTo (betaMap β) A A ∧
      A ⊆ univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1 ∧
      ∃ t ∈ Ioo (0 : ℝ) 1,
        DenseRange (fun k : ℕ ↦
          (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Ico (0 : ℝ) 1)) ∧
        ¬ ((· / t) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  let a₀ : ℝ := 361 / 100
  let b₀ : ℝ := 380 / 100
  let g₂ : ℕ → ℝ → ℝ := fun j u ↦ u ^ j / (2 * (u - 1))
  have hg₂_cont : ∀ j ≥ 4, ContinuousOn (g₂ j) (Icc a₀ b₀) := fun j _ ↦ by
    refine (continuousOn_id.pow j).div (continuousOn_const.mul (continuousOn_id.sub
      continuousOn_const)) fun u hu ↦ ?_
    dsimp [a₀] at hu; linarith [hu.1]
  have hg₂_exp : ∀ j ≥ 4, ∀ x ∈ Icc a₀ b₀, ∀ y ∈ Icc a₀ b₀, x ≤ y →
      (3 : ℝ) ^ (j - 4) * (y - x) ≤ g₂ j y - g₂ j x := fun j hj x hx y hy hxy ↦ by
    have hx_lo : (361 / 100 : ℝ) ≤ x := hx.1
    have hy_hi : y ≤ 380 / 100 := hy.2
    have hx1_pos : 0 < x - 1 := by linarith
    have hy1_pos : 0 < y - 1 := by linarith
    have hdenom_pos : 0 < 2 * (y - 1) * (x - 1) := by positivity
    have hdenom_le : 2 * (y - 1) * (x - 1) ≤ 16 := by nlinarith
    have hpow_diff : (j : ℝ) * x ^ (j - 1) * (y - x) ≤ y ^ j - x ^ j := by
      have hm := natCast_mul_pow_mul_sub_le_pow_sub (by linarith : 0 ≤ x) hxy (j - 1)
      rwa [show j - 1 + 1 = j by omega] at hm
    have hj_ge : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hnum_id : g₂ j y - g₂ j x =
        ((y ^ j - x ^ j) * (x - 1) - x ^ j * (y - x)) / (2 * (y - 1) * (x - 1)) := by
      dsimp [g₂]; field_simp [hx1_pos.ne', hy1_pos.ne']; ring
    have hx_split : x ^ j = x ^ (j - 1) * x := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    have hnum_lb1 : x ^ (j - 1) * ((j : ℝ) * (x - 1) - x) * (y - x) ≤
        (y ^ j - x ^ j) * (x - 1) - x ^ j * (y - x) := by
      have h1 := mul_le_mul_of_nonneg_right hpow_diff hx1_pos.le
      have hid : x ^ (j - 1) * ((j : ℝ) * (x - 1) - x) * (y - x) =
          (j : ℝ) * x ^ (j - 1) * (y - x) * (x - 1) - x ^ j * (y - x) := by
        conv_rhs => rw [hx_split]
        ring
      linarith
    have hlin_lb : (6 : ℝ) ≤ (j : ℝ) * (x - 1) - x := by nlinarith
    have hx3_lb : (40 : ℝ) ≤ x ^ 3 := by
      have h361 : (361 / 100 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_lo 3
      linarith [show (40 : ℝ) ≤ (361 / 100 : ℝ) ^ 3 by norm_num]
    have hxj_lb : 16 * (3 : ℝ) ^ (j - 4) ≤ x ^ (j - 1) * ((j : ℝ) * (x - 1) - x) := by
      conv_rhs => rw [show j - 1 = (j - 4) + 3 by omega, pow_add]
      have h1 : (3 : ℝ) ^ (j - 4) * 40 ≤ x ^ (j - 4) * x ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) (j - 4)) hx3_lb
          (by norm_num) (by positivity)
      have h2 : ((3 : ℝ) ^ (j - 4) * 40) * 6 ≤ (x ^ (j - 4) * x ^ 3) * ((j : ℝ) * (x - 1) - x) :=
        mul_le_mul h1 hlin_lb (by norm_num) (by positivity)
      linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (j - 4) by positivity]
    rw [hnum_id, le_div_iff₀ hdenom_pos]
    calc
      (3 : ℝ) ^ (j - 4) * (y - x) * (2 * (y - 1) * (x - 1)) ≤
          (3 : ℝ) ^ (j - 4) * (y - x) * 16 :=
        mul_le_mul_of_nonneg_left hdenom_le (mul_nonneg (by positivity) (sub_nonneg.mpr hxy))
      _ = 16 * (3 : ℝ) ^ (j - 4) * (y - x) := by ring
      _ ≤ x ^ (j - 1) * ((j : ℝ) * (x - 1) - x) * (y - x) :=
        mul_le_mul_of_nonneg_right hxj_lb (sub_nonneg.mpr hxy)
      _ ≤ (y ^ j - x ^ j) * (x - 1) - x ^ j * (y - x) := hnum_lb1
  obtain ⟨u, hu, hu_dense⟩ := exists_mem_Icc_forall_Ioo_fract (by dsimp [a₀, b₀]; norm_num)
    hg₂_cont hg₂_exp
  let β : ℝ := Real.sqrt u
  have hβ : β ∈ Ioo komornikLoretiConst 2 := sqrt_mem_Ioo_komornikLoretiConst_two hu
  have hφ_lt : (1 + Real.sqrt 5) / 2 < β := goldenRatio_lt_komornikLoretiConst.trans hβ.1
  have h1lt : 1 < β := one_lt_komornikLoretiConst.trans hβ.1
  have hβ_sq : β ^ 2 = u := Real.sq_sqrt (by dsimp [a₀] at hu; linarith [hu.1])
  let A : Set ℝ := periodTwoUnivoquePair β
  have hA_Ico : A ⊆ univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1 :=
    periodTwoUnivoquePair_subset_univoqueSet_inter_Ico hφ_lt
  have hlo_pos : 0 < (2 - β) / (β - 1) := div_pos (by linarith [hβ.2]) (sub_pos.mpr h1lt)
  have hA_sub01 : A ⊆ Ico (0 : ℝ) 1 := fun x hx ↦
    ⟨hlo_pos.le.trans (hA_Ico hx).2.1, (hA_Ico hx).2.2⟩
  have hA_Icc : A ⊆ univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1 :=
    fun x hx ↦ ⟨(hA_Ico hx).1, (hA_Ico hx).2.1, (hA_Ico hx).2.2.le⟩
  let t : ℝ := 1 / (2 * (β ^ 2 - 1))
  have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := by
    have hden : 1 < 2 * (β ^ 2 - 1) := by rw [hβ_sq]; dsimp [a₀] at hu; linarith [hu.1]
    exact ⟨by dsimp [t]; positivity, (div_lt_one (by linarith)).mpr hden⟩
  have hdense : DenseRange (fun k : ℕ ↦
      (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ : Ico (0 : ℝ) 1)) := by
    refine denseRange_fract_Ico_of_forall_Ioo fun v w hv hvw hw ↦ ?_
    obtain ⟨j, hj⟩ := hu_dense v w hv hvw hw
    refine ⟨2 * j, ?_⟩
    have heq : β ^ (2 * j) * t = g₂ j u := by dsimp [t, g₂]; rw [pow_mul, hβ_sq, mul_one_div]
    rwa [heq]
  have hnot_irr : ¬ ((· / t) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := fun hsub ↦ by
    have hsq_ne : β ^ 2 - 1 ≠ 0 := by rw [hβ_sq]; dsimp [a₀] at hu; linarith [hu.1]
    have hx_mem : 1 / (β ^ 2 - 1) ∈ A \ {0} :=
      ⟨mem_periodTwoUnivoquePair_iff.mpr (.inl rfl), one_div_ne_zero hsq_ne⟩
    have htwo : (2 : ℝ) ∈ (· / t) '' (A \ {0}) :=
      ⟨1 / (β ^ 2 - 1), hx_mem, by dsimp [t]; field_simp [hsq_ne]⟩
    exact hsub htwo ⟨(2 : ℚ), by norm_num⟩
  exact ⟨β, hβ, A, hA_sub01, ⟨1 / (β ^ 2 - 1), mem_periodTwoUnivoquePair_iff.mpr (.inl rfl)⟩,
    isNowhereDense_periodTwoUnivoquePair β, mapsTo_betaMap_periodTwoUnivoquePair hφ_lt,
    hA_Icc, t, ht_Ioo, hdense, hnot_irr⟩

/-- Uncountable counterexample to the universal quantifier over $t \in (0, 1)$ for
$t A \subseteq \mathbb{Q}^c$: there exist $\beta \in (\beta_*, 2)$ and $t \in (0, 1)$ with dense
$\beta$-orbit $\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ in $[0, 1)$ such that the uncountable
nowhere dense `betaMap β`-invariant univoque set
$A = U_\beta \cap [(2 - \beta) / (\beta - 1), 1) \subseteq [0, 1)$ satisfies
$\neg\, ((t \cdot) '' (A \setminus \{0\}) \subseteq \mathbb{R} \setminus \mathbb{Q})$. -/
theorem exists_uncountable_counterexample_beta_mul_subset_irrational :
    ∃ β ∈ Ioo komornikLoretiConst 2,
      let A := univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1
      A ⊆ Ico (0 : ℝ) 1 ∧ ¬ A.Countable ∧ IsNowhereDense A ∧ MapsTo (betaMap β) A A ∧
      ∃ t ∈ Ioo (0 : ℝ) 1,
        DenseRange (fun k : ℕ ↦
          (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Ico (0 : ℝ) 1)) ∧
        ¬ ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  obtain ⟨β, hβ, A₀, hA₀_sub, _, _, _, hA₀_Icc, t, ht, hdense, hnot_irr⟩ :=
    exists_counterexample_beta_mul_subset_irrational
  have hφ_lt : (1 + Real.sqrt 5) / 2 < β := goldenRatio_lt_komornikLoretiConst.trans hβ.1
  have h1lt : 1 < β := one_lt_komornikLoretiConst.trans hβ.1
  have hlo_pos : 0 < (2 - β) / (β - 1) := div_pos (by linarith [hβ.2]) (sub_pos.mpr h1lt)
  let A : Set ℝ := univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1
  have hA_sub : A ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hlo_pos.le.trans hx.2.1, hx.2.2⟩
  have hA₀_le_A : A₀ ⊆ A := fun x hx ↦ ⟨(hA₀_Icc hx).1, (hA₀_Icc hx).2.1, (hA₀_sub hx).2⟩
  have hnot_irr_A : ¬ ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} :=
    fun hsub ↦ hnot_irr ((image_mono (sdiff_subset_sdiff_left hA₀_le_A)).trans hsub)
  exact ⟨β, hβ, hA_sub, uncountable_univoqueSet_inter_Ico hβ.1 hβ.2,
    (isNowhereDense_univoqueSet h1lt hβ.2).mono inter_subset_left,
    mapsTo_betaMap_univoqueSet_inter_Ico hφ_lt hβ.2, t, ht, hdense, hnot_irr_A⟩

/-- Uncountable counterexample to the universal quantifier over $t \in (1, \infty)$ for
$(1 / t) A \subseteq \mathbb{Q}^c$: there exist $\beta \in (\beta_*, 2)$ and $t \in (1, \infty)$
with dense $\beta$-orbit $\{\mathrm{fract}(\beta^k (1 / t)) : k \ge 0\}$ in $[0, 1)$ such that the
uncountable nowhere dense `betaMap β`-invariant univoque set
$A = U_\beta \cap [(2 - \beta) / (\beta - 1), 1) \subseteq [0, 1)$ satisfies
$\neg\, (((1 / t) \cdot) '' (A \setminus \{0\}) \subseteq \mathbb{R} \setminus \mathbb{Q})$. -/
theorem exists_uncountable_counterexample_beta_inv_mul_subset_irrational :
    ∃ β ∈ Ioo komornikLoretiConst 2,
      let A := univoqueSet β ∩ Ico ((2 - β) / (β - 1)) 1
      A ⊆ Ico (0 : ℝ) 1 ∧ ¬ A.Countable ∧ IsNowhereDense A ∧ MapsTo (betaMap β) A A ∧
      ∃ t ∈ Ioi (1 : ℝ),
        DenseRange (fun k : ℕ ↦
          (⟨Int.fract (β ^ k * (1 / t)), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Ico (0 : ℝ) 1)) ∧
        ¬ (((1 / t) * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  obtain ⟨β, hβ, hA_sub, hA_unc, hA_nd, hA_inv, t₀, ht₀, hdense, hnot_irr⟩ :=
    exists_uncountable_counterexample_beta_mul_subset_irrational
  refine ⟨β, hβ, hA_sub, hA_unc, hA_nd, hA_inv, 1 / t₀, (one_lt_div ht₀.1).mpr ht₀.2, ?_, ?_⟩
  · simpa only [one_div_one_div] using hdense
  · simpa only [one_div_one_div] using hnot_irr

/-- Direct universal-negation disproof for multiplication by orbit-dense $t \in (0, 1)$: it is
false that for every $\beta \in (1, 2)$, every nowhere dense `betaMap β`-invariant set
$A \subseteq [0, 1)$, and every $t \in (0, 1)$ with dense $\beta$-orbit
$\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ in $[0, 1)$, the rescaled set
$(t \cdot) '' (A \setminus \{0\})$ consists solely of irrationals. -/
theorem not_forall_beta_mul_subset_irrational :
    ¬ ∀ β ∈ Ioo (1 : ℝ) 2, ∀ A ⊆ Ico (0 : ℝ) 1,
        IsNowhereDense A → MapsTo (betaMap β) A A →
        ∀ t ∈ Ioo (0 : ℝ) 1,
          DenseRange (fun k : ℕ ↦
            (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
              Ico (0 : ℝ) 1)) →
          ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  intro hall
  obtain ⟨β, hβ, hA_sub, _, hA_nd, hA_inv, t, ht, hdense, hnot_irr⟩ :=
    exists_uncountable_counterexample_beta_mul_subset_irrational
  exact hnot_irr (hall β ⟨one_lt_komornikLoretiConst.trans hβ.1, hβ.2⟩ _ hA_sub hA_nd hA_inv
    t ht hdense)

/-- Direct universal-negation disproof for multiplication by $1 / t$ with orbit-dense
$t \in (1, \infty)$: it is false that for every $\beta \in (1, 2)$, every nowhere dense
`betaMap β`-invariant set $A \subseteq [0, 1)$, and every $t \in (1, \infty)$ with dense
$\beta$-orbit $\{\mathrm{fract}(\beta^k (1 / t)) : k \ge 0\}$ in $[0, 1)$, the rescaled set
$((1 / t) \cdot) '' (A \setminus \{0\})$ consists solely of irrationals. -/
theorem not_forall_beta_inv_mul_subset_irrational :
    ¬ ∀ β ∈ Ioo (1 : ℝ) 2, ∀ A ⊆ Ico (0 : ℝ) 1,
        IsNowhereDense A → MapsTo (betaMap β) A A →
        ∀ t ∈ Ioi (1 : ℝ),
          DenseRange (fun k : ℕ ↦
            (⟨Int.fract (β ^ k * (1 / t)), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
              Ico (0 : ℝ) 1)) →
          (((1 / t) * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  intro hall
  obtain ⟨β, hβ, hA_sub, _, hA_nd, hA_inv, t, ht, hdense, hnot_irr⟩ :=
    exists_uncountable_counterexample_beta_inv_mul_subset_irrational
  exact hnot_irr (hall β ⟨one_lt_komornikLoretiConst.trans hβ.1, hβ.2⟩ _ hA_sub hA_nd hA_inv
    t ht hdense)

end Counterexamples

/-! ### Almost-everywhere orbit density, repaired scaling theorem, and univoque application -/

section RepairedScalingAndUnivoque

private noncomputable def dyadicIco (m j : ℕ) : Set ℝ :=
  Ico ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m)

private lemma dyadicIco_subset_ancestor {m n : ℕ} (hmn : m ≤ n) (j : ℕ) :
    dyadicIco n j ⊆ dyadicIco m (j / 2 ^ (n - m)) := by
  intro x hx
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2d : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hdiv_le : ((j / 2 ^ (n - m) : ℕ) : ℝ) * (2 : ℝ) ^ (n - m) ≤ (j : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self j (2 ^ (n - m))
  have hlt_succ : j + 1 ≤ (j / 2 ^ (n - m) + 1) * 2 ^ (n - m) := by
    have hmod := Nat.mod_lt j (show 0 < 2 ^ (n - m) by positivity)
    have hdm := Nat.div_add_mod j (2 ^ (n - m))
    linarith [show (j / 2 ^ (n - m) + 1) * 2 ^ (n - m) =
      2 ^ (n - m) * (j / 2 ^ (n - m)) + 2 ^ (n - m) by ring]
  have hhi_le : (j : ℝ) + 1 ≤ (((j / 2 ^ (n - m) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (n - m) := by
    exact_mod_cast hlt_succ
  exact ⟨le_trans (by rw [hpow, div_le_div_iff₀ h2m (mul_pos h2m h2d)]; nlinarith) hx.1,
    hx.2.trans_le (by rw [hpow, div_le_div_iff₀ (mul_pos h2m h2d) h2m]; nlinarith)⟩

private lemma pairwise_disjoint_dyadicIco (m : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicIco m)) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (dyadicIco m i) (dyadicIco m j) :=
    fun {i j} hij ↦ disjoint_left.mpr fun x hxi hxj ↦ by
      have hle : ((i : ℝ) + 1) / (2 : ℝ) ^ m ≤ (j : ℝ) / (2 : ℝ) ^ m :=
        div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
      linarith [hxi.2, hxj.1]
  exact fun i j hne ↦ (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm

private lemma volume_dyadicIco_avoid_le {β u v : ℝ} (hβ : 1 < β) (hu : 0 < u) (huv : u < v)
    (hv : v < 1) {m : ℕ} (hm : β < (2 : ℝ) ^ m) (j : ℕ) :
    volume (dyadicIco m j ∩ {t ∈ Ioo (0 : ℝ) 1 | ∀ k : ℕ, Int.fract (β ^ k * t) ∉ Ioo u v}) ≤
      ENNReal.ofReal (1 - (v - u) / (2 * β)) * volume (dyadicIco m j) := by
  classical
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hex : ∃ k : ℕ, 2 * (2 : ℝ) ^ m ≤ β ^ k :=
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ) (2 * (2 : ℝ) ^ m)).exists
  let k : ℕ := Nat.find hex
  have hk_ge : 2 * (2 : ℝ) ^ m ≤ β ^ k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have h1 : (2 : ℝ) ^ m ≥ 1 := one_le_pow₀ (by norm_num)
    rw [hk_eq, pow_zero] at hk_ge; linarith
  have hk_lt : β ^ k < 2 * β * (2 : ℝ) ^ m := by
    have hprev : β ^ (k - 1) < 2 * (2 : ℝ) ^ m := not_le.mp (Nat.find_min hex (by omega))
    calc
      β ^ k = β * β ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      _ < β * (2 * (2 : ℝ) ^ m) := mul_lt_mul_of_pos_left hprev hβ0
      _ = 2 * β * (2 : ℝ) ^ m := by ring
  have hβk : 0 < β ^ k := pow_pos hβ0 k
  let L : ℝ := β ^ k * ((j : ℝ) / (2 : ℝ) ^ m)
  let R : ℝ := β ^ k * (((j : ℝ) + 1) / (2 : ℝ) ^ m)
  have hRL : 2 ≤ R - L := by
    have hid : R - L = β ^ k / (2 : ℝ) ^ m := by dsimp [L, R]; ring
    rw [hid, le_div_iff₀ h2m]; linarith
  let N : ℤ := ⌊L⌋ + 1
  have hN_gt : L < (N : ℝ) := by dsimp [N]; push_cast; exact Int.lt_floor_add_one L
  have hN_le : (N : ℝ) + 1 ≤ R := by
    have hfl : (⌊L⌋ : ℝ) ≤ L := Int.floor_le L
    dsimp [N]; push_cast; linarith
  let H : Set ℝ := Ioo (((N : ℝ) + u) / β ^ k) (((N : ℝ) + v) / β ^ k)
  have hH_sub : H ⊆ dyadicIco m j := fun t ht ↦ by
    have hbt_lo : L < β ^ k * t := by linarith [(div_lt_iff₀' hβk).mp ht.1]
    have hbt_hi : β ^ k * t < R := by linarith [(lt_div_iff₀' hβk).mp ht.2]
    exact ⟨(lt_of_mul_lt_mul_left hbt_lo hβk.le).le, lt_of_mul_lt_mul_left hbt_hi hβk.le⟩
  let E : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | ∀ n : ℕ, Int.fract (β ^ n * t) ∉ Ioo u v}
  have hCE_sub : dyadicIco m j ∩ E ⊆ dyadicIco m j \ H := fun t ⟨htC, htE⟩ ↦ by
    refine ⟨htC, fun htH ↦ ?_⟩
    have hlo : (N : ℝ) + u < β ^ k * t := (div_lt_iff₀' hβk).mp htH.1
    have hhi : β ^ k * t < (N : ℝ) + v := (lt_div_iff₀' hβk).mp htH.2
    have hfract : Int.fract (β ^ k * t) = β ^ k * t - (N : ℝ) :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨N, by ring⟩⟩
    exact htE.2 k ⟨by rw [hfract]; linarith, by rw [hfract]; linarith⟩
  have hvolC : volume (dyadicIco m j) = ENNReal.ofReal (1 / (2 : ℝ) ^ m) := by
    dsimp [dyadicIco]; rw [Real.volume_Ico]; congr 1; ring
  have hvolH : volume H = ENNReal.ofReal ((v - u) / β ^ k) := by
    dsimp [H]; rw [Real.volume_Ioo]; congr 1; ring
  have hdiff : volume (dyadicIco m j \ H) =
      ENNReal.ofReal (1 / (2 : ℝ) ^ m - (v - u) / β ^ k) := by
    rw [measure_sdiff hH_sub measurableSet_Ioo.nullMeasurableSet
      (by rw [hvolH]; exact ENNReal.ofReal_ne_top), hvolC, hvolH,
      ← ENNReal.ofReal_sub _ (div_nonneg (sub_nonneg.mpr huv.le) hβk.le)]
  refine (measure_mono hCE_sub).trans ?_
  have hδ_lt : (v - u) / (2 * β) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  rw [hdiff, hvolC, ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hhole : ((v - u) / (2 * β)) * (1 / (2 : ℝ) ^ m) ≤ (v - u) / β ^ k := by
    rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr huv.le) hβk hk_lt.le
  linarith

private lemma volume_avoid_Ioo_eq_zero {β u v : ℝ} (hβ : 1 < β) (hu : 0 < u) (huv : u < v)
    (hv : v < 1) :
    volume {t ∈ Ioo (0 : ℝ) 1 | ∀ k : ℕ, Int.fract (β ^ k * t) ∉ Ioo u v} = 0 := by
  classical
  let E : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | ∀ k : ℕ, Int.fract (β ^ k * t) ∉ Ioo u v}
  obtain ⟨m₀, hm₀⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)) (β + 1)).exists
  have hm₀_gt : ∀ m ≥ m₀, β < (2 : ℝ) ^ m := fun m hm ↦ by
    have hle : (2 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  let δ : ℝ := (v - u) / (2 * β)
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr huv) (by positivity)
  have hδ_lt : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hcov_le : ∀ U : Set ℝ, IsOpen U → E ⊆ U →
      volume E ≤ ENNReal.ofReal (1 - δ) * volume U := by
    intro U hU hEU
    let IsMin (p : ℕ × ℕ) : Prop :=
      m₀ ≤ p.1 ∧ dyadicIco p.1 p.2 ⊆ U ∧
        ∀ m, m₀ ≤ m → m < p.1 → ¬ dyadicIco m (p.2 / 2 ^ (p.1 - m)) ⊆ U
    let ℐ := {p : ℕ × ℕ // IsMin p}
    have hdisj_min : Pairwise (Function.onFun Disjoint
        (fun p : ℐ ↦ dyadicIco p.1.1 p.1.2)) := by
      have haux : ∀ p q : ℐ, p.1.1 ≤ q.1.1 → p ≠ q →
          Disjoint (dyadicIco p.1.1 p.1.2) (dyadicIco q.1.1 q.1.2) := by
        intro p q hpq hne
        let anc : ℕ := q.1.2 / 2 ^ (q.1.1 - p.1.1)
        have hsub_anc : dyadicIco q.1.1 q.1.2 ⊆ dyadicIco p.1.1 anc :=
          dyadicIco_subset_ancestor hpq q.1.2
        by_cases hj : p.1.2 = anc
        · rcases hpq.lt_or_eq with hlt | heq
          · have hpU : dyadicIco p.1.1 anc ⊆ U := by simpa only [← hj] using p.2.2.1
            exact (q.2.2.2 p.1.1 p.2.1 hlt hpU).elim
          · refine (hne (Subtype.ext ?_)).elim
            rcases p with ⟨⟨mp, jp⟩, _⟩; rcases q with ⟨⟨mq, jq⟩, _⟩
            dsimp [anc] at heq hj; subst heq
            simp only [Nat.sub_self, pow_zero, Nat.div_one] at hj
            exact Prod.ext rfl hj
        · exact (pairwise_disjoint_dyadicIco p.1.1 hj).mono_right hsub_anc
      intro p q hne
      exact (le_total p.1.1 q.1.1).elim (fun h ↦ haux p q h hne)
        fun h ↦ (haux q p h hne.symm).symm
    have hE_cov : E ⊆ ⋃ p : ℐ, dyadicIco p.1.1 p.1.2 := fun t htE ↦ by
      have ht0 : 0 ≤ t := htE.1.1.le
      obtain ⟨ε, hε, hballt⟩ := Metric.isOpen_iff.mp hU t (hEU htE)
      let idx (m : ℕ) : ℕ := ⌊t * (2 : ℝ) ^ m⌋₊
      have hmem_idx : ∀ m : ℕ, t ∈ dyadicIco m (idx m) := fun m ↦ by
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        exact ⟨(div_le_iff₀ h2m).mpr (Nat.floor_le (mul_nonneg ht0 h2m.le)),
          (lt_div_iff₀ h2m).mpr (Nat.lt_floor_add_one _)⟩
      have hex_m : ∃ m : ℕ, m₀ ≤ m ∧ dyadicIco m (idx m) ⊆ U := by
        obtain ⟨m₁, hm₁⟩ := (tendsto_atTop'.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) (Iio ε) (Iio_mem_nhds hε)
        let M := max m₀ m₁
        refine ⟨M, le_max_left _ _, fun z hz ↦ hballt ?_⟩
        have hht := hmem_idx M
        have hsmall : (1 / 2 : ℝ) ^ M < ε := hm₁ M (le_max_right _ _)
        have hlen : (((idx M : ℝ) + 1) / (2 : ℝ) ^ M) - ((idx M : ℝ) / (2 : ℝ) ^ M) =
            (1 / 2 : ℝ) ^ M := by rw [one_div_pow]; ring
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1, hht.2], by linarith [hz.2, hht.1]⟩
      let n : ℕ := Nat.find hex_m
      obtain ⟨hn_ge, hn_sub⟩ := Nat.find_spec hex_m
      refine mem_iUnion.mpr ⟨⟨(n, idx n), hn_ge, hn_sub, fun m hm_ge hm_lt hsub_m ↦ ?_⟩,
        hmem_idx n⟩
      have ht_anc : t ∈ dyadicIco m (idx n / 2 ^ (n - m)) :=
        dyadicIco_subset_ancestor hm_lt.le (idx n) (hmem_idx n)
      have heq_idx : idx n / 2 ^ (n - m) = idx m := by
        by_contra hne_idx
        exact disjoint_left.mp (pairwise_disjoint_dyadicIco m hne_idx) ht_anc (hmem_idx m)
      exact Nat.find_min hex_m hm_lt ⟨hm_ge, heq_idx ▸ hsub_m⟩
    have hE_eq : E = ⋃ p : ℐ, (dyadicIco p.1.1 p.1.2 ∩ E) :=
      Subset.antisymm (fun x hx ↦ let ⟨p, hp⟩ := mem_iUnion.mp (hE_cov hx)
        mem_iUnion.mpr ⟨p, hp, hx⟩) (iUnion_subset fun _ ↦ inter_subset_right)
    calc
      volume E = volume (⋃ p : ℐ, (dyadicIco p.1.1 p.1.2 ∩ E)) := by rw [← hE_eq]
      _ ≤ ∑' p : ℐ, volume (dyadicIco p.1.1 p.1.2 ∩ E) := measure_iUnion_le _
      _ ≤ ∑' p : ℐ, ENNReal.ofReal (1 - δ) * volume (dyadicIco p.1.1 p.1.2) :=
        tsum_le_tsum fun p ↦ volume_dyadicIco_avoid_le hβ hu huv hv (hm₀_gt p.1.1 p.2.1) p.1.2
      _ = ENNReal.ofReal (1 - δ) * ∑' p : ℐ, volume (dyadicIco p.1.1 p.1.2) :=
        ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 - δ) * volume (⋃ p : ℐ, dyadicIco p.1.1 p.1.2) := by
        rw [measure_iUnion hdisj_min fun _ ↦ measurableSet_Ico]
      _ ≤ ENNReal.ofReal (1 - δ) * volume U :=
        mul_le_mul_right (measure_mono (iUnion_subset fun p ↦ p.2.2.1)) _
  by_contra hE_ne
  have hE_sub : E ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦ ht.1
  have hE_le_one : volume E ≤ 1 :=
    (measure_mono hE_sub).trans_eq (by rw [Real.volume_Ioo]; norm_num)
  have hE_lt_top : volume E < ⊤ := hE_le_one.trans_lt ENNReal.one_lt_top
  let a : ℝ := (volume E).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hE_ne hE_lt_top.ne
  have hvolE : volume E = ENNReal.ofReal a := (ENNReal.ofReal_toReal hE_lt_top.ne).symm
  let ε : ℝ := δ * a / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨U, hEU, hU_open, hU_vol⟩ := E.exists_isOpen_le_add volume
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hchain : ENNReal.ofReal a ≤ ENNReal.ofReal ((1 - δ) * (a + ε)) := calc
    ENNReal.ofReal a = volume E := hvolE.symm
    _ ≤ ENNReal.ofReal (1 - δ) * volume U := hcov_le U hU_open hEU
    _ ≤ ENNReal.ofReal (1 - δ) * (volume E + ENNReal.ofReal ε) := mul_le_mul_right hU_vol _
    _ = ENNReal.ofReal ((1 - δ) * (a + ε)) := by
      rw [hvolE, ← ENNReal.ofReal_add ha_pos.le hε_pos.le, ← ENNReal.ofReal_mul (by linarith)]
  have hreal : a ≤ (1 - δ) * (a + ε) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (by positivity))).mp hchain
  have hδa : 0 < δ * a := mul_pos hδ_pos ha_pos
  dsimp [ε] at hreal; nlinarith

/-- For every $\beta > 1$ and Lebesgue almost every $t \in (0, 1)$, the sequence
$k \mapsto \mathrm{fract}(\beta^k t)$ is dense in $[0, 1)$. -/
theorem ae_restrict_Ioo_denseRange_fract_pow_mul {β : ℝ} (hβ : 1 < β) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      DenseRange (fun k : ℕ ↦
        (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
          Ico (0 : ℝ) 1)) := by
  have hgrid : ∀ p q : ℕ, ((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) < 1 →
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ∃ k : ℕ, Int.fract (β ^ k * t) ∈
          Ioo (((p + 1 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ))
            (((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ)) := fun p q hhi ↦ by
    have hu : 0 < ((p + 1 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) := by positivity
    have huv : ((p + 1 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) <
        ((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (by push_cast; linarith) (by positivity)
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    refine measure_mono_null ?_ (volume_avoid_Ioo_eq_zero hβ hu huv hhi)
    intro t ht
    exact ⟨ht.2, fun k hk ↦ ht.1 ⟨k, hk⟩⟩
  have hall : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ p q : ℕ,
      ((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) < 1 →
        ∃ k : ℕ, Int.fract (β ^ k * t) ∈
          Ioo (((p + 1 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ))
            (((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ)) := by
    rw [ae_all_iff]; intro p; rw [ae_all_iff]; intro q
    by_cases hhi : ((p + 2 : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) < 1
    · exact (hgrid p q hhi).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hhi h).elim
  filter_upwards [hall] with t ht
  refine denseRange_fract_Ico_of_forall_Ioo fun v w hv hvw hw ↦ ?_
  obtain ⟨p, q, _, _, hhi, hsub⟩ := exists_nat_grid_Ioo_subset hv hvw hw
  obtain ⟨k, hk⟩ := ht p q hhi
  exact ⟨k, hsub hk⟩

private lemma ae_restrict_Ioo_irrational_scalings_of_volume_eq_zero {A : Set ℝ}
    (hA : volume A = 0) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
      ((· / t) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
      ((· - t) '' A) ⊆ {y : ℝ | Irrational y} ∧
      ((· + t) '' A) ⊆ {y : ℝ | Irrational y} := by
  have hmul : ∀ q : ℚ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ x ∈ A \ {0}, t * x ≠ (q : ℝ) := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx heq
      exact mul_ne_zero ht.1.ne' hx.2 (by simpa using heq)
    · have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
      let S : Set ℝ := (fun z : ℝ ↦ (q : ℝ) * z) ⁻¹' A
      have hS_null : volume S = 0 := by
        dsimp [S]; rw [Real.volume_preimage_mul_left hqR, hA, mul_zero]
      have hinv_null := Real.volume_preimage_inv_Ioo_eq_zero hS_null
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null ?_ hinv_null
      intro t ht
      have hnot := ht.1; push Not at hnot
      obtain ⟨x, ⟨hxA, _⟩, htx⟩ := hnot
      have ht_ne : t ≠ 0 := ht.2.1.ne'
      have heq : (q : ℝ) * t⁻¹ = x := by field_simp [ht_ne]; linarith
      exact ⟨ht.2, by change (q : ℝ) * t⁻¹ ∈ A; rwa [heq]⟩
  have hdiv : ∀ q : ℚ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ x ∈ A \ {0}, x / t ≠ (q : ℝ) := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht x hx heq
      exact div_ne_zero hx.2 ht.1.ne' (by simpa using heq)
    · have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      have hnull : volume ((fun t : ℝ ↦ (q : ℝ) * t) ⁻¹' A) = 0 := by
        rw [Real.volume_preimage_mul_left hqR, hA, mul_zero]
      refine measure_mono_null (fun t ht ↦ ?_) hnull
      have hnot := ht.1; push Not at hnot
      obtain ⟨x, ⟨hxA, _⟩, hxt⟩ := hnot
      have ht_ne : t ≠ 0 := ht.2.1.ne'
      have heq : (q : ℝ) * t = x := by field_simp [ht_ne] at hxt; linarith
      change (q : ℝ) * t ∈ A; rwa [heq]
  have hsub : ∀ q : ℚ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ x ∈ A, x - t ≠ (q : ℝ) := fun q ↦ by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    have hnull : volume ((fun t : ℝ ↦ t + (q : ℝ)) ⁻¹' A) = 0 := by
      rw [measure_preimage_add_right, hA]
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    have hnot := ht.1; push Not at hnot
    obtain ⟨x, hxA, hxt⟩ := hnot
    have heq : t + (q : ℝ) = x := by linarith
    change t + (q : ℝ) ∈ A; rwa [heq]
  have hadd : ∀ q : ℚ, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ x ∈ A, x + t ≠ (q : ℝ) := fun q ↦ by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    have hnull : volume ((fun t : ℝ ↦ (-1 : ℝ) * t) ⁻¹'
        ((fun z : ℝ ↦ z + (q : ℝ)) ⁻¹' A)) = 0 := by
      rw [Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right, hA, mul_zero]
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    have hnot := ht.1; push Not at hnot
    obtain ⟨x, hxA, hxt⟩ := hnot
    have heq : (-1 : ℝ) * t + (q : ℝ) = x := by linarith
    change (-1 : ℝ) * t + (q : ℝ) ∈ A; rwa [heq]
  filter_upwards [ae_all_iff.mpr hmul, ae_all_iff.mpr hdiv, ae_all_iff.mpr hsub,
    ae_all_iff.mpr hadd] with t hm hd hs ha
  exact ⟨by rintro _ ⟨x, hx, rfl⟩ ⟨q, hq⟩; exact hm q x hx hq.symm,
    by rintro _ ⟨x, hx, rfl⟩ ⟨q, hq⟩; exact hd q x hx hq.symm,
    by rintro _ ⟨x, hx, rfl⟩ ⟨q, hq⟩; exact hs q x hx hq.symm,
    by rintro _ ⟨x, hx, rfl⟩ ⟨q, hq⟩; exact ha q x hx hq.symm⟩

private lemma volume_preimage_one_div_Ioi_eq_zero {S : Set ℝ} (hS : volume S = 0) :
    volume {t ∈ Ioi (1 : ℝ) | 1 / t ∈ S} = 0 := by
  let Sₙ (n : ℕ) : Set ℝ := S ∩ Icc (1 / ((n : ℝ) + 1)) 1
  have hsub : {t ∈ Ioi (1 : ℝ) | 1 / t ∈ S} ⊆ ⋃ n : ℕ, (fun u : ℝ ↦ u⁻¹) '' Sₙ n := by
    rintro t ⟨ht1, htS⟩
    have ht0 : 0 < t := zero_lt_one.trans ht1
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine mem_iUnion.mpr ⟨n, 1 / t, ⟨htS, one_div_le_one_div_of_le ht0 (by linarith),
      (div_le_one ht0).mpr ht1.le⟩, ?_⟩
    dsimp only; rw [one_div, inv_inv]
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hSn_null : volume (Sₙ n) = 0 := measure_mono_null inter_subset_left hS
  have hlip : LipschitzOnWith (((n : ℝ≥0) + 1) ^ 2) (fun u : ℝ ↦ u⁻¹) (Sₙ n) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hx_lo : 1 / ((n : ℝ) + 1) ≤ x := hx.2.1
    have hy_lo : 1 / ((n : ℝ) + 1) ≤ y := hy.2.1
    have hx0 : 0 < x := (div_pos zero_lt_one hn_pos).trans_le hx_lo
    have hy0 : 0 < y := (div_pos zero_lt_one hn_pos).trans_le hy_lo
    have hnx : 1 ≤ x * ((n : ℝ) + 1) := (div_le_iff₀ hn_pos).mp hx_lo
    have hny : 1 ≤ y * ((n : ℝ) + 1) := (div_le_iff₀ hn_pos).mp hy_lo
    have hprod : 1 ≤ ((n : ℝ) + 1) ^ 2 * (x * y) := by nlinarith
    push_cast
    rw [Real.dist_eq, Real.dist_eq, inv_sub_inv hx0.ne' hy0.ne', abs_div,
      abs_of_pos (mul_pos hx0 hy0), abs_sub_comm, div_le_iff₀ (mul_pos hx0 hy0)]
    nlinarith [abs_nonneg (x - y)]
  exact hlip.addHaar_image_eq_zero volume volume le_rfl hSn_null

private lemma ae_restrict_Ioi_one_div_of_ae_restrict_Ioo {P : ℝ → Prop}
    (h : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), P u) :
    ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))), P (1 / t) := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
  refine measure_mono_null ?_ (volume_preimage_one_div_Ioi_eq_zero h)
  intro t ⟨htP, ht1⟩
  have ht0 : 0 < t := zero_lt_one.trans ht1
  exact ⟨ht1, htP, div_pos zero_lt_one ht0, (div_lt_one ht0).mpr ht1⟩

/-- **Sharp almost-everywhere scaling and translation theorem on $(0, 1)$**: for every $\beta > 1$
and every nowhere dense subset $A \subseteq [0, 1)$ forward invariant under `betaMap β`, Lebesgue
almost every $t \in (0, 1)$ simultaneously has a dense $\beta$-orbit
$\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ in $[0, 1)$ and maps $A \setminus \{0\}$ into the
irrationals under $x \mapsto t x$ and $x \mapsto x / t$, as well as $A$ under
$x \mapsto x \pm t$. -/
theorem ae_restrict_Ioo_beta_mul_div_subset_irrational {β : ℝ} (hβ : 1 < β) {A : Set ℝ}
    (hA_sub : A ⊆ Ico (0 : ℝ) 1) (hA_nd : IsNowhereDense A)
    (hA_inv : MapsTo (betaMap β) A A) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      DenseRange (fun k : ℕ ↦
        (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
          Ico (0 : ℝ) 1)) ∧
      ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
      ((· / t) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
      ((· - t) '' A) ⊆ {y : ℝ | Irrational y} ∧
      ((· + t) '' A) ⊆ {y : ℝ | Irrational y} := by
  have hA_null : volume A = 0 :=
    volume_eq_zero_of_isNowhereDense_of_mapsTo_betaMap hβ hA_sub hA_nd hA_inv
  filter_upwards [ae_restrict_Ioo_denseRange_fract_pow_mul hβ,
    ae_restrict_Ioo_irrational_scalings_of_volume_eq_zero hA_null] with t hdense hirr
  exact ⟨hdense, hirr.1, hirr.2.1, hirr.2.2.1, hirr.2.2.2⟩

/-- **Sharp almost-everywhere reciprocal scaling theorem on $(1, \infty)$**: for every $\beta > 1$
and every nowhere dense subset $A \subseteq [0, 1)$ forward invariant under `betaMap β`, Lebesgue
almost every $t \in (1, \infty)$ simultaneously has a dense $\beta$-orbit
$\{\mathrm{fract}(\beta^k (1 / t)) : k \ge 0\}$ in $[0, 1)$ and maps $A \setminus \{0\}$ into the
irrationals under both $x \mapsto (1 / t) x$ and $x \mapsto t x$. -/
theorem ae_restrict_Ioi_beta_inv_mul_subset_irrational {β : ℝ} (hβ : 1 < β) {A : Set ℝ}
    (hA_sub : A ⊆ Ico (0 : ℝ) 1) (hA_nd : IsNowhereDense A)
    (hA_inv : MapsTo (betaMap β) A A) :
    ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      DenseRange (fun k : ℕ ↦
        (⟨Int.fract (β ^ k * (1 / t)), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
          Ico (0 : ℝ) 1)) ∧
      (((1 / t) * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
      ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} := by
  have hae := ae_restrict_Ioi_one_div_of_ae_restrict_Ioo
    (ae_restrict_Ioo_beta_mul_div_subset_irrational hβ hA_sub hA_nd hA_inv)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht ht1
  have ht_ne : t ≠ 0 := (zero_lt_one.trans ht1).ne'
  refine ⟨ht.1, ht.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have heq : t * x = x / (1 / t) := by field_simp [ht_ne]
  rw [heq]
  exact ht.2.2.1 ⟨x, hx, rfl⟩

private lemma uncountable_image_mul_of_ne_zero {S : Set ℝ} (hS : ¬ S.Countable) {c : ℝ}
    (hc : c ≠ 0) : ¬ ((c * ·) '' S).Countable := fun hcnt ↦ by
  refine hS ((hcnt.image (c⁻¹ * ·)).mono ?_)
  intro x hx
  exact ⟨c * x, ⟨x, hx, rfl⟩, inv_mul_cancel_left₀ hc x⟩

/-- For $\beta_* < \beta < 2$, the truncated univoque set
$A = U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ is uncountable, nowhere dense, and forward
invariant under `betaMap β`, and for Lebesgue almost every $t \in (0, 1)$, the $\beta$-orbit
$\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ is dense in $[0, 1)$ while both rescalings
$(t \cdot) '' (A \setminus \{0\})$ and $((1 / t) \cdot) '' (A \setminus \{0\})$ are uncountable sets
consisting solely of irrational numbers. -/
theorem ae_restrict_Ioo_univoqueSet_inter_Icc_mul_div_subset_irrational {β : ℝ}
    (hβ₁ : komornikLoretiConst < β) (hβ₂ : β < 2) :
    let A := univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1
    ¬ A.Countable ∧ IsNowhereDense A ∧ MapsTo (betaMap β) A A ∧
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        DenseRange (fun k : ℕ ↦
          (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Ico (0 : ℝ) 1)) ∧
        ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
        (((1 / t) * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
        ¬ ((t * ·) '' (A \ {0})).Countable ∧
        ¬ (((1 / t) * ·) '' (A \ {0})).Countable := by
  have h1lt : 1 < β := one_lt_komornikLoretiConst.trans hβ₁
  let A : Set ℝ := univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1
  have hA_unc : ¬ A.Countable := uncountable_univoqueSet_inter_Icc hβ₁ hβ₂
  have hA0_unc : ¬ (A \ {0}).Countable := fun hcnt ↦ by
    refine hA_unc ((hcnt.union (countable_singleton 0)).mono ?_)
    intro x hx
    exact (em (x = 0)).elim (fun h0 ↦ Or.inr (mem_singleton_iff.mpr h0)) fun h0 ↦ Or.inl ⟨hx, h0⟩
  have hA_nd : IsNowhereDense A := (isNowhereDense_univoqueSet h1lt hβ₂).mono inter_subset_left
  have hA_inv : MapsTo (betaMap β) A A := mapsTo_betaMap_univoqueSet_inter_Icc_of_lt_two h1lt hβ₂
  have hA_null : volume A = 0 := volume_univoqueSet_inter_Icc_eq_zero h1lt hβ₂
  refine ⟨hA_unc, hA_nd, hA_inv, ?_⟩
  filter_upwards [ae_restrict_Ioo_denseRange_fract_pow_mul h1lt,
    ae_restrict_Ioo_irrational_scalings_of_volume_eq_zero hA_null,
    ae_restrict_mem measurableSet_Ioo] with t hdense hirr ht
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hinv_img : ((1 / t) * ·) '' (A \ {0}) = (· / t) '' (A \ {0}) := by
    ext y; simp [div_eq_inv_mul]
  exact ⟨hdense, hirr.1, hinv_img ▸ hirr.2.1, uncountable_image_mul_of_ne_zero hA0_unc ht_ne,
    uncountable_image_mul_of_ne_zero hA0_unc (one_div_ne_zero ht_ne)⟩

/-- For $\beta_* < \beta < 2$, the truncated univoque set
$A = U_\beta \cap [(2 - \beta) / (\beta - 1), 1]$ is uncountable, nowhere dense, and forward
invariant under `betaMap β`, and there exists $t \in (0, 1)$ with dense $\beta$-orbit
$\{\mathrm{fract}(\beta^k t) : k \ge 0\}$ in $[0, 1)$ such that both
$(t \cdot) '' (A \setminus \{0\})$ and $((1 / t) \cdot) '' (A \setminus \{0\})$ are uncountable
subsets of $\mathbb{R} \setminus \mathbb{Q}$. -/
theorem exists_univoqueSet_inter_Icc_mul_and_div_subset_irrational {β : ℝ}
    (hβ₁ : komornikLoretiConst < β) (hβ₂ : β < 2) :
    let A := univoqueSet β ∩ Icc ((2 - β) / (β - 1)) 1
    ¬ A.Countable ∧ IsNowhereDense A ∧ MapsTo (betaMap β) A A ∧
      ∃ t ∈ Ioo (0 : ℝ) 1,
        DenseRange (fun k : ℕ ↦
          (⟨Int.fract (β ^ k * t), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
            Ico (0 : ℝ) 1)) ∧
        ((t * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
        (((1 / t) * ·) '' (A \ {0})) ⊆ {y : ℝ | Irrational y} ∧
        ¬ ((t * ·) '' (A \ {0})).Countable ∧
        ¬ (((1 / t) * ·) '' (A \ {0})).Countable := by
  obtain ⟨hA_unc, hA_nd, hA_inv, hae⟩ :=
    ae_restrict_Ioo_univoqueSet_inter_Icc_mul_div_subset_irrational hβ₁ hβ₂
  have hne : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    have h1 : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h1; norm_num at h1
  have : NeBot (ae (volume.restrict (Ioo (0 : ℝ) 1))) := ae_neBot.mpr hne
  obtain ⟨t, htI, htP⟩ := ((ae_restrict_mem measurableSet_Ioo).and hae).exists
  exact ⟨hA_unc, hA_nd, hA_inv, t, htI, htP⟩

end RepairedScalingAndUnivoque

end Papers.arxiv_2103_12914
