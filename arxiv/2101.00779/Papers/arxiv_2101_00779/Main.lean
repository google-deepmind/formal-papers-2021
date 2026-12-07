module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matija Bucić and Amir Khamseh,
"The (t-1)-chromatic Ramsey number for paths", arXiv:2101.00779 (v2),
https://arxiv.org/abs/2101.00779. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2101_00779.Defs

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2101_00779.LowerBound
import Papers.arxiv_2101_00779.UpperBound
import Papers.arxiv_2101_00779.UpperBoundReductions

/-!
# Exact Symmetric and Asymmetric $(t-1)$-Chromatic Ramsey Numbers for Paths

This module combines the lower-bound construction (`Papers.arxiv_2101_00779.LowerBound`) and the
inductive cycle-extension and maximum-degree rotation upper bound
(`Papers.arxiv_2101_00779.UpperBound`) to prove the main asymmetric and symmetric path chromatic
Ramsey theorems from Matija Bucić and Amir Khamseh, *The $(t-1)$-chromatic Ramsey number for paths*
(`arXiv:2101.00779v2`).

For $t \ge 3$ and sorted path orders $2 \le \ell_1 \le \dots \le \ell_t$, the asymmetric
$(t-1)$-chromatic Ramsey number
$p(\ell_1, \dots, \ell_t) = R_{t-1}^t(P_{\ell_1}, \dots, P_{\ell_t})$
(`Papers.arxiv_2101_00779.pathChromaticRamsey`) satisfies the exact dichotomy
$$p(\ell_1, \dots, \ell_t) = \begin{cases}
  \left\lfloor \dfrac{\sum_{i=0}^{t-1} 2^i \ell_{i+1} - 2}{2^t - 2} \right\rfloor
    & \text{if } \ell_t < p(\ell_1, \dots, \ell_{t-1}), \\
  p(\ell_1, \dots, \ell_{t-1}) & \text{otherwise}
\end{cases}$$
(`Papers.arxiv_2101_00779.pathChromaticRamsey_eq_ite_pathRamseyBound`,
`Papers.arxiv_2101_00779.pathChromaticRamsey_eq`).
Specializing to constant path lengths $\ell_1 = \dots = \ell_t = \ell \ge 2$ for all $t \ge 2$
yields the exact symmetric formula
$$R_{t-1}^t(P_\ell) = \ell + \left\lfloor \frac{\ell - 2}{2^t - 2} \right\rfloor$$
(`Papers.arxiv_2101_00779.pathChromaticRamsey_const`,
`Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph`),
its color-avoiding Hamilton-path regime on $K_n$ for $2 \le n < 2^t$ together with the threshold
jump $R_{t-1}^t(P_{2^t}) = 2^t + 1$, and concrete evaluations witnessing both branches of the
asymmetric formula, exact sharpness of $R_2^3(P_8) = 9$, and joint cycle/maximum-degree forcing
hypotheses.

## Main declarations

- `Papers.arxiv_2101_00779.pathChromaticRamsey_eq_ite_pathRamseyBound`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_eq`:
  exact formula for $p(\ell_1, \dots, \ell_t)$ for $t \ge 3$ and $2 \le \ell_1 \le \dots \le \ell_t$
  in both `pathRamseyBound` and explicit weighted-sum floor forms.
- `Papers.arxiv_2101_00779.pathChromaticRamsey_const`,
  `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph`:
  exact diagonal formula $p(\ell, \dots, \ell) = R_{t-1}^t(P_\ell) = \ell + \lfloor (\ell - 2) /
  (2^t - 2) \rfloor$ for $\ell, t \ge 2$.
- `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph_eq_self_of_lt_two_pow`,
  `Papers.arxiv_2101_00779.isAvoidColorRamsey_top_pathGraph_self_of_lt_two_pow`,
  `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph_two_pow`,
  `Papers.arxiv_2101_00779.not_isAvoidColorRamsey_top_pathGraph_two_pow`,
  `Papers.arxiv_2101_00779.not_isChromaticRamsey_top_sub_one_pathGraph_two_pow`:
  color-avoiding Hamilton-path regime $R_{t-1}^t(P_n) = n$ for $2 \le n < 2^t$, first jump
  $R_{t-1}^t(P_{2^t}) = 2^t + 1$, and boundary counterexample at $n = 2^t$.
- `Papers.arxiv_2101_00779.pathChromaticRamsey_six_eight`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_six_eight_eight`,
  `Papers.arxiv_2101_00779.exists_nontrivial_active_asymmetric_witness`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_four_five_six`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_four_five_six_six`,
  `Papers.arxiv_2101_00779.exists_nontrivial_stabilizing_asymmetric_witness`,
  `Papers.arxiv_2101_00779.chromaticRamseyNumber_two_three_pathGraph_eight`,
  `Papers.arxiv_2101_00779.isChromaticRamsey_top_fin_nine_pathGraph_eight`,
  `Papers.arxiv_2101_00779.not_isChromaticRamsey_top_fin_eight_pathGraph_eight`,
  `Papers.arxiv_2101_00779.exists_nontrivial_cycle_and_max_degree_witness`:
  concrete non-degenerate evaluations witnessing the active (`if`) branch, the stabilizing (`else`)
  branch, exact threshold sharpness of $R_2^3(P_8) = 9$, and joint satisfaction of the cycle and
  maximum-degree rotation forcing hypotheses.

## Source correspondence

Source file: `main.tex` (`arXiv:2101.00779v2`):

- Section 1, Theorem 1.1:
  `Papers.arxiv_2101_00779.pathChromaticRamsey_const`,
  `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph`,
  `Papers.arxiv_2101_00779.chromaticRamseyNumber_two_three_pathGraph_eight`,
  `Papers.arxiv_2101_00779.isChromaticRamsey_top_fin_nine_pathGraph_eight`,
  `Papers.arxiv_2101_00779.not_isChromaticRamsey_top_fin_eight_pathGraph_eight`.
- Section 3, Theorem 3.1:
  `Papers.arxiv_2101_00779.pathChromaticRamsey_eq_ite_pathRamseyBound`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_eq`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_six_eight`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_six_eight_eight`,
  `Papers.arxiv_2101_00779.exists_nontrivial_active_asymmetric_witness`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_four_five_six`,
  `Papers.arxiv_2101_00779.pathChromaticRamsey_four_five_six_six`,
  `Papers.arxiv_2101_00779.exists_nontrivial_stabilizing_asymmetric_witness`,
  `Papers.arxiv_2101_00779.exists_nontrivial_cycle_and_max_degree_witness`.
- Section 4 (`main.tex`, line 740, color-avoiding Hamilton-path regime):
  `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph_eq_self_of_lt_two_pow`,
  `Papers.arxiv_2101_00779.isAvoidColorRamsey_top_pathGraph_self_of_lt_two_pow`,
  `Papers.arxiv_2101_00779.chromaticRamseyNumber_sub_one_pathGraph_two_pow`,
  `Papers.arxiv_2101_00779.not_isAvoidColorRamsey_top_pathGraph_two_pow`,
  `Papers.arxiv_2101_00779.not_isChromaticRamsey_top_sub_one_pathGraph_two_pow`.

## Formalization notes

- Section 4 (`main.tex`, line 740, `arXiv:2101.00779v2`) remarks in prose that if $n \le 2^t$ then
  every $t$-colouring of $K_n$ contains a Hamilton path avoiding some colour. By the paper's main
  formula $R_{t-1}^t(P_\ell) = \ell + \lfloor (\ell - 2) / (2^t - 2) \rfloor$, at the boundary
  $n = 2^t$ ($t \ge 2$) one has $R_{t-1}^t(P_{2^t}) = 2^t + 1 > 2^t$, so $K_{2^t}$ admits a
  $t$-edge-labeling with no colour-avoiding Hamilton path
  (`Papers.arxiv_2101_00779.not_isAvoidColorRamsey_top_pathGraph_two_pow`,
  `Papers.arxiv_2101_00779.not_isChromaticRamsey_top_sub_one_pathGraph_two_pow`); the sharp range
  is $2 \le n < 2^t$
  (`Papers.arxiv_2101_00779.isAvoidColorRamsey_top_pathGraph_self_of_lt_two_pow`).
  See `Papers/arxiv_2101_00779/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_00779

open SimpleGraph

/-! ### 1. Exact Asymmetric Formula -/

/-- Exact asymmetric `(t - 1)`-chromatic path Ramsey formula (`pathRamseyBound` form): for `3 ≤ t`
and any monotone path-length tuple `ℓ : Fin t → ℕ` with `2 ≤ ℓ i` for all `i`,
`pathChromaticRamsey ℓ` equals `pathRamseyBound ℓ` if `ℓ_{t-1}` is strictly smaller than the prefix
Ramsey number `pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE _ i))`, and otherwise
equals that prefix Ramsey number. -/
theorem pathChromaticRamsey_eq_ite_pathRamseyBound {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ) :
    pathChromaticRamsey ℓ =
      if ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
          pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) then
        pathRamseyBound ℓ
      else
        pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) := by
  split_ifs with hlt
  · exact le_antisymm (pathChromaticRamsey_le_pathRamseyBound ht h₂ hmono hlt)
      (pathRamseyBound_le_pathChromaticRamsey ht h₂ hmono hlt)
  · exact pathChromaticRamsey_eq_prefix_of_ge ht h₂ (not_lt.mp hlt)

/-- Exact asymmetric `(t - 1)`-chromatic path Ramsey formula (explicit weighted-sum floor form):
for `3 ≤ t` and any monotone tuple `ℓ : Fin t → ℕ` with `2 ≤ ℓ i` for all `i`,
`pathChromaticRamsey ℓ` equals `((∑ i : Fin t, 2 ^ i.val * ℓ i) - 2) / (2 ^ t - 2)` when `ℓ_{t-1}`
is strictly smaller than the `(t - 1)`-prefix Ramsey number, and equals that prefix Ramsey number
otherwise. -/
theorem pathChromaticRamsey_eq {t : ℕ} (ht : 3 ≤ t) {ℓ : Fin t → ℕ}
    (h₂ : ∀ i, 2 ≤ ℓ i) (hmono : Monotone ℓ) :
    pathChromaticRamsey ℓ =
      if ℓ ⟨t - 1, Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.zero_lt_one⟩ <
          pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) then
        ((∑ i : Fin t, 2 ^ i.val * ℓ i) - 2) / (2 ^ t - 2)
      else
        pathChromaticRamsey (fun i : Fin (t - 1) ↦ ℓ (Fin.castLE (Nat.sub_le t 1) i)) := by
  rw [pathChromaticRamsey_eq_ite_pathRamseyBound ht h₂ hmono, pathRamseyBound_def]

/-! ### 2. Exact Symmetric Formula for $R_{t-1}^t(P_\ell)$ -/

/-- Exact diagonal path chromatic Ramsey formula: for `2 ≤ l` and `2 ≤ t`,
`pathChromaticRamsey (fun _ : Fin t ↦ l) = l + (l - 2) / (2 ^ t - 2)`. -/
theorem pathChromaticRamsey_const {l t : ℕ} (hl : 2 ≤ l) (ht : 2 ≤ t) :
    pathChromaticRamsey (fun _ : Fin t ↦ l) = l + (l - 2) / (2 ^ t - 2) := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [pathChromaticRamsey_fin_two hl le_rfl,
      ← pathRamseyBound_fin_two (ℓ := fun _ : Fin 2 ↦ l) hl, pathRamseyBound_const le_rfl hl]
  | succ t ht ih =>
    rw [pathChromaticRamsey_eq_ite_pathRamseyBound (by omega) (fun _ ↦ hl) monotone_const]
    change (if l < pathChromaticRamsey (fun _ : Fin t ↦ l) then
        pathRamseyBound (fun _ : Fin (t + 1) ↦ l)
      else
        pathChromaticRamsey (fun _ : Fin t ↦ l)) = l + (l - 2) / (2 ^ (t + 1) - 2)
    simp only [ih]
    set q : ℕ := (l - 2) / (2 ^ t - 2)
    split_ifs with hlt
    · exact pathRamseyBound_const (by omega) hl
    · have hpow : 4 ≤ 2 ^ t :=
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ t := Nat.pow_le_pow_right zero_lt_two ht
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hlt (Nat.lt_add_of_pos_right hpos)
      have hlt_pow : l - 2 < 2 ^ t - 2 := by
        by_contra! hge
        have hpos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hge)
        rw [hq0] at hpos
        omega
      have hpow_succ : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right zero_lt_two (Nat.le_succ t)
      have hdiv_succ0 : (l - 2) / (2 ^ (t + 1) - 2) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hq0, hdiv_succ0]

/-- Exact `(t - 1)`-chromatic Ramsey number for paths: for `2 ≤ l` and `2 ≤ t`,
`chromaticRamseyNumber (t - 1) t (pathGraph l) = l + (l - 2) / (2 ^ t - 2)`. -/
theorem chromaticRamseyNumber_sub_one_pathGraph {l t : ℕ} (hl : 2 ≤ l) (ht : 2 ≤ t) :
    chromaticRamseyNumber (t - 1) t (pathGraph l) = l + (l - 2) / (2 ^ t - 2) := by
  rw [chromaticRamseyNumber_sub_one_eq_chromaticRamseySubOne (by omega), ← pathChromaticRamsey_def,
    pathChromaticRamsey_const hl ht]

/-! ### 3. Hamilton-Path Regime and Concrete Non-Degenerate Witnesses -/

/-- Whenever `2 ≤ l < 2 ^ t` and `2 ≤ t`, the `(t - 1)`-chromatic `t`-color Ramsey number of
`pathGraph l` equals `l`. -/
theorem chromaticRamseyNumber_sub_one_pathGraph_eq_self_of_lt_two_pow {l t : ℕ}
    (hl : 2 ≤ l) (ht : 2 ≤ t) (hlt : l < 2 ^ t) :
    chromaticRamseyNumber (t - 1) t (pathGraph l) = l := by
  rw [chromaticRamseyNumber_sub_one_pathGraph hl ht]
  have hdiv : (l - 2) / (2 ^ t - 2) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Color-avoiding Hamilton-path theorem on complete graphs: for `2 ≤ n < 2 ^ t` and `2 ≤ t`, every
`Fin t`-edge-labeling of `⊤ : SimpleGraph (Fin n)` admits a spanning path `pathGraph n` avoiding
some color. -/
theorem isAvoidColorRamsey_top_pathGraph_self_of_lt_two_pow {n t : ℕ}
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hlt : n < 2 ^ t) :
    (⊤ : SimpleGraph (Fin n)).IsAvoidColorRamsey (fun _ : Fin t ↦ pathGraph n) := by
  rw [← pathChromaticRamsey_le_iff (by simp; omega), pathChromaticRamsey_const hn ht]
  have hdiv : (n - 2) / (2 ^ t - 2) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Threshold jump at `l = 2 ^ t`: for `2 ≤ t`,
`chromaticRamseyNumber (t - 1) t (pathGraph (2 ^ t)) = 2 ^ t + 1`. -/
theorem chromaticRamseyNumber_sub_one_pathGraph_two_pow {t : ℕ} (ht : 2 ≤ t) :
    chromaticRamseyNumber (t - 1) t (pathGraph (2 ^ t)) = 2 ^ t + 1 := by
  have hpow : 4 ≤ 2 ^ t :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right zero_lt_two ht
  rw [chromaticRamseyNumber_sub_one_pathGraph (by omega) ht, Nat.div_self (by omega)]

/-- Boundary disproof at `n = 2 ^ t` (`IsAvoidColorRamsey` form): for every `2 ≤ t`, the complete
graph on `2 ^ t` vertices admits a `Fin t`-edge-labeling with no color-avoiding spanning path
`pathGraph (2 ^ t)`. -/
theorem not_isAvoidColorRamsey_top_pathGraph_two_pow {t : ℕ} (ht : 2 ≤ t) :
    ¬ (⊤ : SimpleGraph (Fin (2 ^ t))).IsAvoidColorRamsey (fun _ : Fin t ↦ pathGraph (2 ^ t)) := by
  have hpow : 4 ≤ 2 ^ t :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ t := Nat.pow_le_pow_right zero_lt_two ht
  refine (lt_pathChromaticRamsey_iff (by simp; omega)).mp ?_
  rw [pathChromaticRamsey_const (by omega) ht, Nat.div_self (by omega)]
  omega

/-- Boundary disproof at `n = 2 ^ t` (`IsChromaticRamsey` form): for every `2 ≤ t`, the complete
graph on `2 ^ t` vertices is not `(t - 1, t)`-chromatic Ramsey for `pathGraph (2 ^ t)`. -/
theorem not_isChromaticRamsey_top_sub_one_pathGraph_two_pow {t : ℕ} (ht : 2 ≤ t) :
    ¬ (⊤ : SimpleGraph (Fin (2 ^ t))).IsChromaticRamsey (t - 1) t (pathGraph (2 ^ t)) := by
  refine (lt_chromaticRamseyNumber_iff (by omega)).mp ?_
  change 2 ^ t < chromaticRamseyNumber (t - 1) t (pathGraph (2 ^ t))
  rw [chromaticRamseyNumber_sub_one_pathGraph_two_pow ht]
  omega

/-- Two-color benchmark evaluation `p(6, 8) = 10`. -/
theorem pathChromaticRamsey_six_eight : pathChromaticRamsey ![6, 8] = 10 := by
  rw [pathChromaticRamsey_pair (by decide) (by decide)]

/-- Active-branch three-color asymmetric evaluation `p(6, 8, 8) = 8` (`8 < p(6, 8) = 10`). -/
theorem pathChromaticRamsey_six_eight_eight : pathChromaticRamsey ![6, 8, 8] = 8 := by
  have h₂ : ∀ i : Fin 3, 2 ≤ (![6, 8, 8] : Fin 3 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hmono : Monotone (![6, 8, 8] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hpre : (fun i : Fin (3 - 1) ↦ (![6, 8, 8] : Fin 3 → ℕ) (Fin.castLE (Nat.sub_le 3 1) i)) =
      ![6, 8] := by
    funext i; fin_cases i <;> rfl
  rw [pathChromaticRamsey_eq_ite_pathRamseyBound (by decide) h₂ hmono, hpre,
    pathChromaticRamsey_six_eight]
  have hcond : (![6, 8, 8] : Fin 3 → ℕ) ⟨2, by decide⟩ < 10 := by decide
  simp only [hcond, ↓reduceIte, pathRamseyBound_def, Fin.sum_univ_three]
  decide

/-- Concrete non-degenerate witness for the active (`if`) branch of the asymmetric path chromatic
Ramsey formula on `Fin 3` (`ℓ = ![6, 8, 8]`). -/
theorem exists_nontrivial_active_asymmetric_witness :
    ∃ ℓ : Fin 3 → ℕ,
      (∀ i, 2 ≤ ℓ i) ∧ Monotone ℓ ∧ ℓ 0 < ℓ 1 ∧
        ℓ 2 < pathChromaticRamsey (fun i : Fin 2 ↦ ℓ (Fin.castLE (by decide) i)) ∧
        pathChromaticRamsey ℓ = pathRamseyBound ℓ ∧
        pathChromaticRamsey ℓ = 8 := by
  refine ⟨![6, 8, 8], ?_, ?_, by decide, ?_, ?_, pathChromaticRamsey_six_eight_eight⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · have hpre :
        (fun i : Fin 2 ↦ (![6, 8, 8] : Fin 3 → ℕ) (Fin.castLE (by decide) i)) = ![6, 8] := by
      funext i; fin_cases i <;> rfl
    rw [hpre, pathChromaticRamsey_six_eight]
    decide
  · rw [pathChromaticRamsey_six_eight_eight, pathRamseyBound_def, Fin.sum_univ_three]
    decide

/-- Stabilizing three-color asymmetric evaluation `p(4, 5, 6) = 6` (`p(4, 5) = 6 ≤ 6`). -/
theorem pathChromaticRamsey_four_five_six : pathChromaticRamsey ![4, 5, 6] = 6 := by
  have h₂ : ∀ i : Fin 3, 2 ≤ (![4, 5, 6] : Fin 3 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hpre : (fun i : Fin (3 - 1) ↦ (![4, 5, 6] : Fin 3 → ℕ) (Fin.castLE (Nat.sub_le 3 1) i)) =
      ![4, 5] := by
    funext i; fin_cases i <;> rfl
  have hp45 : pathChromaticRamsey ![4, 5] = 6 := by
    rw [pathChromaticRamsey_pair (by decide) (by decide)]
  rw [pathChromaticRamsey_eq_prefix_of_ge (by decide) h₂
    (by rw [hpre, hp45]; decide), hpre, hp45]

/-- Stabilizing four-color asymmetric evaluation `p(4, 5, 6, 6) = 6` (`p(4, 5, 6) = 6 ≤ 6`). -/
theorem pathChromaticRamsey_four_five_six_six : pathChromaticRamsey ![4, 5, 6, 6] = 6 := by
  have h₂ : ∀ i : Fin 4, 2 ≤ (![4, 5, 6, 6] : Fin 4 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hmono : Monotone (![4, 5, 6, 6] : Fin 4 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hpre :
      (fun i : Fin (4 - 1) ↦ (![4, 5, 6, 6] : Fin 4 → ℕ) (Fin.castLE (Nat.sub_le 4 1) i)) =
        ![4, 5, 6] := by
    funext i; fin_cases i <;> rfl
  rw [pathChromaticRamsey_eq_ite_pathRamseyBound (by decide) h₂ hmono, hpre,
    pathChromaticRamsey_four_five_six]
  decide

/-- Concrete non-degenerate witness for the stabilizing (`else`) branch of the asymmetric path
chromatic Ramsey formula on `Fin 4` (`ℓ = ![4, 5, 6, 10]`), where `pathChromaticRamsey ℓ = 6` is
strictly smaller than `pathRamseyBound ℓ = 8`. -/
theorem exists_nontrivial_stabilizing_asymmetric_witness :
    ∃ ℓ : Fin 4 → ℕ,
      (∀ i, 2 ≤ ℓ i) ∧ StrictMono ℓ ∧
        pathChromaticRamsey (fun i : Fin 3 ↦ ℓ (Fin.castLE (by decide) i)) ≤ ℓ 3 ∧
        pathChromaticRamsey ℓ = 6 ∧
        pathChromaticRamsey ℓ < pathRamseyBound ℓ := by
  have h₂ : ∀ i : Fin 4, 2 ≤ (![4, 5, 6, 10] : Fin 4 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hsmono : StrictMono (![4, 5, 6, 10] : Fin 4 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hpre : (fun i : Fin 3 ↦ (![4, 5, 6, 10] : Fin 4 → ℕ) (Fin.castLE (by decide) i)) =
      ![4, 5, 6] := by
    funext i; fin_cases i <;> rfl
  have heval : pathChromaticRamsey ![4, 5, 6, 10] = 6 := by
    rw [pathChromaticRamsey_eq_prefix_of_ge (by decide) h₂, hpre, pathChromaticRamsey_four_five_six]
    rw [hpre, pathChromaticRamsey_four_five_six]
    decide
  refine ⟨![4, 5, 6, 10], h₂, hsmono, ?_, heval, ?_⟩
  · rw [hpre, pathChromaticRamsey_four_five_six]
    decide
  · rw [heval, pathRamseyBound_def, Fin.sum_univ_four]
    decide

/-- Exact evaluation $R_2^3(P_8) = 9$ for the `2`-chromatic `3`-color Ramsey number of the
`8`-vertex path. -/
theorem chromaticRamseyNumber_two_three_pathGraph_eight :
    chromaticRamseyNumber 2 3 (pathGraph 8) = 9 :=
  chromaticRamseyNumber_sub_one_pathGraph_two_pow (t := 3) (by decide)

/-- Positive threshold witness at $R_2^3(P_8) = 9$: every `3`-edge-labeling of `K₉` contains a
`2`-color copy of `P₈`. -/
theorem isChromaticRamsey_top_fin_nine_pathGraph_eight :
    (⊤ : SimpleGraph (Fin 9)).IsChromaticRamsey 2 3 (pathGraph 8) :=
  (chromaticRamseyNumber_le_iff (by decide)).mp
    (le_of_eq chromaticRamseyNumber_two_three_pathGraph_eight)

/-- Negative threshold sharpness witness below $R_2^3(P_8) = 9$: `K₈` is not `(2, 3)`-chromatic
Ramsey for `P₈`. -/
theorem not_isChromaticRamsey_top_fin_eight_pathGraph_eight :
    ¬ (⊤ : SimpleGraph (Fin 8)).IsChromaticRamsey 2 3 (pathGraph 8) := by
  refine (lt_chromaticRamseyNumber_iff (by decide)).mp ?_
  change 8 < chromaticRamseyNumber 2 3 (pathGraph 8)
  rw [chromaticRamseyNumber_two_three_pathGraph_eight]
  decide

/-- Non-degenerate joint witness on `K₈` (`t = 3`, `ℓ = ![6, 8, 8]`, `pathRamseyBound ℓ = 8`)
realizing all three edge colors and simultaneously satisfying every hypothesis of the cycle-forcing
and maximum-degree rotation forcing theorems. -/
theorem exists_nontrivial_cycle_and_max_degree_witness :
    ∃ (ℓ : Fin 3 → ℕ)
      (hlt : ℓ ⟨2, by decide⟩ <
        pathChromaticRamsey (fun i : Fin 2 ↦ ℓ (Fin.castLE (Nat.sub_le 3 1) i)))
      (C : TopEdgeLabeling (Fin (pathRamseyBound ℓ)) (Fin 3))
      (x : Fin (pathRamseyBound ℓ)) (i j : Fin 3),
      (∀ c : Fin 3, 2 ≤ ℓ c) ∧ Monotone ℓ ∧
        (∀ c : Fin 3, ∃ u v : Fin (pathRamseyBound ℓ), ∃ huv : u ≠ v, C.get u v huv = c) ∧
        cycleGraph (ℓ j - 1) ⊑ (C.labelGraph j)ᶜ ∧
        (∀ (y : Fin (pathRamseyBound ℓ)) (c : Fin 3),
          (C.labelGraph c).degree y ≤ (C.labelGraph i).degree x) ∧
        j ≠ i ∧
        pathGraph (ℓ j - 2) ⊑
          ((C.labelGraph j)ᶜ).induce ({x}ᶜ : Set (Fin (pathRamseyBound ℓ))) := by
  classical
  let ℓ : Fin 3 → ℕ := ![6, 8, 8]
  have h₂ : ∀ c : Fin 3, 2 ≤ ℓ c := fun c ↦ by fin_cases c <;> decide
  have hmono : Monotone ℓ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  have hpre : (fun r : Fin 2 ↦ ℓ (Fin.castLE (Nat.sub_le 3 1) r)) = ![6, 8] := by
    funext r; fin_cases r <;> rfl
  have hlt : ℓ ⟨2, by decide⟩ <
      pathChromaticRamsey (fun r : Fin 2 ↦ ℓ (Fin.castLE (Nat.sub_le 3 1) r)) := by
    rw [hpre, pathChromaticRamsey_six_eight]
    decide
  have hs : pathRamseyBound ℓ = 8 := by
    rw [pathRamseyBound_def, Fin.sum_univ_three]
    decide
  let fColor : Fin 8 → Fin 8 → Fin 3 := fun u v ↦
    if (u.val = 6 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 6) then 0
    else if (u.val = 5 ∧ v.val = 6) ∨ (u.val = 6 ∧ v.val = 5) then 1
    else 2
  have hfColor_symm : ∀ u v : Fin 8, fColor u v = fColor v u := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> rfl
  let C₀ : TopEdgeLabeling (Fin 8) (Fin 3) :=
    EdgeLabeling.mk (fun u v _ ↦ fColor u v) (fun u v _ ↦ hfColor_symm v u)
  have hfColor_get : ∀ {u v : Fin 8} (huv : u ≠ v), C₀.get u v huv = fColor u v := fun _ ↦ rfl
  have hcyc₀ : cycleGraph 5 ⊑ (C₀.labelGraph 0)ᶜ := by
    refine ⟨⟨⟨Fin.castLE (by decide), fun {a b} hab ↦ ?_⟩, Fin.castLE_injective (by decide)⟩⟩
    rw [cycleGraph_adj] at hab
    rw [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists]
    refine ⟨?_, fun _ hget ↦ ?_⟩
    · intro hEq
      have hval : (Fin.castLE (by decide : 5 ≤ 8) a).val =
          (Fin.castLE (by decide : 5 ≤ 8) b).val := congrArg Fin.val hEq
      fin_cases a <;> fin_cases b <;> revert hab hval <;> decide
    · rw [hfColor_get] at hget
      fin_cases a <;> fin_cases b <;> simp_all [fColor]
  have hdeg₀ : ∀ (y : Fin 8) (c : Fin 3),
      (C₀.labelGraph c).degree y ≤ (C₀.labelGraph 2).degree 0 := by
    intro y c
    have hle : (C₀.labelGraph c).degree y ≤ 7 := by
      have hsub : (C₀.labelGraph c).neighborFinset y ⊆ Finset.univ.erase y := fun w hw ↦
        Finset.mem_erase.mpr
          ⟨((C₀.labelGraph c).ne_of_adj ((mem_neighborFinset _ _ _).mp hw)).symm, Finset.mem_univ w⟩
      have hcard := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have h0 : (C₀.labelGraph 2).degree 0 = 7 := by
      have hsub : Finset.univ.erase (0 : Fin 8) ⊆ (C₀.labelGraph 2).neighborFinset 0 := by
        intro w hw
        rw [mem_neighborFinset, TopEdgeLabeling.labelGraph_adj]
        have hne : (0 : Fin 8) ≠ w := (Finset.mem_erase.mp hw).1.symm
        refine ⟨hne, ?_⟩
        rw [hfColor_get]
        fin_cases w <;> simp_all [fColor]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        card_neighborFinset_eq_degree] at hcard
      have hsub0 : (C₀.labelGraph 2).neighborFinset 0 ⊆ Finset.univ.erase (0 : Fin 8) := fun w hw ↦
        Finset.mem_erase.mpr
          ⟨((C₀.labelGraph 2).ne_of_adj ((mem_neighborFinset _ _ _).mp hw)).symm, Finset.mem_univ w⟩
      have hle0 := Finset.card_le_card hsub0
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hle0
      omega
    omega
  have hpath₀ :
      pathGraph 4 ⊑ ((C₀.labelGraph 0)ᶜ).induce ({(0 : Fin 8)}ᶜ : Set (Fin 8)) := by
    refine ⟨⟨⟨fun a ↦ ⟨⟨a.val + 1, by omega⟩, fun hEq ↦ by
      have hval := congrArg Fin.val hEq; dsimp at hval; omega⟩, fun {a b} hab ↦ ?_⟩,
      fun a b hab ↦ ?_⟩⟩
    · rw [pathGraph_adj] at hab
      change ((C₀.labelGraph 0)ᶜ).Adj ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩
      rw [compl_adj, TopEdgeLabeling.labelGraph_adj, not_exists]
      refine ⟨?_, fun _ hget ↦ ?_⟩
      · intro hEq
        have hval := congrArg Fin.val hEq
        dsimp at hval
        fin_cases a <;> fin_cases b <;> revert hab hval <;> decide
      · rw [hfColor_get] at hget
        fin_cases a <;> fin_cases b <;> simp_all [fColor]
    · have hval := congrArg (fun v : ({(0 : Fin 8)}ᶜ : Set (Fin 8)) ↦ v.1.val) hab
      dsimp at hval
      exact Fin.ext (by omega)
  let e : Fin 8 ≃ Fin (pathRamseyBound ℓ) := Fin.castOrderIso hs.symm
  let C : TopEdgeLabeling (Fin (pathRamseyBound ℓ)) (Fin 3) := C₀.pullback e.symm.toEmbedding
  have he_get : ∀ {u v : Fin 8} (huv : u ≠ v),
      C.get (e u) (e v) (e.injective.ne huv) = C₀.get u v huv := fun {u v} huv ↦ by
    change C₀.get (e.symm (e u)) (e.symm (e v)) _ = C₀.get u v huv
    simp only [Equiv.symm_apply_apply]
  let he_iso : ∀ c : Fin 3, C₀.labelGraph c ≃g C.labelGraph c := fun c ↦
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        simp only [TopEdgeLabeling.labelGraph_adj]
        refine ⟨fun ⟨hne, h⟩ ↦ ⟨e.injective.ne_iff.mp hne, ?_⟩,
          fun ⟨hne, h⟩ ↦ ⟨e.injective.ne hne, (he_get hne).trans h⟩⟩
        have huv : u ≠ v := e.injective.ne_iff.mp hne
        exact (he_get huv).symm.trans h }
  let he_compl : ((C₀.labelGraph 0)ᶜ) ≃g ((C.labelGraph 0)ᶜ) :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        simp only [compl_adj]
        have hiff : (C.labelGraph 0).Adj (e u) (e v) ↔ (C₀.labelGraph 0).Adj u v :=
          (he_iso 0).map_rel_iff
        exact and_congr e.injective.ne_iff (not_congr hiff) }
  refine ⟨ℓ, hlt, C, e 0, 2, 0, h₂, hmono, ?_, ?_, ?_, by decide, ?_⟩
  · intro c
    fin_cases c
    · refine ⟨e 6, e 7, e.injective.ne (by decide), (he_get (by decide)).trans ?_⟩
      rw [hfColor_get]; decide
    · refine ⟨e 5, e 6, e.injective.ne (by decide), (he_get (by decide)).trans ?_⟩
      rw [hfColor_get]; decide
    · refine ⟨e 0, e 1, e.injective.ne (by decide), (he_get (by decide)).trans ?_⟩
      rw [hfColor_get]; decide
  · have hcast : ℓ 0 - 1 = 5 := rfl
    rw [hcast]
    exact hcyc₀.trans he_compl.isContained
  · intro y c
    obtain ⟨y', rfl⟩ := e.surjective y
    have hc_deg : (C.labelGraph c).degree (e y') = (C₀.labelGraph c).degree y' :=
      (he_iso c).degree_eq y'
    have h2_deg : (C.labelGraph 2).degree (e 0) = (C₀.labelGraph 2).degree 0 :=
      (he_iso 2).degree_eq 0
    change (C.labelGraph c).degree (e y') ≤ (C.labelGraph 2).degree (e 0)
    rw [hc_deg, h2_deg]
    exact hdeg₀ y' c
  · have hcast : ℓ 0 - 2 = 4 := rfl
    rw [hcast]
    refine hpath₀.trans ⟨⟨⟨fun v ↦ ⟨e v.1, fun hEq ↦ v.2 (e.injective hEq)⟩,
      fun {u v} huv ↦ ?_⟩, fun u v hEq ↦ Subtype.ext (e.injective (congrArg Subtype.val hEq))⟩⟩
    change ((C.labelGraph 0)ᶜ).Adj (e u.1) (e v.1)
    exact (he_compl.map_rel_iff (a := u.1) (b := v.1)).mpr huv

end Papers.arxiv_2101_00779

end
