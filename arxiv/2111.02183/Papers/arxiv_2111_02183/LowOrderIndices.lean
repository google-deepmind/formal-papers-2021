module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rafael M. Antalan, Jerwin G. De Leon,
   Regine P. Dominguez, "On $k$-dprime Divisor Function Graph", arXiv:2111.02183,
   https://arxiv.org/abs/2111.02183. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02183.LayerSums

import Mathlib.Analysis.Real.Sqrt

/-!
# Low-Order Topological Indices of $\Gamma_3$, $\Gamma_4$, and $\Gamma_5$

This module formalizes (under standard Lean axioms) the exact closed-form evaluations of the
Balaban index $J$, degree distance index $DD$, Gutman index $\mathrm{Gut}$, harmonic index $Hm$,
layer $R$-degrees and first, second, and third $R$-indices $R^1, R^2, R^3$, Randić index $R$,
second Zagreb index $M_2$, and Mostar index $Mo$ for the $k$-dprime divisor function graph
$G_{D(n)}$ (denoted $\Gamma_k$) at $k = 3, 4, 5$, together with concrete evaluations for
$n = 30, 210, 2310$, following compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`) Section 4
(lines 618–914).

## Main declarations

- **$\Gamma_3$ ($3$-dprime $n$ and $n = 30$)**:
  `Papers.arxiv_2111_02183.balabanIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.degreeDistanceIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.gutmanIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.harmonicIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.rDegree_layer_three`,
  `Papers.arxiv_2111_02183.firstRIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.secondRIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.thirdRIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.randicIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.secondZagrebIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.mostarIndex_divisorFunctionGraph_three`,
  `Papers.arxiv_2111_02183.gamma3_indices_theorem`, and
  `Papers.arxiv_2111_02183.divisorFunctionGraph_thirty_indices`.
- **$\Gamma_4$ ($4$-dprime $n$ and $n = 210$)**: `rDegree_layer_four`, the ten
  `*_divisorFunctionGraph_four` theorems, `gamma4_indices_theorem`, and
  `divisorFunctionGraph_210_indices`.
- **$\Gamma_5$ ($5$-dprime $n$ and $n = 2310$)**: `rDegree_layer_five`, the ten
  `*_divisorFunctionGraph_five` theorems, `gamma5_indices_theorem`, and
  `divisorFunctionGraph_2310_indices`.

## Source correspondence

Corresponds to compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`), Section 4 (lines 618–914):
- First theorem of Section 4 ($\Gamma_3$, lines 618–662, proof lines 679–735):
  `gamma3_indices_theorem` and its individual component theorems.
- Second theorem of Section 4 ($\Gamma_4$, lines 737–783, proof lines 785–829):
  `gamma4_indices_theorem` and its individual component theorems.
- Third theorem of Section 4 ($\Gamma_5$, lines 831–876, proof lines 878–914):
  `gamma5_indices_theorem` and its individual component theorems.

## Formalization Notes

Several arithmetic and copy-paste slips in `CLSUResearch.tex` (`arXiv:2111.02183v2`) Section 4
are repaired to their exact values on genuine $k$-dprime divisor function graphs:
- **$R^2(\Gamma_3)$ and $R^3(\Gamma_3)$ (lines 642, 646, 722–723, 731–732)**: Source lines 722
  and 731 count $5$ degree-$4$ neighbors per degree-$4$ vertex instead of $4 - 2 = 2$ (whereas
  line 690 counts $2$ correctly), yielding $s^2 + 12st + 15t^2$ and $14s + 42t$. The exact
  values on $\Gamma_3$ (e.g. $n = 30$) are $s^2 + 12st + 6t^2$ and $14s + 24t$.
- **$DD(\Gamma_4)$, $\mathrm{Gut}(\Gamma_4)$, and $M_2(\Gamma_4)$ (lines 746, 750, 776, 826)**:
  Source states $DD(\Gamma_4) = 3712$, $\mathrm{Gut}(\Gamma_4) = 10557$ (and writes $3712$ on
  proof line 826, though its own sum on lines 823–825 equals $10577$), and $M_2(\Gamma_4) = 3993$.
  The exact values on $\Gamma_4$ (e.g. $n = 210$) are $DD(\Gamma_4) = 2722$,
  $\mathrm{Gut}(\Gamma_4) = 10577$, and $M_2(\Gamma_4) = 5145$.
- **$\Gamma_4$ $R$-degrees and $R^2(\Gamma_4), R^3(\Gamma_4)$ (lines 762, 766, 769)**: Source
  line 769 pastes the $\Gamma_5$ formulas for $s, t$ and omits $w$, and lines 762, 766 state
  $R^2(\Gamma_4) = s^2 + 16st + 6sw + 15t^2 + 24tw$ and $R^3(\Gamma_4) = 24s + 70t + 30w$. The
  exact $\Gamma_4$ layer $R$-degrees are $s = 15 \cdot 8^8 \cdot 6^6 + 115$,
  $t = 15^2 \cdot 8^7 \cdot 6^6 + 122$, $w = 15^2 \cdot 8^8 \cdot 6^5 + 124$, with
  $R^2(\Gamma_4) = s^2 + 16st + 12sw + 12t^2 + 24tw$ and $R^3(\Gamma_4) = 30s + 64t + 36w$.
- **$R^2(\Gamma_5)$, $R^3(\Gamma_5)$, $M_2(\Gamma_5)$ label, and $Mo(\Gamma_5)$ (lines 855, 859,
  869, 873)**: Source lines 855 and 859 count $30$ instead of $40$ $\{s, w\}$-edges, giving
  $30sw$ in $R^2(\Gamma_5)$ and $52s + 160t + 190w$ for $R^3(\Gamma_5)$; line 869 mislabels
  $M_2(\Gamma_5) = 47401$ as $M_2(\Gamma_4)$; and line 873 states $Mo(\Gamma_5) = 1720$. The
  exact values on $\Gamma_5$ (e.g. $n = 2310$) are
  $R^2(\Gamma_5) = s^2 + 20st + 40sw + 20t^2 + 100tw + 30w^2$,
  $R^3(\Gamma_5) = 62s + 160t + 200w$, $M_2(\Gamma_5) = 47401$, and $Mo(\Gamma_5) = 1740$.
-/

public section

namespace Papers.arxiv_2111_02183

open Finset
open scoped ArithmeticFunction.omega Finset

/-! ### 1. Finite Layer-Sum and Square-Root Helpers -/

section Helpers

private lemma sum_range_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.range 4, f j = f 0 + f 1 + f 2 + f 3 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_assoc]

private lemma sum_range_five {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.range 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_assoc]

private lemma sum_range_six {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.range 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_assoc]

private lemma prod_range_four {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.range 4, f j = f 0 * f 1 * f 2 * f 3 := by
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, mul_assoc]

private lemma prod_range_five {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.range 5, f j = f 0 * f 1 * f 2 * f 3 * f 4 := by
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, mul_assoc]

private lemma prod_range_six {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.range 6, f j = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, mul_assoc]

private lemma double_sum_three {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.Ioc i 3, g i j =
      g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3 := by
  have hI : Finset.Ioc 0 3 = {1, 2, 3} ∧ Finset.Ioc 1 3 = {2, 3} ∧
      Finset.Ioc 2 3 = {3} ∧ Finset.Ioc 3 3 = ∅ := by decide
  rcases hI with ⟨h0, h1, h2, h3⟩
  rw [sum_range_four, h0, h1, h2, h3]
  simp [add_assoc]

private lemma double_sum_four {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.Ioc i 4, g i j =
      g 0 1 + g 0 2 + g 0 3 + g 0 4 + g 1 2 + g 1 3 + g 1 4 + g 2 3 + g 2 4 + g 3 4 := by
  have hI : Finset.Ioc 0 4 = {1, 2, 3, 4} ∧ Finset.Ioc 1 4 = {2, 3, 4} ∧
      Finset.Ioc 2 4 = {3, 4} ∧ Finset.Ioc 3 4 = {4} ∧ Finset.Ioc 4 4 = ∅ := by decide
  rcases hI with ⟨h0, h1, h2, h3, h4⟩
  rw [sum_range_five, h0, h1, h2, h3, h4]
  simp [add_assoc]

private lemma double_sum_five {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range 6, ∑ j ∈ Finset.Ioc i 5, g i j =
      g 0 1 + g 0 2 + g 0 3 + g 0 4 + g 0 5 + g 1 2 + g 1 3 + g 1 4 + g 1 5 +
        g 2 3 + g 2 4 + g 2 5 + g 3 4 + g 3 5 + g 4 5 := by
  have hI : Finset.Ioc 0 5 = {1, 2, 3, 4, 5} ∧ Finset.Ioc 1 5 = {2, 3, 4, 5} ∧
      Finset.Ioc 2 5 = {3, 4, 5} ∧ Finset.Ioc 3 5 = {4, 5} ∧
      Finset.Ioc 4 5 = {5} ∧ Finset.Ioc 5 5 = ∅ := by decide
  rcases hI with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [sum_range_six, h0, h1, h2, h3, h4, h5]
  simp [add_assoc]

private lemma choose_three_vals :
    Nat.choose 3 0 = 1 ∧ Nat.choose 3 1 = 3 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 3 3 = 1 := by
  decide

private lemma choose_four_vals :
    Nat.choose 4 0 = 1 ∧ Nat.choose 4 1 = 4 ∧ Nat.choose 4 2 = 6 ∧
      Nat.choose 4 3 = 4 ∧ Nat.choose 4 4 = 1 := by
  decide

private lemma choose_five_vals :
    Nat.choose 5 0 = 1 ∧ Nat.choose 5 1 = 5 ∧ Nat.choose 5 2 = 10 ∧
      Nat.choose 5 3 = 10 ∧ Nat.choose 5 4 = 5 ∧ Nat.choose 5 5 = 1 := by
  decide

private lemma symm_edge_layerSum_three {α R : Type*} [CommSemiring R] (F : α → α → R)
    (hF : ∀ x y, F x y = F y x) (v : ℕ → α) {a b : α}
    (hv0 : v 0 = a) (hv1 : v 1 = b) (hv2 : v 2 = b) (hv3 : v 3 = a) :
    ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.Ioc i 3,
        ((Nat.choose 3 i * Nat.choose (3 - i) (j - i) : ℕ) : R) * F (v i) (v j) =
      F a a + 12 * F a b + 6 * F b b := by
  rw [double_sum_three]; simp only [hv0, hv1, hv2, hv3, hF b a]
  have hc : (3 : ℕ).choose 0 * (3 - 0).choose (1 - 0) = 3 ∧
      (3 : ℕ).choose 0 * (3 - 0).choose (2 - 0) = 3 ∧
      (3 : ℕ).choose 0 * (3 - 0).choose (3 - 0) = 1 ∧
      (3 : ℕ).choose 1 * (3 - 1).choose (2 - 1) = 6 ∧
      (3 : ℕ).choose 1 * (3 - 1).choose (3 - 1) = 3 ∧
      (3 : ℕ).choose 2 * (3 - 2).choose (3 - 2) = 3 := by decide
  rcases hc with ⟨c01, c02, c03, c12, c13, c23⟩
  rw [c01, c02, c03, c12, c13, c23]; push_cast; ring

private lemma symm_edge_layerSum_three_nat {α : Type*} (F : α → α → ℕ)
    (hF : ∀ x y, F x y = F y x) (v : ℕ → α) {a b : α}
    (hv0 : v 0 = a) (hv1 : v 1 = b) (hv2 : v 2 = b) (hv3 : v 3 = a) :
    ∑ i ∈ Finset.range 4, ∑ j ∈ Finset.Ioc i 3,
        (Nat.choose 3 i * Nat.choose (3 - i) (j - i)) * F (v i) (v j) =
      F a a + 12 * F a b + 6 * F b b := by
  simpa using symm_edge_layerSum_three F hF v hv0 hv1 hv2 hv3

private lemma symm_edge_layerSum_four {α R : Type*} [CommSemiring R] (F : α → α → R)
    (hF : ∀ x y, F x y = F y x) (v : ℕ → α) {a b c : α}
    (hv0 : v 0 = a) (hv1 : v 1 = b) (hv2 : v 2 = c) (hv3 : v 3 = b) (hv4 : v 4 = a) :
    ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.Ioc i 4,
        ((Nat.choose 4 i * Nat.choose (4 - i) (j - i) : ℕ) : R) * F (v i) (v j) =
      F a a + 16 * F a b + 12 * F a c + 12 * F b b + 24 * F b c := by
  rw [double_sum_four]; simp only [hv0, hv1, hv2, hv3, hv4, hF b a, hF c a, hF c b]
  have hc :
      (4 : ℕ).choose 0 * (4 - 0).choose (1 - 0) = 4 ∧
      (4 : ℕ).choose 0 * (4 - 0).choose (2 - 0) = 6 ∧
      (4 : ℕ).choose 0 * (4 - 0).choose (3 - 0) = 4 ∧
      (4 : ℕ).choose 0 * (4 - 0).choose (4 - 0) = 1 ∧
      (4 : ℕ).choose 1 * (4 - 1).choose (2 - 1) = 12 ∧
      (4 : ℕ).choose 1 * (4 - 1).choose (3 - 1) = 12 ∧
      (4 : ℕ).choose 1 * (4 - 1).choose (4 - 1) = 4 ∧
      (4 : ℕ).choose 2 * (4 - 2).choose (3 - 2) = 12 ∧
      (4 : ℕ).choose 2 * (4 - 2).choose (4 - 2) = 6 ∧
      (4 : ℕ).choose 3 * (4 - 3).choose (4 - 3) = 4 := by decide
  rcases hc with ⟨c01, c02, c03, c04, c12, c13, c14, c23, c24, c34⟩
  rw [c01, c02, c03, c04, c12, c13, c14, c23, c24, c34]; push_cast; ring

private lemma symm_edge_layerSum_four_nat {α : Type*} (F : α → α → ℕ)
    (hF : ∀ x y, F x y = F y x) (v : ℕ → α) {a b c : α}
    (hv0 : v 0 = a) (hv1 : v 1 = b) (hv2 : v 2 = c) (hv3 : v 3 = b) (hv4 : v 4 = a) :
    ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.Ioc i 4,
        (Nat.choose 4 i * Nat.choose (4 - i) (j - i)) * F (v i) (v j) =
      F a a + 16 * F a b + 12 * F a c + 12 * F b b + 24 * F b c := by
  simpa using symm_edge_layerSum_four F hF v hv0 hv1 hv2 hv3 hv4

private lemma symm_edge_layerSum_five {α R : Type*} [CommSemiring R] (F : α → α → R)
    (hF : ∀ x y, F x y = F y x) (v : ℕ → α) {a b c : α}
    (hv0 : v 0 = a) (hv1 : v 1 = b) (hv2 : v 2 = c)
    (hv3 : v 3 = c) (hv4 : v 4 = b) (hv5 : v 5 = a) :
    ∑ i ∈ Finset.range 6, ∑ j ∈ Finset.Ioc i 5,
        ((Nat.choose 5 i * Nat.choose (5 - i) (j - i) : ℕ) : R) * F (v i) (v j) =
      F a a + 20 * F a b + 40 * F a c + 20 * F b b + 100 * F b c + 30 * F c c := by
  rw [double_sum_five]; simp only [hv0, hv1, hv2, hv3, hv4, hv5, hF b a, hF c a, hF c b]
  have hc :
      (5 : ℕ).choose 0 * (5 - 0).choose (1 - 0) = 5 ∧
      (5 : ℕ).choose 0 * (5 - 0).choose (2 - 0) = 10 ∧
      (5 : ℕ).choose 0 * (5 - 0).choose (3 - 0) = 10 ∧
      (5 : ℕ).choose 0 * (5 - 0).choose (4 - 0) = 5 ∧
      (5 : ℕ).choose 0 * (5 - 0).choose (5 - 0) = 1 ∧
      (5 : ℕ).choose 1 * (5 - 1).choose (2 - 1) = 20 ∧
      (5 : ℕ).choose 1 * (5 - 1).choose (3 - 1) = 30 ∧
      (5 : ℕ).choose 1 * (5 - 1).choose (4 - 1) = 20 ∧
      (5 : ℕ).choose 1 * (5 - 1).choose (5 - 1) = 5 ∧
      (5 : ℕ).choose 2 * (5 - 2).choose (3 - 2) = 30 ∧
      (5 : ℕ).choose 2 * (5 - 2).choose (4 - 2) = 30 ∧
      (5 : ℕ).choose 2 * (5 - 2).choose (5 - 2) = 10 ∧
      (5 : ℕ).choose 3 * (5 - 3).choose (4 - 3) = 20 ∧
      (5 : ℕ).choose 3 * (5 - 3).choose (5 - 3) = 10 ∧
      (5 : ℕ).choose 4 * (5 - 4).choose (5 - 4) = 5 := by decide
  rcases hc with ⟨c01, c02, c03, c04, c05, c12, c13, c14, c15, c23, c24, c25, c34, c35, c45⟩
  rw [c01, c02, c03, c04, c05, c12, c13, c14, c15, c23, c24, c25, c34, c35, c45]
  push_cast; ring

private lemma symm_edge_layerSum_five_nat {α : Type*} (F : α → α → ℕ)
    (hF : ∀ x y, F x y = F y x) (v : ℕ → α) {a b c : α}
    (hv0 : v 0 = a) (hv1 : v 1 = b) (hv2 : v 2 = c)
    (hv3 : v 3 = c) (hv4 : v 4 = b) (hv5 : v 5 = a) :
    ∑ i ∈ Finset.range 6,
        ∑ j ∈ Finset.Ioc i 5, (Nat.choose 5 i * Nat.choose (5 - i) (j - i)) * F (v i) (v j) =
      F a a + 20 * F a b + 40 * F a c + 20 * F b b + 100 * F b c + 30 * F c c := by
  simpa using symm_edge_layerSum_five F hF v hv0 hv1 hv2 hv3 hv4 hv5

private lemma one_div_sqrt_nat_mul_self (a : ℕ) :
    (1 : ℝ) / Real.sqrt ((a : ℝ) * (a : ℝ)) = 1 / (a : ℝ) := by
  rw [Real.sqrt_mul_self (Nat.cast_nonneg a)]

private lemma one_div_sqrt_eq {n m b : ℝ} (hm : 0 < m) (hb : 0 < b) (h : n = m ^ 2 * b) :
    1 / Real.sqrt n = Real.sqrt b / (m * b) := by
  subst h
  have hsqrt : Real.sqrt (m ^ 2 * b) = m * Real.sqrt b := by
    rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  have hsb : Real.sqrt b ≠ 0 := Real.sqrt_ne_zero'.mpr hb
  rw [hsqrt, div_eq_div_iff (mul_ne_zero hm.ne' hsb) (mul_ne_zero hm.ne' hb.ne')]
  calc
    1 * (m * b) = m * (Real.sqrt b * Real.sqrt b) := by rw [Real.mul_self_sqrt hb.le, one_mul]
    _ = Real.sqrt b * (m * Real.sqrt b) := by ring

end Helpers

/-! ### 2. Topological Indices of $\Gamma_3$ ($3$-dprime Divisor Function Graphs) -/

section Gamma3

private lemma layerDegree_three_vals :
    layerDegree 3 0 = 7 ∧ layerDegree 3 1 = 4 ∧ layerDegree 3 2 = 4 ∧ layerDegree 3 3 = 7 := by
  simp only [layerDegree_def]; norm_num

private lemma layerTransmission_three_vals :
    layerTransmission 3 0 = 7 ∧ layerTransmission 3 1 = 10 ∧
      layerTransmission 3 2 = 10 ∧ layerTransmission 3 3 = 7 := by
  simp only [layerTransmission_def]; norm_num

private lemma layerSumDegree_three : layerSumDegree 3 = 38 := by
  rw [layerSumDegree_def]; norm_num

private lemma layerProdDegree_three : layerProdDegree 3 = 7 ^ 2 * 4 ^ 6 := by
  rcases layerDegree_three_vals with ⟨hd0, hd1, hd2, hd3⟩
  rcases choose_three_vals with ⟨c0, c1, c2, c3⟩
  rw [layerProdDegree_def, prod_range_four, hd0, hd1, hd2, hd3, c0, c1, c2, c3]; norm_num

private lemma firstZagrebIndex_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).firstZagrebIndex = 194 := by
  rcases layerDegree_three_vals with ⟨hd0, hd1, hd2, hd3⟩
  rcases choose_three_vals with ⟨c0, c1, c2, c3⟩
  rw [firstZagrebIndex_divisorFunctionGraph_eq_layerSum h, sum_range_four,
    hd0, hd1, hd2, hd3, c0, c1, c2, c3]; norm_num

/-- Closed-form layer $R$-degrees of $\Gamma_3$: $r = 7 \cdot 4^6 + 31$ at $\omega$-layers $0, 3$
and $r = 7^2 \cdot 4^5 + 34$ at $\omega$-layers $1, 2$. -/
theorem rDegree_layer_three :
    let s := 7 * 4 ^ 6 + 31
    let t := 7 ^ 2 * 4 ^ 5 + 34
    layerRDegree 3 0 = s ∧ layerRDegree 3 1 = t ∧
      layerRDegree 3 2 = t ∧ layerRDegree 3 3 = s := by
  rcases layerDegree_three_vals with ⟨hd0, hd1, hd2, hd3⟩
  dsimp only
  simp only [layerRDegree_def, layerSumDegree_three, layerProdDegree_three, hd0, hd1, hd2, hd3]
  norm_num

/-- **Balaban index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$J(G_{D(n)}) = \frac{19}{26} \cdot \frac{52 + 12\sqrt{70}}{35}$. -/
theorem balabanIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).balabanIndex =
      (19 / 26 : ℝ) * ((52 + 12 * Real.sqrt 70) / 35) := by
  rcases layerTransmission_three_vals with ⟨ht0, ht1, ht2, ht3⟩
  rw [balabanIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_three (fun x y : ℕ ↦ 1 / Real.sqrt ((x : ℝ) * (y : ℝ)))
      (fun _ _ ↦ by rw [mul_comm]) (layerTransmission 3) ht0 ht1 ht2 ht3]
  simp only [one_div_sqrt_nat_mul_self]
  have h7_10 : (1 : ℝ) / Real.sqrt ((7 : ℕ) * (10 : ℕ)) = Real.sqrt 70 / (1 * 70) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  rw [h7_10]; norm_num; ring

/-- **Degree distance index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$DD(G_{D(n)}) = 338$. -/
theorem degreeDistanceIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).degreeDistanceIndex = 338 := by
  rw [degreeDistanceIndex_divisorFunctionGraph_eq h, firstZagrebIndex_three h]; norm_num

/-- **Second Zagreb index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$M_2(G_{D(n)}) = 481$. -/
theorem secondZagrebIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).secondZagrebIndex = 481 := by
  rcases layerDegree_three_vals with ⟨hd0, hd1, hd2, hd3⟩
  rw [secondZagrebIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_three (fun x y : ℕ ↦ (x : ℝ) * (y : ℝ))
      (fun _ _ ↦ mul_comm _ _) (layerDegree 3) hd0 hd1 hd2 hd3]; norm_num

/-- **Gutman index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$\mathrm{Gut}(G_{D(n)}) = 769$. -/
theorem gutmanIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).gutmanIndex = 769 := by
  rw [gutmanIndex_divisorFunctionGraph_eq h, firstZagrebIndex_three h,
    secondZagrebIndex_divisorFunctionGraph_three h]; norm_num

/-- **Harmonic index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$Hm(G_{D(n)}) = 589 / 154$. -/
theorem harmonicIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).harmonicIndex = 589 / 154 := by
  rcases layerDegree_three_vals with ⟨hd0, hd1, hd2, hd3⟩
  rw [harmonicIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_three (fun x y : ℕ ↦ 2 / ((x : ℝ) + (y : ℝ)))
      (fun _ _ ↦ by rw [add_comm]) (layerDegree 3) hd0 hd1 hd2 hd3]; norm_num

/-- **First $R$-index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$R^1(G_{D(n)}) = 2s^2 + 6t^2$ where $s = 7 \cdot 4^6 + 31$ and $t = 7^2 \cdot 4^5 + 34$. -/
theorem firstRIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    let s := 7 * 4 ^ 6 + 31; let t := 7 ^ 2 * 4 ^ 5 + 34
    firstRIndex (divisorFunctionGraph n) = 2 * s ^ 2 + 6 * t ^ 2 := by
  rcases rDegree_layer_three with ⟨hr0, hr1, hr2, hr3⟩
  rcases choose_three_vals with ⟨c0, c1, c2, c3⟩
  dsimp only at hr0 hr1 hr2 hr3 ⊢
  rw [firstRIndex_divisorFunctionGraph_eq_layerSum h, sum_range_four,
    hr0, hr1, hr2, hr3, c0, c1, c2, c3]; ring

/-- **Second $R$-index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$R^2(G_{D(n)}) = s^2 + 12st + 6t^2$ where $s = 7 \cdot 4^6 + 31$ and $t = 7^2 \cdot 4^5 + 34$.
-/
theorem secondRIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    let s := 7 * 4 ^ 6 + 31; let t := 7 ^ 2 * 4 ^ 5 + 34
    secondRIndex (divisorFunctionGraph n) = s ^ 2 + 12 * s * t + 6 * t ^ 2 := by
  rcases rDegree_layer_three with ⟨hr0, hr1, hr2, hr3⟩
  dsimp only at hr0 hr1 hr2 hr3 ⊢
  rw [secondRIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_three_nat (fun x y ↦ x * y) (fun _ _ ↦ mul_comm _ _)
      (layerRDegree 3) hr0 hr1 hr2 hr3]; ring

/-- **Third $R$-index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$R^3(G_{D(n)}) = 14s + 24t$ where $s = 7 \cdot 4^6 + 31$ and $t = 7^2 \cdot 4^5 + 34$. -/
theorem thirdRIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    let s := 7 * 4 ^ 6 + 31; let t := 7 ^ 2 * 4 ^ 5 + 34
    thirdRIndex (divisorFunctionGraph n) = 14 * s + 24 * t := by
  rcases rDegree_layer_three with ⟨hr0, hr1, hr2, hr3⟩
  dsimp only at hr0 hr1 hr2 hr3 ⊢
  rw [thirdRIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_three_nat (fun x y ↦ x + y) (fun _ _ ↦ add_comm _ _)
      (layerRDegree 3) hr0 hr1 hr2 hr3]; ring

/-- **Randić index of $\Gamma_3$**: for any $3$-dprime integer $n$,
$R(G_{D(n)}) = \frac{23 + 12\sqrt{7}}{14}$. -/
theorem randicIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).degreeTopologicalIndex SimpleGraph.randicWeight =
      (23 + 12 * Real.sqrt 7) / 14 := by
  rcases layerDegree_three_vals with ⟨hd0, hd1, hd2, hd3⟩
  rw [randicIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_three (fun x y : ℕ ↦ 1 / Real.sqrt ((x : ℝ) * (y : ℝ)))
      (fun _ _ ↦ by rw [mul_comm]) (layerDegree 3) hd0 hd1 hd2 hd3]
  simp only [one_div_sqrt_nat_mul_self]
  have h74 : (1 : ℝ) / Real.sqrt ((7 : ℕ) * (4 : ℕ)) = Real.sqrt 7 / (2 * 7) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  rw [h74]; norm_num; ring

/-- **Mostar index of $\Gamma_3$**: for any $3$-dprime integer $n$, $Mo(G_{D(n)}) = 36$. -/
theorem mostarIndex_divisorFunctionGraph_three {n : ℕ} (h : IsKDPrime 3 n) :
    (divisorFunctionGraph n).mostarIndex = 36 := by
  rcases layerDegree_three_vals with ⟨hd0, hd1, hd2, hd3⟩
  rw [mostarIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_three_nat (fun x y : ℕ ↦ Int.natAbs ((x : ℤ) - (y : ℤ)))
      (fun _ _ ↦ by rw [← Int.natAbs_neg, neg_sub]) (layerDegree 3) hd0 hd1 hd2 hd3]; decide

/-- Combined evaluation of all ten topological indices ($J$, $DD$, $\mathrm{Gut}$, $Hm$, $R^1$,
$R^2$, $R^3$, $R$, $M_2$, $Mo$) of the $3$-dprime divisor function graph $\Gamma_3$. -/
theorem gamma3_indices_theorem {n : ℕ} (h : IsKDPrime 3 n) :
    let s := 7 * 4 ^ 6 + 31; let t := 7 ^ 2 * 4 ^ 5 + 34
    (divisorFunctionGraph n).balabanIndex =
        (19 / 26 : ℝ) * ((52 + 12 * Real.sqrt 70) / 35) ∧
      (divisorFunctionGraph n).degreeDistanceIndex = 338 ∧
      (divisorFunctionGraph n).gutmanIndex = 769 ∧
      (divisorFunctionGraph n).harmonicIndex = 589 / 154 ∧
      firstRIndex (divisorFunctionGraph n) = 2 * s ^ 2 + 6 * t ^ 2 ∧
      secondRIndex (divisorFunctionGraph n) = s ^ 2 + 12 * s * t + 6 * t ^ 2 ∧
      thirdRIndex (divisorFunctionGraph n) = 14 * s + 24 * t ∧
      (divisorFunctionGraph n).degreeTopologicalIndex SimpleGraph.randicWeight =
        (23 + 12 * Real.sqrt 7) / 14 ∧
      (divisorFunctionGraph n).secondZagrebIndex = 481 ∧
      (divisorFunctionGraph n).mostarIndex = 36 :=
  ⟨balabanIndex_divisorFunctionGraph_three h, degreeDistanceIndex_divisorFunctionGraph_three h,
    gutmanIndex_divisorFunctionGraph_three h, harmonicIndex_divisorFunctionGraph_three h,
    firstRIndex_divisorFunctionGraph_three h, secondRIndex_divisorFunctionGraph_three h,
    thirdRIndex_divisorFunctionGraph_three h, randicIndex_divisorFunctionGraph_three h,
    secondZagrebIndex_divisorFunctionGraph_three h, mostarIndex_divisorFunctionGraph_three h⟩

/-- Concrete evaluation of all ten topological indices on $G_{D(30)}$ ($30 = 2 \cdot 3 \cdot 5$).
-/
theorem divisorFunctionGraph_thirty_indices :
    let s := 7 * 4 ^ 6 + 31; let t := 7 ^ 2 * 4 ^ 5 + 34
    (divisorFunctionGraph 30).balabanIndex =
        (19 / 26 : ℝ) * ((52 + 12 * Real.sqrt 70) / 35) ∧
      (divisorFunctionGraph 30).degreeDistanceIndex = 338 ∧
      (divisorFunctionGraph 30).gutmanIndex = 769 ∧
      (divisorFunctionGraph 30).harmonicIndex = 589 / 154 ∧
      firstRIndex (divisorFunctionGraph 30) = 2 * s ^ 2 + 6 * t ^ 2 ∧
      secondRIndex (divisorFunctionGraph 30) = s ^ 2 + 12 * s * t + 6 * t ^ 2 ∧
      thirdRIndex (divisorFunctionGraph 30) = 14 * s + 24 * t ∧
      (divisorFunctionGraph 30).degreeTopologicalIndex SimpleGraph.randicWeight =
        (23 + 12 * Real.sqrt 7) / 14 ∧
      (divisorFunctionGraph 30).secondZagrebIndex = 481 ∧
      (divisorFunctionGraph 30).mostarIndex = 36 :=
  gamma3_indices_theorem isKDPrime_three_thirty

end Gamma3

/-! ### 3. Topological Indices of $\Gamma_4$ ($4$-dprime Divisor Function Graphs) -/

section Gamma4

private lemma layerDegree_four_vals :
    layerDegree 4 0 = 15 ∧ layerDegree 4 1 = 8 ∧ layerDegree 4 2 = 6 ∧
      layerDegree 4 3 = 8 ∧ layerDegree 4 4 = 15 := by
  simp only [layerDegree_def]; norm_num

private lemma layerTransmission_four_vals :
    layerTransmission 4 0 = 15 ∧ layerTransmission 4 1 = 22 ∧ layerTransmission 4 2 = 24 ∧
      layerTransmission 4 3 = 22 ∧ layerTransmission 4 4 = 15 := by
  simp only [layerTransmission_def]; norm_num

private lemma layerSumDegree_four : layerSumDegree 4 = 130 := by
  rw [layerSumDegree_def]; norm_num

private lemma layerProdDegree_four : layerProdDegree 4 = 15 ^ 2 * 8 ^ 8 * 6 ^ 6 := by
  rcases layerDegree_four_vals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  rcases choose_four_vals with ⟨c0, c1, c2, c3, c4⟩
  rw [layerProdDegree_def, prod_range_five, hd0, hd1, hd2, hd3, hd4, c0, c1, c2, c3, c4]; norm_num

private lemma firstZagrebIndex_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).firstZagrebIndex = 1178 := by
  rcases layerDegree_four_vals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  rcases choose_four_vals with ⟨c0, c1, c2, c3, c4⟩
  rw [firstZagrebIndex_divisorFunctionGraph_eq_layerSum h, sum_range_five,
    hd0, hd1, hd2, hd3, hd4, c0, c1, c2, c3, c4]; norm_num

/-- Closed-form layer $R$-degrees of $\Gamma_4$: $r = 15 \cdot 8^8 \cdot 6^6 + 115$ at
$\omega$-layers $0, 4$, $r = 15^2 \cdot 8^7 \cdot 6^6 + 122$ at $\omega$-layers $1, 3$, and
$r = 15^2 \cdot 8^8 \cdot 6^5 + 124$ at $\omega$-layer $2$. -/
theorem rDegree_layer_four :
    let s := 15 * 8 ^ 8 * 6 ^ 6 + 115
    let t := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    layerRDegree 4 0 = s ∧ layerRDegree 4 1 = t ∧ layerRDegree 4 2 = w ∧
      layerRDegree 4 3 = t ∧ layerRDegree 4 4 = s := by
  rcases layerDegree_four_vals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  dsimp only
  simp only [layerRDegree_def, layerSumDegree_four, layerProdDegree_four, hd0, hd1, hd2, hd3, hd4]
  norm_num

/-- **Balaban index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$J(G_{D(n)}) = \frac{65}{102} \cdot \frac{202 + 16\sqrt{330} + 66\sqrt{10} + 60\sqrt{33}}{165}$.
-/
theorem balabanIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).balabanIndex =
      (65 / 102 : ℝ) *
        ((202 + 16 * Real.sqrt 330 + 66 * Real.sqrt 10 + 60 * Real.sqrt 33) / 165) := by
  rcases layerTransmission_four_vals with ⟨ht0, ht1, ht2, ht3, ht4⟩
  rw [balabanIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_four (fun x y : ℕ ↦ 1 / Real.sqrt ((x : ℝ) * (y : ℝ)))
      (fun _ _ ↦ by rw [mul_comm]) (layerTransmission 4) ht0 ht1 ht2 ht3 ht4]
  simp only [one_div_sqrt_nat_mul_self]
  have h15_22 : (1 : ℝ) / Real.sqrt ((15 : ℕ) * (22 : ℕ)) = Real.sqrt 330 / (1 * 330) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  have h15_24 : (1 : ℝ) / Real.sqrt ((15 : ℕ) * (24 : ℕ)) = Real.sqrt 10 / (6 * 10) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  have h22_24 : (1 : ℝ) / Real.sqrt ((22 : ℕ) * (24 : ℕ)) = Real.sqrt 33 / (4 * 33) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  rw [h15_22, h15_24, h22_24]; norm_num; ring

/-- **Degree distance index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$DD(G_{D(n)}) = 2722$. -/
theorem degreeDistanceIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).degreeDistanceIndex = 2722 := by
  rw [degreeDistanceIndex_divisorFunctionGraph_eq h, firstZagrebIndex_four h]; norm_num

/-- **Second Zagreb index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$M_2(G_{D(n)}) = 5145$. -/
theorem secondZagrebIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).secondZagrebIndex = 5145 := by
  rcases layerDegree_four_vals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  rw [secondZagrebIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_four (fun x y : ℕ ↦ (x : ℝ) * (y : ℝ))
      (fun _ _ ↦ mul_comm _ _) (layerDegree 4) hd0 hd1 hd2 hd3 hd4]; norm_num

/-- **Gutman index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$\mathrm{Gut}(G_{D(n)}) = 10577$. -/
theorem gutmanIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).gutmanIndex = 10577 := by
  rw [gutmanIndex_divisorFunctionGraph_eq h, firstZagrebIndex_four h,
    secondZagrebIndex_divisorFunctionGraph_four h]; norm_num

/-- **Harmonic index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$Hm(G_{D(n)}) = 36367 / 4830$. -/
theorem harmonicIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).harmonicIndex = 36367 / 4830 := by
  rcases layerDegree_four_vals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  rw [harmonicIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_four (fun x y : ℕ ↦ 2 / ((x : ℝ) + (y : ℝ)))
      (fun _ _ ↦ by rw [add_comm]) (layerDegree 4) hd0 hd1 hd2 hd3 hd4]; norm_num

/-- **First $R$-index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$R^1(G_{D(n)}) = 2s^2 + 8t^2 + 6w^2$ where $s = 15 \cdot 8^8 \cdot 6^6 + 115$,
$t = 15^2 \cdot 8^7 \cdot 6^6 + 122$, and $w = 15^2 \cdot 8^8 \cdot 6^5 + 124$. -/
theorem firstRIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    let s := 15 * 8 ^ 8 * 6 ^ 6 + 115; let t := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    firstRIndex (divisorFunctionGraph n) = 2 * s ^ 2 + 8 * t ^ 2 + 6 * w ^ 2 := by
  rcases rDegree_layer_four with ⟨hr0, hr1, hr2, hr3, hr4⟩
  rcases choose_four_vals with ⟨c0, c1, c2, c3, c4⟩
  dsimp only at hr0 hr1 hr2 hr3 hr4 ⊢
  rw [firstRIndex_divisorFunctionGraph_eq_layerSum h, sum_range_five,
    hr0, hr1, hr2, hr3, hr4, c0, c1, c2, c3, c4]; ring

/-- **Second $R$-index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$R^2(G_{D(n)}) = s^2 + 16st + 12sw + 12t^2 + 24tw$ where $s = 15 \cdot 8^8 \cdot 6^6 + 115$,
$t = 15^2 \cdot 8^7 \cdot 6^6 + 122$, and $w = 15^2 \cdot 8^8 \cdot 6^5 + 124$. -/
theorem secondRIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    let s := 15 * 8 ^ 8 * 6 ^ 6 + 115; let t := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    secondRIndex (divisorFunctionGraph n) =
      s ^ 2 + 16 * s * t + 12 * s * w + 12 * t ^ 2 + 24 * t * w := by
  rcases rDegree_layer_four with ⟨hr0, hr1, hr2, hr3, hr4⟩
  dsimp only at hr0 hr1 hr2 hr3 hr4 ⊢
  rw [secondRIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_four_nat (fun x y ↦ x * y) (fun _ _ ↦ mul_comm _ _)
      (layerRDegree 4) hr0 hr1 hr2 hr3 hr4]; ring

/-- **Third $R$-index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$R^3(G_{D(n)}) = 30s + 64t + 36w$ where $s = 15 \cdot 8^8 \cdot 6^6 + 115$,
$t = 15^2 \cdot 8^7 \cdot 6^6 + 122$, and $w = 15^2 \cdot 8^8 \cdot 6^5 + 124$. -/
theorem thirdRIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    let s := 15 * 8 ^ 8 * 6 ^ 6 + 115; let t := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    thirdRIndex (divisorFunctionGraph n) = 30 * s + 64 * t + 36 * w := by
  rcases rDegree_layer_four with ⟨hr0, hr1, hr2, hr3, hr4⟩
  dsimp only at hr0 hr1 hr2 hr3 hr4 ⊢
  rw [thirdRIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_four_nat (fun x y ↦ x + y) (fun _ _ ↦ add_comm _ _)
      (layerRDegree 4) hr0 hr1 hr2 hr3 hr4]; ring

/-- **Randić index of $\Gamma_4$**: for any $4$-dprime integer $n$,
$R(G_{D(n)}) = \frac{47 + 60\sqrt{3} + 12\sqrt{10} + 8\sqrt{30}}{30}$. -/
theorem randicIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).degreeTopologicalIndex SimpleGraph.randicWeight =
      (47 + 60 * Real.sqrt 3 + 12 * Real.sqrt 10 + 8 * Real.sqrt 30) / 30 := by
  rcases layerDegree_four_vals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  rw [randicIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_four (fun x y : ℕ ↦ 1 / Real.sqrt ((x : ℝ) * (y : ℝ)))
      (fun _ _ ↦ by rw [mul_comm]) (layerDegree 4) hd0 hd1 hd2 hd3 hd4]
  simp only [one_div_sqrt_nat_mul_self]
  have h15_8 : (1 : ℝ) / Real.sqrt ((15 : ℕ) * (8 : ℕ)) = Real.sqrt 30 / (2 * 30) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  have h15_6 : (1 : ℝ) / Real.sqrt ((15 : ℕ) * (6 : ℕ)) = Real.sqrt 10 / (3 * 10) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  have h8_6 : (1 : ℝ) / Real.sqrt ((8 : ℕ) * (6 : ℕ)) = Real.sqrt 3 / (4 * 3) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  rw [h15_8, h15_6, h8_6]; norm_num; ring

/-- **Mostar index of $\Gamma_4$**: for any $4$-dprime integer $n$, $Mo(G_{D(n)}) = 268$. -/
theorem mostarIndex_divisorFunctionGraph_four {n : ℕ} (h : IsKDPrime 4 n) :
    (divisorFunctionGraph n).mostarIndex = 268 := by
  rcases layerDegree_four_vals with ⟨hd0, hd1, hd2, hd3, hd4⟩
  rw [mostarIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_four_nat (fun x y : ℕ ↦ Int.natAbs ((x : ℤ) - (y : ℤ)))
      (fun _ _ ↦ by rw [← Int.natAbs_neg, neg_sub]) (layerDegree 4) hd0 hd1 hd2 hd3 hd4]; decide

/-- Combined evaluation of all ten topological indices ($J$, $DD$, $\mathrm{Gut}$, $Hm$, $R^1$,
$R^2$, $R^3$, $R$, $M_2$, $Mo$) of the $4$-dprime divisor function graph $\Gamma_4$. -/
theorem gamma4_indices_theorem {n : ℕ} (h : IsKDPrime 4 n) :
    let s := 15 * 8 ^ 8 * 6 ^ 6 + 115; let t := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    (divisorFunctionGraph n).balabanIndex =
        (65 / 102 : ℝ) *
          ((202 + 16 * Real.sqrt 330 + 66 * Real.sqrt 10 + 60 * Real.sqrt 33) / 165) ∧
      (divisorFunctionGraph n).degreeDistanceIndex = 2722 ∧
      (divisorFunctionGraph n).gutmanIndex = 10577 ∧
      (divisorFunctionGraph n).harmonicIndex = 36367 / 4830 ∧
      firstRIndex (divisorFunctionGraph n) = 2 * s ^ 2 + 8 * t ^ 2 + 6 * w ^ 2 ∧
      secondRIndex (divisorFunctionGraph n) =
        s ^ 2 + 16 * s * t + 12 * s * w + 12 * t ^ 2 + 24 * t * w ∧
      thirdRIndex (divisorFunctionGraph n) = 30 * s + 64 * t + 36 * w ∧
      (divisorFunctionGraph n).degreeTopologicalIndex SimpleGraph.randicWeight =
        (47 + 60 * Real.sqrt 3 + 12 * Real.sqrt 10 + 8 * Real.sqrt 30) / 30 ∧
      (divisorFunctionGraph n).secondZagrebIndex = 5145 ∧
      (divisorFunctionGraph n).mostarIndex = 268 :=
  ⟨balabanIndex_divisorFunctionGraph_four h, degreeDistanceIndex_divisorFunctionGraph_four h,
    gutmanIndex_divisorFunctionGraph_four h, harmonicIndex_divisorFunctionGraph_four h,
    firstRIndex_divisorFunctionGraph_four h, secondRIndex_divisorFunctionGraph_four h,
    thirdRIndex_divisorFunctionGraph_four h, randicIndex_divisorFunctionGraph_four h,
    secondZagrebIndex_divisorFunctionGraph_four h, mostarIndex_divisorFunctionGraph_four h⟩

/-- Concrete evaluation of all ten topological indices on $G_{D(210)}$
($210 = 2 \cdot 3 \cdot 5 \cdot 7$). -/
theorem divisorFunctionGraph_210_indices :
    let s := 15 * 8 ^ 8 * 6 ^ 6 + 115; let t := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    (divisorFunctionGraph 210).balabanIndex =
        (65 / 102 : ℝ) *
          ((202 + 16 * Real.sqrt 330 + 66 * Real.sqrt 10 + 60 * Real.sqrt 33) / 165) ∧
      (divisorFunctionGraph 210).degreeDistanceIndex = 2722 ∧
      (divisorFunctionGraph 210).gutmanIndex = 10577 ∧
      (divisorFunctionGraph 210).harmonicIndex = 36367 / 4830 ∧
      firstRIndex (divisorFunctionGraph 210) = 2 * s ^ 2 + 8 * t ^ 2 + 6 * w ^ 2 ∧
      secondRIndex (divisorFunctionGraph 210) =
        s ^ 2 + 16 * s * t + 12 * s * w + 12 * t ^ 2 + 24 * t * w ∧
      thirdRIndex (divisorFunctionGraph 210) = 30 * s + 64 * t + 36 * w ∧
      (divisorFunctionGraph 210).degreeTopologicalIndex SimpleGraph.randicWeight =
        (47 + 60 * Real.sqrt 3 + 12 * Real.sqrt 10 + 8 * Real.sqrt 30) / 30 ∧
      (divisorFunctionGraph 210).secondZagrebIndex = 5145 ∧
      (divisorFunctionGraph 210).mostarIndex = 268 :=
  gamma4_indices_theorem isKDPrime_four_210

end Gamma4

/-! ### 4. Topological Indices of $\Gamma_5$ ($5$-dprime Divisor Function Graphs) -/

section Gamma5

private lemma layerDegree_five_vals :
    layerDegree 5 0 = 31 ∧ layerDegree 5 1 = 16 ∧ layerDegree 5 2 = 10 ∧
      layerDegree 5 3 = 10 ∧ layerDegree 5 4 = 16 ∧ layerDegree 5 5 = 31 := by
  simp only [layerDegree_def]; norm_num

private lemma layerTransmission_five_vals :
    layerTransmission 5 0 = 31 ∧ layerTransmission 5 1 = 46 ∧ layerTransmission 5 2 = 52 ∧
      layerTransmission 5 3 = 52 ∧ layerTransmission 5 4 = 46 ∧ layerTransmission 5 5 = 31 := by
  simp only [layerTransmission_def]; norm_num

private lemma layerSumDegree_five : layerSumDegree 5 = 422 := by
  rw [layerSumDegree_def]; norm_num

private lemma layerProdDegree_five : layerProdDegree 5 = 31 ^ 2 * 16 ^ 10 * 10 ^ 20 := by
  rcases layerDegree_five_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  rcases choose_five_vals with ⟨c0, c1, c2, c3, c4, c5⟩
  rw [layerProdDegree_def, prod_range_six, hd0, hd1, hd2, hd3, hd4, hd5, c0, c1, c2, c3, c4, c5]
  norm_num

private lemma firstZagrebIndex_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).firstZagrebIndex = 6482 := by
  rcases layerDegree_five_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  rcases choose_five_vals with ⟨c0, c1, c2, c3, c4, c5⟩
  rw [firstZagrebIndex_divisorFunctionGraph_eq_layerSum h, sum_range_six,
    hd0, hd1, hd2, hd3, hd4, hd5, c0, c1, c2, c3, c4, c5]; norm_num

/-- Closed-form layer $R$-degrees of $\Gamma_5$: $r = 31 \cdot 16^{10} \cdot 10^{20} + 391$ at
$\omega$-layers $0, 5$, $r = 31^2 \cdot 16^9 \cdot 10^{20} + 406$ at $\omega$-layers $1, 4$, and
$r = 31^2 \cdot 16^{10} \cdot 10^{19} + 412$ at $\omega$-layers $2, 3$. -/
theorem rDegree_layer_five :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    layerRDegree 5 0 = s ∧ layerRDegree 5 1 = t ∧ layerRDegree 5 2 = w ∧
      layerRDegree 5 3 = w ∧ layerRDegree 5 4 = t ∧ layerRDegree 5 5 = s := by
  rcases layerDegree_five_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  dsimp only
  simp only [layerRDegree_def, layerSumDegree_five, layerProdDegree_five,
    hd0, hd1, hd2, hd3, hd4, hd5]; norm_num

/-- **Balaban index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$J(G_{D(n)}) = \frac{211}{362} \cdot
\frac{19353 + 260\sqrt{1426} + 920\sqrt{403} + 1550\sqrt{598}}{9269}$. -/
theorem balabanIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).balabanIndex =
      (211 / 362 : ℝ) *
        ((19353 + 260 * Real.sqrt 1426 + 920 * Real.sqrt 403 + 1550 * Real.sqrt 598) / 9269) := by
  rcases layerTransmission_five_vals with ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩
  rw [balabanIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_five (fun x y : ℕ ↦ 1 / Real.sqrt ((x : ℝ) * (y : ℝ)))
      (fun _ _ ↦ by rw [mul_comm]) (layerTransmission 5) ht0 ht1 ht2 ht3 ht4 ht5]
  simp only [one_div_sqrt_nat_mul_self]
  have h31_46 : (1 : ℝ) / Real.sqrt ((31 : ℕ) * (46 : ℕ)) = Real.sqrt 1426 / (1 * 1426) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  have h31_52 : (1 : ℝ) / Real.sqrt ((31 : ℕ) * (52 : ℕ)) = Real.sqrt 403 / (2 * 403) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  have h46_52 : (1 : ℝ) / Real.sqrt ((46 : ℕ) * (52 : ℕ)) = Real.sqrt 598 / (2 * 598) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  rw [h31_46, h31_52, h46_52]; norm_num; ring

/-- **Degree distance index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$DD(G_{D(n)}) = 19682$. -/
theorem degreeDistanceIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).degreeDistanceIndex = 19682 := by
  rw [degreeDistanceIndex_divisorFunctionGraph_eq h, firstZagrebIndex_five h]; norm_num

/-- **Second Zagreb index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$M_2(G_{D(n)}) = 47401$. -/
theorem secondZagrebIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).secondZagrebIndex = 47401 := by
  rcases layerDegree_five_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  rw [secondZagrebIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_five (fun x y : ℕ ↦ (x : ℝ) * (y : ℝ))
      (fun _ _ ↦ mul_comm _ _) (layerDegree 5) hd0 hd1 hd2 hd3 hd4 hd5]; norm_num

/-- **Gutman index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$\mathrm{Gut}(G_{D(n)}) = 124201$. -/
theorem gutmanIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).gutmanIndex = 124201 := by
  rw [gutmanIndex_divisorFunctionGraph_eq h, firstZagrebIndex_five h,
    secondZagrebIndex_divisorFunctionGraph_five h]; norm_num

/-- **Harmonic index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$Hm(G_{D(n)}) = 45901681 / 3106324$. -/
theorem harmonicIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).harmonicIndex = 45901681 / 3106324 := by
  rcases layerDegree_five_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  rw [harmonicIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_five (fun x y : ℕ ↦ 2 / ((x : ℝ) + (y : ℝ)))
      (fun _ _ ↦ by rw [add_comm]) (layerDegree 5) hd0 hd1 hd2 hd3 hd4 hd5]; norm_num

/-- **First $R$-index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$R^1(G_{D(n)}) = 2s^2 + 10t^2 + 20w^2$ where $s = 31 \cdot 16^{10} \cdot 10^{20} + 391$,
$t = 31^2 \cdot 16^9 \cdot 10^{20} + 406$, and $w = 31^2 \cdot 16^{10} \cdot 10^{19} + 412$. -/
theorem firstRIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    firstRIndex (divisorFunctionGraph n) = 2 * s ^ 2 + 10 * t ^ 2 + 20 * w ^ 2 := by
  rcases rDegree_layer_five with ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩
  rcases choose_five_vals with ⟨c0, c1, c2, c3, c4, c5⟩
  dsimp only at hr0 hr1 hr2 hr3 hr4 hr5 ⊢
  rw [firstRIndex_divisorFunctionGraph_eq_layerSum h, sum_range_six,
    hr0, hr1, hr2, hr3, hr4, hr5, c0, c1, c2, c3, c4, c5]
  ring

/-- **Second $R$-index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$R^2(G_{D(n)}) = s^2 + 20st + 40sw + 20t^2 + 100tw + 30w^2$ where
$s = 31 \cdot 16^{10} \cdot 10^{20} + 391$, $t = 31^2 \cdot 16^9 \cdot 10^{20} + 406$, and
$w = 31^2 \cdot 16^{10} \cdot 10^{19} + 412$. -/
theorem secondRIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    secondRIndex (divisorFunctionGraph n) =
      s ^ 2 + 20 * s * t + 40 * s * w + 20 * t ^ 2 + 100 * t * w + 30 * w ^ 2 := by
  rcases rDegree_layer_five with ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩
  dsimp only at hr0 hr1 hr2 hr3 hr4 hr5 ⊢
  rw [secondRIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_five_nat (fun x y ↦ x * y) (fun _ _ ↦ mul_comm _ _)
      (layerRDegree 5) hr0 hr1 hr2 hr3 hr4 hr5]
  ring

/-- **Third $R$-index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$R^3(G_{D(n)}) = 62s + 160t + 200w$ where $s = 31 \cdot 16^{10} \cdot 10^{20} + 391$,
$t = 31^2 \cdot 16^9 \cdot 10^{20} + 406$, and $w = 31^2 \cdot 16^{10} \cdot 10^{19} + 412$. -/
theorem thirdRIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    thirdRIndex (divisorFunctionGraph n) = 62 * s + 160 * t + 200 * w := by
  rcases rDegree_layer_five with ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩
  dsimp only at hr0 hr1 hr2 hr3 hr4 hr5 ⊢
  rw [thirdRIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_five_nat (fun x y ↦ x + y) (fun _ _ ↦ add_comm _ _)
      (layerRDegree 5) hr0 hr1 hr2 hr3 hr4 hr5]
  ring

/-- **Randić index of $\Gamma_5$**: for any $5$-dprime integer $n$,
$R(G_{D(n)}) = \frac{531 + 20\sqrt{31} + 16\sqrt{310} + 310\sqrt{10}}{124}$. -/
theorem randicIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).degreeTopologicalIndex SimpleGraph.randicWeight =
      (531 + 20 * Real.sqrt 31 + 16 * Real.sqrt 310 + 310 * Real.sqrt 10) / 124 := by
  rcases layerDegree_five_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  rw [randicIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_five (fun x y : ℕ ↦ 1 / Real.sqrt ((x : ℝ) * (y : ℝ)))
      (fun _ _ ↦ by rw [mul_comm]) (layerDegree 5) hd0 hd1 hd2 hd3 hd4 hd5]
  simp only [one_div_sqrt_nat_mul_self]
  have h31_16 : (1 : ℝ) / Real.sqrt ((31 : ℕ) * (16 : ℕ)) = Real.sqrt 31 / (4 * 31) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  have h31_10 : (1 : ℝ) / Real.sqrt ((31 : ℕ) * (10 : ℕ)) = Real.sqrt 310 / (1 * 310) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  have h16_10 : (1 : ℝ) / Real.sqrt ((16 : ℕ) * (10 : ℕ)) = Real.sqrt 10 / (4 * 10) :=
    one_div_sqrt_eq (by norm_num) (by norm_num) (by norm_num)
  rw [h31_16, h31_10, h16_10]
  norm_num
  ring

/-- **Mostar index of $\Gamma_5$**: for any $5$-dprime integer $n$, $Mo(G_{D(n)}) = 1740$. -/
theorem mostarIndex_divisorFunctionGraph_five {n : ℕ} (h : IsKDPrime 5 n) :
    (divisorFunctionGraph n).mostarIndex = 1740 := by
  rcases layerDegree_five_vals with ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
  rw [mostarIndex_divisorFunctionGraph_eq_layerSum h,
    symm_edge_layerSum_five_nat (fun x y : ℕ ↦ Int.natAbs ((x : ℤ) - (y : ℤ)))
      (fun _ _ ↦ by rw [← Int.natAbs_neg, neg_sub]) (layerDegree 5) hd0 hd1 hd2 hd3 hd4 hd5]
  decide

/-- Combined evaluation of all ten topological indices ($J$, $DD$, $\mathrm{Gut}$, $Hm$, $R^1$,
$R^2$, $R^3$, $R$, $M_2$, $Mo$) of the $5$-dprime divisor function graph $\Gamma_5$. -/
theorem gamma5_indices_theorem {n : ℕ} (h : IsKDPrime 5 n) :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    (divisorFunctionGraph n).balabanIndex =
        (211 / 362 : ℝ) *
          ((19353 + 260 * Real.sqrt 1426 + 920 * Real.sqrt 403 + 1550 * Real.sqrt 598) /
            9269) ∧
      (divisorFunctionGraph n).degreeDistanceIndex = 19682 ∧
      (divisorFunctionGraph n).gutmanIndex = 124201 ∧
      (divisorFunctionGraph n).harmonicIndex = 45901681 / 3106324 ∧
      firstRIndex (divisorFunctionGraph n) = 2 * s ^ 2 + 10 * t ^ 2 + 20 * w ^ 2 ∧
      secondRIndex (divisorFunctionGraph n) =
        s ^ 2 + 20 * s * t + 40 * s * w + 20 * t ^ 2 + 100 * t * w + 30 * w ^ 2 ∧
      thirdRIndex (divisorFunctionGraph n) = 62 * s + 160 * t + 200 * w ∧
      (divisorFunctionGraph n).degreeTopologicalIndex SimpleGraph.randicWeight =
        (531 + 20 * Real.sqrt 31 + 16 * Real.sqrt 310 + 310 * Real.sqrt 10) / 124 ∧
      (divisorFunctionGraph n).secondZagrebIndex = 47401 ∧
      (divisorFunctionGraph n).mostarIndex = 1740 :=
  ⟨balabanIndex_divisorFunctionGraph_five h, degreeDistanceIndex_divisorFunctionGraph_five h,
    gutmanIndex_divisorFunctionGraph_five h, harmonicIndex_divisorFunctionGraph_five h,
    firstRIndex_divisorFunctionGraph_five h, secondRIndex_divisorFunctionGraph_five h,
    thirdRIndex_divisorFunctionGraph_five h, randicIndex_divisorFunctionGraph_five h,
    secondZagrebIndex_divisorFunctionGraph_five h, mostarIndex_divisorFunctionGraph_five h⟩

/-- Concrete evaluation of all ten topological indices on $G_{D(2310)}$
($2310 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$). -/
theorem divisorFunctionGraph_2310_indices :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    (divisorFunctionGraph 2310).balabanIndex =
        (211 / 362 : ℝ) *
          ((19353 + 260 * Real.sqrt 1426 + 920 * Real.sqrt 403 + 1550 * Real.sqrt 598) /
            9269) ∧
      (divisorFunctionGraph 2310).degreeDistanceIndex = 19682 ∧
      (divisorFunctionGraph 2310).gutmanIndex = 124201 ∧
      (divisorFunctionGraph 2310).harmonicIndex = 45901681 / 3106324 ∧
      firstRIndex (divisorFunctionGraph 2310) = 2 * s ^ 2 + 10 * t ^ 2 + 20 * w ^ 2 ∧
      secondRIndex (divisorFunctionGraph 2310) =
        s ^ 2 + 20 * s * t + 40 * s * w + 20 * t ^ 2 + 100 * t * w + 30 * w ^ 2 ∧
      thirdRIndex (divisorFunctionGraph 2310) = 62 * s + 160 * t + 200 * w ∧
      (divisorFunctionGraph 2310).degreeTopologicalIndex SimpleGraph.randicWeight =
        (531 + 20 * Real.sqrt 31 + 16 * Real.sqrt 310 + 310 * Real.sqrt 10) / 124 ∧
      (divisorFunctionGraph 2310).secondZagrebIndex = 47401 ∧
      (divisorFunctionGraph 2310).mostarIndex = 1740 :=
  gamma5_indices_theorem isKDPrime_five_2310

end Gamma5

end Papers.arxiv_2111_02183
