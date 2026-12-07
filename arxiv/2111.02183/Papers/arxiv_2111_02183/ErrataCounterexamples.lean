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

/-!
# Explicit Counterexamples for Source Discrepancies on $k$-dprime Divisor Function Graphs

This module formalizes (under standard Lean axioms) explicit machine-checked counterexamples (`≠`)
on genuine $k$-dprime divisor function graphs ($n = 1, 2, 30, 210, 2310$ for $k = 0, 1, 3, 4, 5$)
refuting every unamended erroneous formula in compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`).

## Main declarations

- `Papers.arxiv_2111_02183.diam_divisorFunctionGraph_one_ne_two`,
  `Papers.arxiv_2111_02183.diam_divisorFunctionGraph_two_ne_two`: explicit $0$-dprime ($n = 1$,
  $\mathrm{diam} = 0$) and $1$-dprime ($n = 2$, $\mathrm{diam} = 1$) counterexamples to the
  unqualified claim $\mathrm{diam}(\Gamma_k) = 2$.
- `Papers.arxiv_2111_02183.secondRIndex_divisorFunctionGraph_thirty_ne_paper`,
  `Papers.arxiv_2111_02183.thirdRIndex_divisorFunctionGraph_thirty_ne_paper`: explicit
  $3$-dprime ($n = 30$) counterexamples refuting $R^2(\Gamma_3) = s^2 + 12st + 15t^2$ (true value
  $s^2 + 12st + 6t^2$) and $R^3(\Gamma_3) = 14s + 42t$ (true value $14s + 24t$).
- `Papers.arxiv_2111_02183.degreeDistanceIndex_divisorFunctionGraph_210_ne_paper`,
  `Papers.arxiv_2111_02183.gutmanIndex_divisorFunctionGraph_210_ne_paper`,
  `Papers.arxiv_2111_02183.rIndices_divisorFunctionGraph_210_ne_paper`,
  `Papers.arxiv_2111_02183.rIndices_divisorFunctionGraph_210_ne_paper_forall_w`,
  `Papers.arxiv_2111_02183.secondZagrebIndex_divisorFunctionGraph_210_ne_paper`,
  `Papers.arxiv_2111_02183.secondZagrebIndex_divisorFunctionGraph_210_ne_47401`: explicit
  $4$-dprime ($n = 210$) counterexamples refuting the printed $\Gamma_4$ values $DD = 3712$,
  $\mathrm{Gut} = 10557$ (and proof-line $\mathrm{Gut} = 3712$), $R^1/R^2/R^3$, $M_2 = 3993$, and
  the $\Gamma_5$-theorem subscript typo $M_2(\Gamma_4) = 47401$.
- `Papers.arxiv_2111_02183.secondRIndex_divisorFunctionGraph_2310_ne_paper`,
  `Papers.arxiv_2111_02183.thirdRIndex_divisorFunctionGraph_2310_ne_paper`,
  `Papers.arxiv_2111_02183.mostarIndex_divisorFunctionGraph_2310_ne_paper`: explicit $5$-dprime
  ($n = 2310$) counterexamples refuting the printed $\Gamma_5$ formulas for $R^2(\Gamma_5)$,
  $R^3(\Gamma_5)$, and $Mo(\Gamma_5) = 1720$ (true value $1740$).

## Source correspondence

Documents and refutes all compiled-source discrepancies in `CLSUResearch.tex`
(`arXiv:2111.02183v2`):
- Diameter Corollary (lines 365–367): `diam_divisorFunctionGraph_one_ne_two`,
  `diam_divisorFunctionGraph_two_ne_two`.
- $\Gamma_3$ indices theorem (lines 642, 646, 723, 732):
  `secondRIndex_divisorFunctionGraph_thirty_ne_paper`,
  `thirdRIndex_divisorFunctionGraph_thirty_ne_paper`.
- $\Gamma_4$ indices theorem (lines 746, 750, 758–769, 776, 826):
  `degreeDistanceIndex_divisorFunctionGraph_210_ne_paper`,
  `gutmanIndex_divisorFunctionGraph_210_ne_paper`,
  `rIndices_divisorFunctionGraph_210_ne_paper`,
  `rIndices_divisorFunctionGraph_210_ne_paper_forall_w`,
  `secondZagrebIndex_divisorFunctionGraph_210_ne_paper`.
- $\Gamma_5$ indices theorem (lines 855, 859, 869, 873):
  `secondZagrebIndex_divisorFunctionGraph_210_ne_47401`,
  `secondRIndex_divisorFunctionGraph_2310_ne_paper`,
  `thirdRIndex_divisorFunctionGraph_2310_ne_paper`,
  `mostarIndex_divisorFunctionGraph_2310_ne_paper`.
-/

public section

namespace Papers.arxiv_2111_02183

open Finset
open scoped ArithmeticFunction.omega Finset

/-! ### 1. Finite Layer-Sum and Layer-Product Unrolling Helpers -/

section LayerHelpers

private lemma sum_range_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.range 4, f j = f 0 + f 1 + f 2 + f 3 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_five {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.range 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_six {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ Finset.range 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma prod_range_four {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.range 4, f j = f 0 * f 1 * f 2 * f 3 := by
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]

private lemma prod_range_five {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.range 5, f j = f 0 * f 1 * f 2 * f 3 * f 4 := by
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]

private lemma prod_range_six {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ j ∈ Finset.range 6, f j = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]

private lemma sum_ioc_three {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.Ioc i 3, g i j) =
      g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3 := by
  rw [sum_range_four]
  have h0 : Finset.Ioc 0 3 = {1, 2, 3} := by decide
  have h1 : Finset.Ioc 1 3 = {2, 3} := by decide
  have h2 : Finset.Ioc 2 3 = {3} := by decide
  have h3 : Finset.Ioc 3 3 = ∅ := by decide
  rw [h0, h1, h2, h3]
  simp [add_assoc]

private lemma sum_ioc_four {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.Ioc i 4, g i j) =
      g 0 1 + g 0 2 + g 0 3 + g 0 4 + g 1 2 + g 1 3 + g 1 4 + g 2 3 + g 2 4 + g 3 4 := by
  rw [sum_range_five]
  have h0 : Finset.Ioc 0 4 = {1, 2, 3, 4} := by decide
  have h1 : Finset.Ioc 1 4 = {2, 3, 4} := by decide
  have h2 : Finset.Ioc 2 4 = {3, 4} := by decide
  have h3 : Finset.Ioc 3 4 = {4} := by decide
  have h4 : Finset.Ioc 4 4 = ∅ := by decide
  rw [h0, h1, h2, h3, h4]
  simp [add_assoc]

private lemma sum_ioc_five {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range 6, ∑ j ∈ Finset.Ioc i 5, g i j) =
      g 0 1 + g 0 2 + g 0 3 + g 0 4 + g 0 5 +
        g 1 2 + g 1 3 + g 1 4 + g 1 5 +
        g 2 3 + g 2 4 + g 2 5 +
        g 3 4 + g 3 5 +
        g 4 5 := by
  rw [sum_range_six]
  have h0 : Finset.Ioc 0 5 = {1, 2, 3, 4, 5} := by decide
  have h1 : Finset.Ioc 1 5 = {2, 3, 4, 5} := by decide
  have h2 : Finset.Ioc 2 5 = {3, 4, 5} := by decide
  have h3 : Finset.Ioc 3 5 = {4, 5} := by decide
  have h4 : Finset.Ioc 4 5 = {5} := by decide
  have h5 : Finset.Ioc 5 5 = ∅ := by decide
  rw [h0, h1, h2, h3, h4, h5]
  simp [add_assoc]

private lemma choose_four_two : Nat.choose 4 2 = 6 := by decide

private lemma choose_five_two : Nat.choose 5 2 = 10 := by decide

private lemma choose_five_three : Nat.choose 5 3 = 10 := by decide

private lemma layerProdDegree_three_eq : layerProdDegree 3 = 7 ^ 2 * 4 ^ 6 := by
  rw [layerProdDegree_apply, prod_range_four]
  simp only [layerDegree_apply]
  norm_num

private lemma layerRDegree_three_vals :
    layerRDegree 3 0 = 7 * 4 ^ 6 + 31 ∧
      layerRDegree 3 1 = 7 ^ 2 * 4 ^ 5 + 34 ∧
      layerRDegree 3 2 = 7 ^ 2 * 4 ^ 5 + 34 ∧
      layerRDegree 3 3 = 7 * 4 ^ 6 + 31 := by
  simp only [layerRDegree_apply, layerSumDegree_apply, layerProdDegree_three_eq,
    layerDegree_apply]
  norm_num

private lemma layerProdDegree_four_eq : layerProdDegree 4 = 15 ^ 2 * 8 ^ 8 * 6 ^ 6 := by
  rw [layerProdDegree_apply, prod_range_five]
  simp only [layerDegree_apply, choose_four_two]
  norm_num

private lemma layerRDegree_four_vals :
    layerRDegree 4 0 = 15 * 8 ^ 8 * 6 ^ 6 + 115 ∧
      layerRDegree 4 1 = 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122 ∧
      layerRDegree 4 2 = 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124 ∧
      layerRDegree 4 3 = 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122 ∧
      layerRDegree 4 4 = 15 * 8 ^ 8 * 6 ^ 6 + 115 := by
  simp only [layerRDegree_apply, layerSumDegree_apply, layerProdDegree_four_eq,
    layerDegree_apply]
  norm_num

private lemma layerProdDegree_five_eq : layerProdDegree 5 = 31 ^ 2 * 16 ^ 10 * 10 ^ 20 := by
  rw [layerProdDegree_apply, prod_range_six]
  simp only [layerDegree_apply, choose_five_two, choose_five_three]
  norm_num

private lemma layerRDegree_five_vals :
    layerRDegree 5 0 = 31 * 16 ^ 10 * 10 ^ 20 + 391 ∧
      layerRDegree 5 1 = 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406 ∧
      layerRDegree 5 2 = 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412 ∧
      layerRDegree 5 3 = 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412 ∧
      layerRDegree 5 4 = 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406 ∧
      layerRDegree 5 5 = 31 * 16 ^ 10 * 10 ^ 20 + 391 := by
  simp only [layerRDegree_apply, layerSumDegree_apply, layerProdDegree_five_eq,
    layerDegree_apply]
  norm_num

end LayerHelpers

/-! ### 2. Diameter Counterexamples ($k = 0$, $n = 1$ and $k = 1$, $n = 2$) -/

section DiameterCounterexamples

/-- Counterexample on the $0$-dprime divisor function graph $G_{D(1)}$ showing that
$\mathrm{diam}(G_{D(1)}) = 0 \neq 2$. -/
theorem diam_divisorFunctionGraph_one_ne_two :
    IsKDPrime 0 1 ∧ (divisorFunctionGraph 1).diam ≠ 2 := by
  refine ⟨isKDPrime_zero_one, ?_⟩
  rw [diam_divisorFunctionGraph_zero isKDPrime_zero_one]
  decide

/-- Counterexample on the $1$-dprime divisor function graph $G_{D(2)}$ showing that
$\mathrm{diam}(G_{D(2)}) = 1 \neq 2$. -/
theorem diam_divisorFunctionGraph_two_ne_two :
    IsKDPrime 1 2 ∧ (divisorFunctionGraph 2).diam ≠ 2 := by
  refine ⟨isKDPrime_one_two, ?_⟩
  rw [diam_divisorFunctionGraph_one isKDPrime_one_two]
  decide

end DiameterCounterexamples

/-! ### 3. Counterexamples on $\Gamma_3$ ($k = 3$, $n = 30$) -/

section Gamma3Counterexamples

private lemma secondRIndex_thirty_eq :
    let s := 7 * 4 ^ 6 + 31
    let t := 7 ^ 2 * 4 ^ 5 + 34
    secondRIndex (divisorFunctionGraph 30) = s ^ 2 + 12 * s * t + 6 * t ^ 2 := by
  dsimp only
  rcases layerRDegree_three_vals with ⟨h0, h1, h2, h3⟩
  rw [secondRIndex_divisorFunctionGraph_eq_layerSum isKDPrime_three_thirty, sum_ioc_three,
    h0, h1, h2, h3]
  norm_num

private lemma thirdRIndex_thirty_eq :
    let s := 7 * 4 ^ 6 + 31
    let t := 7 ^ 2 * 4 ^ 5 + 34
    thirdRIndex (divisorFunctionGraph 30) = 14 * s + 24 * t := by
  dsimp only
  rcases layerRDegree_three_vals with ⟨h0, h1, h2, h3⟩
  rw [thirdRIndex_divisorFunctionGraph_eq_vertexLayerSum isKDPrime_three_thirty, sum_range_four,
    h0, h1, h2, h3]
  simp only [layerDegree_apply]
  norm_num

/-- Counterexample on the $3$-dprime divisor function graph $G_{D(30)}$ refuting the unamended
formula $R^2(\Gamma_3) = s^2 + 12st + 15t^2$ (the true coefficient of $t^2$ is $6$, not $15$). -/
theorem secondRIndex_divisorFunctionGraph_thirty_ne_paper :
    let s := 7 * 4 ^ 6 + 31
    let t := 7 ^ 2 * 4 ^ 5 + 34
    IsKDPrime 3 30 ∧
      secondRIndex (divisorFunctionGraph 30) ≠ s ^ 2 + 12 * s * t + 15 * t ^ 2 := by
  dsimp only
  refine ⟨isKDPrime_three_thirty, ?_⟩
  rw [secondRIndex_thirty_eq]
  norm_num

/-- Counterexample on the $3$-dprime divisor function graph $G_{D(30)}$ refuting the unamended
formula $R^3(\Gamma_3) = 14s + 42t$ (the true coefficient of $t$ is $24$, not $42$). -/
theorem thirdRIndex_divisorFunctionGraph_thirty_ne_paper :
    let s := 7 * 4 ^ 6 + 31
    let t := 7 ^ 2 * 4 ^ 5 + 34
    IsKDPrime 3 30 ∧ thirdRIndex (divisorFunctionGraph 30) ≠ 14 * s + 42 * t := by
  dsimp only
  refine ⟨isKDPrime_three_thirty, ?_⟩
  rw [thirdRIndex_thirty_eq]
  norm_num

end Gamma3Counterexamples

/-! ### 4. Counterexamples on $\Gamma_4$ ($k = 4$, $n = 210$) -/

section Gamma4Counterexamples

private lemma degreeDistanceIndex_210_eq :
    (divisorFunctionGraph 210).degreeDistanceIndex = 2722 := by
  rw [degreeDistanceIndex_divisorFunctionGraph_eq_layerSum isKDPrime_four_210, sum_range_five]
  norm_num [layerDegree_apply, choose_four_two]

private lemma secondZagrebIndex_210_eq :
    (divisorFunctionGraph 210).secondZagrebIndex = 5145 := by
  rw [secondZagrebIndex_divisorFunctionGraph_eq_layerSum isKDPrime_four_210, sum_ioc_four]
  norm_num [layerDegree_apply, choose_four_two]

private lemma gutmanIndex_210_eq :
    (divisorFunctionGraph 210).gutmanIndex = 10577 := by
  rw [gutmanIndex_divisorFunctionGraph_eq isKDPrime_four_210,
    firstZagrebIndex_divisorFunctionGraph_eq_layerSum isKDPrime_four_210, sum_range_five,
    secondZagrebIndex_210_eq]
  norm_num [layerDegree_apply, choose_four_two]

private lemma firstRIndex_210_eq :
    let s₄ := 15 * 8 ^ 8 * 6 ^ 6 + 115
    let t₄ := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w₄ := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    firstRIndex (divisorFunctionGraph 210) = 2 * s₄ ^ 2 + 8 * t₄ ^ 2 + 6 * w₄ ^ 2 := by
  dsimp only
  rcases layerRDegree_four_vals with ⟨h0, h1, h2, h3, h4⟩
  rw [firstRIndex_divisorFunctionGraph_eq_layerSum isKDPrime_four_210, sum_range_five,
    h0, h1, h2, h3, h4]
  norm_num [choose_four_two]

private lemma secondRIndex_210_eq :
    let s₄ := 15 * 8 ^ 8 * 6 ^ 6 + 115
    let t₄ := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w₄ := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    secondRIndex (divisorFunctionGraph 210) =
      s₄ ^ 2 + 16 * s₄ * t₄ + 12 * s₄ * w₄ + 12 * t₄ ^ 2 + 24 * t₄ * w₄ := by
  dsimp only
  rcases layerRDegree_four_vals with ⟨h0, h1, h2, h3, h4⟩
  rw [secondRIndex_divisorFunctionGraph_eq_layerSum isKDPrime_four_210, sum_ioc_four,
    h0, h1, h2, h3, h4]
  norm_num [choose_four_two]

private lemma thirdRIndex_210_eq :
    let s₄ := 15 * 8 ^ 8 * 6 ^ 6 + 115
    let t₄ := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w₄ := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    thirdRIndex (divisorFunctionGraph 210) = 30 * s₄ + 64 * t₄ + 36 * w₄ := by
  dsimp only
  rcases layerRDegree_four_vals with ⟨h0, h1, h2, h3, h4⟩
  rw [thirdRIndex_divisorFunctionGraph_eq_vertexLayerSum isKDPrime_four_210, sum_range_five,
    h0, h1, h2, h3, h4]
  norm_num [layerDegree_apply, choose_four_two]

/-- Counterexample on the $4$-dprime divisor function graph $G_{D(210)}$ refuting the unamended
value $DD(\Gamma_4) = 3712$ (the true value is $2722$). -/
theorem degreeDistanceIndex_divisorFunctionGraph_210_ne_paper :
    IsKDPrime 4 210 ∧ (divisorFunctionGraph 210).degreeDistanceIndex ≠ 3712 := by
  refine ⟨isKDPrime_four_210, ?_⟩
  rw [degreeDistanceIndex_210_eq]
  norm_num

/-- Counterexample on the $4$-dprime divisor function graph $G_{D(210)}$ refuting both the
statement value $\mathrm{Gut}(\Gamma_4) = 10557$ and the proof-conclusion value
$\mathrm{Gut}(\Gamma_4) = 3712$ (the true value is $10577$). -/
theorem gutmanIndex_divisorFunctionGraph_210_ne_paper :
    IsKDPrime 4 210 ∧
      (divisorFunctionGraph 210).gutmanIndex ≠ 10557 ∧
      (divisorFunctionGraph 210).gutmanIndex ≠ 3712 := by
  refine ⟨isKDPrime_four_210, ?_, ?_⟩ <;>
  · rw [gutmanIndex_210_eq]
    norm_num

/-- Counterexample on the $4$-dprime divisor function graph $G_{D(210)}$ refuting the unamended
polynomials for $R^2(\Gamma_4)$ and $R^3(\Gamma_4)$ at the true $\Gamma_4$ layer $R$-degrees
$(s_4, t_4, w_4)$ as well as $R^1(\Gamma_4)$ at the printed $\Gamma_5$ parameters
$(s_5, t_5, w_5)$. -/
theorem rIndices_divisorFunctionGraph_210_ne_paper :
    let s₄ := 15 * 8 ^ 8 * 6 ^ 6 + 115
    let t₄ := 15 ^ 2 * 8 ^ 7 * 6 ^ 6 + 122
    let w₄ := 15 ^ 2 * 8 ^ 8 * 6 ^ 5 + 124
    let s₅ := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t₅ := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w₅ := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    IsKDPrime 4 210 ∧
      secondRIndex (divisorFunctionGraph 210) ≠
        s₄ ^ 2 + 16 * s₄ * t₄ + 6 * s₄ * w₄ + 15 * t₄ ^ 2 + 24 * t₄ * w₄ ∧
      thirdRIndex (divisorFunctionGraph 210) ≠ 24 * s₄ + 70 * t₄ + 30 * w₄ ∧
      firstRIndex (divisorFunctionGraph 210) ≠ 2 * s₅ ^ 2 + 8 * t₅ ^ 2 + 6 * w₅ ^ 2 := by
  dsimp only
  refine ⟨isKDPrime_four_210, ?_, ?_, ?_⟩
  · rw [secondRIndex_210_eq]
    norm_num
  · rw [thirdRIndex_210_eq]
    norm_num
  · rw [firstRIndex_210_eq]
    norm_num

/-- Counterexample on $G_{D(210)}$ showing that with the literally printed parameters
$s_5 = 31 \cdot 16^{10} \cdot 10^{20} + 391$ and $t_5 = 31^2 \cdot 16^9 \cdot 10^{20} + 406$,
no choice of the omitted parameter $w \in \mathbb{N}$ makes any of $R^1(\Gamma_4)$,
$R^2(\Gamma_4)$, or $R^3(\Gamma_4)$ match its printed formula. -/
theorem rIndices_divisorFunctionGraph_210_ne_paper_forall_w :
    let s₅ := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t₅ := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    IsKDPrime 4 210 ∧
      (∀ w : ℕ, firstRIndex (divisorFunctionGraph 210) ≠ 2 * s₅ ^ 2 + 8 * t₅ ^ 2 + 6 * w ^ 2) ∧
      (∀ w : ℕ,
        secondRIndex (divisorFunctionGraph 210) ≠
          s₅ ^ 2 + 16 * s₅ * t₅ + 6 * s₅ * w + 15 * t₅ ^ 2 + 24 * t₅ * w) ∧
      (∀ w : ℕ, thirdRIndex (divisorFunctionGraph 210) ≠ 24 * s₅ + 70 * t₅ + 30 * w) := by
  dsimp only
  refine ⟨isKDPrime_four_210, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hlt : firstRIndex (divisorFunctionGraph 210) <
        2 * (31 * 16 ^ 10 * 10 ^ 20 + 391) ^ 2 := by
      rw [firstRIndex_210_eq]
      norm_num
    omega
  · have hlt : secondRIndex (divisorFunctionGraph 210) <
        (31 * 16 ^ 10 * 10 ^ 20 + 391) ^ 2 := by
      rw [secondRIndex_210_eq]
      norm_num
    omega
  · have hlt : thirdRIndex (divisorFunctionGraph 210) <
        24 * (31 * 16 ^ 10 * 10 ^ 20 + 391) := by
      rw [thirdRIndex_210_eq]
      norm_num
    omega

/-- Counterexample on the $4$-dprime divisor function graph $G_{D(210)}$ refuting the unamended
value $M_2(\Gamma_4) = 3993$ (the true value is $5145$). -/
theorem secondZagrebIndex_divisorFunctionGraph_210_ne_paper :
    IsKDPrime 4 210 ∧ (divisorFunctionGraph 210).secondZagrebIndex ≠ 3993 := by
  refine ⟨isKDPrime_four_210, ?_⟩
  rw [secondZagrebIndex_210_eq]
  norm_num

/-- Counterexample on $G_{D(210)}$ refuting the literal subscript typo $M_2(\Gamma_4) = 47401$
printed in the $\Gamma_5$ display equation (where $47401$ is $M_2(\Gamma_5)$ while
$M_2(\Gamma_4) = 5145$). -/
theorem secondZagrebIndex_divisorFunctionGraph_210_ne_47401 :
    IsKDPrime 4 210 ∧ (divisorFunctionGraph 210).secondZagrebIndex ≠ 47401 := by
  refine ⟨isKDPrime_four_210, ?_⟩
  rw [secondZagrebIndex_210_eq]
  norm_num

end Gamma4Counterexamples

/-! ### 5. Counterexamples on $\Gamma_5$ ($k = 5$, $n = 2310$) -/

section Gamma5Counterexamples

private lemma secondRIndex_2310_eq :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    secondRIndex (divisorFunctionGraph 2310) =
      s ^ 2 + 20 * s * t + 40 * s * w + 20 * t ^ 2 + 100 * t * w + 30 * w ^ 2 := by
  dsimp only
  rcases layerRDegree_five_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [secondRIndex_divisorFunctionGraph_eq_layerSum isKDPrime_five_2310, sum_ioc_five,
    h0, h1, h2, h3, h4, h5]
  norm_num [choose_four_two, choose_five_two, choose_five_three]

private lemma thirdRIndex_2310_eq :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    thirdRIndex (divisorFunctionGraph 2310) = 62 * s + 160 * t + 200 * w := by
  dsimp only
  rcases layerRDegree_five_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [thirdRIndex_divisorFunctionGraph_eq_vertexLayerSum isKDPrime_five_2310, sum_range_six,
    h0, h1, h2, h3, h4, h5]
  norm_num [layerDegree_apply, choose_five_two, choose_five_three]

private lemma mostarIndex_2310_eq :
    (divisorFunctionGraph 2310).mostarIndex = 1740 := by
  rw [mostarIndex_divisorFunctionGraph_eq_layerSum isKDPrime_five_2310, sum_ioc_five]
  norm_num [layerDegree_apply, choose_four_two, choose_five_two, choose_five_three]

/-- Counterexample on the $5$-dprime divisor function graph $G_{D(2310)}$ refuting the unamended
formula $R^2(\Gamma_5) = s^2 + 20st + 30sw + 20t^2 + 100tw + 30w^2$ (the true coefficient of $sw$
is $40$, not $30$). -/
theorem secondRIndex_divisorFunctionGraph_2310_ne_paper :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    IsKDPrime 5 2310 ∧
      secondRIndex (divisorFunctionGraph 2310) ≠
        s ^ 2 + 20 * s * t + 30 * s * w + 20 * t ^ 2 + 100 * t * w + 30 * w ^ 2 := by
  dsimp only
  refine ⟨isKDPrime_five_2310, ?_⟩
  rw [secondRIndex_2310_eq]
  norm_num

/-- Counterexample on the $5$-dprime divisor function graph $G_{D(2310)}$ refuting the unamended
formula $R^3(\Gamma_5) = 52s + 160t + 190w$ (the true formula is $62s + 160t + 200w$). -/
theorem thirdRIndex_divisorFunctionGraph_2310_ne_paper :
    let s := 31 * 16 ^ 10 * 10 ^ 20 + 391
    let t := 31 ^ 2 * 16 ^ 9 * 10 ^ 20 + 406
    let w := 31 ^ 2 * 16 ^ 10 * 10 ^ 19 + 412
    IsKDPrime 5 2310 ∧
      thirdRIndex (divisorFunctionGraph 2310) ≠ 52 * s + 160 * t + 190 * w := by
  dsimp only
  refine ⟨isKDPrime_five_2310, ?_⟩
  rw [thirdRIndex_2310_eq]
  norm_num

/-- Counterexample on the $5$-dprime divisor function graph $G_{D(2310)}$ refuting the unamended
value $Mo(\Gamma_5) = 1720$ (the true value is $1740$). -/
theorem mostarIndex_divisorFunctionGraph_2310_ne_paper :
    IsKDPrime 5 2310 ∧ (divisorFunctionGraph 2310).mostarIndex ≠ 1720 := by
  refine ⟨isKDPrime_five_2310, ?_⟩
  rw [mostarIndex_2310_eq]
  decide

end Gamma5Counterexamples

end Papers.arxiv_2111_02183
