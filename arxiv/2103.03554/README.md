# On the Solutions of Second Order Difference Equations with Variable Coefficients (`arXiv:2103.03554v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of S. Kadyrov, N. Shynarbek, and A. Orynbassar, *On the solutions of
second order difference equations with variable coefficients* (`arXiv:2103.03554v2`, submitted
2021-03-05, revised 2024-02-01).

All theorems, lemmas, corollaries, continued fraction constructions, and both Ramanujan Machine
$\pi^2$ evaluations are proved unconditionally under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with two literal statement typos in the `v2` preprint documented
by compiling counterexamples and repaired in full (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *On the solutions of second order difference equations with variable coefficients*
- **Author(s)**: Shirali Kadyrov, Nurdaulet Shynarbek, Alibek Orynbassar
- **Copyright**: Copyright © 2021–2024 Shirali Kadyrov, Nurdaulet Shynarbek, Alibek Orynbassar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03554 (`arXiv:2103.03554v2`, 2024-02-01); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Highlights

- **Shift-operator factorization, existence/uniqueness & closed forms (`ShiftFactorization.lean`)**:
  Defines the forward shift operator $T$ (`shiftOp`) and variable-coefficient linear difference
  operators $(T - \alpha)$ (`firstOrderOp`) and $(T^2 - b T - a)$ (`secondOrderOp`) over arbitrary
  commutative rings `R` (and specializes directly to `ℂ`). Proves Section 2 Theorem 2.1
  existence and uniqueness from initial data $y_{-1}, y_0$ (`secondOrderSol`, `exists_secondOrderSol`,
  `existsUnique_secondOrderSol`, `existsUnique_secondOrderSol_on`,
  `existsUnique_secondOrderSol_complex`, `existsUnique_homogSecondOrderSol`, `eq_of_eq_init`),
  Lemma 3.1 (Eq. (12), corrected in `v2` to `= f_n`,
  `isSecondOrderSol_iff_firstOrderOp_comp`), the non-commutativity witness
  $(T - c)(T - d) \ne (T - d)(T - c)$ (`exists_firstOrderOp_comp_ne_comm`), Theorem 1.1
  (`secondOrder_closedForm`, generalizing `n ≥ 1` to all `n : ℕ`), repaired Theorem 1.2
  (`homog_secondOrder_closedForm`), and repaired Corollary 1.3
  (`homog_secondOrder_prod_of_init_ne_zero`, `homog_secondOrder_prod_satisfies`).
- **Continued fractions & approximants (`ContinuedFractions.lean`)**: Formalizes the nested finite
  continued fraction construction of $(c_n)$ and $(d_n)$ (`revCFSeq`, `revCF`, `cfDenSeq`,
  `cfNumSeq`) using Mathlib's `GenContFract`, proves Lemma 1.4 (Eq. (8); `cfSeq_factorization`) and
  uniqueness (`eq_cfSeq_of_factorization`), builds canonical `GenContFract` approximants $A_n, B_n$
  (`approxNumSeq`, `approxDenSeq`) satisfying the recurrences Eq. (10), proves
  Section 2 Theorem 2.2 identifying $A_n / B_n$ with
  `GenContFract.convs'` whenever nested continued fraction denominators do not vanish
  (`eq_approxNumSeq_of_recurrence`, `eq_approxDenSeq_of_recurrence`,
  `approxDenSeq_ne_zero_of_ne_zero`, `genContFractOfSeq_convs_eq_convs'_of_ne_zero`,
  `convergents_eq_approxNum_div_approxDen`, `convergents_eq_approxNum_div_approxDen_forall`,
  `convergents_eq_approxNum_div_approxDen_intCast`), and proves coincidence under the
  tail-dominance bound `4 * |a_{k+2}| ≤ b_{k+1} b_{k+2}` (`genContFractOfSeq_convs_eq_convs'`).
- **Continued fractions for $\pi^2$ (`PiContinuedFractions.lean`)**: Following the Section 4
  proofs, computes $A_n$ and $B_n$ explicitly via Corollary 1.3 and Theorem 1.2, derives Sherman's
  summation identities Eqs. (3.78) and (3.75) (`hasSum_sherman_eq_3_78`,
  `hasSum_sherman_eq_3_75`) from the arcsine-squared inverse central binomial generating series,
  and proves both Theorem 1.5 and Theorem 1.6 for both
  `GenContFract.convs` and `GenContFract.convs'`.
- **Source notes & non-vacuity (`Errata.lean`)**: Provides standard-Lean-axioms counterexamples
  for the two literal statement typos remaining in `v2` — Theorem 1.2 (`thm_mainh_literal_false`)
  and Corollary 1.3 (`cor_main_literal_false`) — together with a joint standing-hypothesis
  non-vacuity witness (`standing_hypotheses_nonvacuous`).

## Module Map

| Source reference (`interacttfssample.tex`, `v2`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Eq. (1), uniqueness (`L59-64`) | `Papers.arxiv_2103_03554.eq_of_eq_init` | `ShiftFactorization.lean` |
| Theorem 1.1 (`L68-78`, proof `L240-253`) | `Papers.arxiv_2103_03554.secondOrder_closedForm`, `secondOrder_closedForm_complex`, `firstOrder_closedForm` | `ShiftFactorization.lean` |
| Theorem 1.2 (`L91-100`, repaired) | `Papers.arxiv_2103_03554.homog_secondOrder_closedForm`, `homog_secondOrder_closedForm_complex`, `thm_mainh_literal_false` | `ShiftFactorization.lean`, `Errata.lean` |
| Corollary 1.3 (`L106-112`, repaired) | `Papers.arxiv_2103_03554.homog_secondOrder_prod_of_init_ne_zero`, `homog_secondOrder_prod_satisfies`, `cor_main_literal_false` | `ShiftFactorization.lean`, `Errata.lean` |
| Lemma 1.4, Eq. (8) (`L114-123`) | `Papers.arxiv_2103_03554.cfSeq_factorization`, `cfSeq_factorization_complex`, `eq_cfSeq_of_factorization`, `ne_zero_of_factorization` | `ContinuedFractions.lean` |
| Section 2 Theorem 2.1 (`L148-161`) | `Papers.arxiv_2103_03554.secondOrderSol`, `exists_secondOrderSol`, `existsUnique_secondOrderSol`, `existsUnique_secondOrderSol_on`, `existsUnique_secondOrderSol_complex`, `existsUnique_homogSecondOrderSol` | `ShiftFactorization.lean` |
| Section 2 Theorem 2.2 (`L165-203`) | `Papers.arxiv_2103_03554.genContFractOfSeq`, `approxNumSeq`, `approxDenSeq`, `eq_approxNumSeq_of_recurrence`, `eq_approxDenSeq_of_recurrence`, `approxDenSeq_ne_zero_of_ne_zero`, `convergents_eq_approxNum_div_approxDen`, `convergents_eq_approxNum_div_approxDen_forall`, `convergents_eq_approxNum_div_approxDen_intCast` | `ContinuedFractions.lean` |
| Lemma 3.1 & Section 3 (`L213-238`) | `Papers.arxiv_2103_03554.shiftOp`, `firstOrderOp`, `secondOrderOp`, `isSecondOrderSol_iff_firstOrderOp_comp`, `isHomogSecondOrderSol_iff_firstOrderOp_comp`, `exists_firstOrderOp_comp_ne_comm` | `ShiftFactorization.lean` |
| Theorem 1.5 (`L127-130`, proof `L258-278`) | `Papers.arxiv_2103_03554.approxNumSeq_cf8`, `approxDenSeq_cf8`, `hasSum_sherman_eq_3_78`, `tendsto_convs_cf8_eq_eight_div_pi_sq`, `tendsto_convs'_cf8_eq_eight_div_pi_sq` | `PiContinuedFractions.lean` |
| Theorem 1.6 (`L133-136`, proof `L280-291`) | `Papers.arxiv_2103_03554.approxNumSeq_cf18`, `approxDenSeq_cf18`, `hasSum_sherman_eq_3_75`, `tendsto_convs_cf18_eq_eighteen_div_pi_sq`, `tendsto_convs'_cf18_eq_eighteen_div_pi_sq` | `PiContinuedFractions.lean` |

## Formalization Notes

Formalization notes for S. Kadyrov, N. Shynarbek, and A. Orynbassar, *On the solutions of second
order difference equations with variable coefficients* (`arXiv:2103.03554v2`, 2024-02-01),
documenting two literal statement discrepancies remaining in
`interacttfssample.tex` together with their standard-Lean-axioms
counterexamples (in `Papers/arxiv_2103_03554/Errata.lean`) and their repaired formalizations (in
`Papers/arxiv_2103_03554/ShiftFactorization.lean`). (Note: Lemma 3.1 was updated
to `(T - c_n)(T - d_n) y_{n-2} = f_n` in `v2` at `interacttfssample.tex:225` and matches
`isSecondOrderSol_iff_firstOrderOp_comp` directly.)

### 1. Index Typo in Homogeneous Closed-Form Formula (Theorem 1.2)

* **Source location**: `interacttfssample.tex:91-100` (Eq. (6) at
  line 98; also repeated inside the Section 4 proofs at lines 269, 275, and 287), `arXiv:2103.03554v2`.
* **Discrepancy**: Equation (6) writes the first product in the sum as
  $\prod_{j=1}^{i-1} c_i$, where the factor $c_i$ does not depend on the product variable $j$
  (producing $c_i^{i-1}$ rather than $\prod_{j=1}^{i-1} c_j$). For non-constant sequences $(c_n)$
  satisfying $c_n + d_{n+1} = b_n$ and $c_n d_n = -a_n$, this literal expression disagrees with
  the solution $y_n$ whenever $y_0 - d_1 y_{-1} \ne 0$ and $n \ge 2$.
* **Counterexample**: `Papers.arxiv_2103_03554.thm_mainh_literal_false` (under standard Lean
  axioms), taking $a_n = -n$, $b_n = n + 1$, $c_n = n$, $d_n = 1$, $y_{-1} = 0$, $y_0 = 1$,
  $y_1 = 2$, and $y_{k+2} = b_{k+2} y_{k+1} + a_{k+2} y_k$ for $k \ge 0$: at $n = 2$, $y_2 = 4$,
  whereas the literal formula with $c_i$ evaluates to $12$.
* **Repair**: Replacing $\prod_{j=1}^{i-1} c_i$ with $\prod_{j=1}^{i-1} c_j$ yields the exact
  homogeneous specialization of Theorem 1.1, formalized in
  `Papers.arxiv_2103_03554.homog_secondOrder_closedForm` and
  `Papers.arxiv_2103_03554.homog_secondOrder_closedForm_complex` (and used in Section 4 for
  Theorems 1.5–1.6).

### 2. Equation Cross-Reference in Product Corollary (Corollary 1.3)

* **Source location**: `interacttfssample.tex:106-112` (line 107),
  `arXiv:2103.03554v2`.
* **Discrepancy**: The statement asserts that if $y_{-1} \ne 0$ and $d_1 = y_0 / y_{-1}$, then
  the nonhomogeneous difference equation Eq. (1) ($y_n - b_n y_{n-1} - a_n y_{n-2} = f_n$)
  has the solution $y_n = y_{-1} \prod_{j=1}^{n+1} d_j$. When $f_n$ is nonzero, the product
  sequence satisfies the homogeneous equation Eq. (5) ($f_n = 0$) rather than
  Eq. (1).
* **Counterexample**: `Papers.arxiv_2103_03554.cor_main_literal_false` (under standard Lean
  axioms), taking $a_n = -n$, $b_n = n + 1$, $f_1 = 1$, $f_2 = -2$, $f_n = 0$ ($n \ge 3$),
  $c_n = n$, $d_n = 1$, and $y_{-1} = y_0 = 1$: $y_n^{\mathrm{prod}} = 1$ fails Eq. (1) at
  $n = 1$ ($0 \ne 1$), while the actual solution ($y_{-1} = y_0 = 1$, $y_n = 2$ for $n \ge 1$) has
  $y_1 = 2 \ne 1$.
* **Repair**: Restricting to the homogeneous equation Eq. (5), both uniqueness and
  verification are proved in `Papers.arxiv_2103_03554.homog_secondOrder_prod_of_init_ne_zero`
  and `Papers.arxiv_2103_03554.homog_secondOrder_prod_satisfies`.
