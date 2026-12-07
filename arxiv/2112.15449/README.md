# Formalization of `arXiv:2112.15449`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milutin Obradović and Nikola Tuneski, *"Certain properties of the class of univalent functions with real coefficients"* (`arXiv:2112.15449v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2112.15449v1`). Each discrepancy is witnessed by a compiling genuine-carrier counterexample and adjusted formulation under standard Lean axioms.

1. **Theorem A (`main.tex:236`) — Sharpness of the lower bound $-9/4 \le a_5$**
   - **Source statement**: For $f \in \mathcal{S}^+ = \mathcal{U}^+$, the estimate $-9/4 \le a_5 \le 5$ is stated to be sharp.
   - **Discrepancy and repair**: While $-9/4 \le a_5$ holds (`theorem_A_bounds` in [`InitialCoeffs.lean`](Papers/arxiv_2112_15449/InitialCoeffs.lean)), equality is never attained in $\mathcal{S}^+$. Every $f \in \mathcal{S}^+$ satisfies $-5/4 \le a_5$ (`theorem_A_a5_ge_neg_five_fourths`), with equality attained by $f(z) = z / (1 + \sqrt{3/2}\,z + z^2) \in \mathcal{S}^+$ (`theorem_A_sharp`).
   - **Formalized refutation**: `theorem_A_neg_nine_fourths_strict_and_not_sharp` in [`Errata.lean`](Papers/arxiv_2112_15449/Errata.lean) proves $-9/4 < \mathrm{Re}(a_5)$ for all $f \in \mathcal{S}^+$ and hence $\neg \exists f \in \mathcal{S}^+,\, \mathrm{Re}(a_5) = -9/4$.

2. **Coefficient Conjecture (`main.tex:412`) — Geometric-sum upper index**
   - **Source statement**: $|a_n| \le \frac{1 - \lambda^n}{1 - \lambda} = 1 + \lambda + \lambda^2 + \lambda^3 + \cdots + \lambda^n$ ($n = 2, 3, 4, \ldots$).
   - **Discrepancy and repair**: For $0 < \lambda < 1$, $(1 - \lambda^n)/(1 - \lambda) = \sum_{k=0}^{n-1} \lambda^k$ (ending at $\lambda^{n-1}$ rather than $\lambda^n$); the right-hand sum $\sum_{k=0}^n \lambda^k$ is strictly larger for all $0 < \lambda \le 1$. Moreover, the extremal function $f_\lambda(z) = z / (1 + (1+\lambda)z + \lambda z^2)$ satisfies $|a_n(f_\lambda)| = \sum_{k=0}^{n-1} \lambda^k$, matching the $\lambda^{n-1}$ truncation (`UPlusCoeffConjecture` in [`Defs.lean`](Papers/arxiv_2112_15449/Defs.lean)).
   - **Formalized verification**: `conjecture_geom_sum_discrepancy` and `taylorCoeffZero_extremalFun` in [`Errata.lean`](Papers/arxiv_2112_15449/Errata.lean).

3. **Theorem 3(i) upper bound (`main.tex:510`) — Range $1/2 < \lambda \le 1$**
   - **Source statement**: For $0 < \lambda \le 1$ and $f \in \mathcal{U}^+(\lambda)$, $H_2(2)(f) \le (1 - \lambda/2)(\lambda/2)$.
   - **Discrepancy and repair**: The inequality holds sharply for $0 < \lambda \le 1/2$ (`theorem_three_part_one_upper_of_le_half` in [`Hankel.lean`](Papers/arxiv_2112_15449/Hankel.lean)), where the source proof fixes $b_3 = \lambda/2$ (forcing $b_2 = b_4 = \cdots = 0$). For $1/2 < \lambda \le 1$, choosing $b_2 > 0$ yields larger values of $H_2(2)(f) = b_1 b_3 - b_2^2$. Specifically, `hankelTwoTwoWitness lam` given by
     $$g_\lambda(z) = \frac{z}{1 + \frac{11-\lambda}{14}z + \frac{2\lambda-1}{7}z^2 + \frac{5\lambda+1}{14}z^3}$$
     belongs to $\mathcal{U}^+(\lambda)$ for all $1/2 < \lambda \le 1$ and achieves $H_2(2)(g_\lambda) = (1 + 10\lambda - 3\lambda^2)/28 > (1 - \lambda/2)(\lambda/2)$. The sharp upper bound for $1/2 < \lambda \le 1$ is $(1 + 10\lambda - 3\lambda^2)/28$.
   - **Formalized counterexample and repair**: `theorem_three_part_one_counterexample`, `theorem_three_part_one_upper_of_gt_half_sharp_bound`, and `theorem_three_part_one_upper_of_gt_half_attained` in [`Errata.lean`](Papers/arxiv_2112_15449/Errata.lean).

4. **Theorem 4(ii) upper bound (`main.tex:569`) and extremal function (`main.tex:590`) — Range $0 < \lambda < 1/9$**
   - **Source statement**: For $0 < \lambda \le 1$ and $f \in \mathcal{U}^+(\lambda)$, $H_3(1)(f^{-1}) \le \lambda^3$.
   - **Discrepancy and repair**: The bound $\lambda^3$ holds sharply for $1/9 \le \lambda \le 1$ (`theorem_four_part_two_upper_of_ge_one_ninth` in [`Hankel.lean`](Papers/arxiv_2112_15449/Hankel.lean)). For $0 < \lambda < 1/9$, `invHankelThreeOneWitness lam` given by
     $$h_\lambda(z) = \frac{z}{1 + b_2^* z^2 + \frac{\lambda - b_2^*}{3} z^4}, \qquad b_2^* = \frac{1 - \sqrt{1 - 9\lambda}}{9},$$
     belongs to $\mathcal{U}^+(\lambda)$ and satisfies
     $$H_3(1)(h_\lambda^{-1}) = \frac{2(1 - 9\lambda)^{3/2} + 27\lambda - 2}{729} > \lambda^3.$$
     The sharp upper bound on $0 < \lambda < 1/9$ is $(2(1 - 9\lambda)^{3/2} + 27\lambda - 2)/729$.
   - **Extremal-function misprint (`main.tex:590`)**: The proof of Theorem 4(ii) names $z / (1 + \lambda z^3)$ instead of $z / (1 + \lambda z^2)$ (corresponding to $b_2 = \lambda, b_3 = b_4 = 0$ on `main.tex:588`). `not_isClassUPlus_invQuot_cube` in [`Hankel.lean`](Papers/arxiv_2112_15449/Hankel.lean) verifies that $z / (1 + \lambda z^3) \notin \mathcal{U}^+(\lambda)$ for $0 < \lambda \le 1$ and yields $H_3(1)(g^{-1}) = -\lambda^2$, while `theorem_four_part_two_upper_of_ge_one_ninth_sharp` verifies sharpness via $z / (1 + \lambda z^2)$.
   - **Formalized counterexample and repair**: `theorem_four_part_two_upper_counterexample`, `theorem_four_part_two_upper_of_lt_one_ninth_sharp_bound`, `theorem_four_part_two_upper_invFunOn_of_lt_one_ninth_sharp_bound`, and `theorem_four_part_two_upper_of_lt_one_ninth_attained` in [`Errata.lean`](Papers/arxiv_2112_15449/Errata.lean).

5. **Parameter range of $\mathcal{U}(\lambda)$ (`main.tex:188`) and proof inequality in Theorem 5(i) (`main.tex:648`)**
   - **Parameter range (`main.tex:188`)**: The introductory definition of $\mathcal{U}(\lambda)$ writes $0 \le \lambda < 1$, whereas `main.tex:192` sets $\mathcal{U} \equiv \mathcal{U}(1)$ and all theorems require $0 < \lambda \le 1$. At $\lambda = 0$, the strict norm inequality $|f'(0)/(\mathrm{dslope}\,f\,0\,0)^2 - 1| < 0$ is impossible, so $\mathcal{U}(0)$ and $\mathcal{U}^+(0)$ are empty (`not_isClassULambda_zero`, `not_isClassUPlus_zero` in [`Errata.lean`](Papers/arxiv_2112_15449/Errata.lean)).
   - **Proof inequality (`main.tex:648`)**: In the proof of Theorem 5(i), the intermediate chain prints $-(a_2 a_3 - a_4) = b_1 b_2 - b_3 \le b_3 \le (1 + \lambda)\lambda$ (where $b_3$ appears in place of $b_1 b_2$). The inequality $b_1 b_2 - b_3 \le b_3$ fails on `extremalFun lam` for every $0 < \lambda \le 1$ (`theorem_five_proof_ineq_counterexample` in [`Errata.lean`](Papers/arxiv_2112_15449/Errata.lean)), while the theorem bound itself holds (`theorem_five_part_one` in [`Zalcman.lean`](Papers/arxiv_2112_15449/Zalcman.lean)).

## Source & Attribution

- **Title**: *Certain properties of the class of univalent functions with real coefficients*
- **Author(s)**: Milutin Obradović, Nikola Tuneski
- **Copyright**: Copyright © 2021 Milutin Obradović, Nikola Tuneski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15449 (`arXiv:2112.15449v1`); arXiv math.CV (2021-12-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and no extra axioms or megatheorems. All definitions and theorems live inside `namespace Papers.arxiv_2112_15449` and are built on canonical shared carriers (`Complex.IsNormalizedAnalytic`, `Complex.IsSchlicht`, `Complex.IsAksentievClassU`, `Complex.localInvZero`, `Complex.invTaylorCoeff`, `Complex.invLogCoeff`, `Complex.taylorHankelDet`, `Complex.IsSubordinate`).

Formalization notes on scope and compiled-source discrepancies:
- **Theorem A (`main.tex:236`)**: The stated bounds `-2 ≤ a₂ ≤ 0`, `-1 ≤ a₃ ≤ 3`, `-4 ≤ a₄ ≤ (4/3)√(2/3)`, and `-9/4 ≤ a₅ ≤ 5` are proved (`theorem_A_bounds`). The sharp lower bound on $a_5$ is $-5/4$ (`theorem_A_a5_ge_neg_five_fourths`), attained by $z / (1 + \sqrt{3/2}\,z + z^2)$ (`theorem_A_sharp`), so $-9/4$ is not sharp (`Errata.lean`).
- **Coefficient Conjecture (`main.tex:410–414`)**: Formalized as the `Prop` definition `UPlusCoeffConjecture` (`Defs.lean`) using the corrected geometric sum $\sum_{k=0}^{n-1}\lambda^k$ (the source text writes $1 + \lambda + \cdots + \lambda^n$ in place of $1 + \lambda + \cdots + \lambda^{n-1}$).
- **Theorem 3(i) upper bound (`main.tex:510`)**: Proved as stated with sharpness for $0 < \lambda \le 1/2$ (`theorem_three_part_one_upper_of_le_half`); for $1/2 < \lambda \le 1$, `Errata.lean` provides a counterexample and proves the sharp upper bound $(1 + 10\lambda - 3\lambda^2)/28$.
- **Theorem 4(ii) upper bound (`main.tex:569`)**: Proved as stated with sharpness for $1/9 \le \lambda \le 1$ (`theorem_four_part_two_upper_of_ge_one_ninth`); for $0 < \lambda < 1/9$, `Errata.lean` provides a counterexample and proves the sharp upper bound $(2(1 - 9\lambda)^{3/2} + 27\lambda - 2)/729$.
- **All other cited and numbered results** — Lemma 1, $\mathcal{S}^+ = \mathcal{U}^+$, Silverman class inclusion, $|a_n| \le n$ on $\mathcal{U}$ (proved directly via Jack's lemma and Rogosinski's theorem), Theorem B, Theorem 1, Remarks 1 and 2, Theorem 2, Corollary 1, Theorem 3(i) lower bound and Theorem 3(ii), Theorem 4(i) and Theorem 4(ii) lower bound, Theorem C, and Theorem 5 — are proved unconditionally under standard Lean axioms.

See `## Formalization Notes` for full details on compiled-source discrepancies and verified repairs.

## Module Map

- [`Papers/arxiv_2112_15449.lean`](Papers/arxiv_2112_15449/) — Top-level module re-exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2112_15449/Defs.lean) — Inverse quotient $z/f(z)$, $\mathcal{S}^+$, $\mathcal{U}(\lambda)$, $\mathcal{U}^+(\lambda)$, Lemma 1 (`lemma_one_iff`), $\mathcal{S}^+ = \mathcal{U}^+$, extremal family `extremalFun`, and `UPlusCoeffConjecture`.
- [`CoeffRelations.lean`](Papers/arxiv_2112_15449/CoeffRelations.lean) — Coefficient identities Eqs. (6), (8), (9), (13), and (14), Lemma 1 tail bounds Eq. (11), $b_1$ bounds, polynomial witness builder `invQuotPoly4`, negative Koebe membership, and Silverman class inclusion.
- [`InitialCoeffs.lean`](Papers/arxiv_2112_15449/InitialCoeffs.lean) — Theorems A and B, Theorem 1 (`invTaylorCoeff` and `Function.invFunOn`), Remarks 1 and 2, Theorem 2 (`invLogCoeff` and `logCoeff` of `Function.invFunOn`), and Corollary 1, with sharpness witnesses.
- [`Hankel.lean`](Papers/arxiv_2112_15449/Hankel.lean) — Theorem 3 ($H_2(2)(f)$ and $H_3(1)(f)$) and Theorem 4 ($H_2(2)(f^{-1})$ and $H_3(1)(f^{-1})$) on the valid $\lambda$-regimes, plus clarification of the `main.tex:590` misprint `z / (1 + \lambda z^3)`.
- [`Zalcman.lean`](Papers/arxiv_2112_15449/Zalcman.lean) — Subordination $z/f(z) = (1-\omega(z))^2$ and $|a_n| \le n$ on $\mathcal{U}$, Rouché and Schur–Carlson bounds, Theorem C, and Theorem 5.
- [`Errata.lean`](Papers/arxiv_2112_15449/Errata.lean) — Compiling counterexamples and adjusted formulations for the compiled-source discrepancies documented in `## Formalization Notes`.
