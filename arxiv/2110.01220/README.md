# Formalization of `arXiv:2110.01220v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source `A_new_sequential_optimality_condition_for_CCOP_arxiv_211004.tex` (`arXiv:2110.01220v1`) during formalization, together with Lean counterexamples and the amended formulations used in the main theorems.

### 1. Inequality Multiplier Nonnegativity in Definition 2.1

- **Source location**: Section 2, Definition 2.1 (`A_new_sequential_optimality_condition_for_CCOP_arxiv_211004.tex`, lines 151 and 156).
- **Note**: Definition 2.1 defines CC-S-stationarity and CC-M-stationarity at a relaxed-feasible point $(x^*, y^*)$ by requiring multipliers $(\lambda, \mu, \gamma) \in \mathbb{R}^m \times \mathbb{R}^p \times \mathbb{R}^n$ satisfying $\nabla f(x^*) + \nabla g(x^*)\lambda + \nabla h(x^*)\mu + \gamma = 0$ and the complementarity/support conditions $\lambda_i = 0$ ($i \notin I_g(x^*)$) and $\gamma_\imath = 0$ ($y_\imath^* = 0$ or $\imath \in I_\pm(x^*)$), omitting the inequality-multiplier sign constraint $\lambda \in \mathbb{R}_+^m$. However, the KKT characterizations of the relaxed problem and $TNLP(x^*)$ cited in Section 1 (line 100, following Červinka–Kanzow–Schwartz 2016) and all subsequent results in Sections 3–5 (Definition 3.1 on line 211, $\Theta(x, \alpha, \beta)$ on line 320, $-\nabla f(x^*) \in \Theta(x^*, 0, 0)$ on line 329, and Theorem 4.1(i) on line 404) require $\lambda \in \mathbb{R}_+^m$. Without $\lambda \ge 0$, every active inequality constraint admits sign-reversed multipliers, making non-stationary points appear stationary.
- **Counterexample (`Preliminaries.lean`)**: Consider the smooth 2-variable problem `erratum1Program` ($\min x_0$ subject to $x_0 - 1 \le 0$ and $\|x\|_0 \le 1$) at the feasible point `erratum1Point` $= (1, 0)$ with auxiliary vector `erratum1AuxVec` $= (0, 1)$. Setting $\lambda_0 = -1$ and $\gamma = (0, 0)$ satisfies all conditions of the sign-unrestricted definition (`erratum1Program_isUnrestrictedCCMStationary`), whereas `IsCCMStationary` fails (`not_erratum1Program_isCCMStationary`) and no sequence with $\lambda^k \ge 0$ and $\gamma_0^k = 0$ can drive the stationarity residual to zero (`erratum1Program_not_tendsto_zero`).
- **Formalization**: `CardinalityProgram.IsCCSStationary`, `CardinalityProgram.IsCCMStationary`, and `CardinalityProgram.IsRelaxCCMStationary` in [Preliminaries.lean](Papers/arxiv_2110_01220/Preliminaries.lean) include `∀ i, 0 ≤ lam i`, matching the standard KKT definitions and Theorems 4.1 and 5.2.

### 2. Subgradient Evaluation Point in the Kurdyka–Łojasiewicz Inequality (Definition 2.2)

- **Source location**: Section 2, Definition 2.2 (``, Eq. (4), `A_new_sequential_optimality_condition_for_CCOP_arxiv_211004.tex`, line 195).
- **Note**: Definition 2.2 states that $f$ satisfies the Kurdyka–Łojasiewicz property if for any limiting-critical point $x^*$ ($0 \in \partial f(x^*)$) there exist $\varepsilon, C > 0$ and $\theta \in [0, 1)$ such that $C |f(x) - f(x^*)|^\theta \le \|v\|$ for all $\|x - x^*\| \le \varepsilon$ and $v \in \partial f(x^*)$, quantifying $v$ over the limiting subdifferential at the reference point $x^*$ rather than $v \in \partial f(x)$ at the moving point $x$ (cf. Attouch–Bolte 2009 and the moving-point gradient bound used in Section 5, Eq. (27), line 731). Whenever $0 \in \partial f(x^*)$, specializing $v = 0 \in \partial f(x^*)$ forces $C |f(x) - f(x^*)|^\theta \le 0$ and hence $f(x) = f(x^*)$ identically on the ball $\|x - x^*\| \le \varepsilon$.
- **Counterexample (`Semialgebraic.lean`)**: Theorem `not_printedKLAt_sq_firstCoord` formalizes the literal `v ∈ ∂f(x*)` predicate (`PrintedKLAt`) and proves that the smooth semialgebraic polynomial $f(x_1, x_2) = x_1^2$ on $\mathbb{R}^2$ has $0 \in \partial f(0)$ yet fails `PrintedKLAt` at $0$.
- **Formalization**: `isSubdiffKLFun_of_isSemialgebraicFun`, `exists_gradient_lojasiewicz_of_isSemialgebraicFun`, and `exists_gradient_lojasiewicz_of_isSemialgebraicJointFun` in [Semialgebraic.lean](Papers/arxiv_2110_01220/Semialgebraic.lean) formalize the standard Kurdyka–Łojasiewicz inequality with subgradients/gradients evaluated at the moving point $x$, which directly supplies the bound needed in Section 5 (`SALMConvergence.lean`).

## Source & Attribution

- **Title**: *A New Sequential Optimality Condition of Cardinality-Constrained Optimization Problems and Application*
- **Author(s)**: Liping Pang, Menglong Xue, Na Xu
- **Copyright**: Copyright © 2021 Liping Pang, Menglong Xue, Na Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01220 (`arXiv:2110.01220v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers every compiled definition, assumption, lemma, proposition, theorem, algorithm, remark, and example in `arXiv:2110.01220v1` (`A_new_sequential_optimality_condition_for_CCOP_arxiv_211004.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2110_01220`:

1. **Continuous relaxation and stationarity (Section 2)**: Cardinality-constrained optimization problems (`CardinalityProgram`) on `EuclideanSpace ℝ (Fin n)`, the tightened nonlinear program $TNLP(x^*)$, the orthogonal continuous relaxation, equivalence of feasibility and global/local optimality (Proposition 2.1), CC-S-stationarity and CC-M-stationarity (Definition 2.1 and Proposition 2.2), Mangasarian–Fromovitz constraint qualification (Definition 2.3), and signed conic Carathéodory reduction.
2. **Variational limits, semialgebraic calculus, and the Kurdyka–Łojasiewicz property (Section 2)**: Sequential Painlevé–Kuratowski upper limits (`seqUpperLimit`), lower level sets and level boundedness (`IsLevelBounded`), semialgebraic sets and functions closed under linear combinations, composition, generalized inverses, and parametric suprema/infima (Lemma 2.1), and nonsmooth as well as $C^1$ gradient Kurdyka–Łojasiewicz inequalities (Definition 2.2).
3. **CC-PAM-stationarity (Section 3)**: CC-approximate Mordukhovich (`IsCCAMStationary`) and CC-positive approximate Mordukhovich (`IsCCPAMStationary`) sequences and stationarity (Definition 3.1), implication from CC-PAM- to CC-AM-stationarity (Proposition 3.1), strict separation on a 3-variable CCOP (`exam1Program`, Example 3.1), unconditional sequential necessity for every local minimizer of a $C^1$ CCOP without constraint qualifications (`IsLocalMin.isCCPAMStationary`, Theorem 3.1), and non-sufficiency for local optimality (`exam2Program`, Example 3.2).
4. **CC-PAM-regularity as weakest strict constraint qualification (Section 4)**: Positive approximate Mordukhovich cone `pamCone` ($\Theta(x, \alpha, \beta)$), upper-limit characterization of CC-PAM-stationarity (Lemma 4.1), CC-PAM-regularity (`IsCCPAMRegular`, Definition 4.1), comparison with CC-AM-regularity (`IsCCAMRegular`, Remark 4.1, separated on `exam1Program`), and equivalence between CC-PAM-regularity and the implication from CC-PAM-stationarity to CC-M-stationarity across all $C^1$ objectives (Theorem 4.1).
5. **Safeguarded Augmented Lagrangian Method (SALM) convergence (Section 5)**: Augmented Lagrangian function and exact joint gradients, semialgebraic penalty closure (Lemma 5.1), level boundedness of the augmented Lagrangian (Lemma 5.2), SALM execution traces (`SALMTrace`, `IsSALMRun`, Algorithm 5.1), global convergence of relaxed-feasible accumulation points to CC-PAM-stationarity under semialgebraic constraints (`IsSALMRun.isCCPAMStationary_of_isAccumulationPoint`, Theorem 5.1), and convergence to CC-M- and CC-S-stationarity under CC-PAM-regularity (`IsSALMRun.isRelaxCCMStationary_and_exists_isCCSStationary`, Theorem 5.2).

Two minor statement discrepancies in `arXiv:2110.01220v1` (the omitted inequality-multiplier nonnegativity $\lambda \in \mathbb{R}_+^m$ in Definition 2.1 and the subgradient reference-point evaluation $v \in \partial f(x^*)$ vs. $v \in \partial f(x)$ in Definition 2.2) are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2110_01220.lean](Papers/arxiv_2110_01220/) — Umbrella module re-exporting all six formalization modules.
- [Preliminaries.lean](Papers/arxiv_2110_01220/Preliminaries.lean) — CCOP, $TNLP(x^*)$, continuous relaxation, Proposition 2.1, Definition 2.1, Proposition 2.2, MFCQ (Definition 2.3), and signed conic Carathéodory reduction.
- [Semialgebraic.lean](Papers/arxiv_2110_01220/Semialgebraic.lean) — Painlevé–Kuratowski upper limits, level boundedness, semialgebraic calculus (Lemma 2.1), and Kurdyka–Łojasiewicz inequalities (Definition 2.2).
- [SequentialOptimality.lean](Papers/arxiv_2110_01220/SequentialOptimality.lean) — CC-AM- and CC-PAM-stationarity (Definition 3.1, Proposition 3.1), unconditional necessity (Theorem 3.1), and Examples 3.1–3.2.
- [ConstraintQualification.lean](Papers/arxiv_2110_01220/ConstraintQualification.lean) — Cone $\Theta(x, \alpha, \beta)$, Lemma 4.1, CC-PAM-regularity (Definition 4.1), Remark 4.1, and weakest SCQ equivalence (Theorem 4.1).
- [AugmentedLagrangian.lean](Papers/arxiv_2110_01220/AugmentedLagrangian.lean) — Augmented Lagrangian calculus, Lemma 5.1, Lemma 5.2, SALM traces (Algorithm 5.1), and KL complementarity estimates.
- [SALMConvergence.lean](Papers/arxiv_2110_01220/SALMConvergence.lean) — Global SALM convergence theorems (Theorems 5.1 and 5.2) and intended-domain joint non-vacuity benchmark.
- `## Formalization Notes` — Statement discrepancies in `arXiv:2110.01220v1` with Lean counterexamples and repairs.
