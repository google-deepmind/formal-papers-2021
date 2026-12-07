# Genericity of a Result in Nevanlinna Theory (`arXiv:2111.11990v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yiannis Galanos's paper *"Genericity of a result in Nevanlinna Theory"* (`arXiv:2111.11990v2`).

## Formalization Notes

### 1. Domain of the Multiplicative Inequality for $\log^+$ (Section 2, Lemma 2.1, Part 2)

- **Source location**: `arXiv:2111.11990v2` (`paper.tex`), Section 1, Equation (1) (line 42) and Section 2, Lemma 2.1, part (2) (lines 54 and 69–70).
- **Note**:
  In Section 1 (line 42), the positive part of the logarithm is defined for $t \in \mathbb{R}$ by
  $$\log^+ t = \begin{cases} \max\{0, \log t\} & \text{if } t > 0, \\ 0 & \text{if } t \le 0. \end{cases}$$
  In Section 2, Lemma 2.1(2) (line 54) states:
  $$\log^+(st) \le \log^+ s + \log^+ t, \qquad s, t \in \mathbb{R},$$
  and its proof (line 70) writes $\log^+(st) = \log(st) = \log(s) + \log(t) \le \log^+ s + \log^+ t$ when $st \ge 1$.

  When $s < 0$ and $t < 0$ satisfy $st > 1$ (for instance, $s = t = -2$), we have $\log^+(-2) = 0$ by definition since $-2 \le 0$, whereas $st = 4 > 1$ gives $\log^+((-2)(-2)) = \log 4 > 0$, contradicting $\log^+(st) \le \log^+ s + \log^+ t$. Moreover, $\log(s)$ and $\log(t)$ are not real-valued when $s, t < 0$.
- **Lean counterexample**:
  In [Defs.lean](Papers/arxiv_2111_11990/Defs.lean), `Papers.arxiv_2111_11990.logPlus` implements the exact piecewise definition from Equation (1), and the following declarations formalize the counterexample at $s = t = -2 \in \mathbb{R}$:
  - `Papers.arxiv_2111_11990.logPlus_mul_counterexample`:
    `logPlus (-2 : ℝ) + logPlus (-2 : ℝ) < logPlus ((-2 : ℝ) * (-2))`
  - `Papers.arxiv_2111_11990.not_forall_logPlus_mul_le`:
    `¬ (∀ s t : ℝ, logPlus (s * t) ≤ logPlus s + logPlus t)`
- **Sharp amended statements & impact on the paper**:
  - `Papers.arxiv_2111_11990.logPlus_mul_le`: for all $s, t \in \mathbb{R}$ with $0 \le s$ and $0 \le t$,
    $$\log^+(st) \le \log^+ s + \log^+ t.$$
  - `Papers.arxiv_2111_11990.logPlus_mul_le_iff`: for arbitrary $s, t \in \mathbb{R}$,
    $$\log^+(st) \le \log^+ s + \log^+ t \iff \neg(s < 0 \wedge t < 0 \wedge 1 < st).$$
  - **Downstream impact**: In Section 3 (line 134), Lemma 2.1(2) is applied exclusively to the nonnegative quantities $|\lambda| \ge 0$ and $|h'(r e^{i\theta})| \ge 0$, so all subsequent results in the paper hold unconditionally as stated.

## Source & Attribution

- **Title**: *Genericity of a result in Nevanlinna Theory*
- **Author(s)**: Yiannis Galanos (cited as Y. Galanos in the source manuscript)
- **Copyright**: Copyright © 2021 Yiannis Galanos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11990 (`arXiv:2111.11990v2`, submitted 23 November 2021); arXiv `math.CV` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical results in `arXiv:2111.11990v2` are formalized completely and unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven hypotheses:

- **Disk Algebra Carrier**: Modeled directly via `Complex.DiskAlgebra`, the Banach algebra of continuous functions on `Metric.closedBall (0 : ℂ) 1` whose zero extension is complex differentiable on `Metric.ball (0 : ℂ) 1`, equipped with the supremum norm and complete metric space structure.
- **Unconditional Bloch–Nevanlinna Counterexample**: In the source preprint, the existence of $f \in A(\mathbb{D})$ with $f' \notin N^+$ is cited from Rudin (1955) and fixed at the start of Section 3. Here we construct an explicit lacunary power series `lacunaryDiskFun` in $A(\mathbb{D})$ and prove unconditionally under standard Lean axioms that its derivative has unbounded Nevanlinna characteristic (`not_inNevanlinnaClass_diskDeriv_lacunaryDiskFun`), making Propositions 3.1–3.2 and Theorem 3.1 completely unconditional.
- **Statement Discrepancy in Lemma 2.1(2)**: Lemma 2.1(2) is stated for arbitrary $s, t \in \mathbb{R}$, which fails when $s, t < 0$ and $st > 1$ under the paper's definition $\log^+ t = 0$ for $t \le 0$. Both the counterexample and the sharp amended statements are proved in `Defs.lean` and documented in `## Formalization Notes`.

## Module Structure

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| [Papers/arxiv-2111.11990.lean](Papers/arxiv_2111_11990/) | Public umbrella re-exporting all paper modules | Full paper (`arXiv:2111.11990v2`) |
| [Defs.lean](Papers/arxiv_2111_11990/Defs.lean) | `logPlus` API, Lemma 2.1, Remark 2.1, `diskDeriv` Cauchy estimate, `nevanlinnaChar`, $N^+$ closure, and $T_{A,B}$ continuity & subadditivity | Section 1 (Eq. 1), Section 2 (Lemma 2.1, Remark 2.1), Section 3 (items 1–2, Eq. 2, Remark 3.1) |
| [BaireCategory.lean](Papers/arxiv_2111_11990/BaireCategory.lean) | Baire category theorems for pointwise continuous families on complex topological vector spaces | Section 2 (Theorem 2.1 / Siskaki, Theorem 2.2 / Galanos variation) |
| [LacunaryCounterexample.lean](Papers/arxiv_2111_11990/LacunaryCounterexample.lean) | Explicit lacunary series $f \in A(\mathbb{D})$ with $f' \notin N^+$ | Abstract & Section 3 opening |
| [MainTheorems.lean](Papers/arxiv_2111_11990/MainTheorems.lean) | Singular angle localization, rotational transport, fixed-arc $G_\delta$-density, and global $G_\delta$-density / residuality of $R$ | Section 3 (Propositions 3.1–3.2, Remark 3.2, Theorem 3.1) |

## Key Formalized Statements

All declarations live in `namespace Papers.arxiv_2111_11990`:

- **Positive Logarithm & Inequalities**: `logPlus`, `logPlus_add_le`, `exists_const_logPlus_add_le`, `logPlus_mul_counterexample`, `not_forall_logPlus_mul_le`, `logPlus_mul_le`, `logPlus_mul_le_iff`.
- **Nevanlinna Class $N^+$ & Arc Functional**: `diskDeriv`, `norm_diskDeriv_sub_le`, `nevanlinnaChar`, `InNevanlinnaClass`, `diskZeroExtend_inNevanlinnaClass`, `inNevanlinnaClass_add`, `inNevanlinnaClass_smul`, `arcLogDerivIntegral`, `continuous_arcLogDerivIntegral`, `arcLogDerivIntegral_add_smul_le`.
- **Topological Vector Space Baire Category Criteria**: `dense_and_isGδ_unbounded_of_subspace`, `dense_and_isGδ_unbounded_of_linear`.
- **Unconditional Counterexample in $A(\mathbb{D})$**: `lacunaryDiskFun`, `diskDeriv_lacunaryDiskFun`, `norm_diskDeriv_lacunaryDiskFun_ge`, `not_inNevanlinnaClass_diskDeriv_lacunaryDiskFun`, `exists_diskAlgebra_deriv_not_inNevanlinnaClass`.
- **Main Genericity Results**: `exists_angle_iSup_arcLogDerivIntegral_eq_top` (Proposition 3.1), `diskRotate`, `exists_diskAlgebra_iSup_arcLogDerivIntegral_eq_top` (Proposition 3.2), `isGδ_and_dense_unbounded_arcLogDerivIntegral` (Remark 3.2), `genericUnboundedArcDerivSet`, `isGδ_and_dense_genericUnboundedArcDerivSet`, `nonempty_genericUnboundedArcDerivSet`, `exists_diskAlgebra_forall_iSup_arcLogDerivIntegral_eq_top`, and `eventually_residual_genericUnboundedArcDerivSet` (Theorem 3.1).
