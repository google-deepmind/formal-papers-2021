# Formalization of `arXiv:2112.04898v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hassan Khandani, *"A convergence condition for Newton-Raphson method"* (`arXiv:2112.04898v1`).

## Formalization Notes

### 1. Left-Endpoint Derivative Condition in Example 2.4 (`2111.tex` lines 127–136, p. 4)

#### Compiled Source Statement
In Example 2.4 of `arXiv:2112.04898v1`, the author defines $g(x) = x^2 + x$ on $[-\frac{1}{2}, \frac{1}{2}]$ and
$$f(x) = \begin{cases} x^2 - x & \text{if } 0 \le x \le \frac{1}{2}, \\ x^2 + x & \text{if } -\frac{1}{2} \le x \le 0, \end{cases}$$
and states that *"on the interval $[-\frac{1}{2}, 0]$, $c = 0$ is the unique root of $f$ and $g$ in this interval and $f$ and $g$ satisfy all conditions of Theorem 2.1 except that $f''(x)f(x) < 0$ and $g''(x)g(x) < 0$ for each $x \in (-\frac{1}{2}, 0)$."*

#### Note
Theorem 2.1 requires both $f'(a+) \neq 0$ and $f(x)f'(x) < 0$ for every $x \in [a, c)$ (including the left endpoint $x = a$). At the stated left endpoint $a = -\frac{1}{2}$, however,
$$g'(-\tfrac{1}{2}+) = f'(-\tfrac{1}{2}+) = 2(-\tfrac{1}{2}) + 1 = 0,$$
so $f'(a+) \neq 0$ and $f(a)f'(a+) < 0$ both fail at $a = -\frac{1}{2}$, whereas all hypotheses of Theorem 2.1 (except $f''(x)f(x) \ge 0$) hold on the half-open interval $(-\frac{1}{2}, 0]$.

#### Lean Counterexample and Adjusted formulation
- **Counterexample at $a = -\frac{1}{2}$**: `Papers.arxiv_2112_04898.example24_left_endpoint_deriv_zero` (`Papers/arxiv_2112_04898/MainResults.lean`) proves `derivWithin example24G (Set.Ici (-1 / 2 : ℝ)) (-1 / 2) = 0 ∧ derivWithin example24F (Set.Ici (-1 / 2 : ℝ)) (-1 / 2) = 0`.
- **Formalization**: Restricting the left endpoint to any $a \in (-\frac{1}{2}, 0)$ — and in particular any $a \in (-\frac{1}{2}, -\frac{1}{3}]$, such as $[a, 0] = [-\frac{1}{3}, 0]$ — preserves the common initial point $x_0 = y_0 = -\frac{1}{3} \in [a, 0]$, the period-$2$ oscillation $x_{2k} = -\frac{1}{3}, x_{2k+1} = \frac{1}{3}$ of `example24F`, and the convergence of `example24G` to $0$ via Theorem 2.2 on $[0, \frac{1}{2}]$, while satisfying every hypothesis of Theorem 2.1 on $[a, 0]$ except $f''(x)f(x) \ge 0$. This sharp amended statement is proved in `Papers.arxiv_2112_04898.example24_repaired_hypotheses`, `example24F_newtonSeq_not_convergent`, and `example24G_newtonSeq_tendsto_zero`.

## Source & Attribution

- **Title**: *A convergence condition for Newton-Raphson method*
- **Author(s)**: Hassan Khandani
- **Copyright**: Copyright © 2021 Hassan Khandani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04898 (`arXiv:2112.04898v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, main convergence theorems, remarks, and worked examples in `2111.tex` (`arXiv:2112.04898v1`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because the paper states interval derivatives on compact intervals $[a, c]$ and $[c, b]$ using ordinary derivatives on the interior and one-sided derivatives $f'(a+)$, $f'(c-)$, $f'(c+)$, $f'(b-)$ at the endpoints, the interval Newton–Raphson sequence `newtonSeq` uses `derivWithin f (Set.Icc a b)`, which agrees with `deriv f` on $(a, b)$, with the right derivative `derivWithin f (Set.Ici a) a` at $a$, and with the left derivative `derivWithin f (Set.Iic b) b` at $b$ whenever $a < b$. In Theorems 2.1 and 2.2 (`theorem2_1`, `theorem2_2`), the redundant interior and outer-endpoint nonvanishing assumptions $f'(x) \neq 0$ and $f'(a+) \neq 0$ (resp. $f'(b-) \neq 0$) follow automatically from the strict sign assumptions $f(x)f'(x) < 0$ on $[a, c)$ and $f(x)f'(x) > 0$ on $(c, b]$ (`theorem2_1_deriv_ne_zero`, `theorem2_2_deriv_ne_zero`).

## Module Map

| Source item (`2111.tex`, `arXiv:2112.04898v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Eq. (1.1) | `newtonSeq`, `newtonSeq_zero`, `newtonSeq_succ`, `newtonSeq_succ_of_mem_Ioo` | `Papers/arxiv_2112_04898/Preliminaries.lean` |
| Eqs. (1.2)–(1.3) | `averagedSeq`, `averagedSeq_zero`, `averagedSeq_succ` | `Papers/arxiv_2112_04898/Preliminaries.lean` |
| Lemma 1.1 | `lemma1_1` | `Papers/arxiv_2112_04898/Preliminaries.lean` |
| Lemma 1.2 | `lemma1_2` | `Papers/arxiv_2112_04898/Preliminaries.lean` |
| Theorem 2.1 | `theorem2_1`, `theorem2_1_deriv_ne_zero` | `Papers/arxiv_2112_04898/MainResults.lean` |
| Theorem 2.2 | `theorem2_2`, `theorem2_2_deriv_ne_zero` | `Papers/arxiv_2112_04898/MainResults.lean` |
| Remark 2.3 | `remark2_3_left`, `remark2_3_right` | `Papers/arxiv_2112_04898/MainResults.lean` |
| Example 2.4 | `example24G`, `example24F`, `example24_left_endpoint_deriv_zero`, `example24_repaired_hypotheses`, `example24F_newtonSeq_even_odd`, `example24F_newtonSeq_not_convergent`, `example24G_newtonSeq_tendsto_zero`, `example24_dual_right_interval` | `Papers/arxiv_2112_04898/MainResults.lean` |
| Example 2.5 | `example25F`, `example25_existsUnique_root`, `example25Root`, `example25Root_mem_Ioo`, `example25Root_enclosure`, `example25_deriv_eq_zero_iff`, `example25_localMin`, `example25_pos_of_gt`, `example25_neg_of_lt`, `example25_troubled_interval`, `example25_nonconvergent_positive_seed`, `example25_satisfies_theorem2_1`, `example25_tendsto_of_le_neg_two`, `example25_far_seed_neg400` | `Papers/arxiv_2112_04898/MainResults.lean` |
| Public umbrella export | All `Papers.arxiv_2112_04898.*` declarations | `Papers/arxiv_2112_04898.lean` |
