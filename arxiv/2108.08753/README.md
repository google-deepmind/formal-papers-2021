# Paley-like Graphs for the Ramsey Number $r(C_4, K_t)$ (`arXiv:2108.08753`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yuval Wigderson**, *"Paley-like graphs for the Ramsey number $r(C_4, K_t)$"* (`arXiv:2108.08753`, submitted 2021-08-19).

## Formalization Notes

Formalization of **Yuval Wigderson**, *"Paley-like graphs for the Ramsey number $r(C_4, K_t)$"* (`arXiv:2108.08753`, `retraction.tex`).

None.

## Source & Attribution

- **Title**: *Paley-like graphs for the Ramsey number $r(C_4,K_t)$*
- **Author(s)**: Yuval Wigderson
- **Copyright**: Copyright © 2021 Yuval Wigderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.08753 (`arXiv:2108.08753v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

For an odd prime $p$, the **parabola graph** $\Pi_p$ has vertex set $\mathbb{F}_p^2$ ($p^2$ vertices) and joins distinct vertices $(x, y)$ and $(z, w)$ by an edge if and only if $(x + z)^2 = y + w$. Because $2 \neq 0$ in $\mathbb{F}_p$, any two distinct vertices have at most one common neighbor, so $\Pi_p$ is $C_4$-free.

While an earlier version of the preprint conjectured that $\alpha(\Pi_p) = p^{1 + o(1)}$ (which would have refuted Erdős's conjecture that every $n$-vertex $C_4$-free graph has independence number $\Omega(n^{1/2 + \varepsilon})$ for some $\varepsilon > 0$), Michael Tait observed that the grid $(0, \frac{1}{4}\sqrt{p}) \times (\frac{p}{4}, \frac{p}{2}) \subseteq \mathbb{F}_p^2$ is an independent set of size $(1 + o(1))\frac{1}{16}p^{3/2}$, so $\alpha(\Pi_p) = \Omega(p^{3/2})$. A spectral bound on the adjacency eigenvalues ($\lambda_{\min}(\Pi_p) \ge -(\sqrt{p} + 1)$) combined with Hoffman's centered Rayleigh quotient yields the matching upper bound $\alpha(\Pi_p) = O(p^{3/2})$.

All definitions, claims, theorems, proofs, and remarks in `retraction.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero assumed open conjectures.

## Source-to-Lean Correspondence

| Source Location (`retraction.tex`) | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Definition (`Def`) | Parabola graph $\Pi_p$ on $\mathbb{F}_p^2$ | `Papers.arxiv_2108_08753.parabolaGraph` |
| Prose claim (line 68) | $\Pi_p$ is $C_4$-free for every odd prime $p$ | `Papers.arxiv_2108_08753.free_cycleGraph_four_parabolaGraph`, `Papers.arxiv_2108_08753.commonNeighbors_parabolaGraph_subsingleton` |
| Prose motivation (line 68) | $\alpha(\Pi_p) = p^{1 + o(1)}$ would refute Erdős's $C_4$-free independence conjecture | `Papers.arxiv_2108_08753.not_erdos_c4_indep_bound_of_subpolynomial_parabola` |
| Theorem (``, Tait) & proof | Grid $(0, \frac{1}{4}\sqrt{p}) \times (\frac{p}{4}, \frac{p}{2})$ is independent of size $\sim \frac{1}{16} p^{3/2}$, giving $\alpha(\Pi_p) = \Omega(p^{3/2})$ | `Papers.arxiv_2108_08753.taitIndepSet`, `Papers.arxiv_2108_08753.isIndepSet_taitIndepSet`, `Papers.arxiv_2108_08753.indepNum_parabolaGraph_ge_uniform`, `Papers.arxiv_2108_08753.tait_indepNum_lower_asymptotic`, `Papers.arxiv_2108_08753.tait_isBigO_indepNum` |
| Remark (`rem`) | Spectral argument gives $\alpha(\Pi_p) = O(p^{3/2})$, matching Tait's bound up to constants | `Papers.arxiv_2108_08753.neg_sqrt_sub_one_le_adjEigenvalues_parabolaGraph`, `Papers.arxiv_2108_08753.indepNum_parabolaGraph_le`, `Papers.arxiv_2108_08753.indepNum_parabolaGraph_isBigO`, `Papers.arxiv_2108_08753.indepNum_parabolaGraph_tight` |
| Abstract & prose refutation | $\Pi_p$ does not have independence number $p^{1 + o(1)} = n^{1/2 + o(1)}$ | `Papers.arxiv_2108_08753.not_parabolaGraph_indepNum_subpolynomial`, `Papers.arxiv_2108_08753.not_parabolaGraph_indepNum_subpolynomial_vertices` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2108_08753'
lake exe axioms --module 'Papers.arxiv_2108_08753'
```
