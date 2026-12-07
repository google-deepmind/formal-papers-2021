# Perfect matching and distance spectral radius in graphs and bipartite graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuke Zhang and Huiqiu Lin, *"Perfect matching and distance spectral radius
in graphs and bipartite graphs"*, `arXiv:2101.04324v1` (2021).

## Source & Attribution

- **Title**: *Perfect matching and distance spectral radius in graphs and bipartite graphs*
- **Author(s)**: Yuke Zhang, Huiqiu Lin
- **Copyright**: Copyright © 2021 Yuke Zhang, Huiqiu Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04324 (`arXiv:2101.04324v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Distance spectral radius of $S_{n, n/2 - 1}$ and the $n = 10$ boundary in Theorem 1.1
   (`main.tex`, lines 156–162 and 382–407, `arXiv:2101.04324v1`)**:
   - On line 388, the $2 \times 2$ quotient matrix
     $$\begin{pmatrix} \frac{n}{2} - 2 & \frac{n}{2} + 1 \\ \frac{n}{2} - 1 & n \end{pmatrix}$$
     of $D(S_{n, n/2 - 1})$ has characteristic polynomial
     $\lambda^2 - \frac{3n - 4}{2}\lambda + \frac{n^2 - 8n + 4}{4}$ and discriminant
     $\frac{5n^2 + 8n}{4}$, so its largest eigenvalue is
     $$\lambda_1(D(S_{n, n/2 - 1})) = \frac{3n - 4 + \sqrt{5n^2 + 8n}}{4}$$
     rather than $\frac{3n - 4 + \sqrt{n^2 + 24n - 16}}{4}$ as written on line 388.
   - Because of that expression, lines 156–159 and 401–403 place $n = 10$ in part (i) of
     Theorem 1.1 ($4 \le n \le 10$). With the exact formula,
     $\lambda_1(D(S_{n, n/2 - 1})) \le \lambda_1(D(G^*(n)))$ holds for even $n \in \{4, 6, 8\}$
     (with $S_{4,1} \cong G^*(4)$ and equality
     $\lambda_1(D(S_{4,1})) = \lambda_1(D(G^*(4))) = 2 + \sqrt{7}$ at $n = 4$, and strict
     inequality $\lambda_1(D(S_{n, n/2 - 1})) < \lambda_1(D(G^*(n)))$ for $n \in \{6, 8\}$),
     whereas at $n = 10$ we have
     $\lambda_1(D(G^*(10))) < \frac{13 + \sqrt{145}}{2} = \lambda_1(D(S_{10,4}))$ and
     $G^*(10) \not\cong S_{10,4}$.
   - In Lean, `Papers.arxiv_2101_04324.distanceSpecRadius_splitStarGraph_half_sub_one`
     establishes the exact formula $(3n - 4 + \sqrt{5n^2 + 8n}) / 4$,
     `Papers.arxiv_2101_04324.not_theorem_pm_part_one` and
     `Papers.arxiv_2101_04324.counterexample_theorem_pm_ten` formalize the counterexample at
     $n = 10$ under all standing hypotheses,
     `Papers.arxiv_2101_04324.splitStarGraph_four_one_iso_generalExtremalGraph_four`,
     `Papers.arxiv_2101_04324.distanceSpecRadius_splitStarGraph_four_one`,
     `Papers.arxiv_2101_04324.distanceSpecRadius_generalExtremalGraph_four`,
     `Papers.arxiv_2101_04324.claim_pm_five_lt`,
     `Papers.arxiv_2101_04324.claim_pm_five_repaired`, and
     `Papers.arxiv_2101_04324.theorem_pm_small` prove the sharp part (i) for even
     $4 \le n \le 8$ (with equality if and only if $G^*(n) \cong S_{n, n/2 - 1}$),
     and `Papers.arxiv_2101_04324.theorem_pm_large` extends part (ii) to all even $n \ge 10$
     (with `Papers.arxiv_2101_04324.theorem_pm_twelve` giving the $n \ge 12$ specialization).
     Non-vacuity across all branches is verified in
     `Papers.arxiv_2101_04324.joint_nonvacuity_general_graphs`.

2. **Wiener index and polynomial identity in Claim 2 of Theorem 1.2
   (`main.tex`, lines 513–559, `arXiv:2101.04324v1`)**:
   - On line 539, summing the vertex transmissions of $B_{n-1,n-2}$ across the four partition
     blocks $S$, $X - S$, $N(S)$, and $Y - N(S)$ of sizes $n - 1$, $1$, $n - 2$, and $2$ yields
     $2W(B_{n-1,n-2}) = 6n^2 + 4n - 8$, so
     $$\frac{2W(B_{n-1,n-2})}{2n} = 3n + 2 - \frac{4}{n}$$
     rather than $2n + 5 - \frac{6}{n}$ (for instance, at $n = 3$, $2W(B_{2,1}) / 6 = 29 / 3 \ne 9$).
     In Lean, `Papers.arxiv_2101_04324.two_mul_wienerIndex_bipartiteExtremalGraph` and
     `Papers.arxiv_2101_04324.two_mul_wienerIndex_div_bipartiteExtremalGraph` establish the
     exact identity for all $n \ge 3$,
     `Papers.arxiv_2101_04324.counterexample_wienerIndex_bipartiteExtremalGraph_three`
     formalizes the $n = 3$ counterexample, and
     `Papers.arxiv_2101_04324.two_mul_lt_distanceSpecRadius_bipartiteExtremalGraph` proves the
     downstream bound $2n < \lambda_1(D(B_{n-1,n-2}))$ directly from `bipartiteExtremalPoly`.
   - On lines 549–554, the polynomial difference evaluates to
     $g(s) = -4(s - 2)(-s + n - 1)(-3s^2 + 3(n + 1)s + 4n^2 + 19n + 6)$ (with $3(n + 1)s$ in
     place of $(3s + 3)n$), and at $s = 2$ equality holds ($g(2) = 0$ and $B_{2,1} \cong B_{n-1,n-2}$).
     In Lean, `Papers.arxiv_2101_04324.claim_bppm_two` handles $s = 2$ via
     `bipartiteDefectGraph_two_one_iso_bipartiteExtremalGraph` and proves the strict spectral
     inequality for $3 \le s \le n - 2$, completing Theorem 1.2
     (`Papers.arxiv_2101_04324.theorem_bppm`, `Papers.arxiv_2101_04324.theorem_bppm_iff`) for
     all $n \ge 3$, with non-vacuity verified in
     `Papers.arxiv_2101_04324.joint_nonvacuity_bipartite_graphs`.

## Module Map

- [Papers/arxiv_2101_04324.lean](Papers/arxiv_2101_04324/): root module importing all five paper
  components.
- [Defs.lean](Papers/arxiv_2101_04324/Defs.lean): `matchingNumber`, `IsBalancedBipartite`, `wienerIndex`, the Wiener
  index Rayleigh lower bound, extremal families (`splitStarGraph`, `generalExtremalGraph`,
  `bipartiteExtremalGraph`), barrier-reduction families (`doubleJoinGraph`, `tildeGraph`,
  `bipartiteDefectGraph`), and boundary graph isomorphisms.
- [ExtremalSpectra.lean](Papers/arxiv_2101_04324/ExtremalSpectra.lean): perfect-matching obstructions, exact distance
  spectral radius of $S_{n, n/2 - 1}$ (`distanceSpecRadius_splitStarGraph_four_one`,
  `distanceSpecRadius_generalExtremalGraph_four`), three-part equitable quotient cubics
  `tildePoly` and `generalExtremalPoly`, spectral comparison claims (`claim_pm_three`,
  `claim_pm_four`, `claim_pm_five_lt`, `claim_pm_five_repaired`), and
  `counterexample_theorem_pm_ten`.
- [BarrierReduction.lean](Papers/arxiv_2101_04324/BarrierReduction.lean): Tutte's 1-factor theorem (`lemma_tutte`),
  barrier supergraph completion, and coalescence/isolation claims (`claim_pm_one`,
  `claim_pm_two`).
- [GeneralGraphs.lean](Papers/arxiv_2101_04324/GeneralGraphs.lean): Theorem 1.1 (`theorem_pm_small`,
  `theorem_pm_small_iff`, `theorem_pm_large`, `theorem_pm_large_iff`, `theorem_pm_twelve`),
  `not_theorem_pm_part_one`, and `joint_nonvacuity_general_graphs`.
- [BipartiteGraphs.lean](Papers/arxiv_2101_04324/BipartiteGraphs.lean): Hall's theorem (`lemma_hall`), bipartite spectral
  comparison claims (`claim_bppm_one`, `claim_bppm_two`), exact Wiener index formula and $n = 3$
  counterexample (`two_mul_wienerIndex_bipartiteExtremalGraph`,
  `counterexample_wienerIndex_bipartiteExtremalGraph_three`), Theorem 1.2
  (`theorem_bppm_of_isBipartiteWith`, `theorem_bppm`, `theorem_bppm_iff`), and
  `joint_nonvacuity_bipartite_graphs`.
