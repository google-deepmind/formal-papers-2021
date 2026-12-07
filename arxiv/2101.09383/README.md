# The Lightning Model (`arXiv:2101.09383`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of James T. Campbell, Alexandra Deane,
and Anthony Quas, *The Lightning Model*
(`Lightning_Model_revise_jtp.tex`, `arXiv:2101.09383`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: James T. Campbell, Alexandra Deane, and Anthony Quas, *The Lightning Model*,
`arXiv:2101.09383` (`https://arxiv.org/abs/2101.09383`, `math.PR`, 2021;
`Lightning_Model_revise_jtp.tex`).

All counterexamples, quantitative bounds, and amended statements cited below are proved in
`namespace Papers.arxiv_2101_09383` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Boundary Parameter $\epsilon = 1$ in Lemma 4.3(2) (``, ``, `Lightning_Model_revise_jtp.tex:730, 733-734`)

- **Compiled source statement**: Under the Lightning Model's standing parameter range
  $\epsilon \in [0, 1]$ (`Lightning_Model_revise_jtp.tex:115, 172, 187, 195`), Lemma 4.3
  (`Lightning_Model_revise_jtp.tex:730`) assumes only $\epsilon > 0$, and Part 2
  (``, `Lightning_Model_revise_jtp.tex:733-734`) states that for
  $n > \log(1/\epsilon)$ and $\eta = \log(1/\epsilon)/n$, *every* vertex configuration
  $\phi \in \mathbb{V}$ has the property that all vertices in the central sub-box $B_n$ are
  bidirectionally connected in $f_\epsilon(\Psi_n^\eta(\phi))$ (and in particular the strongly
  connected component of the origin contains $B_n$).
- **Analysis and Lean counterexample**: At the boundary value $\epsilon = 1$, every $n \ge 1$
  satisfies $n > 0 = \log(1/1)$ (`Papers.arxiv_2101_09383.lemma43_part2_standing_hypotheses_at_one`),
  giving $\eta = \log(1/1)/n = 0$ and $\Psi_n^0 = \mathrm{id}$
  (`Papers.arxiv_2101_09383.boxScaleTransform_zero`). For the deterministic configuration
  $\phi_0 \in \mathbb{V}$ (`Papers.arxiv_2101_09383.zeroAtOriginConfig`) defined by
  $\phi_0(0) = 0$ and $\phi_0(v) = 1$ for $v \neq 0$, every neighbor $d$ of $0$ satisfies
  $\phi_0(d) = 1 \not< 0 + 1 = \phi_0(0) + \epsilon$, so the origin has no outgoing open directed
  edges in $f_1(\Psi_n^0(\phi_0))$. Consequently, $(1, 0) \in B_n$ is not bidirectionally connected
  to $0$ and $B_n$ is not contained in the strong cluster of $0$
  (`Papers.arxiv_2101_09383.not_intLInfBall_subset_strongCluster_zeroAtOriginConfig`,
  `Papers.arxiv_2101_09383.not_forall_eps_le_one_box_biConnected_edgeMap_boxScaleTransform`,
  `Papers.arxiv_2101_09383.not_forall_eps_le_one_intLInfBall_subset_strongCluster`).
- **Resolution and downstream impact**: Restricting to $\epsilon \in (0, 1)$ ensures
  $\eta = \log(1/\epsilon)/n \in (0, 1)$ whenever $n > \log(1/\epsilon)$, under which Lemma 4.3(2)
  holds for every $\phi \in \mathbb{V}$
  (`Papers.arxiv_2101_09383.box_biConnected_edgeMap_boxScaleTransform`,
  `Papers.arxiv_2101_09383.intLInfBall_subset_strongCluster_edgeMap_boxScaleTransform`). In
  Theorem 4.2 (``, `Lightning_Model_revise_jtp.tex:704-708`), the
  boundary case $\epsilon \ge 1$ holds directly because $\mathbb{P}_\epsilon$-almost every
  configuration has all directed edges open and hence $N_\omega = 1$, so Theorem 4.2 holds in full
  for every $\epsilon > 0$
  (`Papers.arxiv_2101_09383.exists_numInfStrongClusters_ae_mem_zero_one_top`,
  `Papers.arxiv_2101_09383.ae_numInfStrongClusters_mem_zero_one_top`).

---

### 2. Dependence of $\delta > 0$ on $\epsilon$ in Lemma 4.3(3) (``, ``, `Lightning_Model_revise_jtp.tex:735-739`)

- **Compiled source statement**: Lemma 4.3(3) (``,
  `Lightning_Model_revise_jtp.tex:735-739`) states that for $n > 1/\epsilon$ and
  $\eta = \log(1/\epsilon)/n$, there exists a universal constant $\delta > 0$, *"independent of
  $\epsilon$ and $n$"*, such that
  $$\lambda\Big(\big\{\phi \in \mathbb{V} : f_\epsilon(\phi) \preceq f_\epsilon(\Psi_n^\eta(\phi))\big\}\Big) \ge \delta.$$
  By contrast, the proof (`Lightning_Model_revise_jtp.tex:918-923`) fixes $\epsilon$ and shows that
  the asymptotic lower bound approaches $\epsilon^{8/\epsilon}$ as $n \to \infty$, which depends on
  $\epsilon$ and vanishes as $\epsilon \to 0^+$.
- **Analysis and Lean counterexample**: For every $\epsilon \in (0, 1)$ and $n > \log(1/\epsilon)$
  with $\eta = \log(1/\epsilon)/n$, the $2n$ pairwise vertex-disjoint outward boundary edges
  $((k, 2n - 1), (k, 2n))$ ($0 \le k < 2n$) from $L_1$ to $L_0$ break independently whenever
  $\phi_{(k, 2n - 1)} \in [(1 - \epsilon)/2, 1 - \epsilon]$ and
  $(1 - \eta)\phi_{(k, 2n - 1)} + \epsilon \le \phi_{(k, 2n)} < \phi_{(k, 2n - 1)} + \epsilon$, an
  event of probability at least $\eta (1 - \epsilon)^2 / 4$. By mutual independence across the $2n$
  disjoint vertex pairs,
  $$\lambda\Big(\big\{\phi \in \mathbb{V} : f_\epsilon(\phi) \preceq f_\epsilon(\Psi_n^\eta(\phi))\big\}\Big)
    \le \Big(1 - \frac{\eta (1 - \epsilon)^2}{4}\Big)^{2n}
    \le \exp\!\Big(-\frac{(1 - \epsilon)^2}{2}\log\frac{1}{\epsilon}\Big)$$
  (`Papers.arxiv_2101_09383.vertexMeasure_noBreak_boxScaleTransform_le`). Since this upper bound
  is independent of $n$ and tends to $0$ as $\epsilon \to 0^+$, no constant $\delta > 0$
  independent of both $\epsilon$ and $n$ exists
  (`Papers.arxiv_2101_09383.not_exists_universal_delta_noBreak_boxScaleTransform`,
  `Papers.arxiv_2101_09383.not_exists_universal_delta_noBreak_boxScaleTransform_Ioc`; joint
  hypothesis satisfiability in `Papers.arxiv_2101_09383.exists_eps_and_nat_inv_lt`).
- **Resolution and downstream impact**: For each fixed $\epsilon \in (0, 1)$, there exists a
  constant $\delta > 0$ independent of $n$ lower-bounding the no-break probability for all
  $n > 1/\epsilon$ (`Papers.arxiv_2101_09383.exists_delta_noBreak_boxScaleTransform`). Because
  the proof of Theorem 4.2 (``, `Lightning_Model_revise_jtp.tex:928`)
  fixes $\epsilon > 0$ at the outset, uniformity in $n$ for fixed $\epsilon$ suffices completely
  for `Papers.arxiv_2101_09383.exists_numInfStrongClusters_ae_mem_zero_one_top` and
  `Papers.arxiv_2101_09383.ae_numInfStrongClusters_mem_zero_one_top`.

## Source & Attribution

- **Title**: *The Lightning Model*
- **Author(s)**: James T. Campbell, Alexandra Deane, Anthony Quas
- **Copyright**: Copyright © 2021 James T. Campbell, Alexandra Deane, Anthony Quas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09383 (`arXiv:2101.09383v3`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- All definitions, constructions, intermediate lemmas, propositions, theorems, and formalizable
  examples in `Lightning_Model_revise_jtp.tex` are formalized in
  `namespace Papers.arxiv_2101_09383` under standard Lean axioms.
- In Section 3 (``), rather than relying on an external numerical bound for
  the self-avoiding walk connective constant on $\mathbb{Z}^2$, the subcritical absence of weak
  percolation for all $\epsilon \le 0.1481$ is proved directly via an explicit rational
  piecewise-linear renewal majorant (`PWLMajorant.lean`, `PWLCertificate.lean`,
  `WalkSurvival.lean`, `Subcritical.lean`) alongside the paper's $28 \times 28$ transfer-operator
  matrix spectral radius bound (`Operator.lean`).
- In Section 4 (``), two statement discrepancies in the intermediate auxiliary
  Lemma 4.3 (``, `Lightning_Model_revise_jtp.tex:730-739`) — the boundary case
  $\epsilon = 1$ in Part 2 and the dependence of $\delta > 0$ on $\epsilon$ as $\epsilon \to 0^+$
  in Part 3 — are paired with formal counterexamples in `BoxScaleCounterexamples.lean` and repaired
  statements in `UniqueCluster.lean` (see `## Formalization Notes`); the Section 4 main theorem
  (``) holds in full generality for all $\epsilon > 0$.
- Section 5 (``) records open problems and two illustrative examples; Example
  `ex:inffromfin` (creating an infinite strong cluster by toggling a single edge) is formalized
  in `ClusterCount.lean`, while Example `ex:trifpts` (a qualitative schematic remark on directed
  splitting points referencing an unbundled figure) and the two open questions are non-theorem
  discussions outside the formal theorem inventory.

## Module Map

- [`Papers/arxiv_2101_09383.lean`](Papers/arxiv_2101_09383/) — root export module importing all
  submodules.
- [`Papers/arxiv_2101_09383/Defs.lean`](Papers/arxiv_2101_09383/Defs.lean) — Section 2 definitions of vertex potentials
  $\mathbb{V} = [0,1]^{\mathbb{Z}^2}$, edge configurations $\mathbb{E}$, threshold maps
  $f_\epsilon$, pushforward measures $\mathbb{P}_\epsilon$, weak and strong percolation events,
  König's lemma characterization of weak percolation, monotonicity in $\epsilon$
  (Theorem `thm:monot`), mirror symmetry $\mathbb{P}_\epsilon(\{0 \xrightarrow{\epsilon} \infty\})
  = \mathbb{P}_\epsilon(\{\infty \xrightarrow{\epsilon} 0\})$, and $\epsilon = 1$ strong
  percolation.
- [`Papers/arxiv_2101_09383/Operator.lean`](Papers/arxiv_2101_09383/Operator.lean) — Section 3 transfer operator
  $\mathscr{L}^\epsilon$, survival functions $F^\epsilon_n(y)$, piecewise polynomial space
  $\mathcal{F}^\epsilon$ and its basis $\{h_{j,i}\}$ (Lemma `lem:inv`), matrix representation
  $A$, and spectral radius bound $\rho(A) < 0.373246$ at $\epsilon_0 = 0.1481$.
- [`Papers/arxiv_2101_09383/PWLMajorant.lean`](Papers/arxiv_2101_09383/PWLMajorant.lean) — 20-knot piecewise-linear hat
  basis on $[0,1]$ and exact rational integral matrices majorizing $\mathscr{L}^{\epsilon_0}$ and
  U-turn operators.
- [`Papers/arxiv_2101_09383/PWLCertificate.lean`](Papers/arxiv_2101_09383/PWLCertificate.lean) — explicit rational
  certificate vectors $(g, a, b)$ and recurrence bounds for non-U-turn and U-turn self-avoiding
  walk counts.
- [`Papers/arxiv_2101_09383/WalkSurvival.lean`](Papers/arxiv_2101_09383/WalkSurvival.lean) — self-avoiding walk survival
  integrals $Z_n(x)$, rotational symmetry on $\mathbb{Z}^2$, and non-shortcutting path bounds.
- [`Papers/arxiv_2101_09383/Subcritical.lean`](Papers/arxiv_2101_09383/Subcritical.lean) — renewal decomposition of
  self-avoiding walks at first U-turns and proof of Theorem (Section 3): $\mathbb{P}_\epsilon(\{0
  \xrightarrow{\epsilon} \infty\}) = 0$ for all $\epsilon \le 0.1481$ (including $\epsilon = 0$).
- [`Papers/arxiv_2101_09383/Supercritical.lean`](Papers/arxiv_2101_09383/Supercritical.lean) — proof of Proposition
  `prop:sup-nice` ($\mathbb{P}_\epsilon(\{0 \xleftrightarrow{\epsilon} \infty\}) > 0$ for
  $\epsilon > p_{\mathrm{site}}$) and an explicit upper bound $p_{\mathrm{site}} < 1$ on
  $\mathbb{Z}^2$.
- [`Papers/arxiv_2101_09383/ClusterCount.lean`](Papers/arxiv_2101_09383/ClusterCount.lean) — Section 4 definition of the
  infinite strong cluster count $N_\omega$, finite-box crossing counts $C(m,n,r)(\omega)$,
  triple-limit convergence and measurability, spatial translation ergodicity on $\mathbb{Z}^2$,
  and Section 5 Example `ex:inffromfin`.
- [`Papers/arxiv_2101_09383/UniqueCluster.lean`](Papers/arxiv_2101_09383/UniqueCluster.lean) — layer-scaling map
  $\Psi_n^\eta$, proof of Lemma `lem:PsiProps` for $\epsilon \in (0, 1)$ (positivity preservation,
  bidirectional center box $B_n$, and fixed-$\epsilon$ uniform-in-$n$ no-break probability bound),
  and proof of the Section 4 main theorem (`no 2 infinite clusters`): for every $\epsilon > 0$,
  $N_\omega \in \{0, 1, \infty\}$ $\mathbb{P}_\epsilon$-almost surely.
- [`Papers/arxiv_2101_09383/BoxScaleCounterexamples.lean`](Papers/arxiv_2101_09383/BoxScaleCounterexamples.lean) — formal
  counterexample at $\epsilon = 1$ for Lemma `lem:PsiProps`(2) together with quantitative upper
  bound $\exp(-((1 - \epsilon)^2 / 2)\log(1/\epsilon))$ and refutation of a universal
  $\epsilon$-independent $\delta > 0$ in Lemma `lem:PsiProps`(3).
- `## Formalization Notes` — statement discrepancies and formalization
  notes for Lemma `lem:PsiProps`.
