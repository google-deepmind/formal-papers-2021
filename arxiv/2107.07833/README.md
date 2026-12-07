# Boolean Functions on $S_n$ Which Are Nearly Linear

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuval Filmus, *Boolean Functions on $S_n$ Which Are Nearly Linear*
(`arXiv:2107.07833`, *Discrete Analysis* 2021:25, DOI `10.19086/da.30186`), characterizing
nearly linear Boolean functions and nearly Boolean linear functions on the symmetric group $S_n$
in the $L_2$, $L_0$, and $L_\infty$ metrics.

## Scope

- **Completeness**: All compiled definitions, lemmas, corollaries, and theorems in
  `filmus2021.tex` are formalized without `sorry`, including
  reusable symmetric-group Boolean-function foundations in
  `PaperLib.Analysis.BooleanFunction.SymmetricGroup` (the Ellis–Friedgut–Pilpel theorem,
  Theorem 2.8, and the Kindler–Safra stability conjecture, Conjecture 1.8,
  together with its degree-$0$ base case).
- **Formalization notes**: Theorem 1.6 (`filmus2021.tex:167-170`) states an $L_0$
  conclusion $\Pr[f \neq g] = O(\varepsilon / \delta)$ whereas its proof (`filmus2021.tex:729-737`)
  and downstream use in Theorem 1.5 (`filmus2021.tex:754`) establish the $L_2$ conclusion
  $\mathbb{E}[(f - g)^2] = O(\varepsilon / \delta)$. Both the counterexample to the literal $L_0$
  statement (`Papers.arxiv_2107_07833.thm_main_2a_literal_false`) and the sharp $L_2$ theorem
  (`Papers.arxiv_2107_07833.thm_main_2a`) are formalized; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Declarations |
|---|---|---|
| `PaperLib.Analysis.BooleanFunction.SymmetricGroup` | §1, §2.7 | `BooleanFunction.permCoset`, `permCoord`, `symExpect`, `symProb`, `IsPermLinear`, `IsPermDictator`, `ellis_friedgut_pilpel` (Theorem 2.8), `KindlerSafraPermConjecture` (Conjecture 1.8) |
| `Papers.arxiv_2107_07833.Rounding` | §1 Notation | `distZeroOne`, `roundZeroOne`, `distInt`, `roundInt`, `roundZeroOneNegOne` |
| `Papers.arxiv_2107_07833.CubeFKN` | §2.1, §3.1, §4.1 | `fkn_cube_zero_one` (Theorem 2.1), `fkn_cube_linear_close_to_boolean` (Corollary 2.2), `fkn_cube_l0` (Lemma 3.1), `fkn_cube_linf` (Lemma 4.1) |
| `Papers.arxiv_2107_07833.Defs` | §1, §2.5 | `IsCloseToLinear`, `IsCloseToBooleanL2`, `IsCloseToBooleanL0`, `IsCloseToBooleanLinf`, `cosetSum`, `cosetUnion`, `nonDisjointCosetPairs`, `IsEpsDisjointCosetFamily`, `symExpect_cosetSum_sq` |
| `Papers.arxiv_2107_07833.CubeReduction` | §2.2, §2.7 | `rectMinor`, `cubeEmbed`, `symExpect_cubeEmbed`, `symProb_cubeEmbed`, `linear_comp_cubeEmbed`, `thm_efp` (Theorem 2.8) |
| `Papers.arxiv_2107_07833.L2Sparse` | §2.3 | `lem_l2_sparse` (Lemma 2.3) |
| `Papers.arxiv_2107_07833.Sporadic` | §2.4 | `lem_sporadic` (Lemma 2.4) |
| `Papers.arxiv_2107_07833.SumOfCosets` | §2.5 | `lem_sporadic_relative_one`, `lem_sporadic_relative_two` (Lemma 2.5), `lem_sum_of_cosets_direct`, `lem_sum_of_cosets_converse` (Lemma 2.6) |
| `Papers.arxiv_2107_07833.ConstantOrDictator` | §2.6 | `lem_constant_or_dictator` (Lemma 2.7) |
| `Papers.arxiv_2107_07833.L2Main` | §1, §2.7 | `thm_main_1_direct`, `thm_main_1_converse` (Theorem 1.1), `thm_main_2_direct`, `thm_main_2_converse` (Theorem 1.2), `thm_main_1a` (Theorem 1.5), `thm_main_2a`, `thm_main_2a_literal_false` (Theorem 1.6) |
| `Papers.arxiv_2107_07833.L0SquareSystems` | §3.2 | `allSquares`, `SquaresCompatible`, `pairSlot`, `squareSystem`, `symExpect₂`, `symProb₂`, `symCondProb₂` |
| `Papers.arxiv_2107_07833.L0Relative` | §3.2 | `lem_l0_relative` (Lemma 3.2) |
| `Papers.arxiv_2107_07833.L0Sparse` | §3.3 | `lem_l0_sparse` (Lemma 3.3) |
| `Papers.arxiv_2107_07833.L0Main` | §1, §3.4 | `thm_main_3_direct`, `thm_main_3_converse` (Theorem 1.3), `thm_main_3a` (Theorem 1.7) |
| `Papers.arxiv_2107_07833.LinfApprox` | §1, §4.2–4.4 | `lem_linf_sparse` (Lemma 4.2), `lem_linf_sporadic` (Lemma 4.3), `lem_linf_sum_of_cosets` (Lemma 4.4), `thm_main_4` (Theorem 1.4) |

## Formalization Notes

Source: Yuval Filmus, *Boolean Functions on $S_n$ Which Are Nearly Linear*, `arXiv:2107.07833`
(*Discrete Analysis* 2021:25, DOI `10.19086/da.30186`), compiled from
`filmus2021.tex`.

### 1. Theorem 1.6 (`filmus2021.tex:167-170`) — $L_0$ vs. $L_2$ conclusion

- **Literal statement (`filmus2021.tex:167-170`)**:
  > If $f \colon S_n \to \mathbb{R}$ is linear, $\varepsilon$-close to Boolean, and
  > $\delta \le \mathbb{E}[f] \le 1 - \delta$, where $\delta \ge K \sqrt{\varepsilon}$, then
  > $\Pr[f \neq g] = O(\varepsilon / \delta)$ for some dictator $g$.
- **Note**: The conclusion writes $\Pr[f \neq g] = O(\varepsilon / \delta)$ (an $L_0$
  distance bound) rather than the $L_2$ bound $\mathbb{E}[(f - g)^2] = O(\varepsilon / \delta)$.
  Because a linear function $f \colon S_n \to \mathbb{R}$ that is $\varepsilon$-close to Boolean in
  $L_2$ need not take values in $\{0, 1\}$ at any permutation, its $L_0$ disagreement with every
  $\{0, 1\}$-valued dictator $g$ can equal $1$ even for arbitrarily small $\varepsilon > 0$.
- **Counterexample (`Papers.arxiv_2107_07833.thm_main_2a_literal_false`)**: For every
  $n \ge 2$ and every $K, C > 0$, set $\delta = 1 / n$,
  $\eta = \min(1/4, \delta / K, \sqrt{\delta / (2C)})$, $\varepsilon = \eta^2$, and
  $f(\pi) = (1 - 2\eta) x_{0,0}(\pi) + \eta$. Then $f$ is linear,
  $\mathbb{E}[\mathrm{dist}(f, \{0, 1\})^2] = \eta^2 = \varepsilon$,
  $\delta \le \mathbb{E}[f] \le 1 - \delta$, and $K \sqrt{\varepsilon} \le \delta$, yet
  $f(\pi) \in \{\eta, 1 - \eta\} \cap \{0, 1\} = \emptyset$ for all $\pi \in S_n$, so
  $\Pr[f \neq g] = 1 > C (\varepsilon / \delta)$ for every dictator $g$.
- **Repair (`Papers.arxiv_2107_07833.thm_main_2a`)**: Replacing the conclusion by
  $\mathbb{E}[(f - g)^2] = O(\varepsilon / \delta)$ matches the proof actually given in Section 2.7
  (`filmus2021.tex:729-737`) as well as the application inside the proof of Theorem 1.5
  (`filmus2021.tex:754`), and is formalized in full under standard Lean axioms.

## Source & Attribution

- **Title**: *Boolean functions on $S_n$ which are nearly linear*
- **Author(s)**: Yuval Filmus
- **Copyright**: Copyright © 2021 Yuval Filmus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07833 (`arXiv:2107.07833v2`); DOI: https://doi.org/10.19086/da.30186; *Discrete Analysis*, 2021:25 (published 13 December 2021; formalized from the published *Discrete Analysis* 2021:25 camera-ready LaTeX source `filmus2021.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.
