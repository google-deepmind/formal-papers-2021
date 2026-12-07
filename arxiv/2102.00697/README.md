# Zero-Error Sum Modulo Two with a Common Observation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Milad Sefidgaran and Aslan Tchamkerten,
*"Zero-Error Sum Modulo Two with a Common Observation"* (`arXiv:2102.00697v2`).

## Overview

In the zero-error modulo-two sum problem with a common observation (``),
Transmitter 1 observes $(\mathbf{X}, \mathbf{Z})$, Transmitter 2 observes
$(\mathbf{Y}, \mathbf{Z})$, and both encoders send variable-length uniquely decodable binary
codewords to a decoder that must reconstruct $\mathbf{X} \oplus \mathbf{Y}$ with zero error
whenever $(X, Y, Z)$ forms a Markov chain $X - Z - Y$.

Using a conditional-independence coupling
$(\tilde{\mathbf{X}}, \tilde{\mathbf{Y}}, \tilde{\mathbf{Z}}) - (M_1, M_2) - (\mathbf{X}, \mathbf{Y}, \mathbf{Z})$
and the average normalized Hamming distance $d_{\mathrm{avg}}(\mathbf{Z}) = \mathbb{E}[d_H(\mathbf{Z}, \tilde{\mathbf{Z}})]$,
the paper establishes new lower bounds on the achievable zero-error sum-rate $R_1 + R_2$ for a
canonical extreme source (``, Theorem 1) and for arbitrary binary
Markov sources $X - Z - Y$ (``, Theorem 2), together with
an extension of the Nair–Wang lower bound (``, Proposition 1) and
tightness analyses in three canonical regimes.

## Formalization Notes

1. **Typographical `2 g` for `2 w` in `\eqref{eq:LDefinition}` (`main.tex:321,323`, `arXiv:2102.00697v2`)**:
   In Theorem 2 (``), lines 321 and 323 of `main.tex` print
   $$2 g\, h_b\!\left(\frac{u_2}{w}\right) + 2(d' - w)\, h_b\!\left(\frac{u_3}{d' - w}\right)$$
   and
   $$2 g\, h_b\!\left(\frac{v_2}{w}\right) + 2(d' - w)\, h_b\!\left(\frac{v_3}{d' - w}\right),$$
   writing $2 g$ where $g : \mathcal{Z}^n \times \mathcal{Z}^n \to \{0,1\}^n$ is the vector-valued
   function from Lemma 2 (``), whereas $w \in [0, d']$ is the scalar
   coupling parameter defined on line 325 ($w \triangleq \hat{p}_{\mathbf{z},\tilde{\mathbf{z}},g(\mathbf{z},\tilde{\mathbf{z}})}(0,1,0)$ on line 370).
   `Papers.arxiv_2102_00697.generalInnerObj` in [`GeneralBound.lean`](Papers/arxiv_2102_00697/GeneralBound.lean) uses the
   intended scalar factor `2 * P.w` in both terms, under which Theorem 2
   (`Papers.arxiv_2102_00697.generalMainResult_lower_bound`), the reduction to Theorem 1
   (`Papers.arxiv_2102_00697.generalL_eq_mainResultL_of_isExtremeSource`), and all three
   tightness claims (`Papers.arxiv_2102_00697.generalMainResult_tight_independent`,
   `Papers.arxiv_2102_00697.generalMainResult_tight_constX`,
   `Papers.arxiv_2102_00697.generalMainResult_tight_identical`) hold.

2. **Comparison of Theorem 1 and Proposition 1 near $p = 0, 1$ (`main.tex:126` and Figure 2 ``, `arXiv:2102.00697v2`)**:
   Line 126 of `main.tex` states that for `\eqref{eq:probDist}`, Theorem 1 improves upon both the
   cut-set bound and Proposition 1 (``) for all non-trivial values of
   $p \in (0, 1)$, and Figure 2 (`exampleExtremeCase.pdf`, `main.tex:61–68`) plots Proposition 1
   strictly below Theorem 1 across all $p \in (0, 1)$. While Theorem 1 strictly improves upon the
   cut-set bound for every $p \in (0, 1)$ (`Papers.arxiv_2102_00697.cutSet_lt_mainResult`) and
   upon Proposition 1 at $p = 1/2$ (`Papers.arxiv_2102_00697.nairExtension_lt_mainResult_half`),
   near the endpoints $p = 0$ and $p = 1$ Proposition 1 exceeds Theorem 1. Under all hypotheses of
   `\eqref{eq:probDist}` and $X - Z - Y$ (standing-hypothesis non-vacuity proved in
   `Papers.arxiv_2102_00697.mainResult_nonvacuous`),
   `Papers.arxiv_2102_00697.mainResult_lt_nairExtension_one_sixteenth` in
   [`CouplingAndMainResult.lean`](Papers/arxiv_2102_00697/CouplingAndMainResult.lean) proves at $p = 1/16$ under standard
   Lean axioms that
   $$1 + L^*(1/16) \le \frac{143}{128} < \frac{15}{16} + h_b\!\left(\frac{1}{32}\right) \le \mathrm{nairExtensionBound}(\mu).$$
   No numbered theorem, proposition, lemma, reduction, or tightness claim in the paper depends on
   this prose comparison remark (Downstream results not formalized: None).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2102_00697.lean`](Papers/arxiv_2102_00697/) | Top-level umbrella module exporting all paper declarations |
| [`EntropyCalculus.lean`](Papers/arxiv_2102_00697/EntropyCalculus.lean) | Perspective binary entropy concavity and supplementary chain-rule, subadditivity, and binary perspective lemmas over `InformationTheory.realBinaryEntropyBits`, `entropyRVBits`, `condEntropyRVBits`, and `condMutualInfoRVBits` |
| [`Preliminaries.lean`](Papers/arxiv_2102_00697/Preliminaries.lean) | Markov sources $X - Z - Y$, block distributions $\mu^{\otimes n}$, zero-error variable-length coding schemes, Lemma 1 (``), ``, and the cut-set bound (``) |
| [`NairWangExtension.lean`](Papers/arxiv_2102_00697/NairWangExtension.lean) | Proposition 1 (``) extending the Nair–Wang bound to zero-error coding with a common observation |
| [`CouplingAndZDistance.lean`](Papers/arxiv_2102_00697/CouplingAndZDistance.lean) | Coupling `\eqref{eq:MarkovChain}`, Lemma 2 (``), entropy inequalities `\eqref{eq:zeroErrorEq1}`–`\eqref{eq:zeroErrorEq4}`, and Lemma 3 (``) |
| [`CouplingAndMainResult.lean`](Papers/arxiv_2102_00697/CouplingAndMainResult.lean) | Extreme source `\eqref{eq:probDist}`, Theorem 1 (``), joint non-vacuity, and comparisons with the cut-set bound and Proposition 1 |
| [`GeneralBound.lean`](Papers/arxiv_2102_00697/GeneralBound.lean) | Feasible domain `\eqref{eq:uvRange}`–`\eqref{eq:uvLinearC}`, objective `\eqref{eq:LDefinition}`, Theorem 2 (``), and joint non-vacuity |
| [`GeneralReduction.lean`](Papers/arxiv_2102_00697/GeneralReduction.lean) | Specialization of Theorem 2 to `\eqref{eq:probDist}` (`main.tex:338`) and tightness for independent $(X, Y, Z)$ (`main.tex:340`) |
| [`GeneralTightness.lean`](Papers/arxiv_2102_00697/GeneralTightness.lean) | Tightness of Theorem 2 for constant $X$ and for identical sources $X = Y = Z$ (`main.tex:340`) |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section II (``, lines 76–91) | `IsMarkovChainSource`, `XorCodingScheme`, `IsZeroErrorXorScheme`, `expectedSchemeLength`, `IsAchievableXorSumRate` |
| Cut-set bound (`\eqref{eq:cutSet}`, line 95) | `cutSet_lower_bound_block`, `cutSet_lower_bound` |
| Proposition 1 (``, lines 98–104) | `nairExtensionTermU`, `nairExtensionTermV`, `nairExtensionBound`, `nairExtension_lower_bound_block`, `nairExtension_lower_bound` |
| Extreme distribution (`\eqref{eq:probDist}`, lines 108–111) | `extremeSourcePMF`, `IsExtremeSource` |
| Theorem 1 (``, lines 114–125) | `mainResultL`, `mainResultLStar`, `mainResult_lower_bound_block`, `mainResult_lower_bound`, `mainResult_nonvacuous` |
| Bound comparisons (`main.tex:126`, ``) | `cutSet_lt_mainResult`, `nairExtension_lt_mainResult_half`, `mainResult_lt_nairExtension_one_sixteenth` |
| Equation `\eqref{eq:commonITBounds}` (lines 134–143) | `common_it_bounds` |
| Lemma 1 (``, lines 146–150, 240–245) | `condEntropy_messages_given_blockZ_eq` |
| Coupling (`\eqref{eq:MarkovChain}`, lines 152–156) | `coupledBlockPMF` |
| Equations `\eqref{eq:zeroErrorEq1}`–`\eqref{eq:zeroErrorEq4}` (lines 164–219) | `condEntropy_blockZ_given_msgPair_eq`, `condEntropy_msgPair_given_blockZ_pair_le`, `condEntropy_blockZ_snd_given_fst_le` |
| Lemma 2 (``, lines 183–187, 247–280) | `coupledBlockPMF_blockXor_eq`, `exists_sameFZeroError_fn` |
| Lemma 3 (``, lines 236–237, 282–301) | `normHammingDist`, `avgZDist`, `avgZDist_le` |
| Theorem 2 (``, lines 306–336) | `GeneralFeasibleParams`, `generalInnerObj`, `generalMaxTerm`, `generalL`, `generalLStar`, `generalMainResult_lower_bound_block`, `generalMainResult_lower_bound`, `generalMainResult_nonvacuous` |
| Reduction to Theorem 1 (`main.tex:338`) | `generalL_eq_mainResultL_of_isExtremeSource`, `generalLStar_eq_mainResultLStar_of_isExtremeSource` |
| Tightness cases (`main.tex:340`) | `generalMainResult_tight_independent`, `generalMainResult_tight_constX`, `generalMainResult_tight_identical` |

## Source & Attribution

- **Title**: *Zero-Error Sum Modulo Two with a Common Observation*
- **Author(s)**: Milad Sefidgaran, Aslan Tchamkerten
- **Copyright**: Copyright © 2021 Milad Sefidgaran, Aslan Tchamkerten (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00697 (`arXiv:2102.00697v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
