# On the Descriptive Complexity of Homogeneous Continua (`arXiv:2103.01202v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paweł Krupski, *On the descriptive complexity of homogeneous continua* (`Topology and its Applications` 304 (2021) 107794, `arXiv:2103.01202v1`), from compiled `main.tex` (with metadata in `arxiv_metadata.json` and `NOTICE`).

## Source & Attribution

- **Title**: *On the descriptive complexity of homogeneous continua*
- **Author(s)**: Paweł Krupski
- **Copyright**: Copyright © 2021 Paweł Krupski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.01202 (`arXiv:2103.01202v1`); DOI: https://doi.org/10.1016/j.topol.2021.107794; Topology and its Applications 304(2021) 107794
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Coverage**: Every compiled definition, equation, lemma, and theorem in `main.tex` (`\eqref{h}`, `\eqref{partial}`, ``–``, `\eqref{F}`, and the Main Theorem) is formalized for all $2 \le n \le \omega$ (`n : ℕ∞`, `2 ≤ n`), covering both finite-dimensional cubes $I^n$ ($2 \le n < \omega$) and the Hilbert cube $I^\omega$ (`n = ⊤`).
- **Closure of $c_0$ inside $\hat{c}_0$ and non-$G_{\delta\sigma}$**: Instead of using the $F_{\sigma\delta}$-absorber homeomorphism $\hat{c}_0 \simeq_t c_0$ of Dijkstra–van Mill–Mogilski (1992), `MainTheorem` constructs an explicit elementary closed topological embedding `cZeroEmbed : cZeroSet → cZeroCube` ($c_0 \hookrightarrow \hat{c}_0$) via `Nat.unpair` truncation and composes it with the sawtooth closed embedding $\hat{c}_0 \hookrightarrow \mathcal{H}(I^n)$. Non-$G_{\delta\sigma}$ and $\boldsymbol{\Pi}^0_3$-hardness of $\mathcal{H}(I^n)$ follow from Wadge reducibility (`eventuallyFalseMatrix ≤_W c₀`) and Lavrentiev's theorem on $G_{\delta\sigma}$ invariance across completely metrizable spaces.
- **Line 88 (`main.tex:88`, `arXiv:2103.01202v1`) — containment of $H(X)$ in $Aut_p(I^n)$ (Case-1 repair)**: Line 88 states that for any $X \in 2^{I^n}$, the autohomeomorphism space $H(X)$ (with uniform convergence) is a closed subspace of $Aut_p(I^n)$. However, under the standing definitions, $2^{I^n}$ consists of all nonempty compact subsets of $I^n$, whereas $C(I^n) \subsetneq 2^{I^n}$ requires connectedness and $Aut_p(I^n)$ consists of partial autohomeomorphisms whose domain lies in $C(I^n)$. Whenever $X \in 2^{I^n} \setminus C(I^n)$ is disconnected, $\mathrm{id}_X \in H(X)$ maps to $H_p(I^n, I^n) \setminus Aut_p(I^n)$. Subsequent results in the paper (starting with Lemma 3) only use $H(X) \subseteq Aut_p(I^n)$ when $X \in C(I^n)$.
  - **Lean counterexample**: For every $1 \le n \le \omega$ (in particular all $2 \le n \le \omega$), `Papers.arxiv_2103_01202.disconnectedTwoPointCompact` ($\{(0,\dots,0), (1,\dots,1)\} \in 2^{I^n}$) is proved disconnected (`Papers.arxiv_2103_01202.not_isConnected_disconnectedTwoPointCompact`), and its identity autohomeomorphism lies in `CompactPartialHomeo (Cube n) (Cube n)` outside `partialAutSet n` (`Papers.arxiv_2103_01202.refl_disconnectedTwoPointCompact_notMem_partialAutSet`).
  - **Sharp repaired embeddings**: Both the ambient $2^{I^n}$ embedding into $H_p(I^n, I^n)$ (`Papers.arxiv_2103_01202.isClosedEmbedding_compactsHomeoEmbed`, `Papers.arxiv_2103_01202.range_compactsHomeoEmbed`) and the continuum-restricted embedding into $Aut_p(I^n)$ for $X \in C(I^n)$ (`Papers.arxiv_2103_01202.isClosedEmbedding_autoHomeoEmbed`, `Papers.arxiv_2103_01202.range_autoHomeoEmbed`) are proved in `Papers/arxiv_2103_01202/PartialAut.lean`, together with equivalence between the `X ≃ₜ X` compact-open topology and uniform convergence on compact metric spaces (`Papers.arxiv_2103_01202.tendsto_homeomorph_iff_tendstoUniformly`).

## Section-to-Module Map

| Source section / label | Lean file | Main declarations |
| :--- | :--- | :--- |
| Definition `\eqref{h}`, cubes $I^n$, $2^{I^n}$, $C(I^n)$, $\mathcal{H}(I^n)$ (lines 64–70) | `Papers/arxiv_2103_01202/Cube.lean` | `Cube`, `CompactSubsets`, `ContinuumSpace`, `homogeneousContinua`, `mem_homogeneousContinua_iff`, `continuumTwoEmbed`, `circleContinuum`, `segmentContinuum` |
| Kuratowski hyperspaces $P(X, Y)$, $H_p(X, Y)$, convergence `\eqref{partial}` (lines 81–86) | `PaperLib/Topology/Hyperspace/PartialMap.lean` | `CompactPartialMap`, `CompactPartialHomeo`, `tendsto_iff_tendsto_dom_and_apply`, `isClosedEmbedding_ofHomeomorph`, `isClosedEmbedding_ofGlobalHomeomorph` |
| Subspace $Aut_p(I^n)$, Lemma ``, line-88 embeddings & counterexample, Lemma ``, `\eqref{F}` (lines 88–115) | `Papers/arxiv_2103_01202/PartialAut.lean` | `PartialAut`, `isClosed_partialAutSet`, `compactsHomeoEmbed`, `autoHomeoEmbed`, `tendsto_homeomorph_iff_tendstoUniformly`, `refl_disconnectedTwoPointCompact_notMem_partialAutSet`, `homogeneousCompactum_eval_exists_isCompact_eq`, `homPointPairs_eq_lifting` |
| Lemmas ``, ``, ``, and $\boldsymbol{\Sigma}^1_1$ upper bound (lines 117–145) | `Papers/arxiv_2103_01202/AnalyticComplexity.lean` | `isClosed_compactsSubsetAutoHomeoSet`, `isClosed_liftingTripleSet`, `isProjectiveSigma_one_homPointPairs`, `isProjectiveSigma_one_homogeneousContinua`, `isProjectiveSigma_one_homogeneousContinuaInHyperspace` |
| Sawtooth embedding $f : I^\omega \to C(I^2)$ and lifts $f_n : I^\omega \to C(I^n)$ (lines 145–149) | `Papers/arxiv_2103_01202/SawtoothEmbedding.lean` | `cZeroSet`, `cZeroCube`, `sawtooth`, `isClosedEmbedding_sawtooth`, `circleHomeomorphSawtooth`, `sawtooth_mem_homogeneousContinua_iff`, `sawtoothN`, `exists_closedEmbedding_cZeroCube_homogeneousContinua` |
| Lavrentiev $G_{\delta\sigma}$ invariance (line 149) | `PaperLib/Topology/Baire/GDeltaSigma.lean` | `exists_isGδ_iUnion_of_homeomorph`, `not_exists_isGδ_iUnion_of_closed_homeomorph_copy` |
| Closed copy $c_0 \hookrightarrow \mathcal{H}(I^n)$, non-$G_{\delta\sigma}$, Main Theorem (lines 141–151) | `Papers/arxiv_2103_01202/MainTheorem.lean` | `cZeroEmbed`, `isClosedEmbedding_cZeroEmbed`, `exists_closedEmbedding_cZeroSet_homogeneousContinua`, `isBoldfacePi0Complete_three_cZeroSet`, `not_exists_isGδ_iUnion_homogeneousContinua`, `mainTheorem_homogeneousContinua` |
| Umbrella re-export | `Papers/arxiv_2103_01202.lean` | Re-exports all five paper modules |

## Building and Auditing

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2103_01202'
lake exe module-system 'Papers.arxiv_2103_01202'
```
