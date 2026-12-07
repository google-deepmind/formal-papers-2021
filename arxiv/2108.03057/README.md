# Quantitative Hagler–Stegall Theorem (`arXiv:2108.03057`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces*
- **Author(s)**: Dongyang Chen, Tomasz Kania, Yingbin Ruan
- **Copyright**: Copyright © 2022 Dongyang Chen, Tomasz Kania, Yingbin Ruan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03057 (`arXiv:2108.03057v2`); DOI: https://doi.org/10.1007/s00013-022-01778-2; *Archiv der Mathematik* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`) of Dongyang Chen, Tomasz Kania, and Yingbin Ruan, *$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces* (`arXiv:2108.03057`, compiled source `main.tex`). All declarations live in `namespace Papers.arxiv_2108_03057`.

The formalization works over real scalars (`ℝ`) following Section 2 of the paper (`main.tex:203`) and establishes **Theorem A** (`Thm:B`) and **Corollary 1.1**:
- $\alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X) = \beta_{C([0,1])^*}(X^*) = \beta_{L_1([0,1])}(X^*)$ for every real Banach space $X$, and $\theta_{C(\Delta)}(X) = \beta_{L_1([0,1])}(X^*)$ whenever $X$ is a separable real normed space (in particular, a separable Banach space) (`theoremA_quantified_haglerStegall`, `theoremA_quantified_haglerStegall_separable`).
- Equivalence of almost isometric containment of $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$ in $X$, $(1+\varepsilon)$-complemented $(1+\varepsilon)$-isomorphic copies of $L_1([0,1])$ in $X^*$, $(1+\varepsilon)$-complemented $(1+\varepsilon)$-isomorphic copies of $C([0,1])^*$ in $X^*$, and (for separable $X$) $(1+\varepsilon)$-quotient maps $T : X \to C(\Delta)$ with $(1+\varepsilon)$-complemented dual range (`corollaryA_almost_isometric_haglerStegall`, `corollaryA_almost_isometric_haglerStegall_separable`).
- Joint non-vacuity instantiation on $X = C(\Delta)$ (`nonvacuity_corollaryA_CCantor`).

## Module Map

- `Papers/arxiv_2108_03057/QuantitativeInvariants.lean`: Canonical Banach space carriers (`Ell1EllInftySum`, `DyadicEll1EllInftySum`, `L1UnitInterval`), quantitative containment and quotient invariants (`alpha`, `beta`, `theta`, `coNorm`, `IsLambdaQuotientMap`), Equation (1.1) (`beta_dual_le_theta`, `theta_le_beta`), and $(1+\varepsilon)$-characterizations at value `1` (`alpha_eq_one_iff`, `beta_eq_one_iff`, `theta_eq_one_iff`).
- `Papers/arxiv_2108_03057/CantorPartition.lean`: Dyadic tree index (`TreeIndex`), Cantor set clopen cylinder partitions (`cantorClopen`, `cantorIndicator`, `cantorApproxOp`), and general dyadic clopen partitions `DyadicClopenPartition K` inducing `partitionSubspaceIso : C(cantorSet, ℝ) →ₗᵢ[ℝ] C(K, ℝ)` and (in the metric small-diameter case) `DyadicClopenPartition.homeomorphCantor` and `DyadicClopenPartition.continuousMapEquivCantor`.
- `Papers/arxiv_2108_03057/ComplementedL1.lean`: Lebesgue-measure embedding $L_1([0,1]) \hookrightarrow C([0,1])^*$ with $1$-complement via the Riesz–Markov–Kakutani representation (`beta_L1_le_beta_CUnitInterval_dual`), mutual $1$-complementedness of $C([0,1])^*$ and $C(\Delta)^*$ (`beta_CUnitInterval_dual_le_beta_CCantor_dual`, `beta_CCantor_dual_le_beta_CUnitInterval_dual`, `beta_CUnitInterval_dual_eq_beta_CCantor_dual`), and Step 4 (`beta_L1_le_theta_CCantor`).
- `Papers/arxiv_2108_03057/FiniteDimLifting.lean`: Isometric embedding `dyadicSumToEll1EllInftySum` ($\alpha_{(\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1}}(X) \le \alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X)$), Claim 1 (`claim1_finiteDim_lift`, finite-dimensional lifting through $T : (\bigoplus_{n=0}^\infty \ell_\infty^{2^n})_{\ell_1} \to C(\Delta)$ via Auerbach bases), and the weak*-compactness dual right-inverse `exists_dual_rightInverse_dyadicToCantor`.
- `Papers/arxiv_2108_03057/HobbyRiceBisection.lean`: Hobby–Rice equal-measure bisection (`hobbyRice_bisection`) on measurable subsets of $[0,1]$ via the Borsuk–Ulam theorem (`AntipodalSphere.borsukUlamFor`).
- `Papers/arxiv_2108_03057/HaglerStegallTree.lean`: Radon–Nikodym density representation on $L_1([0,1])$ (`exists_radonNikodym_density`), local reflexivity lifting of biorthogonal $\ell_\infty^{2^n}$-blocks (`exists_biorthogonal_linfty_block`), and the Hagler–Stegall dyadic tree construction (`haglerStegall_tree`, `haglerStegall_tree_eval_of_le`).
- `Papers/arxiv_2108_03057/DualCantorLocalEll1.lean`: Isometric embedding $L_1(\mu) \hookrightarrow C(\Delta)^*$, Riesz–Markov–Kakutani total variation decomposition, and finite-dimensional $\ell_1^m$-approximation in $C(\Delta)^*$ (`exists_finDim_ell1_approx_dualCantor`).
- `Papers/arxiv_2108_03057/LindenstraussCompactness.lean`: Claim 2 (`claim2_lindenstrauss_lift`, Lindenstrauss compactness lifting) and Step 1 (`step1_beta_CCantor_dual_le_alpha`, `step1_beta_CUnitInterval_dual_le_alpha`, `step1_beta_L1_le_alpha`).
- `Papers/arxiv_2108_03057/StepThree.lean`: Isometric embedding `ell1EllInftySumToCantor : Ell1EllInftySum →ₗᵢ[ℝ] C(cantorSet, ℝ)`, weak*-compact nested sets $W_{n,i} \subseteq B_{X^*}$ and $K_{n,i} = W_{n,i} \cap K$, Claim 2a (`claim2a_ell1_linfty_bounds`), and Step 3 (`step3_alpha_ell1_le_beta_L1`).
- `Papers/arxiv_2108_03057/SeparableTree.lean`: Weak*-compatible metric `wstarDist` on $B_{X^*}$ induced by a dense sequence in $B_X$, and the separable Hagler–Stegall dyadic tree (`haglerStegall_tree_separable`) with weak*-Cauchy control along branches.
- `Papers/arxiv_2108_03057/SeparableQuotient.lean`: Shrinking-diameter weak*-compact Cantor set $K \simeqₜ \Delta$, finite-dimensional lifting through $T : X \to C(K)$, dual right inverse $S : X^* \to C(K)^*$, and Step 5 (`step5_theta_CCantor_le_beta_L1`).
- `Papers/arxiv_2108_03057/MainTheorem.lean`: Theorem A (`theoremA_quantified_haglerStegall`, `theoremA_quantified_haglerStegall_separable`), Corollary 1.1 (`corollaryA_almost_isometric_haglerStegall`, `corollaryA_almost_isometric_haglerStegall_separable`), and non-vacuity checks (`nonvacuity_corollaryA_CCantor`).

## Formalization Notes

Source: Dongyang Chen, Tomasz Kania, Yingbin Ruan, *$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces*, `arXiv:2108.03057`, DOI `10.1007/s00013-022-01778-2` (`main.tex`).

- **Nested-partition biorthogonality (`HaglerStegallTree.lean`, `[HS, Lemma 3]`)**: In `main.tex:350`, the quoted biorthogonality condition from `[HS, Lemma 3]` is written as $\langle A f_{n,i}, x_{m,j}\rangle = 1$ if $(n,i) \ge (m,j)$ and $0$ otherwise. Because $f_{n,i} = \frac{1}{2}(f_{n+1,2i} + f_{n+1,2i+1})$ in the nested dyadic partition, when $(m,j) > (n,i)$ (so $m > n$), the pairing equals $2^{-(m-n)}$ rather than $0$. The formalization `haglerStegall_tree` records the exact formula ($1$ for $(n,i) \ge (m,j)$, $2^{-(m-n)}$ for $(m,j) > (n,i)$, and $0$ when incomparable), and `haglerStegall_tree_eval_of_le` provides the exact $1/0$ evaluation for $m \le n$ used in Steps 3 and 5.
