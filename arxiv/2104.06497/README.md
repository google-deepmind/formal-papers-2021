# Quantifying Shrinking and Boundedly Complete Bases (`arXiv:2104.06497v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dongyang Chen, Tomasz Kania, and Yingbin Ruan, *"Quantifying shrinking and boundedly complete bases"* (`arXiv:2104.06497v1`).

## Source & Attribution

* **Title**: Quantifying shrinking and boundedly complete bases
* **Authors**: Dongyang Chen, Tomasz Kania, Yingbin Ruan
* **Copyright**: Copyright © 2021 Dongyang Chen, Tomasz Kania, Yingbin Ruan (retained under the Creative Commons Attribution 4.0 International license)
* **Source**: <https://arxiv.org/abs/2104.06497> (formalized version: `arXiv:2104.06497v1`, submitted 2021-04-13)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 of the license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2104.06497.lean` and `Papers/arxiv-2104.06497/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2104.06497v1` by translating its mathematical definitions, examples, lemmas, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

This formalization covers all compiled definitions, lemmas, equations, concrete sequence-space examples, qualitative James characterizations, and quantitative theorems across Sections 1–5 of `arXiv:2104.06497v1` inside `namespace Papers.arxiv_2104_06497` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` pillars and no open-conjecture or conditional hypotheses:

* **Carriers**: Real Banach spaces (`[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`), classical and unconditional Schauder bases (`SchauderBasis ℝ X`, `UnconditionalSchauderBasis ℕ ℝ X`), continuous duals and biduals (`StrongDual ℝ X`, `StrongDual ℝ (StrongDual ℝ X)`), and the concrete sequence spaces $\ell_1 = \ell^1(\mathbb{N}, \mathbb{R})$, $c_0 = C_0(\mathbb{N}, \mathbb{R})$, $c = \mathrm{SequenceSpace.ConvergentSeq}\,\mathbb{R}$, $\ell_\infty = \ell^\infty(\mathbb{N}, \mathbb{R})$, and the order-one quasi-reflexive James space $\mathcal{J} = \mathrm{SequenceSpace.JamesSpace}\,\mathbb{R}\,2$.
* **Supporting weak-noncompactness, non-separability, and basis-constant theory**: The Banach–Alaoglu and Eberlein–Šmulian weak noncompactness moduli $\mathrm{wk}_X(A)$ (`NormedSpace.weakNoncompactness`) and $\mathrm{wck}_X(A)$ (`NormedSpace.weakClusterNoncompactness`), the Angosto–Cascales comparison $\mathrm{wck}_X(A) \le \mathrm{wk}_X(A) \le 2\,\mathrm{wck}_X(A)$, Granero's subspace inequalities, the Granero–Hernández–Pfitzner unit-ball dichotomy $\mathrm{wck}_X(B_X) = \mathrm{wk}_X(B_X) = 1$ for non-reflexive Banach spaces (and dual symmetry $\mathrm{wck}_{X^*}(B_{X^*}) = \mathrm{wck}_X(B_X)$), the non-separability modulus $\mathrm{sep}(A)$ (`Metric.nonseparability`) with its $\{0, 1\}$ unit-ball dichotomy, and the unconditional constant `UnconditionalSchauderBasis.unconditionalConstant` ($K_u$) are imported from `PaperLib.Analysis.Noncompactness.{Weak,Separability}` and `PaperLib.Analysis.BallCovering.BasisConstants`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2104.06497v1`) | Lean Module (`Papers.arxiv_2104_06497.*`) | Key Results Formalized |
| :--- | :--- | :--- |
| §1 Introduction (Theorems A, B, C, D) | `MainTheorems` | Quantitative versions of James's shrinking, bounded-completeness, reflexivity, and unconditional-basis theorems (`main_theorem_A`, `main_theorem_A_unconditional`, `main_theorem_B`, `main_theorem_B_unconditional`, `main_theorem_C_of_isBoundedlyComplete`, `main_theorem_C_of_isShrinking`, `main_theorem_D_of_no_lp_one`, `main_theorem_D_of_no_c0`, `main_theorem_D_bidual_nonseparability`). |
| §2.1 Basics on Schauder bases (Eqs. (2.1)–(2.2)) | `BasisGeometry` | Basis constant $K$ (`basisConstant`), unconditional constant $K_u$ (`UnconditionalSchauderBasis.unconditionalConstant`, `unconditionalConstant_eq_sSup_sign`) with $K \le K_u$ (`basisConstant_le_unconditionalConstant`), canonical evaluation $j : X \to V^*$ (`evalDualSpan`, `evalDualCoordSpanEquiv`) with $K^{-1}\|x\| \le \|jx\| \le \|x\|$, and tail-norm distance identity $\|x^*\|_n = \mathrm{d}(x^*, [x_i^* : i < n])$ (`tailDualNorm_eq_infDist`). |
| §2.2 The James space $\mathcal{J}$ | `C0SummingBasis`, `SummingBases` | Summing Schauder bases on $c_0$ (`c0SummingBasis`) and on $\mathcal{J}$ (`JamesSpace.summingBasis`), bounded completeness of the summing basis of $\mathcal{J}$ (`JamesSpace.isBoundedlyComplete_summingBasis`), and block norm bounds in $c_0$ and $\mathcal{J}$. |
| §2.3 James's theorems (Theorems 2.1–2.4) | `MainTheorems` | Qualitative characterizations of shrinking bases (`james_isShrinking_tfae`, `james_isShrinking_unconditional_tfae`), boundedly complete bases (`isBoundedlyComplete_iff_dualBasis_isShrinking`, `james_isBoundedlyComplete_unconditional_tfae`), reflexivity (`surjective_inclusionInDoubleDual_iff_isBoundedlyComplete_and_isShrinking`), and unconditional reflexivity (`james_karlin_reflexive_tfae`). |
| §2.4–§2.5 Weak non-compactness, non-separability, and isomorphism moduli (Eqs. (2.3)–(2.5), Lemmas 2.5–2.6) | `EmbeddingModuli`, `GraneroOptimality`, `LpOneDistortion` | $\mathrm{wk}_X$, $\mathrm{wck}_X$, $\mathrm{sep}$, Granero factor-$2$ optimality on the summing basis of $c_0 \hookrightarrow \ell_\infty$ (`granero_subspace_factor_two_optimality`: `1` vs `1/2`), Lemma 2.5 (`nonseparability_closedBall_zero_one_eq_zero_or_one`, `nonseparability_closedBall_le_strongDual`), embedding moduli $\alpha_Y(X)$ (`isoEmbedMeasure`) and $\beta_Y(X)$ (`complEmbedMeasure`), Lemma 2.6 (including $\alpha_{c_0}(X) = \beta_{c_0}(X)$ for separable $X$ via `isoEmbedMeasure_zeroAtInfty_eq_complEmbedMeasure`), and James's $\ell_1$ distortion dichotomy (`isoEmbedMeasure_lp_one_eq_zero_or_one`: $\alpha_{\ell_1}(X) \in \{0, 1\}$). |
| §3 Quantification of shrinking bases (Def. 3.1, Ex. 3.2, Thms. 3.3–3.5) | `ShrinkingCore`, `Shrinking` | Shrinking modulus $\mathrm{sh}_X$ (`shrinkingModulus`), evaluations $\mathrm{sh} = 1$ on $\ell_1$ (`shrinkingModulus_lp_one_basis`), $c_0$ (`shrinkingModulus_c0_summingBasis`), and $\mathcal{J}$ (`shrinkingModulus_james_summingBasis`), $\mathrm{sh} \le \widehat{\mathrm{d}}(B_{X^*}, V) \le (K + 1)\mathrm{sh}$ (`shrinkingModulus_directedHausdorffDist_bounds`), $\alpha_{\ell_1}(X) \le \mathrm{sep}(B_{X^*}) \le \widehat{\mathrm{d}}(B_{X^*}, V)$ (`isoEmbedMeasure_lp_one_nonseparability_bounds`), and $\mathrm{sh} \le K_u \alpha_{\ell_1}(X)$ for unconditional bases (`shrinkingModulus_le_unconditionalConstant_mul_isoEmbedMeasure_lp_one`). |
| §4 Quantifications of bounded completeness (Defs. 4.1 & 4.3, Ex. 4.2, Thms. 4.4–4.7) | `CauchyModulus`, `BoundedCompleteness`, `BoundedCompletenessUnconditional`, `PrimalDualModuli` | Cauchy modulus $\mathrm{ca}$ (`cauchyModulus`), $\mathrm{bc}_1, \mathrm{bc}_2, \mathrm{bc}_3$ (`bcModulus1`, `bcModulus2`, `bcModulus3`), exact evaluations on $c_0$ (`1`), summing basis of $c_0$ (`1`), `ConvergentSeq ℝ` (`2`), and $\mathcal{J}$ (`1`), $\mathrm{bc}_1 \le \mathrm{bc}_2 \le \mathrm{bc}_3 \le K\,\mathrm{bc}_1$ (`bcModulus_chain_bounds`), primal–dual bounds between $\mathrm{sh}$ and $\mathrm{bc}_2$ (`dualBasis_shrinkingModulus_bcModulus2_bounds`, `dualBasis_bcModulus2_shrinkingModulus_bounds`), and $K_u^{-1}\alpha_{c_0}(X) \le \mathrm{bc}_1 \le K_u^3 \alpha_{c_0}(X)$ for unconditional bases (`isoEmbedMeasure_c0_bcModulus1_bounds`). |
| §5 Quantifications of reflexivity (Thms. 5.1–5.4) | `Reflexivity`, `MainTheorems` | $\mathrm{bc}_3 \le 2 K^2 \mathrm{wk}_X(B_X)$ (`bcModulus3_le_two_mul_basisConstant_sq_mul_weakNoncompactness`), $\mathrm{sh} \le 4 K^3 \mathrm{wk}_X(B_X)$ (`shrinkingModulus_le_four_mul_basisConstant_pow_three_mul_weakNoncompactness`), conditional lower bounds on $\widehat{\mathrm{d}}(B_{X^*}, V)$ and $\mathrm{bc}_2$ via $\mathrm{wck}_X(B_X)$, unconditional quantitative reflexivity bounds without $\ell_1$ or $c_0$ copies, bidual non-separability sandwich (`nonseparability_bidual_bounds`), and active non-reflexive intended-domain witnesses on $\mathcal{J}$, $c_0$, and $\ell_1$. |

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2104_06497'
```
