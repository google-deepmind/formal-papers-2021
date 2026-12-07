# Householder Dice (`arXiv:2101.07464`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yue M. Lu, *"Householder Dice: A Matrix-Free Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles"* (`arXiv:2101.07464`, IEEE Transactions on Information Theory).

## Formalization Notes

### 1. Real Householder Sign Function (``)

- **Compiled source**: `householder_dice.tex`, Section 3.1, lines 268–276 (``, ``), `arXiv:2101.07464`.
- **Note**: Equation `` defines
  $$\boldsymbol{H}(\boldsymbol{v}) \overset{\text{def}}{=} -\mathrm{sign}(v_1)\left(\boldsymbol{I} - 2\frac{\boldsymbol{u}\boldsymbol{u}^\mathsf{T}}{\boldsymbol{u}^\mathsf{T}\boldsymbol{u}}\right), \qquad \boldsymbol{u} = \boldsymbol{v} + \mathrm{sign}(v_1)\|\boldsymbol{v}\|\boldsymbol{e}_1,$$
  with the prose specification at line 271: `"\sign(v_1) = 1 if v_1 \ge 0 and 0 otherwise"`. Under $\mathrm{sign}(v_1) = 0$ for $v_1 < 0$, the leading scalar factor $-\mathrm{sign}(v_1)$ collapses $\boldsymbol{H}(\boldsymbol{v})$ to the zero matrix whenever $v_1 < 0$, contradicting orthogonality ($\boldsymbol{H}(\boldsymbol{v}) \in \mathbb{O}(n)$) and the reflector identities $\boldsymbol{H}(\boldsymbol{v})\boldsymbol{v} = \|\boldsymbol{v}\|\boldsymbol{e}_1$ and $\boldsymbol{H}(\boldsymbol{v})\boldsymbol{e}_1 = \boldsymbol{v}/\|\boldsymbol{v}\|$ (``).
- **Counterexample (`Papers/arxiv_2101_07464/Householder.lean`)**: `Papers.arxiv_2101_07464.paperRealHouseholderLiteral` transcribes the literal $0$-for-negative branch, and `Papers.arxiv_2101_07464.paperRealHouseholderLiteral_counterexample` proves that on $\boldsymbol{v} = (-1, 0)^\mathsf{T} \in \mathbb{R}^2$:
  - `paperRealHouseholderLiteral v = 0`,
  - `paperRealHouseholderLiteral v ∉ Matrix.unitaryGroup (Fin 2) ℝ`, and
  - `paperRealHouseholderLiteral v *ᵥ v ≠ vecL2Norm v • Pi.single (0 : Fin 2) (1 : ℝ)`.
- **Resolution**: Standard numerical linear algebra (Trefethen and Bau, *Numerical Linear Algebra*, Lecture 10, cited at line 271) as well as the paper's own statement that `` reduces to `` on real vectors (`householder_dice.tex:691`) uses $\mathrm{sign}(v_1) = 1$ for $v_1 \ge 0$ and $-1$ for $v_1 < 0$. The formalization implements this standard sign function as `Papers.arxiv_2101_07464.paperSign` and proves that `Papers.arxiv_2101_07464.paperRealHouseholder` agrees identically with `ProbabilityTheory.householderUnit` (`paperRealHouseholder_eq_householderUnit`) and matches the complex reflector specialization (`paperComplexHouseholder_real_eq`).

## Source & Attribution

- **Title**: *Householder Dice: A Matrix-Free Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles*
- **Author(s)**: Yue M. Lu
- **Copyright**: Copyright © 2021 Yue M. Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07464 (`arXiv:2101.07464v2`); DOI: https://doi.org/10.1109/tit.2021.3114351; IEEE Transactions on Information Theory (Rank #113)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, and distributional equivalence theorems in `Papers/arxiv_2101_07464/` and their supporting library modules in `PaperLib.Probability.HaarFactorization` are formalized and machine-checked **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

### Coverage & Formalization Boundaries

- **Formalized**: General iterative dynamics (``), real and complex Householder reflectors (``, ``), Ginibre and Haar invariances (``, ``), Algorithm 1 and Theorem 1 (``, ``) over $\mathbb{R}$ and $\mathbb{C}$, Lemma 1, Algorithm 2, and Theorem 2 (``, ``, ``) over $\mathbb{R}$ and $\mathbb{C}$, `GOE(n)`, `GUE(n)`, and bi-invariant $Q = U \Sigma V$ (``) reductions in Section 3.4, end-to-end Section 2 equivalences for ISTA on Lasso (``, ``) and spectral estimation (``, ``), and non-vacuous joint witness instantiations.
- **Computational benchmarks and asymptotic remarks**: The empirical Julia simulations and runtime/MSE curves in Figures 1–2 (``, ``, ``), external asymptotic predictions cited in Section 2, and the prose $\mathcal{O}(nT)$ / $\mathcal{O}(nT^2)$ complexity counts are outside formal theorem scope (whereas the underlying Lasso/ISTA and spectral estimation models and their exact finite-dimensional distributional equivalences are fully proved).
- **Typographical clarifications**:
  - Near `` (`householder_dice.tex:271`), the source prints $\mathrm{sign}(v_1) = 0$ for $v_1 < 0$; see `## Formalization Notes` for a compiling counterexample and the amended sign function (`1` for $v_1 \ge 0$, `-1` for $v_1 < 0$). At $v = 0$, the formalization sets the reflector to $I$ in accordance with `householder_dice.tex:286`.
  - Algorithm 2 (``, `householder_dice.tex:532`) prints $L_0 = I_m$ as a carry-over from Algorithm 1; the accompanying prose (`householder_dice.tex:551`) specifies $L_0 = R_0 = I_n$, which the square-matrix formalization uses directly.

## Module Map

### Supporting Library Modules (`PaperLib`)

* `PaperLib.Probability.HaarFactorization.Basic`: single-coordinate and suffix projections (`singleZeroProj`, `suffixProj`), row/column replacements (`rowReplace`, `colReplace`), block-tail unitary embeddings (`blockTailMatrix`, `blockTailUnitary`), generalized Householder reflectors (`genHouseholder`, `genHouseholderUnitary`), and stabilizer factorization.
* `PaperLib.Probability.HaarFactorization.GaussianReplacement`: zero non-degeneracy, conjugation invariance, and conditional row/column Gaussian replacement laws.
* `PaperLib.Probability.HaarFactorization.HaarMeasure`: bundled unitary Householder reflectors (`householderUnitUnitary`), measurable stabilizer blocks (`stabilizerBlock`), single-step and stage-$k$ conditional Stewart–Mezzadri Haar factorizations over $\mathbb{R}$ and $\mathbb{C}$.

### Paper Formalization (`Papers/arxiv_2101_07464/`)

All declarations in `Papers/arxiv_2101_07464/` reside inside `namespace Papers.arxiv_2101_07464`, imported together by [Papers/arxiv_2101_07464.lean](Papers/arxiv_2101_07464/).

| Module | Summary |
|:--- |:--- |
| [Householder.lean](Papers/arxiv_2101_07464/Householder.lean) | Vector slicing (`sliceVec`), real/complex reflectors (`paperRealHouseholder`, `paperComplexHouseholder`), sign-typo counterexample (`paperRealHouseholderLiteral_counterexample`), prefix products, suffix-zero invariance, and Ginibre/Haar invariance bridges. |
| [Dynamics.lean](Papers/arxiv_2101_07464/Dynamics.lean) | Access modes, dependent trajectory iteration (`oracleIterate`, `directTrajectory`), square cast-free specialization (`squareDirectTrajectory`), and algebraic Section 2 embeddings for Lasso/ISTA (`lassoObj`, `istaStep`, `ista_eq_directTrajectory`) and spectral estimation (`subsampledOrtho`, `subsampledMatrix`, `spectralMat_mulVec_eq`). |
| [HaarDiceStep.lean](Papers/arxiv_2101_07464/HaarDiceStep.lean) | Algorithm 2 state recursion (`haarHDState`, `hdHaarTrajectory`), measurability, and invariant representation (`haarRep`, `haarRep_step`). |
| [HaarDice.lean](Papers/arxiv_2101_07464/HaarDice.lean) | Lemma 1 (`lemma_haar_factorization`, `_real`, `_complex`, `_indep`), pointwise/pathwise coupling (`haarRepMatrix_mulVec_eq`, `squareDirectTrajectory_haarRep_eq`), and Theorem 2 (`thm_haar`, `thm_haar_real`, `thm_haar_complex`, `thm_haar_general`). |
| [GaussianDiceStep.lean](Papers/arxiv_2101_07464/GaussianDiceStep.lean) | Access counters (`rCount`, `lCount`), Gaussian step laws, Algorithm 1 state (`gaussHDState`, `hdGaussianTrajectory`), measurability, and invariant matrix representation (`gaussRep`, `gaussRep_step`, low-step factorizations). |
| [GaussianDice.lean](Papers/arxiv_2101_07464/GaussianDice.lean) | Action formulas, pathwise coupling (`directTrajectory_gaussRep_eq`), inductive distributional invariance (`map_gaussRep_eq`), and Theorem 1 (`thm_gaussian`, `thm_gaussian_real`, `thm_gaussian_complex`). |
| [EnsemblesStep.lean](Papers/arxiv_2101_07464/EnsemblesStep.lean) | Orthogonal invariance (`measurePreserving_pi_gaussianReal_of_normSq`), direct `GOE(n)` and `GUE(n)` measures (`goeMeasure`, `gueMeasure`), bridges to `TauCeti.Probability.gaussianEnsemble`, and Ginibre symmetrization/Hermitianization laws. |
| [EnsemblesSymmStep.lean](Papers/arxiv_2101_07464/EnsemblesSymmStep.lean) | Two-step alternating schedule (`goeStepMode`), macro-step state (`symmGaussHDState`), and algebraic representation (`symmGaussRep`, `symmGaussRep_step`). |
| [EnsemblesSymm.lean](Papers/arxiv_2101_07464/EnsemblesSymm.lean) | Measurability, pathwise coupling (`directTrajectory_symmGaussRep_eq`), and two-step symmetric/Hermitian Householder Dice equivalences (`thm_symmGauss_sq`, `thm_symmGauss`). |
| [EnsemblesBiHaarStep.lean](Papers/arxiv_2101_07464/EnsemblesBiHaarStep.lean) | Rectangular diagonal matrices (`rectDiagMatrix`), coupled two-matrix state (`biHaarHDState`, `hdBiHaarTrajectory`), and pathwise coupling (`directTrajectory_biHaarRep_eq`). |
| [EnsemblesBiHaar.lean](Papers/arxiv_2101_07464/EnsemblesBiHaar.lean) | Measurability, inductive Haar invariance (`map_biHaarRep_eq`), and general `Q = U * S * V` theorem (`thm_biHaar`). |
| [EnsemblesApps.lean](Papers/arxiv_2101_07464/EnsemblesApps.lean) | End-to-end distributional trajectory equivalences for ISTA (`ista_hdGaussian_equiv`) and subsampled Haar spectral estimation (`spectral_hdHaar_equiv`, `spectral_hdHaar_one_step_equiv`). |
| [Ensembles.lean](Papers/arxiv_2101_07464/Ensembles.lean) | Top-level `GOE(n)` / `GUE(n)` theorems (`thm_goe_hdGaussian`, `thm_gue_hdGaussian`), real/complex/random-$\Sigma$ bi-invariant specializations (`thm_biHaar_real`, `thm_biHaar_complex`, `thm_uSigmaV_hd_real`), and 7 non-vacuous joint witness theorems. |

## Statement Correspondence

| Source label (`householder_dice.tex`) | Lean declaration(s) |
|:--- |:--- |
| `` (L120) | `oracleIterate`, `directTrajectory`, `squareDirectTrajectory` |
| ``, `` (L163–171) | `lassoObj`, `istaStep`, `ista_eq_directTrajectory`, `ista_hdGaussian_equiv` |
| ``, `` (L207–217) | `subsampledOrtho`, `subsampledMatrix`, `spectralMat_mulVec_eq`, `spectral_hdHaar_equiv`, `spectral_hdHaar_one_step_equiv` |
| `` (L238) | `sliceVec`, `sliceVec_eq_vecTail` |
| `` (L250) | `ginibre_inv_real_det`, `ginibre_inv_real`, `ginibre_inv_complex_det`, `ginibre_inv_complex` |
| `` (L256) | `eq_haarProb_iff_isMulLeftInvariant`, `haarProb_map_mul_right` |
| ``, `` (L268–276) | `paperRealHouseholder`, `paperRealHouseholder_eq_householderUnit`, `paperRealHouseholderLiteral_counterexample` |
| ``, `` (L280–289) | `genHouseholder`, `suffixProj_succ_mulVec_genHouseholder` |
| ``–`` (L329–365) | `gaussRep_one_direct`, `gaussRep_two_direct_direct`, `gaussRep_three_direct_direct_adjoint` |
| ``, `` (L371–426) | `gaussHDState`, `hdGaussianTrajectory`, `gaussRep`, `gaussRep_step`, `directTrajectory_gaussRep_eq` |
| `` (L419) | `thm_gaussian`, `thm_gaussian_real`, `thm_gaussian_complex` |
| `` (L468–475) | `lemma_haar_factorization`, `lemma_haar_factorization_real`, `lemma_haar_factorization_complex`, `lemma_haar_factorization_indep` |
| ``–``, ``, `` (L495–573) | `haarHDState`, `hdHaarTrajectory`, `haarRep`, `haarRep_step`, `haarRep_one_direct`, `haarRep_two_direct_sub`, `haarRep_two_direct`, `squareDirectTrajectory_haarRep_eq` |
| `` (L558) | `thm_haar`, `thm_haar_real`, `thm_haar_complex`, `thm_haar_general`, `thm_haar_real_general`, `thm_haar_complex_general` |
| `` (`GOE`, `GUE`, ``) (L666–691) | `goeMeasure`, `stdRealMatrixMeasure_symm_eq_goeMeasure`, `thm_goe_hdGaussian`, `gueMeasure`, `stdComplexMatrixMeasure_herm_eq_gueMeasure`, `thm_gue_hdGaussian`, `paperComplexHouseholder`, `paperComplexHouseholder_real_eq` |
| `` (L680–683) | `rectDiagMatrix`, `hdBiHaarTrajectory`, `thm_biHaar`, `thm_biHaar_real`, `thm_biHaar_complex`, `thm_uSigmaV_hd_real` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_07464'
lake exe axioms --module 'Papers.arxiv_2101_07464'
```
