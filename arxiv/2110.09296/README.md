# Spark Deficient Gabor Frames for Inverse Problems (`arXiv:2110.09296`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Spark Deficient Gabor Frames for Inverse Problems* by Vasiliki Kouni and Holger Rauhut (`Online-ICCHA2021`, `arXiv:2110.09296`).

## Formalization Notes

See [Formalization Notes](#formalization-notes) for compiled-source statement discrepancies, Lean counterexamples, and amended statements.

All references below target compiled LaTeX strictly before `\end{document}` in `bare_conf_ICCHA.tex` (`arXiv:2110.09296`, publication date `2021-10-13`, `Online-ICCHA2021`). Commented-out figure and table drafts in `bare_conf_ICCHA.tex` are excluded.

---

### 1. Strict inequality `ab < L` vs. `ab ≤ L` (Section 2, line 515)

- **Source location**: `bare_conf_ICCHA.tex:515` (`arXiv:2110.09296`).
- **Source statement**: *"The number of elements in $(g,a,b)$ according to \eqref{gaborsystem} is $P = MN = L^2/ab$ and since $(g,a,b)$ is a frame, we have $ab < L$."*
- **Note**: Definition 2.1 (`bare_conf_ICCHA.tex:507-514`) only requires `0 < L`, `a ∣ L`, `b ∣ L`, and that the `P = (L / a) * (L / b) = L^2 / (a * b)` Gabor atoms span `ℂ^L`. Spanning an `L`-dimensional space requires `L ≤ P`, which is equivalent to `a * b ≤ L`. Strict inequality `a * b < L` holds if and only if the frame is strictly overcomplete (`L < P`), whereas critically sampled Gabor bases satisfy `a * b = L`.
- **Lean counterexample**: `Papers.arxiv_2110_09296.exists_isDiscreteGaborFrame_mul_eq_dim` (`Papers/arxiv_2110_09296/GaborFrame.lean`) constructs the window `g = EuclideanSpace.single 0 1` in `ℂ^3` with lattice parameters `(a, b) = (1, 3)`. Every condition of Definition 2.1 (`0 < 3`, `1 ∣ 3`, `3 ∣ 3`, and spanning `ℂ^3`) is satisfied, yet `1 * 3 = 3` (so `¬ (1 * 3 < 3)`).
- **Amended statements**:
  - `Papers.arxiv_2110_09296.mul_le_of_isDiscreteGaborFrame`: every discrete Gabor frame `(g, a, b)` on `ℂ^L` satisfies `a * b ≤ L`.
  - `Papers.arxiv_2110_09296.mul_lt_iff_card_gt_of_isDiscreteGaborFrame`: for any discrete Gabor frame `(g, a, b)` on `ℂ^L`, `a * b < L ↔ L < P`.

---

### 2. Unstated lattice `(a, b) = (1, 1)` and superfluous `Squarefree L` in Theorem 2.5 (``, Section 2, lines 537–540)

- **Source location**: `bare_conf_ICCHA.tex:537-540` (`arXiv:2110.09296`).
- **Source statement**: *"Let $L\in\mathbb{Z}$ such that $2\nmid L$, $3\mathrel{|} L$ and $L$ is square-free. Then, any eigenvector of the Zauner unitary matrix $U_{\mathcal{Z}}$ generates a spark deficient Gabor frame for $\mathbb{C}^L$."* (Line 540 continues: *"Since all the eigenvectors of $U_{\mathcal{Z}}$ generate SDGFs, we may choose an arbitrary one..."*)
- **Discrepancies**:
  1. **Missing lattice specification `(a, b) = (1, 1)`**: Definition 2.1 defines discrete Gabor frames `(g, a, b)` for arbitrary divisors `a ∣ L`, `b ∣ L`, and Section 3 applies star windows to non-unit lattices `(a, b) ≠ (1, 1)` in Table I. However, the universal claim that *every* eigenvector of `U_Z` generates a spark-deficient Gabor frame holds for the unit lattice `(a, b) = (1, 1)` (the full Weyl–Heisenberg orbit of `L^2` shifts), not for general admissible lattices `(a, b)` — even when `Odd L`, `3 ∣ L`, `Squarefree L`, `a ∣ L`, `b ∣ L`, and `a * b < L` all hold. (Also note that line 527 tacitly assumes `0 < L` so `\sqrt{L}` and `ℂ^L` are well-defined.)
  2. **Superfluous square-freeness hypothesis**: On the `(1, 1)` lattice, the orbit-basis-trace proof does not use `Squarefree L`; the theorem remains valid for all odd `L` divisible by `3`.
- **Lean counterexamples**:
  - `Papers.arxiv_2110_09296.exists_isStarWindow_not_isDiscreteGaborFrame_fifteen_five_one` (`Papers/arxiv_2110_09296/SparkDeficient.lean`): for `(L, a, b) = (15, 5, 1)` — where `Odd 15`, `3 ∣ 15`, `Squarefree 15`, `5 ∣ 15`, `1 ∣ 15`, and `5 * 1 < 15` all hold — there exists a star window `g ∈ ℂ^15` (eigenvector of `zaunerUnitary 15 (-1) 0`) with `¬ IsDiscreteGaborFrame g 5 1`.
  - `Papers.arxiv_2110_09296.exists_isStarWindow_not_isDiscreteGaborFrame_fiftyseven_one_nineteen` (`Papers/arxiv_2110_09296/SparkDeficient.lean`): on Table I's own parameters `(L, a, b) = (57, 1, 19)` (`Odd 57`, `3 ∣ 57`, `Squarefree 57`, `1 ∣ 57`, `19 ∣ 57`, `1 * 19 < 57`), there exists a star window `g ∈ ℂ^57` with `¬ IsDiscreteGaborFrame g 1 19`.
  - `Papers.arxiv_2110_09296.not_isDiscreteGaborFrame_threeStarWindow_one_three` and `Papers.arxiv_2110_09296.isFullSparkFrame_threeFullSparkStarWindow_one_three` (`Papers/arxiv_2110_09296/SparkDeficient.lean`): explicit eigenvectors of `zaunerUnitary 3 (-1) 0` on `ℂ^3` with `(a, b) = (1, 3)` (`threeStarWindow = ![0, 1, -1]` and `threeFullSparkStarWindow = ![1, exp (2πi/3), exp (2πi/3)]`) that respectively fail to span `ℂ^3` and generate a full-spark (non-spark-deficient) frame.
  - `Papers.arxiv_2110_09296.exists_starWindow_sdgf_not_squarefree_nine` (`Papers/arxiv_2110_09296/SparkDeficient.lean`): non-square-free witness at `L = 9` (`¬ Squarefree 9`, `Odd 9`, `3 ∣ 9`) generating a spark-deficient `(1, 1)` Gabor frame.
- **Amended statements**:
  - `Papers.arxiv_2110_09296.zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one`: for any `Odd L` with `3 ∣ L`, modular inverse `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD L]`, phase `θ : ℝ`, and star window `g`, `(g, 1, 1)` is a spark-deficient discrete Gabor frame with `sparkNat ≤ L`.
  - `Papers.arxiv_2110_09296.exists_sparkDeficient_gaborFrame_of_isStarWindow`: under the same hypotheses, there exists a lattice `(a, b)` (namely `(1, 1)`) for which `(g, a, b)` is a spark-deficient discrete Gabor frame.

---

### 3. Parameter inconsistencies in Table I (``, Section 3, lines 773 and 779)

- **Source location**: `bare_conf_ICCHA.tex:773, 779` (`arXiv:2110.09296`).
- **Source statement**: Table I (``) lists `(L, a, b) = (51051, 21, 23)` in row 2 (`Denoising: 3752-4944-0042`) and `(L, a, b) = (45, 9, 1)` in row 5 (`CS: Bumps`). Earlier, line 513 specifies `M = L / b ∈ ℕ`, and line 540 states *"we first choose an ambient dimension $L$ that fits the assumptions of Theorem \ref{sdgf}"*.
- **Note**:
  - In row 2, `23` does not divide `51051` (`51051 = 23 * 2219 + 14`), violating the frequency-parameter divisibility condition `b ∣ L` of Definition 2.1. (Note that the figure filename in line 727 writes `..._51051_23_21_narrow.jpg`, swapping `23` and `21`, though `23` fails to divide `51051` in either position; compare row 3, `(51051, 33, 17)`, where both `33` and `17` divide `51051`.)
  - In row 5, `L = 45 = 3^2 * 5` is not square-free, failing the `Squarefree L` hypothesis stated in Theorem 2.5 (``) and invoked at line 540 (although the unit-lattice result itself remains true without square-freeness).
- **Lean verifications**:
  - `Papers.arxiv_2110_09296.tableI_row2_invalid_freq_dvd` (`Papers/arxiv_2110_09296/SparkDeficient.lean`): proves `¬ (23 ∣ 51051)`.
  - `Papers.arxiv_2110_09296.tableI_row5_not_squarefree` (`Papers/arxiv_2110_09296/SparkDeficient.lean`): proves `Odd 45 ∧ 3 ∣ 45 ∧ 9 ∣ 45 ∧ 1 ∣ 45 ∧ ¬ Squarefree 45`.
  - Valid Table I parameter triples (`(33915, 51, 19)`, `(51051, 33, 17)`, `(57, 1, 19)`) are verified in `tableI_row1_valid`, `tableI_row3_valid`, and `tableI_row4_valid`.

## Source & Attribution

- **Title**: *Spark Deficient Gabor Frames for Inverse Problems*
- **Authors**: Vasiliki Kouni and Holger Rauhut
- **Copyright**: Copyright © 2021 the authors (retained under the Creative Commons Attribution 4.0 International license; no explicit copyright notice appears in `bare_conf_ICCHA.tex`)
- **Source**: [https://arxiv.org/abs/2110.09296](https://arxiv.org/abs/2110.09296) (`arXiv:2110.09296v1`, publication date `2021-10-13`, `2021 Online International Conference on Computational Harmonic Analysis (Online-ICCHA2021)`) — note that `SOURCE_LICENSE.txt` records the unversioned identifier `arXiv:2110.09296` (`2021-10-13`) with no separate `arxiv_metadata.json` version manifest
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties of any kind, as described in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2110_09296.lean`, `Papers/arxiv_2110_09296/*.lean`, and `README.md`) is an AI-generated adaptation of the source preprint. Mathematical definitions, theorem statements, and proofs have been translated and formalized in Lean 4; Theorem 2.5 (``) is proved on the unit time-frequency lattice `(a, b) = (1, 1)` without requiring `Squarefree L`, and verified counterexamples and repairs for three source statement discrepancies are documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Compiled mathematical definitions, optimization problems, theorems, and parameter checks in `bare_conf_ICCHA.tex` are formalized across all sections:
  - Section 1 (`\eqref{regl1}`, `\eqref{regl1d}`): Exact Euclidean-space and finite-sum `l1` formulations of analysis Compressed Sensing and analysis denoising over `𝕜 ∈ {ℝ, ℂ}` (plus real-signal embeddings into complex Gabor transforms via `realToComplexEuclidean`), together with feasibility convexity/closedness/compactness, existence of minimizers for injective analysis operators (including any discrete Gabor frame for CS and any discrete Gabor system for denoising), and convexity of minimizer sets.
  - Section 2 (Definitions 2.1–2.4, `\eqref{gaborsystem}`, `\eqref{gabcoeff}`, `\eqref{sic}`, Theorem 2.5 ``, and star-DGT `\Phi_{g_*}`): Discrete Gabor frames, tight-frame Parseval identity for `(a, b) = (1, 1)`, sharp redundancy bound `a * b ≤ L`, algebraic and unitary properties of the Zauner matrix `Z` and Zauner unitary `U_Z`, Weyl–Heisenberg conjugation covariance, projective order-3 identity `U_Z ^ 3 = c • 1`, trace formula `‖tr(U_Z)‖ ^ 2 = 3` (via quadratic Gauss sums), the orbit-basis-trace proof of spark deficiency for `(g, 1, 1)` when `Odd L` and `3 ∣ L`, and combined existence of star-DGT minimizers.
  - Section 3 (``, Table I) and Section 4: Arithmetic verification of divisibility, parity, and square-freeness conditions for all six parameter rows in Table I (``, where rows 4 and 6 share `(57, 1, 19)`). The rest of Section 3 presents empirical numerical plots comparing `star`-DGT against Gaussian, Hann, Hamming, and itersine windows on synthetic signals (`TwoChirp`, `Bumps`, `Cusp`), LibriSpeech speech clips (`251-136532-0014`, `3752-4944-0042`, `5694-64038-0013`), and random Gaussian sensing matrices `A`, and Section 4 is a prose conclusion.

## Modules

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2110_09296.lean](Papers/arxiv_2110_09296/) | Umbrella module exporting all four submodules |
| [Defs.lean](Papers/arxiv_2110_09296/Defs.lean) | Cyclic shifts, discrete Gabor atoms/matrices/frames, DGT, Zauner operators, star windows, spark predicates, `realToComplexEuclidean`, and `l1` analysis problems |
| [GaborFrame.lean](Papers/arxiv_2110_09296/GaborFrame.lean) | Frame equivalences, `(1, 1)` tight-frame identity, redundancy bounds (`a * b ≤ L`), line 515 counterexample, and complex/real `l1` minimizer existence/convexity |
| [Zauner.lean](Papers/arxiv_2110_09296/Zauner.lean) | Zauner matrix `Z^3 = 1`, unitarity of `U_Z`, existence/unimodularity of eigenvectors, Weyl–Heisenberg covariance, `U_Z^3 = c • 1`, eigenspace dimension bound, and `‖tr(U_Z)‖^2 = 3` |
| [SparkDeficient.lean](Papers/arxiv_2110_09296/SparkDeficient.lean) | Orbit contradiction, main theorem (`` generalized without `Squarefree L`), star-DGT optimization, non-vacuity and sharpness witnesses, and Table I parameter checks |

## Source Correspondence

From `bare_conf_ICCHA.tex`:

| Source Item | Lean Declarations (`Papers.arxiv_2110_09296`) | Notes |
|:--- |:--- |:--- |
| Section 1, `\eqref{regl1}`, `\eqref{regl1d}` | `l1Norm`, `realToComplexEuclidean`, `csFeasibleSet`, `denoisingFeasibleSet`, `IsAnalysisCSMinimizer`, `IsAnalysisDenoisingMinimizer`, `exists_isAnalysisCSMinimizer`, `exists_isAnalysisDenoisingMinimizer`, `exists_isAnalysisCSMinimizer_gabor`, `exists_isAnalysisDenoisingMinimizer_gabor`, `exists_realSignal_cs_minimizer_gabor`, `exists_realSignal_denoising_minimizer_gabor`, `convex_setOf_isAnalysisCSMinimizer`, `convex_setOf_isAnalysisDenoisingMinimizer` | Proved over `EuclideanSpace 𝕜 (Fin L)` for `[RCLike 𝕜]` (`ℝ` and `ℂ`), arbitrary `K`, and arbitrary injective `Φ` (including real signals under complex Gabor DGT) |
| Section 2, Definition 2.1 (`\eqref{gaborsystem}`) | `shiftIdx`, `discreteGaborAtom`, `discreteGaborMatrix`, `IsDiscreteGaborFrame`, `isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp`, `isDiscreteGaborFrame_iff_isHilbertFrame`, `isTightFrame_discreteGabor_one_one`, `isDiscreteGaborFrame_one_one_of_ne_zero` | `g_{n, m}` in `EuclideanSpace ℂ (Fin L)` with `0 < L`, `a ∣ L`, `b ∣ L`, and spanning property (proved equivalent to Hilbert frame inequality) |
| Section 2, line 515 (`P = MN = L^2/(ab)`, `ab < L`) | `card_gaborIndex_eq`, `mul_le_of_isDiscreteGaborFrame`, `mul_lt_iff_card_gt_of_isDiscreteGaborFrame`, `exists_isDiscreteGaborFrame_mul_eq_dim` | Sharp bound is `a * b ≤ L`; strict `a * b < L` holds iff `L < P`; see [Formalization Notes](#formalization-notes) |
| Section 2, Definition 2.2 (`\eqref{gabcoeff}`) | `gaborAnalysisOp`, `gaborAnalysisVecOp`, `gaborAnalysisOp_apply_eq_inner`, `l1Norm_gaborAnalysisVecOp_eq` | Matrix DGT `Φ_g : ℂ^L →ₗ[ℂ] Matrix (Fin (L / b)) (Fin (L / a)) ℂ` and flattened vector operator |
| Section 2, Definition 2.3 (`\eqref{sic}`) | `zaunerMat`, `zaunerTau`, `zaunerUnitary`, `zaunerMat_det`, `zaunerMat_pow_three`, `zaunerUnitary_mem_unitaryGroup`, `exists_isStarWindow`, `zaunerUnitary_cube_eq_smul_one` | `U_Z` unitary for all `0 < L` and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD L]`; projective order `3` for odd `L` |
| Section 2, Definition 2.4 | `IsFullSparkFrame`, `IsSparkDeficientFrame`, `isFullSparkFrame_iff_isFullSpark`, `isSparkDeficientFrame_iff_sparkNat_le` | Column-spark definitions bridged to `Matrix.IsFullSpark`, `Matrix.InGeneralLinearPosition`, and `Matrix.sparkNat` |
| Section 2, Theorem 2.5 (``) & star-DGT | `IsStarWindow`, `starDGT`, `starDGTVec`, `zaunerFinPair`, `zaunerOrbitMap`, `linearDependent_zaunerOrbitFinset`, `zauner_eigenvector_generates_sparkDeficient_gaborFrame_one_one`, `exists_sparkDeficient_gaborFrame_of_isStarWindow`, `exists_starWindow_sparkDeficient_gaborFrame_and_minimizers`, `exists_starWindow_sparkDeficient_gaborFrame_and_real_minimizers` | Generalized by omitting superfluous `Squarefree L` on `(a, b) = (1, 1)`; lattice restriction `(a, b) = (1, 1)` made explicit (see [Formalization Notes](#formalization-notes)) |
| Section 3, Table I (``) | `tableI_row1_valid`, `tableI_row2_invalid_freq_dvd`, `tableI_row3_valid`, `tableI_row4_valid`, `tableI_row5_not_squarefree` | Arithmetic parameter verification; rows 2 and 5 discrepancies noted in [Formalization Notes](#formalization-notes) |

## Non-Vacuity and Hypothesis Sharpness

- **Intended-domain non-vacuity**: `exists_intended_starWindow_sdgf_fifteen` exhibits a concrete star window in `ℂ^15` (`Odd 15`, `3 ∣ 15`, `Squarefree 15`) generating a spark-deficient `(1, 1)` Gabor frame, and `threeStarWindow` (`![0, 1, -1]`) gives an explicit vector witness at `L = 3`.
- **Generalization beyond square-free `L`**: `exists_starWindow_sdgf_not_squarefree_nine` exhibits a star window at `L = 9` (`¬ Squarefree 9`) generating a spark-deficient `(1, 1)` Gabor frame.
- **Sharpness of `3 ∣ L`**: `twoFullSparkStarWindow` exhibits an explicit star window in `ℂ^2` (`L = 2`, `¬ 3 ∣ 2`, `βInv = 1`) whose `(1, 1)` Gabor frame is full spark (`isFullSparkFrame_twoFullSparkStarWindow_one_one`).
- **Necessity of `(a, b) = (1, 1)`**: `exists_isStarWindow_not_isDiscreteGaborFrame_fifteen_five_one` (at `(15, 5, 1)`), `exists_isStarWindow_not_isDiscreteGaborFrame_fiftyseven_one_nineteen` (at Table I's `(57, 1, 19)`), `not_isDiscreteGaborFrame_threeStarWindow_one_three`, and `isFullSparkFrame_threeFullSparkStarWindow_one_three` demonstrate why Theorem 2.5 requires `(a, b) = (1, 1)`.
