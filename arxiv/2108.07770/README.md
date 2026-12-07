# Lattice Models and Super Telescoping Formula (`arXiv:2108.07770v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Mohammad Javad Latifi Jebelli's *Lattice models and super telescoping formula* (`main.tex`, `arXiv:2108.07770v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lattice models and super telescoping formula*
- **Author(s)**: Mohammad Javad Latifi Jebelli
- **Copyright**: Copyright © 2021 Mohammad Javad Latifi Jebelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07770 (`arXiv:2108.07770v2`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Direct Self-Contained Proof of the Super Telescoping Formula**: Whereas the paper derives Equation `(1)` (`eq:var-formula`) by appealing to external GFF/Verblunsky results in `[Chhaibi]` (`arXiv:1904.00578`) and `[Latifi-Pickrell]`, this formalization proves Equation `(1)` (`hasSum_paramWeight_lengthClass`, `hasSum_realWeight_lengthClass`) and Theorem `thm:supertel` (`hasSum_superTelescoping`) directly and unconditionally from an exact $2 \times 2$ finite-cutoff transfer recurrence (`SuperTelescoping.lean`), and additionally formalizes all of Appendix I's GFF, Beta–Verblunsky, matrix-recursion, $L^2$-limit, and variance-equivalence arguments directly from first principles (`VerblunskyMatrix.lean`, `GaussianMoments.lean`, `VerblunskyMoments.lean`).
- **Source Discrepancies Logged and Repaired**: Eight literal source typos, missing boundary conditions, and omitted Kronecker deltas are documented with public standard-Lean-axioms counterexample/witness theorems and sharp repaired theorems in [Formalization Notes](#formalization-notes).
- **Non-claim Motivation & Decorative Assets**: In Appendix I, the single-sentence informal prose mention of Szegő's formula (`main.tex:799-803`, omitting the constant Fourier term / normalization) is unnumbered background motivation unused in any proof and not asserted as a claim. The unreferenced repository image `low_temp_150X150_a_1_mu_007_beta_10.jpg` and commented-out `half_hot_ising.jpg` (`main.tex:704`) are outside the compiled text.

## Module Architecture

| Module | File | Content Covered |
| :--- | :--- | :--- |
| Root export | [`Papers/arxiv_2108_07770.lean`](Papers/arxiv_2108_07770/) | Re-exports all seven submodules |
| Integer subsets | [`IntegerSubsets.lean`](Papers/arxiv_2108_07770/IntegerSubsets.lean) | `IsIntegerSubset`, `IntegerSubset`, `boundary`, `length`, `numComponents`, `lengthClass` ($\mathcal{A}_n$), `boundedLengthClass` ($\mathcal{A}_{n,M}$), `weight`, `realWeight`, `paramWeight`, `hasSum_weight_lengthClass_one` |
| Super telescoping | [`SuperTelescoping.lean`](Papers/arxiv_2108_07770/SuperTelescoping.lean) | Finite-cutoff transfer recurrence (`cutoffEvenSum`, `cutoffOddSum`), Equation `(1)` (`hasSum_paramWeight_lengthClass`), Theorem 2 (`hasSum_superTelescoping`), normalized measure (`superTelescopingMeasure`) |
| Telescoping cancellation | [`TelescopingCancellation.lean`](Papers/arxiv_2108_07770/TelescopingCancellation.lean) | Partial fractions (`coeffC`), open-window $d$-reflection (`dReflect`), `minSymmetricGap`, pair-cancellation lemmas, Theorem 1 removable poles & degree-$n$ polynomial (`isRemovableSingularityAt_tsum_paramWeight`, `tsum_paramWeight_eq_polynomial_inv`) |
| Lattice models | [`LatticeModels.lean`](Papers/arxiv_2108_07770/LatticeModels.lean) | §3.1 Ising equivalence (`latticeFluidGibbsMeasure_eq_isingGibbsMeasure`), §3.2 scalar model (`hasSum_scalarPartition_dirichlet`, `hasSum_scalarPartition_free`), §3.3 Theorem 3 (`hasSum_vecPartition_dirichlet`, `hasSum_vecPartition_free`) and random integer-valued functions (`configToNatFun`, `vecGibbsMeasure`) |
| Verblunsky matrices | [`VerblunskyMatrix.lean`](Papers/arxiv_2108_07770/VerblunskyMatrix.lean) | `laurentStar`, Szegő recursion (`szegoProdMatrix_mulVec_opuc`), $\gamma_M + \delta_M$ expansion (`verblunskyGamma_add_verblunskyDelta_eq`), `xHatCutoff_eq_sum_boundedLengthClass`, generating-function matrix remark (`tendsto_eval_genFunProdMatrix_one_one`) |
| Gaussian moments | [`GaussianMoments.lean`](Papers/arxiv_2108_07770/GaussianMoments.lean) | Multi-indices, polar-coordinate radial vanishing, complex GFF product measure (`gffMeasure`), formal series `xSeq`/`ySeq`, polynomial moment formula (`integral_xSeq_seqPow_mul_conj_poly`), variance `integral_xSeq_mul_conj_self` |
| Verblunsky moments | [`VerblunskyMoments.lean`](Papers/arxiv_2108_07770/VerblunskyMoments.lean) | Bernstein–Szegő recovery (`tendsto_bernsteinSzegoMeasure_verblunsky`), disk Beta measure (`complexBetaCoord`, `verblunskyBetaMeasure`), `altAlphaProd` orthogonality (`integral_altAlphaProd_mul_conj`), $L^2$ convergence (`tendsto_xHatCutoffLp`), Appendix I Proposition (`appendix_I_variance_iff_superTelescoping`) |

## Source Correspondence

| Compiled TeX Item (`main.tex`) | Primary Lean Declaration(s) in `Papers.arxiv_2108_07770` | Notes |
| :--- | :--- | :--- |
| §1 (`76-85`): Integer subset $S$, $\partial S$, $w(S)$, $n = 1$ telescoping | `IsIntegerSubset`, `IntegerSubset`, `IntegerSubset.boundary`, `IntegerSubset.weight`, `hasSum_weight_lengthClass_one` | `IntegerSubset.boundaryEquiv` bijects with even-cardinality `Finset ℕ`; `volume_toSet` links Lebesgue measure to `length` |
| §1 (`96-100`): $\mathcal{A}_n$ and $\beta = 1$ sum | `lengthClass`, `hasSum_weight_lengthClass` | Figure 2 (`set_124568.png`) label discrepancy noted in [Formalization Notes](#formalization-notes) |
| §1 Eq. (1) (`eq:var-formula`, `126-128, 199`) | `hasSum_paramWeight_lengthClass`, `hasSum_realWeight_lengthClass` | Holds for all $\beta \neq 0, -1/i$ ($i \ge 1$); complex and real versions proved unconditionally |
| §1 Theorem 1 (`thm:poles`, `144-148, 536`) | `isRemovableSingularityAt_cutoffEvenSum`, `tsum_paramWeight_eq_polynomial_inv`, `isRemovableSingularityAt_tsum_paramWeight` | Removable singularities at $\beta = -1/k$ ($k \ge 1$) and explicit degree-$n$ polynomial in $\beta^{-1}$ |
| §1 Theorem 2 (`thm:supertel`, `eq:super_tel`, `164-208`) | `hasSum_superTelescoping`, `tsum_superTelescoping`, `hasSum_superTelescoping_real` | Proved for $\|x\| < 1$ and $\beta \notin \{0\} \cup \{-1/i : i \ge 1\}$ |
| §1 Eq. (`eq:measure-super-telescop`, `213-217`) | `superTelescopingWeight`, `superTelescopingMeasure`, `isProbabilityMeasure_superTelescopingMeasure` | Probability measure on $0 \le x < 1$, $\beta > 0$; negative-weight witness `superTelescopingWeight_neg_witness` for $x \in (-1, 0)$ |
| §2.1 (`292-319`, `c-q-s`, `q-sets-sum`) | `coeffC`, `paramWeight_eq_sum_coeffC`, `cutoffEvenSum_eq_sum_coeffC` | Includes `coeffC_zero_of_ne_empty` handling $q = 0$ |
| §2.2 Def. 1 (`392-398`): $R_d(S)$ | `dReflectSet`, `dReflect`, `dReflect_involutive`, `not_isIntegerSubset_dReflectSetLiteral` | Repaired open window $(-d, d)$ + literal closed-window counterexample |
| §2.3 Lemma (`gapreflectionlemma`, `472-489`) | `coeffC_dReflect_eq_neg` | Equal component count yields exact negation $C_q(R_d(S)) = -C_q(S)$ |
| §2.3 Lemma (`q < M/2`, `493-513`) | `sum_coeffC_eq_zero_of_lt_half` | Pairs via $q$-reflection; includes boundary component-splitting case |
| §2.3 Def. 2 & Lemma (`517-534`) | `fullReflectSet`, `minSymmetricGap`, `minSymmetricGap_nat_spec`, `sum_coeffC_eq_zero_of_le_sub` | Minimum symmetric gap $g(S) \le n$ pairs all terms for $n \le q \le M - n$ |
| §3 (`588, 662`): $J_i(\beta)$ and $\beta \to 0^+$ | `interactionRate`, `exp_mul_interactionRate`, `tendsto_interactionRate_zero` | `tendsto_interactionRate_zero` proves $J_i(\beta) \to -i$ as $\beta \to 0^+$ |
| §3.1 (`619-648`): Standard Ising equivalence | `latticeFluidHamiltonian_eq_isingHamiltonian_add_const`, `latticeFluidGibbsMeasure_eq_isingGibbsMeasure` | Connected to shared `ProbabilityTheory.isingHamiltonian` and `isingGibbsMeasure` |
| §3.2 (`600-606, 652-685`): Scalar model | `FinSuppConfig`, `DirichletConfig`, `dirichletConfigEquiv`, `hasSum_scalarPartition_dirichlet`, `hasSum_scalarPartition_free`, `scalarPartition_free_ne_dirichlet` | Exact $(1 - e^{\beta\mu})^{-1/\beta}$ under $\sigma(0) = 0$; literal free sum has extra $(1 + e^{\beta\mu})$ |
| §3.3 Theorem 3 (`thm:main`, `575-596, 714-753`) | `VecConfig`, `VecDirichletConfig`, `hasSum_vecPartition_dirichlet`, `hasSum_vecPartition_free`, `vecPartition_free_ne_zeta_pow` | Exact $\zeta(\beta)^{1/\beta}$ under $\sigma_k(0) = 0$ ($1 < \beta$); free sum equals $(\zeta(\beta)/\zeta(2\beta))\zeta(\beta)^{1/\beta}$ |
| §3.3 Remark (`756-762`): Random arithmetic functions | `configToNatFun`, `squarefree_configToNatFun`, `configToNatFun_injective`, `vecDirichletGibbsMeasure`, `vecGibbsMeasure` | Injectivity and Gibbs law on squarefree arithmetic configurations $f : \mathbb{Z}^+ \to \mathbb{N}^+$ |
| App. I (`776-856`): OPUC, Szegő recursion, $\hat{x}_n$ | `laurentStar`, `paperVerblunsky`, `szegoProdMatrix_mulVec_opuc`, `verblunskyGamma_add_verblunskyDelta_eq`, `xHatCutoff_eq_sum_boundedLengthClass` | Reuses `opucPhi`, `opucPhiStar`, `verblunskyAlpha`, `bernsteinSzegoMeasure` |
| App. I (`789-793`): Verblunsky measure recovery | `bernsteinSzegoDensity_eq_paperVerblunsky`, `tendsto_integral_circleHaar_verblunsky`, `tendsto_bernsteinSzegoMeasure_verblunsky` | Weak-* convergence of Verblunsky Bernstein–Szegő densities to $\mu$ |
| App. I (`861-925`, `eq:dnu_dist`, `eq:fn_moments`, `eq:xn_moments`, `eq:xn_moments_short`) | `gffMeasure`, `integral_gffMeasure_seqPow_mul_conj`, `integral_xSeq_seqPow_mul_conj`, `integral_xSeq_seqPow_mul_conj_poly`, `integral_xSeq_mul_conj_self` | Restores $\delta_{p,q}$ and $k = 0$ term; proves $E[x_n x_n^*] = \binom{\beta^{-1} + n - 1}{n}$ |
| App. I (`870-873, 929-962`, `eq:alpha_dist`, `eq:alpha_moments`) | `complexBetaCoord`, `verblunskyBetaMeasure`, `integral_pow_mul_conj_pow_complexBetaCoord`, `integral_verblunskyBetaMeasure_seqPow_mul_conj`, `integral_altAlphaProd_mul_conj`, `tendsto_xHatCutoffLp`, `integral_xHatLimit_mul_conj_self` | Radial Beta law pushed forward via $\|\cdot\|^2$ to `betaMeasure 1 c`; $L^2(\nu^\alpha_\beta)$ limit $\hat{x}_n$ |
| App. I Proposition (`967-971`) | `appendix_I_variance_iff_superTelescoping`, `integral_xHatLimit_mul_conj_self_eq_choose`, `integral_xSeq_eq_integral_xHatLimit` | Proves both equivalence and unconditional equality |
| App. I Generating Function Remark (`974-1010`) | `genFunStepMatrix`, `genFunProdMatrix`, `genFunProdMatrix_one_one_eq`, `genFunProdMatrix_zero_zero_eq`, `tendsto_eval_genFunProdMatrix_one_one`, `genFunProdMatrix_one_swap_witness` | Notes $(0,0)/(1,1)$ display swap and proves $(1-x)^{-1/\beta}$ limit at entry $(1,1)$ |

## Formalization Notes

Statement discrepancies and missing side conditions identified when formalizing `main.tex` (`arXiv:2108.07770v2`). Every discrepancy below is documented with a public counterexample or witness theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with a repaired formalization of the intended claim.

### Summary of Repaired Source Discrepancies

1. **Figure 2 label vs. plotted segments (`main.tex:108`, `set_124568.png`)**:
   - *Literal source*: Figure 2 illustrates examples in $\mathcal{A}_3$ (total length $3$). Its middle subfigure (`set_124568.png`) displays the label $S = [1, 2] \cup [4, 5] \cup [6, 8]$ (which has total length $1 + 1 + 2 = 4$), whereas the blue line segments plotted on the axis lie at $[1, 2] \cup [4, 5] \cup [6, 7]$ (length $3$).
   - *Formalization*: `IntegerSubset` accurately distinguishes both sets; `IntegerSubset.length_def` and `IntegerSubset.volume_toSet` verify total length $3$ for $[1, 2] \cup [4, 5] \cup [6, 7]$ and length $4$ for $[1, 2] \cup [4, 5] \cup [6, 8]$.

2. **Sign range for normalized probability measure on $\mathcal{A}$ (`main.tex:213-217`, `eq:measure-super-telescop`)**:
   - *Literal source*: States that for any real $|x| < 1$ (and positive $\beta$), the density $(1 - x)^{1/\beta} w_\beta(S) x^{|S|}$ defines a probability measure on $\mathcal{A}$.
   - *Discrepancy*: While the weights still sum to $1$ on $(-1, 1)$ (`Papers.arxiv_2108_07770.hasSum_superTelescopingWeight`), for $x \in (-1, 0)$ the factor $x^{|S|}$ is strictly negative on every odd-length subset $S$.
   - *Witness & repair* (`SuperTelescoping.lean`): `Papers.arxiv_2108_07770.superTelescopingWeight_neg_witness` proves `superTelescopingWeight 1 (-1 / 2) (IntegerSubset.unitInterval 0) < 0`; `Papers.arxiv_2108_07770.isProbabilityMeasure_superTelescopingMeasure` proves `IsProbabilityMeasure (superTelescopingMeasure β x)` under the sharp condition `0 < β`, `0 ≤ x`, and `x < 1`.

3. **Closed window in Definition 1 for $d$-reflection (`main.tex:395-397`) and $q = 0$ summation index (`main.tex:312`)**:
   - *Literal source*: Definition 1 defines $R_d(S)$ as the closure of $\{q + a : a \in [-d, d],\, q - a \in S\} \cup \{q + a : |a| > d,\, q + a \in S\}$ using the closed window $[-d, d]$. Also `main.tex:312` restricts $q > 0$ when discussing the rearranged sum over $q = 0, \dots, M$.
   - *Discrepancy*: If $q \pm d$ is a one-sided endpoint of $S$ (e.g., $S = [2, 3] \cup [4, 5] \in \mathcal{A}_{2, 5}$ with $q = d = 2$), the closed window reflects $q + d = 4 \in S$ to the isolated point $q - d = 0$, which stays isolated after closure so the literal set is not a finite union of non-degenerate intervals (`IsIntegerSubset`).
   - *Witness & repair* (`TelescopingCancellation.lean`): `Papers.arxiv_2108_07770.not_isIntegerSubset_dReflectSetLiteral` witnesses this failure on `dReflectSetLiteral 2 2 S.toSet`; `Papers.arxiv_2108_07770.dReflectSet` and `Papers.arxiv_2108_07770.dReflect` replace $[-d, d]$ with the open window $(-d, d)$ before closure (`isIntegerSubset_dReflectSet`, validating `dReflect_involutive` and `coeffC_dReflect_eq_neg`), and `Papers.arxiv_2108_07770.coeffC_zero_of_ne_empty` verifies $C_0(S) = 0$ for all $S \neq \emptyset$.

4. **Omitted boundary condition $\sigma(0) = 0$ in the scalar and vectorial lattice models (`main.tex:575, 591-594, 600, 605, 658-682, 718-729`, `thm:main`)**:
   - *Literal source*: Defines configurations $\sigma : \mathbb{Z}^+ \to \{0, 1\}$ (and $\vec{\sigma}(i)$ with finitely many nonzero components) on $\mathbb{Z}^+ = \{0, 1, 2, \dots\}$ with $J_i(\beta) = -\ln(1 + i\beta)/\beta$, and claims scalar partition function $(1 - e^{\beta\mu})^{-1/\beta}$ and vectorial partition function $\zeta(\beta)^{1/\beta}$.
   - *Discrepancy*: At site $i = 0$, $J_0(\beta) = 0$ (`interactionRate_zero_right`), so $\sigma(0)$ has zero nearest-neighbor coupling while contributing $-\mu \sigma(0)$ to the chemical-potential term. Without fixing the boundary value $\sigma(0) = 0$, $\sigma(0) \in \{0, 1\}$ contributes an extra factor $(1 + e^{\beta\mu})$ in the scalar partition function and $\prod_p (1 + p^{-\beta}) = \zeta(\beta)/\zeta(2\beta)$ in the vectorial partition function.
   - *Witnesses & repair* (`LatticeModels.lean`):
     - Free-boundary exact formulas and inequalities: `Papers.arxiv_2108_07770.hasSum_scalarPartition_free`, `Papers.arxiv_2108_07770.scalarPartition_free_ne_dirichlet`, `Papers.arxiv_2108_07770.hasSum_vecPartition_free`, and `Papers.arxiv_2108_07770.vecPartition_free_ne_zeta_pow`.
     - Repaired Dirichlet-boundary theorems (`DirichletConfig`, `VecDirichletConfig` with $\sigma(0) = \mathrm{false}$): `Papers.arxiv_2108_07770.hasSum_scalarPartition_dirichlet` and `Papers.arxiv_2108_07770.hasSum_vecPartition_dirichlet`.

5. **Overloaded indices and finite-cutoff non-stabilization for $\hat{x}_n$ (`main.tex:184-195, 841-855`, `eq:def_xhat`)**:
   - *Literal source*: Writes $\gamma_2 + \delta_2 := 1 + \sum_{k=1}^n \hat{x}_k z^k$ alongside $\prod_{j=1}^k \cdots$ (`main.tex:842-853`, and `z^k` inside `\sum_{n=1}^\infty \hat{x}_n z^k` at `main.tex:184`).
   - *Discrepancy*: The cutoff product $\prod_{j=1}^M$ yields coefficients `xHatCutoff α M n` that depend on the cutoff $M$ even for $M > n$; for example, at $n = 1$, $M = 1$ gives $\alpha_1$ while $M = 2$ adds the $[1, 2]$ term $\alpha_2 \overline{\alpha_1}$.
   - *Witness & repair* (`VerblunskyMatrix.lean` and `VerblunskyMoments.lean`): `Papers.arxiv_2108_07770.xHatCutoff_one_one`, `Papers.arxiv_2108_07770.xHatCutoff_two_one`, and `Papers.arxiv_2108_07770.xHatCutoff_not_stable_witness` (using the in-domain open-unit-disk sequence $\alpha_k \equiv 1/2$, where $\hat{x}_{1,1} = 1/2 \neq 3/4 = \hat{x}_{1,2}$) document non-stabilization; `verblunskyGamma_add_verblunskyDelta_eq`, `xHatCutoff_eq_sum_boundedLengthClass`, and `tendsto_xHatCutoffLp` formalize the exact $M$-cutoff expansion over $\mathcal{A}_{n, M}$ and the $L^2(\nu^\alpha_\beta)$ limit $\hat{x}_n$ as $M \to \infty$.

6. **Swapped diagonal entries in the generating-function matrix display (`main.tex:983-1000`)**:
   - *Literal source*: Displays the $2 \times 2$ generating-function matrix on the left as $\begin{bmatrix} A(x) & B(x) \\ B(1/x) & A(1/x) \end{bmatrix}$ equal to the left-ordered product $\cdots G_2 G_1 G_0$ where $G_k = \begin{bmatrix} 1 & \eta_k x^{-k} \\ \eta_k x^k & 1 \end{bmatrix}$.
   - *Discrepancy*: Multiplying $G_k$ on the left with $G_0 = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$ yields equal columns with row $0$ having negative exponents ($A(1/x)$ at entry `(0, 0)`) and row $1$ having positive exponents ($A(x) = (1 - x)^{-1/\beta}$ at entry `(1, 1)`).
   - *Witness & repair* (`VerblunskyMatrix.lean`): `Papers.arxiv_2108_07770.genFunProdMatrix_one_swap_witness` proves `(0, 0)` evaluates to $2$ while `(1, 1)` evaluates to $5/4$ at $M = 1, \beta = 1, x = 1/2$; `genFunProdMatrix_one_one_eq`, `genFunProdMatrix_zero_zero_eq`, and `tendsto_eval_genFunProdMatrix_one_one` prove the $(1 - x)^{-1/\beta}$ limit at `(1, 1)`.

7. **Omitted Kronecker delta $\delta_{p, q}$ in multi-index moment formulas (`main.tex:878`, `eq:fn_moments`, and `main.tex:952`)**:
   - *Literal source*: States $E(f^p (f^q)^*) = \prod_{n \ge 1} \frac{p(n)!}{(n\beta)^{p(n)}}$ (`main.tex:878`) and $E(\alpha^p (\alpha^q)^*) = \prod_{n=1}^\infty \frac{p(n)!}{(n\beta+1)\cdots(n\beta+p(n))}$ (`main.tex:952`) without writing $\delta_{p, q}$.
   - *Discrepancy*: By angular phase invariance, every off-diagonal moment $p \neq q$ vanishes (`0`), whereas the literal right-hand side evaluates solely on $p$ and is nonzero whenever $p \neq 0, q = 0$.
   - *Witnesses & repairs* (`GaussianMoments.lean` and `VerblunskyMoments.lean`): `Papers.arxiv_2108_07770.integral_gffMeasure_seqPow_mul_conj_ne_witness` and `Papers.arxiv_2108_07770.integral_verblunskyBetaMeasure_seqPow_mul_conj_ne_witness` exhibit $p = \delta_1, q = 0$; `integral_gffMeasure_seqPow_mul_conj` and `integral_verblunskyBetaMeasure_seqPow_mul_conj` prove the restored `if p = q then ... else 0` formulas.

8. **Lower summation index $k = 1$ at $p = q = 0$ in `eq:xn_moments_short` (`main.tex:916`)**:
   - *Literal source*: Writes $E(x^p (x^q)^*) = \sum_{k=1}^{\deg(p)} a(p, q, k) \beta^{-k}$.
   - *Discrepancy*: When $p = q = 0$, $\deg(p) = 0$ and the constant expectation is $E[1] = 1 = a(0, 0, 0)\beta^0$, whereas the sum from $k = 1$ to $0$ is empty (`0`). For every $p \neq 0$, the $k = 0$ term vanishes (`a(p, q, 0) = 0`) and the range $1 \le k \le \deg(p)$ holds verbatim.
   - *Witness & repair* (`GaussianMoments.lean`): `Papers.arxiv_2108_07770.integral_xSeq_zero_witness` establishes the $p = q = 0$ discrepancy; `Papers.arxiv_2108_07770.integral_xSeq_seqPow_mul_conj_poly` proves the full range $k \le \deg(p)$ and `Papers.arxiv_2108_07770.integral_xSeq_seqPow_mul_conj_poly_of_ne_zero` proves the literal $1 \le k \le \deg(p)$ formula for $p \neq 0$.
