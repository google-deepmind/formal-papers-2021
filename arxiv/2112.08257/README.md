# Discrete Nonlinear Fourier Transforms and Their Inverses (`arXiv:2112.08257`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Pavle Saksida, *"Discrete nonlinear Fourier
transforms and their inverses"*, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2112_08257`.

## Formalization Notes

Formalization target: Pavle Saksida, *"Discrete nonlinear Fourier transforms and their inverses"*,
`arXiv:2112.08257` (published in *Inverse Problems*, 2022, DOI
`https://doi.org/10.1088/1361-6420/ac73ae`), compiled source `main.tex`
(1,531 compiled lines ending at `\end{document}`).

Only genuine mathematical statement discrepancies under the paper's standing assumptions are listed
below as formal formalization notes, each accompanied by a compiling Lean 4 counterexample and proved repair in
`namespace Papers.arxiv_2112_08257`. Minor display/indexing typos whose mathematical intent is
preserved are recorded separately at the end.

### Note

#### 1. Section 4, Lemma 1 (`main.tex` lines 663--672): strict inequality at the singleton top index

- **Printed statement**: For every $k = 0, \dots, \lceil N / 2 \rceil$ and every strictly increasing
  tuple $1 \le n_1 < \dots < n_{2k - 1} \le N$,
  $$x_N > x_{n_{2k - 1}} - x_{n_{2k - 2}} + x_{n_{2k - 3}} - \dots - x_{n_2} + x_{n_1}.$$
- **Note**: For $k = 0$, the tuple length $2k - 1$ is negative; for $k = 1$ and the singleton
  $n_1 = N$ (0-indexed `f 0 = N - 1`), the alternating sum evaluates to $x_N$, so strict inequality
  $x_N > x_N$ fails.
- **Counterexamples**:
  - `AlternatingSums.lean`: `not_altSum_lt_last_singleton` ($N = 1$, $x = (1/2)$, $f = (0)$).
  - `DeltaFourierMeasures.lean`: `not_altSum_lt_last_two` ($N = 2$, $x = (1/3, 2/3)$, $f = (1)$).
- **Amended statements**: `altSum_odd_le_last` gives the unconditional non-strict bound for all
  $k \ge 1$; `altSum_odd_lt_last` proves strict inequality whenever $k \ge 2$ or $n_1 < N$
  (0-indexed `(f 0 : ℕ) < N - 1`); and `altSum_odd_eq_last_iff` gives the sharp equality
  characterization, which isolates the single-pole atom $x_N$ in `deltaBetaMeasure_apply_last`.

#### 2. Section 4, Theorem 1 (`main.tex` lines 611--658): missing nonvanishing assumption `u_n ≠ 0`

- **Printed statement**: Given $\mathcal{A}(z) = \mathcal{F}^D_r[u](z)$ for
  $u = \sum_{n=1}^N u_n \delta_{x_n}$ with $0 < x_1 < \dots < x_N < 1$ and $|u_n| < \pi / 2$, the
  recursion reconstructs $\mathcal{U} = \{(x_1, u_1), \dots, (x_N, u_N)\}$.
- **Note**: If $u_n = 0$ for some index $n$, the corresponding factor
  $\mathrm{Ad}_{E(-x_n, z)} R(0) = I$ drops out of the ordered product $\mathcal{F}^D_r[u](z)$ and
  out of $\mathcal{F}^D[u](z) = E(1, z) \mathcal{F}^D_r[u](z)$, making $x_n$ information-theoretically
  unrecoverable from the transform.
- **Counterexamples**:
  - `DeltaInverse.lean`: `reducedDeltaTransform_zero_weight_nonidentifiable` ($N = 1$,
    $x_1 = (1/3)$, $x_2 = (2/3)$, $u = (0)$).
  - `DeltaInverse.lean`: `reducedDeltaTransform_zero_weight_nonidentifiable_two` ($N = 2$,
    $x_1 = (1/4, 2/3)$, $x_2 = (1/2, 2/3)$, $u = (0, 1/2)$ with $u \ne 0$).
- **Amended statements**: Adding `∀ n, u n ≠ 0` yields exact recursive recovery
  (`invDeltaRecover_reducedDeltaTransform`, `invDeltaRecover_deltaTransform`) and joint injectivity
  (`reducedDeltaTransform_injective`, `deltaTransform_injective`). In Section 6,
  `invDeltaRecover` is not invoked with vanishing weights; `DualConstantMass.lean` avoids this issue
  entirely via positive constant masses and Euler inversion.

#### 3. Section 4, Corollary 2 (`main.tex` lines 807--812): unguarded sufficiency of $\mathcal{A}_N = I$

- **Printed statement**: An $\mathrm{SU}(2)$-valued function $\mathcal{A}(z)$ equals
  $\mathcal{F}^D_r[u](z)$ (for $u = \sum_{n=1}^N u_n \delta_{x_n}$ with $0 < x_1 < \dots < x_N < 1$)
  if and only if $\mathcal{A}_N = I$.
- **Note**: Necessity holds (`invDeltaIter_self_reducedDeltaTransform`), and $\mathcal{A}_N = I$
  implies the unconditional factorization
  $\mathcal{A}(z) = \mathcal{F}^D_r[\mathrm{invDeltaRecover}\,\mathcal{A}](z)$
  (`eq_reducedDeltaTransform_mul_invDeltaIter`). However, $\mathcal{A}_N = I$ alone does not force
  the extracted poles to lie in $(0, 1)$, be strictly increasing, or carry nonzero weights.
- **Counterexamples**:
  - `DeltaInverse.lean`: `not_mem_range_reducedDeltaTransform_of_pole_gt_one` ($N = 1$,
    $\mathcal{A}(z) = \mathrm{Ad}_{E(-2, z)} R(1/2)$ has $\mathcal{A}_1 = I$ and $y_0 = 2 \notin (0, 1)$).
  - `DeltaInverse.lean`: `not_mem_range_reducedDeltaTransform_two_of_pole_gt_one` ($N = 2$,
    $x_0 = (1/2, 2)$, $u_0 = (1/3, 1/4)$ has $\mathcal{A}_2 = I$ yet no $(0, 1)$-supported preimage).
- **Amended statements**: `mem_range_reducedDeltaTransform_iff` and
  `mem_range_reducedDeltaTransform_iff_iter` add the sharp conditions `StrictMono`, membership of all
  extracted poles in `(0, 1)`, and `u_n ≠ 0` (the norm bound `‖u n‖ < π / 2` holds automatically
  from `Real.arctan` via `norm_invDeltaWeight_lt_pi_div_two`).

#### 4. Section 5, Theorem 2 step (iii) (`main.tex` lines 872--877, 1005, 1028): phase exponent $\mathrm{Ad}_{E_N(-2, z)}$ vs. $\mathrm{Ad}_{E_N(-1, z)}$

- **Printed statement**: Step (iii) defines
  $$\mathcal{A}_{k + 1}(z) = \mathrm{Ad}_{E_N(-2, z)} \bigl[\widehat{R_k}(z)^{-1} \mathcal{A}_k(z)\bigr]
  \cdot \left(I + \frac{1}{N} U_{N - k}\right).$$
- **Note**: In `EulerTransform.lean`,
  $L^G(n, z) = E_N(-2n, z) U_n$ (`eulerGaugeLax`), and conjugation acts on the off-diagonal block
  $U_n$ by $E_N(m, z) U_n E_N(-m, z) = E_N(2m, z) U_n$ (`eulerPhaseMatrix_mul_offDiagMatrix`,
  `offDiagMatrix_mul_eulerPhaseMatrix`). Thus $\mathrm{Ad}_{E_N(-1, z)}$ shifts $E_N(-2n, z)$ to
  $E_N(-2(n + 1), z)$, whereas $\mathrm{Ad}_{E_N(-2, z)}$ shifts by $-4$ instead of $-2$. (At $N = 2$,
  $E_2(-2, z) = (-1)^z I$ acts trivially by conjugation!)
- **Counterexample**:
  - `EulerInverse.lean`: `invEulerRecoverPaper_counterexample` ($N = 2$, $u = (1, 0)$, where
    `invEulerStepPaper (eulerTransform u) = eulerTransform u ≠ eulerTransform (cyclicShiftRight u)`
    and `invEulerRecoverPaper (eulerTransform u) ≠ u`).
- **Amended statements**: Replacing $\mathrm{Ad}_{E_N(-2, z)}$ by $\mathrm{Ad}_{E_N(-1, z)}$ (with
  0-indexed right factor $I + \frac{1}{N} U_{N - 1 - k}$ matching `cyclicShiftRight`) gives exact
  shift equivariance `invEulerStep_eulerTransform`, exact recovery `invEulerRecover_eulerTransform`,
  and injectivity `eulerTransform_injective`.

#### 5. Section 5, Corollary 3 (`main.tex` lines 1040--1052): unguarded sufficiency of $\mathcal{A}_N = \mathcal{A}$

- **Printed statement**: A matrix function $\mathcal{A}(z)$ of quaternionic form `qsuMatrix` is equal
  to $\mathcal{F}^E[u](z)$ for some $u$ if and only if $\mathcal{A}_N(z) = \mathcal{A}(z)$ for every $z$.
- **Note**: Even under the repaired recursion `invEulerStep`, $\mathcal{A}_N = \mathcal{A}$
  is necessary (`invEulerIter_self_eulerTransform`) but not sufficient: any constant nonzero scalar
  multiple of the identity other than $I$ (such as $\mathcal{A}(z) \equiv 2I$) is a fixed point of
  `invEulerStep` (since $\beta \equiv 0 \implies \mathrm{invEulerExtract}\,\mathcal{A} = 0$) yet does
  not lie in the image of `eulerTransform` (since $u = 0 \implies \mathcal{F}^E[0](0) = I \ne 2I$).
- **Counterexample**:
  - `EulerInverse.lean`: `not_mem_range_eulerTransform_two_smul_one` ($\mathcal{A}(z) \equiv 2I$).
- **Formalized statement**: `mem_range_eulerTransform_iff` characterizes the image sharply by
  `eulerTransform (invEulerRecover A) = A`.

### Minor Source Typographical Notes

These local notation/index slips in `main.tex` were quietly aligned
with their mathematically intended forms in the formalization and do not affect the theorem
statements:

- **Section 3** (line 325): writes $u, -u$ for $u_n, -\overline{u_n}$;
  (`main.tex` line 365): writes $N \ge n_d > \dots > n_1 \ge 0$ for $N - 1 \ge n_d$;
  (`main.tex` line 403): writes $n = 1, \dots, N$ instead of $n = 1, \dots, N - 1$ for interior gaps;
  (`main.tex` line 440): omits the conjugate bar on $-\overline{u_n}$ in the `(1, 0)` entry of $\mathcal{R}_n$;
  (`main.tex` lines 573--574): omits the upper-right/lower-left conjugacy sign and lower-left
  exponential sign in the first-order display;
  (`main.tex` line 587): writes $x \in [x_{n-1}, x_n]$ where the spike-midpoint step function corresponds
  to $u_n \Delta x_n$ with $\Delta x_n = x_{n+1} - x_n$ (or backward gaps $x_n - x_{n-1}$, both
  covered by `invDeltaStepWeightedRecover_deltaGap_succ` and
  `invDeltaStepWeightedRecover_deltaGap_castSucc`).
- **Section 4** (line 705): omits the imaginary unit $i$ in the exponent
  $e^{(-1)^{d - k} \phi_{n_k}}$ (`deltaSignedProd_polar`);
  (`main.tex` line 713): writes $\mathcal{C}(u) - \overline{A[u](z)}$ in the `(1, 1)` entry where unitarity
  and quaternionic form give $\mathcal{C}(u) + \overline{A[u](z)}$ (`reducedDeltaTransform_eq_qsuMatrix`);
  (`main.tex` lines 724--725): writes $n_{2k}$ for $n_{2k - 2}$ in the odd-sum index range.
- **Section 5** (lines 833--834): writes $(-\overline{\alpha^E}, \overline{\beta^E})$ in
  the bottom row instead of $(-\overline{\beta^E}, \overline{\alpha^E})$;
  (`main.tex` lines 864--875): uses 1-based $u_{N - k}$ in a 0-indexed vector $(u_0, \dots, u_{N - 1})$
  where the step extracts $u_{N - 1 - k}$.
- **Section 6** (`main.tex` line 1108): omits $, z$ in the trailing factor $R(v_0)$ of $\mathcal{G}_d[x, v](z)$
  (compare the adjoint formula on line 1138 using $R(1, z)$, matching `dualDeltaTransform` where
  `R(v_0, z)` agrees with `R(v_0)` at $v_0 = 0$);
  (`main.tex` line 1117): writes $R(v, \frac{1}{\pi z})$ for the constant specialization $z = \frac{1}{\pi}$;
  (`main.tex` lines 1223, 1236): writes upper sum limit $M - 1$ where all degrees $1 \le d \le M$ ($M = N + 1$)
  occur (matching lines 1267, 1272);
  (`main.tex` line 1252): writes $K^G(N, \zeta)$ for $K^G(n, \zeta)$;
  (`main.tex` lines 1287, 1291): because the $k = 1$ coefficient in  (line 1272) carries
  $i (-1)^1 = -i$, the linear inverse DFT isolating $+\tan \xi_N$ is $(F^D)^{-1}[+i \beta^D](N)$
  (`dft_symm_I_mul_dualBeta_last`), whereas $(F^D)^{-1}[-i \beta^D](N) = -\tan \xi_N$
  (`dft_symm_neg_I_mul_dualBeta_last`).

## Source & Attribution

- **Title**: *Discrete nonlinear Fourier transforms and their inverses*
- **Author(s)**: Pavle Saksida
- **Copyright**: Copyright © 2022 Pavle Saksida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.08257 (`arXiv:2112.08257v2`); DOI: https://doi.org/10.1088/1361-6420/ac73ae; Inverse Problems (Rank #114)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and
analytic/algebraic remarks in the compiled source `main.tex`
(1,531 compiled lines ending at `\end{document}`, with no figures or ancillary files) are
formalized faithfully and proved under standard Lean axioms using canonical shared foundations
(`Matrix.specialUnitaryGroup`, `Quaternion`, `ODE.IsCaratheodoryLipschitzOn`,
`TauCeti.dysonSeriesLeft`, `AbsolutelyContinuousOnInterval`, `ZMod.dft`, `Nat.hyperfactorial`,
`MeasureTheory.Lp`, `Finsupp`, `Real.sinc`, `Real.arctan`, `Complex.arg`, and `NormedSpace.exp`).

Five statement discrepancies under the paper's standing assumptions (Lemma 1 singleton top index,
Theorem 1 zero-weight non-identifiability, Corollary 2 unguarded range sufficiency, Theorem 2 step
(iii) $\mathrm{Ad}_{E_N(-2, z)}$ vs. $\mathrm{Ad}_{E_N(-1, z)}$, and Corollary 3 scalar-multiple
fixed point $2I$) are accompanied by compiling counterexamples and proved repairs; see
`## Formalization Notes`. Heuristic numerical remarks on FFT sizing in Section 7 (`main.tex`
lines 1316--1340, beyond the proved hyperfactorial identity $\sum_{k=1}^N k \log k = \log H(N)$) are
computational commentary rather than mathematical theorems.

## Module Map

Root umbrella module: `Papers/arxiv_2112_08257.lean` (`Papers.arxiv_2112_08257`).

| Module | Source Sections | Core Formalized Content |
|:--- |:--- |:--- |
| `SU2Blocks.lean` | Sections 2--3 | `qsuMatrix`, `qsuSubalgebra`, `phaseMatrix`, `offDiagMatrix`, `adPhase`, `rotMatrix`, `aknsLax`, $\mathfrak{su}(2)$ exponentials |
| `ContinuousAKNS.lean` | Sections 2--3 | `aknsPropagator`, `aknsTransform`, `MemLSU2`, `aknsTransformLp`, Carathéodory IVP, piecewise-constant exponential propagation |
| `AKNSGaugeDyson.lean` | Section 2 | Dyson series `aknsPropagator_eq_dysonSeriesLeft`, gauge transformation `aknsGaugeTransform_eq`, first-order linear Fourier term |
| `AlternatingSums.lean` | Sections 3--5 | `altSum`, even/odd ordered bounds, Lemma 1 disproof `not_altSum_lt_last_singleton` and adjusted formulation |
| `SimplexStrata.lean` | Sections 5--6 | `simplexDomain`, `simplexStratum`, boundary vanishing, odd-stratum bijection `card_simplexStratum_odd` |
| `AtomicFourier.lean` | Sections 4, 6 | `fourierAtomic`, `invFourierAtomic`, Dirac integral bridge, Bohr ergodic mean inversion |
| `EulerTransform.lean` | Sections 3, 5 | `eulerTransform`, `eulerPropagator`, `det_eulerTransform` (and non-$\mathrm{SU}(2)$ counterexample), Dyson and stratum sums |
| `EulerInverse.lean` | Sections 5, 7 | `invEulerRecoverPaper_counterexample`, repaired `invEulerRecover`, `not_mem_range_eulerTransform_two_smul_one`, `mem_range_eulerTransform_iff`, `sum_mul_log_eq_log_hyperfactorial` |
| `SpikeStep.lean` | Section 3 | `deltaExtPole`, `deltaGap`, `deltaMeasure`, `spikeStep`, distributional convergence, piecewise-constant AKNS factor limits |
| `DeltaTransform.lean` | Section 3 | `deltaTransform` ($\varepsilon \to 0^+$ limit), Proposition 1 gap product, Corollary 1 adjoint/polar forms, `reducedDeltaTransform`, `MemLSU2` |
| `DeltaDyson.lean` | Section 3 | Trigonometric Dyson expansion `reducedDeltaTransform_eq_dyson`, Fréchet linearization, normalized Euler specialization |
| `DeltaFourierMeasures.lean` | Section 4 | `deltaSignedProd`, `deltaAlphaMeasure`, `deltaBetaMeasure`, support cardinality $2^{N-1}$, $0$ and $x_{N-1}$ atom isolation, $N=2$ Lemma 1 disproof |
| `DeltaInverse.lean` | Section 4 | Zero-weight non-identifiability ($N=1,2$), `invDeltaRecover`, injectivity, pole-range counterexamples, sharp range characterizations, step-weighted recovery, $N=2$ witness |
| `DualTransform.lean` | Section 6 | `primalPairTransform`, `dualPairTransform`, `dualDeltaTransform`, conjugation by `dualConjMatrix`, `reducedDualDeltaTransform_eq_reducedDeltaTransform` |
| `DualConstantMass.lean` | Section 6 | Dual Dyson expansion, Bohr-mean `dualCosProd`, normalized Euler bridge, `recoverConstantMassPoles_eq` / `recoverConstantMassPolesGen_eq`, `recoverEquidistantWeights_eq`, $N=2$ witness |

## Verification

Verified on the frozen `HEAD` commit with scoped `lake build`,
`lake exe runLinter --no-build`,
`lake exe module-system 'Papers.arxiv_2112_08257'`, and
`lake exe axioms --module 'Papers.arxiv_2112_08257'`.
