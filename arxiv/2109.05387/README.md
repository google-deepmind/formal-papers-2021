# `arxiv-2109.05387` — Fast Mixing of a Randomized Shift-Register Markov Chain

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of:

> David A. Levin and Chandan Tankala, *"Fast mixing of a randomized shift-register Markov chain"*
> (`arXiv:2109.05387v2`, `hypercube_revised.tex`).

## Formalization Notes

Source: `hypercube_revised.tex` (`arXiv:2109.05387v2`, updated 2022-02-06;
*"Fast mixing of a randomized shift-register Markov chain"*, David A. Levin and Chandan Tankala).

### 1. Boundary Failure at $t = n$ in Equation (24)

1. **Exact source location**: `hypercube_revised.tex`, Section 4, lines 579–582 (Equation (24)):
   > Since $X_0 = 0$, for $t \leq n$,
   > $$\mathbb{P}\left(X_t^{(1)} = 1\right) = \left[1 - \left(1 - \frac{1}{n}\right)^t\right]\frac{1}{2}\,.$$

2. **Explanation of the counterexample**: The backward-trajectory proof on lines 583–599 tracks
   coordinate $1$ at time $t$ backwards through coordinates $2, 3, \ldots, t, t + 1$ at times
   $t - 1, \ldots, 1, 0$. When $t = n$, coordinate $t + 1 = n + 1$ does not exist on $\{0, 1\}^n$:
   at step $1$ from $X_0 = 0$, the last coordinate satisfies
   $X_1^{(n)} = \bigoplus_{i=1}^n X_0'^{(i)} = R_1 \sim \mathrm{Bernoulli}(1/2)$ regardless of which
   coordinate $U_1 \in \{1, \ldots, n\}$ was selected. Each subsequent step either leaves the
   tracked bit untouched or overwrites it with an independent uniform bit, so after $n - 1$ shifts to
   coordinate $1$ at time $n$ we have
   $$\mathbb{P}_0\left(X_n^{(1)} = 1\right) = \frac{1}{2} \neq \left[1 - \left(1 - \frac{1}{n}\right)^n\right]\frac{1}{2}$$
   for every $n \ge 2$ (for example, at $n = 2, t = 2$, the true probability is $1 / 2$ whereas the
   stated formula evaluates to $3 / 8$).

3. **Compiling Lean counterexamples**: In `Papers/arxiv_2109_05387/LowerBound.lean`:
   - `Papers.arxiv_2109_05387.shiftRegisterCoordProb_self_first` proves that for every $n > 0$ and every
     initial state $x_0$, $\mathbb{P}_{x_0}(X_n^{(1)} = 1) = 1 / 2$.
   - `Papers.arxiv_2109_05387.shiftRegisterCoordProb_self_first_ne` proves that for every $n \ge 2$,
     `shiftRegisterCoordProb n n 0 ⟨0, _⟩ ≠ (1 - (1 - 1 / n) ^ n) * (1 / 2)` while satisfying all
     original hypotheses ($X_0 = 0$ and $t \le n$ at $t = n$).
   - `Papers.arxiv_2109_05387.shiftRegisterCoordProb_two_two_eq` and
     `Papers.arxiv_2109_05387.shiftRegisterCoordProb_two_two_ne` instantiate the concrete $n = 2, t = 2$
     counterexample (`1 / 2 ≠ 3 / 8`).

4. **Sharp amended theorem and unaffected downstream results**: In
   `Papers/arxiv_2109_05387/LowerBound.lean`:
   - `Papers.arxiv_2109_05387.shiftRegisterCoordProb_zero_first_of_lt` proves the exact formula
     $\mathbb{P}_0(X_t^{(1)} = 1) = [1 - (1 - \frac{1}{n})^t]\frac{1}{2}$ for all $0 < n$ and
     $t < n$, generalized to arbitrary coordinates with $i + t < n$ in
     `Papers.arxiv_2109_05387.shiftRegisterCoordProb_zero_of_add_lt` (alongside the boundary identity
     `Papers.arxiv_2109_05387.shiftRegisterCoordProb_of_add_eq` when $i + t = n$).
   - Lemma 4 (`Papers.arxiv_2109_05387.shiftRegisterWeightMean_zero_eq`) still holds
     unconditionally for **all** $t \le n$ inclusive (without restricting $t < n$), because the
     one-step mean recursion in Equation (23) (`Papers.arxiv_2109_05387.shiftRegisterWeightMean_succ`) up
     to step $n$ only invokes Equation (24) at indices $0, 1, \ldots, n - 1$. All subsequent
     bounds and main theorems hold with zero extra hypotheses.

### 2. Non-Blocking Exposition Typos (No Extra Hypotheses Added)

- **Omitted coordinate $x_n$ in Equation (3)** (`hypercube_revised.tex`, lines 145–146):
  writes $f(x) = (x_2, \ldots, x_{n-1}, \oplus_{i=1}^n x_i)$ instead of
  $(x_2, \ldots, x_n, \oplus_{i=1}^n x_i)$. Resolved canonically via the explicit matrix $A$ in
  Equation (4) (lines 284–289) in `Papers.arxiv_2109_05387.shiftRegisterMatrix` and
  `Papers.arxiv_2109_05387.shiftRegisterMap`.
- **Over-relaxation in Equations (19) and (20)** (`hypercube_revised.tex`,
  lines 490 and 508–516): relaxing the exact line-489 Fourier identity to $h(n, k)$ drops the factor
  $(1 - k / n)^2 = 1 / n^2$ at $k = n - 1$, yielding $\sum_{k=2}^{n-1} h(n, k) \le 2 / n$
  (`Papers.arxiv_2109_05387.sum_binomPowerTerm_le_add_inv`,
  `Papers.arxiv_2109_05387.sum_binomPowerTerm_le_two_div`, which after taking square roots in Lemma 2
  would give $O(1 / \sqrt{n})$ rather than $2 / n$). Bounding the exact line-489 identity directly
  via discrete valley unimodality of $h(n, k)$ gives
  $\sum_{y \neq 0} \widehat{Q_1^{n+1}}(x, y)^2 \le 16 / n^2$
  (`Papers.arxiv_2109_05387.sum_shiftRegisterFourier_succ_sq_le`) and establishes Theorem 1(i)
  ($d_n(n + 1) \le 2 / n$) unconditionally for all $n \ge 5$
  (`Papers.arxiv_2109_05387.shiftRegisterTvProfile_succ_le_of_five_le`) and in fact for all $n \ge 1$
  (`Papers.arxiv_2109_05387.shiftRegisterTvProfile_succ_le`).
- **Constant factor in the proof of Lemma 7 (line 966)**: writes
  $\frac{1}{2}\sum_{i=1}^{2t} 2^2 = 4t$ instead of $\frac{1}{4}\sum_{i=1}^{2t} 2^2 = 2t \le 4t$ when
  applying Efron–Stein / bounded differences. Both the sharper $2t$ bound
  (`Papers.arxiv_2109_05387.shiftRegisterWeightVar_le_two_mul`) and the stated $4t$ bound
  (`Papers.arxiv_2109_05387.shiftRegisterWeightVar_le`) hold unconditionally.
- **Subscript typos in the proof of Theorem 2 (lines 1124, 1135, 1139, 1149, 1155)**:
  minor $m$ vs $n = 2m$ display typos in intermediate coordinate expansions (`Z_1, \ldots, Z_m`,
  `R_n`, `Z_{2n}`, `R_{n+2}`, `(R_1, \ldots, Z_n)^T`); the block matrix $B$, shift vector $\vec{x}$
  (lines 1162–1170), and Theorem 2 hold verbatim in `Papers/arxiv_2109_05387/MiddleChain.lean`.

## Source & Attribution

- **Title**: *Fast mixing of a randomized shift-register Markov chain*
- **Author(s)**: David A. Levin, Chandan Tankala
- **Copyright**: Copyright © 2021 David A. Levin, Chandan Tankala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05387 (`arXiv:2109.05387v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

On the $n$-dimensional hypercube $(\mathbb{Z}/2\mathbb{Z})^n$ (`Fin n → ZMod 2`), let $P$ be the
lazy random walk (`Papers.arxiv_2109_05387.lazyHypercubeMatrix`) and let $\Pi$ be the permutation matrix
(`Papers.arxiv_2109_05387.shiftRegisterPermMatrix`) of the linear shift-register bijection
$f(x_1, \ldots, x_n) = (x_2, \ldots, x_n, x_1 \oplus \cdots \oplus x_n)$
(`Papers.arxiv_2109_05387.shiftRegisterMap`). Composing $P$ with $\Pi$ yields a non-reversible Markov
chain $Q_1 = P \Pi$ (`Papers.arxiv_2109_05387.shiftRegisterChain`) with uniform stationary distribution
`ProbabilityTheory.uniformDist (Fin n → ZMod 2)` that accelerates total-variation mixing from
$\frac{1}{2} n \log n (1 + o(1))$ down to $n$ with a sublinear cut-off window of size at most
$n^{1 / 2 + \delta}$ for every $\delta > 0$ (Theorem 1). On even-dimensional
hypercubes $(\mathbb{Z}/2\mathbb{Z})^{2m}$, a second chain $Q_2$
(`Papers.arxiv_2109_05387.middleShiftRegisterChain`) randomizes only the middle coordinate before applying
$f$ and mixes to exact uniformity in $2m$ steps (Theorem 2).

## Module Structure

- `Papers/arxiv_2109_05387/Defs.lean`: `ZMod 2` Hamming-norm bridges (`hammingNorm_zmod2_eq_sum_ite`,
  `abs_hammingNorm_zmod2_sub_le`), parity-check zero-sum cyclic shift embedding (`zeroSumEmbed`,
  `cyclicShiftSucc`, `zeroSumEmbed_single_one_apply`), shift-register matrix $A$ and map $f$
  (`shiftRegisterMatrix`, `shiftRegisterMap`), Lemma 1 (`shiftRegisterMatrix_pow_succ_eq_one`,
  $A^{n+1} = I$), transition matrices ($P$, $\Pi$, $Q_1$ via `lazyHypercubeMatrix`,
  `shiftRegisterPermMatrix`, `shiftRegisterChain`), stochasticity, uniform stationarity,
  non-reversibility for $n \ge 2$ (`not_isReversibleMeasure_shiftRegisterChain`), strict mixing time
  (`strictMixingTime`, `stdStrictMixingTime`), window cut-off (`HasWindowCutoff`), and
  driving-sequence product measure (`drivingMeasure`, `drivingTrajectory`).
- `Papers/arxiv_2109_05387/UpperBound.lean`: Discrete Walsh–Fourier analysis on `Fin n → ZMod 2`
  reusing `BooleanFunction.zmod2Sign`, `dotProduct` (`⬝ᵥ`), and `BooleanFunction.sum_walshFourier_sq`,
  Lemma 2 (`tvDistVec_shiftRegisterChain_pow_sq_le`), $(n + 1)$-step Fourier product factorization
  (`shiftRegisterFourier_succ_eq`), discrete valley unimodality of $h(n, k)$ (`binomPowerTerm`,
  `binomPowerTerm_le_of_le_of_le_sub`), Lemma 3 (`binomPowerTerm_le_inv_sq`,
  `binomPowerTerm_sub_one_le_inv`), Equation (20)
  (`sum_binomPowerTerm_le_add_inv`, `sum_binomPowerTerm_le_two_div`), $16 / n^2$ squared-Fourier
  bound (`sum_shiftRegisterFourier_succ_sq_le`), and Theorem 1(i) (`shiftRegisterTvProfile_succ_le`,
  `shiftRegisterTvProfile_succ_le_of_five_le`).
- `Papers/arxiv_2109_05387/LowerBound.lean`: Pathwise Hamming-weight step decomposition (Equation (21),
  `hammingNorm_shiftRegisterStep`, `hammingNorm_shiftRegisterTrajectory_succ`), expected Hamming
  weight recursions (`shiftRegisterWeightMean_succ`), sharp repaired coordinate-probability formula
  for $t < n$ (`shiftRegisterCoordProb_zero_first_of_lt`) alongside compiling $t = n$ counterexamples
  (`shiftRegisterCoordProb_self_first_ne`, `shiftRegisterCoordProb_two_two_ne`), Lemma 4
  (`weightMean_recurrence_eq`, `shiftRegisterWeightMean_zero_eq` for all $t \le n$), Lemmas 5 & 6
  (`abs_hammingNorm_shiftRegisterTrajectory_sub_le_of_bit`, `_of_coord`), Lemma 7 via Layer 3
  bounded differences (`variance_hammingNorm_drivingTrajectory_le`, `shiftRegisterWeightVar_le`),
  stationary Hamming-weight moments (`sum_uniformDist_mul_hammingNorm`,
  `sum_uniformDist_mul_hammingNorm_sub_sq`), Chebyshev total-variation lower bound
  (`le_tvDistVec_shiftRegisterChain_pow_zero`), and Theorem 1(ii)
  (`tendsto_tvDistVec_shiftRegisterChain_zero_sub_floor_rpow`,
  `tendsto_shiftRegisterTvProfile_sub_floor_rpow`).
- `Papers/arxiv_2109_05387/MiddleChain.lean`: Middle-coordinate chain $Q_2$ on `Fin (2 * m) → ZMod 2`
  (`middleShiftRegisterChain`), explicit Table 1 verification for $2m = 6$
  (`middleTrajectory_zero_dim_six_table`), $2m$-step affine trajectory representation
  $Z = B R + \vec{x}$ (`middleTransformMatrix`, `middleTrajectory_two_mul_eq`), explicit block
  inverse (`middleTransformInv`), $\det B = 1$ (`det_middleTransformMatrix`), Theorem 2 exact
  $2m$-step uniform mixing (`tvDistVec_middleShiftRegisterChain_pow_two_mul`,
  `maxTvDist_middleShiftRegisterChain_two_mul`), sharp $t < 2m$ lower bound $\ge 1 / 2$
  (`half_le_tvDistVec_middleShiftRegisterChain_pow_of_lt`), and exact mixing times $= 2m$.
- `Papers/arxiv_2109_05387/Cutoff.lean`: Aldous–Diaconis `HasCutoff` at scale $n$
  (`hasCutoff_shiftRegisterTvProfile`), mixing-time upper/lower bounds and $t_{\mathrm{mix}}(\varepsilon) / n \to 1$
  asymptotics (`tendsto_mixingTime_shiftRegisterChain_div`,
  `tendsto_strictMixingTime_shiftRegisterChain_div`), window cut-off (`HasWindowCutoff`) for general
  super-$\sqrt{n}$ windows and $O(n^{1 / 2 + \delta})$ windows (`shiftRegisterCutoffWindow`,
  `shiftRegisterChain_main_cutoff`), and concrete joint instantiation on `Fin 10 → ZMod 2`
  (`shiftRegisterChain_and_middleChain_dim_ten`).

## Layer 1–3 Reuse

Built directly on canonical carriers (`Fin n → ZMod 2`, `Matrix`, `MeasureTheory.Measure.pi`),
Layer 1–2 Hamming & matrix infrastructure (`Mathlib.InformationTheory.Hamming`,
`TauCeti.InformationTheory.Hamming`, `dotProduct`), and Layer 3 `PaperLib` infrastructure:
- `PaperLib.Analysis.BooleanFunction.SpectralDecomposition` (`BooleanFunction.zmod2Sign`,
  `BooleanFunction.dotProductDualEquiv`, `BooleanFunction.walshFourier`,
  `BooleanFunction.sum_walshFourier_sq`).
- `PaperLib.Probability.MarkovChain.GroupActionMixing` & `FiniteMixing` (`IsStochasticMatrix`,
  `IsStationaryMeasure`, `IsReversibleMeasure`, `Matrix.lazyChain`, `uniformDist`, `tvDistVec`,
  `l2Dist`, `Matrix.maxTvDist`, `Matrix.mixingTime`).
- `PaperLib.Probability.MixingCutoff` (`HasCutoff`, `profileMixingTime`,
  `HasCutoff.tendsto_profileMixingTime_div`).
- `PaperLib.Probability.Concentration.BoundedDifferences` (`HasBoundedDifferences`,
  `HasBoundedDifferences.variance_le`).
