# A Capacity Region Outer Bound for the Two-User Perturbative Nonlinear Fiber Optical Channel

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **Viswanathan Ramachandran, Astrid Barreiro, Gabriele Liga, and Alex Alvarado**,
*"A Capacity Region Outer Bound for the Two-User Perturbative Nonlinear Fiber Optical Channel"*,
`arXiv:2105.14964v3` (2021), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms.

> **Important Notice — Main Theorem Refuted**: The paper's sole numbered theorem, **Theorem 1**
> (`Capacity_Bounds_WDM.tex:171–179`, `arXiv:2105.14964v3`), is **false as
> stated** under all standing assumptions of Sections II–III (Equations (3)–(6)). This
> formalization proves all sound definitions, algebraic/geometric properties, and valid Appendix A
> converse steps, and provides a formal disproof of Theorem 1 under standard Lean axioms in
> `Papers/arxiv_2105_14964/Theorem1Refutation.lean` (see `## Formalization Notes`).

## Formalization Notes

The notes below record the formal refutation of Theorem 1, three Appendix A derivation notes, and
an algebraic observation on Equation (9) for Viswanathan Ramachandran, Astrid Barreiro, Gabriele
Liga, and Alex Alvarado, *"A Capacity Region Outer Bound for the Two-User Perturbative Nonlinear
Fiber Optical Channel"*, `arXiv:2105.14964v3` (2021).

---

### 1. Section III, Theorem 1 (`Capacity_Bounds_WDM.tex:171–179`, `arXiv:2105.14964v3`) — Refutation of Claimed Capacity Region Outer Bound

#### Source Statement
Theorem 1 (`Capacity_Bounds_WDM.tex:171–179`) states that for the
approximated memoryless two-user WDM channel (Equations (5)–(6), lines 125–126)
$$
\tilde{Y}_k = X_k + g_{(x)} |W_k|^2 X_k + N_k^{(x)}, \qquad
\tilde{Z}_k = W_k + g_{(w)} |X_k|^2 W_k + N_k^{(w)},
$$
with independent i.i.d. circularly symmetric complex Gaussian ASE noise of variance $\sigma^2$ per
real dimension and average transmit power constraints $P_1, P_2$ (Equation (3), line 104), the
capacity region $\mathcal{C}$ is contained in the outer bound region
$\mathcal{R}_{\mathrm{OB}} = \{(R_1, R_2) \mid R_1 \le U_1,\; R_2 \le U_2,\; R_1 + R_2 \le
U_{\mathrm{sum}}\}$ defined by Equations (7)–(9).

#### Discrepancy Analysis
Under the standing hypotheses of Sections II–III (average power constraints of Equation (3) on the
memoryless channel of Equations (5)–(6)), **Theorem 1 is false**: the operational capacity region
$\mathcal{C}(g_{(x)}, g_{(w)}, P_1, P_2, \sigma)$ is **not** contained in
$\mathcal{R}_{\mathrm{OB}}(g_{(x)}, g_{(w)}, P_1, P_2, \sigma)$.

Because Equations (5)–(6) multiply each user's transmitted symbol by the squared amplitude of the
interferer ($1 + g_{(x)} |W_k|^2$ and $1 + g_{(w)} |X_k|^2$) and Equation (3) constrains only the
block-average second moment $\frac{1}{n}\sum_{k=1}^n |X_k|^2 \le P_1$ and
$\frac{1}{n}\sum_{k=1}^n |W_k|^2 \le P_2$ (with no peak-power or fourth-moment restriction), both
transmitters can use synchronized duty-cycled bursting over the first $m = \lfloor n / M \rfloor$
channel uses of each length-$n$ block:
- On active slots ($0 \le k < m$), both users transmit constant-amplitude phase-aligned BPSK
  symbols with $|X_k|^2 = M P_1$ and $|W_k|^2 = M P_2$; on inactive slots ($m \le k < n$), both
  transmit $0$.
- Every codeword strictly satisfies the per-codeword average power constraints
  $\frac{1}{n}\sum_{k=0}^{n-1} |X_k|^2 = \frac{m M}{n} P_1 \le P_1$ and
  $\frac{1}{n}\sum_{k=0}^{n-1} |W_k|^2 = \frac{m M}{n} P_2 \le P_2$.
- Because $|X_k|^2$ and $|W_k|^2$ are constant across all active codewords, cross-user interference
  completely decouples on Equations (5)–(6), yielding two independent linear complex AWGN channels
  with boosted effective gains $\alpha_1 = 1 + g_{(x)} M P_2$ and $\alpha_2 = 1 + g_{(w)} M P_1$.
  Hard-decision slicing along the phase-aligned axis reduces each active slot to a binary symmetric
  channel with crossover probability $\varepsilon_i \le \sigma^2 / (|\alpha_i|^2 M P_i)$.
- Since $|\alpha_i|^2 M P_i$ grows as $\Theta(M^3)$ while the duty-cycle rate $(1/(4M), 1/(4M))$
  decays only as $\Theta(1/M)$ and the paper's outer bounds $U_1, U_2, U_{\mathrm{sum}}$ decay as
  $O(1/\sigma^2)$ at large noise variance $\sigma^2$, choosing $M = \lceil \sigma \rceil$ makes
  $(1/(4M), 1/(4M)) \in \mathcal{C}$ strictly exceed $U_1$, $U_2$, and $U_{\mathrm{sum}}$
  simultaneously for **every** nonzero coupling pair $(g_{(x)}, g_{(w)})$ and positive power pair
  $(P_1, P_2)$ once $\sigma$ is sufficiently large.

This operational failure stems directly from the unstated assumptions in Appendix A (Equations (18)
and (22), analyzed in Sections 2 and 4 below), where the proof substitutes the circular-Gaussian
fourth-moment identity $\mathbb{E}[|W|^4] = 2 P_2^2$ and drops the convexity of time-varying
per-symbol power products.

#### Formal Lean Disproofs (Standard Lean Axioms Only)
All disproof theorems live in `Papers/arxiv_2105_14964/Theorem1Refutation.lean` and depend solely
on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `Papers.arxiv_2105_14964.exists_standing_hypotheses_witness`: standing-hypothesis non-vacuity
  witness at $g_{(x)} = g_{(w)} = i$, $P_1 = P_2 = 1$, $\sigma = 100$.
- `Papers.arxiv_2105_14964.isAchievableRatePair_bursting_bpsk`: operational achievability of
  $(1/(4M), 1/(4M))$ via synchronized bursting constant-amplitude BPSK codes.
- `Papers.arxiv_2105_14964.thm_OBwdm_false_imaginary_xpm`: concrete purely imaginary Kerr XPM
  counterexample ($g_{(x)} = g_{(w)} = i$, $P_1 = P_2 = 1$, $\sigma = 100$, $M = 100$) showing
  $(1/400, 1/400) \in \mathcal{C}$ violates $U_1$, $U_2$, and $U_{\mathrm{sum}}$ simultaneously.
- `Papers.arxiv_2105_14964.thm_OBwdm_false_pos_real_gain`: concrete positive real coupling
  counterexample ($g_{(x)} = g_{(w)} = 1$, $P_1 = P_2 = 1$, $\sigma = 100$, $M = 100$).
- `Papers.arxiv_2105_14964.thm_OBwdm_false`: parametric refutation proving that for every
  $g_{(x)} \ne 0$, $g_{(w)} \ne 0$, $P_1 > 0$, $P_2 > 0$, there exists $\sigma_0 > 0$ such that
  for all $\sigma \ge \sigma_0$ there is $R \in \mathcal{C}$ with $R_1 > U_1$, $R_2 > U_2$,
  $R_1 + R_2 > U_{\mathrm{sum}}$, and $R \notin \mathcal{R}_{\mathrm{OB}}$.
- `Papers.arxiv_2105_14964.not_forall_capacityRegion_subset_outerBoundRegion`: direct negation
  of the universal statement of Theorem 1 under all standing hypotheses.

Downstream results not formalized (depend on Theorem 1): None; Theorem 1 is the sole numbered
theorem of the paper. The Section IV numerical simulation plots (Figures 2–3, using Table I fiber
parameters) compare the algebraic formulas $U_1, U_2, U_{\mathrm{sum}}$ against the linear AWGN
bound and interference-as-noise (IAN) rate; their symbolic definitions, asymptotics, and geometric
properties are formalized in `Papers/arxiv_2105_14964/OuterBoundRegion.lean` without asserting
that $\mathcal{R}_{\mathrm{OB}}$ contains $\mathcal{C}$.

---

### 2. Appendix A, Equation (18) (`Capacity_Bounds_WDM.tex`, lines 273–278, `arXiv:2105.14964v3`)

#### Source Statement
In Appendix A, Equation (18) (`Capacity_Bounds_WDM.tex`, lines 273–278), the single-user converse
derivation bounds the multi-symbol expectation by
$$
\sum_{i=1}^n \mathbb{E}\!\left[\log\left(1 + \frac{(1 + 2 g_{(x)}^R |w|^2 + |g_{(x)}|^2 |w|^4) P_{1i}}{2\sigma^2}\right)\right]
\stackrel{(a)}{\le} n \mathbb{E}\!\left[\log\left(1 + \frac{(1 + 2 g_{(x)}^R |w|^2 + |g_{(x)}|^2 |w|^4) P_1}{2\sigma^2}\right)\right]
\stackrel{(b)}{\le} n \log\left(1 + \frac{(1 + 2 g_{(x)}^R \mathbb{E}[|w|^2] + |g_{(x)}|^2 \mathbb{E}[|w|^4]) P_1}{2\sigma^2}\right)
= n \log\left(1 + \frac{(1 + 2 g_{(x)}^R P_2 + 2 |g_{(x)}|^2 P_2^2) P_1}{2\sigma^2}\right) = n U_1.
$$

#### Discrepancy Analysis
1. **Unstated fourth-moment condition**: Line 277 substitutes $\mathbb{E}[|W|^2] = P_2$ and
   $\mathbb{E}[|W|^4] = 2 P_2^2$, which is the kurtosis relation of a proper circularly symmetric
   complex Gaussian distribution $\mathcal{CN}(0, P_2)$. Equation (3) imposes only the second-moment
   power constraint $\frac{1}{n}\sum_{k=1}^n \mathbb{E}[|W_k|^2] \le P_2$. Super-Gaussian or bursty
   constellations with $\mathbb{E}[|W|^4] > 2 P_2^2$ can make the left-hand side of step (b)
   strictly exceed $U_1$.
2. **Sign of the effective XPM slope under inequality power constraints**: When
   $g_{(x)}^R + |g_{(x)}|^2 P_2 < 0$, the quadratic factor $1 + 2 g_{(x)}^R P + 2 |g_{(x)}|^2 P^2$
   is strictly smaller at $P = P_2$ than at $P = 0$, so an interferer transmitting at power
   $\mathbb{E}[|W|^2] = 0 \le P_2$ yields a rate expression strictly greater than $U_1$.

#### Lean Counterexamples and Conditional Statements
- **Fourth-moment counterexample**:
  `Papers.arxiv_2105_14964.errata_eq18_fourth_moment_counterexample` in
  `Papers/arxiv_2105_14964/JensenAveraging.lean` ($g_{(x)} = 1$, $P_1 = 1/50$, $P_2 = 1$,
  $\sigma = 1$, $w_1 = 2$ with probability $1/4$ and $w_2 = 0$ with probability $3/4$).
- **Negative-slope counterexample**:
  `Papers.arxiv_2105_14964.errata_eq18_neg_gain_zero_interferer_counterexample` in
  `Papers/arxiv_2105_14964/JensenAveraging.lean` ($g_{(x)} = -1/2$, $P_1 = 2$, $P_2 = 1$,
  $\sigma = 1$, $w = 0$).
- **Conditional averaging bounds and arbitrary-moment repair**:
  `Papers.arxiv_2105_14964.expect_logb_effectiveGain_le_outerBoundU1`,
  `Papers.arxiv_2105_14964.expect_logb_effectiveGain_le_outerBoundU1_of_moments`,
  `Papers.arxiv_2105_14964.sum_expect_logb_effectiveGain_le_mul_outerBoundU1`, and
  `Papers.arxiv_2105_14964.general_moment_outer_bound_wdm` in
  `Papers/arxiv_2105_14964/JensenAveraging.lean`.

---

### 3. Appendix A, Equation (21) (`Capacity_Bounds_WDM.tex`, lines 290–294, `arXiv:2105.14964v3`)

#### Source Statement
In Appendix A, Equation (21) (lines 290–294), the 4D joint covariance
determinant is written as
$$
\det(\mathrm{cov}(\tilde{Y}_i^R, \tilde{Y}_i^I, \tilde{Z}_i^R, \tilde{Z}_i^I))
\le \left(\frac{\mathrm{var}(\tilde{Y}_i^R) + \mathrm{var}(\tilde{Y}_i^I) + \mathrm{var}(\tilde{Z}_i^R) + \mathrm{var}(\tilde{Z}_i^I)}{4}\right)^4
= \left(\sigma^2 + \frac{1}{4}\Big((1 + 2 g_x^R P_{2i} + 4 |g_x|^2 P_{2i}^2) P_{1i} + (1 + 2 g_w^R P_{1i} + 4 |g_w|^2 P_{1i}^2) P_{2i}\Big)\right)^4.
$$

#### Discrepancy Analysis
Under the circularly symmetric Gaussian fourth-moment relation $\mathbb{E}[|W_i|^4] = 2 P_{2i}^2$
and $\mathbb{E}[|X_i|^4] = 2 P_{1i}^2$ used in Equations (18) and (20) (lines 277 and 286), the
exact quarter-trace has coefficient $2$ on $|g_x|^2 P_{2i}^2$ and $|g_w|^2 P_{1i}^2$
(`quadGainFactor2`), rather than coefficient $4$ (`quadGainFactor4`). The final step in line 293
therefore holds as a strict upper bound ($<$) rather than an equality ($=$) whenever
$P_{1i}, P_{2i} > 0$ and $g_x \ne 0 \vee g_w \ne 0$.

#### Lean Strict Inequality and Sharper Bound
- `Papers.arxiv_2105_14964.errata_eq21_strict_inequality` in
  `Papers/arxiv_2105_14964/CovarianceBounds.lean` proves the strict inequality between the
  `quadGainFactor2` and `quadGainFactor4` fourth powers.
- `Papers.arxiv_2105_14964.det_jointCov_le_quadGainFactor2_pow_four`,
  `Papers.arxiv_2105_14964.det_jointCov_le_quadGainFactor4_of_quadGainFactor2`, and
  `Papers.arxiv_2105_14964.half_logb_det_div_gaussianNoiseCov4D_le_quadGainFactor2` in
  `Papers/arxiv_2105_14964/CovarianceBounds.lean`, together with
  `Papers.arxiv_2105_14964.sharperSumBound_lt_outerBoundUSum` in
  `Papers/arxiv_2105_14964/OuterBoundRegion.lean`, formalize both the sharp coefficient-$2$ bound
  and its relaxation to coefficient $4$.

---

### 4. Appendix A, Equation (22) (`Capacity_Bounds_WDM.tex`, lines 296–301, `arXiv:2105.14964v3`)

#### Source Statement
In Appendix A, Equation (22) (`Capacity_Bounds_WDM.tex`, lines 296–301), the multi-symbol sum-rate
bound is single-letterized across $i \in \{1, \dots, n\}$ as
$$
\sum_{i=1}^n 2\log\!\left(1 + \frac{1}{4\sigma^2}\Big((1 + 2 g_x^R P_{2i} + 4 |g_x|^2 P_{2i}^2) P_{1i} + (1 + 2 g_w^R P_{1i} + 4 |g_w|^2 P_{1i}^2) P_{2i}\Big)\right)
\le 2n\log\!\left(1 + \frac{1}{4\sigma^2}\Big((1 + 2 g_x^R P_2 + 4 |g_x|^2 P_2^2) P_1 + (1 + 2 g_w^R P_1 + 4 |g_w|^2 P_1^2) P_2\Big)\right) = n U_{\mathrm{sum}}.
$$

#### Discrepancy Analysis
Because $(P_1, P_2) \mapsto P_2^2 P_1$ is convex along the positive diagonal ray, concentrating
both users' symbol energy on the same time slots under the average power constraints
$\frac{1}{n}\sum_{i=1}^n P_{1i} \le P_1$ and $\frac{1}{n}\sum_{i=1}^n P_{2i} \le P_2$ makes the
left-hand side of Equation (22) strictly exceed $n U_{\mathrm{sum}}$.

#### Lean Counterexample and Amended Statements
- **Time-varying symbol-power counterexample**:
  `Papers.arxiv_2105_14964.errata_eq22_time_varying_power_counterexample` in
  `Papers/arxiv_2105_14964/JensenAveraging.lean` ($n = 2$, $g_{(x)} = g_{(w)} = 1$,
  $P_1 = P_2 = \sigma = 1$, $(P_{1,0}, P_{2,0}) = (2, 2)$, $(P_{1,1}, P_{2,1}) = (0, 0)$),
  yielding $2 \log_2(22) > 2 U_{\mathrm{sum}} = 2 \log_2(81/4)$.
- **Conditional and arbitrary-moment statements**:
  `Papers.arxiv_2105_14964.sum_two_logb_quadGainFactor4_le_mul_outerBoundUSum`,
  `Papers.arxiv_2105_14964.sum_two_logb_quadGainFactor4_le_mul_outerBoundUSum_of_le`, and
  `Papers.arxiv_2105_14964.general_moment_outer_bound_wdm` in
  `Papers/arxiv_2105_14964/JensenAveraging.lean`.

---

### 5. Section III, Equation (9) (`Capacity_Bounds_WDM.tex:176–178`, `arXiv:2105.14964v3`) — Algebraic Redundancy of the Sum-Rate Inequality

#### Observation
In Theorem 1 (Equations (7)–(9)), the AM–GM inequality implies
$\frac{2^{U_1} + 2^{U_2}}{2} \ge 2^{(U_1 + U_2)/2}$, and the additional nonnegative term
$\frac{|g_{(x)}|^2 P_2^2 P_1 + |g_{(w)}|^2 P_1^2 P_2}{2\sigma^2}$ in Equation (9) further increases
the argument of the logarithm. Consequently, $U_1 + U_2 \le U_{\mathrm{sum}}$ holds throughout the
parameter domain (strictly whenever $P_1, P_2 > 0$ and $g_{(x)} \ne 0 \vee g_{(w)} \ne 0$), so on
the nonnegative quadrant the sum-rate constraint $R_1 + R_2 \le U_{\mathrm{sum}}$ is algebraically
redundant over the box constraints $R_1 \le U_1$ and $R_2 \le U_2$.

#### Lean Verification
- `Papers.arxiv_2105_14964.outerBoundU1_add_outerBoundU2_lt_outerBoundUSum` and
  `Papers.arxiv_2105_14964.nonnegOuterBoundRegion_eq_linearBoxRegion` in
  `Papers/arxiv_2105_14964/OuterBoundRegion.lean`.

## Source & Attribution

- **Title**: *A Capacity Region Outer Bound for the Two-User Perturbative Nonlinear Fiber Optical Channel*
- **Author(s)**: Viswanathan Ramachandran, Astrid Barreiro, Gabriele Liga, Alex Alvarado
- **Copyright**: Copyright © 2021 Viswanathan Ramachandran, Astrid Barreiro, Gabriele Liga, Alex Alvarado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14964 (`arXiv:2105.14964v3`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization uses standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
custom axioms, and covers all sound mathematical definitions, valid converse
steps, analytical comparisons, and refutation/formalization notes proofs for `arXiv:2105.14964v3`:

- **Section II (Channel Model) & Section III (Memoryless Channel)**:
  First-order regular perturbative discrete-time two-user WDM channel outputs
  `perturbativeOutputY` and `perturbativeOutputZ` (Equations (1)–(2)), per-symbol and block-average
  power constraints `symbolPower`, `blockAvgPower`, and `HasBlockPowerConstraint` (Equation (3)),
  the memoryless zero-lag XPM approximation `memlessOutputY` and `memlessOutputZ` (Equations
  (5)–(6)) proved to equal the singleton lag `{(0, 0, 0)}` restriction of the perturbative model,
  real/imaginary coordinate expansions (Equations (13)–(16)), and 2D/4D real Euclidean vector
  representations (`ChannelModel.lean`).
- **Block Codes, ASE Noise Law, and Operational Capacity Region (Figure 1, Equations (3)–(4))**:
  Two-user interference channel block codes `TwoUserBlockCode`, strict per-codeword average power
  constraints `CodeSatisfiesPerCodewordPower`, error events and probabilities `blockErrorProb`,
  `user1ErrorProb`, `user2ErrorProb`, the Fano remainder `fanoEpsilon`, circularly symmetric
  complex Gaussian ASE noise `complexGaussianNoise` and `blockNoiseLaw`, operational codeword and
  average block error probabilities `memlessCodewordError` and `memlessAvgBlockError`, achievable
  rate pairs `IsAchievableRatePair`, and the operational capacity region `capacityRegion`
  (`CodingModel.lean`).
- **Outer Bound Formulas & Section IV Analytical Comparisons (Equations (7)–(9), Figures 2–3)**:
  Quadratic amplification factors `quadGainFactor2` and `quadGainFactor4`, rate expressions
  `outerBoundU1` ($U_1$), `outerBoundU2` ($U_2$), and `outerBoundUSum` ($U_{\mathrm{sum}}$),
  closed convex rate region `outerBoundRegion` and `nonnegOuterBoundRegion` (with algebraic
  redundancy of Equation (9) proved in `outerBoundU1_add_outerBoundU2_lt_outerBoundUSum` and
  `nonnegOuterBoundRegion_eq_linearBoxRegion`), sharper circular-Gaussian sum-rate formula
  `sharperSumBound`, Yousefi–Kramer linear AWGN bound `linearAwgnBound`, memoryless
  interference-as-noise rate `interferenceAsNoiseRate`, high-power asymptotics
  (`tendsto_outerBoundU1_symmetric_atTop`, `tendsto_interferenceAsNoiseRate_symmetric_zero`), and
  symbolic parameterized pentagonal/box/excluded-region geometry (`OuterBoundRegion.lean`).
  Empirical numerical fiber simulation curves (Table I link parameters and numerical plot values
  in Figures 2–3) are outside the deductive theorem scope.
- **Appendix A Valid Converse Steps & Covariance Determinant Bounds (Equations (10)–(17), (19), (21))**:
  Message-interferer independence and mutual information decompositions, base-2 Fano remainder
  bounds, conditional data-processing inequality, and 2D/4D isotropic Gaussian maximum differential
  entropy bounds (`ConverseSteps.lean`); 2D rotational cross-covariance cancellation, 2D
  conditional and 4D joint PSD determinant-trace AM-GM inequalities, log-determinant SNR bounds,
  and the Equation (21) strict inequality `errata_eq21_strict_inequality`
  (`CovarianceBounds.lean`).
- **Appendix A Jensen Averaging, Arbitrary-Moment Repair & Step Counterexamples (Equations (18), (20), (22))**:
  Concavity and finite-sum/expectation Jensen inequalities for $\log_2(1 + u)$, single-user and
  sum-rate averaging bounds under explicit moment and power hypotheses, the unconditional
  arbitrary-moment multi-letter bound `general_moment_outer_bound_wdm`, and step-level
  counterexamples `errata_eq18_fourth_moment_counterexample`,
  `errata_eq18_neg_gain_zero_interferer_counterexample`, and
  `errata_eq22_time_varying_power_counterexample` (`JensenAveraging.lean`).
- **Operational Refutation of Theorem 1**:
  Synchronized bursting constant-amplitude BPSK achievability via reduction to parallel binary
  symmetric channels (`isAchievableRatePair_bursting_bpsk`), standing-hypothesis non-vacuity
  (`exists_standing_hypotheses_witness`), and concrete/parametric refutations of Theorem 1
  (`thm_OBwdm_false_imaginary_xpm`, `thm_OBwdm_false_pos_real_gain`, `thm_OBwdm_false`,
  `not_forall_capacityRegion_subset_outerBoundRegion`) (`Theorem1Refutation.lean`).

## Section-to-Module Mapping

| Source Location (`arXiv:2105.14964v3`) | Mathematical Content | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II, Eqs. (1)–(3); Section III, Eqs. (5)–(6); App. A, Eqs. (13)–(16) | Perturbative and memoryless WDM channels, power definitions, coordinate expansions, 2D/4D Euclidean vectors | `Papers/arxiv_2105_14964/ChannelModel.lean` | `perturbativeOutputY`, `perturbativeOutputZ`, `symbolPower`, `blockAvgPower`, `HasBlockPowerConstraint`, `memlessOutputY`, `memlessOutputZ`, `effectiveGainSq` |
| Section II, Eq. (3); Section III, Fig. 1, Eq. (4) | Interference channel block codes, per-codeword power constraint, complex Gaussian ASE noise, operational capacity region | `Papers/arxiv_2105_14964/CodingModel.lean` | `TwoUserBlockCode`, `CodeSatisfiesPerCodewordPower`, `blockErrorProb`, `fanoEpsilon`, `complexGaussianNoise`, `blockNoiseLaw`, `IsAchievableRatePair`, `capacityRegion` |
| Section III, Eqs. (7)–(9); Section IV, Figs. 2–3 | Outer bound expressions $U_1, U_2, U_{\mathrm{sum}}$, rate region, sum-rate redundancy, sharper sum bound, linear AWGN bound, IAN rate, asymptotics, symbolic region geometry | `Papers/arxiv_2105_14964/OuterBoundRegion.lean` | `quadGainFactor2`, `quadGainFactor4`, `outerBoundU1`, `outerBoundU2`, `outerBoundUSum`, `outerBoundRegion`, `outerBoundU1_add_outerBoundU2_lt_outerBoundUSum`, `sharperSumBound`, `linearAwgnBound`, `interferenceAsNoiseRate`, `excludedRegions_geometry` |
| Appendix A, Eqs. (10)–(12) | Entropy and conditional mutual information steps, base-2 Fano bounds, data processing, 2D/4D Gaussian maximum differential entropy | `Papers/arxiv_2105_14964/ConverseSteps.lean` | `fano_remainder_le_mul_fanoEpsilon`, `condMutualInfoRVReal_comp_encoder_le`, `gaussianNoiseLaw2D`, `gaussianNoiseLaw4D`, `toReal_multivariateDiffEntropy_sub_gaussianNoiseLaw2D_div_log_two_le`, `toReal_multivariateDiffEntropy_sub_gaussianNoiseLaw4D_div_log_two_le` |
| Appendix A, Eqs. (17), (19), (21) | 2D trace-variance cancellation, 2D/4D PSD determinant-trace AM-GM bounds, log-determinant SNR bounds, Eq. (21) strict inequality | `Papers/arxiv_2105_14964/CovarianceBounds.lean` | `variance_condOutputYRe_add_condOutputYIm`, `det_covMatrix_condOutputY_le`, `half_logb_det_div_gaussianNoiseCov2D_le`, `det_jointCov_le_quadGainFactor4_pow_four`, `half_logb_det_div_gaussianNoiseCov4D_le`, `errata_eq21_strict_inequality` |
| Appendix A, Eqs. (18), (20), (22) | Concavity and Jensen inequalities for $\log_2(1+u)$, conditional averaging bounds, general arbitrary-moment repair, step counterexamples | `Papers/arxiv_2105_14964/JensenAveraging.lean` | `concaveOn_logb_one_add`, `sum_logb_one_add_le`, `integral_logb_one_add_le`, `sum_expect_logb_effectiveGain_le_mul_outerBoundU1`, `general_moment_outer_bound_wdm`, `errata_eq18_fourth_moment_counterexample`, `errata_eq22_time_varying_power_counterexample` |
| Section III, Theorem 1 | Formal refutation of Theorem 1 via bursting constant-amplitude BPSK codes, plus standing-hypothesis non-vacuity witness | `Papers/arxiv_2105_14964/Theorem1Refutation.lean` | `exists_standing_hypotheses_witness`, `isAchievableRatePair_bursting_bpsk`, `thm_OBwdm_false_imaginary_xpm`, `thm_OBwdm_false_pos_real_gain`, `thm_OBwdm_false`, `not_forall_capacityRegion_subset_outerBoundRegion` |
