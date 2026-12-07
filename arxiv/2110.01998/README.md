# Superlacunar Trigonometric Series and Gaussian Stationary Random Processes (`arXiv:2110.01998`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. R. Formica, E. Ostrovsky, and L. Sirota, *Modulus of continuity for
superlacunar trigonometric series and continuity of Gaussian stationary random processes*, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled preprint `main.tex`
(`arXiv:2110.01998`, Formica, Ostrovsky, and Sirota). Each statement discrepancy is accompanied by
a compiling Lean counterexample on genuine trigonometric or Gaussian series satisfying the standing
hypotheses of the paper (`IsAdmFreqSeq` / `IsStrictFreqSeq`, `IsAbsSummableCoeff`, and `gaussMeasure`).

### 1. Constant, Frequency-Indexing, and Injectivity Discrepancies (Sections 1–2, Fourier Inversion and Equation (9))

**Source location**: `main.tex`, Section 1, lines 114–115 (unnumbered
Fourier inversion), and Section 2, line 179 (Equation `(9)`):
$$c(k) = (2\pi)^{-1} \int_{-\pi}^{\pi} \exp(-i t n(k)) f(t)\,dt,$$
$$|c(k)| \le (4\pi)^{-1} \omega[f](\pi / n(|k|)), \quad |k| \ge 1.$$

**Discrepancies**:
1. **Prefactor $(4\pi)^{-1}$ vs. $1/2$ in Equation (9)**: Even on symmetric frequencies $n(k) = k$ with
   a single mode $f(t) = e^{it}$ ($c(1) = 1$, $c(k) = 0$ for $k \ne 1$), $\omega[f](\delta) \le 2$ for
   every $\delta \ge 0$, so $(4\pi)^{-1} \omega[f](\pi / n(1)) \le (2\pi)^{-1} < 1 = |c(1)|$. The sharp
   half-period Fourier coefficient inequality gives constant $1/2$: shifting by $\pi / |n(k)|$
   negates $e^{i n(k) t}$ and yields $2 |c(k)| \le \omega[f](\pi / |n(k)|)$.
2. **Asymmetric frequencies $n(|k|)$ vs. $|n(k)|$ in Equation (9)**: The standing monotonicity
   assumptions in Section 1 allow $n(k)$ to grow at different rates for $k > 0$ and $k < 0$. If
   $n(k) = k + 99$ for $k \ge 1$ and $n(k) = k$ for $k \le -1$, with $c(-1) = 1$ and all other
   coefficients zero, then $f(t) = e^{-it}$ has $\omega[f](\pi / n(|{-1}|)) = \omega[f](\pi / 100)
   \le \pi / 100$, so $(1/2) \omega[f](\pi / n(|{-1}|)) < 1 = |c(-1)|$.
3. **Boundary case $n(1) = 0$ and non-injectivity under Equation (1)**: Equation `(1)`
   permits $n(1) \ge 0$ and $n(-1) \le 0$. When $n(1) = 0$ and $c(1) = 1$ (with all other
   coefficients zero), $f(t) \equiv 1$ is constant, so $\pi / n(1)$ is undefined and
   $\omega[f](\delta) = 0 < 1 = |c(1)|$ for every $\delta$. Moreover, when $n(1) = 0$ and $n(-1) = 0$
   with $c(1) = 1$ and $c(-1) = -1$ (else $0$), $f \equiv 0$, so the unnumbered Fourier inversion
   formula at lines 114–115 yields $0 \ne 1 = c(1)$. Strengthening Equation (1) to require injectivity
   on $\mathbb{Z} \setminus \{0\}$ and $n(k) \ne 0$ (as in `IsStrictFreqSeq`) prevents both failures.

**Compiling counterexamples (`Papers/arxiv_2110_01998/Basic.lean`)**:
- `Papers.arxiv_2110_01998.counterexample_coeff_constant`: witnesses $|c(1)| > (4\pi)^{-1}
  \omega[f](\pi / n(|1|))$ with $n(k) = k$ (`IsStrictFreqSeq n`) and $c(1) = 1$.
- `Papers.arxiv_2110_01998.counterexample_coeff_asymmetric`: witnesses $|c(-1)| > (1/2)
  \omega[f](\pi / n(|{-1}|))$ and $|c(-1)| > (4\pi)^{-1} \omega[f](\pi / n(|{-1}|))$ with
  $n(k) = k + 99$ ($k \ge 1$), $n(k) = k$ ($k \le -1$) (`IsStrictFreqSeq n`), and $c(-1) = 1$.
- `Papers.arxiv_2110_01998.counterexample_coeff_zero_freq`: witnesses $n(1) = 0$ under
  `IsAdmFreqSeq` with $(1/2)\omega[f](\delta) < |c(1)|$ and $(4\pi)^{-1}\omega[f](\delta) < |c(1)|$
  for all $\delta \in \mathbb{R}$.
- `Papers.arxiv_2110_01998.counterexample_fourierInversion_noninj`: witnesses failure of the
  unnumbered Fourier inversion formula (`main.tex:114-115`) under `IsAdmFreqSeq` when
  $n(1) = n(-1) = 0$.

**Repaired Lean statements (`Papers/arxiv_2110_01998/Basic.lean`)**:
- `Papers.arxiv_2110_01998.inv_two_pi_mul_integral_fourierSeries`: proves Fourier inversion for
  `IsAbsSummableCoeff c` and `Set.InjOn n {k : ℤ | k ≠ 0}`.
- `Papers.arxiv_2110_01998.norm_coeff_le_half_modCont` (and `norm_coeff_le_half_modCont_of_strict`):
  for `IsAbsSummableCoeff c`, `Set.InjOn n {k : ℤ | k ≠ 0}`, `k ≠ 0`, and `n k ≠ 0`,
  $$\|c(k)\| \le \frac{1}{2}\,\omega[f]\!\left(\frac{\pi}{|n(k)|}\right).$$

---

### 2. Frequency Indexing in the Upper Modulus Bound (Section 2, Proposition 2.1)

**Source location**: `main.tex`, Section 2, lines 187–216 (definition of
$\Sigma_1[c, n](N)$ and Proposition 2.1):
$$\Sigma_1[c, n](N) = \|\vec{c}\|_{\ell_1} \sum_{k : |k| \le N} |k|\,|n(|k|)|.$$

**Discrepancy**: Using $|n(|k|)|$ in place of $|n(k)|$ ignores the magnitudes $|n(k)|$ at negative
indices $k < 0$ when $n$ is asymmetric. Take $n(k) = k$ for $k \ge 1$, $n(k) = k - 99$ for
$k \le -1$ (so `IsStrictFreqSeq n` holds and $n(-1) = -100$), and $c(-1) = 1$ (all other
coefficients zero). Then $f(t) = e^{-100 i t}$ has $\omega[f](\pi / 100) = 2$, whereas the sum
with $|n(|k|)|$ at $N = 2$ gives $\Sigma_1^{\text{paper}}(2) = 10$ and $\Sigma_2(2) = 0$, yielding
$\Sigma^{\text{paper}}(\pi / 100) \le (\pi / 100) \cdot 10 < 2 = \omega[f](\pi / 100)$.

**Compiling counterexample (`Papers/arxiv_2110_01998/Basic.lean`)**:
- `Papers.arxiv_2110_01998.counterexample_sigmaBound_asymmetric` (with `sigma1WithPaperAbs` and
  `sigmaBoundWithPaperAbs`).

**Repaired Lean statement (`Papers/arxiv_2110_01998/Basic.lean`)**:
`Papers.arxiv_2110_01998.sigma1` uses $\sum_{0 < |k| \le N} |k|\,|n(k)|$, under which
`Papers.arxiv_2110_01998.modCont_fourierSeries_le_sigmaBound` holds for every
`IsAbsSummableCoeff c`, every frequency sequence `n : ℤ → ℤ`, and every $\delta \ge 0$, and
`tendsto_sigmaBound_nhdsWithin_zero` verifies Remark 2.1.

---

### 3. Divergence of `r(t)` and `ν_Δ(t)` in the Regime `0 < Δ ≤ 1/2` (Section 3, Equations (15)–(16))

**Source location**: `main.tex`, Section 3, lines 335–359 (Equation `(15)`, Equation `(16)`, and
the two sentences immediately following Equation `(16)`):
- Line 340 states $\Delta = \mathrm{const} > 0$ for $\nu_\Delta(t)$ and Equation `(16)` gives
  $r(t) = 2 \sum_{k=1}^{\infty} k^{-2\Delta} \cos(2^{2^k} t)$ as its covariance function.
- Lines 357–358 state that if $\Delta \le 1/2$, $r(t)$ is extremely discontinuous, and if
  $\Delta \le 1$, $\nu(t)$ is also extremely discontinuous a.e.

**Discrepancy**: Because $\sum_{k=1}^{\infty} k^{-2\Delta}$ diverges when $\Delta \le 1/2$, the
process $\nu_\Delta$ in Equation `(15)` does not converge as a random series at $\Delta \le 1/2$:
by the Kolmogorov 0–1 law and characteristic functions, the partial sums of $\nu_\Delta(0)$ (and of
its real analog) diverge almost surely, and the covariance series $r(0)$ diverges to $+\infty$ (with
partial sums unbounded above on every nonempty open interval). Consequently, a well-defined
stationary Gaussian process with covariance $r(t)$ exists for $\Delta > 1/2$, and extreme
discontinuity of sample paths holds in the parameter window $1/2 < \Delta \le 1$.

**Compiling divergence disproofs (`Papers/arxiv_2110_01998/Examples.lean`, `Papers/arxiv_2110_01998/Umbrella.lean`)**:
- `Papers.arxiv_2110_01998.not_summable_cosCovFun_at_zero` and
  `Papers.arxiv_2110_01998.tendsto_superlacunarCovPartialSum_zero_atTop`: prove divergence of the
  covariance series at $t = 0$ to $+\infty$ for $\Delta \le 1/2$.
- `Papers.arxiv_2110_01998.exists_rat_mem_Ioo_unbounded_superlacunarCovPartialSum`: proves
  unboundedness of the covariance partial sums on every nonempty open interval for $\Delta \le 1/2$.
- `Papers.arxiv_2110_01998.ae_not_convergent_nuPartialSum_zero` and
  `Papers.arxiv_2110_01998.ae_not_convergent_realNuPartialSum_zero`: prove almost-sure
  non-convergence of the partial sums of $\nu_\Delta(0)$ and its real analog whenever $\Delta \le 1/2$.

---

### 4. Formalization Notes on Complex vs. Real Gaussian Process Statements (Section 3)

**Source location**: `main.tex`, Section 3, lines 335–353
(Equation `(15)` and Equation `(16)`).

In `main.tex`, Equation `(15)` defines
$$\nu_\Delta(t) = \sum_{|k| \ge 1} |k|^{-\Delta} \kappa_k \exp(i\,\mathrm{sign}(k)\,2^{2^{|k|}} t)$$
(omitting the explicit variable $t$ in the exponent in line 336, which is clear from $\nu(t)$ and
Equation `(16)`) with independent real standard normal $\{\kappa_k\}$. Because $\nu_\Delta(t)$ is
complex-valued with $\overline{\nu_\Delta(t)} = \sum |k|^{-\Delta} \kappa_k \exp(-i\,\mathrm{sign}(k)
2^{2^{|k|}} t)$, its stationary covariation for $\Delta > 1/2$ is
$\mathbb{E}[\nu_\Delta(t+s)\overline{\nu_\Delta(s)}] = 2 \sum_{k=1}^\infty k^{-2\Delta}
\cos(2^{2^k} t)$. Alongside formalizing $\nu_\Delta$ directly as `nuProcess` (`gaussProcess`),
the formalization also provides the real-valued centered stationary Gaussian process
`realGaussProcess` (and `realNuProcess`) defined by
$\sqrt{2}\sum_{k=1}^\infty k^{-\Delta}(\kappa_k \cos(n(k)t) + \kappa_{-k}\sin(n(k)t))$ on the same
probability space, which carries Mathlib's `IsGaussianProcess` predicate and realizes the exact same
covariance `r(t)`, sample-path continuity ($\Delta > 1$), sample-path nowhere continuity / interval
unboundedness ($1/2 < \Delta \le 1$), and arbitrarily rough covariance construction.

## Source & Attribution

- **Title**: *Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian stationary random processes*
- **Author(s)**: M. R. Formica, E. Ostrovsky, L. Sirota
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.01998 (`arXiv:2110.01998v1`); arXiv math.PR (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the definitions, inequalities, examples, and probabilistic
continuity/discontinuity results in `arXiv:2110.01998` (Sections 1–3) in Lean with standard
axioms, using canonical `AddCircle (2 * Real.pi)` Fourier theory, `AddCircle.supModulus`,
`Measure.infinitePi` of `ProbabilityTheory.gaussianReal 0 1`, `ProbabilityTheory.IsGaussianProcess`,
and the Khinchin–Kolmogorov one-series theorem:

- **Section 1 & Section 2 (General Theory)**: Admissible (`IsAdmFreqSeq`), strict (`IsStrictFreqSeq`),
  lacunar (`IsLacunarFreqSeq`), and superlacunar (`IsSuperlacunarFreqSeq`) frequency sequences;
  absolutely convergent trigonometric series `fourierSeries` and `fourierSeriesCircle`; uniform
  modulus of continuity `modCont` and its identification with `AddCircle.supModulus`; the repaired
  Fourier inversion formula `inv_two_pi_mul_integral_fourierSeries`; the repaired coefficient lower
  bound `norm_coeff_le_half_modCont`; the repaired upper modulus bound
  `modCont_fourierSeries_le_sigmaBound` and right-sided limit `tendsto_sigmaBound_nhdsWithin_zero`;
  and compiling counterexamples to the un-repaired source inequalities (`## Formalization Notes`).
- **Section 2 (Examples 2.1 & 2.2)**: Bilateral modulus-of-continuity estimates for the lacunar
  series `lacunarSeries` ($g_\Delta$, lower bound $\asymp |\ln \delta|^{-2\Delta}$ and upper bound
  $\asymp |\ln \delta|^{1 - 2\Delta}$) and the superlacunar series `superlacunarSeries` ($s_\Delta$,
  lower bound $\asymp (\ln |\ln \delta|)^{-2\Delta}$ and upper bound
  $\asymp (\ln |\ln \delta|)^{1 - 2\Delta}$) for all $\Delta > 1/2$ and small $\delta > 0$.
- **Section 3 (Gaussian Processes & Fernique Divergence)**: Canonical i.i.d. standard Gaussian
  sequence space (`gaussMeasure` on `GaussOmega`), complex and real stationary Gaussian processes
  (`gaussProcess`, `realGaussProcess`, `nuProcess`, `realNuProcess`) with exact zero mean and
  stationary cosine covariance `stationaryCosCov` / `superlacunarCov`:
  - $\Delta > 1$: almost-sure uniform convergence, continuity, and $2\pi$-periodicity of sample paths.
  - $1/2 < \Delta \le 1$: almost-sure convergence at every rational, unboundedness on every nonempty
    open interval, and nowhere continuity (`ae_forall_rat_interval_unbounded_nuProcess`,
    `ae_not_continuousOn_nuProcess`, and real counterparts).
  - $\Delta \le 1/2$: as documented in `## Formalization Notes`, the covariance series diverges to
    $+\infty$ at $0$ (`not_summable_cosCovFun_at_zero`, `tendsto_superlacunarCovPartialSum_zero_atTop`)
    and `nuPartialSum Δ 0 N` / `realNuPartialSum Δ 0 N` diverge almost surely
    (`ae_not_convergent_nuPartialSum_zero`, `ae_not_convergent_realNuPartialSum_zero`), so this
    regime is formalized at the partial-sum level (`exists_rat_mem_Ioo_unbounded_superlacunarCovPartialSum`)
    rather than as sample-path discontinuity of a convergent limit process.
  - $\Delta > 1/2$: failure of Fernique's integral condition (`not_ferniqueIntegralFinite_superlacunarCov`).
  - Arbitrarily rough covariances (`exists_superlacunar_realGaussProcess_cov_ge`): for every
    $\Delta > 1$ and every rate $\psi(\delta) \to 0$ as $\delta \to 0^+$, existence of an odd
    superlacunar frequency sequence whose centered stationary real Gaussian process has a.s.
    continuous $2\pi$-periodic paths while its covariance modulus dominates $\psi(\delta)$ near $0$
    and fails Fernique's integral condition.
- **Section 4 (Open Question)**: Section 4 states an open problem (not a theorem) asking whether
  every nontrivial modulus of continuity $\omega$ can be matched up to multiplicative equivalence
  $\omega[r](\delta) \asymp \omega(\delta)$ by the covariance of a continuous stationary Gaussian
  process. As an open question, it is not formalized as an asserted theorem.

## Module Map

| Source section / topic | Lean file | Key declarations |
|:--- |:--- |:--- |
| Umbrella, integrated dichotomy & $\Delta \le 1/2$ series divergence | [Umbrella.lean](Papers/arxiv_2110_01998/Umbrella.lean) | `superlacunar_gaussian_dichotomy`, `ae_not_convergent_nuPartialSum_zero`, `ae_not_convergent_realNuPartialSum_zero` |
| Sec. 1–2 definitions, amended bounds & formalization notes | [Basic.lean](Papers/arxiv_2110_01998/Basic.lean) | `IsAdmFreqSeq`, `IsStrictFreqSeq`, `IsLacunarFreqSeq`, `IsSuperlacunarFreqSeq`, `fourierSeries`, `inv_two_pi_mul_integral_fourierSeries`, `modCont`, `norm_coeff_le_half_modCont`, `sigmaBound`, `modCont_fourierSeries_le_sigmaBound`, `tendsto_sigmaBound_nhdsWithin_zero`, `counterexample_coeff_constant`, `counterexample_coeff_asymmetric`, `counterexample_coeff_zero_freq`, `counterexample_fourierInversion_noninj`, `counterexample_sigmaBound_asymmetric` |
| Sec. 2 Examples 2.1–2.2 & Sec. 3 covariance bounds | [Examples.lean](Papers/arxiv_2110_01998/Examples.lean) | `lacunarSeries`, `exists_lower_modCont_lacunarSeries`, `exists_upper_modCont_lacunarSeries`, `superlacunarSeries`, `exists_lower_modCont_superlacunarSeries`, `exists_upper_modCont_superlacunarSeries`, `cosCovFun`, `superlacunarCosCov`, `exists_lower_modCont_superlacunarCosCov`, `exists_upper_modCont_superlacunarCosCov`, `not_summable_cosCovFun_at_zero`, `exists_rat_mem_Ioo_unbounded_superlacunarCovPartialSum` |
| Sec. 3 canonical Gaussian space | [GaussianSpace.lean](Papers/arxiv_2110_01998/GaussianSpace.lean) | `GaussOmega`, `gaussMeasure`, `kappa`, `symGauss`, `measure_inter_nonneg_tail_ge_half`, `ae_summable_rpow_mul_kappa`, `ae_not_summable_rpow_mul_abs_symGauss`, `gaussProcess`, `realGaussProcess`, `measure_tail_eq_zero_or_one_of_symGauss` |
| Sec. 3 nested-interval cosine phase alignment | [PhaseAlignment.lean](Papers/arxiv_2110_01998/PhaseAlignment.lean) | `superlacunarNatFreq`, `superlacunarFreqReal`, `exists_subinterval_cos_ge_half`, `exists_rat_mem_Ioo_forall_cos_ge_half` |
| Sec. 3 continuity, stationarity & Gaussian law | [GaussianProcess.lean](Papers/arxiv_2110_01998/GaussianProcess.lean) | `ae_continuous_gaussProcess`, `ae_continuous_realGaussProcess`, `ae_periodic_realGaussProcess`, `stationaryCosCov`, `superlacunarCov`, `integral_gaussProcess_mul_star`, `covariance_realGaussProcess`, `isGaussianProcess_realGaussProcess` |
| Sec. 3 Fernique integral failure & rough covariances | [Fernique.lean](Papers/arxiv_2110_01998/Fernique.lean) | `FerniqueIntegralFinite`, `not_ferniqueIntegralFinite_superlacunarCov`, `exists_superlacunar_realGaussProcess_cov_ge` |
| Sec. 3 extreme discontinuity ($1/2 < \Delta \le 1$) | [Discontinuity.lean](Papers/arxiv_2110_01998/Discontinuity.lean) | `superlacunarNuFreq`, `nuProcess`, `realNuProcess`, `ae_tendsto_nuProcess_of_rat`, `ae_forall_rat_interval_unbounded_nuProcess`, `ae_not_continuousOn_nuProcess`, `ae_forall_not_continuousAt_nuProcess`, `ae_forall_rat_interval_unbounded_realNuProcess`, `ae_not_continuousOn_realNuProcess`, `ae_forall_not_continuousAt_realNuProcess` |

See `## Formalization Notes` for verified statement discrepancies and their repairs.
