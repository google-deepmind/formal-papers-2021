# Dilation Operators in Besov Spaces over Local Fields (`arXiv:2111.10741v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Salman Ashraf and Qaiser Jahan, *Dilation Operators in Besov Spaces over Local Fields* (`arXiv:2111.10741v1`).

## Scope

- **Generality**: All results hold over an arbitrary nonarchimedean local field $K$ (`[Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]`) across the full quasi-Banach parameter range $0 < r, t \le \infty$ and $s > \sigma_r = \max(\frac{1}{r} - 1, 0)$, with a concrete joint non-vacuity witness verified on $\mathbb{Q}_2$.
- **Formalization notes**: Three printed statements in `arXiv:2111.10741v1` contain minor sign/equality/localization discrepancies documented with compiling $\mathbb{Q}_2$ counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2111_10741/Defs.lean) | Valuation, Japanese bracket $\langle \xi \rangle$, fundamental characters $\chi$, $S(K)$, $S'(K)$, $\mathcal{F}$, $\mathcal{F}^{-1}$, $p$-type derivatives/integrals (`Section 2.3`), dyadic partitions $A(\Gamma)$ (`Definition 2.8`), $\Delta_j$ (`Definition 2.9`), $B_{rt}^s(K)$, $S^\Omega(K)$, $L_r^\Omega(K)$, $H^s_2(K)$, $T_k$ (`Eq. (1.5)`) |
| [CosetGeometry.lean](Papers/arxiv_2111_10741/CosetGeometry.lean) | Countable coset enumeration $z^{k,i}$ of $K/\mathfrak{P}^i$, overlap multiplicity bounds, discrete $\ell^r(\ell^t)$ Minkowski inequality, and conductor-$0$ characters on $\mathbb{Q}_p$ |
| [FourierAnalysis.lean](Papers/arxiv_2111_10741/FourierAnalysis.lean) | Fractional ideal Fourier transforms, two-sided Fourier inversion, adjointness, and Plancherel isometry on $S(K)$ |
| [LittlewoodPaley.lean](Papers/arxiv_2111_10741/LittlewoodPaley.lean) | Zero-order $p$-type calculus (`Remark 2.6`), canonical dyadic bounds (`Definition 2.8`), weak-$*$ Littlewood--Paley convergence (`Proposition 2.10`), and $L^p$ scaling |
| [FrequencySeries.lean](Papers/arxiv_2111_10741/FrequencySeries.lean) | Translation covariance, frequency-localized Besov series bound (`Proposition 4.1`), and $\mathbb{Q}_2$ counterexamples for `## Formalization Notes` |
| [SobolevAndBesovEmbedding.lean](Papers/arxiv_2111_10741/SobolevAndBesovEmbedding.lean) | $H^s_2(K)$ characterizations, test-space embedding $S(K) \subset B_{rt}^s(K)$ (`Remark 2.12`), and sharp $H^\sigma_2(K)$ dilation bounds (`Section 3`) |
| [BandLimitedMultiplier.lean](Papers/arxiv_2111_10741/BandLimitedMultiplier.lean) | Zhou--Su band-limited $L^r$ Fourier multiplier inequality (`Theorem 2.1`) |
| [DilationOperator.lean](Papers/arxiv_2111_10741/DilationOperator.lean) | Boundedness of $T_k$ on $B_{rt}^s(K)$ (`Theorem 3.1` and Introduction `Theorem 1.1`) |
| [CosetLocalization.lean](Papers/arxiv_2111_10741/CosetLocalization.lean) | Coset indicator multipliers $\mathbf{1}_{\mathfrak{P}^{k,i}}$, localized pieces $u^j_{k,i}$, support disjointness, and frequency-block $\ell^r(L^r(K))$ localization estimates |
| [LocalizationProperty.lean](Papers/arxiv_2111_10741/LocalizationProperty.lean) | Coset-localization Besov bound (`Eq. (4.7)`), localization theorem in $B_{rt}^s(K)$ (`Theorem 4.1`), and $\mathbb{Q}_2$ non-vacuity witness |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| `Section 2.1` (lines 285--346) | `residueCard`, `localAbs`, `FundamentalChar`, `cosetReps`, `padicUniformizer`, `fundamentalCharPadic` |
| `Section 2.2` (lines 348--378) | `TestSpace`, `fourierTest`, `invFourierTest`, `DistributionSpace`, `fourierDist`, `invFourierDist`, `invFourierTest_fourierTest`, `fourierTest_plancherel` |
| `Section 2.3` (`Remark 2.6`, lines 380--401) | `japaneseBracket`, `HasPTypeDeriv`, `pTypeDeriv`, `HasPTypeIntegral`, `pTypeIntegral`, `pTypeDeriv_zero_eq_self`, `pTypeIntegral_zero_eq_self` |
| `Section 2.4` (`Definition 2.8`, lines 406--443) | `IsAdmissibleDyadic`, `canonicalDyadic`, `canonicalDyadic_scaling`, `hasSum_canonicalDyadic`, `norm_pTypeDeriv_invFourierTest_canonicalDyadic_le` |
| `Section 2.4` (`Definition 2.9`, `Proposition 2.10`, lines 445--497) | `lpProjTest`, `lpProjDist`, `lpProjFn`, `lpProjFn_represents_lpProjDist`, `tendsto_partialSum_lpProjDist` |
| `Section 2.4` (`Definition 2.11`, `Remark 2.12`, `Definition 2.13`, lines 499--541) | `besovENorm`, `MemBesov`, `besovNorm`, `ofLocallyIntegrable_memBesov_of_mem_testSpace`, `BandLimitedTest`, `BandLimitedLr`, `sobolevH2ENorm`, `sobolevH2Norm` |
| `Section 2.4` (`Theorem 2.1`, lines 545--551) | `bandLimited_fourierMultiplier_bound` |
| `Section 1` (`Theorem 1.1`, lines 262--274) & `Section 3` (`Theorem 3.1`, lines 555--674) | `dilateFn`, `dilateTest`, `dilateDist`, `dilationOperator_besovENorm_bound`, `dilationOperator_besovNorm_bound`, `dilationOperator_besovNorm_ofLocallyIntegrable` |
| `Section 4` (`Proposition 4.1`, lines 696--734) | `besov_tsum_bound_of_frequency_localized` |
| `Section 4` (`Theorem 4.1`, lines 676--804) | `cosetLocalize`, `localizedDilatePiece`, `coset_localization_besovENorm_bound`, `localization_property_besovENorm`, `localization_property_unshifted_besovENorm`, `localization_property_besovNorm`, `localization_property_padic_witness` |

## Formalization Notes

During the Lean 4 formalization of Salman Ashraf and Qaiser Jahan, *Dilation Operators in Besov Spaces over Local Fields* (`arXiv:2111.10741v1`, `main.tex`), three discrepancies were identified between printed equations/statements in the preprint and the underlying local-field analysis. Each discrepancy is accompanied by a compiling counterexample on genuine local-field carriers (`Papers/arxiv_2111_10741/FrequencySeries.lean` and `Papers/arxiv_2111_10741/SobolevAndBesovEmbedding.lean`) and the corrected sharp theorem used in the main proofs.

### 1. Pointwise $p$-Type Derivative Bound for Canonical Dyadic Functions (`Section 2.4`, `Definition 2.8`, lines 420 and 442)

- **Printed statement**: In `Definition 2.8` (line 420) and the specialization to the canonical dyadic partition $\{\phi_j\}_{j=0}^\infty = \{\Phi_{\Gamma^0}, \Phi_{\Gamma^j \setminus \Gamma^{j-1}}\}_{j=1}^\infty$ (line 442), the pointwise $s$-order $p$-type derivative bound is printed as
  $$\big|(\widecheck{\phi}_j)^{\langle s \rangle}(x)\big| \le c_s q^{-j + js}, \qquad s \in (0, +\infty),\; j \in \mathbb{N}_0,\; x \in K.$$
- **Note**: For $j \ge 1$, the function $\phi_j = \Phi_{\Gamma^j \setminus \Gamma^{j-1}}$ is supported on the single annulus $\Gamma^j \setminus \Gamma^{j-1}$ where $|\xi|_K = q^j$ (so $\langle \xi \rangle = q^j$) and Haar measure is $q^j - q^{j-1}$. Consequently, at $x = 0$ the $s$-order $p$-type derivative of $\widecheck{\phi}_j$ evaluates to
  $$(\widecheck{\phi}_j)^{\langle s \rangle}(0) = \int_{\Gamma^j \setminus \Gamma^{j-1}} \langle \xi \rangle^s \, d\xi = q^{js}(q^j - q^{j-1}) = (1 - q^{-1}) q^{j(1 + s)},$$
  which grows as $q^{j + js}$ rather than $q^{-j + js}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2111_10741.errata_canonicalDyadic_pTypeDeriv_counterexample` (`Papers/arxiv_2111_10741/FrequencySeries.lean`) exhibits an explicit violation on $\mathbb{Q}_2$ at $s = 1$, $x = 0$, $c_1 = 1$, and every $j \ge 2$ (growing as $2^{2j - 1}$ while $q^{-j + j\cdot 1} = 1$, ruling out any uniform $c_1 > 0$).
  - `Papers.arxiv_2111_10741.norm_pTypeDeriv_invFourierTest_canonicalDyadic_le` (`Papers/arxiv_2111_10741/LittlewoodPaley.lean`) proves the sharp upper bound $|(\widecheck{\phi}_j)^{\langle s \rangle}(x)| \le q^{j + js}$ for all $s \ge 0$, $j \in \mathbb{N}_0$, and $x \in K$.

### 2. Sobolev $H^\sigma_2(K)$ Norms of Dyadic Indicators (`Section 3`, lines 628 and 656; `Section 4`, `Eq. (4.5)`, line 722)

- **Printed statements**:
  1. In `Section 3` (lines 628 and 656), the $H^\sigma_2(K)$ norms of the dilated dyadic indicators for $\sigma > \frac{1}{\min(r, 1)} - \frac{1}{2} > 0$ are stated as exact equalities:
     $$\|\phi_0(\mathfrak{p}^{-k}\cdot) \mid H_2^\sigma\| = q^{k(\sigma - 1/2)}, \qquad \|\phi_1(\mathfrak{p}^{j-k-1}\cdot) \mid H_2^\sigma\| = (q - 1)^{1/2} q^{(k - j + 1)(\sigma - 1/2)}.$$
  2. In `Section 4` (`Eq. (4.5)`, line 722), the proof of `Proposition 4.1` states
     $$\|\phi_k \mid H^\lambda_2\| \le c\,q^{-(k - 1)(\lambda - 1/2)}$$
     for $\lambda - 1/2 > \sigma_r \ge 0$.
- **Note**:
  1. Because the Japanese bracket $\langle \xi \rangle = \max(1, |\xi|_K)$ is truncated below at $1$ on $\mathcal{O}_K = \mathfrak{P}^0$, on the sub-ball $\mathfrak{P}^1 \subset \mathcal{O}_K$ one has $|\mathfrak{p}^{-m}\xi|_K \le q^{m - 1} < q^m$ (so $\langle \mathfrak{p}^{-1}\xi \rangle = 1 < q$ when $m = 1$). Consequently, whenever $k \ge 1$ (respectively $k - j + 1 \ge 1$) and $\sigma > 0$, the `Section 3` expressions are strict upper bounds rather than equalities.
  2. For $k \ge 1$, the Sobolev norm is $\|\phi_k \mid H^\lambda_2\| = \|\langle \cdot \rangle^\lambda \mathcal{F}\phi_k\|_{L^2(K)}$. Since $\phi_k = \mathbf{1}_{\mathfrak{P}^{-k} \setminus \mathfrak{P}^{-(k-1)}}$ has Fourier transform $\mathcal{F}\phi_k = q^k \mathbf{1}_{\mathfrak{P}^k} - q^{k-1} \mathbf{1}_{\mathfrak{P}^{k-1}}$, we have $\operatorname{supp}(\mathcal{F}\phi_k) \subseteq \mathfrak{P}^{k-1} \subseteq \mathcal{O}_K$, where $\langle \xi \rangle = 1$. By Plancherel's theorem,
     $$\|\phi_k \mid H^\lambda_2\| = \|\langle \cdot \rangle^\lambda \mathcal{F}\phi_k\|_{L^2(K)} = \|\mathcal{F}\phi_k\|_{L^2(K)} = \|\phi_k\|_{L^2(K)} = (1 - q^{-1})^{1/2} q^{k/2},$$
     which is independent of $\lambda$ and grows exponentially as $q^{k/2}$ rather than decaying as $q^{-(k - 1)(\lambda - 1/2)}$ for $\lambda > 1/2$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2111_10741.erratum_sobolevH2Norm_dilate_zero_ne` and `Papers.arxiv_2111_10741.erratum_sobolevH2Norm_dilate_succ_ne` (`Papers/arxiv_2111_10741/SobolevAndBesovEmbedding.lean`) prove the strict inequality on every local field $K$ at $k = j = 1$, $\sigma = 1$, while `sobolevH2Norm_dilate_canonicalDyadic_zero_le` and `sobolevH2Norm_dilate_canonicalDyadic_succ_le` prove the sharp upper bounds for all $\sigma \ge 0$, which suffice for `Theorem 3.1`.
  - `Papers.arxiv_2111_10741.errata_canonicalDyadic_sobolevH2_counterexample` (`Papers/arxiv_2111_10741/FrequencySeries.lean`) refutes `Eq. (4.5)` on $\mathbb{Q}_2$ at $\lambda = 1$, $c = 1$, and every $k \ge 2$ (showing growth $\ge 2^{(k-2)/2} \to \infty$ while $2^{-(k-1)/2} \to 0$), while `Papers.arxiv_2111_10741.besov_tsum_bound_of_frequency_localized` (`Papers/arxiv_2111_10741/FrequencySeries.lean`) proves `Proposition 4.1` directly with sharp constant $c = 1$ via frequency-annulus orthogonality $\Delta_k u_k = u_k$.

### 3. Coset Localization in `Theorem 4.1` (`Section 4`, `Eq. (4.2)`, line 689)

- **Printed statement**: In `Section 4` (lines 679--693), `Theorem 4.1` takes a single distribution $f \in S'(K)$ with $\mathrm{supp}\,f \subset \mathfrak{P}^i$, defines $f^j(x) = f(\mathfrak{p}^{-j}(x - z^{k,i}))$ (`Eq. (4.1)`), and states (`Eq. (4.2)`)
  $$\bigg(\sum_{k=0}^\infty \| f^j(x) \mid B^s_{rt}(K) \|^r \bigg)^{1/r} \le c\,j^{1/t} q^{j(s - \frac{1}{r})} \| f \mid B^s_{rt}(K) \|.$$
- **Note**: If $f \ne 0$ is fixed independently of $k$, translation invariance of $B_{rt}^s(K)$ implies $\|f(\mathfrak{p}^{-j}(\cdot - z^{k,i}))\|_{B_{rt}^s(K)} = \|T_j f\|_{B_{rt}^s(K)} > 0$ is constant in $k$, so for $r < \infty$ the $\ell^r$ sum over $k \in \mathbb{N}_0$ diverges to $+\infty$. The proof in `main.tex` (lines 737--800) likewise omits the explicit indicator $\mathbf{1}_{\mathfrak{P}^{k,i}}$ while implicitly invoking disjoint-support localization on line 789 (asserting $\|\Delta_j f(\cdot - z^{k,i}) \mid \ell^r(L^r(K))\| \sim \|\Delta_j f \mid L^r(K)\|$). The intended family consists of the coset-localized pieces $u_{k,i} = \mathbf{1}_{\mathfrak{P}^{k,i}} u$ (supported in $\mathfrak{P}^{k,i} = z^{k,i} + \mathfrak{P}^i$) translated by $-z^{k,i}$ and dilated by $\mathfrak{p}^{-j}$: $u^j_{k,i} = T_j(\tau_{-z^{k,i}}(\mathbf{1}_{\mathfrak{P}^{k,i}} u))$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2111_10741.errata_unlocalized_dilation_series_counterexample` (`Papers/arxiv_2111_10741/FrequencySeries.lean`) proves on $\mathbb{Q}_2$ that for $u_0 = \mathbf{1}_{\mathfrak{P}^0}$, $r = 2$, $t = 2$, $s = 1$, $j = 1$, the $\ell^2_{k \ge 0}$ norm of the unlocalized translate-dilates is $\infty$.
  - `Papers.arxiv_2111_10741.localization_property_besovENorm` and `Papers.arxiv_2111_10741.localization_property_besovNorm` (`Papers/arxiv_2111_10741/LocalizationProperty.lean`) establish the localization inequality for the localized pieces $u^j_{k,i}$.

## Source & Attribution

- **Title**: *Dilation Operators in Besov Spaces over Local Fields*
- **Author(s)**: Salman Ashraf, Qaiser Jahan
- **Copyright**: Copyright © 2021 Salman Ashraf, Qaiser Jahan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10741v1 (`arXiv:2111.10741v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
