# Formalization of `arXiv:2109.11825`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Karlheinz Gröchenig and Joaquim Ortega-Cerdà, *Marcinkiewicz-Zygmund Inequalities for Polynomials in Fock Space* (`arXiv:2109.11825`, `mz-fock-final.tex`).

The five statement discrepancies found in the compiled source text are documented below with exact source locations, counterexample explanations, compiling Lean counterexamples, and repaired formal statements. Minor proof-display typos that do not affect the qualitative theorem statements are also noted for traceability.

---

### Discrepancy 1 — `erf` instead of `erfc` in Proposition `asympt1` (ii)

1. **Source location**: `mz-fock-final.tex`, lines 481–482 (``, item (ii)).
2. **Counterexample explanation**: The statement asserts that for every $\tau > 0$, one may take $C(\tau) = \frac{1}{4}\mathrm{erf}(\tau/\sqrt{2})$ in
   $$\frac{\Gamma(n + 1, n + \sqrt{n}\tau)}{n!} \ge C(\tau) \qquad \forall n \ge n_0.$$
   As $\tau \to \infty$, $\frac{1}{4}\mathrm{erf}(\tau/\sqrt{2}) \to \frac{1}{4}$ whereas $Q(n + 1, n + \sqrt{n}\tau) \le e^{-\tau^2/4}$ whenever $\tau \le \sqrt{n}$. Taking $\tau = 6$ gives, for every $n \ge 36$, $Q(n + 1, n + 6\sqrt{n}) \le e^{-9} < \frac{1}{512} < \frac{1}{12} < \frac{1}{4}\mathrm{erf}(3\sqrt{2})$. (The paper's own proof on lines 517–518 uses $\mathrm{erfc}$, not $\mathrm{erf}$.)
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_11825.not_exists_quarter_erf_le_upperIncompleteGamma_div_factorial` (`Papers/arxiv_2109_11825/FockPolynomials.lean`), plus the concrete single-point witness `Real.regularizedUpperGamma_add_sqrt_mul_lt_quarter_erf_witness` (`PaperLib/Analysis/SpecialFunctions/UpperGammaAsymptotics.lean`).
4. **Formalized statement**:
   - `Papers.arxiv_2109_11825.quarter_erfc_le_upperIncompleteGamma_div_factorial` (`Papers/arxiv_2109_11825/FockPolynomials.lean`) and `Real.quarter_erfc_le_regularizedUpperGamma` (`PaperLib/Analysis/SpecialFunctions/UpperGammaAsymptotics.lean`), proving $\frac{1}{4}\mathrm{erfc}(\tau/\sqrt{2}) \le \Gamma(n+1, n + \sqrt{n}\tau)/n!$ for all $n \in \mathbb{N}$ and all $\tau \in \mathbb{R}$.

---

### Discrepancy 2 — Negative upper bound in asymptotic remainder estimate `eq:w12`

1. **Source location**: `mz-fock-final.tex`, lines 459–464 (``).
2. **Counterexample explanation**: Equation `\eqref{eq:w12}` states
   $$\left|\frac{\Gamma(a, a + \tau\sqrt{a})}{\Gamma(a)} - \frac{1}{2}\mathrm{erfc}\!\left(\frac{\tau}{\sqrt{2}}\right)\right| \le \frac{\tau^2 - 1}{3} e^{-\tau^2/2} \frac{1}{\sqrt{2\pi a}}.$$
   For $0 < \tau < 1$ (e.g. $a = 1$, $\tau = 1/2$), the factor $\tau^2 - 1 = -3/4 < 0$ makes the right-hand side strictly negative while the left-hand side is an absolute value ($\ge 0$).
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_11825.eq_w12_counterexample` (`Papers/arxiv_2109_11825/FockPolynomials.lean`), proving strict violation at $a = 1$, $\tau = 1/2$.
4. **Amended approach**:
   - The downstream uses of `\eqref{eq:w12}` in Proposition `` (i)–(ii) are proved directly via Chernoff and Gaussian integral estimates in `PaperLib/Analysis/SpecialFunctions/UpperGammaAsymptotics.lean` (`Real.exists_tau_regularizedUpperGamma_lt`, `Real.quarter_erfc_le_regularizedUpperGamma`) and bridged in `Papers/arxiv_2109_11825/FockPolynomials.lean`.

---

### Discrepancy 3 — Un-subsequenced multiplicity limit `eq:fin1` for weak limits

1. **Source location**: `mz-fock-final.tex`, lines 1108–1116 (``).
2. **Counterexample explanation**: The paper states that if $\Lambda_n \to \Lambda$ weakly and every $\Lambda_n$ is a union of at most $K$ $\delta$-separated sets, then for every compact disk $B$,
   $$\sum_{\lambda \in \Lambda_n \cap B} \frac{|f(\lambda)|^2}{k(\lambda, \lambda)} \to \sum_{\lambda \in \Lambda \cap B} \frac{|f(\lambda)|^2}{k(\lambda, \lambda)} m(\lambda)$$
   with multiplicities $m(\lambda) \in \{1, \dots, K\}$. Without passing to a subsequence (and avoiding $\Lambda \cap \partial B$), the limit need not exist because the number of points coalescing onto $\lambda \in \Lambda$ can oscillate with $n$. Specifically, let $\Lambda_n = \{0, (n+1)^{-1}\}$ for even $n$ and $\Lambda_n = \{0\}$ for odd $n$. Then $\Lambda_n \to \{0\}$ weakly and every $\Lambda_n$ is a union of $2$ $1$-uniformly discrete singletons, yet $\sum_{\lambda \in \Lambda_n \cap \overline{B}_1} 1$ alternates between $2$ and $1$ and does not converge.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_11825.isWeakLimit_erratumSeq_and_not_tendsto_sum` (`Papers/arxiv_2109_11825/WeakLimit.lean`).
4. **Amended theorems**:
   - Subsequential exact multiplicity limit (when $\Lambda \cap \partial B = \emptyset$): `Papers.arxiv_2109_11825.IsWeakLimit.exists_subseq_tendsto_sum_mul_multiplicity` (`Papers/arxiv_2109_11825/WeakLimit.lean`).
   - Full-sequence upper bound (sufficient for Theorem `` without subsequence extraction or boundary avoidance): `Papers.arxiv_2109_11825.IsWeakLimit.eventually_sum_le_of_finite_union_uniformlyDiscrete` (`Papers/arxiv_2109_11825/WeakLimit.lean`).

---

### Discrepancy 4 — Missing square on $\|f\|_2$ in Gabor subspace frame lower bounds (and Fock sampling display)

1. **Source location**: `mz-fock-final.tex`, lines 128, 292, and 1609 (also lines 816, 1128, and 1486–1488).
2. **Counterexample explanation**: The Section 1 and Section 7 Gabor subspace frame theorems print the lower bound as
   $$A \|f\|_2 \le \sum_{\lambda \in \Lambda : \pi |\lambda|^2 \le n + \sqrt{n}\tau} |\langle f, \phi_\lambda \rangle|^2 \le B \|f\|_2^2 \qquad \forall f \in V_n.$$
   The literal linear-norm inequality $A \|f\|_2 \le \sum |\langle f, \phi_\lambda\rangle|^2$ is false for every $A > 0$ and every finite index set $S \subseteq \mathbb{C}$: taking $f = c h_0 \in V_0$ with small $c > 0$ makes the LHS scale as $A c$ while the RHS scales as $O(c^2)$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_11825.not_linear_norm_lower_bound_gabor_subspace` (`Papers/arxiv_2109_11825/GaborHermite.lean`).
4. **Amended theorems**:
   - `Papers.arxiv_2109_11825.exists_tau_gaborGaussianAtom_subspace_frame_of_isSamplingSet`, `Papers.arxiv_2109_11825.exists_tau_isHilbertFrame_orthogonalProjection_gaborGaussianAtom`, `Papers.arxiv_2109_11825.exists_tau_gaborTimeFreqAtom_subspace_frame_of_isSamplingSet`, and `Papers.arxiv_2109_11825.exists_tau_isHilbertFrame_orthogonalProjection_gaborTimeFreqAtom` (`Papers/arxiv_2109_11825/GaborHermite.lean`), proving the homogeneous quadratic frame bounds $(A/2)\|f\|_2^2 \le \sum |\langle f, \phi_\lambda\rangle|^2 \le B\|f\|_2^2$.

---

### Discrepancy 5 — Missing degree threshold $n \ge n_0$ in Gabor subspace frame theorems

1. **Source location**: `mz-fock-final.tex`, lines 285–296 (Section 1 theorem) and lines 1602–1619 (Section 7 theorem).
2. **Counterexample explanation**: Both Gabor subspace frame theorems assert that for any sampling set $\Lambda$ for $\mathcal{F}^2$ and large $\tau > 0$, the truncated set $\{\lambda \in \Lambda : \pi|\lambda|^2 \le n + \sqrt{n}\tau\}$ is a frame for $V_n = \mathrm{span}\{h_k : 0 \le k \le n\}$ with uniform bounds $A, B > 0$, with no lower threshold $n \ge n_0$. Since sampling sets for $\mathcal{F}^2$ are translation-invariant, shifting a supercritical lattice $\frac{1}{2}(\mathbb{Z} + i\mathbb{Z})$ by $1/4$ produces an $(A, B)$-sampling set $\Lambda$ with $0 \notin \Lambda$. For $n = 0$, $\{\lambda \in \Lambda : \pi|\lambda|^2 \le 0 + \sqrt{0}\,\tau\} = \Lambda \cap \{0\} = \emptyset$, so $\sum_{\lambda} |\langle h_0, \phi_\lambda \rangle|^2 = 0 < A' \|h_0\|_2^2 = A'$ for every $A' > 0$ and every $\tau \in \mathbb{R}$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2109_11825.exists_isSamplingSet_not_gabor_subspace_frame_zero` (`Papers/arxiv_2109_11825/GaborHermite.lean`), proving failure of the lower bound on `hermiteSubspacePi 0` for both `gaborGaussianAtom` and `gaborTimeFreqAtom`.
4. **Amended theorems**:
   - `Papers.arxiv_2109_11825.exists_tau_gaborGaussianAtom_subspace_frame_of_isSamplingSet`, `Papers.arxiv_2109_11825.exists_tau_isHilbertFrame_orthogonalProjection_gaborGaussianAtom`, `Papers.arxiv_2109_11825.exists_tau_gaborTimeFreqAtom_subspace_frame_of_isSamplingSet`, and `Papers.arxiv_2109_11825.exists_tau_isHilbertFrame_orthogonalProjection_gaborTimeFreqAtom` (`Papers/arxiv_2109_11825/GaborHermite.lean`), each establishing `∃ n₀ : ℕ, ∀ n ≥ n₀` with uniform frame bounds `(A / 2, B)`.

---

### Minor Normalization / Proof-Display Corrections

The following minor typographical items in proofs or normalization conventions did not affect the qualitative main theorem statements, and were resolved directly in the corresponding Lean modules:

- **Section 4 `` (lines 732–739)**: Disjoint open disks around a $\delta$-separated set have radius $\delta/2$, giving constant $c_{\delta/2} = e^{\pi(\delta/2)^2}/(\pi(\delta/2)^2)$ and sharper exterior radius $R - \delta/2$ (which implies the stated $R - \delta$ tail bound by monotonicity; formalized in `Papers/arxiv_2109_11825/SamplingToMZ.lean`).
- **Section 5 proof of `` (ii) (lines 1033, 1046–1047)**: The display $|\Gamma(n+1, \pi \bar z \lambda)|^2 / n! \ge 1/4$ omits the square on $n!$, and establishing $|\Gamma(n+1, \pi\bar z\lambda)/n!| \ge 1/2$ uses $Q(n+1, \pi|z|^2) \to 1$ on $\pi|z|^2 \le n(1-\varepsilon)$ via Proposition `` (iii) rather than only $Q \ge 1/2$.
- **Section 5 proof of `` (lines 1232, 1261–1272)**: Line 1232 cites `Lemma~\ref{distr}(ii)` for the exterior count from item (i), and lines 1261–1272 drop the factor of $2$ on $A_n$ from `\eqref{eq:fin2}`, yielding lower sampling constant $A/(4K)$ rather than $A/(2K)$.
- **Section 6 `` and `` (lines 171, 1338–1344, 1356, 1379–1380, 1413, 1550–1551)**:
  - The dual interpolation norm bound for lower Riesz bound $A$ is $\|p\|^2 \le A^{-1}\|a\|_2^2$ ($M = (\sqrt{A})^{-1}$), not $A\|a\|_2^2$; similarly, in the closing Proposition (lines 1550–1551), an $(n+1)$-point $(A, B)$-sampling set has normalized kernels forming an $(A, B)$-Riesz sequence and hence is $(\sqrt{A})^{-1}$-interpolating.
  - In ``, the parameter $\epsilon > 0$ on lines 171 and 1356 is unused; the triangle inequality on lines 1379–1380 yields upper Riesz constant $(\sqrt{B} + \sqrt{A}/2)^2$ rather than $B + A/4$; and line 1413 prints $\tau_n^2$ for $\tau_n$.
- **Section 7 Bargmann coherent-state normalization (lines 1577–1580)**: The formula $\phi_z(t) = e^{-2\pi i y t} e^{-\pi(t-x)^2}$ omits the $2^{1/4}$ normalization factor of $h_0(t) = 2^{1/4} e^{-\pi t^2}$, and $B\phi_z(w) = e^{\pi\bar z w}$ omits the unimodular phase $e^{-\pi i x y}$ and Gaussian factor $e^{-\pi|z|^2/2}$. Using the unit-norm atom `Papers.arxiv_2109_11825.gaborGaussianAtom z = M_{-y} T_x h_0`, `Papers.arxiv_2109_11825.bargmannTransformPi_gaborGaussianAtom` gives the exact identity $B(M_{-y} T_x h_0) = e^{-\pi i x y} \tilde{k}_z$.

## Source & Attribution

- **Title**: *Marcinkiewicz-Zygmund inequalities for polynomials in Fock space*
- **Author(s)**: Karlheinz Gröchenig, Joaquim Ortega-Cerdà
- **Copyright**: Copyright © 2022 Karlheinz Gröchenig, Joaquim Ortega-Cerdà (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.11825 (`arXiv:2109.11825v1`); DOI: https://doi.org/10.1007/s00209-022-03087-4; Mathematische Zeitschrift (Rank #57)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Lean umbrella**: `Papers/arxiv_2109_11825.lean` (`Papers.arxiv_2109_11825`), with all paper-specific declarations placed inside `namespace Papers.arxiv_2109_11825`.
- **Source scope**: All compiled definitions, lemmas, propositions, theorems, and corollaries of `mz-fock-final.tex` (up to `\end{document}` at line 2066), including amended statements and compiling counterexamples for the five source statement discrepancies documented in `## Formalization Notes`.

## Reusable `PaperLib` Foundations

Built directly on `Mathlib`, `TauCeti`, and `PaperLib` foundations, including two paper-independent `PaperLib` modules added for the required special-function and lattice-interpolation prerequisites:

- `PaperLib.Analysis.SpecialFunctions.UpperGammaAsymptotics` — shape monotonicity, strict median bound $Q(n+1, n) > 1/2$, sub-Gaussian lower-tail and right-tail Chernoff bounds, uniform compact convergence, and the uniform $\frac{1}{4}\mathrm{erfc}(\tau/\sqrt{2})$ lower bound for regularized upper incomplete Gamma functions.
- `PaperLib.Analysis.SeipSamplingInterpolation.SquareLatticeInterpolation` — sharp subcritical square-lattice interpolation in `Complex.BargmannFockSpace α` for all $\pi/\alpha < \|a\|^2$ and realization of every subcritical Beurling density $d \in (0, \alpha/\pi)$ by uniformly discrete interpolating sets.
- Reuses existing `PaperLib.Analysis.SeipSamplingInterpolation` (`BargmannFock`, `BargmannTransform`, `BeurlingDensity`, `CarlesonMeasure`, `CriticalDensity`, `HilbertFrame`, `PlanarLattice`, `ReproducingKernel`, `SeipWallstenNecessity`, `SeipWallstenSufficiency`, `WeylTranslation`), `PaperLib.Analysis.Gabor.Basic`, and `PaperLib.Analysis.SpecialFunctions.{UpperIncompleteGamma,StirlingGamma}`.

## Module Breakdown & Source Correspondence

| Module (`Papers/arxiv_2109_11825/`) | Source Sections / Labels | Main Formalized Results (`Papers.arxiv_2109_11825.*`) |
|:--- |:--- |:--- |
| `FockPolynomials.lean` | Sec. 2–3 (`eq:rep`, `gamma1`, `rkf`, `energy`, `eq:w1`, `eq:w12`, `asympt1`, `kernequ`, `offd`, `eq:de1`) | `fockPolySubspace`, `fockPolyBasis`, `polynomialToBargmannFock`, `fockPolyKernelVal`, `complexUpperIncompleteGammaNat`, Lemma `rkf`, Lemma `energy`, Prop. `asympt1` (i)–(v), Cor. `kernequ`, Lemma `offd`, discrepancy witnesses |
| `WeakLimit.lean` | Sec. 5 (`eq:fin1`, weak convergence), Sec. 6 (lifting & weak compactness) | `IsWeakLimit`, `IsSubseqWeakLimit`, finite-set lifting, disk-count transfer, weighted sum upper bound, repaired subsequential `eq:fin1` + multiplicity counterexample, diagonal weak compactness |
| `SamplingToMZ.lean` | Sec. 1 (`eq:k1`, `tmintro1` (i)), Sec. 4 (`eq:r4`, `eq:r6`, `samptomz`, `mzsampcount`) | `IsMZFamily`, automatic finiteness & $n + 1 \le \#S$, Gaussian tail estimates `eq:r4`/`eq:r6`, Theorem `samptomz`, Corollary `mzsampcount` |
| `MZToSampling.lean` | Sec. 1 (`tmintro1` (ii)), Sec. 5 (`distr` (i)–(ii), `eq:w13`, transition remark, `mzsampa`) | Exterior & local disk counts, uniform relative separation, transition-region count $O(\sqrt{n} e^{\tau^2/2})$, Theorem `mzsampa` |
| `UniformInterpolation.lean` | Sec. 1 (`tmintro2`), Sec. 6 (`eq:re2`, `mzint`, `mzintcount`, `mztoint`) | `IsUniformInterpolatingFamily`, `IsUniformInterpolatingRieszFamily`, Gram-matrix identity, Theorem `mzint`, Corollary `mzintcount`, Theorem `mztoint` |
| `CriticalImpossibility.lean` | Sec. 6 closing Proposition (lines 1545–1557) | Seip's impossibility (`no_sampling_and_interpolating_bargmannFock`), $(n+1)$-point sampling–interpolation duality, MZ weak compactness, nonexistence of critical-cardinality MZ families |
| `GaborHermite.lean` | Sec. 1 Gabor theorem (lines 275–296), Sec. 7 (lines 1559–1619) | `hermiteFunctionPi`, `hermiteBasisPi`, `hermiteSubspacePi`, `bargmannTransformPi`, Fock-sampling ↔ Gabor-frame equivalence, subspace Gabor frame theorems (both conventions), linear-norm and $n = 0$ discrepancy witnesses |
| `../arxiv-2109.11825.lean` | Root umbrella | Exports all seven paper modules |
