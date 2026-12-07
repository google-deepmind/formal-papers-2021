# Encoding-Dependent Generalization Bounds for Parametrized Quantum Circuits

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled statements in `draft.tex`
(`arXiv:2106.03880v3`, *Encoding-dependent generalization bounds for parametrized quantum circuits*)
that do not hold as written under the paper's standing assumptions. Each item is backed by a
compiled counterexample and a proved repair in `Papers/arxiv_2106_03880/`.

### 1. Layered Neural Network Rademacher Bound (``, Eq. (63), lines 1379–1391)

- **Compiled statement (`arXiv:2106.03880v3`)**: For an odd $L$-Lipschitz activation $\sigma$,
  $\delta$ hidden layers, $\ell^1$-norm weight bound $b > 0$, bias bound $a > 0$, and inputs
  $\|x_r\|_\infty \le C$, Eq. (63) writes
  $$\hat{\mathcal{R}}_x(\mathcal{F}) \le \frac{1}{\sqrt{m}} \left( C b^\delta \sqrt{2 \log(2d)} + a \sum_{i=0}^{\delta-1} b^i \right).$$
- **Note**: The display omits the activation Lipschitz constant $L$ (each layer multiplies
  complexity by $L$, yielding $(L b)^\delta$ and $L a \sum_{i=0}^{\delta-1} (L b)^i$) and treats
  $\delta$ as the count of hidden layers rather than total affine-activation layers (which also
  leaves the intermediate display at line 730 in the proof of `` missing one
  output-layer factor $b$, though `` itself remains valid in the formalized
  bound `empiricalRademacherComplexity_l2BoundedGtpClass_version1`).
- **Verified counterexamples**: `exists_counterexample_layeredNetwork_missing_lipschitz` (1 affine
  layer, $\sigma(u) = 4u$, $L = 4$, $a = b = C = 1$) and
  `exists_counterexample_one_hidden_layer_depth` (1 hidden layer plus output neuron, $\sigma = \sin$,
  $L = 1$, $a = C = 1/20$, $b = 10$) in
  [RademacherBounds.lean](Papers/arxiv_2106_03880/RademacherBounds.lean).
- **Formalized statement**: `empiricalRademacherComplexity_layeredNetworkClass_le` (and
  `empiricalRademacherComplexity_layeredNetworkClass_one_lipschitz_le` for $L = 1$) in
  [RademacherBounds.lean](Papers/arxiv_2106_03880/RademacherBounds.lean),
  indexing $\delta$ by total affine-activation layers and retaining the factors of $L$.

### 2. Covering Number Upper Bound at Large Radii (``, Eq. (30), lines 903–936)

- **Compiled statement (`arXiv:2106.03880v3`)**: States for every $\varepsilon > 0$ that
  $$\mathcal{N}(\mathcal{F}_\Omega^B, \|\cdot\|_\infty, \varepsilon) \le \left( \frac{6 \tilde{B} \sqrt{|\Omega|}}{\varepsilon} \right)^{|\Omega|}.$$
- **Note**: Because $0 \in \mathcal{F}_\Omega^B$, every $\varepsilon$-covering number of
  $\mathcal{F}_\Omega^B$ is at least $1$. Whenever $\varepsilon > 6 \tilde{B} \sqrt{|\Omega|}$,
  the stated right-hand side is strictly less than $1$. Downstream Dudley entropy integration
  in `` is unaffected because every integration scale
  $\beta \in (0, B]$ satisfies $\beta \le B \le \tilde{B}\sqrt{|\Omega|} \le 6\tilde{B}\sqrt{|\Omega|}$.
- **Counterexample**: `exists_counterexample_covering_large_eps` in
  [CoveringBounds.lean](Papers/arxiv_2106_03880/CoveringBounds.lean).
- **Amended statements**: `coveringNumber_supBoundedGtpClass_le` (adding
  $\varepsilon \le 6 \tilde{B} \sqrt{|\Omega|}$) and `coveringNumber_supBoundedGtpClass_le_max`
  (replacing the bound with $\max\bigl(1, (6 \tilde{B} \sqrt{|\Omega|} / \varepsilon)^{|\Omega|}\bigr)$
  for all $\varepsilon > 0$) in
  [CoveringBounds.lean](Papers/arxiv_2106_03880/CoveringBounds.lean).

### 3. Eigenvalue-Difference Count for $\kappa$-Local Hamiltonians (``, lines 1181–1189 and 1198)

- **Compiled statement (`arXiv:2106.03880v3`)**: Claims for any $\kappa$-local Hamiltonian $H$
  that $|\Delta(H)| \le \frac{2^\kappa(2^\kappa - 1)}{2} + 1$, propagating the halved quantity to
  the multi-gate coordinate bound $|\Omega^{(i)}| \le \bigl(\frac{2^\kappa(2^\kappa - 1)}{2} + 1\bigr)^{N^{(i)}}$
  (lines 1187–1188) and to $T \le 2^{\kappa - 2}(2^\kappa - 1)$ (line 1198).
- **Note**: $\Delta(H) = \{\lambda_i - \lambda_j \mid \lambda_i, \lambda_j \in \mathrm{spec}(H)\}$
  consists of ordered differences (both $+\delta$ and $-\delta$ whenever $\delta \neq 0$), so $2^\kappa$
  eigenvalues generate up to $2^\kappa(2^\kappa - 1) + 1$ distinct differences, with
  $T = |\Omega_+| \le 2^{\kappa - 1}(2^\kappa - 1)$. Already for a single-qubit Pauli-$Z$ gate
  ($\kappa = 1$), $\Delta(Z) = \{-2, 0, 2\}$ has cardinality $3 > \frac{2(2-1)}{2} + 1 = 2$.
  The asymptotic bounds $\mathcal{O}(2^{2\kappa})$, $\mathcal{O}(2^{2\kappa N^{(i)}})$, Table 1
  (``), and Corollary `` remain valid
  (in fact, the lattice rank argument sharpens the repeated $\kappa$-local exponent from
  $2^{\kappa+1} - 1$ to $2^\kappa - 1$).
- **Counterexample**: `exists_counterexample_kappaLocal_eigenvalueDiffs_halved` in
  [FrequencyCounting.lean](Papers/arxiv_2106_03880/FrequencyCounting.lean).
- **Amended statements**: `card_eigenvalueDiffs_le_of_isKappaLocalHamiltonian`
  ($|\Delta(H)| \le 2^\kappa(2^\kappa - 1) + 1$),
  `card_halfSpectrum_freqs_le_of_isKappaLocalHamiltonian`
  ($|\Omega_+| \le 2^\kappa(2^\kappa - 1)/2$), and the tight saturation witness
  `exists_kappaLocalHamiltonian_card_eigenvalueDiffs_eq` in
  [FrequencyCounting.lean](Papers/arxiv_2106_03880/FrequencyCounting.lean).

## Source & Attribution

- **Title**: *Encoding-dependent generalization bounds for parametrized quantum circuits*
- **Author(s)**: Matthias C. Caro, Elies Gil-Fuster, Johannes Jakob Meyer, Jens Eisert, Ryan Sweke
- **Copyright**: Copyright © 2021 Matthias C. Caro, Elies Gil-Fuster, Johannes Jakob Meyer, Jens Eisert, Ryan Sweke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03880 (`arXiv:2106.03880v3`); DOI: https://doi.org/10.22331/q-2021-11-17-582; Quantum 5, 582 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization targets `arXiv:2106.03880v3` (`draft.tex`) and is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) via the umbrella module `Papers.arxiv_2106_03880` (`Papers/arxiv_2106_03880.lean`).

- **Formalized**: All formal definitions, constructions, lemmas, propositions, theorems, corollaries, and quantitative remarks in Sections 2, 3, 5, 6, 7, and Appendix A of `draft.tex`, including statistical risk and structural risk minimization (single- and multi-dimensional), data-reuploading PQC Fourier representations, Parseval and general-spectrum $\ell^2$ coefficient bounds, Rademacher-based and covering-number/Dudley generalization and sample complexity bounds (for bounded Lipschitz losses, $\alpha$-Hölder continuous losses, and $\ell^p$-coefficient regimes), encoding-dependent frequency counting bounds (Pauli, half-Pauli, repeated single-Hamiltonian, repeated $\kappa$-local, and arbitrary $\kappa$-local encodings in Table 1), the encoding-dependent PQC generalization corollary (``), and auxiliary empirical-process lemmas (``, ``, ``, ``, ``).
- **Unconditional resolution of Conjecture ``**: Section 5 conjectures that every PQC function class $\mathcal{F}_{\Theta, \mathcal{D}, M}$ with $\|M\|_\infty \le B$ lies in the strengthened GTP class $\tilde{\mathcal{F}}_\Omega^B$ even when frequencies are non-integer. We prove this conjecture unconditionally under standard Lean axioms (`QuantumCircuitArchitecture.pqcFunctionClass_subset_strengthenedGtpClass` in `QuantumFourier.lean`) using a Bohr ergodic line-mean identity along an irrational slope, and consequently prove the general-spectrum analogues of the PQC generalization bounds (`` parts (b)–(d)) unconditionally as well.
- **Narrative sections**: Sections 1, 4, and 8 are informal introduction, related-work overview, and conclusion containing no formal theorem statements.

## Module Mapping

| Source Section / Appendix | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| General empirical-process prerequisites | `PaperLib.Probability.EmpiricalProcess.RademacherGeneralization` | Coordinate-dependent Ledoux–Talagrand contraction, affine-layer Rademacher progression, McDiarmid one-sided empirical-Rademacher PAC generalization bound, and empirical-$L^2$ Dudley chaining |
| Sections 2, 3, 5, 6 (core definitions) | `Papers.arxiv_2106_03880.Defs` | `InputDomain`, `trueRisk`, `empiricalRisk`, `generalizationGap`, `IsBoundedLipschitzLoss`, `IsBoundedHolderLoss`, `IsSymmetricSpectrum`, `IsHalfSpectrum`, `complexGtp`, `realGtp`, `supBoundedGtpClass`, `strengthenedGtpClass`, `l2BoundedGtpClass`, `lpBoundedGtpClass`, `EncodingGate`, `eigenvalueDiffs`, `EncodingStrategy`, `QuantumCircuitArchitecture`, `IsIntegerSpectrum`, `IsPauliTensorHamiltonian`, `IsKappaLocalHamiltonian` |
| Sections 2, 3, 5, 7 (Fourier expansions & SRM) | `Papers.arxiv_2106_03880.QuantumFourier` | Sample-complexity inversion, single- and multi-dimensional SRM union bounds, PQC unitary channel Fourier decomposition (`QuantumCircuitArchitecture.exists_gtp_pqcEval`), Parseval orthogonality on $[0, 2\pi)^d$, and unconditional proof of `` (`pqcFunctionClass_subset_strengthenedGtpClass`) |
| Section 5.1 & Appendix A (Rademacher bounds) | `Papers.arxiv_2106_03880.RademacherBounds` | Layered network bounds (`empiricalRademacherComplexity_layeredNetworkClass_le`), Massart & Talagrand applications, GTP Rademacher bounds (`empiricalRademacherComplexity_l2BoundedGtpClass_version1`, `_version2`, `_le_min`), PAC generalization (`rademacher_generalization_bound_gtp`), sample complexity, $\ell^p$ extensions, and layered-network counterexamples |
| Section 5.2 & Appendix A (covering & Dudley bounds) | `Papers.arxiv_2106_03880.CoveringBounds` | Covering numbers & metric entropy (`coveringNumber_l2BoundedGtpClass_le`, `coveringNumber_supBoundedGtpClass_le`), truncated Dudley integral and erf comparison (`integral_sqrt_log_div_le`), covering PAC generalization (`covering_generalization_bound_gtp`), sample complexity, $\ell^p$ and $\alpha$-Hölder loss bounds (`holder_covering_generalization_bound_gtp`) |
| Section 6 & Table 1 (frequency counting) | `Papers.arxiv_2106_03880.FrequencyCounting` | `prod_le_mean_pow`, `sum_rpow_div_le`, `sum_pow_div_le`, sumset cardinality product, Pauli & half-Pauli frequency bounds, $\kappa$-local eigenvalue-difference bound (with tight saturation and counterexample to the halved formula), repeated-Hamiltonian weak-composition counts, sharpened $2^\kappa - 1$ repeated $\kappa$-local exponent, and Table 1 scaling bounds |
| Sections 5, 6, 7 (PQC generalization & witnesses) | `Papers.arxiv_2106_03880.PqcGeneralization` | `pqc_generalization_bound_rademacher_of_isIntegerSpectrum`, `pqc_generalization_bound_covering_of_isIntegerSpectrum`, `pqc_generalization_bound_general_spectrum`, `pqc_holder_generalization_bound_general_spectrum`, `pqc_generalization_bound_pauli`, `pqc_generalization_bound_repeatedFreq_*`, `pqc_generalization_bound_repeatedKappaLocal_*`, `pqc_generalization_bound_kappaLocal_*`, `pqc_multiDim_srm_minimizer_trueRisk_le`, `twoQubitReuploadingCircuit_generalization_nonvacuous`, `twoQubitReuploadingCircuit_corollary_nonvacuous` |
