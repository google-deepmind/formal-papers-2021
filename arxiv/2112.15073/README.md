# The $\mu$-Norm of an Operator (`arXiv:2112.15073`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Dmitry Treschev's paper *$\mu$-norm of an operator* (`arXiv:2112.15073`, *Proc. Steklov Inst. Math.* 310 (2020), 262–290). All results and counterexamples are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms).

## Formalization Notes

The notes below record the mathematical statement discrepancies identified while formalizing Dmitry Treschev's paper *$\mu$-norm of an operator* (`arXiv:2112.15073`, *Proc. Steklov Inst. Math.* 310 (2020), 262–290). Both discrepancies are accompanied by compiling counterexamples on $L^2(\mathbb{T})$ in `Papers/arxiv_2112_15073/Errata.lean` and amended theorems in the corresponding modules.

---

### 1. Local Convergence Rate for Convolution Operators (Corollary 6.1, eq. (6.12))

- **Compiled statement**: Corollary 6.1 asserts that Lemma 6.2 implies that for any sufficiently small interval $Y \subset \mathbb{T}$,
  $$\big|\|\mathrm{Conv}_\lambda \pi_Y\| - \rho(\lambda)\big| = o(\mu(Y)).$$
- **Note**: Two distinct issues affect this displayed formula (eq. (6.12)):
  1. **Missing square on the operator norm**: Lemma 6.2 estimates $\|\mathrm{Conv}_\lambda f\|^2$ against $(\rho(\lambda) \pm \gamma)\|f\|^2$, so $\|\mathrm{Conv}_\lambda \pi_Y\|^2 \to \rho(\lambda)$ as $\varepsilon \to 0^+$ (for $Y = (a - \varepsilon, a + \varepsilon)$), whereas $\|\mathrm{Conv}_\lambda \pi_Y\| \to \sqrt{\rho(\lambda)} \ne \rho(\lambda)$ whenever $\rho(\lambda) \notin \{0, 1\}$. For the constant sequence $\lambda_k \equiv 2$, we have $\rho(\lambda) = 4$ while $\|\mathrm{Conv}_\lambda \pi_{B_\varepsilon(0)}\| = 2$ for every $0 < \varepsilon < \pi$, giving $\big|\|\mathrm{Conv}_\lambda \pi_{B_\varepsilon(0)}\| - \rho(\lambda)\big| = 2$ (formalized in `cor_conv_unsquared_counterexample` in `Papers/arxiv_2112_15073/Errata.lean`).
  2. **Convergence rate $o(1)$ rather than $o(\mu(Y))$**: Even after squaring $\|\mathrm{Conv}_\lambda \pi_Y\|$, the convergence $\|\mathrm{Conv}_\lambda \pi_Y\|^2 \to \rho(\lambda)$ holds at rate $o(1)$ rather than $o(\mu(Y))$. For the rank-1 Fourier projection $\lambda_k = \delta_{k,0}$ onto constants, $\rho(\lambda) = 0$, whereas for $B = B_\varepsilon(0)$ with $0 < \varepsilon < \pi$, testing on $\mathbf{1}_B$ yields $\|\mathrm{Conv}_\lambda \pi_B\|^2 = \mu(B) = \varepsilon / \pi > 0$, so
     $$\frac{\big|\|\mathrm{Conv}_\lambda \pi_B\|^2 - \rho(\lambda)\big|}{\mu(B)} = 1 \not\to 0 \quad (\varepsilon \to 0^+)$$
     (formalized in `cor_conv_little_o_counterexample` in `Papers/arxiv_2112_15073/Errata.lean`).
- **Amended formalization**: `tendsto_norm_convOp_projSet_ball_sq` in `Papers/arxiv_2112_15073/ConvolutionLocal.lean` proves the valid limit $\lim_{\varepsilon \to 0^+} \|\mathrm{Conv}_\lambda \pi_{B_\varepsilon(a)}\|^2 = \rho(\lambda)$, which suffices for the identification $\vartheta(a) = \rho(\lambda)$ in Section 6.3 (`Convolution.lean`).

---

### 2. $C^*$-Identity on Operators of Diagonal Type (Corollary 7.1 and Corollary 7.2)

- **Compiled statement**: Corollary 7.1 states that the space $\mathcal{DT}$ of operators of diagonal type endowed with the norm $\|\cdot\|_{\mathcal{DT}}$ is a $\mathbb{C}^*$-algebra, and Corollary 7.2 states that the $\tau$-periodic operators in $\mathcal{DT}$ form a $\mathbb{C}^*$-subalgebra.
- **Note**: While $(\mathcal{DT}, \|\cdot\|_{\mathcal{DT}})$ is a complete unital normed $*$-algebra with isometric involution $\|W^*\|_{\mathcal{DT}} = \|W\|_{\mathcal{DT}}$, it does not satisfy the $C^*$-identity $\|W^* W\|_{\mathcal{DT}} = \|W\|_{\mathcal{DT}}^2$. Let $W = M_g$ be multiplication on $L^2(\mathbb{T})$ by $g(x) = 1 + e^{ix} - e^{-ix}$. Its nonzero Fourier diagonals have suprema $c_0 = c_1 = c_{-1} = 1$, giving $\|W\|_{\mathcal{DT}} = 3$ and $\|W\|_{\mathcal{DT}}^2 = 9$. However, $W^* W = M_{|g|^2}$ is multiplication by
  $$|g(x)|^2 = (1 + e^{ix} - e^{-ix})(1 + e^{-ix} - e^{ix}) = 3 - e^{2ix} - e^{-2ix},$$
  whose nonzero diagonals have suprema $c_0 = 3$ and $c_2 = c_{-2} = 1$, giving $\|W^* W\|_{\mathcal{DT}} = 5 \ne 9$ (formalized in `cor_cstar_counterexample` in `Papers/arxiv_2112_15073/Errata.lean`). Consequently, the closed $*$-subalgebra of $\tau$-periodic operators in Section 7.2 (Corollary 7.2, `periodicDiagonalStarSubalgebra` in `DiagonalTypeFormula.lean`) is likewise a closed unital Banach $*$-subalgebra rather than a $C^*$-algebra.
- **Amended formalization**: `Papers/arxiv_2112_15073/DiagonalType.lean` endows `DiagonalTypeOp` with full unital Banach $*$-algebra instances (`Ring`, `Algebra ℂ`, `StarRing`, `NormedRing`, `NormedAlgebra ℂ`, `NormedStarGroup`, `CompleteSpace`).

## Source & Attribution

- **Title**: *$\mu$-norm of an operator*
- **Author(s)**: Dmitry Treschev
- **Copyright**: Copyright © 2021 Dmitry Treschev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.15073 (`arXiv:2112.15073v1`); DOI: https://doi.org/10.1134/S008154382005020X; Proc. Steklov Inst. Math., 310 (2020), 262-290
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: All definitions, constructions, lemmas, propositions, corollaries, examples, and remarks across Sections 1–9 of the paper are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Lp ℂ 2 μ`, `AddCircle (2 * Real.pi)`, `haarAddCircle`, `fourierBasis`, `Lp.multiplicationOperator`, and `kolmogorovSinaiEntropy`).
- **Formalization notes**: Corollary 6.1 and Corollaries 7.1–7.2 contain statement discrepancies; both are refuted via explicit counterexamples on $L^2(\mathbb{T})$ in `Papers/arxiv_2112_15073/Errata.lean` and replaced by their valid counterparts (see `## Formalization Notes`).

## Module Map

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_15073.lean` | Umbrella | Public re-export of all 15 formalization modules. |
| `Papers/arxiv_2112_15073/Defs.lean` | Sec. 1, Sec. 3.4 | `projSet` ($\pi_X$), `AEPartition`, `partitionMeanSq` ($\mathcal{M}_\chi(W)$), `muNormSq`, `muNorm` ($\|W\|_\mu$), `muDim` ($\dim_\mu(H)$), and basic inequalities. |
| `Papers/arxiv_2112_15073/Technical.lean` | Sec. 6.1, Sec. 9.2 | Nonempty integer intervals `IntInterval`, `atCardTop`, quadratic mean `rho` ($\rho(\lambda)$), and interval selection lemmas (Lemma 9.2, Lemma 9.3). |
| `Papers/arxiv_2112_15073/GeneralProperties.lean` | Sec. 2 | Lemma 2.1, Lemma 2.2, Corollary 2.1, triangle inequality (Lemma 2.3), Corollary 2.2, and Koopman invariance (Corollary 2.3, Lemma 2.4, Corollary 2.4, Corollary 2.5). |
| `Papers/arxiv_2112_15073/CompactAndMultiplication.lean` | Sec. 3.1–3.2 | Vanishing of $\|W\|_\mu$ for finite-rank and compact operators on atomless spaces (Lemma 3.1, Corollary 3.1, Corollary 3.2) and multiplication operators (Lemma 3.2). |
| `Papers/arxiv_2112_15073/FiniteAndCyclic.lean` | Sec. 1, Sec. 3.3–3.4 | Finite-dimensional matrix formula (Lemma 3.3), subspace $\mu$-dimension (Lemma 3.4), cyclic group actions (Lemma 3.5), and finite unitary entropy. |
| `Papers/arxiv_2112_15073/QuantumEntropy.lean` | Sec. 1 | Quantum entropy $\mathfrak{h}_U(\chi, n)$, $\mathfrak{h}_U(\chi)$, $\mathfrak{h}(U)$ and equality $\mathfrak{h}(U_F) = h_{\mathrm{KS}}(F)$. |
| `Papers/arxiv_2112_15073/Additivity.lean` | Sec. 4 | Right additivity (Lemma 4.1), left subadditivity (Lemma 4.2), and weighted multiplication additivity (Lemma 4.3). |
| `Papers/arxiv_2112_15073/MetricTheta.lean` | Sec. 5, Sec. 9.1 | Local concentration function $\theta(x)$, upper bound $\|W\|_\mu^2 \le \int \theta\,d\mu$ (Proposition 5.1), subset norm bound (Lemma 9.1), and dense open circle example (Example 5.1). |
| `Papers/arxiv_2112_15073/MetricIntegral.lean` | Sec. 5 | Regularity conditions **C1**–**C2** and the integral formula $\|W\|_\mu^2 = \int_{\mathcal{X}} \theta\,d\mu$ (Proposition 5.2). |
| `Papers/arxiv_2112_15073/ConvolutionLocal.lean` | Sec. 6.1–6.2 | Convolution operators `convOp` on $L^2(\mathbb{T})$, small-interval localization (Lemma 6.1, Lemma 6.2), repaired $o(1)$ convergence (Corollary 6.1), and open-set **C2** lower bound. |
| `Papers/arxiv_2112_15073/Convolution.lean` | Sec. 6.1, Sec. 6.3 | Convolution formula $\|\mathrm{Conv}_\lambda\|_\mu^2 = \rho(\lambda)$ (Proposition 6.1) and non-compact sparse-squares convolution example ($\Lambda = \{k^2 : k \in \mathbb{N}\}$). |
| `Papers/arxiv_2112_15073/DiagonalType.lean` | Sec. 7.1 | Diagonal-type operators `DiagonalTypeOp` ($\mathcal{DT}$), Examples 1–4, product bound (Lemma 7.1), completeness (Lemma 7.2), unital Banach $*$-algebra structure, and $\|W\| \le \|W\|_{\mathcal{DT}}$ (Lemma 7.3). |
| `Papers/arxiv_2112_15073/DiagonalTypeFormula.lean` | Sec. 7.2, Sec. 9.3 | Symbol family $L_a$, equicontinuity (Lemma 9.4) and continuity of $a \mapsto \rho(L_a)$ (Lemma 7.4), local approximation (Lemma 7.6), $\|W\|_\mu^2 = \frac{1}{2\pi}\int_{\mathbb{T}} \rho(L_a)\,da$ (Proposition 7.1), and $\tau$-periodic matrices (Example 7.1). |
| `Papers/arxiv_2112_15073/AverageTrace.lean` | Sec. 8, Sec. 2 | Average trace $\mathbf{T}(W)$, lower bound $\|W\|_\mu^2 \ge \mathbf{T}(W)$ (Proposition 8.1), sandwich Corollary 8.1, and unitary invariance $\mathbf{T}(WU) = \mathbf{T}(W) = \mathbf{T}(UW) = \mathbf{T}(U^* W U)$ (Proposition 8.2). |
| `Papers/arxiv_2112_15073/Errata.lean` | Sec. 5–7 | Compiling counterexamples to Corollary 6.1 and Corollaries 7.1–7.2 on $L^2(\mathbb{T})$, plus joint non-vacuity witnesses for Proposition 5.2 and Proposition 7.1. |
