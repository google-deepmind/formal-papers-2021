# Novel Mass-Based Multigrid Relaxation Schemes for the Stokes Equations (`arXiv:2111.04922v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Yunhui He, *"Novel mass-based multigrid relaxation schemes for the Stokes equations"*,
`arXiv:2111.04922v1` (`MAC_mass.tex`).

## Formalization Notes

The notes below record discrepancies between the compiled LaTeX source (`MAC_mass.tex`, `arXiv:2111.04922v1`) and the mathematically exact statements formalized in `Papers/arxiv_2111_04922/`.

### 1. Defect-Correction Update Sign in Section 2.1 (Eq. (5) vs. Eq. (6))

- **Compiled location**: `MAC_mass.tex`, Section 2.1, Eq. (5) (lines 171–173) vs. Eq. (6) (lines 177–179).
- **Source statement**: Eq. (5) writes the damped relaxation update as
  $$\hat{x}_k = x_k - \omega M^{-1}(b - \mathcal{L}_h x_k),$$
  and Eq. (6) states that its error-propagation operator is $\mathcal{S}_h = I - \omega M^{-1}\mathcal{L}_h$.
- **Note**: Substituting $b = \mathcal{L}_h x^*$ into $x_k - \omega M^{-1}(b - \mathcal{L}_h x_k)$ gives
  $$\hat{x}_k - x^* = (x_k - x^*) - \omega M^{-1}\mathcal{L}_h(x^* - x_k) = (I + \omega M^{-1}\mathcal{L}_h)(x_k - x^*),$$
  which has a plus sign rather than a minus sign. The error-propagation operator $\mathcal{S}_h = I - \omega M^{-1}\mathcal{L}_h$ used throughout Section 3 arises from the standard damped defect-correction update
  $$\hat{x}_k = x_k + \omega M^{-1}(b - \mathcal{L}_h x_k) = x_k - \omega M^{-1}(\mathcal{L}_h x_k - b).$$
- **Lean witness & repair**:
  - `Papers.arxiv_2111_04922.literal_sub_relaxation_error_identity` (`Papers/arxiv_2111_04922/Relaxation.lean`) proves the exact identity $(x - \omega M^{-1}(L x^* - L x)) - x^* = (I + \omega M^{-1} L)(x - x^*)$.
  - `Papers.arxiv_2111_04922.literal_sub_relaxation_ne_errorPropMatrix_periodicMAC4` (`Papers/arxiv_2111_04922/Relaxation.lean`) exhibits a concrete counterexample on the $4 \times 4$ periodic MAC grid (`PeriodicMACCell 4`, $h = 1$, $\omega = 3/4$) where $I + \omega M^{-1} L \ne I - \omega M^{-1} L$.
  - `Papers.arxiv_2111_04922.relaxationStep` and `Papers.arxiv_2111_04922.relaxationStep_sub_exact` (`Papers/arxiv_2111_04922/Discretization.lean`) formalize the repaired update $x + \omega M^{-1}(b - L x)$ and its exact error-propagation identity.

### 2. Valid Scaling Range $\alpha \in [8/9, 16/9]$ for Weighted $Q$-BSR in Section 3.2 (Remark 3.2)

- **Compiled location**: `MAC_mass.tex`, Section 3.2, Remark 3.2 (lines 478–480) referring to Eq. (9) (line 239) and Theorem 3.2.
- **Source statement**: Remark 3.2 states that varying $\alpha > 0$ in the $(1,1)$ block $\alpha C$ of $M_B = \begin{pmatrix} \alpha C & B^T \\ B & 0 \end{pmatrix}$ does not affect the optimal smoothing factor $1/3$, changing only the optimal damping parameter $\omega_B$.
- **Note**: For general $\alpha > 0$, the eigenvalues of $\widetilde{M}_B(\boldsymbol{\theta})^{-1}\widetilde{\mathcal{L}}(\boldsymbol{\theta})$ are $1, 1$, and $m_r(\boldsymbol{\theta}) / \alpha$, so the eigenvalues of $\widetilde{\mathcal{S}}_B(\omega_B, \boldsymbol{\theta})$ are $1 - \omega_B$ and $1 - (\omega_B / \alpha) m_r(\boldsymbol{\theta})$ for $m_r(\boldsymbol{\theta}) \in [8/9, 16/9]$. Minimizing $\max(|1 - \omega_B|, |1 - \frac{8\omega_B}{9\alpha}|, |1 - \frac{16\omega_B}{9\alpha}|)$ over $\omega_B \in \mathbb{R}$ yields $\mu_{\mathrm{opt}} = 1/3$ if and only if $\alpha \in [8/9, 16/9]$ (with $\omega_B = \frac{3}{4}\alpha \in [2/3, 4/3]$, so $|1 - \omega_B| \le 1/3$). When $\alpha > 16/9$ or $0 < \alpha < 8/9$, the mode $1 - \omega_B$ prevents $\mu_{\mathrm{opt}}$ from reaching $1/3$ (for instance, at $\alpha = 2$, $\mu_{\mathrm{opt}} = 5/13 > 1/3$, attained at $\omega_B = 18/13$).
- **Lean witness & repair**:
  - `Papers.arxiv_2111_04922.optSmoothingFactor_weightedQbsrErrorSymbol_eq_one_third_iff` (`Papers/arxiv_2111_04922/Relaxation.lean`) proves that for $\alpha > 0$, $\mu_{\mathrm{opt}} = 1/3$ holds if and only if $8/9 \le \alpha \le 16/9$.
  - `Papers.arxiv_2111_04922.optSmoothingFactor_weightedQbsr_two` (`Papers/arxiv_2111_04922/Relaxation.lean`) proves the concrete positive-parameter counterexample $\alpha = 2$, where $\mu_{\mathrm{opt}} = 5/13 \ne 1/3$.

### 3. Convergence Sign Condition in Section 3.3 (Theorem 3.3) and Determinant Prefactor

- **Compiled location**: `MAC_mass.tex`, Section 3.3, Theorem 3.3 (lines 576–585) vs. its proof (line 588); also Eq. (19) and displayed determinant formulas on lines 509 and 515.
- **Source statement**: Theorem 3.3 assumes $m_2 \ge 8/9$ with $\gamma = \min\{m_2, 16/9\}$ and states
  $$\mu^C = \max_{m_r(\boldsymbol{\theta}) \in [8/9, \gamma]} \Upsilon(m_r(\boldsymbol{\theta})) = \sqrt{1 + \frac{8\omega_U(\omega_U\sigma - \sigma - 1)}{9\alpha_U}} \ge \sqrt{1 - \frac{8}{9\gamma}}.$$
- **Note**: The affine function $r \mapsto 1 + \frac{\omega_U}{\alpha_U}(\omega_U\sigma - \sigma - 1) r$ attains its maximum over $[8/9, \gamma]$ at the left endpoint $r = 8/9$ when $\frac{\omega_U(\omega_U\sigma - \sigma - 1)}{\alpha_U} \le 0$ (the convergence condition introduced inside the proof on line 588). When $\frac{\omega_U(\omega_U\sigma - \sigma - 1)}{\alpha_U} > 0$, the function is strictly increasing on $[8/9, \gamma]$ and attains its maximum at the right endpoint $r = \gamma$. For example, for the positive parameters $(\alpha_U, \omega_U, \sigma) = (1, 3, 1)$, we have $m_2 = 1 \ge 8/9$ and $\gamma = 1$, but $\mu^C = \Upsilon(1) = 2 \ne \sqrt{11/3} = \sqrt{1 + \frac{8\omega_U(\omega_U\sigma - \sigma - 1)}{9\alpha_U}}$. By contrast, the unconditional lower bound $\mu^C \ge \sqrt{1 - \frac{8}{9\gamma}}$ holds without any sign hypothesis. In addition, Eq. (19) and the displayed determinant formula on line 509 omit the nonzero mesh-scaling prefactor $1/h^4$ from $\det(\widetilde{\mathcal{L}} - \lambda \widetilde{M}_U)$, which does not alter the generalized eigenvalues.
- **Lean witness & repair**:
  - `Papers.arxiv_2111_04922.uzawaComplexModeSmoothingFactor_counterexample` (`Papers/arxiv_2111_04922/Uzawa.lean`) formalizes the positive-parameter counterexample $(\alpha_U, \omega_U, \sigma) = (1, 3, 1)$ where $\mu^C = 2 \ne \sqrt{1 + 8 \cdot 3 (3 \cdot 1 - 1 - 1)/(9 \cdot 1)}$.
  - `Papers.arxiv_2111_04922.sqrt_le_uzawaComplexModeSmoothingFactor` and `Papers.arxiv_2111_04922.uzawaComplexModeSmoothingFactor_eq_of_nonpos` (`Papers/arxiv_2111_04922/Uzawa.lean`) prove the unconditional lower bound $\mu^C \ge \sqrt{1 - 8/(9\gamma)}$ and the sharp left-endpoint formula under $\omega_U(\omega_U\sigma - \sigma - 1)/\alpha_U \le 0$.
  - `Papers.arxiv_2111_04922.det_stokesSymbol_sub_smul_quzawaPrecondSymbol` (`Papers/arxiv_2111_04922/Uzawa.lean`) states the exact determinant including the $1/h^4$ prefactor.

## Source & Attribution

- **Title**: *Novel mass-based multigrid relaxation schemes for the Stokes equations*
- **Author(s)**: Yunhui He
- **Copyright**: Copyright © 2021 Yunhui He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.04922 (`arXiv:2111.04922v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper analyzes three block-structured multigrid relaxation schemes for the two-dimensional
staggered Marker-and-Cell (MAC) discretization of the incompressible Stokes equations in which the
inverse of the discrete vector Laplacian block $A$ is approximated directly by the block-diagonal
bilinear finite-element mass operator $\operatorname{diag}(Q, Q)$:

1. **Mass-based distributive relaxation ($Q$-DR)**: achieves optimal local Fourier analysis (LFA)
   smoothing factor $\mu_{\mathrm{opt}, D} = 1/3$, uniquely attained at damping parameter
   $\omega_D = 3/4$ (or $\omega_D / \alpha_D = 3/4$ for weighted $Q$-DR).
2. **Mass-based Braess–Sarazin relaxation ($Q$-BSR and inexact $Q$-IBSR)**: achieves optimal LFA
   smoothing factor $\mu_{\mathrm{opt}, B} = 1/3$, uniquely attained at $\omega_B = 3/4$ for
   unit-weight $Q$-BSR, and preserves $\mu_{\mathrm{opt}} = 1/3$ for weighted $Q$-BSR if and only if
   $\alpha \in [8/9, 16/9]$; for single-sweep weighted-Jacobi inexact $Q$-IBSR, the solenoidal
   high-frequency mode forces $\mu_{\mathrm{loc}} \ge 1/3$ with equality requiring
   $\omega_B = \frac{3}{4}\alpha_B$.
3. **Mass-based $\sigma$-Uzawa relaxation ($Q$-$\sigma$-Uzawa)**: achieves global optimal LFA
   smoothing factor $\mu_{\mathrm{opt}, U} = \sqrt{1/3}$ over all positive parameters
   $(\alpha_U, \omega_U, \sigma)$, attained at critical mass-Laplacian ratio
   $m_{\mathrm{opt}} = 32/27$ along the optimal parameter curve
   $\alpha_U = \frac{8\omega_U^2}{3(3\omega_U - 1)}$, $\sigma = \frac{1}{3\omega_U - 1}$,
   $\frac{1}{3\sqrt{1/3}} \le \omega_U \le \frac{2}{3(1 - \sqrt{1/3})}$ (with canonical witness
   $(\alpha_U, \omega_U, \sigma) = (4/3, 1, 1/2)$), whereas the purely complex regime
   $m_2 > 16/9$ has $\mu_{\mathrm{opt}} > \sqrt{2}/2$ and the purely real regime $m_2 \le 8/9$ has
   $\mu_{\mathrm{opt}} \ge \sqrt{2}/2$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2111_04922.lean` | Root module re-exporting all formalization components. |
| `Papers/arxiv_2111_04922/Symbols.lean` | Standard-coarsening frequency sets $T^{\mathrm{low}}, T^{\mathrm{high}}$, matrix-spectrum and scalar LFA smoothing factors (Definitions 3.1–3.2), matrix-pencil spectral characterizations, Fourier symbols $m, \widetilde{A}_s, \widetilde{Q}, m_s, m_r, \widetilde{\mathcal{L}}, \widetilde{P}, \widetilde{\mathcal{K}}$, tight range $m_r(T^{\mathrm{high}}) = [8/9, 16/9]$ (Lemma 3.1), and scalar mass-Poisson optimal smoothing factor $1/3$ at $\omega = 3/4$ (Lemma 3.2). |
| `Papers/arxiv_2111_04922/Discretization.lean` | Continuous 2D Stokes system and planar Poiseuille witness, staggered MAC finite-difference operators and distributive factorization $\mathcal{L}_h P = \mathcal{K}$, bilinear finite-element hat-basis derivation of the 9-point mass stencil $Q$, block preconditioners ($M_D, M_B, M_U$), two-stage solver equivalences, and concrete finite periodic $N \times N$ MAC grid matrices. |
| `Papers/arxiv_2111_04922/Relaxation.lean` | Exact infinite-grid Fourier-mode eigenfunction bridge from difference/mass stencils to symbols, optimal smoothing factor $1/3$ for $Q$-DR (Theorem 3.1) and $Q$-BSR (Theorem 3.2), sharp weight interval $\alpha \in [8/9, 16/9]$ and $\alpha = 2$ counterexample for Remark 3.2, solenoidal lower bound $1/3$ for $Q$-IBSR, and defect-correction sign analysis. |
| `Papers/arxiv_2111_04922/Uzawa.lean` | $Q$-$\sigma$-Uzawa matrix-pencil determinant factorization and eigenvalue decomposition, complex-mode bound $\mu^C$ and positive-slope counterexample (Theorem 3.3), purely complex lower bound $\mu_{\mathrm{opt}} > \sqrt{2}/2$ (Theorem 3.4), purely real lower bound $\mu_{\mathrm{opt}} \ge \sqrt{2}/2$ (Theorem 3.5), global optimal smoothing factor $\sqrt{1/3}$ and exact parameter characterization (Theorem 3.6), and Section 4.2 two-sweep comparison identities. |
| `## Formalization Notes` | Compiled statement discrepancies between `arXiv:2111.04922v1` and the formalized statements, with compiling Lean counterexamples and repairs. |

## Scope & Notes

- **Axioms**: Every theorem in `Papers/arxiv_2111_04922/` is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.
- **Scope**: All mathematical definitions, lemmas, propositions, theorems, and structural algebraic
  identities in Sections 2, 3, and 4.2 of `arXiv:2111.04922v1` (as well as the periodic $N \times N$
  MAC grid operators of Section 4.1) are formalized. Empirical floating-point multigrid $V$-cycle
  and $W$-cycle iteration experiments in Tables 1–3 of Section 4.1 are numerical benchmarks rather
  than mathematical theorems and are not formalized.
- **Source discrepancies**: Three minor statement discrepancies in `arXiv:2111.04922v1` (the
  defect-correction sign in Eq. (5) vs. Eq. (6), the valid parameter range $\alpha \in [8/9, 16/9]$
  in Remark 3.2, and the convergence sign condition in Theorem 3.3, together with the $1/h^4$
  prefactor in the displayed determinant of Section 3.3) are documented with compiling Lean
  counterexamples and adjusted formulations in `## Formalization Notes`.
