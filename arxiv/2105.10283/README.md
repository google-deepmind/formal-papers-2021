# Formalization of *A Lightweight Deep Network for Efficient CSI Feedback in Massive MIMO Systems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Lightweight Deep Network for Efficient CSI Feedback in Massive MIMO Systems*
- **Author(s)**: Yuyao Sun, Wei Xu, Le Liang, Ning Wang, Geoffery Ye Li, Xiaohu You
- **Copyright**: Copyright © 2021 Yuyao Sun, Wei Xu, Le Liang, Ning Wang, Geoffery Ye Li, Xiaohu You (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.10283 (`arXiv:2105.10283v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a formalization in Lean 4 of the mathematical model, theoretical results,
and network complexity / loss definitions from `arXiv:2105.10283v1` (`ENet_2021.05.21.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **OFDM Massive MIMO & Angular-Delay Channel Model (`SystemModel.lean`)**:
  - Downlink received signal $y_n = \mathbf{h}_n^H \mathbf{v}_n x_n + z_n$ (`Eq. (1)`).
  - Unnormalized $N \times N$ discrete Fourier transform matrix $\mathbf{F}_N$ and its row
    orthogonality $\mathbf{F}_N \mathbf{F}_N^H = N I_N$.
  - 2D DFT angular-delay channel transformation $\mathbf{H}_{\mathrm{a}} = \mathbf{F}_{\mathrm{c}} \mathbf{H} \mathbf{F}_{\mathrm{t}}^H$ (`Eq. (2)`),
    truncated delay-window CSI matrix $\mathbf{H}_{\mathrm{s}} \in \mathbb{C}^{N_{\mathrm{cc}} \times N_{\mathrm{t}}}$,
    and its real and imaginary parts $\mathbf{H}_{\mathrm{R}}, \mathbf{H}_{\mathrm{I}} \in \mathbb{R}^{N_{\mathrm{cc}} \times N_{\mathrm{t}}}$.
  - Angular-domain correlations $R_{\mathrm{a}}^{\mathrm{R}}(t_{\mathrm{a}}), R_{\mathrm{a}}^{\mathrm{I}}(t_{\mathrm{a}})$ (`Eq. (5)`)
    and delay-domain correlations $R_{\mathrm{d}}^{\mathrm{R}}(t_{\mathrm{d}}), R_{\mathrm{d}}^{\mathrm{I}}(t_{\mathrm{d}})$ (`Eq. (6)`).
- **Real-Imaginary Correlation Similarity (`CorrelationSymmetry.lean`)**:
  - Magnitude-phase expectation factorization (`Appendix A, Eqs. (10)–(11)`).
  - Iterated-integral change-of-variables proof (`Appendix A, Eqs. (12)–(16)`) under quarter-period
    marginal phase symmetry $f(\theta) = f(\theta + \pi/2)$ (`Eq. (13)`) and diagonal shift invariance
    of the conditional phase density $f_{\Theta_2 \mid \Theta_1}(\theta_2 \mid \theta_1) = f_{\Theta_2 \mid \Theta_1}(\theta_2 + \alpha \mid \theta_1 + \alpha)$ (`Eq. (15)`).
  - **Theorem 1** (`Section III.A`): $R_{\mathrm{a}}^{\mathrm{R}}(t) = R_{\mathrm{a}}^{\mathrm{I}}(t)$ and
    $R_{\mathrm{d}}^{\mathrm{R}}(t) = R_{\mathrm{d}}^{\mathrm{I}}(t)$ for all $1 \le t < \min(N_{\mathrm{cc}}, N_{\mathrm{t}})$,
    together with the uniform phase distribution specialization.
- **Concrete Probabilistic Channel Witnesses (`ChannelWitnesses.lean`)**:
  - Multi-dimensional polar CSI channel (`uniformPolarChannel`, `uniformPolarMeasure`) at arbitrary
    dimensions $(N_{\mathrm{cc}}, N_{\mathrm{t}})$ with independent magnitudes and uniform phases on
    $(0, 2\pi]$, proving joint satisfaction of `SymmetricPhaseCsiModel` and **Theorem 1**.
  - Non-independent correlated phase distribution (`correlatedPhaseMeasure`) with conditional density
    $f_{\Theta_2 \mid \Theta_1}(\theta_2 \mid \theta_1) = \frac{1}{2\pi}\bigl(1 + \frac{1}{2}\cos(\theta_2 - \theta_1)\bigr)$,
    satisfying `Eqs. (13)` and `(15)` with nonzero equal correlations
    $\mathbb{E}[\cos \theta_1 \cos \theta_2] = \mathbb{E}[\sin \theta_1 \sin \theta_2] = \frac{1}{8} \ne 0$.
- **ENet Architecture, Parameter Reduction, and Loss Objectives (`ENetArchitecture.lean`)**:
  - Piecewise linear Leaky ReLU activation (`Eq. (7)`) and logistic sigmoid output activation
    constraining decoder reconstructions to $[0, 1]$.
  - Concrete 2D convolutional, batch-normalization, and transposed-convolutional ENet encoder-decoder
    (`Eqs. (3)–(4)`, `Fig. 2`) with shared single-part-trained deployment across
    $\mathbf{H}_{\mathrm{R}}$ and $\mathbf{H}_{\mathrm{I}}$.
  - Exact layer parameter counts (`Section III.B`, `Table I`, verifying all eight $(f, \gamma)$
    configurations in `Table I`) and parameter-reduction inequalities comparing stacked
    real+imaginary feedback, single-part feedback, and stride-2 angular-compressed ENet.
  - Empirical MSE training loss (`Eq. (8)`) and normalized MSE (`NMSE`, `Eq. (9)`).

Numerical simulation plots and empirical COST 2100 benchmark curves in Section IV (`Figs. 1, 3, 4`
and `Table II`) are empirical evaluations rather than mathematical theorems and are outside the
formalized theorem scope.
