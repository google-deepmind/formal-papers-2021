# Doubly Invariant Subspaces of the Besicovitch Space (`arXiv:2105.05215`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amol Sasane, *Doubly invariant subspaces of the Besicovitch space* (`arXiv:2105.05215`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Doubly invariant subspaces of the Besicovitch space*
- **Author(s)**: Amol Sasane
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.05215 (`arXiv:2105.05215v1`); arXiv math.FA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All definitions and theorems in the compiled source (`main.tex`, lines 174–636; commented-out draft lines 637–727 are outside compiled scope) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using the Bohr compactification `BohrReal`, normalized Haar probability measure `TauCeti.haarProb BohrReal`, `BesicovitchSpace`, `Lp ℂ 2`, `Lp ℂ ⊤`, `lp (fun _ : ℝ ↦ ℂ) 2`, and `Circle`:

- **Section 1 — Wiener's Theorem on the Unit Circle (`main.tex:197-238`)**:
  - `Papers.arxiv_2105_05215.isDoublyInvariant_iff_image_eq_of_unitary`, `Papers.arxiv_2105_05215.adjoint_shiftCircleOp`, and `Papers.arxiv_2105_05215.isDoublyInvariant_shiftCircleOp_iff`: establishes $M_z^* = M_{\overline{z}}$, unitarity of $M_z$, and equivalence between double invariance ($M_z E \subseteq E \land M_z^* E \subseteq E$) and $M_z E = E$.
  - `Papers.arxiv_2105_05215.wiener_doublyInvariant_circle` and `Papers.arxiv_2105_05215.wiener_doublyInvariant_circle_doublyInvariant`: characterizes closed subspaces $E \subset L^2_\mu(\mathbb{T})$ (for any finite Borel measure $\mu$ on `Circle`, with weak regularity automatic from pseudometrizability) satisfying $M_z E = E$ as $\mathbf{1}_\sigma L^2_\mu(\mathbb{T}) = \{f \in L^2_\mu(\mathbb{T}) : f = 0\;\mu\text{-a.e. on }\mathbb{T}\setminus\sigma\}$ for a $\mu$-a.e. unique measurable set $\sigma \subset \mathbb{T}$.
- **Section 2 — Preliminaries on the Besicovitch Space $AP^2$ (`main.tex:240-490`)**:
  - `Papers.arxiv_2105_05215.besicovitchInner_realExpChar`, `Papers.arxiv_2105_05215.besicovitchInner_trigPoly_eq_inner_bohr`, `Papers.arxiv_2105_05215.besicovitchToL2Bohr`, and `Papers.arxiv_2105_05215.besicovitchInner_eq_inner_besicovitchToL2Bohr`: orthogonality of characters $e_\lambda(x) = e^{i\lambda x}$ in the Besicovitch inner product $\langle p, q\rangle = \lim_{R\to\infty}\frac{1}{2R}\int_{-R}^R p(x)\overline{q(x)}\,dx$, construction of $AP^2$ as the completion of $\mathcal{T}$, and isometric identification $\iota : AP^2 \simeqₗᵢ[ℂ] L^2_\mu(\mathbb{R}_B)$.
  - `Papers.arxiv_2105_05215.tendsto_section2ExamplePoly_besicovitch` and `Papers.arxiv_2105_05215.not_convergent_section2ExamplePoly_pointwise`: the Section 2 example $q_n(x) = \sum_{k=1}^n \frac{1}{k} e^{i\frac{1}{k}x}$ (`main.tex:251-258`) converges in $AP^2$ yet diverges pointwise at every $x \in \mathbb{R}$.
  - `Papers.arxiv_2105_05215.apBohrEquiv`, `Papers.arxiv_2105_05215.norm_apBohrEquiv`, `Papers.arxiv_2105_05215.norm_apToBesicovitch_le`, `Papers.arxiv_2105_05215.apBohrEquiv_mul`, `Papers.arxiv_2105_05215.apBohrEquiv_e0`, and `Papers.arxiv_2105_05215.apBohrEquiv_conj_e`: isometric $*$-algebra isomorphism $AP \simeq⋆ₐ[ℂ] C(\mathbb{R}_B)$ and continuous embedding $AP \to AP^2$.
  - `Papers.arxiv_2105_05215.meanValue_eq_integral`, `Papers.arxiv_2105_05215.meanValue_eq_inner_e0`, and `Papers.arxiv_2105_05215.countable_bohrSpectrum`: integral and inner-product representations of the mean value $\mathbf{m}$ and countability of the Bohr spectrum $\Sigma(f)$ for all $f \in AP^2$.
  - `Papers.arxiv_2105_05215.bohrHilbertBasis`, `Papers.arxiv_2105_05215.bohrTransformL2`, `Papers.arxiv_2105_05215.bohrTransform`, `Papers.arxiv_2105_05215.bohrTransform_symm_apply`, `Papers.arxiv_2105_05215.bohrTransform_symm_besicovitchToL2Bohr_symm_mul_bohrChar`, and `Papers.arxiv_2105_05215.norm_tsum_bohrCoeff_mul_conj_sq_le`: orthonormal Hilbert basis $\{\chi_\lambda : \lambda \in \mathbb{R}\}$ of $L^2_\mu(\mathbb{R}_B)$, unitary Bohr transform $\mathcal{F} : \ell^2(\mathbb{R}) \simeqₗᵢ[ℂ] AP^2$ intertwining $S_\lambda$ with $M_{\iota(e_\lambda)}$, and the Cauchy–Schwarz inequality on Bohr coefficients.
  - `Papers.arxiv_2105_05215.exists_trigPoly_tendsto_of_mem_AP` and `Papers.arxiv_2105_05215.exists_trigPoly_tendsto_of_mem_almostPeriodicSubalgebra`: uniform approximation of almost periodic functions $f \in AP$ by trigonometric polynomials $p_n$ with $\Sigma(p_n) \subseteq \Sigma(f)$, proved via multivariate Bochner–Fejér convolution on `BohrReal`.
  - `Papers.arxiv_2105_05215.bohrCoeff_mul_eq_tsum` and `Papers.arxiv_2105_05215.bohrTransform_symm_mul_eq_tsum` (Lemma 2.2, `main.tex:396-403`): convolution formula $(\mathcal{F}^{-1}\iota^{-1}(fg))(\lambda) = \sum_{\alpha \in \mathbb{R}} (\mathcal{F}^{-1}\iota^{-1}f)(\alpha)(\mathcal{F}^{-1}\iota^{-1}g)(\lambda - \alpha)$ for all $f \in L^\infty_\mu(\mathbb{R}_B)$, $g \in L^2_\mu(\mathbb{R}_B)$, and $\lambda \in \mathbb{R}$.
- **Section 3 — Characterization of Doubly Invariant Subspaces (`main.tex:491-635`)**:
  - `Papers.arxiv_2105_05215.doublyInvariant_L2Bohr_iff`, `Papers.arxiv_2105_05215.doublyInvariant_L2Bohr_adjoint_iff`, and `Papers.arxiv_2105_05215.doublyInvariant_besicovitch_iff` (Theorem 3.1, `main.tex:510-607`): characterizes closed subspaces $E \subset L^2_\mu(\mathbb{R}_B)$ (and $E \subset AP^2$) satisfying $M_{\iota(e_\lambda)} E = E$ (equivalently, doubly invariant under $M_{\iota(e_\lambda)}$) for all $\lambda \in \mathbb{R}$ as $M_{\mathbf{1}_\sigma} L^2_\mu(\mathbb{R}_B) = \{f \in L^2_\mu(\mathbb{R}_B) : f = 0\;\mu\text{-a.e. on }\mathbb{R}_B\setminus\sigma\}$ for a $\mu$-a.e. unique measurable set $\sigma \subset \mathbb{R}_B$.
  - `Papers.arxiv_2105_05215.doublyInvariant_ell2Real_iff` and `Papers.arxiv_2105_05215.doublyInvariant_ell2Real_besicovitch_iff` (Corollary 3.2, `main.tex:620-635`): characterizes closed subspaces $E \subset \ell^2(\mathbb{R})$ satisfying $S_\lambda E = E$ for all $\lambda \in \mathbb{R}$ both as $(\mathcal{F}^{-1}\iota^{-1} M_{\mathbf{1}_\sigma} \iota \mathcal{F})\ell^2(\mathbb{R})$ and as the convolution space $\{\lambda \mapsto \sum_{\alpha \in \mathbb{R}} \widehat{\sigma}(\lambda - \alpha)\varphi(\alpha) : \varphi \in \ell^2(\mathbb{R})\}$ for a $\mu$-a.e. unique measurable set $\sigma \subset \mathbb{R}_B$.
  - `Papers.arxiv_2105_05215.exists_proper_nontrivial_doublyInvariant_L2Bohr` and `Papers.arxiv_2105_05215.exists_proper_nontrivial_doublyInvariant_ell2Real`: explicit witnesses of proper nontrivial closed doubly shift-invariant subspaces ($\bot \neq E \neq \top$) constructed from the half-space $\sigma = \{\xi \in \mathbb{R}_B : \mathrm{Re}\,\chi_1(\xi) > 0\}$ ($0 < \mu(\sigma) < 1$).

## Formalization Notes

- **Proof-step approximation topology in Lemma 2.2 (`main.tex:458-464`, `arXiv:2105.05215`)**:
  - **Statement status**: The statement of Lemma 2.2 (``, `main.tex:396-403`) holds unconditionally as stated (`Papers.arxiv_2105_05215.bohrCoeff_mul_eq_tsum`, `Papers.arxiv_2105_05215.bohrTransform_symm_mul_eq_tsum`).
  - **Intermediate proof-step counterexample**: In the proof of Lemma 2.2 (`main.tex:459-461`), given an arbitrary $f \in L^\infty_\mu(\mathbb{R}_B)$, the text states that there exists a sequence $(f_n)_{n \in \mathbb{N}} \subset \iota\mathcal{T}$ converging uniformly ($\|\cdot\|_\infty$) to $f$. Because elements of $\iota\mathcal{T}$ are continuous on the compact connected Hausdorff group $\mathbb{R}_B$ and $C(\mathbb{R}_B, \mathbb{C})$ is closed in $L^\infty_\mu(\mathbb{R}_B)$, discontinuous functions $f \in L^\infty_\mu(\mathbb{R}_B)$ (such as $\mathbf{1}_\sigma$ for $\sigma = \{\xi \in \mathbb{R}_B : \mathrm{Re}\,\chi_1(\xi) > 0\}$) cannot be approximated in $L^\infty_\mu(\mathbb{R}_B)$ by $\iota\mathcal{T}$. This is formalized under standard Lean axioms as `Papers.arxiv_2105_05215.not_forall_Linfty_tendsto_trigPoly_Linfty`.
  - **Sharp $L^2$ repair**: Because $\iota\mathcal{T}$ is dense in $L^2_\mu(\mathbb{R}_B)$ and $L^\infty_\mu(\mathbb{R}_B) \hookrightarrow L^2_\mu(\mathbb{R}_B)$, every $f \in L^\infty_\mu(\mathbb{R}_B)$ admits a sequence $(p_n)_{n \in \mathbb{N}}$ in $\mathcal{T}$ with $\Sigma(p_n) \subseteq \Sigma(f)$ converging to $f$ in $L^2_\mu(\mathbb{R}_B)$ (`Papers.arxiv_2105_05215.exists_trigPoly_tendsto_L2_of_mem_Linfty`), which suffices for the Cauchy–Schwarz bound at `main.tex:481`. In our formalization, `bohrCoeff_mul_eq_tsum` is proved directly via Parseval's identity in `bohrHilbertBasis`.

## Module Structure

- `Papers/arxiv_2105_05215.lean`: root module re-exporting the formalization.
- `Papers/arxiv_2105_05215/Defs.lean`: canonical recalls and definitions for `BesicovitchSpace`, characters, multiplication and shift operators, mean value, Bohr spectrum, Section 2 example sequence, and `indicatorBohrCoeff`.
- `Papers/arxiv_2105_05215/Preliminaries.lean`: Hilbert basis of Bohr characters, unitary Bohr transform identities, Besicovitch orthogonality, $AP$ isomorphism identities, Section 2 example, Bochner–Fejér approximation in $AP$, Lemma 2.2, and the Lemma 2.2 proof-step counterexample plus sharp $L^2$ repair.
- `Papers/arxiv_2105_05215/DoublyInvariant.lean`: Wiener's theorem on `Circle`, Theorem 3.1 on $L^2_\mu(\mathbb{R}_B)$ and $AP^2(\mathbb{R})$, and the proper nontrivial witness on `BohrReal`.
- `Papers/arxiv_2105_05215/MainResults.lean`: Bohr coefficient identities for $\widehat{\sigma}$, Corollary 3.2 on $\ell^2(\mathbb{R})$, and the proper nontrivial witness on $\ell^2(\mathbb{R})$.
- Reusable prerequisites in `PaperLib/`:
  - `PaperLib/Analysis/Fourier/BohrCharacters.lean`
  - `PaperLib/Analysis/Fourier/BesicovitchSpace.lean`
  - `PaperLib/Analysis/Fourier/BochnerFejer.lean`
  - `PaperLib/Analysis/InvariantSubspace/WienerDoublyInvariant.lean`
