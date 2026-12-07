# Quaternion Offset Linear Canonical Transform in One-Dimensional Setting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Y. Bhat and A. H. Dar, *"Quaternion Offset Linear Canonical Transform in One dimensional Setting"* (`arXiv:2110.15280v1`).

## Formalization Notes

The following notes record mathematical discrepancies between the compiled text of M. Y. Bhat and A. H. Dar, *"Quaternion Offset Linear Canonical Transform in One dimensional Setting"* (`arXiv:2110.15280v1`, `main.tex`) and the rigorous statements formalized in `Papers.arxiv_2110_15280`. Each discrepancy is accompanied by a compiling counterexample on genuine carriers under all standing paper assumptions ($AD - BC = 1$, $B \neq 0$) in [`ErrataCounterexamples.lean`](Papers/arxiv_2110_15280/ErrataCounterexamples.lean).

1. **Signs of Hamilton's unit squares (Section 2, `main.tex:106`)**
   - **Preprint text**: Displays $e_1^2 = e_2^2 = e_3^2 = 1$.
   - **Formalization**: Hamilton's multiplication rules ($e_1 e_2 = -e_2 e_1 = e_3$, $e_2 e_3 = -e_3 e_2 = e_1$, $e_3 e_1 = -e_1 e_3 = e_2$) and the Cayley–Dickson multiplication formula on the immediately following lines require $e_1^2 = e_2^2 = e_3^2 = -1$ (`quatE1_sq`, `quatE2_sq`, `quatE3_sq`; counterexample: `erratum_quat_unit_sq_ne_one`).

2. **Phase factor in inverse-parameter kernel inversion (Definition 3.2, Eq. (3.3), `main.tex:156–163`)**
   - **Preprint text**: States $\mathcal{K}^{e_2}_{\Lambda^{-1}}(w, t) = \mathcal{K}^{-e_2}_\Lambda(t, w) = \overline{\mathcal{K}^{e_2}_\Lambda(t, w)}$ and $f(t) = \int \mathcal{O}^{\mathbb{H}}_\Lambda[f](w)\,\mathcal{K}^{e_2}_{\Lambda^{-1}}(w, t)\,dw$.
   - **Formalization**: Expanding the quadratic exponents using $AD - BC = 1$ yields the exact identity
     $$\mathcal{K}^{e_2}_{\Lambda^{-1}}(w, t) = \overline{\mathcal{K}^{e_2}_\Lambda(t, w)}\,\exp\!\left(-\frac{e_2}{2}(AB q^2 - 2AD p q + CD p^2)\right)$$
     (`qolctKernel1D_inv`; counterexample for $M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $p = 0$, $q = \sqrt{\pi}$: `erratum_inverse_kernel_phase`). Conjugate-kernel inversion holds without any extra phase factor (`qolct1D_inv_ae`, `qolct1D_inv_of_continuous`), while inverse-parameter inversion requires multiplying on the right by $\exp\!\left(\frac{e_2}{2}(AB q^2 - 2AD p q + CD p^2)\right)$ (`qolct1D_inv_compensated_of_continuous`).

3. **Metaplectic phase factor and kernel degeneracy under composition (Definition 3.3, `main.tex:170`)**
   - **Preprint text**: Asserts that $\mathcal{O}^{\mathbb{H}}_\Lambda(\mathcal{O}^{\mathbb{H}}_\Gamma[f]) = \mathcal{O}^{\mathbb{H}}_{\Lambda\Gamma}[f]$ for every $f \in L^1(\mathbb{R}, \mathbb{H})$.
   - **Formalization**: Even when $\Lambda_{0,1} \neq 0$ and $\Gamma_{0,1} \neq 0$, the product matrix $\Lambda\Gamma$ can have $(\Lambda\Gamma)_{0,1} = 0$ (e.g., $\Lambda = \Gamma = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, where $\Lambda\Gamma = -I_2$; counterexample: `erratum_composition_degenerate_B`), so the integral kernel formula with denominator $2B$ is undefined on $\Lambda\Gamma$. Even when $(\Lambda\Gamma)_{0,1} \neq 0$, composition of linear canonical transforms satisfies the metaplectic cocycle law up to a unimodular phase factor.

4. **Auxiliary hypothesis in Moyal's formula (Theorem 3.2, `main.tex:205–219`)**
   - **Preprint text**: Assumes $f, g \in L^1(\mathbb{R}, \mathbb{H}) \cap L^2(\mathbb{R}, \mathbb{H})$ together with $\mathcal{O}^{\mathbb{H}}_\Lambda[f] \in L^1(\mathbb{R}, \mathbb{H})$.
   - **Formalization**: By Plancherel unitarity of `qolct1DLIE` on $L^2(\mathbb{R}, \mathbb{H})$, Moyal's inner-product identity $\langle f, g \rangle = \langle \mathcal{O}^{\mathbb{H}}_\Lambda[f], \mathcal{O}^{\mathbb{H}}_\Lambda[g] \rangle$ holds unconditionally for all $f, g \in L^1(\mathbb{R}, \mathbb{H}) \cap L^2(\mathbb{R}, \mathbb{H})$ (`moyal_qolct1D`) and extends to all $f, g \in L^2(\mathbb{R}, \mathbb{H})$ (`quatL2Inner_qolct1DLIE`).

5. **Parameter matrix and inner automorphism in conjugation symmetry (Lemma 3.1 and Remark 3.3, `main.tex:222–237`)**
   - **Preprint text**: States for $f \in L^p(\mathbb{R}, \mathbb{C})$ ($p = 1, 2$) that $\mathcal{O}^{\mathbb{H}}_\Lambda[\overline{f}](w) = \overline{\mathcal{O}^{\mathbb{H}}_{\Lambda^{-1}}[f](w)}$ (and $\mathcal{O}^{\mathbb{H}}_{\Lambda^{-1}}[\overline{f}](w) = \overline{\mathcal{O}^{\mathbb{H}}_\Lambda[f](w)}$).
   - **Formalization**: Taking the complex conjugate of the kernel replaces $\Lambda = (A, B, C, D, p, q)$ by $\tilde{\Lambda} = (A, -B, -C, D, p, -q)$ (`offsetConj`, `star_qolctKernel1D`), which in general differs from $\Lambda^{-1} = (D, -B, -C, A, Bq - Dp, Cp - Aq)$ whenever $A \neq D$ or $(p, q) \neq (0, 0)$ (counterexample: `erratum_conjugation_inv_matrix_ne`). Moreover, for $\mathbb{C}_{e_1}$-valued signals (corresponding to the paper's $\mathbb{C} = \mathbb{R} \oplus \mathbb{R} e_1$), conjugation negates the $e_1$-component, giving
     $$\mathcal{O}^{\mathbb{H}}_\Lambda[\overline{\iota_{e_1}(f)}](w) = -e_3\,\mathcal{O}^{\mathbb{H}}_{\tilde{\Lambda}}[\iota_{e_1}(f)](w)\,e_3$$
     (`qolct1D_star_quatSlice1`; counterexample on $f(t) = \mathrm{i}\,\mathbf{1}_{[0,1]}(t) \in L^1(\mathbb{R}, \mathbb{C}) \cap L^2(\mathbb{R}, \mathbb{C})$: `erratum_conjugation_quatSlice1_ne`), whereas direct complex conjugation holds on the kernel slice $\mathbb{C}_{e_2}$ (`qolct1D_star_quatSlice2`).

6. **Quaternion convolution definition and convolution theorem (Definition 3.4, Lemma 3.2, Theorem 3.4, `main.tex:238–271`)**
   - **Preprint text**: Defines $(f \ast g) = (f_1 \ast g_1 - \mathcal{O}^{\mathbb{H}}_{\Lambda^{-2}}[\overline{f_2} \ast g_2]) + e_2(f_2 \ast g_1 + \mathcal{O}^{\mathbb{H}}_{\Lambda^{-2}}[\overline{f_1} \ast g_1])$ for $f \in L^2(\mathbb{R}, \mathbb{H})$ and $g \in L^1(\mathbb{R}, \mathbb{H})$, and asserts $\mathcal{O}^{\mathbb{H}}_\Lambda[f \ast g](w) = \mathcal{O}^{\mathbb{H}}_\Lambda[f](w)\,\mathcal{O}^{\mathbb{H}}_\Lambda[g](w)\,\exp\!\left(\frac{e_2}{2B}(2w(Dp - Bq) - Dw^2)\right)$.
   - **Formalization**: Three adjustments are required for the convolution identity to hold:
     1. In Eq. (3.5), the second cross term requires $g_2$ rather than $g_1$ ($\overline{f_1} \ast g_2$).
     2. For matrices with $A + D = 0$ (such as the 1D-QFT matrix $\Lambda = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$), $(\Lambda^{-2})_{0,1} = -(A + D)B = 0$, so $\mathcal{O}^{\mathbb{H}}_{\Lambda^{-2}}$ is singular (`erratum_composition_degenerate_B`); conjugation must instead be pulled back via the unitary involution `olctConjPullbackLp` before convolving.
     3. Because the kernel takes values in $\mathbb{C}_{e_2}$ and $e_1 e_2 = -e_2 e_1$, the transform decouples in the $(1, e_1)$ splitting over $\mathbb{C}_{e_2}$ rather than the $(1, e_2)$ splitting over $\mathbb{C}_{e_1}$. With `qolctConv1D` defined in the $(1, e_1)$ splitting, the exact convolution theorem holds in $L^2(\mathbb{R}, \mathbb{H})$ (`coeFn_qolct1DLIE_qolctConv1DLp`) and pointwise on Schwartz space (`qolct1D_qolctConv1DSchwartz`).

7. **Quaternion product expansion, chirp placement, and $L^2$ hypotheses (Definition 3.5, Lemma 3.3, Theorem 3.5, `main.tex:272–304`)**
   - **Preprint text**: Assumes $f \in L^2(\mathbb{R}, \mathbb{H})$ and $g \in L^1(\mathbb{R}, \mathbb{H})$, writes $\overline{f} g = (\overline{f_1} g_1 + f_2 g_2) + e_2(\overline{f_1} g_2 - f_2 g_1)$, places a frequency-domain exponential inside the time integral in Lemma 3.3, and states $\mathcal{O}^{\mathbb{H}}_\Lambda[\overline{f} g] = \mathcal{O}^{\mathbb{H}}_\Lambda[f] \otimes \mathcal{O}^{\mathbb{H}}_\Lambda[g]$.
   - **Formalization**:
     1. For $f \in L^2$ and $g \in L^1$, the pointwise product $\overline{f} g$ need not belong to $L^1(\mathbb{R}, \mathbb{H})$; the natural integrability hypothesis is $f, g \in L^2(\mathbb{R}, \mathbb{H})$ (by Cauchy–Schwarz).
     2. In Cayley–Dickson form, $\overline{e_2 f_2}(e_2 g_2) = \overline{f_2} g_2$ rather than $f_2 g_2$ (counterexample: `erratum_cayleyDickson_star_mul`).
     3. The product theorem holds with the time-domain quadratic chirp $\exp\!\left(\frac{e_2}{2B}(A t^2 + 2 p t)\right)$ multiplying $\overline{f(t)}\,g(t)$ (`qolct1D_star_mul_chirp_eq_qolctDualConv1D`, `qolct1D_star_mul_chirp_eq_of_integrable`).

## Source & Attribution

- **Title**: *Quaternion Offset Linear Canonical Transform in One dimensional Setting*
- **Author(s)**: Mohammad Younus Bhat, Aamir Hamid Dar
- **Copyright**: Copyright © 2021 Mohammad Younus Bhat, Aamir Hamid Dar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15280 (`arXiv:2110.15280v1`); arXiv `eess.SP` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2110_15280` and its underlying complex one-dimensional offset linear canonical transform libraries (`PaperLib.Analysis.LinearCanonicalTransform.Offset` and `PaperLib.Analysis.LinearCanonicalTransform.OffsetConvolution`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Every compiled definition, lemma, and theorem in `main.tex` (`arXiv:2110.15280v1`, Sections 2–3) is formalized faithfully inside `namespace Papers.arxiv_2110_15280`, with exact mathematical corrections documented in `## Formalization Notes` and witnessed by compiling counterexamples in [`Papers/arxiv_2110_15280/ErrataCounterexamples.lean`](Papers/arxiv_2110_15280/ErrataCounterexamples.lean).

## Module Map

| Module | Content |
|:--- |:--- |
| [`Papers/arxiv_2110_15280.lean`](Papers/arxiv_2110_15280/) | Root export umbrella for `Papers.arxiv_2110_15280` |
| [`Papers/arxiv_2110_15280/CayleyDickson.lean`](Papers/arxiv_2110_15280/CayleyDickson.lean) | Hamilton's units $e_1, e_2, e_3$, complex slices $\mathbb{C}_{e_1}, \mathbb{C}_{e_2}$, Cayley–Dickson $(1, e_2)$ and kernel-slice $(1, e_1)$ splittings, componentwise Bochner integrals, $L^2(\mathbb{R}, \mathbb{H})$ decomposition, and quaternion $L^2$ inner product (Section 2) |
| [`Papers/arxiv_2110_15280/Transform.lean`](Papers/arxiv_2110_15280/Transform.lean) | 1D-QOLCT kernel and integral transform on $L^1(\mathbb{R}, \mathbb{H})$, special cases (1D-QFT, 1D-QLCT, 1D-QFrFT), left $\mathbb{H}$-linearity, unitary $L^2$ equivalence `qolct1DLIE`, Moyal's inner-product formula, conjugate-kernel and phase-compensated inversion, and conjugation symmetries (Section 3: Definitions 3.1–3.3, Theorems 3.1–3.2, Lemma 3.1, Remark 3.3) |
| [`Papers/arxiv_2110_15280/Convolution.lean`](Papers/arxiv_2110_15280/Convolution.lean) | Conjugate-intertwining involutions, chirp-weighted quaternion convolution `qolctConv1D`, Young $L^2 \times L^1 \to L^2$ boundedness, $L^2 \times L^1$ and Schwartz-class pointwise 1D-QOLCT convolution theorems, dual convolution `qolctDualConv1D`, and pointwise $L^2 \times L^2$ 1D-QOLCT product theorems (Section 3: Definitions 3.4–3.5, Lemmas 3.2–3.3, Theorems 3.4–3.5) |
| [`Papers/arxiv_2110_15280/ErrataCounterexamples.lean`](Papers/arxiv_2110_15280/ErrataCounterexamples.lean) | Compiling Lean 4 counterexamples on genuine carriers under all standing assumptions for the statement discrepancies noted in `## Formalization Notes` |
| `## Formalization Notes` | Mathematical notes on statement discrepancies in `arXiv:2110.15280v1` |
