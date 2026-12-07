# A Note on the 2-Dual Space of $L^p[0,1]$ (`arXiv:2106.04394v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization under standard Lean axioms of Akshay S. Rane's paper *"A note on the 2-dual space of $L^p[0,1]$"* (`arXiv:2106.04394v1`, `main.tex`), built on the general $n$-normed and $n$-dual space library in `PaperLib.Analysis.NNormedSpace.Defs`, `PaperLib.Analysis.NNormedSpace.BoundedFunctional`, and `PaperLib.Analysis.NNormedSpace.GahlerDual`.

## Scope & Verification Status

All compiled definitions, remarks, norm equivalences, and forward isometric embeddings in `main.tex` (lines 1–390) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For `p = 1, q = ∞` (`main.tex`, line 266), `lpKernelSpaceInftyEquivBilin` establishes the full isometric linear isomorphism between $Y_{[0,1]\times[0,1]}^\infty$ and the $(2, 1)$-dual space of $(L^1[0,1], \lVert \cdot \rVert_1)$. Where Theorem 2.1 and Corollaries 2 and 4 assert surjectivity of the integral-kernel representation onto the $(2, 1)$-, Gähler $(2, 2)$-, and Gunawan $(2, 2)$-dual spaces of $L^p[0,1]$ for $1 < p < \infty$, the formalization proves the exact isometric linear embeddings (`lpKernelSpaceToBilinLI`, `lpAntisymmKernelToGahlerDualLI`, `lpAntisymmKernelToGunawanDualLI`) and includes explicit disproofs of surjectivity for every $2 \le p < \infty$ (in particular $p = 2, q = 2$); see `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.NNormedSpace.Defs` | General linear $n$-norms (`NNorm n X`, `NNorm.ofHeadLast`, `nnormCons`), slot calculus, auxiliary seminorms, and `NNormedSpace`. |
| `PaperLib.Analysis.NNormedSpace.BoundedFunctional` | Bounded multilinear $n$-functionals (`NormedSpace.BoundedNFunctional`), Banach completeness of the $(n, n)$-dual, $(n, 1)$- and $(n, n)$-quotient supremum norm formulas, and dual equivalence under equivalent $n$-norms. |
| `PaperLib.Analysis.NNormedSpace.GahlerDual` | Gähler's canonical $2$-norm on any real normed space, the Pangalela–Gunawan characterization of Gähler's $2$-dual via antisymmetric continuous bilinear forms with sharp universal bounds $(1/2)\lVert B_f\rVert \le \lVert f\rVert_{\mathrm{G}} \le \lVert B_f\rVert$, and planar sharpness witnesses on $\ell^2_2$ and $\ell^\infty_2$. |
| `Papers.arxiv_2106_04394.GahlerTwoNorm` | Lebesgue unit-interval bridge, linear independence of the first two Haar functions, and Gähler's $2$-norm $\lVert x_1, x_2\rVert_p^G$ on $L^p[0,1]$ ($1 \le p < \infty$) identified with `NormedSpace.gahlerTwoNorm`. |
| `Papers.arxiv_2106_04394.GunawanTwoNorm` | Gunawan's $2$-norm $\lVert x_1, x_2\rVert_p^H$ on $L^p[0,1]$ ($1 \le p < \infty$), wedge-product $L^p(I \times I)$ norm representation, non-degeneracy, and bundled `NNorm 2` structure. |
| `Papers.arxiv_2106_04394.SemiInnerAndEquivalence` | Remark 1.1 (degeneracy and antisymmetry of bounded $n$-functionals), Miličić's semi-inner product $g(x, y)$, $g$-orthogonality, Gram–Schmidt projection, $2$-rectangle volume bound $V(x_1, x_2) \le \lVert x_1, x_2\rVert_p^G$, Theorem 2.2 ($\lVert \cdot, \cdot\rVert_p^H \sim \lVert \cdot, \cdot\rVert_p^G$), and Theorem 2.3 (Gähler $2$-dual characterization). |
| `Papers.arxiv_2106_04394.KernelSpaces` | Integral-kernel operators $T_\theta : L^p[0,1] \to L^q[0,1]$ and normed kernel quotient spaces $Y_{[0,1]\times[0,1]}^q$ ($1 < p < \infty$) and $Y_{[0,1]\times[0,1]}^\infty$ ($p = 1$). |
| `Papers.arxiv_2106_04394.Theorem21` | Theorem 2.1: forward isometric linear embeddings of $Y^q$ and $Y^\infty$ into the $(2, 1)$-dual of $L^p[0,1]$. |
| `Papers.arxiv_2106_04394.L1KernelDual` | Surjectivity of `lpKernelSpaceInftyToBilinLI` and full isometric linear equivalence `lpKernelSpaceInftyEquivBilin` ($Y_{[0,1]\times[0,1]}^\infty \simeqₗᵢ[ℝ] (2, 1)$-dual of $L^1[0,1]$, `main.tex`, line 266). |
| `Papers.arxiv_2106_04394.Theorem21Counterexample` | Dyadic-average impossibility lemma and counterexamples disproving surjectivity of `lpKernelSpaceToBilinLI` in Theorem 2.1 for $2 \le p < \infty$ (and $p = 2, q = 2$). |
| `Papers.arxiv_2106_04394.AntisymmKernelsAndCorollaries` | Antisymmetric kernel subspace $Z_{[0,1]\times[0,1]}^q$, Corollaries 1–4 (norm equivalences and isometric linear embeddings into the Gähler and Gunawan $2$-duals), and Haar non-vacuity witness. |
| `Papers.arxiv_2106_04394.CorollariesCounterexample` | Skew half-interval swap functional and counterexamples disproving surjectivity of `lpAntisymmKernelToGahlerDualLI` and `lpAntisymmKernelToGunawanDualLI` in Corollaries 2 and 4 for $2 \le p < \infty$ (and $p = 2, q = 2$). |
| `Papers.arxiv_2106_04394` | Top-level entry module re-exporting all formalization modules. |

## Source Correspondence

- **Section 1 (`main.tex`, lines 154–172)**: Gähler and Gunawan $2$-norms on $L^p[0,1]$ (`lpGahlerTwoNorm`, `lpGunawanTwoNorm`).
- **Section 1, Remark 1.1 (`main.tex`, lines 187–190)**: `boundedNFunctional_eq_zero_of_not_linearIndependent`, `boundedNFunctional_comp_perm`, `boundedTwoFunctional_swap`.
- **Section 2 (`main.tex`, lines 206–216)**: Kernel spaces $Y_{[0,1]\times[0,1]}^q$ and $Y_{[0,1]\times[0,1]}^\infty$ (`LpKernelSpace`, `IsLpKernel`, `IsLpKernelInfty`).
- **Section 2, Theorem 2.1 (`main.tex`, lines 218–266)**: `lpKernelSpaceToBilinLI`, `lpKernelSpaceInftyToBilinLI`, `surjective_lpKernelSpaceInftyToBilinLI`, `lpKernelSpaceInftyEquivBilin`, `not_exists_kernel_innerProductTwoFunctional`, `not_exists_kernel_innerProductTwoFunctional_two`, `not_surjective_lpKernelSpaceToBilinLI`, `not_surjective_lpKernelSpaceToBilinLI_two`.
- **Section 2 (`main.tex`, lines 268–290)**: Miličić's semi-inner product $g(x, y)$, Gram–Schmidt projection, and $V(x_1, x_2) \le \lVert x_1, x_2\rVert_p^G$ (`lpSemiInner`, `lpGramSchmidtProj`, `lpParallelogramVol2_le_lpGahlerTwoNormFun`).
- **Section 2, Theorem 2.2 (`main.tex`, lines 292–295)**: `lpGunawanTwoNormFun_equiv_lpGahlerTwoNormFun`, `lpGunawanTwoNorm_equiv_lpGahlerTwoNorm`.
- **Section 2, Theorem 2.3 (`main.tex`, lines 298–303)**: `exists_bound_lpGahlerTwoNorm_iff`, `norm_toContinuousBilin_lpGahlerTwoNorm_bounds`, `lpGahlerDualEquivAntisymmBilin`.
- **Section 2, Corollaries 1–4 (`main.tex`, lines 305–328)**: `LpAntisymmKernelSpace`, `lpAntisymmKernelGahlerNorm_equiv`, `lpAntisymmKernelToGahlerDualLI`, `lpAntisymmKernelGunawanNorm_equiv`, `lpAntisymmKernelToGunawanDualLI`, `not_exists_kernel_skewHalfSwapTwoFunctional`, `not_exists_kernel_skewHalfSwapTwoFunctional_two`, `not_surjective_lpAntisymmKernelToGahlerDualLI`, `not_surjective_lpAntisymmKernelToGahlerDualLI_two`, `not_surjective_lpAntisymmKernelToGunawanDualLI`, `not_surjective_lpAntisymmKernelToGunawanDualLI_two`.

## Notational Clarifications in the Source

- `main.tex`, line 216: $\lVert \theta \rVert_{Y_{[0,1]\times[0,1]}^\infty}$ is written with $\sup_{\lVert x \rVert_p = 1}$ and $\sup_{u \in [0,1]} \lvert \int_0^1 x(u) \theta(u,v)\,du \rvert$, whereas line 214 specifies that $\theta$ is essentially bounded on $[0,1]\times[0,1]$ and that $p=1$; `lpKernelNormFun_infty_eq_sSup` formalizes the intended $L^1 \to L^\infty$ operator norm $\sup_{\lVert x \rVert_1 = 1} \operatorname{ess\,sup}_{v \in [0,1]} \lvert \int_0^1 x(u) \theta(u,v)\,du \rvert$.
- `main.tex`, line 233: the denominator in $\lvert f(x, y) \rvert / (\lVert x \rVert_p \lVert y \rVert_q)$ has a misprint $\lVert y \rVert_q$ for $\lVert y \rVert_p$ (matching line 228 and line 236).
- `main.tex`, lines 309 and 321: the norms on $Z_{[0,1]\times[0,1]}^q$ are printed as $\lVert \cdot \rVert_{Y_{[0,1]\times[0,1]}^q}^G$ and $\lVert \cdot \rVert_{Y_{[0,1]\times[0,1]}^q}^H$ in the display formulas and $\lVert \cdot \rVert_{Z_{[0,1]\times[0,1]}^q}^G$ and $\lVert \cdot \rVert_{Z_{[0,1]\times[0,1]}^q}^H$ in the surrounding text (`lpAntisymmKernelGahlerNorm`, `lpAntisymmKernelGunawanNorm`).

## Formalization Notes

The notes below document mathematical discrepancies in Akshay S. Rane, *"A note on the 2-dual space of $L^p[0,1]$"* (`arXiv:2106.04394v1`, `main.tex`).

### 1. Non-surjectivity of kernel representations in Theorem 2.1 and Corollaries 2 and 4 (`2 \le p < \infty`)

- **Location**: `main.tex:218` (lines 218–264, `arXiv:2106.04394v1`), `main.tex:315` (Corollary 2, lines 315–317), and `main.tex:326` (Corollary 4, lines 326–328).
- **Statement in source**:
  - Theorem 2.1 (`main.tex:218`) asserts that for $1 < p < \infty$, the $(2,1)$-dual space of $(L^p[0,1], \lVert \cdot \rVert_p)$ is isometrically bijective to $(Y_{[0,1]\times[0,1]}^q, \lVert \cdot \rVert_{Y_{[0,1]\times[0,1]}^q})$ via $f_\theta(x, y) = \int_0^1 \int_0^1 x(u) y(v) \theta(u, v)\,du\,dv$.
  - Corollaries 2 and 4 (`main.tex:315`, `main.tex:326`) deduce that the Gähler $2$-dual space of $(L^p[0,1], \lVert \cdot, \cdot \rVert_p^G)$ and the Gunawan $2$-dual space of $(L^p[0,1], \lVert \cdot, \cdot \rVert_p^H)$ are isometrically isomorphic to $(Z_{[0,1]\times[0,1]}^q, \lVert \cdot \rVert_{Z^q}^G)$ and $(Z_{[0,1]\times[0,1]}^q, \lVert \cdot \rVert_{Z^q}^H)$, respectively.
- **Note**:
  - In the converse direction of Theorem 2.1 (`main.tex:249`–`250`), after representing $y \mapsto f(x, y)$ by $z(x) \in L^q[0,1]$ for each $x \in L^p[0,1]$, the proof writes $\theta(u, v) = z(x(u))(v)$, evaluating the operator $z : L^p[0,1] \to L^q[0,1]$ at a scalar value $x(u)$ rather than a function in $L^p[0,1]$. In general, a bounded linear operator $z : L^p[0,1] \to L^q[0,1]$ need not be an integral operator with a measurable kernel $\theta : [0,1] \times [0,1] \to \mathbb{R}$.
  - Specifically, under all standing assumptions of the paper, for every $2 \le p < \infty$ (in particular $p = 2, q = 2$):
    1. For Theorem 2.1 (`main.tex:218`), the canonical inner-product $2$-functional $f(x, y) = \int_0^1 x(u) y(u)\,du$ is bounded on $(L^p[0,1], \lVert \cdot \rVert_p)$ with norm $1$ (corresponding to the identity operator $z = \mathrm{id} : L^2[0,1] \to L^2[0,1]$ when $p = 2$), yet no measurable kernel $\theta : [0,1] \times [0,1] \to \mathbb{R}$ satisfies $\int_0^1 (\int_0^1 x(u) \theta(u, v)\,du) y(v)\,dv = f(x, y)$ for all $x, y \in L^p[0,1]$ (any such $\theta$ would force $\int_{I_{m,k}} \theta(u, v)\,du = \mathbf{1}_{I_{m,k}}(v)$ for all dyadic subintervals $I_{m,k}$ at almost every $v$, contradicting Lebesgue integrability of $u \mapsto \theta(u, v)$ as $m \to \infty$).
    2. For Corollaries 2 and 4 (`main.tex:315`, `main.tex:326`), let $\sigma : [0,1] \to [0,1]$ be the measure-preserving half-interval swap $\sigma(u) = u + 1/2$ on $[0, 1/2)$ and $\sigma(u) = u - 1/2$ on $[1/2, 1]$, and let $s(u) = \operatorname{sgn}(1/2 - u)$. Then $f_{\mathrm{skew}}(x, y) = \int_0^1 s(u) x(u) y(\sigma(u))\,du$ is a bounded antisymmetric bilinear $2$-functional on $(L^p[0,1], \lVert \cdot \rVert_p)$ and hence defines a nonzero element of both the Gähler and Gunawan $2$-dual spaces (by Theorem 2.3 and Theorem 2.2), yet no measurable kernel $\theta : [0,1] \times [0,1] \to \mathbb{R}$ represents $f_{\mathrm{skew}}$.
- **Formalization & Counterexamples**:
  - The forward isometric linear embeddings are formalized in `Papers.arxiv_2106_04394.lpKernelSpaceToBilinLI` (Theorem 2.1, for $1 \le p < \infty$; full surjectivity holds and is proved at $p = 1, q = \infty$ in `Papers.arxiv_2106_04394.lpKernelSpaceInftyEquivBilin`), `Papers.arxiv_2106_04394.lpAntisymmKernelToGahlerDualLI` (Corollary 2), and `Papers.arxiv_2106_04394.lpAntisymmKernelToGunawanDualLI` (Corollary 4).
  - The counterexamples disproving kernel representability and surjectivity of these embeddings are formalized in `Papers.arxiv_2106_04394.not_exists_kernel_innerProductTwoFunctional`, `Papers.arxiv_2106_04394.not_exists_kernel_innerProductTwoFunctional_two`, `Papers.arxiv_2106_04394.not_surjective_lpKernelSpaceToBilinLI`, `Papers.arxiv_2106_04394.not_surjective_lpKernelSpaceToBilinLI_two`, `Papers.arxiv_2106_04394.not_exists_kernel_skewHalfSwapTwoFunctional`, `Papers.arxiv_2106_04394.not_exists_kernel_skewHalfSwapTwoFunctional_two`, `Papers.arxiv_2106_04394.not_surjective_lpAntisymmKernelToGahlerDualLI`, `Papers.arxiv_2106_04394.not_surjective_lpAntisymmKernelToGahlerDualLI_two`, `Papers.arxiv_2106_04394.not_surjective_lpAntisymmKernelToGunawanDualLI`, and `Papers.arxiv_2106_04394.not_surjective_lpAntisymmKernelToGunawanDualLI_two`.
  - No downstream claims follow Corollaries 2 and 4 in `main.tex`; all sound results (including Corollaries 1 and 3, the $L^1$/$Y^\infty$ isometric bijection, and the forward isometric embeddings of Theorem 2.1, Corollary 2, and Corollary 4) are formalized.

## Source & Attribution

- **Title**: *A note on the 2-dual space of $L^p[0,1]$*
- **Author(s)**: Akshay S. Rane
- **Copyright**: Copyright © 2021 Akshay S. Rane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04394 (`arXiv:2106.04394v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
