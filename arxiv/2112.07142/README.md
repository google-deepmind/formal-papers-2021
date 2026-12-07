# $L^{2}$-blowup estimates of the plate equation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ryo Ikehata, *$L^{2}$-blowup estimates of the plate equation* (`arXiv:2112.07142`).

## Source & Attribution

- **Title**: *$L^{2}$-blowup estimates of the plate equation*
- **Author**: Ryo Ikehata
- **Copyright**: Copyright © 2021 Ryo Ikehata (retained under the Creative Commons license below)
- **Source**: [arXiv:2112.07142v3](https://arxiv.org/abs/2112.07142v3) (`https://arxiv.org/abs/2112.07142`, arXiv `math.AP`, submitted 2021-12-13, updated 2022-04-27)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: This adapted formalization is provided "as-is" without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
- **Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original author nor the licensor endorses this adapted work or the use of it.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, remark examples, and non-vacuity witnesses in the compiled preprint `main.tex` for the whole-space Cauchy problem of the biharmonic plate equation

$$u_{tt} + \Delta^{2} u = 0, \qquad u(0, x) = u_{0}(x), \qquad u_{t}(0, x) = u_{1}(x)$$

with initial data $(u_{0}, u_{1}) \in W^{2,2}(\mathbb{R}^{n}) \times L^{2}(\mathbb{R}^{n})$. All declarations are proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and no external axiomatic pillars or unproven conjectures.

## Mathematical Overview

1. **Cauchy problem & energy conservation** (`PaperLib.Analysis.PDE.BiharmonicWave`):
   Weak/energy solutions $u \in C(\mathbb{R}; W^{2,2}(\mathbb{R}^{n})) \cap C^{1}(\mathbb{R}; L^{2}(\mathbb{R}^{n}))$ exist globally and uniquely via Fourier multipliers, satisfy energy conservation $E(t) = E(0)$ where $E(t) = \frac{1}{2}(\|u_{t}(t)\|_{L^{2}}^{2} + \|\Delta u(t)\|_{L^{2}}^{2})$, and obey the angular-frequency representation $\mathcal{F}_{\mathrm{ang}}(u(t))(\xi) = \cos(t\|\xi\|^{2})\hat{u}_{0}(\xi) + t\,\mathrm{sinc}(t\|\xi\|^{2})\hat{u}_{1}(\xi)$.
2. **Higher dimensions $n \ge 5$ and $n \ge 4$ counterexample** (`HigherDim`):
   Using the Davies–Hinz second-order Rellich inequality and the temporal primitive $U(t) = \int_{0}^{t} u(s)\,ds$, global $L^{2}$-boundedness holds for $\|x\|^{2}u_{1} \in L^{2}(\mathbb{R}^{n})$ (and also independently via Fourier analysis for $u_{1} \in L^{1}(\mathbb{R}^{n})$). For $n \ge 4$, the critical function $(1 + \|x\|^{2})^{-n/2}(\log(2 + \|x\|^{2}))^{-1}$ shows $\|x\|^{2}u_{1} \in L^{2}$ with $u_{1} \in L^{2}$ does not imply $u_{1} \in L^{1}$.
3. **Infinite-time $L^{2}$-blowup for $1 \le n \le 4$** (`LowerDimBlowup`):
   Sharp matching upper ($L^{1} \times L^{1}$) and lower ($L^{1} \times L^{1,1}$) $L^{2}$-growth rates $t^{1 - n/4}$ for $n = 1, 2, 3$ and $\sqrt{\log t}$ at the critical dimension $n = 4$ when $\int_{\mathbb{R}^{n}} u_{1} \ne 0$.
4. **Weighted-moment $L^{2}$-boundedness & examples** (`MomentBoundedness`):
   Vanishing total mass $\int u_{1} = 0$ with $u_{1} \in L^{1,\gamma}$ ($\gamma \in (0, 1]$ for $n = 4$, $\gamma \in (1/2, 1]$ for $n = 3$) restores global $L^{2}$-boundedness; for $n = 1, 2$, vanishing zeroth and first moments ($\gamma \in (1, 2]$ for $n = 2$, $\gamma \in (3/2, 2]$ for $n = 1$) give global $L^{2}$-boundedness, illustrated by compactly supported odd-derivative ($n = 1$) and product-derivative ($n = 2$) test data.
5. **Sharp 1D/2D lower bounds & witnesses** (`SharpLowerBounds`):
   When $u_{1} \in L^{1,2}(\mathbb{R}^{n})$ ($n = 1, 2$) has nonvanishing zeroth or first moment, $\|u(t)\|_{L^{2}}$ grows at least like $|\int x u_{1}| t^{1/4} + |\int u_{1}| t^{3/4}$ ($n = 1$) or $(|\int x_{1} u_{1}| + |\int x_{2} u_{1}|)\sqrt{\log t} + |\int u_{1}|\sqrt{t}$ ($n = 2$), verified on explicit Gaussian and vanishing-mass odd-moment Cauchy data.

## Module & Source Correspondence

| Source Location | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, Cauchy problem and energy conservation (Eqs. (1.1)–(1.3)) | `IsPlateEnergySolution`, `plateEnergy`, `existsUnique_isPlateEnergySolution`, `plateEnergy_eq_zero` | `PaperLib.Analysis.PDE.BiharmonicWave` |
| Section 1, initial-data norm $I_{0,n}$ | `Papers.arxiv_2112_07142.ikehataInitNorm` | `Papers.arxiv_2112_07142.LowerDimBlowup` |
| Section 1, Theorem 1.1 | `Papers.arxiv_2112_07142.theorem_one_one_upper`, `theorem_one_one_lower`, `theorem_one_one` | `Papers.arxiv_2112_07142.LowerDimBlowup` |
| Section 1, Theorem 1.2 | `Papers.arxiv_2112_07142.theorem_one_two_upper`, `theorem_one_two_lower`, `theorem_one_two` | `Papers.arxiv_2112_07142.LowerDimBlowup` |
| Section 1, Theorem 1.3 | `Papers.arxiv_2112_07142.theorem_one_three` | `Papers.arxiv_2112_07142.MomentBoundedness` |
| Section 1, Theorem 1.4 | `Papers.arxiv_2112_07142.theorem_one_four` | `Papers.arxiv_2112_07142.MomentBoundedness` |
| Section 1, Examples (Eq. (1.4)) | `Papers.arxiv_2112_07142.vanishing_moments_odd_deriv_dim_one`, `vanishing_moments_prod_deriv_dim_two` | `Papers.arxiv_2112_07142.MomentBoundedness` |
| Section 1, Theorem 1.5 | `Papers.arxiv_2112_07142.theorem_one_five_part_one`, `theorem_one_five_part_two`, `theorem_one_five` | `Papers.arxiv_2112_07142.SharpLowerBounds` |
| Section 2, Lemma 2.1 | `Papers.arxiv_2112_07142.lemma_two_one` | `Papers.arxiv_2112_07142.HigherDim` |
| Section 2, Eq. (2.3) | `Papers.arxiv_2112_07142.primitive_energy_identity` | `Papers.arxiv_2112_07142.HigherDim` |
| Section 2, Proposition 2.1 | `Papers.arxiv_2112_07142.proposition_two_one` | `Papers.arxiv_2112_07142.HigherDim` |
| Section 2, Remark 2.2 | `Papers.arxiv_2112_07142.remark_two_two` | `Papers.arxiv_2112_07142.HigherDim` |
| Section 2, Lemma 2.2 | `Papers.arxiv_2112_07142.lemma_two_two` | `Papers.arxiv_2112_07142.HigherDim` |
| Section 3, Lemma 3.1 | `Papers.arxiv_2112_07142.lemma_three_one` | `Papers.arxiv_2112_07142.LowerDimBlowup` |
| Section 3, Lemma 3.2 | `Papers.arxiv_2112_07142.lemma_three_two` | `Papers.arxiv_2112_07142.LowerDimBlowup` |
| Section 4, Lemma 4.1 | `Papers.arxiv_2112_07142.lemma_four_one` | `Papers.arxiv_2112_07142.LowerDimBlowup` |
| Section 4, Lemma 4.2 | `Papers.arxiv_2112_07142.lemma_four_two` | `Papers.arxiv_2112_07142.LowerDimBlowup` |
| Section 4, Proposition 4.1 | `Papers.arxiv_2112_07142.proposition_two_two` | `Papers.arxiv_2112_07142.HigherDim` |
| Section 5, Lemma 5.1 | `Papers.arxiv_2112_07142.lemma_five_one` | `Papers.arxiv_2112_07142.MomentBoundedness` |
| Non-vacuity witnesses | `exists_fin_five_gaussian_higherDim_witness`, `exists_nontrivial_theorem_one_three_witness`, `exists_nontrivial_theorem_one_four_witness`, `exists_gaussian_blowup_witness_dim`, `exists_odd_moment_blowup_witness_dim_one_two` | `HigherDim`, `MomentBoundedness`, `SharpLowerBounds` |

## Formalization Notes

- **Lemma 5.1 and global-in-time bounds (`MomentBoundedness.lean`)**: `Papers.arxiv_2112_07142.lemma_five_one` makes explicit the positivity condition `0 < C` for the constant in Lemma 5.1 (where the preprint omits `0` after `C = C_\gamma >`). In addition, `theorem_one_three` and `theorem_one_four` are proved for all `t : ℝ`, generalizing `t ∈ (0, ∞)`.
- **Section 5 proof details for Theorem 1.5 (`SharpLowerBounds.lean`)**: Minor typographical slips in the Section 5 proof of Theorem 1.5—a duplicate equation label in Eq. (1.5)/(1.6), a `+i` versus `-i` sign in the first-moment Taylor term (whose modulus squared is unaffected), and writing $\mathbf{R}^4$ in place of $\mathbf{R}^2$ in one integral in part (2)—do not affect the theorem statements or their formalization.
