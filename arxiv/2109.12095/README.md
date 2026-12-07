# Convexity of the Berezin Range (`arXiv:2109.12095`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carl C. Cowen and Christopher Felder, *Convexity of the Berezin Range*
(`arXiv:2109.12095`; published in *Linear Algebra and its Applications*, DOI:
`10.1016/j.laa.2022.04.003`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Convexity of the Berezin range*
- **Author(s)**: Carl C. Cowen, Christopher Felder
- **Copyright**: Copyright © 2022 Carl C. Cowen, Christopher Felder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.12095 (`arXiv:2109.12095v1`); DOI: https://doi.org/10.1016/j.laa.2022.04.003; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical theorem, proposition, lemma, corollary, and core definition in
  `Berezin_Range_Cowen_Felder.tex` (`arXiv:2109.12095`, Sections
  1–5 — Definition 1.1, Propositions 3.1, 3.2, and 4.3, Lemma 4.2, Corollary 4.4, Theorems 4.1
  and 4.5, the $2 \times 2$ Elliptical Range Theorem, numerical-range and Berezin-radius bounds,
  and concrete matrix, multiplier, elliptic, and Blaschke operator witnesses) is formalized on
  scalar reproducing kernel Hilbert spaces (`RKHS ℂ H X ℂ`), finite-dimensional Euclidean spaces
  (`EuclideanSpace ℂ (Fin n)` and `Matrix (Fin n) (Fin n) ℂ`), and the classical Hardy Hilbert
  space `TauCeti.HardySpace` ($H^2(\mathbb{D})$ on `Metric.ball (0 : ℂ) 1`) under standard Lean
  axioms.
- **Expository remarks, numerical plots, and open questions**: The historical literature survey in
  Section 2, the exploratory numerical plots of composition operators in Figures 1, 4, and 5
  ($C_{(1+z)^2/4}$, $C_{(4+2z)/(9-z)}$, and $C_{(1+z)/2}$), and open research Questions 5.1–5.7
  (together with their motivating remarks on Bergman spaces and generalized/truncated Toeplitz
  operators in Sections 1 and 5) pose future directions rather than proved theorems or conditional
  hypotheses.

## Module Overview

All paper-specific declarations reside in `namespace Papers.arxiv_2109_12095` and are exported via
`Papers/arxiv_2109_12095.lean`, building on general reproducing kernel Hilbert space infrastructure
in `PaperLib.Analysis.ReproducingKernel.Berezin` and
`PaperLib.Analysis.ReproducingKernel.Multiplier`:

| Source Section (`Berezin_Range_Cowen_Felder.tex`, `arXiv:2109.12095`) | Lean Module | Main Formalized Results |
| :--- | :--- | :--- |
| §1 (``), Def. 1.1; §2.1, $B(T) \subseteq W(T)$; §5, $b(T) \le w(T)$ | `PaperLib/Analysis/ReproducingKernel/Berezin.lean` | `RKHS.berezinSymbol`, `RKHS.berezinSet`, `RKHS.berezinNumber`, `RKHS.berezinSet_subset_numericalRange`, `RKHS.berezinNumber_le_numericalRadius`, `RKHS.instRKHSEuclideanSpace`, `TauCeti.HardySpace.instRKHS`, `TauCeti.HardySpace.berezinSymbol_eq_berezinTransform`, `TauCeti.HardySpace.berezinSet_eq_berezinRange`, `TauCeti.HardySpace.berezinNumber_eq_berezinRadius` |
| §3, general RKHS multipliers, Euclidean matrix Berezin sets & Hardy monomials | `PaperLib/Analysis/ReproducingKernel/Multiplier.lean` | `RKHS.IsScalarMultiplier`, `RKHS.multipliers`, `RKHS.mulOp` (automatic boundedness via the closed graph theorem), `RKHS.berezinSymbol_mulOp_of_mem_multipliers`, `RKHS.berezinSet_mulOp_of_mem_multipliers`, `RKHS.convex_berezinSet_mulOp_of_mem_multipliers_iff`, `RKHS.berezinSet_toEuclideanCLM`, `RKHS.convex_berezinSet_toEuclideanCLM_iff`, `TauCeti.HardySpace.hardyBasis_mem_multipliers` |
| §1 (Szegő kernel); §2.1 (Elliptical Range Theorem & normalized-kernel superposition obstruction); §3.1 (``, Prop. 3.1 & trace); §3.2 (``, Prop. 3.2 ``); §4 (`RKHS` bridges); §5 (`b(T) < w(T)`) | `Papers/arxiv_2109_12095/Multipliers.lean` | `szego_scalarKer_apply`, `norm_sq_szego_scalarKer`, `rkhsBerezinRange_subset_numericalRange_hardySpace`, `numericalRange_complexMatrix_fin_two_eq_ellipticalDisk`, `normalize_smul_normKerFun_add_smul_notMem_range`, `berezinRange_complexMatrix`, `convex_berezinRange_complexMatrix_iff`, `complexMatrix_trace_eq_sum_berezinTransform`, `complexMatrix_trace_eq_sum_berezinRange`, `one_finTwo_trace_ne_sum_berezinRange`, `convex_berezinRange_complexMulOp_iff`, `convex_berezinRange_mulOp_hardyCoordMultiplier`, `not_convex_berezinRange_mulOp_hardyQuadraticMultiplier`, `berezinRadius_lt_numericalRadius_shiftFinTwo`, `convex_rkhsBerezinRange_ellipticCompositionOp_iff`, `re_rkhsBerezinTransform_blaschkeCompositionOp`, `im_rkhsBerezinTransform_blaschkeCompositionOp`, `conj_mem_rkhsBerezinRange_blaschkeCompositionOp`, `ofReal_re_rkhsBerezinTransform_mem_blaschke`, `convex_rkhsBerezinRange_blaschkeCompositionOp_iff` |
| §4.1 (Elliptic symbols, Thm. 4.1 ``); §4.2 (Blaschke factor symbols, Lem. 4.2 ``, Prop. 4.3 ``, Cor. 4.4, Thm. 4.5 ``) | `Papers/arxiv_2109_12095/Composition.lean` | `ellipticSymbol`, `ellipticCompositionOp`, `berezinTransform_ellipticCompositionOp`, `berezinRange_ellipticCompositionOp_one`, `berezinRange_ellipticCompositionOp_neg_one`, `convex_berezinRange_ellipticCompositionOp_iff`, `blaschkeSymbol`, `blaschkeCompositionOp`, `blaschkeBerezinConst`, `re_berezinTransform_blaschkeCompositionOp`, `im_berezinTransform_blaschkeCompositionOp`, `not_re_berezinTransform_blaschke_eq_misparenthesized`, `conj_mem_berezinRange_blaschkeCompositionOp`, `conj_image_berezinRange_blaschkeCompositionOp`, `ofReal_re_berezinTransform_mem_berezinRange_blaschke`, `radial_image_berezinTransform_blaschkeCompositionOp`, `convex_berezinRange_blaschkeCompositionOp_iff` |

## Formalization Notes

1. **Parenthesization in Lemma 4.2 (`Berezin_Range_Cowen_Felder.tex:367`, `arXiv:2109.12095`)**:
   In the statement of Lemma 4.2 (``), the displayed real-part formula omits
   an opening parenthesis after `c_{\alpha,z}` and places an extra closing parenthesis after
   `\Re\{\overline{\alpha} z\}`. Both the proof of Lemma 4.2 (line 398) and its application in the
   proof of Theorem 4.5 (line 453) use the intended grouping
   $c_{\alpha,z}\bigl((1 - |z|^2)(1 - \mathrm{Re}(\overline{\alpha} z)) + 2\,(\mathrm{Im}(\overline{\alpha} z))^2\bigr)$.
   Reading line 367 multiplicatively as
   $c_{\alpha,z}(1 - |z|^2)\bigl((1 - \mathrm{Re}(\overline{\alpha} z)) + 2\,(\mathrm{Im}(\overline{\alpha} z))^2\bigr)$
   fails at $\alpha = i/2, z = 1/2 \in \mathbb{D}$ ($81/104 \neq 21/26$), verified in
   `Papers.arxiv_2109_12095.not_re_berezinTransform_blaschke_eq_misparenthesized`, while
   `Papers.arxiv_2109_12095.re_berezinTransform_blaschkeCompositionOp` proves the intended
   identity for all $\alpha, z \in \mathbb{D}$.
2. **Distinct-diagonal condition for matrix trace recovery (`Berezin_Range_Cowen_Felder.tex:244`, `arXiv:2109.12095`)**:
   Section 3.1 remarks that the trace of a matrix $A \in M_n(\mathbb{C})$ can be recovered as the
   sum over the elements of its Berezin range $B(A) = \{a_{jj} : j = 1, \dots, n\}$. Because
   $B(A)$ is a set without multiplicity, repeated diagonal entries collapse: for $I_2$,
   $\mathrm{tr}(I_2) = 2$ while $\sum_{z \in B(I_2)} z = 1$, verified in
   `Papers.arxiv_2109_12095.one_finTwo_trace_ne_sum_berezinRange`. Summing the Berezin transform
   over the index set holds unconditionally in
   `Papers.arxiv_2109_12095.complexMatrix_trace_eq_sum_berezinTransform`, and summing over the
   set $B(A)$ holds whenever `Function.Injective A.diag` in
   `Papers.arxiv_2109_12095.complexMatrix_trace_eq_sum_berezinRange`.
