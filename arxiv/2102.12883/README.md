# Formalization of `arXiv:2102.12883` — *Totally real Thue inequalities over imaginary quadratic fields: an improvement*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: István Gaál, Borka Jadrijević, and László Remete, *Totally real Thue inequalities over
  imaginary quadratic fields: an improvement*
  ([arXiv:2102.12883v1](https://arxiv.org/abs/2102.12883), *Glasnik Matematički* 55(2), 2020,
  191–194, DOI: `10.3336/gm.55.2.02`)
- **Root module**: `Papers/arxiv-2102.12883.lean` (`Papers.arxiv_2102_12883`)
- **Namespace**: `Papers.arxiv_2102_12883`
- **Scope**: Complete formalization of all results in `arXiv:2102.12883v1` (Section 1 setup,
  Theorem 1 and its proof estimates, Section 2 reduction algorithm Cases A and B, and Remark 2),
  together with concrete non-degenerate witnesses for both congruence classes ($m \equiv 3 \pmod 4$
  and $m \equiv 1, 2 \pmod 4$) and both reducible and $\mathbb{Q}$-irreducible binary forms.

## Source & Attribution

- **Title**: *Totally real Thue inequalities over imaginary quadratic fields: an improvement*
- **Author(s)**: István Gaál, Borka Jadrijević, László Remete
- **Source**: [https://arxiv.org/abs/2102.12883](https://arxiv.org/abs/2102.12883)
  ([`arXiv:2102.12883v1`](https://arxiv.org/abs/2102.12883v1), 2021-02-25; published in *Glasnik
  Matematički*, Vol. 55, No. 2 (2020), pp. 191–194, DOI: `10.3336/gm.55.2.02`)
- **Copyright**: Copyright © 2020–2021 István Gaál, Borka Jadrijević, and László Remete (retained
  by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2102.12883.lean` and
  `Papers/arxiv-2102.12883/**/*.lean`) and accompanying `README.md` are a
  modified, adapted work generated autonomously by AI from the source preprint: informal
  definitions, theorems, algorithms, and proofs were translated into Lean 4 declarations with
  machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation
  with, the original authors or copyright holders.

## Mathematical Overview

Let $F(x, y) \in \mathbb{Z}[x, y]$ be a binary form of degree $n \ge 3$ such that $f(x) = F(x, 1)$
is monic with $n$ distinct real roots $\alpha_1, \ldots, \alpha_n \in \mathbb{R}$, let
$0 < \varepsilon < 1$ and $K \ge 1$, and let $m \ge 1$ be a square-free integer with imaginary
quadratic field $M = \mathbb{Q}(i\sqrt{m})$ and ring of integers $\mathcal{O}_M$.

1. **Carriers and algebraic setup (`Papers/arxiv-2102.12883/Defs.lean`)**:
   - Models $F$ directly as a homogeneous `MvPolynomial (Fin 2) ℤ` (`F.IsHomogeneous n`), deriving
     $\deg f = n$ and the exact factorization $F(x, y) = \prod_{j=1}^n (x - \alpha_j y)$ over
     $\mathbb{R}$ and $\mathbb{C}$ without extra hypotheses.
   - Models $M = \mathbb{Q}(i\sqrt{m})$ directly on the canonical `TauCeti` carrier
     `QuadraticAlgebra ℚ ((-(m : ℤ) : ℤ) : ℚ) 0` (`ImagQuadField m`) and its ring of integers
     `NumberField.RingOfIntegers (ImagQuadField m)` (`𝓞 (ImagQuadField m)`), establishing the
     integral coordinate equivalence `intCoordsEquiv : 𝓞 (ImagQuadField m) ≃ ℤ × ℤ` uniformly
     across $m \equiv 3 \pmod 4$ ($s = 2$) and $m \equiv 1, 2 \pmod 4$ ($s = 1$), the explicit
     basis identities (`coe_eq_of_mod_four_eq_three`, `coe_eq_of_mod_four_ne_three`), the complex
     embedding `complexEmbed m`, and invariance of `‖φ x‖` and `‖F(φ x, φ y)‖` across all
     complex embeddings $\varphi : M \to \mathbb{C}$.
   - Defines the constants $A$ (`rootMinSep`), $B$ (`rootMinProdSep`), $C$ (`constC`), and $G$
     (`constG`) with positivity and sharpness properties.
2. **Theorem 1 and proof estimates (`Papers/arxiv-2102.12883/Theorem1.lean`)**:
   - Proves the unconditional coordinate bounds
     $|F(s x_1 + (s - 1) x_2, s y_1 + (s - 1) y_2)| \le s^n K$ and
     $|F(x_2, y_2)| \le s^n K / (\sqrt{m})^n$ (`abs_eval_re_le`, `abs_eval_im_le`), and the
     product bound
     $|F(s x_1 + (s - 1) x_2, s y_1 + (s - 1) y_2)| \cdot |F(x_2, y_2)| \le s^{2n} K^2 / (2^n (\sqrt{m})^n)$
     (`abs_eval_re_mul_abs_eval_im_le`).
   - Proves the large-$|y|$ linear-form and imaginary-part bounds
     (`exists_index_norm_sub_root_le`, `exists_index_norm_sub_root_le_and_forall_ne`,
     `abs_im_mul_conj_le`) and the three proportionality and vanishing criteria
     (`coord_cross_eq_of_norm_gt`, `re_coord_eq_zero_of_norm_gt`, `im_coord_eq_zero_of_norm_gt`),
     combined in `thue_inequality_reduction` and `thue_inequality_reduction_of_ringHom`.
3. **Irreducible binary form vanishing (`Papers/arxiv-2102.12883/IrreducibleForm.lean`)**:
   - Proves `eval_eq_zero_iff_of_irreducible`, `eval_eq_zero_iff_of_roots_of_irreducible`,
     `natDegree_dehomogenize_eq_of_irreducible`, and `eval_eq_zero_iff_of_form_irreducible`.
4. **Practical reduction algorithm (`Papers/arxiv-2102.12883/Algorithm.lean`)**:
   - Formalizes the completeness, reconstruction soundness, and full solution-set equivalence of
     Section 2's Case A / Case B algorithm (`algorithm_reduction_cases`,
     `algorithm_reduction_cases_of_mod_four_eq_three`,
     `algorithm_reduction_cases_of_mod_four_ne_three`, `algorithm_caseA_of_irreducible`,
     `algorithm_reconstruct_iff`, `algorithm_reconstruct_iff_of_mod_four_eq_three`,
     `algorithm_reconstruct_iff_of_mod_four_ne_three`, `mem_solutionSet_iff_algorithm`).
5. **Remark 2 large-$m$ reduction (`Papers/arxiv-2102.12883/Remark2.lean`)**:
   - Formalizes Remark 2's large-$m$ reduction of the relative inequality over $\mathcal{O}_M$ to
     an absolute inequality over $\mathbb{Z}$ (`threshold_lt_sqrt_pow_iff`,
     `eval_im_eq_zero_of_large_m`, `eq_intCast_of_large_m_of_irreducible`,
     `norm_aeval_le_iff_of_large_m_of_irreducible`,
     `norm_aeval_le_iff_of_sq_mul_rpow_lt_of_irreducible`,
     `norm_aeval_le_iff_of_large_m_of_form_irreducible`).
6. **Concrete non-degenerate witnesses (`Papers/arxiv-2102.12883/Witnesses.lean`)**:
   - Exhibits concrete non-degenerate witnesses verifying joint satisfiability of all hypotheses:
     reducible cubic $x^3 - x y^2$ over $m = 2, 3$ (including all-nonzero coordinates for `(4)`)
     and $\mathbb{Q}$-irreducible totally real cubic $x^3 - 3 x y^2 + y^3$ over $m = 3, 5, 7$.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2102.12883v1`) | Primary Lean Module | Key Declarations (`Papers.arxiv_2102_12883.*`) |
| :--- | :--- | :--- |
| Sec. 1, Binary form $F$, roots $\alpha_i$, constants $A, B, C, G$ (L74–84) | `Papers/arxiv-2102.12883/Defs.lean` | `natDegree_dehomogenize_eq`, `aeval_complex_eq_prod`, `rootMinSep`, `rootMinProdSep`, `constC`, `constG` |
| Sec. 1, Field $M = \mathbb{Q}(i\sqrt{m})$, $\mathcal{O}_M$, parity $s$, `(1)` (L89–116) | `Papers/arxiv-2102.12883/Defs.lean` | `ImagQuadField`, `sParam`, `intCoordsEquiv`, `coord₁`, `coord₂`, `complexEmbed`, `norm_aeval_ringHom_eq` |
| Sec. 1, Theorem 1, `(2)` (L119–125) | `Papers/arxiv-2102.12883/Theorem1.lean` | `abs_eval_re_le`, `abs_eval_im_le`, `thue_inequality_reduction` |
| Sec. 1, Theorem 1, `(3)` (L126–129) | `Papers/arxiv-2102.12883/Theorem1.lean` | `abs_eval_re_mul_abs_eval_im_le`, `thue_inequality_reduction` |
| Sec. 1, Theorem 1, `(4)`, `(5)`, `(6)` (L130–146) | `Papers/arxiv-2102.12883/Theorem1.lean` | `exists_index_norm_sub_root_le_and_forall_ne`, `abs_im_mul_conj_le`, `coord_cross_eq_of_norm_gt`, `re_coord_eq_zero_of_norm_gt`, `im_coord_eq_zero_of_norm_gt`, `thue_inequality_reduction_of_ringHom` |
| Sec. 2, Irreducible vanishing $F(a, b) = 0$ (L264–266) | `Papers/arxiv-2102.12883/IrreducibleForm.lean` | `eval_eq_zero_iff_of_irreducible`, `eval_eq_zero_iff_of_roots_of_irreducible`, `eval_eq_zero_iff_of_form_irreducible` |
| Sec. 2, Reduction algorithm Cases A & B (L250–283) | `Papers/arxiv-2102.12883/Algorithm.lean` | `algorithm_reduction_cases`, `algorithm_reduction_cases_of_mod_four_eq_three`, `algorithm_reduction_cases_of_mod_four_ne_three`, `algorithm_caseA_of_irreducible`, `algorithm_reconstruct_iff`, `mem_solutionSet_iff_algorithm` |
| Sec. 2, Remark 2 (L289–292) | `Papers/arxiv-2102.12883/Remark2.lean` | `threshold_lt_sqrt_pow_iff`, `eval_im_eq_zero_of_large_m`, `eq_intCast_of_large_m_of_irreducible`, `norm_aeval_le_iff_of_large_m_of_irreducible`, `norm_aeval_le_iff_of_sq_mul_rpow_lt_of_irreducible` |
| Intended-domain witnesses | `Papers/arxiv-2102.12883/Witnesses.lean` | `witnessCubicRed_mod_three_I2`, `witnessCubicRed_mod_three_I1`, `witnessCubicRed_mod_three_cross_nonzero`, `witnessCubicRed_mod_two_I2`, `witnessCubicRed_mod_two_I1`, `witnessCubicIrr_thue_m3`, `witnessCubicIrr_remark2_m7`, `witnessCubicIrr_remark2_m5` |

## Formalization Notes

None.
