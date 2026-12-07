# Formalization of arXiv:2106.08016 — *Constraints for the spectra of generators of quantum dynamical semigroups*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Dariusz Chruściński, Ryohei Fujii, Gen Kimura, and Hiromichi Ohno, *Constraints for the spectra of generators of quantum dynamical semigroups* ([arXiv:2106.08016](https://arxiv.org/abs/2106.08016), `arXiv:2106.08016v2`)
- **Source**: `RFunctDynamicalSemigroup_LAA.tex`
- **Root umbrella**: `Papers/arxiv_2106_08016.lean` (`Papers.arxiv_2106_08016`)
- **Reused `PaperLib` and `TauCeti` foundations**:
  - `PaperLib.Analysis.Matrix.{BottcherWenzel,OperatorNormFrobenius,SpectralSet}`
  - `PaperLib.Analysis.OperatorSpace.{Choi,LindbladGenerator}`
  - `PaperLib.RingTheory.PrimeInvolution.Basic`
  - `TauCeti.Analysis.Matrix.{Frobenius,EuclideanLin,SingularValues}`
  - `TauCeti.Analysis.CStarAlgebra.{CStarMatrix,MatrixOrder}`
  - `TauCeti.LinearAlgebra.Matrix.Pauli`

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2106_08016.CKKSOptimalRelaxationConjecture` captures the open Chruściński–Kimura–Kossakowski–Shishido conjecture $r_{\mathrm{opt}}(d) = 1 / d$ ($d \ge 2$, `arXiv:2011.10159`) discussed in Section 6 as an explicit `Prop` definition.

## Source & Attribution

- **Title**: *Constraints for the spectra of generators of quantum dynamical semigroups*
- **Author(s)**: Dariusz Chruscinski, Ryohei Fujii, Gen Kimura, Hiromichi Ohno
- **Copyright**: Copyright © 2021 Dariusz Chruscinski, Ryohei Fujii, Gen Kimura, Hiromichi Ohno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.08016 (`arXiv:2106.08016v2`); DOI: https://doi.org/10.1016/j.laa.2021.08.012; Linear Algebra and its Applications, 630, 293-305 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

All paper-specific declarations are scoped strictly inside `namespace Papers.arxiv_2106_08016`:

1. **Core Definitions (`Defs.lean`) & Structural Properties (`RelaxationFunctional.lean`)**:
   - Formalizes $r(A, B) = \frac{1}{2}\bigl(\langle [B, A], B A \rangle + \langle [B, A^\ast], B A^\ast \rangle\bigr)$ (`relaxationFunctional`), all seven equivalent trace, anticommutator, and commutator identities (``–``), asymmetry (`relaxationFunctional_asymmetry_witness`), quartic scaling (`relaxationFunctional_smul`), unitary invariance (`relaxationFunctional_unitary_conj`), and Cartesian additivity $r(A, B) = r(A_R, B) + r(A_I, B)$ (`relaxationFunctional_eq_add_cartesian`).
2. **Diagonal Case & Böttcher–Wenzel Relations (`DiagonalAndBottcherWenzel.lean`)**:
   - Proves the SVD formula and sharp bounds $0 \le r(A, A) \le \frac{1}{2}\|A\|^4$ (`relaxationFunctional_self_bounds`, `isLeast_relaxationFunctional_self_upper_const`), normal zero-locus characterization `relaxationFunctional A A = 0 ↔ IsStarNormal A`, normal-$B$ commutator reduction $r(A, B) = \frac{1}{2}\|[A, B]\|^2 \le \|A\|^2\|B\|^2$, and Proposition `` (`relaxationFunctional_le_sqrt_two_mul_norm_sq`), building on `PaperLib.Analysis.Matrix.BottcherWenzel`.
3. **Optimal General and Traceless Bounds (`SharpBounds.lean`, `TracelessSharpBounds.lean`)**:
   - Establishes the real-diagonal evaluation `\eqref{eq:gDiagA}` (`relaxationFunctional_diagonal_real`), Proposition `` and Theorem `` (`relaxationFunctional_bounds`, sharp optimal constants $c_\pm = \frac{1 \pm \sqrt{2}}{2}$), and Proposition `` and Theorem `` (`relaxationFunctional_bounds_of_trace_eq_zero`, sharp optimal constants $c'_\pm(n) = \frac{1 \pm \sqrt{2(1 - 1 / n)}}{2}$ for $\mathrm{tr}(A) = 0$, $n = 2$ specialization $0 \le r(A, B) \le \|A\|^2\|B\|^2$, strict tightness over $c_\pm$, and $n \to \infty$ convergence).
4. **Universal Spectral Constraints for Quantum Dynamical Semigroups (`RelaxationRates.lean`, `QubitRelaxationWitnesses.lean`)**:
   - Formalizes the $n^2 - 1$ reduced relaxation rates (`relaxationRateMultiset`) without any diagonalizability assumption on $\mathcal{L}$, proves $\Gamma_\alpha = \sum_k r(u_\alpha, L_k)$ on unit eigenmatrices (`neg_re_eigenvalue_gklsGenerator_eq_sum_relaxationFunctional`), defines the optimal universal relaxation constant $r_{\mathrm{opt}}(n)$ (`optimalRelaxationBound`), proves the standard Lean axioms lower bound $\frac{1}{n} \le r_{\mathrm{opt}}(n)$ (`one_div_card_le_optimalRelaxationBound`), proves Theorem `` (`optimalRelaxationBound_bounds`), deduces $r_{\mathrm{opt}}(2) = \frac{1}{2}$ (`optimalRelaxationBound_of_card_eq_two`), the qubit triangle inequality equivalence (`qubit_relaxationRate_le_add_iff`), and the Bloch transverse–longitudinal relation $T_T \le 2 T_L$ (`qubit_transverse_le_two_mul_longitudinal_time`), and verifies joint intended-domain hypotheses on a non-degenerate coherent + dissipative qutrit QDS (`qutritCoherentDissipativeGenerator`).
5. **Direct Pauli-Basis Qubit Proofs (`QubitPauliExpansion.lean`, `QubitPauliBounds.lean`)**:
   - Formalizes Appendix A (``) on `EuclideanSpace ℂ (Fin 3)` and `Matrix (Fin 2) (Fin 2) ℂ` built on `TauCeti.pauli`, including Lemmas `` and ``, the normalized Pauli basis $\{F_\mu\}_{\mu=0}^3$, the Pauli expansions of $r(A, B)$, orthogonal projection onto $\mathrm{span}_{\mathbb{C}}\{{\bm b}_R, {\bm b}_I\}$, and explicit $2 \times 2$ sharpness witnesses.

## Source-to-Lean Correspondence

All Lean declarations live inside `namespace Papers.arxiv_2106_08016`.

| Paper Item (`RFunctDynamicalSemigroup_LAA.tex`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Defs. ``, ``, ``, ``, ``, `` (lines 81–116) | `Defs.lean`, `RelaxationRates.lean` | `relaxationFunctional`, `Matrix.gklsGenerator`, `relaxationRateMultiset`, `neg_re_eigenvalue_gklsGenerator_eq_sum_relaxationFunctional`, `le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound` |
| Sec. 1 & 4, Thm. `` (``) & Prop. `` (``, ``) | `SharpBounds.lean` | `relaxationFunctional_diagonal_real`, `relaxationFunctional_bounds_of_isHermitian`, `relaxationFunctional_bounds`, `isLeast_relaxationFunctional_upper_const`, `isGreatest_relaxationFunctional_lower_const` |
| Sec. 1 & 4, Thm. `` (``, ``) & Prop. `` (``) | `TracelessSharpBounds.lean` | `relaxationFunctional_bounds_of_trace_eq_zero_of_isHermitian`, `relaxationFunctional_bounds_of_trace_eq_zero`, `relaxationFunctional_bounds_of_trace_eq_zero_of_card_eq_two`, `isLeast_relaxationFunctional_trace_eq_zero_upper_const`, `isGreatest_relaxationFunctional_trace_eq_zero_lower_const`, `tendsto_relaxationTracelessUpper_atTop` |
| Sec. 2, Equivalent forms ``–``, asymmetry, ``, ``, `` (lines 153–192) | `RelaxationFunctional.lean` | `ofReal_relaxationFunctional_eq_trace_expand`, `relaxationFunctional_eq_anticommutator_sub_re_trace`, `relaxationFunctional_eq_norm_commutator_add_re_trace`, `relaxationFunctional_eq_quarter_norm_commutator_add_re_trace`, `relaxationFunctional_asymmetry_witness`, `relaxationFunctional_smul`, `relaxationFunctional_unitary_conj`, `relaxationFunctional_eq_add_cartesian` |
| Sec. 2, Diagonal case `` & Prop. (``, lines 193–230) | `DiagonalAndBottcherWenzel.lean` | `ofReal_relaxationFunctional_self`, `relaxationFunctional_self_eq_zero_iff_isStarNormal`, `relaxationFunctional_self_unitary_mul_diagonal_mul_conjTranspose`, `relaxationFunctional_self_bounds`, `exists_ne_zero_relaxationFunctional_self_eq_half_norm_pow_four`, `isLeast_relaxationFunctional_self_upper_const` |
| Sec. 3, ``, ``, ``, Prop. ``, `` (lines 233–273) | `DiagonalAndBottcherWenzel.lean`, `RelaxationRates.lean` | `Matrix.frobenius_norm_sq_mul_sub_mul_le`, `relaxationFunctional_of_isStarNormal_right`, `relaxationFunctional_le_of_isStarNormal_right`, `isLeast_relaxationFunctional_isStarNormal_right_const`, `relaxationFunctional_le_sqrt_two_mul_norm_sq`, `le_sqrt_two_div_card_mul_sum_relaxationRateMultiset` |
| Sec. 5 & 6, ``, ``, ``, ``, Thm. ``, open gap (lines 379–442) | `RelaxationRates.lean`, `QubitRelaxationWitnesses.lean` | `IsUniversalRelaxationBound`, `optimalRelaxationBound`, `one_div_card_le_optimalRelaxationBound`, `optimalRelaxationBound_of_card_eq_two`, `qubit_relaxationRate_le_add_iff`, `qubit_transverse_le_two_mul_longitudinal_time`, `optimalRelaxationBound_bounds`, `optimalRelaxationBound_enclosure`, `one_div_card_lt_tracelessUpper_of_three_le` |
| App. A, Lemmas `` & ``, ``, ``, ``, `` (lines 456–587) | `QubitPauliExpansion.lean`, `QubitPauliBounds.lean` | `qubit_upper_quadratic_le`, `qubit_lower_quadratic_le`, `qubit_lower_quadratic_eq_of_norm_eq`, `relaxationFunctional_pauliMatrix`, `relaxationFunctional_pauliMatrix_eq_re_crossProduct`, `qubit_relaxationFunctional_bounds_of_trace_eq_zero`, `qubit_relaxationFunctional_bounds` |

## Formalization Notes

Five minor typographical or boundary discrepancies in `RFunctDynamicalSemigroup_LAA.tex` (`arXiv:2106.08016v2`) were identified during formalization, accompanied by compiling Lean 4 counterexamples under all standing and local hypotheses and sharp repaired theorems:

1. **Reciprocal inequality in `\eqref{eq:TlTT}` (`RFunctDynamicalSemigroup_LAA.tex:393-395`, `arXiv:2106.08016v2`)**:
   From the qubit relaxation-rate triangle inequality $\Gamma_1 \le \Gamma_2 + \Gamma_3$ (line 391), setting $\Gamma_2 = \Gamma_3 > 0$ with $T_L = 1 / \Gamma_1$ and $T_T = 1 / \Gamma_2 = 1 / \Gamma_3$ (also clarifying the inline parenthetical `(=1/\Gamma_2 = \Gamma_3)` on line 393) gives $\Gamma_1 \le 2 \Gamma_2$, i.e., $T_T \le 2 T_L$ ($2 T_L \ge T_T$), whereas `\eqref{eq:TlTT}` prints $T_L \ge 2 T_T$. On `Matrix.qubitJumpGenerator` ($L = E_{0,1}$), the reduced relaxation rates are $(\Gamma_1, \Gamma_2, \Gamma_3) = (1, \frac{1}{2}, \frac{1}{2})$ (`Papers.arxiv_2106_08016.relaxationRateMultiset_qubitJumpGenerator`), so $T_L = 1$ and $T_T = 2$. This refutes $T_L \ge 2 T_T$ (`Papers.arxiv_2106_08016.exists_qubit_qds_not_two_mul_transverse_le_longitudinal_time`) and saturates the repaired bound $T_T \le 2 T_L$ (`Papers.arxiv_2106_08016.qubit_transverse_le_two_mul_longitudinal_time`, `Papers.arxiv_2106_08016.exists_qubit_qds_transverse_eq_two_mul_longitudinal_time`).

2. **Typographical exponent in Lemma `` (`RFunctDynamicalSemigroup_LAA.tex:497`, `arXiv:2106.08016v2`)**:
   Line 497 states equality at $x = (\sqrt{2} + 1)|{\bm w}|$ when $|{\bm y}|^2 = |{\bm z}|$, whereas the discriminant $-|{\bm w}|^2 (|{\bm y}|^2 - |{\bm z}|^2)^2$ on line 507 vanishes (for ${\bm w} \neq 0$) iff $|{\bm y}| = |{\bm z}|$. Taking ${\bm y} = (2, 0, 0)$, ${\bm z} = (4, 0, 0)$, and ${\bm w} = (1, 0, 0)$ satisfies $|{\bm y}|^2 + |{\bm z}|^2 = 20 \neq 0$ and $|{\bm y}|^2 = 4 = |{\bm z}|$, refuting equality under $|{\bm y}|^2 = |{\bm z}|$ (`Papers.arxiv_2106_08016.not_qubit_lower_quadratic_eq_of_norm_sq_eq`). The repaired condition $|{\bm y}| = |{\bm z}|$ is proved in `Papers.arxiv_2106_08016.qubit_lower_quadratic_eq_of_norm_eq` and `Papers.arxiv_2106_08016.qubit_lower_quadratic_eq_iff`.

3. **Conjugation of $a_0$ in `\eqref{eq:gBex}` and `\eqref{eq:gBex2}` (`RFunctDynamicalSemigroup_LAA.tex:538,555`, `arXiv:2106.08016v2`)**:
   Under the sesquilinear inner product ${\bm a} \cdot {\bm b} := \sum_{i=1}^3 \overline{a_i} b_i$ (line 468), phase invariance $r(\mathrm{e}^{\mathrm{i}\theta} A, B) = r(A, B)$ requires $a_0$ unconjugated in the cross term (`Papers.arxiv_2106_08016.relaxationFunctional_pauliMatrix` and `Papers.arxiv_2106_08016.relaxationFunctional_pauliMatrix_eq_re_crossProduct`). At $a_0 = \mathrm{i}$, ${\bm a} = (0, 0, \mathrm{i})$, $b_0 = 0$, and ${\bm b} = (1, \mathrm{i}, 0)$, $r(A, B) = 0$ while the printed $\overline{a_0}$ expressions evaluate to $4$ (`Papers.arxiv_2106_08016.not_relaxationFunctional_pauliMatrix_star_im`, `Papers.arxiv_2106_08016.not_relaxationFunctional_pauliMatrix_star_re`), coinciding when $\mathrm{Im}(a_0) = 0$ (`Papers.arxiv_2106_08016.relaxationFunctional_pauliMatrix_of_im_eq_zero`).

4. **Frame orientation in the $2 \times 2$ lower-bound attainment witness (`RFunctDynamicalSemigroup_LAA.tex:581-582`, `arXiv:2106.08016v2`)**:
   Taking a left-handed orthonormal basis $\{{\bm a}, {\bm b}_R, {\bm b}_I\}$ of $\mathbb{R}^3$ gives ${\bm a} \cdot ({\bm b}_R \times {\bm b}_I) = -1$, so at $a_0 = \sqrt{2} + 1$ and $b_0 = 0$, $r(A, B) = 4 + 2\sqrt{2} > 0$ rather than $\frac{1 - \sqrt{2}}{2}\|A\|^2\|B\|^2$ (`Papers.arxiv_2106_08016.qubit_leftHanded_lower_witness_ne_lower_bound`). Using a right-handed orthonormal frame attains the sharp lower bound (`Papers.arxiv_2106_08016.relaxationFunctional_qubitLowerWitness`, `Papers.arxiv_2106_08016.exists_qubit_relaxationFunctional_eq_lower_bound`).

5. **Degenerate $n = 1$ (`[Subsingleton n]`) boundary for best constants, nonzero sharpness, and $1 / n$ formulas (`RFunctDynamicalSemigroup_LAA.tex:118,125,127,133,229,285,327,399`, `arXiv:2106.08016v2`)**:
   All bounds for $r(A, A)$ and general $r(A, B)$ hold for all `[Fintype n]`, and the traceless bounds and Theorem `` hold for all `[Fintype n] [Nonempty n]` ($n \ge 1$). For $n = 1$ (`[Subsingleton n]`), $r(A, B) = 0$ identically, every traceless matrix is $0$, and `relaxationRateMultiset ℒ = 0` so `optimalRelaxationBound n = 0 < 1`: thus $\frac{1 \pm \sqrt{2}}{2}$ and $\frac{1 \pm \sqrt{2(1 - 1 / n)}}{2} = \frac{1}{2}$ fail to be the optimal (`IsLeast`/`IsGreatest`) constants claimed on lines 118 and 127, no nonzero matrices attain sharpness, and $\frac{1}{n} \le r_{\mathrm{opt}}(n)$ fails (`Papers.arxiv_2106_08016.not_exists_ne_zero_relaxationFunctional_self_eq_half_norm_pow_four_of_subsingleton`, `Papers.arxiv_2106_08016.not_exists_ne_zero_relaxationFunctional_eq_upper_of_subsingleton`, `Papers.arxiv_2106_08016.not_exists_ne_zero_relaxationFunctional_eq_lower_of_subsingleton`, `Papers.arxiv_2106_08016.not_isLeast_relaxationFunctional_upper_const_of_subsingleton`, `Papers.arxiv_2106_08016.not_isGreatest_relaxationFunctional_lower_const_of_subsingleton`, `Papers.arxiv_2106_08016.not_exists_trace_eq_zero_ne_zero_of_subsingleton`, `Papers.arxiv_2106_08016.not_isLeast_relaxationFunctional_trace_eq_zero_upper_const_of_subsingleton`, `Papers.arxiv_2106_08016.not_isGreatest_relaxationFunctional_trace_eq_zero_lower_const_of_subsingleton`, `Papers.arxiv_2106_08016.optimalRelaxationBound_of_subsingleton`). Nonzero sharpness, `IsLeast`/`IsGreatest` optimality, and $\frac{1}{n} \le r_{\mathrm{opt}}(n)$ hold for all $n \ge 2$ (`[Nontrivial n]`).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2106_08016/Defs.lean` | 217 |
| `Papers/arxiv_2106_08016/RelaxationFunctional.lean` | 604 |
| `Papers/arxiv_2106_08016/DiagonalAndBottcherWenzel.lean` | 578 |
| `Papers/arxiv_2106_08016/SharpBounds.lean` | 702 |
| `Papers/arxiv_2106_08016/TracelessSharpBounds.lean` | 752 |
| `Papers/arxiv_2106_08016/RelaxationRates.lean` | 654 |
| `Papers/arxiv_2106_08016/QubitRelaxationWitnesses.lean` | 427 |
| `Papers/arxiv_2106_08016/QubitPauliExpansion.lean` | 818 |
| `Papers/arxiv_2106_08016/QubitPauliBounds.lean` | 460 |
| `Papers/arxiv_2106_08016.lean` | 110 |
| **Total (`Papers/arxiv-2106.08016*`)** | **5,322** |
