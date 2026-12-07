# Training Saturation in Layerwise Quantum Approximate Optimisation (`arXiv:2106.13814`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the analytical definitions, overlap formulas, necessary
saturation conditions (Proposition 1), Appendix family of non-trainable symmetric states, and
coherent/Pauli noise analysis in E. Campos, D. Rabinovich, V. Akshay, and J. Biamonte, *Training
Saturation in Layerwise Quantum Approximate Optimisation* (`arXiv:2106.13814v1`, DOI
`10.1103/PhysRevA.104.L030401`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Numerical optimization experiments and empirical plots reported in the paper (the empirical
saturation depth observation $p^* = n$ in Section 3 Figs. 1–2, numerical amplitude/angle plots in
Figs. 3–5, and Monte-Carlo phase-noise simulations in Section 5 Fig. 6) are empirical simulations
and are outside the scope of formal proof.

## Source & Attribution

- **Title**: *Training Saturation in Layerwise Quantum Approximate Optimisation*
- **Author(s)**: E. Campos, D. Rabinovich, V. Akshay, J. Biamonte
- **Copyright**: Copyright © 2021 E. Campos, D. Rabinovich, V. Akshay, J. Biamonte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.13814 (`arXiv:2106.13814v1`); DOI: https://doi.org/10.1103/PhysRevA.104.L030401
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2106_13814` and reuse the canonical $n$-qubit
computational-basis Hilbert space `InformationTheory.Coding.QubitHilbert` and multi-qubit Pauli
group `InformationTheory.Coding.PauliOp` from
`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`, together with `NormedSpace.exp` from
`Mathlib.Analysis.Normed.Algebra.MatrixExponential`.

| Module | Compiled source (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2106_13814/Defs.lean` | §2 (`main.tex:73-94`), §3 Def. 1 (`main.tex:98-105`), §4 Defs. 2–3 (`main.tex:139-152`) | `QubitSpace`, `ket`, `ketZero`, `ketPlus`, `mixerHamiltonianOp`, `mixerOp`, `phaseOp`, `qaoaLayer`, `qaoaState`, `qaoaOverlap`, `qaoaOverlap_qaoaState_mem_Icc`, `qaoaOverlap_qaoaState_eq_zero`, `IsNonTrainable`, `SaturatesAtDepth`, `symmetricSubspace`, `dickeState`, `dickeBasis`, `finrank_symmetricSubspace`, `qaoaState_zero_mem_symmetricSubspace` |
| `Papers/arxiv_2106_13814/Overlap.lean` | §4 Eqs. (5)–(6) (`main.tex:157-174`) | `inner_ketZero_qaoaLayer_zero`, `iSup_norm_mul_exp_neg_I_add`, `layerMaxAmp`, `layerMaxAmp_eq`, `layerMaxAmp_eq_abs_cos_pow_mul`, `layerMaxAmp_eq_cos_pow_mul`, `isNonTrainable_zero_iff_layerMaxAmp`, `ll_overlap_pos_sign_counterexample`, `max_gamma_odd_sign_counterexample` |
| `Papers/arxiv_2106_13814/Saturation.lean` | §4 Prop. 1 (`main.tex:178-204`), Discussion (`main.tex:245`) | `inner_ketZero_mixerHamiltonianOp_eq`, `inner_ketZero_pauliXOp_eq`, `hasDerivWithinAt_layerMaxAmp_Ici_zero`, `tendsto_layerMaxAmp_sub_div_sq`, `hasDerivAt_deriv_layerMaxAmp_zero`, `necessary_saturation_conditions_sharp`, `prop_necessary_conditions`, `trainable_of_violates_necessary_conditions`, `isLocalMax_layerMaxAmp_zero_of_sharp`, `second_deriv_missing_two_counterexample`, `discussion_local_max_counterexample` |
| `Papers/arxiv_2106_13814/NonTrainableAndNoise.lean` | §5 (`main.tex:221-226`), Discussion (`main.tex:253-256`), Appendix (`main.tex:262-275`) | `twoCompState`, `layerMaxAmp_twoCompState`, `layerMaxAmp_twoCompState_of_cos_nonneg`, `isNonTrainable_twoCompState_of_appendix_bound`, `isNonTrainable_twoCompState_iff`, `exists_unit_nonTrainable_mem_symmetricSubspace_lt_one`, `phaseNoiseOp`, `phaseNoiseOp_ketPlus_not_mem_symmetricSubspace`, `pauliExpOp`, `inner_pauliExpOp_self`, `norm_inner_pauliExpOp_self_sub_quad_le`, `sum_pauliNoiseQuad_eq_one_sub_half_secondMoment`, `nonvacuity_witness_three_qubits`, `saturatesAtDepth_witness_two_qubits` |
| `Papers/arxiv_2106_13814.lean` | Root re-export umbrella | Re-exports `Defs`, `Overlap`, `Saturation`, and `NonTrainableAndNoise` |

## Formalization Notes

During formalization against `main.tex` (`arXiv:2106.13814v1`), three localized statement
discrepancies in intermediate expressions were identified, verified with compiling counterexamples
under standard Lean axioms, and reconciled while preserving full proofs of Proposition 1 and the
Appendix theorem:

1. **Mixer sign in Eq. (5) (`main.tex:162`, `arXiv:2106.13814v1`)**:
   Under the circuit definition $e^{-i\beta_c \mathcal{H}_x}$ (`main.tex:77`, `main.tex:152`), the
   weight-$k$ summand in $\langle 0^{\otimes n} | \psi_c \rangle$ carries the factor
   $(-i \sin\beta_c)^k$, matching the $(-i \tan\beta_c)^k$ factor written eleven lines later in
   Eq. (6) (`main.tex:173`). Equation (5) (`main.tex:162`) prints $(i \sin\beta_c)^k$ without the
   minus sign, which disagrees both in amplitude ($n = 1$, $|\psi\rangle = |e_1\rangle$,
   $\beta = \pi/2$) and in modulus ($n = 2$,
   $|\psi\rangle = \frac{1}{\sqrt{2}}|e_1\rangle + \frac{i}{\sqrt{2}}|e_2\rangle$, $\beta = \pi/4$),
   as formally witnessed by `Papers.arxiv_2106_13814.ll_overlap_pos_sign_counterexample`. The exact
   identity with $(-i\sin\beta_c)^k$ is proved in `Papers.arxiv_2106_13814.inner_ketZero_qaoaLayer_zero`.

2. **Sign of $\cos^n \beta_c$ in Eq. (6) (`main.tex:172`) and the Appendix
   (`main.tex:272`, `arXiv:2106.13814v1`)**:
   Factoring $\cos^n \beta_c$ out of the modulus without an absolute value yields a negative RHS
   when $n$ is odd and $\beta_c \in (\pi/2, \pi)$ (where $\cos\beta_c < 0$), and $\tan\beta_c$ is
   singular at $\beta_c = \pi/2$. This is witnessed for $n = 1$, $|\psi\rangle = |0\rangle$,
   $\beta_c = 3\pi/4 \in [0, \pi)$ by `Papers.arxiv_2106_13814.max_gamma_odd_sign_counterexample`.
   The literal expressions hold verbatim whenever $\cos\beta_c > 0$ (and for all even $n$ in the
   Appendix formula), proved in `layerMaxAmp_eq_cos_pow_mul`,
   `layerMaxAmp_twoCompState_of_cos_nonneg`, and `layerMaxAmp_twoCompState_of_even`, while the
   globally valid forms using $|\cos\beta_c|^n$ (and the un-factored sine-cosine sum) are proved in
   `layerMaxAmp_eq`, `layerMaxAmp_eq_abs_cos_pow_mul`, and `layerMaxAmp_twoCompState`.

3. **Factor of $2$ in the second derivative at $\beta = 0$ (`main.tex:178`) and local-maximum
   sufficiency (`main.tex:245`, `arXiv:2106.13814v1`)**:
   At $\beta = 0$, the function $g(\beta) = \mathrm{layerMaxAmp}\ \psi\ \beta$ has one-sided
   derivatives $g'_+(0) = \sqrt{n}|A_1|$ and $g'_-(0) = -\sqrt{n}|A_1|$
   (`hasDerivWithinAt_layerMaxAmp_Ici_zero`, `hasDerivWithinAt_layerMaxAmp_Iic_zero`), so $g$ is
   two-sided differentiable at $0$ iff $A_1 = 0$. When $A_1 = 0$ and $n \ge 2$, the exact
   second-order Taylor coefficient is $-\frac{n}{2}|A_0| + \sqrt{\binom{n}{2}}|A_2|$
   (`tendsto_layerMaxAmp_sub_div_sq`), giving second derivative
   $g''(0) = -n|A_0| + 2\sqrt{\binom{n}{2}}|A_2|$ (`hasDerivAt_deriv_layerMaxAmp_zero`). The
   expression $-n|g_{c-1}| + \sqrt{C_n^2}|A_2^{c-1}|$ on `main.tex:178` omits the factor of $2$
   from $\frac{d^2}{d\beta^2}(\beta^2) = 2$, as witnessed on $n = 2$, $|\psi\rangle = |e_2\rangle$
   ($g(\beta) = \sin^2\beta$, $g''(0) = 2 \ne 1$) by
   `Papers.arxiv_2106_13814.second_deriv_missing_two_counterexample`. Consequently, the sharp
   necessary condition is $|A_2| \le \sqrt{\frac{n}{2(n-1)}}|A_0|$
   (`necessary_saturation_conditions_sharp`), which is strictly stronger by a factor of $2$ than
   Eq. (8), so **Proposition 1** (`prop_necessary_conditions`,
   $|A_2| \le \sqrt{\frac{2n}{n-1}}|A_0|$) holds verbatim as stated. However, the Discussion remark
   (`main.tex:245`) that Eq. (7) and Eq. (8) are sufficient for a local maximum at $\beta = 0$
   requires the sharp bound (`isLocalMax_layerMaxAmp_zero_of_sharp`): on $n = 2$ qubits,
   $|\psi\rangle = \frac{2}{\sqrt{13}}|e_0\rangle + \frac{3}{\sqrt{13}}|e_2\rangle$ satisfies
   Eq. (7) and Eq. (8) yet does not have a local maximum at $\beta = 0$
   (`discussion_local_max_counterexample`).
