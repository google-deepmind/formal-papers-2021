# Some Remarks on Rotation Theorems for Complex Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of V. N. Dubinin's paper [*Some remarks on rotation theorems for complex polynomials*](https://arxiv.org/abs/2102.01376) (`arXiv:2102.01376v1`), proved in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) across every theorem and corollary in Sections 1–3.

## Source & Attribution

- **Title**: *Some remarks on rotation theorems for complex polynomials*
- **Author(s)**: V. N. Dubinin
- **Copyright**: Copyright © 2021 V. N. Dubinin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.01376 (`arXiv:2102.01376v1`); arXiv math.CV (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, inequality, deduction, and equality characterization from Sections 1–3 of `main.tex` (`arXiv:2102.01376v1`) is formalized and verified in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The supporting boundary Schwarz results used by Dubinin (Goryainov's inequality, Mercer's second-derivative bound, the Dubinin–Mercer boundary Schwarz inequality, and Dubinin's arc-bounded Schwarz inequality) are likewise proved unconditionally in Lean with standard axioms in the reusable library modules `PaperLib.Analysis.BoundarySchwarz.GoryainovMercer` and `PaperLib.Analysis.BoundarySchwarz.ArcBounded`.

## Module Overview

| Section | Source results | Lean module | Main declarations |
| :--- | :--- | :--- | :--- |
| §1 Introduction | Eqs. (2)–(4), exterior counterpart, $\sqrt{\lvert c_n\rvert}$ comparison, Blaschke–polynomial bridge | `Prelims.lean` | `rotSpeed`, `hasDerivAt_arg_eval_exp`, `lambdaRot`, `tildePoly`, `rotSpeed_ge_half_deg`, `rotSpeed_eq_half_deg_iff_forall_root_norm_eq_one`, `norm_coeff_zero_le_norm_coeff_natDegree`, `rotSpeed_ge_half_deg_add_coeff_ratio`, `rotSpeed_le_half_deg_add_coeff_ratio_of_roots_ge_one`, `weakened_coeff_ratio_le_coeff_ratio`, `polyBlaschke`, `polyBlaschkeFixedOne` |
| §2 Theorems 1 & 2 | Theorem 1 (eqs. (5)–(6)), deduction of (4), Theorem 2 (eq. (8)), equality case, Mercer cross bound | `Theorems12.lean` | `theorem_1`, `theorem_1_equality`, `lambdaRot_ge_coeff_ratio_of_theorem_1`, `theorem_2`, `theorem_2_equality`, `norm_coeff_cross_le_sq_sub`, `coeff_ratio_le_theorem_2_rhs` |
| §2 Theorem 3 & §3 Rational functions | Theorem 3 (eqs. (10)–(12)), finite-increment branch, eqs. (13)–(14), $\alpha B + \beta$ equality, joint witnesses | `Theorem3AndRational.lean` | `arcIncrement`, `two_mul_argLift_sub_eq_arcIncrement`, `exp_arcIncrement_mul_I_eq_polyBlaschkeFixedOne`, `theorem_3`, `theorem_3_equality`, `rationalFunc`, `poleBlaschke`, `fnRotSpeed`, `rational_rotSpeed_ge`, `rational_rotSpeed_le`, `rational_rotSpeed_eq_of_linComb_poleBlaschke`, `linComb_poleBlaschke_num_natDegree_eq`, `joint_witness_polynomial`, `joint_witness_rational` |
