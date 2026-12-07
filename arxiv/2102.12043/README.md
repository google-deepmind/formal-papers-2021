# Formalization of `arXiv:2102.12043v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jahan Claes** and **Wim van Dam**, *Instance Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models at Infinite Size* (`arXiv:2102.12043v3`, accepted in *Quantum* on 2021-08-24, published in *Quantum* 5, 542 (2021)).

## Source & Attribution

- **Title**: *Instance Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models at Infinite Size*
- **Author(s)**: Jahan Claes, Wim van Dam
- **Copyright**: Copyright © 2021 Jahan Claes, Wim van Dam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12043v3 (`arXiv:2102.12043v3`, accepted 2021-08-24); DOI: https://doi.org/10.22331/q-2021-09-15-542
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **CslibFrontier**: `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`, `Cslib.Quantum.ket`, `Cslib.BitString.signVal`, `Cslib.BitString.add_cancel_left`, `Cslib.BitString.add_cancel_right` (`CslibFrontier.Foundations.Quantum.{PauliTwirl,Measurement}`, `CslibFrontier.Foundations.Data.BitString.{Basic,Sign}`).
- **Mathlib**: `NormedSpace.exp`, `Matrix.exp_diagonal`, `Matrix.exp_conjTranspose`, `Matrix.exp_add_of_commute`, `Matrix.exp_sum_of_commute`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.charFun_gaussianReal`, `ProbabilityTheory.memLp_id_gaussianReal`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.variance`, `ProbabilityTheory.variance_eq_sub`, `ProbabilityTheory.meas_ge_le_variance_div_sq`, `MvPolynomial.homogeneousComponent`, `MvPolynomial.pderiv`, `descPochhammer`, `Nat.multinomial`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2102_12043.Defs` | Mixed-spin Hamiltonian `H`, mixer `B`, depth-`p` and depth-1 QAOA states/expectations, `couplingMeasure`, `limitingEnergy`, `mixturePoly`, `mixtureDerivOne`, sketches `f_q`, `g_q`, `ḡ_q`, `A^a_t`, `B^b_{n,t}`, `T^{a,b}_ξ` |
| `Papers.arxiv_2102_12043.Quantum` | Hermiticity/unitarity, explicit Pauli-`X`/`Z` matrix exponentials, translation invariance of `e^{±iβB}`, quantum variance nonnegativity, shifted triple-sum MGF |
| `Papers.arxiv_2102_12043.Sketches` | Multinomial fiber counts, `C(n+3, 3)` sketch count, `f_q` and `g_q` spin-product identities, `T^{a,b}_ξ` factorization into `A^a_t` and `B^b_{n,t}` |
| `Papers.arxiv_2102_12043.Polynomials` | Multivariate polynomial `fPoly`, homogeneous degree-`q` coefficients `f_q^{a,b,0}`, differential operator `x ∂_x - y ∂_y`, exact `A^a_t` vanishing/diagonal and `B^b_{n,t}` polynomial expansion |
| `Papers.arxiv_2102_12043.Asymptotics` | Large-`n` limits of `ḡ_q(n,t)/(2n^{q-1})`, `B^b_{n,t}/n^b`, `T^{a,b}_ξ(n)`, and multiplicativity of `sketchSumTLimit` |
| `Papers.arxiv_2102_12043.MomentGenerating` | Gaussian MGF identity (Eq. 31), `L^p` integrability, Leibniz differentiation under expectation (Eq. 21), exact finite-`n` `m`-th, 1st, and 2nd moment formulas |
| `Papers.arxiv_2102_12043.MainResults` | Infinite-size `m`-th/1st/2nd moment limits, total variance decomposition (Eq. 9), concentration of measure, and instance independence (variance, `L^2`, and probability) on both `couplingMeasure` and arbitrary probability spaces |
| `Papers.arxiv_2102_12043.Applications` | Montanari mixture-polynomial form (Eq. 7), pure `d`-spin models, `H` vs `H'` Gaussian sum equivalence, SK and pure `3`-spin exact formulas and global minima, source-discrepancy witnesses, and non-degenerate witnesses |

## Paper-to-Lean Fidelity Table

| Paper Claim | Source Location | Lean Declaration | Exact Signature Match | Extra Assumptions | Axioms | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Mixed-spin SK Hamiltonian & QAOA state | Sections 2 & 3.1, Eqs. 1–2 & Eq. 5 | `Papers.arxiv_2102_12043.mixedSpinHamiltonian`, `qaoaState`, `qaoaStateDepthP`, `qaoaExpect`, `qaoaRealExpect` | Yes | None | Standard Lean axioms | Uses `Cslib.Quantum.{pauliZPow,pauliXPow,ket}` and `Matrix.exp` |
| Infinite-size first moment `lim 𝔼_J[⟨H/n⟩]` | Section 3.1, Eq. 6 | `Papers.arxiv_2102_12043.tendsto_expected_first_moment`, `tendsto_expected_mth_moment_of_hasLaw` | Yes | None | Standard Lean axioms | Proved for both canonical `couplingMeasure` and general `(Ω, P)` with `iIndepFun` + `HasLaw` |
| Montanari mixture-polynomial form | Sections 3.1 & 4.10, Eq. 7 | `Papers.arxiv_2102_12043.limitingEnergy_eq_montanari`, `tendsto_expected_first_moment_montanari` | Yes | None | Standard Lean axioms | Exact identity for all `d, σ, β, γ` |
| Infinite-size second moment `lim 𝔼_J[⟨(H/n)^2⟩]` | Section 3.1, Eq. 8 | `Papers.arxiv_2102_12043.tendsto_expected_second_moment` | Yes | None | Standard Lean axioms | Specialization `m = 2` of `tendsto_expected_mth_moment` |
| Total variance decomposition | Section 3.1, Eq. 9 | `Papers.arxiv_2102_12043.total_variance_decomposition` | Yes | None | Standard Lean axioms | Holds for every finite `n` on arbitrary Gaussian probability spaces |
| Concentration of measure `𝔼_J[⟨(H/n)^2⟩ - ⟨H/n⟩^2] → 0` | Section 3.1 | `Papers.arxiv_2102_12043.tendsto_expected_quantum_variance_zero`, `tendsto_expected_quantum_variance_zero_of_hasLaw` | Yes | None | Standard Lean axioms | Squeeze via `qaoa_quantum_variance_nonneg` |
| Instance independence `Var_J[⟨H/n⟩] → 0` | Section 3.1 | `Papers.arxiv_2102_12043.tendsto_variance_expected_energy_zero`, `tendsto_L2_expected_energy`, `tendsto_prob_expected_energy` (and `_of_hasLaw` variants) | Yes | None | Standard Lean axioms | Includes variance, `L^2`, and in-probability convergence |
| Infinite-size `m`-th moment `lim 𝔼_J[⟨(H/n)^m⟩]` | Sections 3.1 & 4.9, Eq. 10 | `Papers.arxiv_2102_12043.tendsto_expected_mth_moment`, `tendsto_expected_mth_moment_of_hasLaw` | Yes | None | Standard Lean axioms | Proved for all `m : ℕ` |
| General pure `d`-spin formula | Section 4.10 | `Papers.arxiv_2102_12043.limitingEnergy_pure_spin` | Yes | `1 ≤ d` | Standard Lean axioms | Matches Section 4.10 exactly |
| Pure `d`-spin specialization `σ_q = δ_{d,q} √(d!/2)` | Section 3.2, Eq. 11 | `Papers.arxiv_2102_12043.limitingEnergy_pure_spin_half`, `pure_spin_source_exponent_counterexample` | Repaired (missing factor of `1/2` in exponent) | `1 ≤ d` | Standard Lean axioms | Corrected exponent `-γ^2 a d` / `-γ^2 d`; see Formalization Notes below |
| SK model (`d = 2, σ_2 = 1`) energy & global minimum `-1/√(4e)` | Section 3.2, Eq. 12 | `Papers.arxiv_2102_12043.limitingEnergy_SK`, `limitingEnergy_SK_eq_sin_four`, `limitingEnergy_SK_ge_neg_inv_sqrt_four_e`, `limitingEnergy_SK_min_pos`, `limitingEnergy_SK_min_neg` | Yes | None | Standard Lean axioms | Global optimality over all `(β, γ) ∈ ℝ^2` |
| Ordered vs. permuted coupling equivalence `σ_q = c_q √(q!)` | Section 3.2, Eqs. 13–15 | `Papers.arxiv_2102_12043.hasLaw_sum_perm_stdGaussian` | Yes | None | Standard Lean axioms | Exact law equality for summed `q!` i.i.d. `N(0, 1)` couplings |
| Pure `3`-spin (`d = 3, σ_3 = √3`) formula & optimal angles | Section 3.2, Eqs. 16–19 | `Papers.arxiv_2102_12043.limitingEnergy_three_spin`, `existsUnique_three_spin_opt_gamma`, `limitingEnergy_three_spin_ge_neg_sqrt`, `limitingEnergy_three_spin_min_attained`, `three_spin_min_sign_counterexample` | Repaired (missing leading minus sign) | None | Standard Lean axioms | Exact global minimum `-√(4γ_*^2 - 2/3)`; see Formalization Notes below |
| Shifted MGF, sketch combinatorics, `f_q`/`g_q`, `T^{a,b}_ξ` asymptotics | Sections 4.1–4.9 | `qaoaExpect_exp_eq_sum_triple`, `expected_mgf_eq_sketchMGF_of_hasLaw`, `expected_moment_eq_iteratedDeriv_mgf_of_hasLaw`, `card_validSketches`, `sum_sub_spinProd_eq_fSketch`, `sum_sq_sub_spinProd_eq_gSketch`, `sketchSumT_eq_sum_AB`, `fCoeff_top_degree`, `tendsto_sketchSumT` | Yes | None | Standard Lean axioms | Full Section 4 proof pipeline |

## Formalization Notes

During formalization of `arXiv:2102.12043v3` (accepted in *Quantum* on 2021-08-24), two minor typographical discrepancies were identified in intermediate specialization equations of Section 3.2 (leaving all main theorems of the paper intact):

1. **Exponent factor in the `σ_q = δ_{d,q} √(d!/2)` pure `d`-spin specialization (Section 3.2, Eq. 11)**:
   Substituting `σ_q = δ_{d,q} √(d!/2)` (so `c_d^2 = 1/2` and `ξ'(1) = d/2`) into the paper's central formulas Eq. 6, Eq. 7, and the general pure `d`-spin formula in Section 4.10 gives `-γ^2 a d` and `-γ^2 d` in the exponential arguments, whereas Eq. 11 prints `-2γ^2 a d` and `-2γ^2 d` (omitting the factor `1/2` from `σ_d^2 = d!/2`). Note that the paper's own SK specialization (`d = 2, σ_2 = 1`, Eq. 12, giving `e^{-2γ^2}`) and pure `3`-spin specialization (`d = 3, σ_3 = √3`, Eq. 16, giving `e^{-3γ^2}` and `e^{-9γ^2}`) agree with the corrected `-γ^2 d` exponent.
   - Counterexample theorem: `Papers.arxiv_2102_12043.pure_spin_source_exponent_counterexample` (at `d = 2, β = π/8, γ = 1`, the exact limit is `e^{-2}`, whereas the literal Eq. 11 expression evaluates to `e^{-4} ≠ e^{-2}`).
   - Corrected statement: `Papers.arxiv_2102_12043.limitingEnergy_pure_spin_half`.

2. **Sign in the closed-form pure `3`-spin minimum energy (Section 3.2, Eqs. 16–19)**:
   Section 3.2 reports the minimized energy `𝔼_J[⟨H_3/n⟩] ≈ -0.270638` at `(β_*, γ_*) ≈ (±0.290003, ∓0.430091)`, while Eq. 19 prints `𝔼_J[⟨H_3/n⟩] = √(4γ_*^2 - 2/3)` without a leading minus sign. For `γ_* > 0` solving `exp(-6γ_*^2) = 18γ_*^2 - 3` and `β_* = -(1/4) arccos(1 - 1/(9γ_*^2))`, the global minimum of `limitingEnergy 3 threeSpinSigma` over `ℝ^2` is `-√(4γ_*^2 - 2/3) < 0` (attained at `(β_*, γ_*)` and `(-β_*, -γ_*)`), while `+√(4γ_*^2 - 2/3) > 0` is the global maximum (attained at `(-β_*, γ_*)` and `(β_*, -γ_*)`).
   - Sign witness theorem: `Papers.arxiv_2102_12043.three_spin_min_sign_counterexample`.
   - Exact global optimality and attainment: `Papers.arxiv_2102_12043.limitingEnergy_three_spin_ge_neg_sqrt` and `Papers.arxiv_2102_12043.limitingEnergy_three_spin_min_attained`.

3. **Numerical approximations and plots**:
   Section 3.2 includes floating-point decimal approximations (`≈ -0.303265`, `≈ ±0.290003`, `≈ ∓0.430091`, `≈ -0.270638`, `≈ 0.332806`) and illustrative finite-`n` plots (Figures 1–3). This formalization proves all exact symbolic closed-form identities, global optimality theorems, and asymptotic limits underlying those plots using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
