# Asymptotic expansion of Fourier coefficients of reciprocals of Eisenstein series

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Proof of Theorem 2 (Section 3.2, `arXiv:2101.07309v1`)

- **Statement in compiled source**: In Case 2 of the proof of Theorem 2 (`k ≥ 6`, `n ≥ 4`), after defining $\delta_k(n) = \frac{2k}{B_k}(3^{k-1}+1) a_k^{n-3}$ with $a_k = \left(\frac{3}{2}\right)^{k-1}\frac{1+3^{1-k}}{1+2^{1-k}}$, the source writes that Lemma 2 implies
  $$\sqrt[k-1]{\frac{B_k}{2k}\delta_k(n)} > 2.98\left(\frac{3}{2}\right)^{n-3}.$$
- **Note**: In taking the $(k-1)$-th root of $\frac{B_k}{2k}\delta_k(n)$, the ratio $\frac{1+3^{1-k}}{1+2^{1-k}} < 1$ carries exponent $n-3$, so
  $$\sqrt[k-1]{\frac{B_k}{2k}\delta_k(n)} = 3\left(\frac{3}{2}\right)^{n-3}\sqrt[k-1]{1+3^{1-k}}\left(\frac{1+3^{1-k}}{1+2^{1-k}}\right)^{\frac{n-3}{k-1}}.$$
  For $n = 4$, the exponent matches $\frac{1}{k-1}$ in Lemma 2 and the inequality holds; for $n \ge 5$, the $(k-1)$-th root is applied with extra factor $\left(\frac{1+3^{1-k}}{1+2^{1-k}}\right)^{\frac{n-4}{k-1}} < 1$, which reverses the claimed inequality for $k = 6$ at $n = 5$ (and for every $k \ge 6$ at sufficiently large $n$). Specifically, at $k = 6$ and $n = 5$:
  $$\frac{B_6}{12}\delta_6(5) = 244 \cdot \left(\frac{244}{33}\right)^2 = \frac{14{,}526{,}976}{1{,}089} \approx 13{,}339.74 < 13{,}547.74 \approx \left(2.98 \cdot \left(\frac{3}{2}\right)^2\right)^5.$$
- **Lean counterexample**: Proved in [`BoundsTwoModFour.erratum_proof_th2_step_counterexample`](Papers/arxiv_2101_07309/BoundsTwoModFour.lean).
- **Resolution**: Theorem 2 itself (`BoundsTwoModFour.th2_bounds`) holds without modification. The required inequality $\frac{k-1}{k-2} n^{k-1} \le (2^{k-1}+1) a_k^{n-2}$ for all $n \ge 4$ follows directly from the anchor $\frac{5}{4}\cdot 4^{k-1} < (3^{k-1}+1) a_k$ at $n = 4$ (where Lemma 2 does apply, yielding $4.47^{k-1} > \frac{5}{4}\cdot 4^{k-1}$) together with the inductive step ratio $\left(\frac{n+1}{n}\right)^{k-1} \le \left(\frac{5}{4}\right)^{k-1} < \left(\frac{2.98}{2}\right)^{k-1} < a_k$ for all $n \ge 4$.

## Source & Attribution

- **Title**: *Asymptotic expansion of Fourier coefficients of reciprocals of Eisenstein series*
- **Author(s)**: Bernhard Heim, Markus Neuhauser
- **Copyright**: Copyright © 2021 Bernhard Heim, Markus Neuhauser (`arXiv:2101.07309v1` preprint; later published in *The Ramanujan Journal*, 2022, DOI: https://doi.org/10.1007/s11139-022-00563-7; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07309v1 (`arXiv:2101.07309v1`, submitted 2021-01-18); published version in *The Ramanujan Journal* (2022), DOI: https://doi.org/10.1007/s11139-022-00563-7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All definitions, lemmas, propositions, theorems, corollaries, and formalizable remarks/examples in the compiled source [`arXiv:2101.07309v1`](https://arxiv.org/abs/2101.07309v1) are formalized inside `namespace Papers.arxiv_2101_07309` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorry`s** and **zero non-standard axioms**.

Three items in the paper are purely empirical floating-point or finite search data and are noted here rather than reproduced verbatim:
- **Numerical tables and floating-point approximations** (Tables 1, 2, 3, and 5, together with the unnumbered Example in Section 3.5 for $z_{16} \approx 0.196527 + 0.980498\,i$): decimal floating-point approximations illustrating convergence rates for small $n$ (exact symbolic formulas and limit theorems for those quotients and sign-variation densities are proved in full).
- **Finite nonvanishing check** (Section 3.5, unnumbered Example): the remark $B_{12}(n) = B_{16}(n) = B_{20}(n) = n$ for $n \le 1000$ reports numerical verification without proof; `CaseTwelveModFour.lean` proves the general $n \le 1$ sign change / nonvanishing sanity check (`eisensteinRecipReal_one_neg_of_twelve_le`) and the general Pólya–Szegő density bound (`th6_nonzeroCoeff_limsup`).
- **Transcendence prose remarks** (citing Gel'fond, Nesterenko, Kanou, and Kohnen in prose): not numbered results of the paper; note also that Theorem 5 is proved directly via unit-circle compactness without assuming transcendence of $x_k$.

One intermediate inequality in the proof of Theorem 2 (Section 3.2) is false for $k \ge 6$, $n \ge 5$; see `## Formalization Notes` for the Lean counterexample and the proved repair of Theorem 2.

## Module Structure

- [`Papers.arxiv_2101_07309`](Papers/arxiv_2101_07309/) — root entry point re-exporting all five paper submodules.
- [`Defs.lean`](Papers/arxiv_2101_07309/Defs.lean) — formal Eisenstein $q$-series (`eisensteinQSeries`, `eisensteinRealQSeries`), reciprocal series (`eisensteinRecipSeries`), Fourier coefficients (`eisensteinRecipCoeff`, `eisensteinRecipReal`, `beta4PowerCoeff`), convolution recurrences, analytic Ramanujan $\Theta$-operator identities (`thetaPowerSeries`, `thetaComplex`) and special evaluations at $q_i = e^{-2\pi}$ and $q_\rho = -e^{-\pi\sqrt{3}}$, isolated minimal-zero disc and Maclaurin bridges, and counting functions (`signChangeCount`, `nonzeroCoeffCount`).
- [`CaseTwoModFour.lean`](Papers/arxiv_2101_07309/CaseTwoModFour.lean) — positivity of $\beta_k(n)$ (`k ≥ 2`, `k % 4 = 2`), simple pole at $q_i$, Theorem 1 (`th1`), Corollary 1 (`cor1_ratio_succ`, `cor1_extract_six_ten`, `cor1_extract_ten_fourteen`), and general cross-weight ratio limits (`cor1_general_ratio`).
- [`BoundsTwoModFour.lean`](Papers/arxiv_2101_07309/BoundsTwoModFour.lean) — divisor-sum estimates (`lemma_sigma_gt_one`, `lemma_sigma_one`), logarithmic-derivative estimate (`lemma_abschaetzung`), Theorem 2 (`th2_bounds`), the weight-$6$ Hardy–Ramanujan example (`example_HRbounds`, `example_HRbounds_sqrt_approx`), and the proof-step counterexample (`erratum_proof_th2_step_counterexample`).
- [`CaseFourAndEight.lean`](Papers/arxiv_2101_07309/CaseFourAndEight.lean) — Proposition 1 (`prop1_beta4_power_radius_hasSum`, `prop1_beta4_power_ratio`), Remarks on low-weight identities and principal parts (`remark_identities`, `remark_principal_part`, `remark_residue_E4_inv_qRho`), Theorem 3 (`th3_beta4_integrality`, `th3_beta4_ne_zero`, `th3_beta4_asymptotics`), Proposition 2 (`prop3_eisenstein_max_im_zeros`), and Corollary 2 (`cor2_kohnen_angle`).
- [`CaseTwelveModFour.lean`](Papers/arxiv_2101_07309/CaseTwelveModFour.lean) — Theorem 4 (`th4_radius_hasSum_zero_seq`), bounded oscillation (`oscillation_term_bounded`), Theorem 5 (`th5_subsequence_asymptotics`, `th5_subsequence_asymptotics_re`), Theorem 6 (`th6_signChange_density`, `th6_nonzeroCoeff_limsup`, `th6_signChange_and_nonzero_density`), and Corollary 3 (`cor3_signChange_density_tendsto_zero`).

## Paper-to-Lean Correspondence

| Source item (`arXiv:2101.07309v1`) | Formalization |
|:--- |:--- |
| Section 1, eqs. (1), (5)–(6) ($E_k$, $\beta_k(n)$) | `Defs.lean` (`eisensteinQSeries`, `eisensteinRecipCoeff`, `eisensteinRecipReal`) |
| Section 2, eqs. (7)–(8), (12); Section 3.3, eq. (35) ($\Theta$ identities & special values) | `Defs.lean` (`thetaComplex_cuspFunction_E₄`, `thetaComplex_cuspFunction_E₆`, `thetaComplex_E₆_at_qI`, `thetaComplex_E₄_at_qRho`) |
| Theorem 1 (Section 2, eqs. (9)–(10)) | `CaseTwoModFour.lean` (`th1`, `eisensteinRecipReal_pos_of_mod_four_eq_two`) |
| Corollary 1 (Section 2, eqs. (13)–(14)) & Section 3.1 remark | `CaseTwoModFour.lean` (`cor1_ratio_succ`, `cor1_extract_six_ten`, `cor1_extract_ten_fourteen`, `cor1_general_ratio`) |
| Lemma 1 (Section 3.2) | `BoundsTwoModFour.lean` (`lemma_sigma_gt_one`, `lemma_sigma_nat_gt_one`, `lemma_sigma_one`) |
| Lemma 2 (Section 3.2) | `BoundsTwoModFour.lean` (`lemma_abschaetzung`, `lemma_abschaetzung_nat`) |
| Theorem 2 (Section 2, eqs. (15)–(16)) | `BoundsTwoModFour.lean` (`th2_bounds`) |
| Example (Section 3.2, Table 4, Hardy–Ramanujan weight-$6$ bounds) | `BoundsTwoModFour.lean` (`th2Alpha_six`, `th2Gamma_six`, `example_HRbounds`, `example_HRbounds_sqrt_approx`) |
| Proposition 1 (Section 2, eqs. (17)–(18)) | `CaseFourAndEight.lean` (`prop1_beta4_power_radius_hasSum`, `prop1_beta4_power_ratio`) |
| Remarks (Section 2, eqs. (19)–(20)) | `CaseFourAndEight.lean` (`remark_identities`, `remark_principal_part`, `remark_residue_E4_inv_qRho`) |
| Theorem 3 (Section 2, eq. (21)) | `CaseFourAndEight.lean` (`th3_beta4_integrality`, `th3_beta4_ne_zero`, `th3_beta4_asymptotics`) |
| Proposition 2 (Section 2, eq. (22)) | `CaseFourAndEight.lean` (`prop3_eisenstein_max_im_zeros`) |
| Corollary 2 (Section 2) | `CaseFourAndEight.lean` (`cor2_kohnen_angle`) |
| Theorem 4 (Section 2, eq. (23)) & Boundedness (eq. (24)) | `CaseTwelveModFour.lean` (`th4_radius_hasSum_zero_seq`, `oscillation_term_bounded`) |
| Theorem 5 (Section 2, eqs. (25)–(26)) | `CaseTwelveModFour.lean` (`th5_subsequence_asymptotics`, `th5_subsequence_asymptotics_re`) |
| Theorem 6 (Section 2) | `CaseTwelveModFour.lean` (`th6_signChange_density`, `th6_nonzeroCoeff_limsup`, `th6_signChange_and_nonzero_density`) |
| Corollary 3 (Section 2, eq. (27)) | `CaseTwelveModFour.lean` (`cor3_signChange_density_tendsto_zero`) |
