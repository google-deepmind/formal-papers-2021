# Broadening the Convergence Domain of a Seventh-Order Method (`arXiv:2112.04080v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization (depending only on standard Lean axioms) of Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani, *Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder conditions* (`arXiv:2112.04080v1`, `main.tex`).

## Formalization Notes

All notes below refer strictly to the compiled text of `main.tex` (`arXiv:2112.04080v1`). Each discrepancy is verified by a compiling Lean 4 counterexample on the paper's canonical spaces in [`Counterexamples.lean`](Papers/arxiv_2112_04080/Counterexamples.lean), alongside the amended statement proved in the formalization.

1. **Theorem 3.1 (`main.tex:451` vs. `main.tex:572`, `arXiv:2112.04080v1`) — Uniqueness radius right endpoint**:
   - **Note**: The theorem statement prints the uniqueness radius interval as the closed interval $[\rho, ((1 + q) / \kappa_0)^{1/q}]$, whereas the uniqueness proof uses the strict inequality $(\kappa_0 / (q + 1)) \varrho^q < 1$, i.e., $\varrho < ((1 + q) / \kappa_0)^{1/q}$. At the right endpoint $\varrho = ((1 + q) / \kappa_0)^{1/q}$, uniqueness does not generally hold.
   - **Counterexample**: [`holder_uniqueness_endpoint_counterexample`](Papers/arxiv_2112_04080/Counterexamples.lean) instantiates $T(x) = x - x^2$ on $D = \mathbb{R}$ at $x^* = 0$ with $q = 1$, $\kappa_0 = \kappa = 2$, and $\varrho = ((1 + q) / \kappa_0)^{1/q} = 1$, satisfying every hypothesis of Theorem 3.1 while $T(1) = 0$ with $1 \ne 0$.
   - **Formalized statement**: [`holder_local_convergence`](Papers/arxiv_2112_04080/HolderConvergence.lean) (via [`holder_uniqueness_in_closedBall`](Papers/arxiv_2112_04080/Common.lean)) establishes uniqueness for $\varrho \in [\rho, ((q + 1) / \kappa_0)^{1/q})$.

2. **Section 3 (Eq. (3.3), `main.tex:342`) and Example 4.3 (`main.tex:762–778`, Table 3, `arXiv:2112.04080v1`) — Hammerstein integral operator estimates and Table 3 roots**:
   - **Discrepancies**:
     - Eq. (3.3) (`main.tex:342`) states $\|T'(x) - T'(y)\| \le \frac{1}{8}(\frac{5}{2}\|x - y\|^{3/2} + \|x - y\|)$ (written $G'$ for $T'$). Because $\|x - y\|^{3/2}$ has zero slope as $\|x - y\| \to 0^+$ while $u \mapsto u^{3/2}$ has positive derivative for $u > 0$, this inequality fails on $C([0, 1], \mathbb{R})$, including for nonnegative constant functions in the closed unit ball.
     - Example 4.3 (`main.tex:764`) sets $q = 1$ and $\kappa_0 = \kappa = \frac{1}{8}(\frac{5}{2}\sqrt{2} + 1) \approx 0.566942$ without specifying the domain $D$. The Lipschitz bound fails on the open unit ball $B(0, 1) \subset C([0, 1], \mathbb{R})$ (where the true local Lipschitz slope near $x \equiv 1$ approaches $19/32 = 0.59375$), though it holds on $D = B(0, 1/2) \supset B(0, \rho)$.
     - In Table 3 (`main.tex:767`) for $q = 1$ and $\kappa_0 = \kappa = \frac{1}{8}(\frac{5}{2}\sqrt{2} + 1)$, the smallest positive roots of $H_3$ and $H_4$ are $\rho_3 \approx 0.370583$ and $\rho_4 = \rho \approx 0.354861$, whereas the printed table lists $0.378541$ and $0.363397$ (at which $\eta_3(0.378541) > 1$ and $\eta_4(0.363397) > 1$).
   - **Counterexamples**: [`hammerstein_eqn42a_counterexample`](Papers/arxiv_2112_04080/Counterexamples.lean) (nonnegative constants $x \equiv 1, y \equiv 3/4 \in \overline{B(0, 1)}$), [`hammerstein_unit_ball_lip_counterexample`](Papers/arxiv_2112_04080/Counterexamples.lean) (nonnegative constants $x \equiv (99/100)^2, y \equiv (98/100)^2 \in B(0, 1)$), and [`hammerstein_table6_rho3_rho4_erratum`](Papers/arxiv_2112_04080/Counterexamples.lean).
   - **Amended statements**: [`hammerstein_lip_local_convergence`](Papers/arxiv_2112_04080/HammersteinExample.lean) proves local convergence on $D = B(0, 1/2)$ with $\kappa_0 = \kappa = \frac{1}{8}(\frac{5}{2}\sqrt{2} + 1)$, and [`hammerstein_table6_radii`](Papers/arxiv_2112_04080/HammersteinExample.lean) verifies the exact brackets for $\rho_1, \rho_2, \rho_3, \rho$.

3. **Example 4.1 (Eq. (1.5), `main.tex:91–99, 584–604`, Table 1, `arXiv:2112.04080v1`) — Root uniqueness on $D$ and right-endpoint Lipschitz bound**:
   - **Discrepancies**:
     - Example 4.1 (`main.tex:585`) states "The unique solution is $x^* = 1$" on $D = [-1/2, 5/2]$, overlooking the second root $x = 0 \in [-1/2, 5/2]$ where $f(0) = 0$ by Eq. (1.5).
     - Example 4.1 (`main.tex:591`) states $\psi_0 = \psi = 96.6628$ on $D = [-1/2, 5/2]$ around $x^* = 1$. Near $x = 5/2$, $|f''(x)| / |f'(1)| \to |f''(5/2)| / 3 \approx 96.662907 > 96.6628$, so the Lipschitz constant $96.6628$ is slightly exceeded near the right endpoint of $(-1/2, 5/2)$.
   - **Counterexamples**: [`ex1_nonunique_zero_counterexample`](Papers/arxiv_2112_04080/Counterexamples.lean) and [`ex1_lip_const_counterexample`](Papers/arxiv_2112_04080/Counterexamples.lean).
   - **Amended statements**: [`ex1_lip_local_convergence`](Papers/arxiv_2112_04080/Examples.lean) proves local convergence on $D = (-1/2, 5/2)$ with $\psi_0 = \psi = 97$, [`ex1_lip_local_convergence_paper_const`](Papers/arxiv_2112_04080/Examples.lean) proves local convergence with $\psi_0 = \psi = 96.6628$ on $(0, 2) \supset B(1, \rho)$, and [`ex1_table1_radii`](Papers/arxiv_2112_04080/Examples.lean) verifies the Table 1 radii for $\psi_0 = \psi = 96.6628$.

4. **Example 4.2 (`main.tex:725–754`, Table 2, `arXiv:2112.04080v1`) — Planck radiation law domain specification**:
   - **Note**: Example 4.2 (`main.tex:741`) takes $x^* \approx 4.965114$, $q = 1$, $\kappa_0 = 0.0608658$, $\kappa = 0.094888$ (giving $\rho \approx 2.45972$ in Table 2) without specifying the domain $D$. For any domain $D \supseteq B(x^*, \rho)$, the point $x = 3$ lies in $B(x^*, \rho)$ and violates $|f'(3) - f'(x^*)| / |f'(x^*)| \le 0.0608658 |3 - x^*|$ (the left-hand quotient exceeds $0.112$).
   - **Counterexample**: [`planck_domain_kappa0_counterexample`](Papers/arxiv_2112_04080/Counterexamples.lean).
   - **Amended statements**: [`planck_lip_local_convergence`](Papers/arxiv_2112_04080/Examples.lean) proves local convergence on $D = (3, 8)$ with $\kappa_0 = 17/100$ and $\kappa = 26/100$ (where $B(x^*, \rho) \subset (3, 8)$), and [`planck_table5_radii`](Papers/arxiv_2112_04080/Examples.lean) verifies the Table 2 radii for $(0.0608658, 0.094888)$.

## Source & Attribution

- **Title**: *Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder conditions*
- **Author(s)**: Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani
- **Copyright**: Copyright © 2021 the author(s), retained under the source paper license.
- **Source**: [https://arxiv.org/abs/2112.04080v1](https://arxiv.org/abs/2112.04080v1) (`arXiv:2112.04080v1`, 2021-12-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint and this adaptation are provided without warranties (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint (`arXiv:2112.04080v1`), translating its mathematical definitions, proofs, and numerical applications into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

- Umbrella module: [`Papers/arxiv_2112_04080.lean`](Papers/arxiv_2112_04080/) (`Papers.arxiv_2112_04080`, declarations in `namespace Papers.arxiv_2112_04080.SeventhOrderConvergence`).
- Scope: All mathematical definitions, auxiliary estimates, local convergence theorems under Lipschitz and Hölder conditions (Sections 1–3), and numerical examples in Section 4 (`Example 4.1`, `Example 4.2`, `Example 4.3`) of the compiled preprint (`arXiv:2112.04080v1`) are formalized. External cited-method comparison columns (`CHMT` in Table 1 and `KFS` in Table 2) are outside scope. Four mathematical discrepancies in the compiled source are documented with compiling counterexamples and amended statements in `## Formalization Notes` and [`Counterexamples.lean`](Papers/arxiv_2112_04080/Counterexamples.lean).

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Common.lean`](Papers/arxiv_2112_04080/Common.lean) | Section 1 (Eq. (1.4)), Section 3 (Lemma 3.1, uniqueness) | `banachPerturbationEquiv`, `norm_banachPerturbation_symm_comp_le`, `clmInv`, `seventhOrderY`, `seventhOrderZ1`, `seventhOrderZ2`, `seventhOrderNext`, `seventhOrderSeq`, `IsSeventhOrderStepWellDefined`, `continuousOn_fderiv_of_holder`, `holder_deriv_bound`, `holder_segment_deriv_bound`, `holder_integral_bound`, `holder_newton_remainder_bound`, `holder_uniqueness_in_closedBall` |
| [`HolderScalars.lean`](Papers/arxiv_2112_04080/HolderScalars.lean) | Section 3 (Hölder scalar majorants and radii) | `holderMu1`–`holderMu4`, `holderP`, `holderStepAmp`, `holderM1`–`holderM4`, `holderRho1`–`holderRho4`, `holderRho`, `holderRho_chain`, `holderMu_all_lt_one` |
| [`HolderConvergence.lean`](Papers/arxiv_2112_04080/HolderConvergence.lean) | Section 3 (Theorem 3.1) | `holder_step_estimates`, `holder_local_convergence` |
| [`LipschitzConvergence.lean`](Papers/arxiv_2112_04080/LipschitzConvergence.lean) | Section 2 (Lipschitz scalar majorants, radii, and Theorem 2.1) | `lipEta1`–`lipEta4`, `lipP`, `lipH1`–`lipH4`, `lipRho1`–`lipRho4`, `lipRho`, `lipEta1_eq_holderMu1`–`lipEta4_eq_holderMu4`, `lipRho_eq_holderRho`, `lipRho_chain`, `lip_local_convergence` |
| [`Examples.lean`](Papers/arxiv_2112_04080/Examples.lean) | Section 1 (Eq. (1.5)), Section 4 (Example 4.1 / Table 1, Example 4.2 / Table 2) | `ex1Fun`, `ex1FirstDeriv`, `ex1SecondDeriv`, `ex1ThirdDeriv`, `ex1ThirdDeriv_unbounded`, `ex1_lip_local_convergence`, `ex1_lip_local_convergence_paper_const`, `ex1_table1_radii`, `planckFun`, `planckRoot`, `planckRoot_spec`, `planck_lip_local_convergence`, `planck_table5_radii`, `holderFracFun`, `holderFrac_local_convergence` |
| [`HammersteinExample.lean`](Papers/arxiv_2112_04080/HammersteinExample.lean) | Section 3 (Eq. (3.3)), Section 4 (Example 4.3 / Table 3) | `greenKernel`, `greenIntegral`, `greenLinearOp`, `norm_greenLinearOp_le`, `hammersteinOp`, `hammersteinDeriv`, `hasFDerivAt_hammersteinOp`, `hammersteinKappa`, `hammerstein_lip_local_convergence`, `hammerstein_table6_radii` |
| [`Counterexamples.lean`](Papers/arxiv_2112_04080/Counterexamples.lean) | Formalization notes witnesses | `holder_uniqueness_endpoint_counterexample`, `hammerstein_eqn42a_counterexample`, `hammerstein_unit_ball_lip_counterexample`, `hammerstein_table6_rho3_rho4_erratum`, `ex1_nonunique_zero_counterexample`, `ex1_lip_const_counterexample`, `planck_domain_kappa0_counterexample` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2112_04080
```
