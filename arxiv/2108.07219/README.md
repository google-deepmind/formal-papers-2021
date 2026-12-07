# General Formulas of the Structure Constants in the $\mathfrak{su}(N)$ Lie Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Duncan Bossion and Pengfei Huo, *General Formulas of the Structure
Constants in the $\mathfrak{su}(N)$ Lie Algebra* (`arXiv:2108.07219v1`).

## Source & Attribution

- **Title**: *General Formulas of the Structure Constants in the $\mathfrak{su}(N)$ Lie Algebra*
- **Author(s)**: Duncan Bossion, Pengfei Huo
- **Copyright**: Copyright © 2021 Duncan Bossion, Pengfei Huo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07219 (`arXiv:2108.07219v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, construction, equation, and derivation in
  `main.tex` (`arXiv:2108.07219v1`) is formalized in
  `namespace Papers.arxiv_2108_07219` with zero `sorry`s, under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`) only and zero external megatheorems.
- Three local sign and normalization discrepancies in `main.tex` (`Errata 1–3`, plus the
  $\hbar = 1$ natural-units convention on `main.tex:298`) are documented in
  [Formalization Notes](#formalization-notes), proved with concrete counterexamples and sharp repairs for all
  `N : ℕ` and `ℏ ≠ 0`.
- The concluding summary section ("Conclusion", `main.tex:316-318`) is purely
  expository prose without additional mathematical claims.

## Canonical Upstream Carriers

- Generalized Gell-Mann basis and traceless Hermitian/skew-Hermitian correspondence for
  $\mathfrak{su}(N)$ (`LieAlgebra.Unitary.su (Fin N)`):
  `PaperLib.Algebra.Lie.SpecialUnitary` (`LieAlgebra.Unitary.tracelessHermitian`,
  `tracelessHermitianEquivSu`, `GellMannLabel`, `gellMannGenerator`, `gellMannSu`,
  `gellMannBasis`, `finrank_su`, `gellMannGenerator_finTwo_eq_pauli`).
- Two-level Pauli matrices: `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.pauli`).
- Real orthogonal Lie algebra $\mathfrak{so}(N^2 - 1)$: `Mathlib.Algebra.Lie.Classical`
  (`LieAlgebra.Orthogonal.so`).

## Module Map & Source Correspondence

| Module | Source Coverage (`main.tex`) | Key Declarations (`Papers.arxiv_2108_07219`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2108_07219.lean` | Root export umbrella | Re-exports all 9 leaf modules |
| [`Defs.lean`](Papers/arxiv_2108_07219/Defs.lean) | Eqs. (1)–(8); Erratum 1 (`main.tex:117`) | `genS`, `genS_finTwo_eq_pauli`, `gellMann3`, `printedLambda5`, `erratum1_printedLambda5_*`, `structF`, `structD`, `comm_genS`, `anticomm_genS`, `structF_unique`, `structD_unique` |
| [`Indexing.lean`](Papers/arxiv_2108_07219/Indexing.lean) | Eqs. (9a)–(9c); Footnote 2 (`main.tex:165-173`) | `symmOneBased`, `asymmOneBased`, `diagOneBased`, `labelEquivOneBased`, `embedLabel`, `padMatrixZero`, `suEmbedLieHom`, `oneBased_embedLabel` |
| [`Commutators.lean`](Papers/arxiv_2108_07219/Commutators.lean) | Eqs. (10)–(13); Cartan `[D_n, D_{n'}] = 0` | `comm_genS_symm_symm`, `comm_genS_symm_asymm`, `diagProjSub_eq_sum_genS_diag`, `comm_genS_asymm_asymm`, `comm_genS_diag_diag` |
| [`AntisymmetricConstants.lean`](Papers/arxiv_2108_07219/AntisymmetricConstants.lean) | Eq. (14) | `closedStructF`, `structF_eq_closedStructF`, explicit nonzero family theorems, `N = 2, 3` checks |
| [`AdjointRep.lean`](Papers/arxiv_2108_07219/AdjointRep.lean) | Adjoint representation (`main.tex:221`) | `adjointGenT`, `adjointGenT_properties`, `comm_adjointGenT`, `adjointGenSo`, `adjointLieHom`, `adjointLieHom_injective` |
| [`Anticommutators.lean`](Papers/arxiv_2108_07219/Anticommutators.lean) | Eqs. (15)–(20) | `anticomm_genS_symm_symm`, `diagProjAdd_eq_sum_genS_diag`, `anticomm_genS_symm_asymm`, `anticomm_genS_asymm_asymm`, `anticomm_genS_diag_diag`, `diagSqSum_eq_sum_genS_diag` |
| [`SymmetricConstants.lean`](Papers/arxiv_2108_07219/SymmetricConstants.lean) | Eq. (21), `d_{SAD} = 0` (`main.tex:249`) | `closedStructD`, `structD_eq_closedStructD`, `structD_symm_asymm_diag_eq_zero`, all nonzero family theorems, `structD_finTwo_eq_zero`, `structD_finThree_examples` |
| [`SpinPrecession.lean`](Papers/arxiv_2108_07219/SpinPrecession.lean) | Eqs. (23)–(26); Erratum 3 (`main.tex:302-315`) | `spinExpectation`, `hamiltonianCoeff`, `erratum3_*`, `repaired{Hamiltonian,Density}Expansion_eq_self`, `quantumLiouville_iff_spinPrecession`, `pureStateS`, `sum_sq_pureStateS`, `tdse_implies_spinPrecession_pureState`, `spinPrecession_pureState_iff_tdse_upToPhase` |
| [`MappingDynamics.lean`](Papers/arxiv_2108_07219/MappingDynamics.lean) | Two-level mapping, Eq. (22); Erratum 2 (`main.tex:293-299`) | `finTwoLabel`, `leviCivita`, `structF_finTwoLabel_eq_leviCivita`, `erratum2_printedTwoLevelHam_*`, `repairedTwoLevelHam_eq_self`, `pureStateS_finTwo`, `twoLevelBloch_iff_liouville`, `tdse_implies_twoLevelBloch`, `mainTex298_hbarOne_vs_general`, `nonVacuity_finTwo_bloch`, `nonVacuity_finThree_spinPrecession` |

## Formalization Notes

### Source Notes & Errata (`arXiv:2108.07219v1`)

All items below document minor local sign or normalization discrepancies verified directly against
the compiled source (`main.tex`, `arXiv:2108.07219v1`, Duncan
Bossion & Pengfei Huo, *General Formulas of the Structure Constants in the $\mathfrak{su}(N)$ Lie
Algebra*). Each discrepancy has a standard-Lean-axioms counterexample and a sharp repaired
formulation proved in `Papers/arxiv_2108_07219/`.

### 1. `(3, 1)` entry of the `N = 3` Gell-Mann matrix $\lambda_5$ (`main.tex:117`)

- **Compiled statement (`main.tex:114-118`, Eq. (2))**: $\lambda_5$ is printed as
  $\begin{pmatrix} 0 & 0 & -i \\ 0 & 0 & 0 \\ -i & 0 & 0 \end{pmatrix}$, whose $(3, 1)$ entry is
  $-i$ instead of $+i$.
- **Counterexamples (`Papers.arxiv_2108_07219.Defs`)**:
  - `erratum1_printedLambda5_not_hermitian`: `¬printedLambda5.IsHermitian`.
  - `erratum1_printedLambda5_ne_corrected`: `printedLambda5 ≠ (2 : ℂ) • gellMannGenerator (.asymm 0 2 _)`.
- **Sharp repair**: Replacing the $(3, 1)$ entry with $+i$ (matching Eq. (4))
  makes $\lambda_5$ Hermitian and matches `2 • T_{A_{02}}` in `gellMann3_eq_two_smul_gellMannGenerator`.

### 2. Sign of `2 Im(V₁₂) Ŝ_y` in the two-level mapping Hamiltonian (`main.tex:293`) & TDSE unit convention (`main.tex:298`)

- **Compiled statement (`main.tex:293`)**: For a $2 \times 2$ Hermitian Hamiltonian $V$, the mapping
  is printed as
  $\hat{H} = H_0 \hat{\mathcal{I}} + \frac{1}{\hbar}\bigl[2\Re(V_{12})\hat{S}_x + 2\Im(V_{12})\hat{S}_y + (V_{11}-V_{22})\hat{S}_z\bigr]$
  with `+ 2 Im(V₁₂) Ŝ_y` instead of `- 2 Im(V₁₂) Ŝ_y`.
- **Counterexamples (`Papers.arxiv_2108_07219.MappingDynamics`)**:
  - `erratum2_printedTwoLevelHam_eq_transpose`: for every `ℏ ≠ 0` and Hermitian `V`, the printed
    expression reconstructs `Vᵀ` rather than `V`.
  - `erratum2_printedTwoLevelHam_ne_self`: on `V = σ₂ = TauCeti.pauli (Pi.single 1 1)`,
    `printedTwoLevelHam ℏ σ₂ ≠ σ₂`.
- **Sharp repair**: Negating the `Ŝ_y` component (`twoLevelField V 1 = -2 * (V 0 1).im`) yields
  `repairedTwoLevelHam_eq_self` (`repairedTwoLevelHam ℏ V = V`) and exact agreement with the
  general-$N$ formula (`twoLevelField_eq_hamiltonianCoeff`).
- **Natural-units note (`main.tex:298`)**: `main.tex:298` writes the TDSE in dimensionless
  $\hbar = 1$ units (`ċ = -i V c`) while Eq. (22) (`main.tex:296`) retains explicit
  `1 / ℏ`. `mainTex298_hbarOne_vs_general` proves exact equivalence at `ℏ = 1` and demonstrates that
  explicit `ℏ` in `i ℏ c' = V c` is required whenever `ℏ ≠ 1` (`tdse_implies_twoLevelBloch`).

### 3. General-$N$ expansion prefactors for $\hat{H}$ and $\hat{\rho}$ (`main.tex:302-304`)

- **Compiled statement (`main.tex:302-304`, Eq. (23) and inline text)**: With generators
  normalized to $\mathrm{Tr}[\hat{\mathcal{S}}_j \hat{\mathcal{S}}_k] = \frac{\hbar^2}{2}\delta_{jk}$
  (`main.tex:147`), `main.tex:304` prints $\mathcal{H}_k = \frac{1}{\hbar}\mathrm{Tr}[\hat{H}\hat{\mathcal{S}}_k]$
  inside $\hat{H} = \mathcal{H}_0 \hat{\mathcal{I}} + \frac{1}{\hbar}\sum_k \mathcal{H}_k \hat{\mathcal{S}}_k$,
  and $\hat{\rho} = \frac{1}{N}\hat{\mathcal{I}} + \frac{1}{2}\sum_k \mathcal{S}_k \hat{\mathcal{S}}_k$
  with $\mathcal{S}_k = \mathrm{Tr}[\hat{\rho}\hat{\mathcal{S}}_k]$. Both expansions omit a factor
  of `2` (for $\hat{\rho}$, `1/2` omits `1 / ℏ²` and the trace-normalization factor `2`, yielding
  `2 / ℏ²` instead of `1 / 2`).
- **Counterexamples (`Papers.arxiv_2108_07219.SpinPrecession`)**:
  - `erratum3_printedHamiltonianExpansion_ne_self`: at `N = 2`, `ℏ = 1`, for the Hermitian
    traceless generator `H = T_{S_{01}}`, `printedHamiltonianExpansion 1 H ≠ H`.
  - `erratum3_printedDensityExpansion_ne_self`: at `N = 2`, `ℏ = 1`, for the pure Hermitian
    trace-1 density matrix `ρ = !![1/2, 1/2; 1/2, 1/2]`, `printedDensityExpansion 1 ρ ≠ ρ`.
- **Sharp repair**: Using `hamiltonianCoeff ℏ H α = ((2 / ℏ) * Tr[H Ŝ_α]).re` and density
  prefactor `2 / ℏ^2`, `repairedHamiltonianExpansion_eq_self` and `repairedDensityExpansion_eq_self`
  hold for every `N : ℕ`, `ℏ ≠ 0`, and Hermitian `H` / trace-1 Hermitian `ρ`.
