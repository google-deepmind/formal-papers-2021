# Kronecker Comultiplication of Stable Characters and Restriction From $S_{mn}$ to $S_m \times S_n$ (`arXiv:2112.01456`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Kronecker Comultiplication of Stable Characters and Restriction From $S_{mn}$ to $S_m \times S_n$*
- **Author(s)**: Christopher Ryba
- **Copyright**: Copyright © 2021 Christopher Ryba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01456 (`arXiv:2112.01456v1`); arXiv math.RT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Christopher Ryba's paper
*Kronecker Comultiplication of Stable Characters and Restriction From $S_{mn}$ to $S_m \times S_n$*
(`arXiv:2112.01456`, compiled from `kron_comult.tex`). All
declarations are verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or external pillars.

All paper-specific declarations live inside `namespace Papers.arxiv_2112_01456` and are built
directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `TauCeti.SymmetricFunction R` (ring of symmetric functions $\Lambda_R$) and its Schur, homogeneous,
  elementary, and power-sum bases (`stableSchur`, `stableHsymm`, `stableEsymm`, `stablePsum`,
  `stablePsumPart`, `hallInner`, `biHallInner`);
- `TauCeti.SymmetricFunction.CompletedSymmetricFunction R` ($\widehat{\Lambda}_R$), `totalH` ($H$),
  `adamsOp` / `adamsOpCompleted`, `plethysm` / `completedTrunc` / `plethysmCompleted` /
  `plethysmCompletedBoth`, `symBaseChange` / `exists_integral_plethysm`, `totalLyndon` /
  `lyndonSymm` ($L$, $L_n$), `adjPlethysmToCompleted` / `adjPlethysmToCompleted_sum` /
  `adjPlethysmToCompleted_totalH`, `evalMultiset`, and `kroneckerComul` ($\Delta^*$)
  in `PaperLib.Combinatorics.SymmetricFunction.{Plethysm,CompletedPlethysm,LyndonPlethysm,KroneckerComul}`;
- `TauCeti.spechtModuleℂ` ($S^\lambda$), `TauCeti.spechtChar` ($\chi^\lambda$), and
  `TauCeti.spechtKroneckerCoeff` ($k_{\mu,\nu}^\lambda$);
- `Equiv.Perm.finTensor` / `Equiv.Perm.finTensorHom` ($S_m \times S_n \hookrightarrow S_{mn}$),
  `FDRep.externalTensor` ($\boxtimes$), and `CategoryTheory.Action.res (FGModuleCat ℂ)`.

## Module Guide & Paper Correspondence

- [`Papers/arxiv_2112_01456.lean`](Papers/arxiv_2112_01456/): root module re-exporting all 11
  formalization files below.
- [`RowPrependRimHook.lean`](Papers/arxiv_2112_01456/RowPrependRimHook.lean) (Sections 1, 2, 5): row-prepended partitions
  $\mu[n] = (n - |\mu|, \mu)$ (`CanPrependRow`, `prependRow`, `dropTopRow`, `prependRowPartition`),
  **Observation 2.1** rim-hook removal and addition classifications (`isRimHook_prependRow_iff`,
  `isRimHook_prependRow_iff_of_two_mul`, `isRimHook_of_prependRow_cases`,
  `isRimHook_right_prependRow_iff`, `isRimHook_right_prependRow_iff_of_two_mul`), and the degree-`2`
  disproof and repair for the Lyndon symmetric function exponent typo in Section 2
  (`literalLyndonTwo_degree_one_ne_zero`, `genuineLyndonTwo_eq_stableEsymm_two`).
- [`HopfDifferentialOps.lean`](Papers/arxiv_2112_01456/HopfDifferentialOps.lean) (Section 2): tensor-square Hall pairing
  (`biHallInner`, `separatingLeft_biHallInner`, `biHallInner_comul_tmul` from `Plethysm.lean`),
  skewing operators $f^\perp$ (`symmAdjOp`, `symmAdjOp_of_stablePsum`, `psumDerivOp`, `psumPartDerivOp`,
  `diffOpTerm`), **Lemma 2.2** antipode-adjoint identities
  (`antipodeAlgEquiv_stablePsumPart_mul_stableSchur_conjugate`,
  `antipodeAlgEquiv_symmAdjOp_stablePsumPart_stableSchur_conjugate`), and **Lemma 2.3** power-sum
  coproduct expansion (`comul_eq_sum_range_symmAdjOp_stablePsumPart`), together with **Proposition
  2.4** and its $g_0 = m$ Remark for general $g = g_0 + \cdots + g_d$ (allowing $g_0 \neq 0$) via
  iterated coproducts (`adjPlethysmToCompleted`, `adjPlethysmToCompleted_sum`,
  `adjPlethysmToCompleted_ofSymmetricFunction_sum`, `adjPlethysmToCompleted_natCast_smul_one`,
  `adjPlethysmToCompleted_totalH`, `hallInnerCompleted_adjPlethysmToCompleted`) as well as the
  finite-degree restriction ($g_0 = 0$) (`adjPlethysmCompleted`, `hallInner_adjPlethysmCompleted`,
  `adjPlethysmCompleted_apply_eq_zero_of_two_mul_lt`) in
  `PaperLib.Combinatorics.SymmetricFunction.LyndonPlethysm` and degree truncation for
  $f[L_{\ge 2}^\perp]$ (`lyndonSkewImage_apply_eq_zero_of_two_mul_lt` in `StableCharDiffOps.lean`).
- [`StableCharacters.lean`](Papers/arxiv_2112_01456/StableCharacters.lean) (Section 3): integral irreducible character
  basis $\tilde{s}_\lambda = \sum_\mu c_{\lambda,\mu} s_\mu$ with $c_{\lambda,\mu} =
  (-1)^{|\lambda|-|\mu|} \langle s_{\lambda'}, s_{\mu'}[L] H \rangle \in \mathbb{Z}$
  (`stableCharCoeff`), defining $\tilde{s}_\lambda$ and the upper-unitriangular basis
  (`stableCharSymm`, `stableCharSymmBasis`) over $\mathbb{Z}$ and arbitrary commutative rings $R$
  (in particular, a genuine $\mathbb{Z}$-module basis of $\Lambda_{\mathbb{Z}}$), **Proposition
  3.1(1)** (`stableCharSymm_apply_self`, `stableCharSymm_apply_eq_zero_of_lt`), **Proposition
  3.1(3)** (`stableCharSymm_eq_sum_range`, `hallInner_stableCharSymm_of_stableSchur_eq_hallInnerCompleted`),
  finite-degree span (`exists_repr_stableCharSymm_of_le`), and permutation eigenvalue multiset
  `permEigenvalues` (`evalMultiset_permEigenvalues_stablePsum`).
- [`StableCharDiffOps.lean`](Papers/arxiv_2112_01456/StableCharDiffOps.lean) (Section 3): Lyndon skew-plethysm
  (`lyndonSkewImage`, `lyndonSkewImage_apply_eq_zero_of_two_mul_lt`) and differential operator
  expansion (`stableCharDiffOp`, `stableCharDiffOp_mem_span_diffOpTerm`,
  `stableCharSymm_eq_sum_stableCharDiffOp`, **Proposition 3.3**).
- [`PermEquivEvaluation.lean`](Papers/arxiv_2112_01456/PermEquivEvaluation.lean) (Section 3): permutation-equivariant map
  counting (`permEquivMaps`, `card_permEquivMaps_eq_evalMultiset_stablePsumPart`), Schur
  eigenvalue evaluation (`evalMultiset_permEigenvalues_stableSchur`), and the Section 2 Remark link
  to $s_\mu[H^\perp]$ (`evalMultiset_permEigenvalues_stableSchur_eq_adjPlethysmToCompleted`).
- [`CharacterEvaluation.lean`](Papers/arxiv_2112_01456/CharacterEvaluation.lean) (Section 3): **Proposition 3.1(2)** proving
  $\tilde{s}_\lambda(\alpha_1, \ldots, \alpha_n) = \chi^{\lambda[n]}(g)$ for $n \ge 2|\lambda|$
  (`evalMultiset_permEigenvalues_stableCharSymm`) via sign-reversing involution on interlaced
  diagrams.
- [`MurnaghanStability.lean`](Papers/arxiv_2112_01456/MurnaghanStability.lean) (Section 1): reduced Kronecker coefficients
  $\tilde{k}_{\mu,\nu}^\lambda \in \mathbb{Z}$ (`reducedKroneckerCoeff`), structure constants of
  $\tilde{s}_\lambda$ over $\mathbb{Z}$ and arbitrary commutative rings $R$
  (`stableCharSymm_mul_stableCharSymm_eq_sum`), and Murnaghan's stability theorem
  (`reducedKroneckerCoeff_eq_spechtKroneckerCoeff`,
  `reducedKroneckerCoeff_eq_spechtKroneckerCoeff_of_two_mul_le`).
- [`StableRowTransition.lean`](Papers/arxiv_2112_01456/StableRowTransition.lean) (Section 5): transition coefficients
  $M_{\lambda,\mu}^{(i)}(n) \in \mathbb{Z}$ between $\tilde{s}_{\lambda[n]}$ and $s_{\mu[n-i]}$
  (`stableToSchurRowCoeff`, `stableToSchurRowCoeffInt`, `stableToSchurRowLimit`,
  `stableToSchurRowLimitInt`), explicit basis expansion (`stableCharSymm_prependRowPartition_eq_sum`),
  support bound $\lvert |\mu| - |\lambda| \rvert \le 2i$ (`stableToSchurRowCoeff_eq_zero_of_lt`,
  `stableToSchurRowLimit_eq_zero_of_lt`), and **Proposition 5.1** stabilization
  (`stableToSchurRowCoeff_eq_limit_of_le`, `stableToSchurRowCoeffInt_eq_limit_of_le`).
- [`SchurRowTransition.lean`](Papers/arxiv_2112_01456/SchurRowTransition.lean) (Section 5): inverse transition coefficients
  $N_{\mu,\lambda}^{(i)}(n) \in \mathbb{Z}$ between $s_{\mu[n]}$ and $\tilde{s}_{\lambda[n-i]}$
  (`schurToStableRowCoeff`, `schurToStableRowCoeffInt`, `schurToStableRowLimit`,
  `schurToStableRowLimitInt`), basis expansion (`stableSchur_prependRowPartition_eq_sum`), support
  bound $\lvert |\lambda| - |\mu| \rvert \le 2i$ (`schurToStableRowCoeff_eq_zero_of_lt`,
  `schurToStableRowLimit_eq_zero_of_lt`), and **Proposition 5.2** stabilization
  (`schurToStableRowCoeff_eq_limit_of_le`, `schurToStableRowCoeffInt_eq_limit_of_le`).
- [`KroneckerRestriction.lean`](Papers/arxiv_2112_01456/KroneckerRestriction.lean) (Section 4): embedding
  $S_m \times S_n \hookrightarrow S_{mn}$ (`finTensorHom_injective`, `finTensor_basis_tmul`),
  **Observation 4.1** eigenvalue product formula (`evalMultiset_permEigenvalues_finTensor`,
  `permEigenvalues_finTensor`), Kronecker comultiplication structure constants
  $R_{\mu,\nu}^\lambda \in \mathbb{Z}$ (`kronComulCoeff`, `kroneckerComul_stableCharSymm_eq_sum`),
  and **Theorem 4.2** proving
  $R_{\mu,\nu}^\lambda = \dim_{\mathbb{C}} \mathrm{Hom}_{S_m \times S_n}(S^{\mu[m]} \boxtimes S^{\nu[n]}, \mathrm{Res}_{S_m \times S_n}^{S_{mn}}(S^{\lambda[mn]}))$
  for $m, n \ge 2|\lambda|$ (`kronComulCoeff_eq_finrank_hom_externalTensor_res`,
  `kronComulCoeff_eq_finrank_hom_externalTensor_res_of_max`).
- [`TwoRowStability.lean`](Papers/arxiv_2112_01456/TwoRowStability.lean) (Section 5): two-row partitions $\rho[r][s]$
  (`twoRowPrepend`, `twoRowPrependPartition`), **Theorem 5.3** proving eventual constancy and
  convergence of $R_{\mu[n-a], \nu[n-b]}^{\lambda[n]}$ as $n \to \infty$
  (`kronComulPrependRowCoeff_eq_limit_of_le`, `tendsto_kronComulPrependRowCoeff`,
  `exists_tendsto_kronComulPrependRowCoeff`), and **Corollary 5.4** proving stabilization and
  iterated convergence of
  $\lim_{n \to \infty} \lim_{p,q \to \infty} \dim \mathrm{Hom}_{S_p \times S_q}(S^{\mu[n-a][p]} \boxtimes S^{\nu[n-b][q]}, \mathrm{Res}_{S_p \times S_q}^{S_{pq}}(S^{\lambda[n][pq]}))$
  (`twoRowRestrictionMult_eq_limit_of_le`, `tendsto_twoRowRestrictionMult_inner`,
  `tendsto_twoRowRestrictionMult_iterated`, `exists_iterated_limit_twoRowRestrictionMult`).

## Scope Notes

- **Cited Equation (1) (`PermEquivEvaluation.lean`)**: the background multiplicity identity
  cited from `[Gay]` is formalized at the symmetric-function / permutation-eigenvalue character
  level (`evalMultiset_permEigenvalues_stableSchur`) rather than constructing an explicit
  $GL_n(\mathbb{C})$ Schur functor $\mathbb{S}^\lambda(\mathbb{C}^n)$.
- **Theorem 4.2 partition bounds (`KroneckerRestriction.lean`)**:
  `kronComulCoeff_eq_finrank_hom_externalTensor_res` proves the paper's bound $m, n \ge 2|\lambda|$
  for all $|\mu|, |\nu| \le |\lambda|$ (guaranteeing $\mu[m]$ and $\nu[n]$ are always valid
  partitions), and `kronComulCoeff_eq_finrank_hom_externalTensor_res_of_max` handles arbitrary
  $\mu, \nu$ for $m \ge 2\max(|\lambda|, |\mu|)$, $n \ge 2\max(|\lambda|, |\nu|)$.
- **Lemma 2.2 & staged arXiv metadata**: both the printed multiplication identity and the proof's
  adjoint $p_\mu^\perp$ form are proved in `HopfDifferentialOps.lean`. The staged source directory
  (`SOURCE_LICENSE.txt`) records `arXiv:2112.01456` (CC BY 4.0)
  without an `arxiv_metadata.json` file, so an exact `vN` version suffix is not present in the
  staged metadata.

## Formalization Notes

This file documents minor typographical and notational discrepancies identified in the compiled
LaTeX source `kron_comult.tex` (`arXiv:2112.01456`) during
formalization, along with the mathematically sound statements formalized in Lean 4.

### 1. Missing Exponent $n/d$ in the Lyndon Symmetric Function Formula (Section 2, line 327)

- **Source location**: `kron_comult.tex`, Section 2, Definition of $L_n$, line 327:
  $$L_n = \frac{1}{n} \sum_{d \mid n} \mu(n/d) p_d.$$
- **Issue**: Without raising $p_d$ to the power $n/d$, the summand $p_d$ has degree $d$ rather than
  degree $n$, so $L_n$ is inhomogeneous and fails to equal the $GL(V)$-character of the degree-$n$
  component of the free Lie algebra (Witt's formula).
- **Formalized correction**:
  - In `PaperLib.Combinatorics.SymmetricFunction.LyndonPlethysm`, `lyndonSymm R n` defines
    $$L_n = \frac{1}{n} \sum_{d \mid n} \mu(d)\, p_d^{n/d} = \frac{1}{n} \sum_{d \mid n} \mu(n/d)\, p_{n/d}^d$$
    for $n \ge 1$ (with $L_0 = 0$), which is homogeneous of degree $n$ and satisfies
    `adjPlethysmCompleted_totalLyndon` and `exists_integral_lyndonSymm`.
  - In [`Papers/arxiv_2112_01456/RowPrependRimHook.lean`](Papers/arxiv_2112_01456/RowPrependRimHook.lean) (`Section 3:
    Lyndon exponent check`), `literalLyndonTwo_degree_one_ne_zero` formally proves that the
    unpowered expression $\frac{1}{2}(\mu(2)p_1 + \mu(1)p_2) = \frac{1}{2}(-p_1 + p_2)$ has
    nonzero degree-$1$ component $-\frac{1}{2}p_1 \ne 0$, whereas the genuine homogeneous degree-$2$
    Lyndon symmetric function $\frac{1}{2}(p_1^2 - p_2)$ equals $e_2$ with zero degree-$1$
    component (`genuineLyndonTwo_eq_stableEsymm_two`).

### 2. Repeated Index $\tilde{s}_\mu \otimes \tilde{s}_\mu$ in Theorem 4.2 (Section 4, line 426)

- **Source location**: `kron_comult.tex`, Section 4, Theorem 4.2,
  line 426:
  $$\Delta^*(\tilde{s}_\lambda) = \sum_{\mu, \nu} R_{\mu, \nu}^\lambda \tilde{s}_\mu \otimes \tilde{s}_\mu.$$
- **Issue**: The second tensor factor is printed as $\tilde{s}_\mu$ instead of $\tilde{s}_\nu$
  (as confirmed immediately below in the proof at lines 438–439, which write
  $\sum_{\mu, \nu} R_{\mu, \nu}^\lambda \tilde{s}_\mu(\alpha_i) \otimes \tilde{s}_\nu(\beta_j)$).
- **Formalized correction**: In [`Papers/arxiv_2112_01456/KroneckerRestriction.lean`](Papers/arxiv_2112_01456/KroneckerRestriction.lean),
  `kronComulCoeff` and `kroneckerComul_stableCharSymm_eq_sum` expand $\Delta^*(\tilde{s}_\lambda)$
  in the basis $\tilde{s}_\mu \otimes \tilde{s}_\nu$ with coefficients $R_{\mu, \nu}^\lambda$.

### 3. Redundant Summation Indices $\sum_\mu \sum_\nu$ in Theorem 5.3 Proof (Section 5, lines 566, 577)

- **Source location**: `kron_comult.tex`, Section 5, proof of Theorem 5.3,
  lines 566 and 577:
  $$R_{\mu[n-a], \nu[n-b]}^{\lambda[n]} = \sum_{i \geq 0} \sum_{\rho} M_{\lambda, \rho}^{(i)}(n) \sum_{\sigma, \tau} k_{\sigma[n-i], \tau[n-i]}^{\rho[n-i]} \sum_{\mu} N_{\sigma, \mu}^{(a-i)}(n-i) \sum_{\nu} N_{\tau, \nu}^{(b-i)}(n-i).$$
- **Issue**: When extracting the coefficient of $\tilde{s}_{\mu[n-a]} \otimes \tilde{s}_{\nu[n-b]}$
  from line 561, $\mu$ and $\nu$ are fixed outer parameters on the left-hand side rather than
  summation variables on the right-hand side.
- **Formalized correction**: In [`Papers/arxiv_2112_01456/TwoRowStability.lean`](Papers/arxiv_2112_01456/TwoRowStability.lean),
  `kronComulPrependRowCoeff_eq_sum` and `twoRowKronComulLimit` sum over $i$, $\rho$, $\sigma$, and
  $\tau$ for fixed $\lambda, \mu, \nu, a, b$.
