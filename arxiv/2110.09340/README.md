# Formalization of *Fixed points of Koch's maps* (`arXiv:2110.09340v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Van Tu Le, *Fixed points of Koch's maps* (`arXiv:2110.09340v1`, DOI `10.1090/ecgd/370`).

## Scope

- **Completeness**: Formalizes every compiled definition, lemma, proposition, and theorem in `koch_map.tex`, including the sequence-space construction $F_{k,m} \colon \mathcal{M}_{k,m} \to \mathcal{M}_{k,m}$, holomorphic conjugacy with Sarah Koch's maps $G_{k,m}$, partial order $\preceq$, post-critical locus $PC(F_{k,m}) = \Delta_{k,m}$, quadratic-differential contraction outside $PC(F_{k,m})$ (both fixed points and periodic cycles, Theorem 1), annihilator spectral analysis inside $PC(F_{k,m})$, Theorem B', amended Theorem A' (together with formal counterexamples to the two literal discrepancies documented in `## Formalization Notes`), Theorem A, and the induced post-critically algebraic endomorphism on $\mathbb{CP}^{k+m-2}$ verifying Conjecture 1 at fixed points.
- **Open Conjecture**: Conjecture 1 is stated as a named `Prop` definition `PaperLib.Dynamics.PostcriticallyAlgebraicPeriodicEigenvalueConjecture` in `PaperLib/Dynamics/Complex/ProjectiveEndomorphism.lean` (never axiomatized); its fixed-point case for Koch maps is proved unconditionally in `Papers.arxiv_2110_09340.kochProjectiveEndo_fixedPt_eigenvalue`.
- **Formalization notes**: Two local statement discrepancies in literal Theorem A' (`koch_map.tex:315–327`) are refuted on explicit counterexamples and repaired cleanly in `Papers.arxiv_2110_09340.theoremA_prime`; see `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2110.09340/Defs.lean` | Sec. 1, Sec. 2.1 (Lemmas 2.1, 2.3, 2.5, 2.6; Defs. 2.2, 2.4) | `kochMapG`, `associatedPolyG`, `hyperSubspace`, `preperSubspace`, `moduliSubspace`, `kochSeqMap`, `moduliMap`, `isCompl_hyperSubspace_constSubspace`, `kochSeqMap_eq_iff`, `moduliMap_eq_zero_iff`, `surjective_moduliMap`, `iInter_range_iterate_kochSeqMap` |
| `Papers/arxiv-2110.09340/Dynamics.lean` | Sec. 3.1–3.3 (Lemmas 3.1, 3.4; Defs. 3.2, 3.5; Props. 3.3, 3.6) | `kochConjEquiv`, `semiconj_kochConjEquiv`, `KochPairLE`, `kochPairLE_iff_moduliSubspace_le`, `moduliMap_inclusion_eq`, `criticalSet_moduliMap`, `deltaSet`, `postCriticalSet_moduliMap_eq_deltaSet` |
| `Papers/arxiv-2110.09340/DualDerivative.lean` | Sec. 4.1, 4.2.1–4.2.2 (Defs. 4.1–4.2, Prop. 4.4, Lemmas 4.6–4.8) | `IsSeqExactType`, `unicriticalPoly`, `criticalOrbitSeq`, `fixedPt_moduliMap_eq_criticalOrbitSeq`, `omegaBasis`, `moduliDerivLinear`, `dualMap_moduliDerivLinear_omegaForm_one`, `dualMap_moduliDerivLinear_omegaForm_of_two_le` |
| `Papers/arxiv-2110.09340/QuadraticDifferentials.lean` | Sec. 4.2.3 (Lemmas 4.10–4.11) | `moduliDualInvLinear`, `moduliDerivLinear_dualMap_comp_moduliDualInvLinear`, `quadDiffDensity`, `quadDiffPushforwardLinear`, `quadDiffDensity_pushforward` |
| `Papers/arxiv-2110.09340/OutsidePostcritical.lean` | Sec. 4.2.3 (Prop. 4.9) | `quadDiffNorm`, `quadDiffNormOn_pushforward_step_lt`, `one_lt_norm_of_hasFixedPtEigenvalue_moduliMap_of_notMem_postCriticalSet`, `one_lt_norm_of_hasFixedPtEigenvalue_kochMapG_of_notMem_postCriticalSet` |
| `Papers/arxiv-2110.09340/PeriodicOutside.lean` | Sec. 1 (Theorem 1 / Koch 2013 Cor. 7.2) | `one_lt_norm_of_hasOrbitEigenvalue_moduliMap_of_notMem_postCriticalSet`, `one_lt_norm_of_hasOrbitEigenvalue_kochMapG_of_notMem_postCriticalSet` |
| `Papers/arxiv-2110.09340/InsidePostcritical.lean` | Sec. 4.2.4 (Prop. 4.12, Lemmas 4.13–4.17) | `moduliAnnihilator`, `annihilatorDualDerivLinear`, `alphaForm`, `betaForm`, `hasEigenvalue_annihilatorDualDerivLinear_zero_iff`, `hasEigenvalue_annihilatorDualDerivLinear_pos_iff`, `hasEigenvalue_annihilatorDualDerivLinear_iff` |
| `Papers/arxiv-2110.09340/MainTheorems.lean` | Sec. 1 & 2.2 (Theorem B', Theorem A' formalization notes & repair, Theorem A) | `theoremB_prime`, `nonvacuity_kochFixedPtEigenvalue`, `not_literalTheoremAPrimeClaim`, `not_repairedExclusiveTheoremAPrimeClaim`, `theoremA_prime`, `theoremA` |
| `Papers/arxiv-2110.09340/ProjectiveCorollary.lean` | Sec. 1 ($\mathbb{CP}^{k+m-2}$ endomorphism & Conjecture 1 at fixed points) | `kochProjectiveEndo`, `isPostcriticallyAlgebraic_kochProjectiveEndo`, `kochProjectiveEndo_fixedPt_eigenvalue`, `kochProjectiveEndo_periodicOutside_eigenvalue` |

## Supporting `PaperLib` Modules

- `PaperLib/Dynamics/Polynomial/PostcriticalMultiplier.lean` — Milnor Corollary 14.5 (`Polynomial.IsPostcriticallyFinite.one_lt_norm_periodicMultiplier_of_ne_zero`): every nonzero periodic-orbit multiplier of a post-critically finite complex polynomial of degree $d \ge 2$ satisfies $1 < \|\lambda\|$.
- `PaperLib/Dynamics/Complex/ProjectiveEndomorphism.lean` — holomorphic endomorphisms of $\mathbb{CP}^n$ (`PaperLib.Dynamics.ProjectivePolyEndo`), chart differentials, post-critical algebraicity (`PaperLib.Dynamics.ProjectivePolyEndo.IsPostcriticallyAlgebraic`), affine lift eigenvalue bridge, and Conjecture 1 (`PaperLib.Dynamics.PostcriticallyAlgebraicPeriodicEigenvalueConjecture`).

## Formalization Notes

Source pinned: Van Tu Le, *Fixed points of Koch's maps*, `arXiv:2110.09340v1` (`koch_map.tex`, DOI `10.1090/ecgd/370`).

Both discrepancies below are local statement discrepancies in **Theorem A'** that are cleanly repaired without affecting **Theorem B'** or **Theorem A**. Each literal claim is refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on an explicit non-degenerate witness (`Papers.arxiv_2110_09340.nonvacuity_kochFixedPtEigenvalue`), and the sharp amended statement is proved in `Papers.arxiv_2110_09340.theoremA_prime`.

### 1. Theorem A' (`koch_map.tex:315–327`, `arXiv:2110.09340v1`) — Preperiod of $z_1$ vs. Critical Value of $P_z$ when $k \ge 1$

- **Compiled statement**: Theorem A' states that for a fixed point $z = (z_1, \dots, z_{k+m-1})$ of $G_{k,m}$ with associated polynomial $P_z$, letting $z_1$ be preperiodic of exact preperiod $k'$ and period $m'$ to a cycle of multiplier $\lambda$ under $P_z$, one of Cases (1)–(3) holds.
- **Note**: When $k \ge 1$, the associated polynomial is
  $$P_z(t) = \left(t - \frac{\beta z_{k+m-1} - z_{k-1}}{\beta - 1}\right)^d,$$
  whose unique critical value is $0$, whereas $z_1 = P_z(0)$ is one step further along the critical orbit. Under the affine conjugacy $\varphi(t) = t - \frac{\beta z_{k+m-1} - z_{k-1}}{\beta - 1}$ to $Q(t) = t^d + \zeta_1$, the critical value $0$ of $P_z$ corresponds to the critical value $\zeta_1$ of $Q$ (matching the proof at `koch_map.tex:1437–1455`), whereas $z_1 = P_z(0)$ has preperiod $k' - 1$ whenever $0$ has preperiod $k' \ge 1$.
- **Explicit counterexample** (`Papers.arxiv_2110_09340.not_literalTheoremAPrimeClaim`):
  Take $d = 2$, $\beta = -1$, $(k, m) = (1, 2)$, $z = (4, 4) \in \mathbb{C}^2$, and $\mu = 2$ (eigenvalue $d = 2$ with eigenvector $z$). Then $P_z(t) = (t - 2)^2$, so $z_1 = 4$ is a fixed point of $P_z$ of exact type $(k', m') = (0, 1)$ with multiplier $\lambda = P_z'(4) = 4$. Case (1) fails since $2 \ne 0$, Case (2) fails since $G_{0,1}$ acts on $\mathbb{C}^0 = \{0\}$ (which has no eigenvalues), and Case (3) fails since $2^2 = 4 \ne 4^2 = 16$.
- **Repair** (`Papers.arxiv_2110_09340.theoremA_prime`): Take $(k', m')$ to be the exact preperiod and period of the critical value of $P_z$ (`associatedPolyGCritValue`, equal to $P_z(0) = -z_{m-1}^d = z_1$ when $k = 0$ and $0$ when $k \ge 1$).

### 2. Theorem A' (`koch_map.tex:318`, `arXiv:2110.09340v1`) — Non-Exclusivity of Cases (2) and (3)

- **Compiled statement**: Theorem A' states *"Only one of the following cases happens"* before listing Cases (1), (2), and (3).
- **Note**: Even after replacing $z_1$ by the critical value of $P_z$, Cases (2) and (3) are not mutually exclusive: the spectrum decomposes as the union
  $$\mathrm{Spec}(D_{\mathbf{z}} F_{k,m}) = \mathrm{Spec}(D_{\mathbf{z}} F_{k',m'}) \cup \mathrm{Spec}\!\left((D_{\mathbf{z}} F_{k,m})^*|_{\mathcal{M}_{k',m'}^0}\right)$$
  (`koch_map.tex:1445`), and an eigenvalue $\mu$ can belong to both spectral summands simultaneously.
- **Explicit counterexample** (`Papers.arxiv_2110_09340.not_repairedExclusiveTheoremAPrimeClaim`):
  Take $d = 6$, $\beta = \frac{1}{2} + \frac{\sqrt{3}}{2}\mathrm{i}$ (a primitive $6$-th root of unity satisfying $\beta^2 - \beta + 1 = 0$), $(k, m) = (1, 6)$, $z = (1, 1, 1, 1, 1, 1) \in \mathbb{C}^6$, and $\mu = 6$. Then $P_z(t) = (t - \beta^{-1})^6$, its critical value $0$ satisfies $P_z(0) = 1$ and $P_z(1) = 1$, so $(k', m') = (1, 1)$ with cycle multiplier $\lambda = P_z'(1) = 6\beta^{-1}$. Both Case (2) and Case (3) hold simultaneously:
  - Case (2): $w = (1) \in \mathbb{C}^1$ is a fixed point of $G_{1,1}$ outside $PC(G_{1,1})$ with eigenvalue $\mu = 6$;
  - Case (3): $\mu^6 = 6^6 = (6\beta^{-1})^6 = \lambda^{6/1}$ and $\mu^1 = 6 \ne 6\beta^{-1} = \lambda$.
- **Repair** (`Papers.arxiv_2110_09340.theoremA_prime`): Replace *"Only one of the following cases happens"* by the non-exclusive disjunction ("at least one of Cases (1), (2), (3) holds"; Case (1) remains disjoint from Cases (2) and (3)). Theorem A (`Papers.arxiv_2110_09340.theoremA`) follows unchanged.

## Source & Attribution

- **Title**: *Fixed points of Koch's maps*
- **Author(s)**: Van Tu Le
- **Copyright**: Copyright © 2021 Van Tu Le (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09340 (`arXiv:2110.09340v1`); DOI: https://doi.org/10.1090/ecgd/370; Conformal Geometry and Dynamics (American Mathematical Society)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
