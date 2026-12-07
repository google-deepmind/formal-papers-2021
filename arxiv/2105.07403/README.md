# Positivity Preservation of Implicit Discretizations of the Advection Equation (`arXiv:2105.07403v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yiannis Hadjimichael, David I. Ketcheson, and Lajos Lóczi**,
*"Positivity preservation of implicit discretizations of the advection equation"*
(`arXiv:2105.07403v1`, 2021).

## Source & Attribution

- **Title**: *Positivity preservation of implicit discretizations of the advection equation*
- **Author(s)**: Yiannis Hadjimichael, David I. Ketcheson, Lajos Lóczi
- **Copyright**: Copyright © 2021 Yiannis Hadjimichael, David I. Ketcheson, Lajos Lóczi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07403 (`arXiv:2105.07403v1`); arXiv math.NA (submitted 2021-05-16; compiled source `positivity.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2105_07403.lean` and `Papers/arxiv_2105_07403/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries,
and exact examples in Sections 1–4 of `arXiv:2105.07403v1` are formalized in Lean under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero
open-conjecture assumptions. All formal declarations live inside `namespace Papers.arxiv_2105_07403`
and build directly upon canonical matrix, Metzler, circulant-spectral, and DFT carriers from
`Mathlib` and `PaperLib` (`PaperLib.LinearAlgebra.Matrix.CirculantSpectral`,
`PaperLib.LinearAlgebra.Matrix.Metzler`, `PaperLib.LinearAlgebra.Matrix.TwistedCirculant`).

Non-theorem commentary in the manuscript — specifically the numerical root approximations and
table values in Remark 4 ($\nu_*(p, q)$ for $m = 5$, Rojo–Soto numerical lower bound $3.9173$ vs
$\nu_R(2, 1) \approx 4.4111$), floating-point corner coordinates in the figure captions, and the
authors' two stated open conjectures in Sections 4.1–4.2 ($M_{1,m} < 0$ for all even $m$, $\nu > 0$,
and $\theta \in (0, 1]$) — is outside the formal theorem statements, while the proven small-even
cases ($m \in \{6, 8, 10\}$ for 4th-order, $m \in \{8, 10\}$ for 6th-order, and
$m \in \{4, 6, 8, 10\}$ for Fourier spectral collocation, including the exact polynomial $p_8$) and
the general large-CFL Propositions 1–2 are formally proved.

## Paper-to-Lean Mapping

| Paper Section / Result (`positivity.tex`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| **Sections 1–2** (``, ``, ``, ``, ``, ``) | Continuous periodic advection PDE, semi-discrete ODE & Metzler iff characterization, fully discrete entrywise non-negativity, upwind & 2nd-order centered operators, $\theta$-method step matrix $M = R(\nu L)$, unitary DFT diagonalization | [`Papers/arxiv_2105_07403/Defs.lean`](Papers/arxiv_2105_07403/Defs.lean): `advectionSol_nonneg`, `isSemiDiscretePosPreserving_iff_isMetzler`, `isFullyDiscretePosPreserving_iff_isEntrywiseNonneg`, `upwindMatrix_isMetzler`, `not_isSemiDiscretePosPreserving_centeredDiff2Matrix`, `thetaStepMatrix`, `centeredThetaMatrix`, `dftUnitary`, `thetaStepMatrix_firstRow_eq_sum_trig` |
| **Section 2.1** (``, Theorem 1 ``, Remarks 4–5 ``) | Fourier parity analysis of 2nd-order centered $\theta$-method: even-$m$ negativity ($M_{1,m} < 0$, $M_{1,2} = -M_{1,m}$), odd-$m$ large-CFL positivity on $\theta \in [\frac{m-1}{m}, 1]$, eigenvalue power-sum trace bounds, negative-speed ($a < 0$) symmetry | [`Papers/arxiv_2105_07403/FourierCentered.lean`](Papers/arxiv_2105_07403/FourierCentered.lean): `centeredThetaMatrix_firstRow_last_lt_zero_of_even`, `not_isFullyDiscretePosPreserving_centeredThetaMatrix_cflNumber_of_even`, `exists_dt_forall_isFullyDiscretePosPreserving_centeredThetaMatrix_of_odd`, `centeredThetaMatrix_eigenvalue_power_sum_bounds`, `centeredThetaMatrix_neg_nu_firstRow_symm` |
| **Section 3.1** (``, Example 1 ``, Corollary 1 ``) | Bijection $\mu \leftrightarrow y \in (0, 1)$, closed-form determinant $\mathcal{D}_k$, sparse polynomials $P_{L,k,\theta}$, $P_{j,k}$, $P_{R,k}$, exact $m = 3, 5$ rows, linear recurrences, trigonometric-sparse identities | [`Papers/arxiv_2105_07403/AlgebraicEntries.lean`](Papers/arxiv_2105_07403/AlgebraicEntries.lean): `yParam`, `yToCflScale`, `detPolyD`, `polyPL`, `polyPjk`, `polyPR`, `numPolyP`, `centeredThetaMatrix_odd_zero_zero_eq`, `centeredThetaMatrix_odd_firstRow_eq`, `corollary1_top_left_identity`, `corollary1_other_entries_identity`, `corollary1_det_prod_identity`, `detPolyD_rec`, `numPolyP_index_rec` |
| **Section 3.2 (Part I)** (``, Corollaries 2–3, Lemmas 1–3 ``–``) | Reduction of $M(2k+1,\theta,\nu) \ge 0$ to $P_{L,k,\theta}$ and $P_{R,k}$, unique roots $y_R(k)$ and $y_L(k,\theta)$, radical bounds and $O(1/k^2)$ asymptotics for $y_R(k)$, auxiliary $\Theta(y,k)$ monotonicity and limits | [`Papers/arxiv_2105_07403/PositivityRoots.lean`](Papers/arxiv_2105_07403/PositivityRoots.lean): `isEntrywiseNonneg_centeredThetaMatrix_odd_iff_poly`, `yR`, `yR_bounds`, `yR_asymptotic`, `thetaAux`, `strictMonoOn_thetaAux`, `yL`, `polyPL_nonneg_iff_le_yL`, `strictMonoOn_yL` |
| **Section 3.2 (Part II)** (``, Corollaries 4–5, Lemma 4 ``, Theorem 2 ``, Remark ``) | CFL thresholds $\nu_R(k,\theta)$ and $\nu_L(k,\theta)$, critical weight $\theta_k \in [1/2, \frac{2k}{2k+1})$, complete 4-regime odd-grid classification ($\theta < 1/2$, $\theta = 1/2$, $\theta \in (1/2, 1)$, $\theta = 1$), simultaneous corner vanishing, $M(3, 1/2, 4)$, and $m = 5$ witnesses | [`Papers/arxiv_2105_07403/PositivityThresholds.lean`](Papers/arxiv_2105_07403/PositivityThresholds.lean): `nuR`, `nuL`, `thetaCrit`, `existsUnique_thetaCrit`, `not_isFullyDiscretePosPreserving_centeredThetaMatrix_odd_of_lt_half`, `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_half_iff`, `finite_admissible_odd_grids_of_mem_Ioo`, `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_iff`, `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_one_iff`, `centeredThetaMatrix_corner_vanish`, `centeredThetaMatrix_three_half_four` |
| **Sections 4 & 4.1** (``, ``, Proposition 1 ``, Remark 15 ``) | Skew-symmetric semi-discrete & $\theta = 0$ impossibility, general $(2p+1)$-point centered stencils, 4th- and 6th-order large-CFL even-grid negativity, symbolic small-even impossibility ($m \in \{6,8,10\}$ and $m \in \{8,10\}$), odd-grid large-CFL positivity | [`Papers/arxiv_2105_07403/HigherOrderSpectral.lean`](Papers/arxiv_2105_07403/HigherOrderSpectral.lean): `not_isEntrywiseNonneg_thetaStepMatrix_zero_of_transpose_eq_neg`, `centeredDiffStencilMatrix`, `centeredDiff4ThetaMatrix`, `centeredDiff6ThetaMatrix`, `exists_cfl_forall_not_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_of_even`, `not_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_small_even`, `not_isFullyDiscretePosPreserving_centeredDiff6ThetaMatrix_small_even`, `exists_cfl_forall_isFullyDiscretePosPreserving_centeredDiff4ThetaMatrix_of_odd`, `exists_cfl_forall_isFullyDiscretePosPreserving_centeredDiff6ThetaMatrix_of_odd` |
| **Section 4.2** (``, Proposition 2 ``) | Cotangent/cosecant Fourier spectral collocation matrix $L$, unitary DFT spectrum $\lambda_\ell$, even-grid large-CFL negativity, small-even ($m \in \{4,6,8,10\}$) impossibility and $p_8(y) < 0$, odd-grid large-CFL positivity | [`Papers/arxiv_2105_07403/SpectralCollocation.lean`](Papers/arxiv_2105_07403/SpectralCollocation.lean): `spectralCollocationMatrix`, `spectralMode`, `spectralCollocationMatrix_map_ofReal_eq_dftUnitary_conj`, `exists_cfl_forall_not_isFullyDiscretePosPreserving_spectralThetaMatrix_of_even`, `not_isFullyDiscretePosPreserving_spectralThetaMatrix_small_even`, `spectralPolyP8_lt_zero`, `spectralThetaMatrix_eight_last_eq_spectralPolyP8`, `exists_cfl_forall_isFullyDiscretePosPreserving_spectralThetaMatrix_of_odd` |
| **Umbrella module** | Re-exports the complete formalization | [`Papers/arxiv_2105_07403.lean`](Papers/arxiv_2105_07403/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2105_07403'
lake exe axioms --module 'Papers.arxiv_2105_07403'
```
