# Randomized Nyström Preconditioning (`arXiv:2110.02820`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all 19 compiled mathematical claims (4 theorems, 6 propositions, 5 lemmas,
and 4 corollaries) in *"Randomized Nyström Preconditioning"* by Zachary Frangella, Joel A. Tropp,
and Madeleine Udell, proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Randomized Nyström Preconditioning*
- **Author(s)**: Zachary Frangella, Joel A. Tropp, Madeleine Udell
- **Copyright**: Copyright © 2021 Zachary Frangella, Joel A. Tropp, Madeleine Udell (retained under
  CC BY 4.0; published version DOI `10.1137/21m1466244`, 2023).
- **Source**: https://arxiv.org/abs/2110.02820 (`arXiv:2110.02820v2`, DOI:
  https://doi.org/10.1137/21m1466244); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All 19 compiled mathematical results in `arXiv:2110.02820`
  (compiled from `arxiv_submission.tex` through `arxiv_supplement.tex`; uncompiled orphan
  `ex_shared.tex` is excluded). Section 6 (`NumericalExperiments.tex`) and the experimental
  appendix (`arxiv_supplement.tex:184-268`) contain empirical benchmarks and plots rather than
  mathematical theorems, and are not formalized.
- **Verified Norm Discrepancy**: `ConvergenceCorollary` (`NystromPCG.tex:182-195`) and the
  Introduction Convergence Corollary (`introduction.tex:107-118`) state the relative error bound in
  the $M$-norm ($M = P^{-1/2} A_\mu P^{-1/2}$) rather than the true PCG $A_\mu$-energy norm. We
  prove an explicit counterexample (`exists_convergenceCorollary_M_norm_counterexample`) and prove
  the sharp repaired statements in the $A_\mu$-energy norm along with all downstream results. See
  [Formalization Notes](#formalization-notes).

## Module Architecture

### Paper Modules (`Papers/arxiv_2110_02820/`)

All paper-specific declarations live in `namespace Papers.arxiv_2110_02820` and are exported via
`Papers/arxiv_2110_02820.lean`:

| Module | Contents |
| --- | --- |
| `Defs.lean` | Sorted eigenvalues `nthEig`, Nyström approximation `nystromApprox` (`NysPropLemma`), regularized matrix `regMatrix`, effective dimension `effDim` (`KeyLemma`), tail stable rank `tailStableRank`. |
| `Resolvent.lean` | Bhatia's resolvent inequality (`fact-bhatia`), regularized inverse approximation (`GenInvErrBnd`), best rank-`ℓ` approximation `bestRankApprox`, Woodbury identity (`SketchInv`). |
| `Preconditioner.lean` | Nyström preconditioner `nystromPrecond`, symmetric preconditioning `symmPrecond`, eigenspace factorizations, Loewner bounds, and measurability. |
| `ConditionBounds.lean` | Deterministic condition-number sandwich (`NysPCGThm`), optimal constant-off-subspace preconditioner (`eqn-optimal-prec-value`), repaired PCG convergence corollaries (`ConvergenceCorollary`, Intro Corollary), and $M$-norm counterexample. |
| `RandomizedNystrom.lean` | Gaussian pseudoinverse moments (`GaussInvLemma`), Squared Chevet inequality (`SquaredChevet`, recalled from `PaperLib`), expected Nyström error bounds (`NysExpBound`, `NysExpCorr`), and Nyström sketch-and-solve bounds (`NysInvBnd`). |
| `AdaptiveRank.lean` | Main expected condition-number theorem (`MainThm` / `NysPCGEffDimThm`), Markov bound, Strategy-1 adaptive rank-doubling theorem (`AdaNysRankThm`) and `τ = 44, δ = 1/4` corollary, and non-vacuity witness. |
| `AdaptiveRankRatio.lean` | Gordon escape tail bound and second-moment Frobenius bound for Nyström error, proving Strategy-2 adaptive rank selection (`AdaRankRatProp`). |

### New Paper-Independent `PaperLib` Modules

Three general random-matrix modules were added to `PaperLib/Probability/RandomMatrix/` under
standard Lean axioms:

- `PaperLib.Probability.RandomMatrix.SlepianComparison` — Slepian's tail comparison and
  Kahane-interpolation squared positive-part comparison inequalities for centered Gaussian vectors.
- `PaperLib.Probability.RandomMatrix.SquaredChevet` — Squared Chevet inequality for bilinear
  Gaussian matrix norms `𝔼[‖S G T‖²]` (formalizing `` in full generality).
- `PaperLib.Probability.RandomMatrix.GordonComparisonExtra` — Gordon's Gaussian min-max comparison
  inequality and escape-through-a-mesh tail bound for Gaussian kernels intersecting compact subsets
  of the unit sphere.

## Correspondence Table

| Paper Claim | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Theorem (`MainThm`) | `introduction.tex:91-97` | `nysPCGEffDimThm`, `nysPCGEffDimThm_prob_le_56`, `exists_mainThm_nontrivial_witness` (`AdaptiveRank.lean`) |
| Corollary (Intro Convergence) | `introduction.tex:107-118` | `nystromPCG_convergence_of_cond_le_56_intro`, `exists_convergenceCorollary_M_norm_counterexample` (`ConditionBounds.lean`) |
| Lemma (`NysPropLemma`) | `NystromApproximation.tex:18-28` | `posSemidef_nystromApprox`, `rank_nystromApprox_le`, `nystromApprox_eq_of_range_eq`, `nystromApprox_le`, `nthEig_nystromApprox_le` (`Defs.lean`) |
| Proposition (`NysExpBound`) | `NystromApproximation.tex:98-109` | `nysExpBound`, `nysExpBound_at_p` (`RandomizedNystrom.lean`) |
| Corollary (`NysExpCorr`) | `NystromApproximation.tex:118-123` | `nysExpCorr` (`RandomizedNystrom.lean`) |
| Proposition (`GenInvErrBnd`) | `RegularizedInverse.tex:20-28` | `opNorm_regInv_sub_le`, `opNorm_regInv_sub_bestRankApprox_eq` (`Resolvent.lean`) |
| Lemma (`SketchInv`) | `NystromSketchSolve.tex:25-33` | `regInv_eq_woodbury` (`Resolvent.lean`) |
| Theorem (`NysInvBnd`) | `NystromSketchSolve.tex:53-67` | `nysInvBnd_expErr`, `nysInvBnd_relErr` (`RandomizedNystrom.lean`) |
| Theorem (`NysPCGEffDimThm`) | `NystromPCG.tex:154-161` | `nysPCGEffDimThm`, `nysPCGEffDimThm_prob_le_56` (`AdaptiveRank.lean`) |
| Corollary (`ConvergenceCorollary`) | `NystromPCG.tex:182-195` | `nystromPCG_convergence_of_cond_le_56`, `exists_convergenceCorollary_M_norm_counterexample` (`ConditionBounds.lean`) |
| Proposition (`NysPCGThm`) | `NystromPCG.tex:206-220` | `nystromPrecond_cond_sandwich`, `nystromPrecond_cond_sandwich_of_posDef`, `nystromPrecond_cond_le_div_mu` (`ConditionBounds.lean`) |
| Lemma (`KeyLemma`) | `NystromPCG.tex:256-267` | `nthEig_le_of_effDim_le`, `tailSum_div_le_effDim`, `sum_tailEig_le_effDim_mul`, `effDim_tail_tradeoff` (`Defs.lean`) |
| Theorem (`AdaNysRankThm`) | `NystromPCG.tex:349-359` | `adaNysRankThm` (`AdaptiveRank.lean`) |
| Corollary (`τ = 44, δ = 1/4`) | `NystromPCG.tex:362-369` | `adaNysRankThm_corollary_44` (`AdaptiveRank.lean`) |
| Proposition (`AdaRankRatProp`) | `NystromPCG.tex:378-385` | `adaRankRatProp`, `adaRankRatProp_zero`, `adaRankRatProp_of_posDef` (`AdaptiveRankRatio.lean`) |
| Proposition (`GaussInvLemma`) | `arxiv_supplement.tex:5-15` | `integral_pinv_frobenius_sq_stdGaussianMatrix`, `sqrt_integral_pinv_frobenius_sq_stdGaussianMatrix`, `integral_pinv_opNorm_sq_stdGaussianMatrix_le`, `sqrt_integral_pinv_opNorm_sq_stdGaussianMatrix_le` (`RandomizedNystrom.lean`) |
| Proposition (`SquaredChevet`) | `arxiv_supplement.tex:20-24` | `squaredChevet` (`RandomizedNystrom.lean`, instantiating `ProbabilityTheory.integral_opNorm_mul_mul_stdGaussianMatrix_sq_le` in `PaperLib/Probability/RandomMatrix/SquaredChevet.lean`) |
| Lemma (`fact-bhatia`) | `arxiv_supplement.tex:58-62` | `unitarilyInvariantSeminorm_inv_add_one_sub_le`, `opNorm_inv_add_one_sub_le`, `nthEig_inv_add_one_sub_le` (`Resolvent.lean`) |
| Lemma (`eqn-optimal-prec-value`) | `arxiv_supplement.tex:91-99` | `optimalLowRankPrecond_cond_eq`, `optimalLowRankPrecond_cond_le` (`ConditionBounds.lean`) |

## Formalization Notes

This section records verified mathematical discrepancies and formalization details observed during
the formalization of Zachary Frangella, Joel A. Tropp, and Madeleine Udell,
*"Randomized Nyström Preconditioning"* (`arXiv:2110.02820`, compiled from
`arxiv_submission.tex`).

### 1. Error Norm in the Nyström PCG Convergence Corollaries (`ConvergenceCorollary` and Introduction Corollary)

- **Locations**:
  - `NystromPCG.tex:182-195` (``)
  - `introduction.tex:107-118` (Introduction Corollary, *"Nyström PCG: Convergence"*)
  - `Appendix.tex:186-200` (``)
- **Discrepancy**:
  Both corollaries state that the iterates $x_t$ of Nyström PCG (``) initialized
  at $x_0 = 0$ for the linear system $A_\mu x_\star = b$ satisfy
  $$\frac{\|x_t - x_\star\|_M}{\|x_\star\|_M} < 2 \cdot (0.77)^t,$$
  where $M = P^{-1/2} A_\mu P^{-1/2}$ (written $\|\cdot\|_{\mathrm{PCG}}$ with
  $\|u\|_{\mathrm{PCG}}^2 = u^T (P^{-1/2} A_\mu P^{-1/2}) u$ in `introduction.tex:115`).
  However, preconditioned conjugate gradients (``) is standard conjugate
  gradients applied to the transformed system $M y_\star = P^{-1/2} b$ with $y_t = P^{1/2} x_t$.
  Therefore the invariant CG energy norm is
  $$\|y_t - y_\star\|_M = \|P^{1/2}(x_t - x_\star)\|_{P^{-1/2} A_\mu P^{-1/2}} = \|x_t - x_\star\|_{A_\mu},$$
  i.e. the **$A_\mu$-energy norm**, **not** the $M$-norm of $x_t - x_\star$ itself.
- **Formalized Counterexample (standard Lean axioms)**:
  `Papers.arxiv_2110_02820.exists_convergenceCorollary_M_norm_counterexample` in
  `Papers/arxiv_2110_02820/ConditionBounds.lean` constructs an explicit $8 \times 8$ instance
  satisfying every standing and local hypothesis:
  $A = \operatorname{diag}(99, 0, 0, 0, 0, 0, 0, 15) \succeq 0$, $\mu = 1$,
  $\ell = 2\lceil \tfrac{3}{2} d_{\mathrm{eff}}(1) \rceil + 1 = 7$,
  $X = [e_0, \dots, e_6]$, Nyström preconditioner $P = \operatorname{diag}(100, 1, \dots, 1)$,
  $M = P^{-1/2} A_1 P^{-1/2} = \operatorname{diag}(1, \dots, 1, 16)$ with $\kappa_2(M) = 16 \le 56$,
  and $b = (1000, 0, \dots, 0, 16) \ne 0$. After $t = 1$ PCG iteration from $x_0 = 0$, the literal
  $M$-norm relative error exceeds $2 \cdot (0.77)^1$.
- **Sharp Repair (proved in full)**:
  Replacing $\|\cdot\|_M$ on $x_t - x_\star$ by the true PCG energy norm $\|\cdot\|_{A_\mu}$
  (equivalently $\|P^{1/2}(x_t - x_\star)\|_M$) restores the exact geometric decay bound and
  iteration counts. Both repaired corollaries and all downstream convergence bounds (including
  Statement 3 of `` and its $\tau = 44, \delta = 1/4$ corollary) are proved in
  `Papers/arxiv_2110_02820/ConditionBounds.lean` (`nystromPCG_convergence_of_cond_le_56`,
  `nystromPCG_convergence_of_cond_le_56_intro`, `pcg_convergence_iterations_of_tau0`,
  `pcg_convergence_iterations_tau_44`) and `Papers/arxiv_2110_02820/AdaptiveRank.lean`
  (`adaNysRankThm`, `adaNysRankThm_corollary_44`).

### 2. Initial Sketch Size $\ell_0 \le \tilde{\ell}$ in `AdaNysRankThm`

- **Locations**: `NystromPCG.tex:349-369` (``
  and its $\tau = 44, \delta = 1/4$ corollary), `Papers/arxiv_2110_02820/AdaptiveRank.lean`
  (`adaNysRankThm`, `adaNysRankThm_corollary_44`).
- **Detail**: Item 2 states that the final sketch size satisfies
  $\ell \le 4\lceil 2 d_{\mathrm{eff}}(\delta\tau\mu/11)\rceil + 2 = 2\tilde{\ell}$, tacitly
  assuming $\ell_0 \le \tilde{\ell}$ (otherwise $\lceil \log_2(\tilde{\ell}/\ell_0) \rceil = 0$
  and the initial stage terminates at $\ell = \ell_0$). In `adaNysRankThm` and
  `adaNysRankThm_corollary_44`, item 2 holds unconditionally as
  $\ell \le \max(\ell_0, 4\lceil 2 d_{\mathrm{eff}}(\dots)\rceil + 2)$ and also includes the
  exact bound $\ell \le 4\lceil 2 d_{\mathrm{eff}}(\dots)\rceil + 2$ under the explicit
  implication $\ell_0 \le \tilde{\ell}$.

### 3. Minor Proof-Step Discrepancies (Statements True as Written)

The following three proof-step slips occur in `Appendix.tex`, while the corresponding stated
results themselves hold as stated and are proved in full in Lean:

1. **`Appendix.tex:200` (Proof of `ConvergenceCorollary`)**: The final line of the proof writes
   $t \ge \lceil 3.8 \log(1/\epsilon) \rceil$, omitting the factor of $2$ inside the logarithm. The
   corollary statements in `NystromPCG.tex:193` ($\lceil 3.8 \log(2/\epsilon) \rceil$) and
   `introduction.tex:116` ($\lceil 3.9 \log(2/\epsilon) \rceil$) include the factor of $2$ and hold
   for all $\epsilon > 0$ (proved in `nystromPCG_convergence_of_cond_le_56` and
   `nystromPCG_convergence_of_cond_le_56_intro`).
2. **`Appendix.tex:221` (Proof of `AdaNysRankThm`)**: Step (1) of the expectation display cites
   `` with constants $3 \lambda_p + \frac{2 e^2}{p} \sum_{j=p}^n \lambda_j$,
   whereas `` (`NystromApproximation.tex:106-107`) gives
   $(1 + \frac{2(\ell - p)}{p - 1}) \lambda_{\ell - p + 1} + \frac{2 e^2 \ell}{p^2 - 1} \sum_{j > \ell - p} \lambda_j$
   (at $\ell = 2p - 1$, tail coefficient $\frac{2 e^2 (2p - 1)}{p^2 - 1} \approx \frac{4 e^2}{p}$,
   roughly twice as large). Nevertheless, the stated expectation bound $\mathbb{E}[\|E\|] \le \delta\tau\mu$
   and Theorem `` hold as written; `AdaptiveRank.lean` proves them directly via
   the sharper Frobenius/HMT split bounds (`integral_opNorm_sub_nystromApprox_le_frobenius` and
   `integral_opNorm_sub_nystromApprox_le_hmt`).
3. **`Appendix.tex:242` (Proof of `AdaRankRatProp`)**: The proof asserts that
   $\ell \ge 2\lceil 2 d_{\mathrm{eff}}(\tau\mu) \rceil + 1$ implies $\mathbb{E}[\|E\|] \le \tau\mu$
   via `` and ``, which gives a larger constant than $1$ (e.g.
   when $\ell$ is small and $A$ has a spike). Nevertheless, Proposition ``
   itself (`NystromPCG.tex:378-385`) holds as stated for all $\tau \ge 0$ and $\delta > 0$;
   `AdaptiveRankRatio.lean` proves it directly by combining Gordon's escape-through-a-mesh tail
   bound (`measureReal_opNorm_sub_nystromApprox_gt_le_gordon`) with first- and second-moment
   Frobenius bounds (`integral_opNorm_sub_nystromApprox_le_frobenius`,
   `integral_opNorm_sub_nystromApprox_sq_le_frobenius`).
