# Eigendamage: Variational Approximation of Cohesive Fracture in 1D (`arXiv:2106.06470v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Eigendamage: an Eigendeformation model for the variational approximation of cohesive fracture -- a one-dimensional case study* by Veronika Auer-Volkmann, Lisa Beck, and Bernd Schmidt (`arXiv:2106.06470v2`). All declarations in `Papers/arxiv-2106.06470/` and the companion `PaperLib/` analysis modules are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Statement Notes for `arXiv:2106.06470v2`

This file records a minor statement discrepancy encountered when formalizing the unrestricted ($K = \infty$) convergence mode in *Eigendamage: an Eigendeformation model for the variational approximation of cohesive fracture -- a one-dimensional case study* by Veronika Auer-Volkmann, Lisa Beck, and Bernd Schmidt (`arXiv:2106.06470v2`, `main.tex`).

### Finite-Atomic Perturbations in $\mathcal{F}(u)$ under Partition-Localized Flat Convergence (`main.tex:484`, Theorem 2.3 & Corollary 5.7)

### Affected Source Statements

- Convergence definition in $L^0((a, b); \overline{\mathbb{R}}) \times \mathcal{M}(a, b)$ (`main.tex:482–484`, `arXiv:2106.06470v2`):
  $(u_\varepsilon, \gamma_\varepsilon) \to (u, \gamma)$ is defined to mean $u_\varepsilon \to u$ almost everywhere on $(a, b)$ and $\|\gamma_\varepsilon - \gamma\|_{\mathrm{flat}, A} \to 0$ on every open $A \Subset \mathcal{F}(u) \setminus \{x_1, \dots, x_{m-1}\}$ **for some partition** $(x_0, \dots, x_m) \in \mathcal{P}$.
- Theorem 2.3 (`main.tex:485–487`) and Corollary 5.7 (`main.tex:1199–1204`), where the limiting energy $E(u, \gamma)$ (`main.tex:478–481`) assigns $+\infty$ unless $\gamma \mathbin{\llcorner} \mathcal{F}(u) = (D^s u + g \mathcal{L}^1) \mathbin{\llcorner} \mathcal{F}(u)$ on all of $\mathcal{F}(u) := \mathrm{int}\{x \in (a, b) : |u(x)| < \infty\}$.

### Observation and Counterexample

Because the convergence condition quantifies existentially over an arbitrary partition $(x_0, \dots, x_m) \in \mathcal{P}$ rather than requiring the interior partition points $x_i$ to lie outside $\mathcal{F}(u)$, a sequence $(u_\varepsilon, \gamma_\varepsilon)$ can converge to $(u, \gamma)$ even when $\gamma$ differs from $(D^s u + g\mathcal{L}^1)$ at finitely many interior points $x_1, \dots, x_{m-1} \in \mathcal{F}(u)$ (where test functions $\varphi \in W_0^{1,\infty}(A)$ with $A \Subset \mathcal{F}(u) \setminus \{x_1, \dots, x_{m-1}\}$ vanish).

Concretely, on $(a, b) = (0, 2)$ with $c_0 = 1 > 0$ and $\varepsilon_n = (n + 1)^{-1} \to 0^+$, take $u \equiv 0$ (so $\mathcal{F}(u) = (0, 2)$ and $D^s u = 0$), $\gamma = \delta_1$ (the Dirac mass at $1 \in (0, 2)$), and the constant approximating sequence $(u_n, \gamma_n) = (0, 0)$:

1. Choosing the two-subinterval partition $(x_0, x_1, x_2) = (0, 1, 2) \in \mathcal{P}$, every open $A \Subset (0, 2) \setminus \{1\}$ avoids $1$, so $\|0 - \delta_1\|_{\mathrm{flat}, A} = 0$ and $(0, 0) \to (0, \delta_1)$ in the convergence sense of `main.tex:484`.
2. Every approximating energy vanishes: $E_{\varepsilon_n}(0, 0) = 0$ for all $n \in \mathbb{N}$, hence $\liminf_{n \to \infty} E_{\varepsilon_n}(0, 0) = 0$.
3. However, $\delta_1 \mathbin{\llcorner} (0, 2) = \delta_1$ has a nontrivial atomic part at $1$ whereas $D^s 0 = 0$, so no $g \in L^1(0, 2)$ satisfies $\delta_1 = g\mathcal{L}^1$ on $(0, 2)$, giving $E(0, \delta_1) = +\infty > 0 = \liminf_{n \to \infty} E_{\varepsilon_n}(0, 0)$.

This counterexample (proved under standard Lean axioms) is formalized in `Papers/arxiv-2106.06470/DefsKInfty.lean` as:

- `Papers.arxiv_2106_06470.tendsto_zero_dirac_counterexample`

### Resolution in the Formalization

In the proof of Corollary 5.7 (`main.tex:1206–1213`), compactness (Theorem 4.3) produces a limit measure $\gamma'$ with $\gamma' \mathbin{\llcorner} \mathcal{F}(u) = (D^s u + g'\mathcal{L}^1) \mathbin{\llcorner} \mathcal{F}(u)$, while comparison with the assumed `TendstoL0FlatLoc` limit $\gamma$ identifies $\gamma$ and $\gamma'$ on $\mathcal{F}(u) \setminus S$ for the finite union $S$ of the two partitions' interior points. Since finite sets are Lebesgue-null, the absolutely continuous density $\mathrm{d}\gamma / \mathrm{d}\mathcal{L}^1$ on $\mathcal{F}(u)$ and all four terms of the limiting energy formula (`main.tex:478–481`) are unaffected by finite-set modifications of $\gamma$.

Accordingly, we formalize both the unrelaxed functional `limitEnergyKInfty` ($E$) and the finite-set-relaxed admissibility condition and functional (`IsLimitAdmissibleKInftyRelaxed`, `limitEnergyKInftyRelaxed`, where $\gamma$ agrees with $D^s u + g\mathcal{L}^1$ on $\mathcal{F}(u) \setminus S$ for some finite $S \subset \mathbb{R}$):

1. **Global $\Gamma$-convergence on $L^0((a, b); \overline{\mathbb{R}}) \times \mathcal{M}(a, b)$**: `{approxEnergyKInfty}` $\Gamma$-converges under `TendstoL0FlatLoc` to `limitEnergyKInftyRelaxed` (`Papers.arxiv_2106_06470.limitEnergyKInftyRelaxed_le_liminf`, `Papers.arxiv_2106_06470.exists_recovery_seq_kInftyRelaxed`, and `Papers.arxiv_2106_06470.gammaConvergence_kInftyRelaxed`).
2. **Exact agreement on strictly admissible pairs**: whenever $(u, \gamma)$ satisfies the unrelaxed condition $\gamma \mathbin{\llcorner} \mathcal{F}(u) = (D^s u + g\mathcal{L}^1) \mathbin{\llcorner} \mathcal{F}(u)$ (`IsLimitAdmissibleKInfty`), `limitEnergyKInftyRelaxed` coincides with `limitEnergyKInfty` (`Papers.arxiv_2106_06470.limitEnergyKInftyRelaxed_eq_of_admissible`), and both Corollary 5.7 and Theorem 2.3 hold verbatim for $E(u, \gamma)$ (`Papers.arxiv_2106_06470.limitEnergyKInfty_le_liminf_of_admissible`, `Papers.arxiv_2106_06470.exists_recovery_seq_kInfty`, `Papers.arxiv_2106_06470.gammaConvergence_kInfty_of_admissible`).
3. **Downstream minimal energies (Corollary 2.8) unaffected**: minimizing over $\gamma \in \mathcal{M}(a, b)$ attains its infimum at the strictly admissible measure $\gamma^{\mathrm{opt}} = D^s u + g^*\mathcal{L}^1$, so $\inf_\gamma E_\infty^\sharp(u, \gamma) = \inf_\gamma E(u, \gamma) = \tilde{E}(u)$ (`Papers.arxiv_2106_06470.minLimitEnergyKInfty_eq_iInf_relaxed`), and Corollary 2.8 holds as stated (`Papers.arxiv_2106_06470.gammaConvergence_minApproxEnergyKInfty`).

## Source & Attribution

- **Title**: *Eigendamage: an Eigendeformation model for the variational approximation of cohesive fracture -- a one-dimensional case study*
- **Author(s)**: Veronika Auer-Volkmann, Lisa Beck, Bernd Schmidt
- **Copyright**: Copyright © 2022 Veronika Auer-Volkmann, Lisa Beck, Bernd Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.06470 (`arXiv:2106.06470`, formalized version `arXiv:2106.06470v2`); DOI: https://doi.org/10.1007/s10231-022-01196-9; Annali di Matematica Pura ed Applicata
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

On a bounded open interval $(a, b) \subset \mathbb{R}$ with fracture toughness parameter $c_0 > 0$, the paper studies two-field eigendamage functionals $E_\varepsilon(u, \gamma)$ coupling bulk quadratic elastic energy $\int_a^b |u' - g|^2\,\mathrm{d}x$ (where $\gamma = g\mathcal{L}^1$ is the inelastic eigendeformation measure) with a nonlocal cohesive fracture penalty $\varepsilon^{-1} \int_a^b f(\varepsilon \dashint_{B_\varepsilon(x) \cap (a, b)} |g|\,\mathrm{d}t)\,\mathrm{d}x$, where $f(t) = c_0 \min\{t, 1\}$.

The formalization covers Sections 2–7 of `arXiv:2106.06470v2` (`main.tex`), including:

1. **Bounded displacements ($K < \infty$, `‖u‖_{L^\infty(a,b)} ≤ K`)**:
   - Compactness of energy-bounded sequences in $L^1(a, b) \times \mathcal{M}(a, b)$ (Theorem 4.2, holding in strong $L^q(a, b)$ for $1 \le q < \infty$, weak-$*$ in $BV(a,b)$ and $\mathcal{M}(a, b)$, strong $W^{-1,q}(a, b)$ for $1 < q < \infty$, and flat norm).
   - Filter ($\varepsilon \to 0^+$ along $\mathcal{N}_{>0}(0)$) and sequential ($\varepsilon_n \to 0^+$) $\Gamma$-convergence of $\{E_\varepsilon\}$ to the cohesive fracture limit functional $E$ on $L^1(a, b) \times \mathcal{M}(a, b)$ equipped with the flat norm (Theorem 2.1) and on $L^1(a, b) \times W^{-1,q}(a, b)$ for $1 < q < \infty$ (`main.tex:464`).
   - Extensions noted in Section 2 and Section 6: constrained Lussardi–Vitali setting $\gamma = u'\mathcal{L}^1$ (`constrained_energies_eq`), preassigned boundary traces $u(a+) = u_a, u(b-) = u_b$ (`exists_sbv2_recovery_approx_boundary`), and general continuous stored energy functions $W$ with convexified effective density $W^{**}$ (`ConvexEnvelope`, `LpStepApprox`, `GeneralEnergyEnvelope`).
2. **Unrestricted displacements ($K = \infty$)**:
   - Compactness in $L^0((a, b); \overline{\mathbb{R}}) \times \mathcal{M}(a, b)$ up to piecewise-constant shifts diverging to $\pm\infty$ on a finite interval partition (Theorem 4.3, Remark 4.4, Remark 2.5).
   - Sequential $\Gamma$-liminf (Corollary 5.7), $\Gamma$-limsup recovery sequences (Corollary 6.5), and $\Gamma$-convergence (Theorem 2.3) under `TendstoL0FlatLoc`. Because `TendstoL0FlatLoc` (`main.tex:484`) tests flat convergence away from the interior points of some finite partition, finite-atomic perturbations of $\gamma$ inside the finiteness locus $\mathcal{F}(u)$ can arise in the limit; see [Formalization Notes](#formalization-notes) for the counterexample `tendsto_zero_dirac_counterexample` and the finite-set-relaxed functional `limitEnergyKInftyRelaxed` (which agrees with `limitEnergyKInfty` on every strictly admissible pair).
3. **Minimal energies with respect to $\gamma$**:
   - Compactness (Corollary 7.1) and $\Gamma$-convergence of $\tilde{E}_\varepsilon(u) = \inf_\gamma E_\varepsilon(u, \gamma)$ to $\tilde{E}(u) = \inf_g E(u, D^s u + g\mathcal{L}^1)$ in $L^1(a, b)$ for $K < \infty$ and in $L^0((a, b); \overline{\mathbb{R}})$ for $K = \infty$ (Corollary 2.8 and Section 7). Minimizing over $\gamma$ eliminates the finite-atomic discrepancy when $K = \infty$ (`minLimitEnergyKInfty_eq_iInf_relaxed`).

Note: the inline TikZ schematic in `main.tex:1251–1339` illustrates the piecewise recovery profiles $u_\varepsilon$ and $g_\varepsilon$ near jump points in the proof of Proposition 6.1; the corresponding analytical construction and estimates are formalized in `GammaLimsupSBV.lean`.

## Module Architecture

The root umbrella `Papers/arxiv_2106_06470.lean` re-exports 28 modules under `Papers/arxiv_2106_06470/`, supported by 5 general real-analysis / Sobolev / $BV$ modules in `PaperLib/`:

### Supporting `PaperLib/` Modules

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.BoundedVariation.OneDimDecomposition` | Right-continuous representatives, jump set, Cantor/AC/jump decomposition of 1D $BV$ functions on open intervals |
| `PaperLib.Analysis.BoundedVariation.ThreePartDecomposition` | Measure-theoretic three-part Lebesgue–atomic–diffuse decomposition of signed measures |
| `PaperLib.Analysis.BoundedVariation.BraidesLemmas` | Superadditive open-set supremum lemma for localized $\Gamma$-limits |
| `PaperLib.Analysis.Sobolev.IntervalFlatNorm` | Flat norm $W^{-1,\infty}_0(a, b)^*$ on signed Radon measures on $(a, b)$ |
| `PaperLib.Analysis.Sobolev.IntervalNegSobolev` | Negative Sobolev norm $W^{-1,q}(a, b)$ ($1 < q < \infty$) and compact embedding of bounded Radon measures |

### Paper Modules (`Papers/arxiv-2106.06470/`)

| Module | Contents |
|:--- |:--- |
| `ScalarEnergy.lean` | Truncated cohesive penalty $f$, effective energy density $\psi$, optimal strain split $g^{\mathrm{opt}}$ |
| `Spaces.lean` | Function/measure spaces on $(a, b)$, nonlocal averages, Lemma 3.1 |
| `Defs.lean` | Functionals $E_\varepsilon, E, \tilde{E}_\varepsilon, \tilde{E}$ for $K < \infty$, Remark 2.2, Remark 4.5, Remark 5.1 |
| `SpacesKInfty.lean` | $L^0((a, b); \overline{\mathbb{R}})$, interval partitions $\mathcal{P}$, piecewise-$BV^\infty$ space $BV^\infty_{\mathcal{P}}(a, b)$ |
| `DefsKInfty.lean` | $K = \infty$ functionals `approxEnergyKInfty`, `limitEnergyKInfty`, `limitEnergyKInftyRelaxed`, Remark 2.4, `tendsto_zero_dirac_counterexample` |
| `GridSelection.lean` | Grid-shift selection principle (Lemma 4.1) |
| `Compactness.lean` | Compactness for $K < \infty$ (Theorem 4.2) and minimal-energy compactness (Corollary 7.1) |
| `LocalityKInfty.lean` | Partition refinement/coarsening and subinterval restriction for $BV^\infty_{\mathcal{P}}(a, b)$ (Remark 2.5) |
| `CompactnessKInfty.lean` | Unrestricted compactness (Theorem 4.3) and partition energy lower bound (Remark 4.4) |
| `GammaLiminfStep.lean` | Jump-term $\Gamma$-liminf lower bound (Proposition 5.2) |
| `GammaLiminfTrunc.lean` | Truncation/interpolation approximation lemma (Lemma 5.3) |
| `GammaLiminfCutoff.lean` | Boundary-layer cutoff gluing lemma (Lemma 5.4) |
| `GammaLiminfVolGrid.lean` | Discrete grid lower bounds for volume and Cantor terms |
| `GammaLiminfVol.lean` | Volume and Cantor $\Gamma$-liminf lower bound (Proposition 5.5) |
| `GammaLiminf.lean` | Localized and global $BV$ $\Gamma$-liminf theorem (Theorem 5.6) |
| `GammaLimsupSBV.lean` | $SBV^2$ finite-jump recovery construction (Proposition 6.1) |
| `GammaLimsupApprox.lean` | $BV \to SBV^2$ Cantor-and-tail approximation with optional boundary clamping |
| `GammaLimsup.lean` | General $BV$ $\Gamma$-limsup theorem (Theorem 6.3) and boundary-value extension (Remark 2.6 & Remark 6.4) |
| `GammaConvergence.lean` | Main $K < \infty$ $\Gamma$-convergence theorem in $L^1 \times \mathcal{M}_{\mathrm{flat}}$ (Theorem 2.1) and in $L^1 \times W^{-1,q}$ (`main.tex:464`) |
| `ConvexEnvelope.lean` | Lower convex envelope $W^{**}$ for general continuous stored energy densities $W$ |
| `LpStepApprox.lean` | Micro-oscillation step-function approximation realizing convex-combination energy densities |
| `GeneralEnergyEnvelope.lean` | Recovery upper bound for general stored energies (Remark 2.7 & Remark 6.2) |
| `UnrestrictedEnergySplit.lean` | Partition energy decomposition and finite-atomic cleaning for $K = \infty$ |
| `UnrestrictedRecoveryWindows.lean` | Diverging boundary-transition windows across partition points for $K = \infty$ |
| `UnrestrictedRecoveryGlue.lean` | Global $W^{1,1}$ gluing of subinterval recovery sequences across diverging windows |
| `UnrestrictedLimsup.lean` | Unrestricted $\Gamma$-limsup and recovery sequences (Corollary 6.5) |
| `UnrestrictedGamma.lean` | Unrestricted $\Gamma$-liminf (Corollary 5.7) and main $K = \infty$ $\Gamma$-convergence theorem (Theorem 2.3) |
| `MinimalEnergies.lean` | $\Gamma$-convergence of minimal energies $\tilde{E}_\varepsilon \to \tilde{E}$ for $K < \infty$ and $K = \infty$ (Corollary 2.8 & Section 7) |

## Source-to-Lean Correspondence (`arXiv:2106.06470v2`)

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2106_06470` | Module |
|:--- |:--- |:--- |
| Theorem 2.1 (L450–462) | `tendstoGammaFilter_nhdsGT_approxEnergyProd`, `tendstoGamma_approxEnergyProd`, `limitEnergy_le_liminf_approxEnergy`, `exists_recovery_seq_approxEnergy`, `gammaConvergence_finiteK` | `GammaConvergence.lean` |
| $L^1 \times W^{-1,q}$ consequence (L464) | `tendstoGammaFilter_nhdsGT_approxEnergyNegSobolev`, `tendstoGamma_approxEnergyNegSobolev` | `GammaConvergence.lean` |
| Remark 2.2 (L466–468) | `constrained_energies_eq` | `Defs.lean` |
| Theorem 2.3 (L485–487) | `gammaConvergence_kInftyRelaxed`, `gammaConvergence_kInfty_of_admissible`, `seqGammaLiminfKInfty_eq_limitEnergyKInftyRelaxed`, `seqGammaLimsupKInfty_eq_limitEnergyKInftyRelaxed` | `UnrestrictedGamma.lean` |
| Remark 2.4 (L491–493) | `memBV_of_limitEnergyKInfty_lt_top_of_memL1` | `DefsKInfty.lean` |
| Remark 2.5 (L495–497) | `BVInftyRep.coarsen`, `exists_subseq_compactness_kInfty_full` | `LocalityKInfty.lean`, `CompactnessKInfty.lean` |
| Remark 2.6 (L499–505, Dirichlet boundary values) | `exists_sbv2_recovery_approx_boundary` | `GammaLimsup.lean` |
| Remark 2.7 (L507–509, general stored energies $W$) | `exists_w1p0_relaxation`, `exists_w1p0_relaxation_rescaled` | `LpStepApprox.lean`, `GeneralEnergyEnvelope.lean` |
| Corollary 2.8 (L523–525) & Section 7 (L1554–1599) | `tendstoGammaFilter_nhdsGT_minApproxEnergy`, `tendstoGamma_minApproxEnergy`, `gammaConvergence_minApproxEnergyKInfty`, `minLimitEnergyKInfty_eq_iInf_relaxed` | `MinimalEnergies.lean` |
| Lemma 3.1 (L610–618) | `measure_convergence_relations` | `Spaces.lean` |
| Lemma 4.1 (L623–632) | `exists_grid_selection_le_nonlocal` | `GridSelection.lean` |
| Theorem 4.2 (L664–670) | `exists_subseq_compactness` | `Compactness.lean` |
| Theorem 4.3 (L708–716) | `exists_subseq_compactness_kInfty` | `CompactnessKInfty.lean` |
| Remark 4.4 (L736–745) | `exists_subseq_compactness_kInfty_full` | `CompactnessKInfty.lean` |
| Remark 4.5 (L748–750) | `isLimitAdmissible_iff_bvDeriv_sub_density` | `Defs.lean` |
| Remark 5.1 (L789–800) | `seqGammaLiminfOn_mono`, `seqGammaLiminfOn_superadditive`, `measure_le_seqGammaLiminfOn_of_Ioo` | `Defs.lean` |
| Proposition 5.2 (L808–813) | `jump_le_seqGammaLiminfOn`, `jump_le_seqGammaLiminfOnENNReal` | `GammaLiminfStep.lean` |
| Lemma 5.3 (L857–863) | `exists_truncated_recovery_limsup_maxJump` | `GammaLiminfTrunc.lean` |
| Lemma 5.4 (L954–969) | `cutoff_memBV_and_admissible`, `seqGammaLiminf_cutoff_le` | `GammaLiminfCutoff.lean` |
| Proposition 5.5 (L996–1001) | `volCantor_le_seqGammaLiminfOn`, `volCantor_le_seqGammaLiminfOnENNReal` | `GammaLiminfVol.lean` |
| Theorem 5.6 (L1158–1163) | `limitEnergyOn_le_seqGammaLiminfOn`, `limitEnergy_le_seqGammaLiminf_of_admissible`, `limitEnergy_le_seqGammaLiminf`, `hasGammaLiminf_nhdsGT_approxEnergyProd` | `GammaLiminf.lean` |
| Corollary 5.7 (L1199–1204) | `limitEnergyKInftyRelaxed_le_liminf`, `limitEnergyKInfty_le_liminf_of_admissible`, `limitEnergyKInftyRelaxed_le_seqGammaLiminfKInfty` | `UnrestrictedGamma.lean` |
| Proposition 6.1 (L1221–1226) | `seqGammaLimsup_le_limitEnergy_of_memSBV2`, `exists_nhdsGT_recovery_of_memSBV2` | `GammaLimsupSBV.lean` |
| Remark 6.2 (L1383–1390, $W \to W^{**}$ relaxation) | `exists_w1p0_relaxation`, `exists_w1p0_relaxation_rescaled` | `LpStepApprox.lean`, `GeneralEnergyEnvelope.lean` |
| Theorem 6.3 (L1395–1400) | `seqGammaLimsup_le_limitEnergy`, `hasGammaLimsup_nhdsGT_approxEnergyProd` | `GammaLimsup.lean` |
| Remark 6.4 (L1491–1511, boundary-value $SBV^2$ recovery) | `exists_sbv2_recovery_approx_boundary` | `GammaLimsup.lean` |
| Corollary 6.5 (L1515–1521) | `exists_recovery_seq_kInfty`, `exists_recovery_seq_kInftyRelaxed`, `seqGammaLimsupKInfty_le_limitEnergyKInfty`, `seqGammaLimsupKInfty_le_limitEnergyKInftyRelaxed` | `UnrestrictedLimsup.lean` |
| Corollary 7.1 (L1563–1569) | `exists_subseq_compactness_minApproxEnergy`, `exists_subseq_compactness_minApproxEnergyKInfty` | `Compactness.lean` |

## Statement Notes

See [Formalization Notes](#formalization-notes) for a discussion of finite-atomic perturbations inside $\mathcal{F}(u)$ under the partition-localized flat convergence mode `TendstoL0FlatLoc` (`main.tex:484`) in Theorem 2.3 and Corollary 5.7 (`main.tex:1199–1204`), together with the counterexample `Papers.arxiv_2106_06470.tendsto_zero_dirac_counterexample`, the exact $\Gamma$-limit `Papers.arxiv_2106_06470.limitEnergyKInftyRelaxed`, and the proof that Corollary 2.8 holds unchanged (`Papers.arxiv_2106_06470.minLimitEnergyKInfty_eq_iInf_relaxed`).
