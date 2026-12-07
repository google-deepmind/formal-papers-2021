# Formalization of `arXiv:2103.16661`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Heinrich Freistühler, *"Non-Existence and Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model"*, compiled from `TWRFD_v270321.tex` (dated March 27, 2021; `arXiv:2103.16661v1`, published in *Physical Review D* **103**, 124045 (2021)).

## Source & Attribution

- **Title**: *Non-Existence and Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model*
- **Author(s)**: Heinrich Freistuhler
- **Copyright**: Copyright © 2021 Heinrich Freistuhler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16661v1 (`arXiv:2103.16661v1`); DOI: https://doi.org/10.1103/PhysRevD.103.124045; Phys. Rev. D 103, 124045 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying documentation (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, lemmas, theorems, counterexamples, and repaired statements are formalized in namespace `Papers.arxiv_2103_16661` with zero `sorry`s and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The source preprint contains two statement discrepancies—reversed inequality directions in the causality conditions `(1.7)` and `(1.12)` (`ν ≤ ν_*` / `ν < ν_*` instead of `ν ≥ ν_*` / `ν > ν_*`), and an unsquared constant `2 / √3` instead of `4 / 3` in Lemma 1—alongside four minor typographical slips (`L102`, `L333`, `L359`, `L408`). For each literal misprinted claim, this formalization proves explicit counterexamples under standard Lean axioms together with sharp repaired theorems covering all results in the paper. See [Formalization Notes](#formalization-notes) for exact line-by-line references and witnesses.

Informal commentary in Remark 1 (explicitly unproved possibility that every shock admits a profile under sharp causality), Remark 2 (conjecture for generalizations to other fluids), and the illustrative phase-portrait plots in Figure 1 (for `(η, μ, ν) = (1, 7, 20)` at `q̃ = 31/40` and `q̃ = 34/40`) are non-theorem remarks and visualizations.

## Module Inventory

| Module | Contents | Source correspondence |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2103_16661/Defs.lean) | 3+1D & 1+1D state cones, BDN tensors `B4`/`B2`, stress fluxes, causality predicates, shocks, profiles, homothety invariance | §1 (`(1.1)`–`(1.14)`), §2, §3 |
| [CausalityAppendix.lean](Papers/arxiv_2103_16661/CausalityAppendix.lean) | Rest-frame dispersion relation (Appendix A), repaired Appendix A causality equivalences, literal `(1.7)` disproof, `det B2` & `trace B2` `(3.8)`–`(3.10)` | §3 (`L588–664`), Appendix A (`L682–736`) |
| [RankineHugoniot.lean](Papers/arxiv_2103_16661/RankineHugoniot.lean) | Orthochronous Lorentz invariance, 1+1D Rankine–Hugoniot curves, repaired Lemma 1, literal Lemma 1 disproof, limits, Jacobian eigenvalues, reflection symmetry | §2 (`L244–411`) |
| [SmallAmplitudeCoord.lean](Papers/arxiv_2103_16661/SmallAmplitudeCoord.lean) | Spectral decomposition at `ψ_*`, rectified coordinates `coordEquiv`, `C¹` regularity, semigroup bounds, localized center manifold | §3 (`L501–585`) |
| [SmallAmplitude.lean](Papers/arxiv_2103_16661/SmallAmplitude.lean) | 1D heteroclinic gluing, center-manifold lift, and Theorem 1(i) for 1+1D and 3+1D weak Lax shocks | §1 (`L175–178`), §3 (`L501–585`) |
| [LargeShockNonExistence.lean](Papers/arxiv_2103_16661/LargeShockNonExistence.lean) | Generic Hurwitz heteroclinic obstruction, repaired Lemma 2(i), Lemma 2(ii), literal Lemma 2(i) disproof, 1+1D & 3+1D repaired Theorem 1(ii) | §1 (`L179–185`), §3 (`L587–673`) |
| [LiteralRefutationODE.lean](Papers/arxiv_2103_16661/LiteralRefutationODE.lean) | Desingularized `(v, w)` ODE, time-reparametrization lift, and wedge barriers at `(η, μ, ν) = (3/4, 1, 1/100)` | §1 (`(1.12)`), §3 |
| [LiteralNonExistenceRefutation.lean](Papers/arxiv_2103_16661/LiteralNonExistenceRefutation.lean) | Backward saddle separatrix, forward trap/Lyapunov convergence, and disproof of literal Theorem 1(ii) for all shocks at `(3/4, 1, 1/100)` | §1 (`(1.12)` `L179–185`) |

## Main Formalized Declarations

- **Theorem 1(i) — Small-amplitude existence** (`SmallAmplitude.lean`):
  - `Papers.arxiv_2103_16661.theorem1_part_i_rightMoving2`: existence along the `psiMinus`/`psiPlus` branch near `q̃ = 3/4`.
  - `Papers.arxiv_2103_16661.theorem1_part_i_2`: 1+1D existence for all small-amplitude standing Lax shocks (right- and left-moving).
  - `Papers.arxiv_2103_16661.theorem1_part_i_4`: 3+1D existence for all `η, μ, ν > 0` and all Lax shocks with sufficiently small invariant velocity jump `shockVelocityJumpSq ψ_- ψ_+ < δ`.
- **Theorem 1(ii) & Lemma 2 — Large-shock non-existence (repaired) & sharp causality saddle** (`LargeShockNonExistence.lean`):
  - `Papers.arxiv_2103_16661.lemma2_i_repaired` and `lemma2_i_of_isCausal_not_isSharplyCausal`: under repaired strict causality `IsStrictlyCausal η μ ν`, `psiMinus q̃` is locally asymptotically stable for `q̃` near `1`.
  - `Papers.arxiv_2103_16661.lemma2_ii`: under sharp causality `IsSharplyCausal η μ ν` (`ν = ν_*(η, μ)`), `psiMinus q̃` is a hyperbolic saddle for all `q̃ ∈ (3/4, 1)`.
  - `Papers.arxiv_2103_16661.theorem1_part_ii_2_repaired`, `theorem1_part_ii_2_lax_repaired`, `theorem1_part_ii_2_standing_repaired`, `theorem1_part_ii_4_repaired`: 1+1D and 3+1D non-existence of dissipation profiles for sufficiently strong shocks under `IsStrictlyCausal`.
- **Lemma 1 & Appendix A** (`RankineHugoniot.lean`, `CausalityAppendix.lean`):
  - `Papers.arxiv_2103_16661.lemma1_repaired_classification` and `stressFlux2_exists_two_iff_repaired`: exact classification of two-state preimages and Lax 1-shocks for `(q¹)² < (q⁰)² < (4/3)(q¹)²`.
  - `Papers.arxiv_2103_16661.appendixA_causal_iff_repaired`, `appendixA_strictlyCausal_iff_repaired`, `appendixA_luminal_iff_sharplyCausal`: rest-frame subluminal and luminal mode equivalences.
- **Disproofs of Literal Misprinted Claims** (see [Formalization Notes](#formalization-notes)):
  - `Papers.arxiv_2103_16661.appendixA_literal_disproof` and `appendixA_literal_disproof_det` (refuting literal `(1.7)` at `(1, 2, 1)`).
  - `Papers.arxiv_2103_16661.lemma1_literal_disproof` (refuting literal `(2/√3)` bound at `q = (√5/2, 1)`).
  - `Papers.arxiv_2103_16661.lemma2_i_literal_disproof` (refuting literal Lemma 2(i) at `(3/4, 1, 1/100)`).
  - `Papers.arxiv_2103_16661.theorem1_part_ii_literal_disproof` (with `exists_dissipationProfile2_standing_literalCounterexample` and `exists_dissipationProfile4_literalCounterexample`, proving every Lax shock admits a profile at `(3/4, 1, 1/100)` where literal `(1.12)` holds).

## Shared Upstream Foundations

- `TauCeti`: `TauCeti.futureCone`, `TauCeti.minkowskiNormSq`, `TauCeti.hyperboloidNormalize`, `TauCeti.hyperboloid` (`TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent`).
- `PaperLib`:
  - `PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace` (`PseudoEuclidean.minkowski13Sign`, `PseudoEuclidean.minkowskiInner`)
  - `PaperLib.Dynamics.CenterManifoldReduction.{Localization,Smoothness,LyapunovPerron,SpectralSplitting}`
  - `PaperLib.Analysis.ODE.{PlanarEquilibrium,LocalStability,CompactExit,PlanarSaddleManifold,RouthHurwitz,Observability,LyapunovComparison}`

## Verification

Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2103_16661
lake exe axioms --module Papers.arxiv_2103_16661
```

## Formalization Notes

Statement discrepancies and typographical slips observed in Heinrich Freistühler, *"Non-Existence and Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model"*, compiled from `TWRFD_v270321.tex` (March 27, 2021; `arXiv:2103.16661v1`, *Phys. Rev. D* **103**, 124045 (2021), `DOI: 10.1103/PhysRevD.103.124045`).

All disproofs and repaired theorems below are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Reversed Causality Inequalities (`(1.7)` and `(1.12)`)

- **Locations**:
  - `TWRFD_v270321.tex:141–143` (equation `(1.7)`): writes
    $$\mu \ge \frac{4}{3}\eta \quad \text{and} \quad \nu \le \left(\frac{1}{3\eta} - \frac{1}{9\mu}\right)^{-1}.$$
  - `TWRFD_v270321.tex:180–182` (equation `(1.12)`): writes
    $$\mu \ge \frac{4}{3}\eta \quad \text{and} \quad \nu < \left(\frac{1}{3\eta} - \frac{1}{9\mu}\right)^{-1}.$$
  - `TWRFD_v270321.tex:731–735` (Appendix A conclusion) repeats the reversed inequality `\le` relative to the polynomial evaluation `\pi(1) = 4\mu\nu - (9\mu + \nu)\tilde\eta` on line 729.
- **Discrepancy**: In Appendix A (`TWRFD_v270321.tex:716–730`), with $\tilde\eta = \frac{4}{3}\eta > 0$, $\mu \ge \tilde\eta$, and $\nu > 0$, the dispersion polynomial $\pi(s) = 9\mu\nu s^2 - 3\mu(3\tilde\eta + 2\nu) s - \nu(\tilde\eta - \mu)$ has positive leading coefficient $9\mu\nu > 0$, satisfies $\pi(0) = -\nu(\tilde\eta - \mu) \ge 0$ and $\pi(s) < 0$ between its two real roots $0 \le s_- < s_+$, and evaluates at $s = 1$ to
  $$\pi(1) = 4\mu\nu - (9\mu + \nu)\tilde\eta = \frac{4}{3}(3\mu - \eta)\bigl(\nu - \nu_*(\eta,\mu)\bigr).$$
  Because $3\mu - \eta \ge 3\eta > 0$, all characteristic speeds satisfy $0 \le \sigma^2 \le 1$ if and only if $\nu \ge \nu_*(\eta, \mu)$, and $\sigma^2 < 1$ if and only if $\nu > \nu_*(\eta, \mu)$. Moreover, the quartic coefficient of $\det B(\psi)$ in $v^4$ (`detB4Coeff_eq_nuStar` in `CausalityAppendix.lean`) is $c_4(\tilde\eta,\mu,\nu) = \frac{4}{3}(3\mu - \eta)(\nu - \nu_*(\eta,\mu))$, so $\det B(\psi_-) > 0$ for large $v$ (producing an attractor and obstructing shock profiles) requires $\nu > \nu_*(\eta,\mu)$, whereas for $\nu < \nu_*(\eta,\mu)$ one has $\det B(\psi) < 0$ whenever $v^2 > 1/8$ and $\psi_-$ remains a hyperbolic saddle. (Notice that the paper's own numerical illustration in Figure 1 uses $(\eta, \mu, \nu) = (1, 7, 20)$, which satisfies $\nu = 20 > \nu_*(1, 7) = 63/20 = 3.15$.)
- **Literal disproofs**:
  - **Appendix A / `(1.7)`**: `Papers.arxiv_2103_16661.appendixA_literal_disproof` and `Papers.arxiv_2103_16661.appendixA_literal_disproof_det` (`CausalityAppendix.lean`) exhibit `(η, μ, ν) = (1, 2, 1)`, where `0 < η, μ, ν` and `IsLiteralCausal 1 2 1` (`ν = 1 ≤ 18/5 = ν_*(1, 2)`) hold, yet `dispersionPoly 1 2 1` has a root `s = 1 + √78 / 9 > 1` (`σ² > 1`).
  - **Lemma 2(i)**: `Papers.arxiv_2103_16661.lemma2_i_literal_disproof` (`LargeShockNonExistence.lean`) exhibits `(η, μ, ν) = (3/4, 1, 1/100)`, where `0 < η, μ, ν`, `IsLiteralCausal (3/4) 1 (1/100)` (`1/100 ≤ 3 = ν_*(3/4, 1)`), and `¬ IsSharplyCausal (3/4) 1 (1/100)` hold, yet `det B2(ψ_-(q̃)) < 0` and `ψ_-(q̃)` is neither Lyapunov stable nor locally asymptotically stable for all `q̃ ∈ (3/4, 1)`.
  - **Theorem 1(ii)**: `Papers.arxiv_2103_16661.theorem1_part_ii_literal_disproof` (supported by `exists_dissipationProfile2_standing_literalCounterexample` and `exists_dissipationProfile4_literalCounterexample` in `LiteralNonExistenceRefutation.lean`) exhibits `(η, μ, ν) = (3/4, 1, 1/100)`, where `0 < η, μ, ν` and `IsLiteralStrictlyCausal (3/4) 1 (1/100)` hold, yet **every** standing 1+1D Lax shock and **every** 3+1D Lax shock admits a global `C¹` dissipation profile.
- **Sharp repair**: Replacing `≤` / `<` by `≥` / `>` (`IsCausal`, `IsStrictlyCausal`) restores Appendix A (`appendixA_causal_iff_repaired`, `appendixA_strictlyCausal_iff_repaired`), Lemma 2(i) (`lemma2_i_repaired`, `lemma2_i_of_isCausal_not_isSharplyCausal`), and Theorem 1(ii) (`theorem1_part_ii_2_repaired`, `theorem1_part_ii_2_lax_repaired`, `theorem1_part_ii_2_standing_repaired`, `theorem1_part_ii_4_repaired`).

### 2. Unsquared Constant in Lemma 1 (`TWRFD_v270321.tex:286`)

- **Location**: `TWRFD_v270321.tex:283–287` (Lemma 1).
- **Discrepancy**: The lemma states that `T^{α1}(ψ) = q^α` has more than one solution on `Ψ` if and only if
  $$q^1 > 0 \quad \text{and} \quad (q^1)^2 < (q^0)^2 < \frac{2}{\sqrt{3}}(q^1)^2.$$
  In the proof (`L342–345`), two distinct solutions exist if and only if $3/4 < \tilde q = (q^1/q^0)^2 < 1$, which is equivalent to $(q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2$; the printed factor $\frac{2}{\sqrt{3}}$ omits the square from $|q^0| < \frac{2}{\sqrt{3}} q^1$ (indeed, line 362 notes $\sqrt{3}/2 < q^1$ / $q^0 < 2/\sqrt{3}$ without squares).
- **Literal disproof**: `Papers.arxiv_2103_16661.lemma1_literal_disproof` (`RankineHugoniot.lean`) proves that for `q = (√5 / 2, 1)` (where `q̃ = 4/5 ∈ (3/4, 1)`), `ψ_-(4/5)` and `ψ_+(4/5)` are two distinct solutions in `TauCeti.futureCone ℝ` with `stressFlux2 ψ_± = q`, whereas `(q⁰)² = 5/4 < 2 / √3 ≈ 1.1547` is false (`(5/4)² = 25/16 > 4/3`).
- **Sharp repair**: `Papers.arxiv_2103_16661.lemma1_repaired_classification` and `Papers.arxiv_2103_16661.stressFlux2_exists_two_iff_repaired` (`RankineHugoniot.lean`) prove the equivalence with `(q¹)² < (q⁰)² < (4/3)(q¹)²`.

### 3. Minor Typographical Slips in Intermediate Formulas

1. **Projection tensor index (`TWRFD_v270321.tex:102`)**: Prints `\Pi^{\alpha\gamma} = u^\alpha u^\beta + g^{\alpha\beta}` instead of `g^{\alpha\gamma} + u^\alpha u^\gamma` (stated correctly at `L253`; formalized as `projPi4` in `Defs.lean`).
2. **Rankine–Hugoniot polynomial step (`TWRFD_v270321.tex:333`)**: Prints `16 \tilde q^2 v^2 (1 + v^2)` with an extra square on `\tilde q` before expanding linearly in `\tilde q` on `L334`.
3. **Homothety scaling exponent (`TWRFD_v270321.tex:359`)**: Prints `(\psi, q) \mapsto (a\psi, a^{-2} q)` for $a > 0$; because $T^{\alpha\beta}(\psi)$ is homogeneous of degree $-4$ in $\psi$, invariance of $T^{\alpha 1}(\psi) = q^\alpha$ acts by $(\psi, q) \mapsto (a\psi, a^{-4} q)$ (formalized in `stressFlux2_smul`, `F2_smul`, `isDissipationProfile2_smul`, `isDissipationProfile4_smul`).
4. **Unsquared velocity in Jacobian sign (`TWRFD_v270321.tex:408`)**: Writes that $\det A = 2v^2 - 1$ is negative for $v < 1/2$ rather than $v^2 < 1/2$ (and in the text context $v > 0$, $v < 1/\sqrt{2}$); formalized via `v^2 < 1/2` in `A2_det`, `A2_psiPlus_det_neg`, and `IsRightMovingLaxShock2`.
