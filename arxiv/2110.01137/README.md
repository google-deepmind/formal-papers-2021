# From Cold Resistor to Secure Key Exchanger (`arXiv:2110.01137`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, steady-state security proof, and transient
vulnerability analysis in Jiaao Song and Laszlo B. Kish, *From cold resistor to secure key
exchanger* (`arXiv:2110.01137`). All theorems are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *From cold resistor to secure key exchanger*
- **Author(s)**: Jiaao Song, Laszlo B. Kish
- **Copyright**: Copyright © 2021 Jiaao Song, Laszlo B. Kish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01137 (`arXiv:2110.01137v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All declarations live in `namespace Papers.arxiv_2110_01137` and are exported through
`Papers/arxiv_2110_01137.lean`:

| Module | Paper sections & equations | Main contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2110_01137/ColdResistor.lean` | §1.1 Eqs. (1)–(5); §2.3 Eqs. (20)–(21) | Johnson–Nyquist effective noise temperature, negative-feedback loop gain `A_L = \|A₁ A₂\| = -A₁ A₂`, circuit derivations of `R_eff = R₀ / (1 + A_L) < R₀` and `T_eff = T / (1 + A_L) < T`, thermal vs. external noise PSD scaling, background-noise suppression |
| `Papers/arxiv_2110_01137/KLJN.lean` | §1.3 Eqs. (6)–(7), Fig. 5 | Binary choices `Choice` and bit situations `Situation`, parallel resistance `R_p`, Kirchhoff probability-space derivation of `⟨U_w²⟩ = 4 k T_eff R_p Δf_B`, strict separation `LL < LH = HL < HH`, partner decoding, 1-bit entropy, and zero mutual information |
| `Papers/arxiv_2110_01137/SteadyState.lean` | §2.1 Eqs. (8)–(19); §2.2 Fig. 9; §2.4; §3.1 | Equivalence of coupled steady-state Eqs. (9)–(10) and explicit solution Eqs. (11)–(12), resonance non-existence at `A₁ A₂ = 1`, general `L²` moments Eqs. (13)–(15), independence Eq. (16) and simplified moments Eqs. (17)–(19), covariance coincidence, sign separation `LL < LH = 0 = HL < HH`, partner decoding, Pao–Lo correspondence |
| `Papers/arxiv_2110_01137/GaussianSecurity.lean` | §2.1–2.2; §3.1–3.2 Fig. 12 | Full bivariate Gaussian pushforward law `wireDistribution` on `EuclideanSpace ℝ (Fin 2)`, exact measure equality `LH = HL`, zero eavesdropper event advantage, `N`-sample empirical cross-correlation equality and sign symmetry about zero, concrete Gaussian probability-space non-vacuity witnesses |
| `Papers/arxiv_2110_01137/Protocol.lean` | §1.2.1; §2.2 | Uniform independent BEP model, `1 / 2` secure bit rate and `1 / 2` discard rate, explicit Alice/Bob decoders, `mutualInfo = 0`, `conditionalEntropy = 1`, `dist = 0`, and `Cslib.Crypto.KeyExchange` instantiation proving `Correct`, `realView = idealView`, zero advantage against all unbounded adversaries, and `EavSecureBits` |
| `Papers/arxiv_2110_01137/Transients.lean` | §2.2 (instability); §3.3 Figs. 13–14 | Combinatorics of all `12` switching transitions (`2` insecure-to-insecure, `10` security-relevant forming `5` swap-conjugate pairs halving Eve's database), general symmetric coupled ODE wire-swap theorem, first-order linear RC-amplifier ODE uniqueness (determinism), exponential stability of `LH`/`HL`, blowup of `LL`/`HH` for `A_H > 1`, noise-independent chirality recovery `eveTransientBit_recovers_keyBit`, `mutualInfo = 1`, `conditionalEntropy = 0`, `dist = 1`, and a strict-PPT `Cslib.Crypto.KeyExchange` break (`¬ EavSecureBits`) |

## Upstream Libraries Reused

- **Mathlib**: `MeasureTheory.MemLp`, Bochner integration, `ProbabilityTheory.IndepFun`, `ProbabilityTheory.covariance`, `ProbabilityTheory.variance`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.IsGaussian.ext`, `HasDerivAt`, `Real.exp`/`Real.sin`/`Real.cos` calculus.
- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.instMetricSpace` (statistical distance), `Cslib.Crypto.Negligible`.
- **CslibFrontier**: `Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.conditionalEntropy`, `Cslib.Probability.PMF.mutualInfo`, `Cslib.BitString.uniformList`, `Cslib.Crypto.Game`, `Cslib.Crypto.KeyExchange` (`Correct`, `realView`, `idealView`, `realGame`, `idealGame`, `EavSecureBits`), `Turing.MultiTapeTM.ComputableInPolyTime.beq`, `Cslib.Probability.IsPPTOn`.

## Formalization Notes

- **Standing physical conventions**: Equation (16) (`⟨U_{t1} U_{t2}⟩ = 0` from independence) uses the standard Johnson thermal-noise zero-mean convention (`∫ U_{t1} = 0` or `∫ U_{t2} = 0`), stated explicitly as a hypothesis in `crossCorr_noise_eq_zero` and its corollaries. Equations (11)–(12) and the `LL`/`HH` sign inequalities in Section 2.2 require the steady-state non-resonance condition `1 - A₁ A₂ ≠ 0` (i.e., `A_H ≠ 1` for `LL` and `HH`, matching Section 2.2's remark on positive-feedback instability, whereas `1 - A₁ A₂ = 1 + A_H² > 1` holds unconditionally for `LH` and `HL`).
- **Mathematical modeling of prose sections**: In addition to formalizing Equations (1)–(21) directly, the formalization provides mathematically rigorous counterparts for the paper's prose security and vulnerability arguments:
  1. `GaussianSecurity.lean` strengthens the zero-cross-correlation steady-state argument of Section 2.2 to full joint probability-measure equality of `(U_A, U_B)` under isotropic Gaussian thermal noise (matching the Gaussian sources of Section 3.1) and explains the zero-centered empirical scattering of Figure 12.
  2. `Transients.lean` formalizes the general wire-swap symmetry for arbitrary symmetric coupled ODEs, instantiates a concrete first-order coupled RC-amplifier ODE whose equilibria coincide with Equations (9)–(10) to prove determinism from initial voltages, stability of `LH`/`HL`, instability of `LL`/`HH` for `A_H > 1`, and noise-independent chirality recovery, and links the ODE readout directly to `Cslib.Crypto.KeyExchange` to prove `¬ EavSecureBits`.
  3. The LTspice XVII numerical circuit simulations with ADA4627 operational amplifiers and ADG1219 switches (Section 3.1–3.2, Figures 11–14) are empirical circuit simulations and are not re-simulated in Lean.
