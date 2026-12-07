# Quantum Computers Can Find Quadratic Nonresidues in Deterministic Polynomial Time

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Thomas G. Draper, *Quantum Computers Can Find Quadratic
Nonresidues in Deterministic Polynomial Time* (`arXiv:2106.03991`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Computers Can Find Quadratic Nonresidues in Deterministic Polynomial Time*
- **Author(s)**: Thomas G. Draper
- **Copyright**: Copyright © 2021 Thomas G. Draper (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03991 (`arXiv:2106.03991v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Module Overview

All declarations live in `namespace Papers.arxiv_2106_03991` and are exported via
`Papers/arxiv_2106_03991.lean`, reusing canonical upstream carriers from `Mathlib`
(`legendreSym`, `jacobiSym`, `ZMod`, `IsAlgebraic`) and `CslibFrontier` (`Cslib.Quantum.Qubits`,
`Cslib.Quantum.Gate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.controlled`,
`Cslib.Quantum.hadamardCodes`, `Cslib.Quantum.GateCode.reflectZeroCodes`,
`Cslib.Quantum.Reversible.codes`, `Cslib.Quantum.grover`, `Cslib.Quantum.diffusion`,
`Cslib.Complexity.CircuitValue.exists_uniformCircuits`, and
`Turing.MultiTapeTM.ComputableInPolyTime.binary_jacobiSym`).

- **`Papers/arxiv_2106_03991/QuadraticResidues.lean`** (Section 2, `main.tex:122-175`):
  - Definition 1 (`IsQuadraticResidue`, `IsQuadraticNonresidue`) and Definition 2 (3-case
    characterization of Mathlib's `legendreSym`).
  - Equations `\eqref{pos}`, `\eqref{neg}`, `\eqref{qnr1}`, `\eqref{qnr2}`
    (`card_quadraticResidues_zmod`, `card_quadraticNonresidues_zmod`,
    `legendreSym_neg_one_eq_pow`, `legendreSym_two_eq_pow`) and reduction to `p ≡ 1 [MOD 8]`
    (`neg_one_or_two_isQuadraticNonresidue`).
  - Lemma 1 (`card_evenQnrFinset_eq_card_oddQnrFinset`, `card_evenQnrFinset`,
    `card_oddQnrFinset`): for any prime `p ≡ 1 [MOD 4]`, exactly `(p - 1) / 4` of the quadratic
    nonresidues in `{1, …, p - 1}` are even and `(p - 1) / 4` are odd.
- **`Papers/arxiv_2106_03991/GroverInversion.lean`** (Section 3, `main.tex:177-249`):
  - General action of `H^{⊗ n}` (`eval_hadamardCodes_ket_general`, `hadamardTransform_apply`),
    Steps 1–5 of complex inversion about the mean (`invertAboutMean_apply`: `α_x ↦ 2 ᾱ - α_x`),
    explicit `Cslib.Quantum.Circuit` realization (`groverDiffusionCodes`, `groverInversionCircuit`,
    `eval_groverInversionCircuit_padZeros`), and the 4-state Grover example
    (`grover_four_states_mean`, `grover_four_states_final`, `grover_four_states_measure_two`).
- **`Papers/arxiv_2106_03991/AmplitudeAnalysis.lean`** (Section 4 & Section 5.2 verification,
  `main.tex:250-342, 406-418`):
  - Bit-width `qnrBitWidth p = Nat.size p`, space size `qnrSpaceSize p = 2 ^ n`, bounds
    `N / 2 < p < N ≤ 2 (p - 1)`, unique cosine `rotationCos p = 1 - N / (p - 1)`, angle
    `rotationAngle p = arccos(1 - N / (p - 1))` (Equation `\eqref{theta}`), exact formulas for
    `cos θ` and `sin θ`, algebraicity `exp_I_rotationAngle_isAlgebraic`, rotated mean
    `1 / (2 √N)`, exact final amplitudes `√N / (p - 1) ∓ i √(2p - 2 - N) / (p - 1)`, squared norm
    `2 / (p - 1)` on every quadratic nonresidue, `0` on every non-nonresidue, total QNR probability
    `1`, and the full `p = 41, N = 64` worked example (`example_p41_parameters`,
    `example_p41_amplitudes`).
- **`Papers/arxiv_2106_03991/EqpGates.lean`** (Section 5.1, `main.tex:345-360`):
  - Adleman–DeMarrais–Huang `EqpGateSet K` (single-qubit unitaries and controlled single-qubit
    unitaries with entries in `K ⊆ ℂ`), single-qubit/controlled phase gates, and exact 5-gate
    Barenco compilation of Toffoli into `EqpGateSet {z : ℂ | IsAlgebraic ℚ z}`
    (`compileCodesToEqp`, `eval_compileCodesToEqp`, `isOver_compileCodesToEqp`).
- **`Papers/arxiv_2106_03991/QuantumAlgorithm.lean`** (Section 5.2, `main.tex:362-419`):
  - Polynomial-time multi-tape Turing machine certificate `computableInPolyTime_qnrIndicatorBits`
    for `[J(x | p) = -1 ∧ x < p]`, compiled to a polynomial-time uniform De Morgan circuit family
    `qnrBoolCircuits` via `Cslib.Complexity.CircuitValue.exists_uniformCircuits` and then to
    reversible quantum gates via `Cslib.Quantum.Reversible.codes`.
  - Complete `Cslib.Quantum.Circuit` for Algorithm 1 (``,
    `qnrAlgorithmCircuit`), proved to lie in `EqpGateSet {z : ℂ | IsAlgebraic ℚ z} ⊆ EqpGateSet Set.univ`
    (`qnrAlgorithmCircuit_isOver_eqpAlgebraic`, `qnrAlgorithmCircuit_isOver_eqpC`), to have
    polynomially bounded qubit and gate counts with a polynomial-time computable classical skeleton
    (`qnrAlgorithmCircuit_skeleton_polyTime`, `qnrAlgorithmCircuit_polySize`), to prepare the exact
    uncomputed state (`run_qnrAlgorithmCircuit`), and to sample uniformly over all quadratic
    nonresidues modulo `p` with probability `1` (`measure_qnrAlgorithmCircuit_uniform_qnr`,
    `measureProb_qnrAlgorithmCircuit_isQnr_eq_one`, `complete_deterministic_qnr_for_all_odd_primes`).
- **`Papers/arxiv_2106_03991/Applications.lean`** (Section 6, `main.tex:420-433`):
  - Exact deterministic Grover search for any marked set `S ⊆ Fin M` of known size `1 ≤ |S| < M`
    by doubling the search space with one extra bit (`exactGroverFinalState_uniform_marked`),
    specializing to a single marked state `|ω⟩` (`exact_grover_single_marked`) with
    `⌊π / (4 * groverAngle M)⌋₊` standard Grover iterations plus one complex-rotation step.
  - Exact count `(d - 1) * ((p - 1) / d)` of `d`-th power nonresidues modulo a prime `p` with
    `d ∣ p - 1` (`card_powerNonresidueFinset`) and single-step (`k = 0`) uniform sampling of cubic
    and higher `d`-th power nonresidues (`powerNonresidue_single_step_uniform`).

### Generality and Complexity Scope

- **Prime congruence generality**: Algorithm 1 and Section 4 are stated in the paper for primes
  `p ≡ 1 [MOD 8]` (since `-1` or `2` is already a quadratic nonresidue whenever `p % 8 ≠ 1`).
  Because Lemma 1 and the bound `N ≤ 2 (p - 1)` hold for every prime `p ≡ 1 [MOD 4]` — including
  Fermat primes such as `p = 5` and `p = 17` where `N = 2 (p - 1)` and `θ = π` — the amplitude and
  circuit theorems in `AmplitudeAnalysis.lean` and `QuantumAlgorithm.lean` are proved in full
  generality for all primes `p ≡ 1 [MOD 4]`, and `complete_deterministic_qnr_for_all_odd_primes`
  combines both cases for every odd prime `p`.
- **Exact polynomial-time complexity**: The paper cites the Harvey–van der Hoeven /
  Brent–Zimmermann `O(M(n) log n) = O(n log² n)` Jacobi-symbol bound (`main.tex:114-115, 365`). Our
  formalization proves deterministic polynomial-time uniformity and polynomial circuit size using
  the binary Euclidean Jacobi-symbol Turing machine certificate
  `Turing.MultiTapeTM.ComputableInPolyTime.binary_jacobiSym` and the tableau-to-Boolean-circuit
  compiler `Cslib.Complexity.CircuitValue.exists_uniformCircuits` from `CslibFrontier`, showing
  membership in `EQP_{ℚ̄} ⊆ EQP_ℂ`.

## Formalization Notes

- **Typographical slip in Algorithm 1 Step 8 (`main.tex:402`, `arXiv:2106.03991`)**:
  Line 402 of `main.tex` states *"This observation samples uniformly among all quadratic residues
  modulo $p$"*, whereas the Algorithm 1 caption (`main.tex:381`), the immediately preceding sentence
  (`main.tex:401`, *"Observe a quadratic nonresidue modulo $p$"*), and the amplitude calculation
  (`main.tex:406-418`) all refer to *quadratic nonresidues*. Under all standing hypotheses
  (`p` prime, `p ≡ 1 [MOD 4]`, witnessed concretely for `p = 41` by
  `Papers.arxiv_2106_03991.witness_qnrAlgorithmCircuit_p41`),
  `Papers.arxiv_2106_03991.not_uniform_qr_qnrAlgorithmCircuit` disproves the literal quadratic-
  residue wording directly on `qnrAlgorithmCircuit p` and
  `Papers.arxiv_2106_03991.measureProb_qnrFinalState_qr_eq_zero` proves that every quadratic
  residue basis state has observation probability `0`, while
  `Papers.arxiv_2106_03991.measure_qnrAlgorithmCircuit_uniform_qnr` and
  `Papers.arxiv_2106_03991.measureProb_qnrAlgorithmCircuit_isQnr_eq_one` establish the intended
  uniform distribution (`2 / (p - 1)` on each quadratic nonresidue in `{1, …, p - 1}`, summing to
  `1`).
