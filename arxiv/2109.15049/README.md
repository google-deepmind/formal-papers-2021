# Quantum Identity-Based Encryption from the Learning with Errors Problem (`arXiv:2109.15049`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Wenhua Gao, Li Yang, DaoDe Zhang, and Xia Liu,
*"Quantum Identity-Based Encryption from the Learning with Errors Problem"* (`arXiv:2109.15049`).

All definitions, lemmas, theorems, quantum circuits, resource tables, and unconditional joint
non-vacuity witnesses compile with zero `sorry`s under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantum Identity-Based Encryption from the Learning with Errors Problem*
- **Author(s)**: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu
- **Copyright**: Copyright © 2021 Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.15049 (`arXiv:2109.15049v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

The formalization is organized under `namespace Papers.arxiv_2109_15049` across 12 modules in
`Papers/arxiv_2109_15049/`:

| Module | Paper Coverage |
| --- | --- |
| `DiscreteGaussian.lean` | Section 2.2: `q`-ary lattices, Gram–Schmidt norm, 1D/vector/coset discrete Gaussians |
| `SampleD.lean` | Section 2.2, Lemma 1 (bullet 2): Klein–GPV `SampleD` coset sampler, closeness, and tail bound |
| `SyndromeRegularity.lean` | Section 2.2, Lemma 2: conditional coset law and leftover hash lemma for `A e mod q` |
| `TrapGenGadget.lean` | Section 2.2: Micciancio–Peikert gadget `G`, short basis `S`, ternary noise, index splitting |
| `TrapGen.lean` | Section 2.2, Lemma 1 (bullet 1): explicit `TrapGen` with near-uniform `A` and short basis `T_A` |
| `QuantumCircuitPrimitives.lean` | Sections 2.1, 4.2: reversible quantum arithmetic gates, `l`-controlled NOT, and Table 1 resource counts |
| `QuantumCircuit.lean` | Section 4.1 (Figs. 8–10): explicit unitary circuits for `QEncrypt` and 10-step `QDecrypt` |
| `ClassicIBE.lean` | Section 2.3 (Def. 1), Appendix A (Theorem 1): classic IBE, GPV08 scheme, correctness, witness |
| `QIBE.lean` | Sections 3.1–3.3, 3.5 (Def. 2): 16-type taxonomy, LWE-QIBE, correctness, no-cloning, sharpness |
| `SecurityGames.lean` | Section 3.4: two-channel ROM model, adversary validity, Games 0–3, and Hops 1–3 |
| `SecurityReduction.lean` | Section 3.4: prime-LWE matrix split, Games 4–5, LWE distinguisher `B`, Game 5 uniformity, Hop 4 |
| `Security.lean` | Section 3.4 (Theorem 2, Eq. (1)): abort scaling, Theorem 2, asymptotic security, joint non-vacuity |

## Paper-to-Lean Map

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2109_15049.*`) |
| --- | --- |
| Sec. 2.1 (`138–211`): quantum gates, `l`-controlled NOT, adder/subtractor, comparator | `placedNot`, `placedCnot`, `placedToffoli`, `multiControlledNotCircuit`, `multiControlledNotCircuit_eval_ket`, `addModPow2Gate`, `subModPow2Gate`, `addModQGate`, `subModQGate`, `compareGate`, `qAbsGate` |
| Sec. 2.2 (`212–220`): `q`-ary lattices and discrete Gaussians | `qAryLattice`, `qAryPerpLattice`, `qArySyndromeCoset`, `discreteGaussian1D`, `discreteGaussianVec`, `discreteGaussianCoset` |
| Lemma 1, bullet 1 (`221–225`): `TrapGen` | `trapGen`, `trapGen_support_isLatticeBasis`, `trapGen_support_surjective`, `trapGen_support_gramSchmidtNorm_le`, `trapGen_closeTo_uniform` |
| Lemma 1, bullet 2 (`225–228`): `SampleD` | `sampleD`, `sampleD_support_mem_coset`, `sampleD_closeTo_discreteGaussian`, `sampleD_norm_tail_le` |
| Lemma 2 (`231–237`): syndrome uniformity & conditional coset | `lemma2_conditional_coset`, `discreteGaussianVec_eq_syndrome_bind_coset`, `lemma2_syndrome_uniformity` |
| Sec. 2.3, Def. 1 (`251–272`): classic IBE & full security | `ClassicIBE`, `ClassicIBE.CorrectFamily`, `ibeAdvantage`, `IsFullySecureWordIBE`, `cslibIBE_correct_imp_zero_failure` |
| Sec. 3.1, Def. 2 (`276–310`): 16-type IBE / 15-type QIBE classification | `ProcessKind`, `IBEType`, `IsQIBE`, `ourQIBEType`, `isQIBE_ourQIBEType`, `card_ibeType`, `card_isQIBE` |
| Sec. 3.2 (`311–348`): LWE-based QIBE (`QKeyGen`, `QExtract`, `QEncrypt`, `QDecrypt`) | `qKeyGen`, `qExtract`, `qEncryptState`, `qEncrypt`, `qDecryptStep1to7`, `qDecryptStep8to10`, `qDecryptUnitary` |
| Sec. 3.3 (`349–359`): QIBE decryption correctness | `qibe_step2_eq_classic_b`, `qDecryptUnitary_qEncryptState_of_noise_lt`, `qibe_decrypt_failure_le`, `qibe_correctness` |
| Sec. 3.4 (`360–442`): ROM Games 0–5 & Hops 1–5 | `game0`, `game1`, `game2`, `game3`, `game3Idx`, `game4`, `game5`, `qibeLWEDistinguisher`, `game0_closeTo_game1`, `game1_closeTo_game2`, `game2_closeTo_game3`, `game3Idx_closeTo_game4`, `game3Idx_coin_prob`, `game4_game5_diff_eq_lweAdv`, `game5_coin_prob_eq_half` |
| Theorem 2 (`362–368`, Eq. (1); numbered Theorem 1 in compiled LaTeX) | `theorem2_security`, `theorem2_asymptotic_full_security` |
| Sec. 3.5 (`443–449`): no-cloning of quantum ciphertexts | `qibe_no_cloning_universal`, `qibe_no_cloning_universal_apparatus`, `qibe_no_cloning_ciphertext_subspace` |
| Sec. 4.1 (`452–501`, Figs. 8–10): explicit `QEncrypt` & `QDecrypt` circuits | `qEncrypt1Circuit`, `qEncrypt1Circuit_eval_superposition`, `qDecrypt1Circuit`, `qDecrypt1Circuit_eval_superposition` |
| Sec. 4.2 (`512–547`, Table 1): quantum resource counts | `qEncryptResources`, `qDecryptResources`, `qEncryptResources_eq`, `qDecryptResources_eq`, `quantumResources_linear_in_n` |
| Appendix A, Theorem 1 (`565–580`): GPV08 classic IBE & correctness | `gpvKeyGen`, `gpvExtract`, `gpvEncrypt`, `gpvDecrypt`, `gpvDecrypt_eq_of_noise_lt`, `gpv_decrypt_failure_le`, `theorem1_correctness` |
| Joint non-vacuity witnesses | `exists_gpvParamFamily`, `exists_gpvSecurityParamFamily`, `concreteValidAdversary_isValid`, `theorem2_nonvacuity_witness` |

## Upstream Libraries Reused

- **`Mathlib`**: finite-dimensional Euclidean spaces (`EuclideanSpace`), Gram–Schmidt orthogonalization (`gramSchmidt`), probability mass functions (`PMF`), Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), and prime modular arithmetic (`ZMod`).
- **`TauCeti`**: 1D Gaussian Poisson summation and discrete Gaussian machinery (`TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation`, `TauCeti.Probability.Distributions.DiscreteGaussian`).
- **`Cslib` & `CslibFrontier`**:
  - Quantum states, kets, computational-basis measurement, and unitary no-cloning (`Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.not_exists_matrix_clone`, `Cslib.Quantum.not_exists_matrix_clone_apparatus`, `Cslib.Quantum.inner_eq_zero_or_exists_smul_of_unitary_clone_apparatus`).
  - Prime-modulus LWE ensembles and computational indistinguishability (`Cslib.Crypto.LWE.publicMatrixLaw`, `Cslib.Crypto.PrimeLWE.realEnsemble`, `Cslib.Crypto.PrimeLWE.uniformEnsemble`, `Cslib.Crypto.PrimeLWE.encMatrix`, `Cslib.Crypto.ComputationallyIndistinguishable`, `Cslib.Crypto.IsPPTTest`).
  - Adaptive oracle computations, query budgets, stateful simulations, statistical closeness, and negligible functions (`Cslib.OracleComp`, `Cslib.OracleComp.IsCostBounded`, `Cslib.OracleComp.QueriesSatisfy`, `Cslib.OracleComp.run_interpret_simulation`, `Cslib.Probability.CloseTo`, `Cslib.Crypto.Negligible`, `Cslib.Crypto.IBE`, `Cslib.Crypto.Encryption.IBESemanticOn`).

## Formalization Notes

1. **Discrete Gaussian exponent (`main.tex:218`, `arXiv:2109.15049`)**:
   The printed definition of the discrete Gaussian function writes
   $\rho_{s,\mathbf{c}}(\mathbf{x}) = \exp(-\pi \|\mathbf{x}-\mathbf{c}\|/s^2)$, omitting the
   exponent $2$ on the Euclidean norm. We use the standard Gaussian kernel
   $\exp(-\pi \|\mathbf{x}-\mathbf{c}\|^2/s^2)$ (`gaussianRho`, `gaussianRhoVec`), matching
   the rest of the paper and GPV08.
2. **Subtraction overflow formula (`main.tex:186–193`, `arXiv:2109.15049`)**:
   In Section 2.1 (`main.tex:186, 190`), for $l$-bit inputs $0 \le a < b < 2^l$ in an $(l+1)$-bit
   second register, the subtraction overflow output is printed as $|2^l - (b - a)\rangle$ instead of
   $|2^{l+1} - (b - a)\rangle$, even though `main.tex:193` correctly states that the $(l+1)$-th
   (most significant) overflow qubit is always $1$ when $a < b$ (whereas $2^l - (b - a) < 2^l$
   has $(l+1)$-th bit $0$). The formalized subtraction and absolute-value gates follow exact
   $(L+1)$-bit two's-complement arithmetic (`subModPow2Gate`, `qAbsFun_nonneg`, `qAbsFun_neg`), and
   `sub_overflow_msb_counterexample` explicitly witnesses that for $0 \le a < b < 2^l$,
   `natToBits (l + 1) (2 ^ l - (b - a)) (Fin.last l) = false` whereas
   `natToBits (l + 1) (2 ^ (l + 1) - (b - a)) (Fin.last l) = true`.
3. **Table 1 `QDecrypt` CNOT count (`main.tex:539`, `arXiv:2109.15049`)**:
   Summing the exact gate counts of the 10 steps of `QDecrypt` from the primitive subcircuit
   counts stated across Sections 2.1 (`main.tex:151, 193, 197, 210`) and 4.1 (`main.tex:487`)
   together with the Toffoli decomposition in Section 4.2 (`main.tex:513`) yields
   $n(266 L + 63)$ CNOT gates rather than the printed $n(269 L + 63)$ in Table 1 (`main.tex:539`,
   witnessed by `qDecryptResources_eq` and `qDecrypt_cnot_coeff_ne_table`). All remaining entries
   of Table 1 (`main.tex:520–545` — Hadamard, phase, T, and qubit counts for both `QEncrypt` and
   `QDecrypt`, as well as the `QEncrypt` CNOT count and linearity in $n$) match identically
   (`qEncryptResources_eq`, `qDecryptResources_eq`, `quantumResources_linear_in_n`).
4. **Explicit `SampleD` statistical closeness bound (`main.tex:226`, `arXiv:2109.15049`)**:
   Lemma 1 states that `SampleD` is statistically close to $\mathcal{D}_{\Lambda_q^{\mathbf{u}}(\mathbf{A}),\sigma}$
   without specifying an explicit constant; we prove the sharp non-asymptotic bound
   $8 m \exp(-\pi s^2)$ whenever $\sigma \ge \|\widetilde{\mathbf{T}}_A\| \cdot s$
   (`sampleD_closeTo_discreteGaussian`), which is sufficient for Hop 2 (`game1_closeTo_game2`).
5. **Explicit parameter scaling, prime `q`, and discrete Gaussian LWE noise (`main.tex:223, 238, 313, 317, 568, 571, 578`, `arXiv:2109.15049`)**:
   Matching `main.tex` directly, Lemma 1 (`trapGen`) takes prime $q \ge 2$ (`main.tex:223`) and
   both the LWE assumption (`main.tex:238`) and encryption (`QEncrypt`, `main.tex:317`; `Encrypt`,
   `main.tex:571`) sample error vectors $\mathbf{e}_0 \leftarrow \mathcal{D}_{\mathbb{Z}^n,\sigma}$
   and $\mathbf{e} \leftarrow \mathcal{D}_{\mathbb{Z}^m,\sigma}$ (`discreteGaussianVec`,
   `noiseModQ`) sharing width $\sigma$ with `SampleD`. The paper summarizes its asymptotic scaling as
   $m = O(n)$, $\sigma = O(n^{0.5})$, $q = O(m^{3.5})$ (and $q = O(n^{3.5})$), whereas explicit
   trapdoor generation, smoothing, and decryption-margin verification require
   $m \ge 6 n \lceil \log_2 q \rceil$,
   $\sigma \ge 8 \sqrt{n \lceil \log_2 q \rceil} \sqrt{n + \log_2 m}$, and
   $\sqrt{\lambda}\sigma + \lambda \sigma^2 m < \lfloor q / 4 \rfloor$. We formalize all theorems
   under these explicit non-asymptotic parameter constraints and construct unconditional prime
   parameter families via Bertrand's postulate (`exists_gpvParamFamily`,
   `exists_gpvSecurityParamFamily`, `theorem2_nonvacuity_witness`) witnessing simultaneous
   satisfaction of Theorem 1, QIBE correctness, and Theorem 2 for all security parameters.
6. **Classical-adversary restriction in Theorem 2 (`main.tex:364, 433`, `arXiv:2109.15049`)**:
   Theorem 2 (auto-numbered Theorem 1 in compiled LaTeX alongside Appendix A's manually labeled
   Theorem 1) restricts to adversaries receiving a classical computational-basis measurement view
   of the challenge ciphertext (`measureChallenge`), where `qEncrypt_computational_measurement_uniform`
   establishes exact uniformity independent of the encrypted quantum state $\psi_\beta$. We also
   prove sharpness of this restriction (`qEncrypt_fourier_distinguisher_advantage`): a coherent
   quantum distinguisher measuring coordinate $0$ in the uniform Fourier basis distinguishes
   $\mathsf{QEncrypt}(\mathbf{x}, |0^n\rangle)$ from
   $\mathsf{QEncrypt}(\mathbf{x}, |+\rangle \otimes |0^{n-1}\rangle)$ with advantage $1 / q$ for
   every $\mathbf{x} \in \mathbb{Z}_q^n$.
7. **Game-hop inequalities in Section 3.4 (`main.tex:389, 400, 407, 416`, `arXiv:2109.15049`)**:
   The informal proof writes equalities `=` for intermediate game differences and omits the
   single-query syndrome-uniformity distance in `Game_3 → Game_4`. In the formal proof each hop is
   proved as a rigorous statistical-distance upper bound (`game0_closeTo_game1`,
   `game1_closeTo_game2`, `game2_closeTo_game3`, `game3Idx_closeTo_game4`), where Hop 4 incurs
   distance $(n + 1) \cdot 2 \cdot 2^{-n/12}$ and the combined sum is strictly absorbed into the
   final Eq. (1) bound
   $Q_H \cdot \mathrm{Adv}_B^{\mathrm{LWE}} + (n Q_H + n Q_{ID} + 1) \cdot 8 \cdot 2^{-n/12}$
   (`theorem2_security`).
8. **Section 4 reversible subcircuits and resource accounting (`main.tex:169–211, 456–547`, `arXiv:2109.15049`)**:
   Following `main.tex:169`, the cited ripple-carry adder/subtractor, modular-$q$ adder/subtractor,
   and comparator subcircuits (along with `qAbsGate` and `zeroMultiControlledNotPerm` on the
   `1 + 3L`-qubit `QEncrypt` / `5L + 2`-qubit `QDecrypt` registers) are formalized as exact
   reversible unitary permutations (`Gate.ofPerm`, `Gate.ofInvolutive`) satisfying the stated
   input-output semantics, paired with explicit elementary gate decompositions for
   `controlledCopyConstCircuit`, `xorRegisterCircuit`, and `multiControlledNotCircuit`
   (`multiControlledNotCircuit_length`, `multiControlledNotCircuit_eval_ket`) as well as the
   Table 1 `ResourceCount` formulas (`qEncryptResources`, `qDecryptResources`).
