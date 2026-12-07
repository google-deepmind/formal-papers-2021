# Quantum-Resistant Digital Signatures Schemes for Low-Power IoT (`arXiv:2106.11710`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, algorithms, and security
properties presented in Hannes Hattenbach, *Quantum-resistant digital signatures schemes for
low-power IoT* (`arXiv:2106.11710v1`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `CslibFrontier` carriers.

## Source & Attribution

- **Title**: *Quantum-resistant digital signatures schemes for low-power IoT*
- **Author(s)**: Hannes Hattenbach
- **Copyright**: Copyright © 2021 Hannes Hattenbach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11710 (`arXiv:2106.11710v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

`arXiv:2106.11710v1` is a comparative overview paper presenting seven numbered cryptographic
algorithms (Algorithms 1–3 for Merkle hash-tree signatures, Algorithm 4 for Babai's rounding
technique, and Algorithms 5–7 for a lattice-based signature scheme) alongside expository
descriptions of Grover's algorithm and its optimality, Lamport, zero-only checksum, and Winternitz
one-time signatures, XMSS, NTRU lattice symmetry, FALCON, and Dilithium (ML-DSA). The paper
contains no formal theorem/proof environments; its empirical hardware comparison tables
(Tables 1–9: IETF IoT classes, NIST security classes, stack/RAM/ROM measurements, ARM Cortex-M4
clock cycles, key/signature byte sizes, and energy measurements drawn from cited literature) are
hardware summaries outside the scope of mathematical proof.

This package formalizes all seven numbered algorithms, every underlying mathematical construction
and security/correctness property stated in the paper, and compiling counterexamples plus repairs
for three concrete mathematical discrepancies in the source algorithms and worked 1D example.

### Module Structure

- `Papers/arxiv_2106_11710.lean`: Root re-export module for `Papers.arxiv_2106_11710`.
- `Papers/arxiv_2106_11710/QuantumSearch.lean`: Grover's quadratic speedup, the BBBV `Ω(√N)`
  quantum query lower bound, and exponential hardness restoration via key-length doubling (§3.2).
- `Papers/arxiv_2106_11710/HashSignatures.lean`: Signature scheme interfaces, computational and
  combinatorial Lamport OTS, zero-only checksum containment-freeness, Winternitz OTS
  domination-freeness and hash-chain recovery, Merkle Signature Scheme (Algorithms 1–3) with
  computational EUF-CMA security and exact binary-tree combinatorics (path length, factor-2
  storage bound, XMSS PRG leaf regeneration, subtree caching), and the Algorithm 3 step 2
  counterexample (§2.1, §3.5.1).
- `Papers/arxiv_2106_11710/LatticeBabai.lean`: `n`-dimensional integer lattices, SVP/CVP,
  unimodular basis equivalence (`GL_n(ℤ)`), existence of arbitrarily long equivalent bases for
  `n ≥ 2`, Algorithm 4 (Babai's rounding technique) with general and orthogonal error bounds and
  fundamental parallelepiped invariance, Babai's nearest-plane recall, 1D example discrepancy
  proofs, and an authentic 2D short-vs-long basis contrast on `ℤ²` (§3.5.2, §5).
- `Papers/arxiv_2106_11710/LatticeSignatures.lean`: Lattice Signature Scheme (Algorithms 5–7),
  counterexamples to literal Algorithm 7 step 5 (incompleteness and trivial zero-vector forgery),
  completeness, basis invariance, bounded-CVP soundness, and deterministic parallelepiped
  key-leakage geometry for the repaired verifier, NTRU negacyclic rotation-matrix injectivity, and
  upstream FALCON-512/1024 and Dilithium/ML-DSA completeness recalls (§5).

## Source-to-Lean Correspondence

| Source Item (`main.tex`, `arXiv:2106.11710v1`) | Lean Declaration(s) (`Papers.arxiv_2106_11710.*`) |
| :--- | :--- |
| §2.1 Signature scheme `{GEN, SIGN, VER}` (`main.tex:92`) | `DigitalSignatureScheme`, `MultiTimeSignatureScheme` |
| §3.2 Grover quadratic speedup (`main.tex:135-136`) | `groverAlgorithm`, `grover_quadratic_speedup`, `grover_quadratic_speedup_witness` |
| §3.2 BBBV no exponential speedup (`main.tex:136`) | `quantum_search_lower_bound` |
| §3.2 Doubling key length mitigates Grover (`main.tex:138`) | `doubled_key_length_mitigates_grover` |
| §3.5.1 Lamport OTS (`main.tex:232-242, 249`) | `lamportCompKeyGen`, `lamportCompSign`, `lamportCompVerify`, `lamportCompScheme`, `lamportComp_verify_sign`, `lamportComp_oneTimeEUFCMA`, `exists_oneTimeSignature_of_oneWay`, `LamportSecretKey`, `LamportPublicKey`, `lamportGenPublic`, `lamportSignDigest`, `lamportVerifyDigest`, `lamportVerifyDigest_sign`, `lamport_two_signatures_forge` |
| §3.5.1 Zero-only checksum OTS (`main.tex:243`) | `zeroChecksumEncoding`, `zeroChecksumEncoding_containmentFree` |
| §3.5.1 Winternitz OTS (`main.tex:246`) | `winternitzDigits`, `winternitzDigits_dominationFree`, `wotsChain`, `wotsPublicKey`, `wotsSign`, `wotsRecoverPublicKey`, `wotsRecoverPublicKey_sign`, `wots_no_forward_forgery_of_dominationFree`, `slhdsaWotsPkFromSig` |
| §3.5.1 Algorithm 1–3: Merkle `GEN`, `SIGN`, `VER` (`main.tex:258-287`) | `merkleCompKeyGen`, `merkleCompSign`, `merkleCompVerify`, `merkleComp_verify_sign`, `merkleComp_indexedEUFCMA`, `exists_merkle_counterEUFCMA`, `merklePath_length_eq_clog`, `merkleLeftLeaves`, `merkleRightLeaves`, `merkleTreeRoot`, `merkleAuthPath`, `merkleReconstructRoot`, `merkleReconstructRoot_authPath`, `literal_merkleVer_step2_fails_for_lamport`, `hash_signatures_nonvacuity_witness` |
| §3.5.1 Merkle storage factor, XMSS PRG & caching (`main.tex:293-303`) | `merkleNodeCount`, `merkleNodeCount_eq`, `merkleNodeCount_lt_two_mul_leaves`, `merkleTreeRoot_prg_eq`, `merkle_cached_subtree_halves_leaves`, `xmssPkFromSig` |
| §3.5.2 Integer lattices, SVP & CVP (`main.tex:312-314`) | `stdBasis`, `latticeSpan`, `mem_latticeSpan_iff`, `mem_latticeSpan_iff_repr_int`, `SVPSolution`, `GapSVPCorrect`, `IsClosestLatticeVector`, `isClosestLatticeVector_iff`, `IsBoundedCVP`, `isBoundedCVP_iff` |
| §3.5.2 / §5 Unimodular basis invariance & long bases (`main.tex:312, 522, 540`) | `changeOfBasis`, `changeOfBasis_apply`, `changeOfBasis_changeOfBasis`, `changeOfBasis_one`, `latticeSpan_changeOfBasis`, `mem_latticeSpan_changeOfBasis_iff`, `shearGL`, `changeOfBasis_shearGL_self`, `changeOfBasis_shearGL_ne`, `exists_unbounded_basis_same_lattice` |
| §5 Algorithm 4: Babai's rounding (`main.tex:526-535`) | `babaiRound`, `fundamentalParallelepiped`, `babaiRound_mem_latticeSpan`, `babaiRound_eq_self_of_mem`, `babaiRound_sub_mem_parallelepiped`, `norm_babaiRound_sub_le`, `norm_babaiRound_sub_le_orthogonal`, `babaiNearestPlane`, `babaiNearestPlane_approx` |
| §5 Worked 1D example & 2D contrast (`main.tex:536-539`) | `dim_one_same_lattice_abs_eq`, `oneDim_example_discrepancies`, `short_vs_long_basis_2d` |
| §5 Algorithm 5: Lattice `GEN` (`main.tex:543-549`) | `LatticeKeyPair`, `LatticeKeyPair.pubBasis`, `LatticeKeyPair.latticeSpan_pubBasis` |
| §5 Algorithm 6: Lattice `SIGN` (`main.tex:551-561`) | `latticeSign`, `latticeSign_mem_fundamentalParallelepiped` |
| §5 Algorithm 7: Lattice `VER` (`main.tex:563-572`) | `literalLatticeVerify`, `literalLatticeVerify_incomplete`, `literalLatticeVerify_trivial_forgery`, `latticeVerify`, `latticeVerify_latticeSign`, `latticeVerify_basis_invariant`, `latticeVerify_yields_bounded_cvp`, `lattice_signature_nonvacuity_and_counterexample` |
| §5.1 NTRU symmetry & FALCON (`main.tex:574-613`) | `ntruRotMatrix`, `ntruRotMatrix_injective`, `ntruRotMatrix_mul`, `falcon512Params`, `falcon1024Params`, `falcon_verify_of_signingRelation` |
| §5.2 Dilithium / ML-DSA (`main.tex:615-627`) | `dilithium_level_valid`, `dilithium_verify_signAttempt`, `dilithium_verify_signBounded` |

## Formalization Notes

1. **Algorithm 7 Step 5 (`alg:lattice ver v1`, `main.tex:563-572`) and Algorithm 6 Step 6 (`main.tex:559`, `arXiv:2106.11710v1`):**
   - In Algorithm 6 step 6, the source writes `s = p - u`, where `u = h(Mᵢ, r)` is mapped to the `n`-dimensional vector `v_u` in step 4; `latticeSign` uses the dimensionally consistent `s = p - v_u`.
   - In Algorithm 7 step 5, the source writes *"check whether `v_u` is an actual lattice vector given by your basis `b_pub`"*, omitting the signature shift `+ s`. Under this literal check (`Papers.arxiv_2106_11710.literalLatticeVerify`), honest signatures from Algorithm 6 are rejected whenever `v_u ∉ L` (`Papers.arxiv_2106_11710.literalLatticeVerify_incomplete`), and whenever `v_u ∈ L` the zero vector `(r, 0)` passes verification with no knowledge of `b_priv` (`Papers.arxiv_2106_11710.literalLatticeVerify_trivial_forgery`), both exhibited on a concrete 2D unimodular keypair in `Papers.arxiv_2106_11710.lattice_signature_nonvacuity_and_counterexample`.
   - Checking `v_u + s ∈ latticeSpan pk` (`Papers.arxiv_2106_11710.latticeVerify`) recovers full completeness (`latticeVerify_latticeSign`), basis independence (`latticeVerify_basis_invariant`), and bounded-CVP soundness (`latticeVerify_yields_bounded_cvp`).

2. **Worked 1D Babai rounding example (`main.tex:536-539`, `arXiv:2106.11710v1`):**
   - The source illustrates short vs. long bases of the same lattice using `{2}` and `{14}` on a 1D lattice (`ℤ₉₉`) with target `v = {24.68}`, states that `{25}` would be the closest lattice vector, and writes `1.72... * {7}` for the coordinate in `{14}`.
   - In `ℝ`, any two bases generating the same 1D `ℤ`-lattice satisfy `|b₁| = |b₂|` (`Papers.arxiv_2106_11710.dim_one_same_lattice_abs_eq`), so a short-vs-long basis contrast for one lattice requires dimension `n ≥ 2`. Furthermore, `2ℤ ≠ 14ℤ`, `25 ∉ 2ℤ`, and `24.68 / 14 = 617 / 350 > 1.76` (`Papers.arxiv_2106_11710.oneDim_example_discrepancies`).
   - `Papers.arxiv_2106_11710.short_vs_long_basis_2d` provides a faithful 2D unimodular contrast on the single lattice `ℤ²`, where Babai's rounding in the standard basis achieves error `≤ 1` while a unimodular shear basis of `ℤ²` produces arbitrarily large rounding error.

3. **Algorithm 3 Step 2 (`Merkle ver v1`, `main.tex:282`, `arXiv:2106.11710v1`):**
   - Step 2 instructs the verifier to *"hash `Sᵢ` to generate `k_pub^i`"*. For Lamport OTS (`main.tex:233-242`), `Sᵢ` reveals only the message-selected half of the one-time private key, so two distinct digests signed under the same one-time keypair produce distinct hashes `leafHash S₁ ≠ leafHash S₂` for any injective `leafHash` (`Papers.arxiv_2106_11710.literal_merkleVer_step2_fails_for_lamport`).
   - In `Papers.arxiv_2106_11710.merkleCompVerify` (recalled from `Cslib.Crypto.MerkleSignature.verify`), the signature carries the leaf public key `k_pub^i` alongside the OTS signature and authentication path; for WOTS/XMSS (`wotsRecoverPublicKey`, `slhdsaWotsPkFromSig`, `xmssPkFromSig`), `k_pub^i` is recovered jointly from `Sᵢ` and the message digest `Mᵢ`.

4. **Minor notation clarifications (`arXiv:2106.11710v1`):**
   - `main.tex:234` indexes Lamport secret-key pairs from `0` to `n` (`n + 1` pairs) for an `n`-bit digest; `LamportSecretKey α n` uses `Fin n` (`n` pairs, `2n` secrets).
   - `main.tex:89` transposes *"symmetric"* and *"asymmetric"* in the prose description of shared vs. public/private keys; standard terminology is used in the formalization.
   - Table 9 (`main.tex:608`) writes `FALCON-1025` for `FALCON-1024` (`falcon1024Params`, degree `n = 1024`).
