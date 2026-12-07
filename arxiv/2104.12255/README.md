# Formalization of *"0"* (`arXiv:2104.12255`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quan Thoi Minh Nguyen, *"0"* (`arXiv:2104.12255`,
`main.tex`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *0*
- **Author(s)**: Quan Thoi Minh Nguyen
- **Copyright**: Copyright © 2021 Quan Thoi Minh Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12255 (`arXiv:2104.12255v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical constructions, correctness proofs, security attacks,
and concrete BLS12-381 key parameters in *0* (`arXiv:2104.12255`):

1. **Prime-order bilinear pairings & BLS signatures (§2–§2.2.1)**: bilinear pairing identities
   (`e(P + Q, R) = e(P, R)e(Q, R)`, `e(aP, bQ) = e(P, Q)^{ab}`, scalar movement), single-signer
   BLS correctness, signature uniqueness, key-validated message binding, aggregate signature
   correctness, proof-of-possession (`PopProve` / `PopVerify`), `FastAggregateVerify` (both RFC v4
   and unchecked variants), and the rogue public-key attack.
2. **Zero public-key bugs & non-canonical decoding bypass (§3–§3.1, Appendix `py_ecc`)**: universal
   verification of `(X = 0, σ = 0)` on all messages and raw `PopVerify`, the byte-array vs.
   coordinate representation gap allowing any non-canonical zero encoding `b ≠ z₀` (specifically
   `[64, 0, …, 0]` against `[192, 0, …, 0]` in `py_ecc`) to bypass byte-level `KeyValidate`, and
   the decode-first remediation restoring single-signature message binding up to hash collisions.
3. **"Splitting zero" attacks against PoP `AggregateVerify` & `FastAggregateVerify` (§4–§4.1)**:
   - Core 2+1 splitting-zero attack where non-zero PoP-valid keys `X₁ = x₁P₁`, `X₂ = (-x₁)P₁`
     make a third user's signature `σ₃` verify `[X₁, X₂, X₃]` on `[m, m, m₃]` for every `m`,
     breaking non-repudiation / Boneh–Shoup strong binding (`sbAsigWin = true`).
   - Reordering `[X₁, X₃, X₂]` / `[m, m₃, m]` to bypass both zero-signature checks and naive
     intermediate-zero prefix checks, with an existence proof for every odd prime `r > 2`.
   - Generalized subset cancellation (`∑_{i ∈ S} Xᵢ = 0`), explicit 5-key (`X₁ + X₂ + X₅ = 0`)
     and 4-key (`X₂ + X₄ = 0`) instances, and delayed/adaptive `k`-party collusion.
   - The `FastAggregateVerify` dilemma: RFC v4 implementations (`py_ecc`, `blst`) suffer a
     consensus discrepancy (`FastAggregateVerify([X₁, X₂], m, 0) = false` vs.
     `AggregateVerify([X₁, X₂], [m, m], 0) = true`), while unchecked implementations (`herumi`,
     `milagro_bls`) accept `σ = 0` on every message `m`.
   - Key-binding attack on `[X₁, X, X₂]` against both RFC v4 and unchecked `FastAggregateVerify`
     (`sbAsigWin = true`), contrasted with message-binding preservation whenever `∑ Xᵢ ≠ 0`.
4. **Protocol-layer equivocation (§5) & Appendix BLS12-381 verifications**: one signature per key
   aggregated once into `aggSig = σ₂` verifies conflicting blocks `[blk_j, blk_j, blk₀]` for
   arbitrary neighbors `j`, together with exact verification of the Appendix 32-byte keys modulo
   the BLS12-381 subgroup order `r` and concrete finite-field non-vacuity witnesses (`r = 11` in
   `𝔽₂₃ˣ` and `zmodPairingGroupFamily`).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2104_12255/Defs.lean` | `BilinearPairing`, pairing identities, BLS single/aggregate/PoP/`FastAggregateVerify` operations, correctness, and rogue public-key attack (§2). |
| `Papers/arxiv_2104_12255/ZeroBugs.lean` | Zero-key universal verification, byte-level vs. decode-first `KeyValidate`, and concrete `py_ecc` 48-byte `[64, 0, …, 0]` bypass (§3, Appendix). |
| `Papers/arxiv_2104_12255/SplittingZero.lean` | 2+1, reordered, subset, and delayed splitting-zero attacks, `sbAsigWin` refutation, `FastAggregateVerify` dilemma, key-binding vs. message-binding contrast, and §5 protocol equivocation (§4–§5). |
| `Papers/arxiv_2104_12255/CslibBridge.lean` | Canonical bridge `BilinearPairing.ofPairingGroupFamily` to `Cslib.Crypto.PairingGroupFamily`, upstream `blsTypedROMScheme` recalls and zero-key analysis, `sbAsigWin` results on arbitrary `PairingGroupFamily`s, and concrete `zmodPairingGroupFamily` witness. |
| `Papers/arxiv_2104_12255/Examples.lean` | Concrete prime-order finite-field pairing (`r = 11` in `(ZMod 23)ˣ`), joint non-vacuity witnesses, and exact Appendix BLS12-381 key verifications. |

## Paper-to-Lean Correspondence

| Source section (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2104_12255` |
| :--- | :--- |
| §2 Pairing laws (`main.tex:64–68`) | `BilinearPairing`, `BilinearPairing.pair_add_left`, `BilinearPairing.pair_add_right`, `BilinearPairing.pair_zsmul_zsmul`, `BilinearPairing.pair_smul_smul_comm`, `BilinearPairing.pair_eq_one_iff` |
| §2.1 BLS signature (`main.tex:70–75`) | `BilinearPairing.verifyRaw_sign`, `BilinearPairing.verify_sign`, `BilinearPairing.verifyRaw_unique`, `BilinearPairing.verify_message_binding`, `blsTypedROMScheme_correct_recall`, `blsTypedROMScheme_unique_recall` |
| §2.2 BLS aggregation (`main.tex:76–93`) | `BilinearPairing.aggregateVerifyRaw_aggregate`, `BilinearPairing.aggregateVerifyPoP_aggregate` |
| §2.2.1 Rogue key & PoP (`main.tex:95–102`) | `BilinearPairing.rogue_public_key_attack`, `BilinearPairing.rogue_public_key_attack_fast`, `BilinearPairing.popVerify_popProve`, `BilinearPairing.fastAggregateVerifyRFC_aggregate`, `BilinearPairing.aggregateVerifyRaw_replicate_iff` |
| §3 Zero key bug (`main.tex:105–110`) | `zero_key_universal_verify`, `zero_key_breaks_message_binding`, `zero_key_popVerifyRaw`, `blsTypedROMScheme_zero_key_mem_support`, `blsTypedROMScheme_zero_key_verifies_every_hash` |
| §3.1 Decoding bypass & `py_ecc` (`main.tex:123–144, 216–231`) | `noncanonical_zero_encoding_bypass`, `decode_first_rejects_all_zero_encodings`, `verifyDecodeFirst_message_binding`, `pyEcc_zero_bytes_properties`, `pyEcc_exploit_bypasses_naive_check` |
| §4 Core 2+1 splitting-zero (`main.tex:148–163`) | `splitting_zero_keyValidate_and_pop`, `splitting_zero_sigs_cancel`, `splitting_zero_aggregateVerifyPoP` |
| §4 Equivocation / strong binding (`main.tex:164`) | `splitting_zero_equivocation`, `splitting_zero_wins_sbAsigWin`, `pairingGroupFamily_splitting_zero_wins_sbAsigWin` |
| §4 Reordering bypass (`main.tex:166`) | `splitting_zero_reordered_aggregateVerifyPoP`, `splitting_zero_reordered_nonzero_prefixes`, `exists_splitting_zero_reordered_nonzero_prefixes` |
| §4 Subset & delayed collusion (`main.tex:168, 175`) | `subset_splitting_zero_pairing_eq`, `five_key_splitting_zero_attack`, `four_key_splitting_zero_attack`, `delayed_collusion_splitting_zero` |
| §4.1 `FastAggregateVerify` dilemma (`main.tex:177–183`) | `fastAggregateVerify_consensus_discrepancy`, `fastAggregateVerifyUnchecked_universal_verify`, `fastAggregateVerify_dilemma`, `pairingGroupFamily_fastAggregateVerify_dilemma` |
| §4.1 Key-binding vs. message-binding (`main.tex:185`) | `fastAggregateVerify_key_binding_attack`, `fastAggregateVerify_key_binding_wins_sbAsigWin`, `fastAggregateVerify_message_binding_of_sum_ne_zero`, `fastAggregateVerify_three_key_message_binding` |
| §5 Protocol-layer equivocation (`main.tex:187–208`) | `protocol_equivocation_attack`, `appendix_sec5_protocol_equivocation` |
| Appendix BLS12-381 PoCs (`main.tex:243–411`) | `appendix_bls12381_key_bounds`, `appendix_bls12381_keys_zmod`, `appendix_blst_splitting_zero_attack`, `appendixSec5_keys_zmod`, `appendix_sec5_protocol_equivocation` |

## Upstream Libraries Reused

- **`CslibFrontier.Crypto.Computational.Pairing`**: `Cslib.Crypto.PairingGroupFamily` and
  `Cslib.Crypto.PrimeOrderGroupFamily` (bridged via `BilinearPairing.ofPairingGroupFamily` and
  instantiated concretely by `zmodPairingGroupFamily`).
- **`CslibFrontier.Crypto.Computational.Pairing.BLS`**:
  `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme`, `blsTypedROMScheme_correct`, and
  `blsTypedROMScheme_unique`.
- **`CslibFrontier.Crypto.Computational.Signature.Aggregate`**:
  `Cslib.Crypto.AggregateSignature.sbAsigWin` and `sbAsigWin_eq_true_iff` (Boneh–Shoup Attack
  Game 15.3 strong-binding winning condition).
- **`Mathlib`**: `ZMod`, `AddMonoidHom`, `Additive`/`Multiplicative`, `Finset`, and finite-field
  units `(ZMod 23)ˣ`.

## Formalization Notes

- **Pairing abstraction**: Section 2 introduces $G_1 \subset E_1$ and $G_2 \subset E_2$ as
  prime-order-$r$ elliptic-curve subgroups with a bilinear pairing $e : G_1 \times G_2 \to F$
  into a finite field $F$. We model this in full generality as `BilinearPairing r G₁ G₂ GT` over
  arbitrary cyclic `ZMod r`-modules `G₁, G₂` and any commutative multiplicative group `GT`
  (instantiated concretely on `(ZMod 23)ˣ` in `ffPairing11` and on every
  `Cslib.Crypto.PairingGroupFamily` in `CslibBridge.lean`).
- **Scope of Appendix PoCs**: The Appendix reproduces concrete library exploits in Python, Go,
  and Rust (`py_ecc`, `blst`, `herumi/bls`, `milagro_bls`). We formalize the exact underlying
  mathematical mechanisms (non-canonical 48-byte infinity encodings `[64, 0, …, 0]` vs.
  `[192, 0, …, 0]`, the exact 32-byte BLS12-381 secret keys `x1_bytes`, `x2_bytes`, `x3_bytes`,
  and the Section 5 keys `sk0 = 123456789`, `sk1 = r - sk0`, `sk2 = 1234` modulo the BLS12-381
  order `r`) rather than the external third-party runtime bindings.
