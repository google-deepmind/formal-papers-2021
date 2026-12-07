# Formalization of `arXiv:2101.09381`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sai Swaroop Madugula and Ruizhong Wei,
*An Enhanced Passkey Entry Protocol for Secure Simple Pairing in Bluetooth* (`arXiv:2101.09381v1`),
built on `Mathlib`, `Cslib`, and `CslibFrontier` and verified strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *An Enhanced Passkey Entry Protocol for Secure Simple Pairing in Bluetooth*
- **Author(s)**: Sai Swaroop Madugula, Ruizhong Wei
- **Copyright**: Copyright © 2021 Sai Swaroop Madugula, Ruizhong Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09381v1 (`arXiv:2101.09381v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every formalizable protocol definition, correctness property, passive/active attack analysis,
secrecy claim, and performance cost evaluation in `main.tex` is
formalized inside `namespace Papers.arxiv_2101_09381` under standard Lean axioms (`0` `sorry`,
`0` custom axioms).

Because three key security claims about the proposed Enhanced Passkey Entry protocol in Sections
8–9 do not hold as stated, this formalization proves all sound protocol properties, positive
passive-secrecy and PRF-reduction results, and performance formulas, while committing public
disproof theorems (under standard Lean axioms) for the refuted security claims, together with
unconditional non-degenerate witnesses and a disjoint-pad repair for the two-time pad. The
empirical simulation bar chart in §7.2 (`main.tex:245-252`, `Images/bar.eps`) and the five
unbundled EPS diagram files referenced in `main.tex` are outside the scope of theorem proving;
all protocol steps are defined directly from the compiled prose of `main.tex`.

## Refuted Security Claims

- Section 9 (main.tex:280) (`arXiv:2101.09381`, two-time pad OTP claim; also Section 8 at `main.tex:265` and Section 9 at `main.tex:277`) — disproved by `Papers.arxiv_2101_09381.literalTwoTimePad_not_perfectlySecret`, `Papers.arxiv_2101_09381.literalTwoTimePad_xor_leak`, `Papers.arxiv_2101_09381.enhancedLiteralRound_leaks_position_xor`, and `Papers.arxiv_2101_09381.literalTwoTimePad_dist_eq_one`. In each round `i`, both Device A and Device B XOR their 8-bit random positions `n'_a, n'_b` with the same `i`-th 8-bit slice `r'[i]`, leaking `mA ⊕ mB = n'_a ⊕ n'_b`, refuting one-time pad perfect secrecy, and yielding statistical distance `1` between pairs with different XOR differences. Using 20 disjoint bytes (`2*i` for A, `2*i + 1` for B) restores full 10-round bidirectional perfect secrecy (`Papers.arxiv_2101_09381.repairedBidirectionalMaskScheme_perfectlySecret`). Downstream results not formalized (depend on refuted Section 9 two-time pad claim): bidirectional perfect secrecy of `(mA, mB)` under the literal shared-pad masking.
- Section 8 (main.tex:265) (`arXiv:2101.09381`, literal step-12 plaintext `n'_b` transmission) — disproved by `Papers.arxiv_2101_09381.literalStep12_plaintext_posB_recovers_pad_and_posA`. The literal prose of `main.tex:265` transmits `n'_b` in plaintext alongside `N_{bi}`, immediately exposing both the secret 8-bit pad slice `r'[i] = mB ⊕ n'_b` and Device A's hidden position `n'_a = mA ⊕ (mB ⊕ n'_b)`. Downstream results not formalized (depend on refuted Section 8 step-12 claim): position secrecy under literal plaintext transmission of `n'_b`.
- Section 9 (main.tex:282) (`arXiv:2101.09381`, active MITM brute-force resistance claim; also Section 8 at `main.tex:268` and Section 9 at `main.tex:280,284`) — disproved by `Papers.arxiv_2101_09381.mitmEnhanced_literal_breaks_in_24_sessions`, `Papers.arxiv_2101_09381.mitmEnhanced_repaired_still_breaks_in_24_sessions`, `Papers.arxiv_2101_09381.mitmEnhancedObs_eq_recovered_bit`, `Papers.arxiv_2101_09381.mitmEnhancedObs_uniform_apply_le`, and `Papers.arxiv_2101_09381.mitmEnhanced_true_passkey_survives`. Under the paper's active MITM setting (`main.tex:282`), the attacker shares `DHKey_A` with Device A, sends a chosen mask byte (`0x0C#8` for literal byte `0`; `0x04#8` for repaired byte `1`), and extracts Device A's Round-1 bit from `(C_{a1}, N_{a1})` (or observes abort on `n'_b = 0`). Because `n'_b = m ⊕ f2(DHKey_A, r)[blk]` is a deterministic function of candidate passkey `r`, every wrong passkey matches with probability at most `255 / 512 < 1 / 2` per session in the uniform-hash model, so an offline brute-force dictionary filter uniquely recovers the reused 6-digit passkey in 24 sessions with failure probability `< 1 / 16` — even after fixing both the two-time pad and the step-12 plaintext `n'_b` leak. Downstream results not formalized (depend on refuted Section 9 active MITM resistance claim): claims in `main.tex:268,280-284,311` that the Enhanced protocol prevents offline brute-force passkey recovery under active MITM when a passkey is reused.

## Formalization Notes

- **Algorithm 1 line-232 pseudocode index discrepancy (`main.tex:232` vs. `main.tex:234`)**:
  In `consecutivebrute`, line 232 assigns `newlist[newcount] = i` (the loop index) rather than
  `newlist[newcount] = newlist[i]`, whereas line 234 prints `newlist[i]`. Theorem
  `Papers.arxiv_2101_09381.smLiteralLine232Step_drops_true_passkey` gives a concrete compiling
  counterexample (`cands = [3, 5]`, true passkey `5` dropped because index `1` is stored). Our
  main Algorithm 1 formalization (`smConsecutiveStep`, `smAlgorithm1`) uses the intended candidate
  retention `newlist[i]`. Similarly, `main.tex:210-211` writes `0..1000000` and `i ≤ 100000`
  (whereas `100000` already has 6 digits and valid 6-digit passkeys lie in `0 ≤ r < 1000000`,
  modeled by `Passkey := Fin 1000000`).
- **Two-time pad vs. single-direction / disjoint-pad OTP (§8 `main.tex:265`, §9 `main.tex:277,280`)**:
  As proved in `literalTwoTimePad_not_perfectlySecret` and `literalTwoTimePad_dist_eq_one`,
  reusing `r'[i]` for both directions breaks perfect secrecy. By contrast, single-direction masking
  is exact OTP (`singleDirMask_perfectlySecret`, `tenRoundSingleDirMaskScheme_perfectlySecret`),
  and assigning disjoint bytes `2*i` (A) and `2*i + 1` (B) restores bidirectional 10-round OTP
  perfect secrecy (`repairedBidirectionalMaskScheme_perfectlySecret`) while fitting within 20 of
  the 32 bytes of `r'`.
- **Passive vs. active security boundary (§9 `main.tex:272-284`)**:
  Against a *passive* eavesdropper who does not know the ECDH `DHKey`, modeling `f2` as a PRF
  genuinely yields passive passkey hiding: `passive_enhanced_prf_security_bound` bounds any
  passive distinguisher's advantage between two passkeys by the sum of two 1-query PRF advantages
  (`Cslib.Crypto.PRF.advantage`). Against an *active* MITM who shares `DHKey_A` with Device A,
  however, `mitmEnhanced_literal_breaks_in_24_sessions` and
  `mitmEnhanced_repaired_still_breaks_in_24_sessions` show that offline brute-force recovery still
  succeeds. Moreover, `enhanced_single_device_blind_guess_prob` notes that reducing 20 rounds to
  10 raises a single-device Phase-2 blind guessing success probability from `2^-20 = 1/1048576` to
  `2^-10 = 1/1024` (`> 10^-6`).
- **Storage and "in half" arithmetic notes (§10.2 `main.tex:298,306,308`)**:
  Section 10.2 (`main.tex:298`) states that the Enhanced protocol adds two storage variables —
  the 256-bit hash `r'` and the 8-bit integer `n'` — while `main.tex:306` reports total storage
  as `468` or `532` bits (`212 + 256 = 468`, `276 + 256 = 532`, omitting the 8 bits for `n'`,
  which give `476` or `540` bits). Both totals are formalized in `enhancedCost_eval_paper` and
  `enhancedCost_eval_withPos`. In `main.tex:308`, the informal summary *"reduces the computation
  cost as well as the communication cost in half"* corresponds to exact values `42` vs. `80`
  hashes (`2 * 42 = 80 + 4`) and `5280` vs. `10240` bits (`2 * 5280 = 10240 + 320`), proved in
  `enhanced_reduces_costs`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2101_09381/Defs.lean) | Core carriers (`Passkey`, `Nonce`, `Commitment`, `Hash256`, `PosByte`, `ValidPos`), 32-byte `hashBlocksEquiv`, FIPS 198-1 `hmacF2`, `sspCommitScheme`, Original/SM/Enhanced protocol models, `multiSessionFilter` bounds, `ProtocolCostSpec` |
| [OriginalAndSM.lean](Papers/arxiv_2101_09381/OriginalAndSM.lean) | §2.1 `10^-6` guess probability, §5.2 Original completeness, §6 passive recovery & reuse MITM, §7 SM completeness, §7.1 Algorithm 1 soundness/monotonicity/recovery bound (`n = 8, k = 3`), line-232 counterexample |
| [EnhancedProtocol.lean](Papers/arxiv_2101_09381/EnhancedProtocol.lean) | §8 XOR recovery & 10-round completeness (literal and disjoint-pad), §9 single-direction & repaired bidirectional OTP perfect secrecy, §9 ideal passive hiding & concrete PRF reduction, §10 cost evaluations |
| [SecurityRefutations.lean](Papers/arxiv_2101_09381/SecurityRefutations.lean) | Two-time pad disproof (`¬ PerfectlySecret`, `dist = 1`), literal step-12 `n'_b` break, active MITM 24-session recovery disproofs (literal and repaired), single-device `2^-10` online guessing comparison, `nonvacuity_all_protocols_and_hmacF2` |

## Upstream Declarations Reused

- **`Cslib.Crypto.Protocols.PerfectSecrecy`**: `EncScheme`, `EncScheme.ofPure`,
  `EncScheme.ciphertextDist`, `EncScheme.PerfectlySecret`,
  `EncScheme.perfectlySecret_iff_ciphertextIndist`, `EncScheme.perfectlySecret_keySpace_ge`,
  `otp`, `otp_perfectlySecret`.
- **`Cslib.Crypto.Protocols.Commitment`**: `Scheme`, `Scheme.Accepts`, `Scheme.PerfectlyBinding`.
- **`Cslib.Probability.PMF` & `Cslib.Probability.StatisticalDistance`**: `uniformOfFintype`,
  `uniformOfFintype_apply`, `uniformOfFintype_map_equiv`, `uniformOfFintype_prod`,
  `posteriorDist`, `posteriorDist_eq_prior_of_outputIndist`, `dist`,
  `dist_eq_one_of_disjoint_support`.
- **`CslibFrontier.Crypto.Primitives.Hash.HMAC`**: `Cslib.Crypto.HMAC.hmacSHA256`,
  `Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes`.
- **`CslibFrontier.Crypto.Primitives.PRF.Finite` & `CslibFrontier.Crypto.Game`**:
  `PRF.Adversary`, `PRF.realExperiment`, `PRF.idealExperiment`, `PRF.advantage`, `Game`,
  `Game.advantage`.
- **`CslibFrontier.Probability.Product` & `CslibFrontier.Probability.PMF.Bind`**: `pi`,
  `pi_apply`, `pi_uniformOfFintype`, `pi_map`, `pi_map_eval`, `bind_apply_le_on_support`.
