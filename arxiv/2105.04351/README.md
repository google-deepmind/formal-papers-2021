# Attacks on a Privacy-Preserving Publish-Subscribe System and a Ride-Hailing Service

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Srinivas Vivek, *"Attacks on a Privacy-Preserving
Publish-Subscribe System and a Ride-Hailing Service"* (`arXiv:2105.04351`), verified entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Attacks on a Privacy-Preserving Publish-Subscribe System and a Ride-Hailing Service*
- **Author(s)**: Srinivas Vivek
- **Copyright**: Copyright © 2021 Srinivas Vivek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.04351 (`arXiv:2105.04351v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Formalized Results

All declarations live in `namespace Papers.arxiv_2105_04351`, exported via
`Papers/arxiv_2105_04351.lean`, with computable attack algorithms and explicit algebraic proofs.

### 1. Modified Paillier Cryptanalysis (`Papers/arxiv_2105_04351/ModifiedPaillier.lean`)

Formalizes Section 2 (`sec:modified`, `main.tex:183-305`):

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Key generation (`L194-222`, `eq:l`, `eq:mu`) | `ModifiedPaillierPublicKey`, `ModifiedPaillierKeyPair`, `paillierL`, `ModifiedPaillierKeyPair.mu`, `ModifiedPaillierKeyPair.N_dvd_orderOf_gP` |
| Encryption & Decryption (`L223-236`, `eq:enc`, `eq:dec`) | `ModifiedPaillierKeyPair.encrypt`, `decrypt`, `decrypt_encrypt`, `encrypt_intCast` |
| Additive homomorphism (`L248-255`) | `encrypt_add`, `encrypt_mul_nat`, `encrypt_mul_int`, `encrypt_neg` |
| Lemma 1 (`lem:det`, `L265-275`) | `rand_pow_mul_lambda_eq_one`, `encrypt_eq_gP_pow_lambda_pow`, `lemma_det` |
| Lemma 2 (`lem:gpl`, `L278-291`) | `paillierL_gP_pow_lambda_bounds`, `lemma_gpl_val`, `lemma_gpl`, `gP_pow_lambda_eq_forgeBase` |
| Corollary 1 (`cor:encm`, `L293-296`) | `forgeBase`, `forge`, `cor_encm`, `cor_encm_zmod`, `decrypt_forge` |

### 2. Attack on PP-CA-PSS (`Papers/arxiv_2105_04351/CAPSS.lean`)

Formalizes Section 3 (`sec:capss`, `main.tex:307-481`):

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Context & registration (`L338-385`) | `CAPSSContext`, `SubscriberParams`, `PublisherParams`, `CAPSSContext.registerSubscriber`, `CAPSSContext.registerPublisher`, `subscriberRecoverR`, `subscriberRecoverR_eq` |
| Notifications, subscriptions & matching (`L386-434`, `eq:not`, `eq:sub`, `eq:randdiff`) | `CAPSSContext.blindNotification`, `CAPSSContext.blindNotification_eq`, `CAPSSContext.blindSubscription`, `CAPSSContext.blindSubscription_eq`, `brokerMatchDiff`, `brokerMatchDiff_eq`, `brokerMatch_decide_iff` |
| Lemma 3 (`lem:blind`, `L447-460`) | `recoverInvBlindFromSubscriber`, `recoverBlindFromSubscriber`, `recoverBlindFromPublisher`, `lemma_inv_blind_subscriber`, `lemma_blind_subscriber`, `lemma_blind_publisher` |
| Corollary 2 (`cor:broker`, `L463-470`) | `brokerDecryptSubscription`, `brokerRecoverSubscription`, `brokerRecoverSubscriptionNat`, `cor_broker_decrypt`, `cor_broker`, `cor_broker_bounded_nat`, `cor_broker_of_lt_min_primes` |
| Sharpness counterexamples for `r_i` | `capss_r_eq_zero_collision`, `capss_nonunit_r_collision` |

### 3. Attack on lpRide (`Papers/arxiv_2105_04351/LpRide.lean`)

Formalizes Section 4 (`sec:lpride`, `main.tex:483-716`):

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| System init, keys, requests, updates & matching (`L513-656`, `eq:pklpr`, `eq:sku`, `eq:skt`, `eq:chatrp`–`eq:chattm`) | `LpRidePublicKey`, `LpRideSystem`, `RiderSecretKey`, `TaxiSecretKey`, `RideRequest`, `TaxiUpdate`, `LpRideSystem.riderKeyGen`, `LpRideSystem.taxiKeyGen`, `reqGen`, `taxiUpdate`, `reqGen_cPlus_eq`, `reqGen_cMinus_eq`, `taxiUpdate_cPlus_eq`, `taxiUpdate_cMinus_eq`, `matchPos_eq`, `matchNeg_eq` |
| Lemma 4 (`lem:skid`, `L665-689`) | `lemma_skid_riders_identical`, `lemma_skid_taxis_identical`, `recoverEpsBlindFromRider`, `recoverXiBlindFromRider`, `recoverTaxiKeyFromRider`, `recoverEpsBlindFromTaxi`, `recoverXiBlindFromTaxi`, `recoverRiderKeyFromTaxi`, `lemma_skid_recover_blinds_from_rider`, `lemma_skid_recover_taxi_from_rider`, `lemma_skid_recover_blinds_from_taxi`, `lemma_skid_recover_rider_from_taxi` |
| Lemma 5 (`lem:locr`, `L694-707`) | `recoverRiderLocFromRider`, `recoverRiderLocFromRiderViaMinus`, `recoverRiderLocFromTaxi`, `recoverRiderLocFromTaxiViaMinus`, `lemma_locr_from_rider`, `lemma_locr_from_rider_nat`, `lemma_locr_from_taxi`, `lemma_locr_from_taxi_nat` |
| Remark 1 (`rem:n`, `L536-541`) | `GenLpRideSystem`, `GenRiderSecretKey`, `GenTaxiSecretKey`, `GenRideRequest`, `remark_n_riders_identical`, `remark_n_taxis_identical`, `remark_n_recover_taxi_from_rider`, `remark_n_recover_rider_from_taxi`, `remark_n_recover_loc_from_rider`, `remark_n_recover_loc_from_taxi` |
| Remark 2 (`L710-715`) | `remark_rsp_disguised_as_rider`, `remark_rsp_disguised_as_taxi`, `forgeBase_mem_zpowers_of_coprime`, `remark_rsp_noncolluding_shift_invariance` |

### 4. Concrete Non-Vacuity Witnesses (`Papers/arxiv_2105_04351/Witnesses.lean`)

Provides concrete, non-degenerate intended-domain instantiations (`witnessKeyPair35` with
`p = 5, q = 7, N = 35, λ = 12, g_p = 2 ≠ 1 + N`, blinding base `g = 3`, and `witnessKeyPair15`
with `p = 3, q = 5, N = 15`) jointly inhabiting all headline theorems across Sections 2–4:
`witness_modified_paillier`, `witness_capss`, and `witness_lpride`.

## Upstream Reuse

This formalization directly reuses upstream declarations from `Mathlib` and `CslibFrontier`:

- `Mathlib.NumberTheory.ArithmeticFunction.Carmichael`: `ArithmeticFunction.carmichael`,
  `carmichael_mul`, `carmichael_of_prime`, `carmichael_pow_of_prime_ne_two`,
  `carmichael_two_pow_of_le_two`, and `pow_carmichael`.
- `CslibFrontier.Crypto.Computational.Paillier.Algebra` and
  `CslibFrontier.Foundations.Data.ZMod.SquareModulus`: `Cslib.Crypto.Paillier.logOneAdd`,
  `logOneAdd_one_add_natCast_mul`, `oneAddUnit`, `coe_oneAddUnit`, `oneAddUnit_pow_mod`,
  `liftUnit`, `ZMod.one_add_natCast_pow`, `ZMod.one_add_natCast_pow_self`, and
  `ZMod.orderOf_one_add_natCast`.

## Formalization Notes

- **Clarified invertibility / non-zero condition on `r_i` in Corollary 2 (`cor:broker`,
  `main.tex:343`, `main.tex:463-470`, `arXiv:2105.04351`):** In Section 3.1 (`main.tex:343`), the
  context parameter `r_i` is sampled from `ℤ_{N_i}` rather than `ℤ_{N_i}^*`. Without further
  restriction on `r_i`, unmasking and decrypting `x'` unconditionally recovers `-r_i * x` in
  `ZMod N_i` (`Papers.arxiv_2105_04351.cor_broker_decrypt`). Recovering `x` itself from
  `-r_i * x mod N_i` requires `r_i ≠ 0` (and `IsUnit r_i` when `x` ranges over all of
  `ZMod N_i`):
  - When `r_i = 0`, all subscriptions yield the identical blinded ciphertext `g^(-t_i) * E'(0)`
    (`Papers.arxiv_2105_04351.capss_r_eq_zero_collision`, distinguishing `0 ≠ 1` is
    impossible).
  - When `r_i = p` in `ZMod (p * q)` (a nonzero non-unit), the distinct subscriptions `0` and
    `q` in `ZMod (p * q)` produce identical blinded ciphertexts
    (`Papers.arxiv_2105_04351.capss_nonunit_r_collision`). Both counterexamples are concretely
    instantiated on `N = 35` in `Papers.arxiv_2105_04351.witness_capss`.
  - Both sharp repairs are proved: exact recovery of any `x ∈ ZMod N_i` whenever `IsUnit r_i`
    (`Papers.arxiv_2105_04351.cor_broker`, which holds with overwhelming probability
    `1 - (p + q - 1)/(p * q)` for random `r_i ∈ ℤ_{N_i}`), and exact natural-number recovery of
    any bounded subscription `x < N_i / gcd(r_i.val, N_i)` — in particular every
    `x < min p q` — for every `r_i ≠ 0`
    (`Papers.arxiv_2105_04351.cor_broker_bounded_nat`,
    `Papers.arxiv_2105_04351.cor_broker_of_lt_min_primes`).
- **Blinding-factor inverses and prime generality:** Negative exponents `g^(-t_i)`,
  `g^(-ε_i)`, and `g^(-ξ_i)` (`main.tex:363`, `551-552`, `422`, `649`) are modeled as the
  multiplicative inverses `(g ^ t_i.val)⁻¹`, `(g ^ ε_i.val)⁻¹`, and `(g ^ ξ_i.val)⁻¹` in
  `(ZMod (N ^ 2))ˣ`, matching the cancellation stated in `main.tex:422` and `main.tex:649`.
  `carmichael_prime_sq` and `ModifiedPaillierKeyPair` hold for all distinct primes `p ≠ q`
  (including `p = 2`), with no extra bit-length or parity assumptions.
