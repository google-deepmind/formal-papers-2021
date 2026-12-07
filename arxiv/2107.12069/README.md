# Filling the Tax Gap via Programmable Money (`arXiv:2107.12069`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dimitris Karakostas and Aggelos Kiayias, *Filling the Tax Gap via Programmable Money* (`arXiv:2107.12069`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Filling the Tax Gap via Programmable Money*
- **Author(s)**: Dimitris Karakostas, Aggelos Kiayias
- **Copyright**: Copyright © 2021 Dimitris Karakostas, Aggelos Kiayias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.12069 (`arXiv:2107.12069v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes both tax-auditing mechanisms introduced in `arXiv:2107.12069`, reusing `Mathlib` algebra/group theory and `CslibFrontier` signature-scheme, Sigma-protocol, interactive-reduction, Fiat–Shamir NIZK, and `PrimeOrderGroupFamily` computational abstractions:

1. **Tax Auditable Distributed Ledger (`Section 1.1`, `Section 2`, $\mathcal{L}^t$)**: models certified addresses $\langle \alpha, \sigma \rangle$, unfreezing transaction validity, taxation periods ($d = 52560$ blocks), multi-authority federations, authority key rotation, and declared asset accounting $\Theta_{\mathcal{U}} = \sum_{i=1}^n \mathsf{bal}(\alpha_{\mathcal{U}}[i])$ on top of `Cslib.Crypto.Signature.Scheme`.
2. **Provisions Proof-of-Assets Extension (`Section 3`, Lemmas 1 and 2)**: models prime-order multiplicative group exponentiation, Pedersen balance and ownership commitments (`eq:balance-commit`, `eq:ownership-commit`), homomorphic aggregation $Z_\Theta = \prod_{i=1}^n p_i = g^\Theta h^v$, unconditional perfect hiding, and discrete-logarithm binding reductions, then formalizes both Sigma protocols $\mathcal{P}_{asset}$ (Figure 1, Lemma 1) and $\mathcal{P}_{address}$ (Figure 2, Lemma 2) on `Cslib.Crypto.Protocols.SigmaProtocol`:
   - Completeness, 2-special soundness with explicit deterministic extractors, and exact special honest-verifier zero knowledge (plus uniform-challenge conversation indistinguishability).
   - Plain-model interactive completeness, soundness ($1/q$), and $0$-error HVZK via `CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive`.
   - Random-oracle Fiat–Shamir NIZK completeness, adaptive zero-knowledge bounds, and proof-of-knowledge / soundness bounds (`main.tex:462-464`) via `CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK`.
   - Uniform strict-PPT computational instantiation over `Cslib.Crypto.PrimeOrderGroupFamily`, giving polynomial-time verification, polynomial-time special soundness, strict-PPT rewinding proof-of-knowledge extraction, and computational special HVZK for both Lemma 1 and Lemma 2.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2107_12069.lean` | Public umbrella re-exporting all five formalization modules. |
| `Papers/arxiv_2107_12069/TaxAuditableLedger.lean` | Section 1.1 & Section 2: certified addresses, unfreezing validity, key rotation, authority federations, asset accounting, and non-vacuity witness. |
| `Papers/arxiv_2107_12069/ProvisionsDefs.lean` | Section 3 setup: prime-order `gpow`, Provisions commitments (`eq:balance-commit`, `eq:ownership-commit`), homomorphic aggregation, perfect hiding, DL binding reductions, and base multiplicative Schnorr protocol. |
| `Papers/arxiv_2107_12069/AssetDeclaration.lean` | Figure 1 & Lemma 1 (`thm:tax-auth-proto`): `\mathcal{P}_{asset}` completeness, 2-special soundness, exact special HVZK, interactive & Fiat–Shamir NIZK security, DL binding, and concrete witness. |
| `Papers/arxiv_2107_12069/AddressVerification.lean` | Figure 2 & Lemma 2 (`thm:user-proto`): `\mathcal{P}_{address}` completeness, 2-special soundness, exact special HVZK, two-condition payer audit, interactive & Fiat–Shamir NIZK security, DL binding, and concrete witness. |
| `Papers/arxiv_2107_12069/ComputationalSecurity.lean` | Strict-PPT computational instantiation of `\mathcal{P}_{asset}` and `\mathcal{P}_{address}` over `Cslib.Crypto.PrimeOrderGroupFamily`. |

## Correspondence with `arXiv:2107.12069`

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2107_12069` |
| :--- | :--- |
| Section 1.1 & Section 2 (`sec:taxation`, `sec:taxchain`, `L145-338`) | `CertifiedAddress`, `LedgerTransaction`, `TaxAuditingSchedule`, `bitcoinTaxSchedule`, `IsValidCertifiedAddress`, `IsValidUnfreezingTx`, `IsValidKeyUpdate`, `IsValidFederationUnfreezingTx`, `declaredTaxpayerAssets`, `isValidCertifiedAddress_of_sign`, `not_isValidUnfreezingTx_standard`, `unfreezingTx_registered_or_forgery`, `taxAuditableLedger_nonvacuity` |
| Provisions commitments (`eq:balance-commit`, `eq:ownership-commit`, `L366-388`) | `balanceBaseCommitment`, `balanceCommitment`, `balanceCommitment_eq`, `ownershipCommitment`, `ownershipCommitment_eq`, `totalAssets`, `aggregateCommitment`, `aggregateBlinding`, `aggregateCommitment_eq`, `balanceCommitment_uniform`, `ownershipCommitment_uniform`, `dlog_of_double_asset_opening`, `dlog_of_unowned_balance_opening`, `dlog_of_unowned_ownership_opening` |
| Figure 1 & Lemma 1 (`fig:taxation_auth_proto`, `thm:tax-auth-proto`, `L394-415`) | `AssetStatement`, `AssetRelation`, `assetDeclarationProtocol`, `assetDeclaration_accepts_iff`, `assetDeclaration_complete`, `assetDeclaration_specialSoundness`, `assetDeclaration_specialHVZK`, `assetDeclaration_honestVerifier_conversation_eq`, `lemma_tax_auth_proto`, `lemma_tax_auth_proto_provisions`, `assetDeclaration_honest_provisions_accepts`, `assetDeclaration_dlog_of_false_declaration`, `assetDeclaration_interactive_complete`, `assetDeclaration_interactive_sound`, `assetDeclaration_interactive_hvzk`, `assetDeclaration_nonvacuity` |
| Figure 2 & Lemma 2 (`fig:taxation_verification_proto`, `thm:user-proto`, `L438-460`) | `AddressStatement`, `AddressRelation`, `addressVerificationProtocol`, `addressVerification_accepts_iff`, `addressVerification_complete`, `addressVerification_specialSoundness`, `addressVerification_specialHVZK`, `addressVerification_honestVerifier_conversation_eq`, `lemma_user_proto`, `PayerAddressAuditAccepted`, `addressVerification_honest_provisions_accepts`, `addressVerification_dlog_of_unowned_balance`, `addressVerification_dlog_of_unowned_ownership`, `addressVerification_interactive_complete`, `addressVerification_interactive_sound`, `addressVerification_interactive_hvzk`, `addressVerification_nonvacuity` |
| Fiat–Shamir NIZK remark (`L462-464`) | `assetDeclaration_unpredictableCommitments`, `assetDeclaration_fiatShamirNIZK_complete`, `assetDeclaration_fiatShamirNIZK_zk_bound`, `assetDeclaration_fiatShamirNIZK_pok_bound`, `assetDeclaration_fiatShamirNIZK_soundness_of_false`, `addressVerification_unpredictableCommitments`, `addressVerification_fiatShamirNIZK_complete`, `addressVerification_fiatShamirNIZK_zk_bound`, `addressVerification_fiatShamirNIZK_pok_bound`, `addressVerification_fiatShamirNIZK_soundness_of_false` |
| Strict-PPT computational security (Lemmas 1 & 2 over `PrimeOrderGroupFamily`) | `assetFamily`, `assetFamily_complete`, `assetFamily_efficientVerifier`, `assetFamily_efficientSpecialSoundness`, `assetFamily_efficientSpecialHVZK`, `assetFamily_computationalSpecialHVZK`, `assetFamily_proofOfKnowledge`, `addressFamily`, `addressFamily_complete`, `addressFamily_efficientVerifier`, `addressFamily_efficientSpecialSoundness`, `addressFamily_efficientSpecialHVZK`, `addressFamily_computationalSpecialHVZK`, `addressFamily_proofOfKnowledge` |

## Conventions

- **Group notation**: `ProvisionsDefs`, `AssetDeclaration`, and `AddressVerification` use multiplicative notation (`gpow x a = x ^ a.val`) matching `main.tex` over any finite commutative group `G` of prime order `q` (and `mul_comm_of_prime_card` proves commutativity automatically for any finite group of prime order). `ComputationalSecurity` instantiates the same protocols in `CslibFrontier`'s additive `PrimeOrderGroupFamily` interface.
- **Figure 2 inputs**: The box header of Figure 2 (`main.tex:439, 443`) omits `g`, `p_i`, and `v_i`, whereas Steps 3–4 (`main.tex:449, 451`) and Lemma 2 (`main.tex:456-459`) explicitly include `g, h, y_i, l_i, p_i, bal(y_i)` and witness `(t_i, v_i)`; `AddressStatement` and `addressVerificationProtocol` follow Steps 3–4 and Lemma 2 directly.
- **Generator hypothesis**: Completeness, 2-special soundness, and exact special HVZK in Lemmas 1 and 2 hold for arbitrary `g, h : G` (strictly generalizing the generator hypothesis); Pedersen perfect hiding (`balanceCommitment_uniform`, `ownershipCommitment_uniform`) and Fiat–Shamir commitment unpredictability (`assetDeclaration_unpredictableCommitments`, `addressVerification_unpredictableCommitments`) explicitly require `h ≠ 1` (equivalent to `Subgroup.zpowers h = ⊤` by `isGenerator_iff_ne_one`).
