# AEAD Modes for ZUC Family Stream Ciphers (`arXiv:2111.05117`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *AEAD Modes for ZUC Family Stream Ciphers* by Hongli Li,
Yonghui Wang, Yongbiao Ma, Wenyi Jia, and Liang Bai (`arXiv:2111.05117`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom
axioms.

All sound constructions and security bounds of the paper — the explicit GCM field `GF(2^{128})`,
Section 2.2 Definitions 1–8, `ZUC-GXM` correctness and **Theorem 1** (privacy and authenticity),
literal single-key `ZUC-MUR` correctness, **Lemma 2** (`TagG` PRF security), **Lemma 3** (`Enc`
privacy), and Section 5 `DeriveKey` — are formalized in full. Under the paper's literal
single-key specification `K₁ = K₂ = K` (`main.tex:404, 408-447, 504`), **Lemma 1**,
**Theorem 2**, and **Theorem 3** (privacy (a), privacy (b), and authenticity) are formally refuted
by compiling counterexamples on standard Lean axioms (`ZucMurRefutations.lean`), and the repaired
two-independent-key `ZUC-MUR` composition (`K₁, K₂` independent) is formalized with **Two-Key
Lemma 1** and **Two-Key Theorem 2** (`ZucMurTwoKey.lean`).

## Source & Attribution

- **Title**: *AEAD Modes for ZUC Family Stream Ciphers*
- **Author(s)**: Hongli Li, Yonghui Wang, Yongbiao Ma, Wenyi Jia, Liang Bai
- **Copyright**: Copyright © 2021 Hongli Li, Yonghui Wang, Yongbiao Ma, Wenyi Jia, Liang Bai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05117 (`arXiv:2111.05117v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Cross-component IV collision in single-key `ZUC-MUR` (`main.tex:404, 408-447, 504`, `arXiv:2111.05117`)**:
   In Section 4.2 (`main.tex:404`) and before Lemma 1 (`main.tex:504`), the preprint sets
   `K₁ = K₂ = K` for both the tag-generation call `Tag ← ZUC_τ(Conv(Y) ⊕ N, K)` and the encryption
   call `Z ← ZUC_{|P|}(Conv(Tag) ⊕ N, K)`, remarking that the probability of `IV₁ = IV₂` is
   negligible. Two concrete issues arise under this shared key, and their standing-hypothesis
   non-vacuity on the concrete `GCMField` carrier is witnessed for both ZUC-128 and ZUC-256 by
   `Papers.arxiv_2111_05117.zucMur_refutations_nonvacuous_zuc128` and
   `Papers.arxiv_2111_05117.zucMur_refutations_nonvacuous_zuc256`:
   - **Adaptive cross-query IV collision (forging with probability `1`)**: Because
     `GHASH_H(ε, ε) = 0^{128}` (`Papers.arxiv_2111_05117.zucGhash_nil_nil`) for every key `H`,
     the adversary `Papers.arxiv_2111_05117.murForgeAdversary`
     (`q_E = 1, q_D = 1, σ_E = τ, σ_D = 0, L = 2`) queries `Enc(0^v, ε, 0^τ)` to obtain
     `(C₁, T₁)` with `C₁ = ZUC_τ(Conv(T₁), K)`, and then submits the strictly fresh decryption
     query `Dec(Conv(T₁), ε, ε, C₁)` (`|ε| = 0 ≠ τ = |C₁|`). Decryption computes
     `IV₂ = Conv(GHASH_H(ε, ε)) ⊕ Conv(T₁) = Conv(T₁)` and therefore `Tag' = ZUC_τ(Conv(T₁), K) = C₁`,
     accepting `some ε` with probability `1` for every keystream generator `ZUC` and every key
     `(H, K)` (`Papers.arxiv_2111_05117.zucMur_singleKey_forge_dec_eq_some`,
     `Papers.arxiv_2111_05117.zucMur_singleKey_mrAeadAdvantage_eq_one`,
     `Papers.arxiv_2111_05117.zucMur_singleKey_naeadAuthAdvantage_eq_one`). Against ideal `ZUC`
     (`Adv^{prf}_{ZUC} = 0`), `Papers.arxiv_2111_05117.murForgeAdversary` satisfies
     `IsMrAeadValid` and `IsCcaNonceRespecting`, negating:
     - **Lemma 1** (`main.tex:506-509`, `arXiv:2111_05117`): negated by
       `Papers.arxiv_2111_05117.lemma1_zucMur_singleKey_refuted`, since `mrAeadAdvantage = 1`
       whereas our verified Lemma 2 and Lemma 3 force
       `Adv^{prf}_{TagG}(A₁) + Adv^{priv}_{Enc}(A₂) + 1/2^τ ≤ L/2^{128} + 2/2^τ < 1` for all
       `A₁, A₂` making at most `2` queries.
     - **Theorem 2** (`main.tex:463-473`, `arXiv:2111_05117`): negated by
       `Papers.arxiv_2111_05117.theorem2_zucMur_singleKey_refuted`, since
       `mrAeadAdvantage = 1 > L/2^{128} + 1/2^τ`.
     - **Theorem 3 (Authenticity)** (`main.tex:605-614`, `arXiv:2111_05117`): negated by
       `Papers.arxiv_2111_05117.theorem3_zucMur_singleKey_authenticity_refuted`, since
       `naeadAuthAdvantage = 1 > L/2^τ`.
   - **Intra-query IV collision on a single encryption query (`C = Tag` bias)**: On a single
     encryption query `(N, ε, 0^τ)` — fixed `N = 0^v` via
     `Papers.arxiv_2111_05117.murSingleQueryPrivacyAdversary` (`q_E = 1, σ_E = τ, L = 2`,
     satisfying `IsNonceRespecting` and `IsLowBitsNonceRespecting`) or uniformly random
     `N ←$ {0,1}^v` via `Papers.arxiv_2111_05117.murRandNoncePrivacyAdversary` (`q_E = 1`,
     `C(1, 2) = 0`) — `Y = GHASH_H(ε, 0^τ)` is uniformly distributed on `{0,1}^{128}`
     (`Papers.arxiv_2111_05117.map_uniform_zucGhash_nil_zeros`), and the nonce `N` cancels in
     `IV₁ ⊕ IV₂ = Conv(Tag) ⊕ Conv(Y)`. Hence `IV₁ = IV₂` holds with exact probability `2^{-128}`
     for every `N`, forcing `C = Tag` whenever it occurs and yielding an exact privacy advantage of
     `(1 - 2^{-τ}) / 2^{128} > 0 = Adv^{prf}_{ZUC}(1, τ)` under ideal `ZUC`
     (`Papers.arxiv_2111_05117.zucMur_singleKey_singleQuery_priv_eq`,
     `Papers.arxiv_2111_05117.zucMur_singleKey_randNonce_priv_eq`). Because the bounds stated in
     Theorem 3(a) (`main.tex:590-596`, `main.tex:594`) and Theorem 3(b) (`main.tex:598-603`,
     `main.tex:600`) contain no `2^{-128}` collision term and evaluate to `0` for `q_E = 1` under
     ideal `ZUC`, both literal statements are negated (`Papers.arxiv_2111_05117.theorem3a_zucMur_singleKey_privacy_refuted`,
     `Papers.arxiv_2111_05117.theorem3b_zucMur_singleKey_randNonce_privacy_refuted`).
   - **Downstream results not formalized & repaired two-independent-key composition**: Literal
     single-key proofs of Lemma 1, Theorem 2, Theorem 3(a), Theorem 3(b), and Theorem 3
     (Authenticity) depend on the single-key `K₁ = K₂ = K` specification and are not formalized.
     Instead, `ZucMurTwoKey.lean` formalizes the repaired two-independent-key variant (`K₁, K₂`
     independent, matching the SIV/NSIV framework), eliminating both collisions and proving
     `Papers.arxiv_2111_05117.lemma1_zucMurTwoKey` and
     `Papers.arxiv_2111_05117.theorem2_zucMurTwoKey` (witnessed on `GCMField` by
     `Papers.arxiv_2111_05117.zucMurTwoKey_nonvacuous_zuc256`).

## Module & Declaration Map

| Module | Source section (`main.tex`) | Key declarations (`Papers.arxiv_2111_05117.*`) |
| :--- | :--- | :--- |
| `GCMField.lean` | §2.1 (`103–113`), §3.3 (`229–238`) | `gcmPoly`, `irreducible_gcmPoly`, `GCMField`, `gcmBitEquiv`, `msb`, `conv`, `takeBits`, `xorList`, `zucGhash`, `isDeltaUniversalHash_zucGhash`, `prob_msb_zucGhash_xor_le`, `map_uniform_zucGhash_nil_zeros` |
| `Defs.lean` | §2.2 Defs 1–8 (`117–174`), §5 (`620–638`) | `Func`, `Perm`, `urf`, `cpaAdvantage`, `prfAdvantage`, `StreamKeyGen`, `streamPrfAdvantage`, `streamPrfMaxAdvantage`, `prgAdvantage`, `ccaAdvantage`, `EncQuery`, `DecQuery`, `IsNonceRespecting`, `IsLowBitsNonceRespecting`, `IsCcaNonceRespecting`, `IsMrAeadValid`, `IsEncBounded`, `IsCcaBounded`, `naeadPrivAdvantage`, `naeadAuthAdvantage`, `mrAeadAdvantage`, `IsAXUHash`, `deriveKey`, `deriveKey_indistinguishable_uniform` |
| `ZucGxm.lean` | §3 (`187–369`), Theorem 1 | `zucGxmEnc`, `zucGxmDec`, `zucGxm_correct`, `gxmPrivReduction`, `theorem1_zucGxm_privacy` (with total ZUC keystream length `σ + 128 * q` per `main.tex:222, 299`), `gxmAuthReduction`, `theorem1_zucGxm_authenticity` |
| `ZucMur.lean` | §4.2–4.3 (`402–575`), Lemmas 2–3 | `zucMurEnc`, `zucMurDec`, `zucMur_correct`, `tagGHash`, `tagG`, `isUniversalHash_tagGHash`, `lemma2_tagG_prf`, `murEncRealGame`, `murEncPrivAdvantage`, `lemma3_enc_privacy` |
| `ZucMurRefutations.lean` | §4.3 (`463–509, 590–614`) | `murForgeAdversary`, `murSingleQueryPrivacyAdversary`, `murRandNoncePrivacyAdversary`, `zucMur_singleKey_mrAeadAdvantage_eq_one`, `zucMur_singleKey_naeadAuthAdvantage_eq_one`, `theorem2_zucMur_singleKey_refuted`, `lemma1_zucMur_singleKey_refuted`, `theorem3_zucMur_singleKey_authenticity_refuted`, `theorem3a_zucMur_singleKey_privacy_refuted`, `theorem3b_zucMur_singleKey_randNonce_privacy_refuted`, `zucMur_refutations_nonvacuous_zuc128`, `zucMur_refutations_nonvacuous_zuc256`, `zucGxm_nonvacuous_zuc256` |
| `ZucMurTwoKey.lean` | Repaired two-key §4.3 | `zucMurTwoKeyEnc`, `zucMurTwoKeyDec`, `zucMurTwoKey_correct`, `twoKeyTagGReduction`, `twoKeyEncReduction`, `lemma1_zucMurTwoKey`, `theorem2_zucMurTwoKey`, `zucMurTwoKey_nonvacuous_zuc256` |

## Upstream `Cslib` & `CslibFrontier` Declarations Reused

- `Cslib.BitString`, `Cslib.BitString.zeroExtend`, `Cslib.BitString.fstBits`, `Cslib.BitString.sndBits`
- `Cslib.Crypto.ghashBits`, `Cslib.Crypto.gcmHashInput`, `Cslib.Crypto.isDeltaUniversalHash_ghashBits_gcmHashInput`
- `Cslib.Crypto.Game`, `Cslib.Crypto.Game.advantage`, `Cslib.Crypto.Game.advantage_triangle`
- `Cslib.Crypto.PRF.Adversary`, `Cslib.Crypto.PRF.advantage`, `Cslib.Crypto.PRF.hashThenPRF`, `Cslib.Crypto.PRF.advantage_hashThenPRF_le`
- `Cslib.Crypto.PRG.Generator`, `Cslib.Crypto.PRG.Generator.advantage`
- `Cslib.ProbComp`, `Cslib.ProbOracleComp`, `Cslib.OracleComp.IsCostBounded`, `Cslib.ProbOracleComp.IsQueryBounded`, `Cslib.ProbOracleComp.IdenticalUntilBad`, `Cslib.ProbOracleComp.toOuterMeasure_bad_choose_two_le`, `Cslib.OracleComp.withBadFlag`
- `Cslib.Probability.IsDeltaUniversalHash`, `Cslib.Probability.IsUniversalHash`, `Cslib.Probability.PMF.uniformOfFintype_prod`, `Cslib.Probability.PMF.uniformOfFintype_map_equiv`, `Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding`
