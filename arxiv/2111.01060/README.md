# Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and Deletions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of `arXiv:2111.01060v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and Deletions*
- **Author(s)**: Jeremiah Blocki, Kuan Cheng, Elena Grigorescu, Xin Li, Yu Zheng, Minshen Zhu
- **Copyright**: Copyright © 2021 Jeremiah Blocki, Kuan Cheng, Elena Grigorescu, Xin Li, Yu Zheng, Minshen Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.01060 (`arXiv:2111.01060v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, intermediate claim, lemma, proposition, theorem, and corollary in `arXiv:2111.01060v1` (Sections 1–6 and Appendices A–D) is formalized and proved under standard Lean axioms. All declarations live inside `namespace Papers.arxiv_2111_01060` and are exported through [`Papers/arxiv_2111_01060.lean`](Papers/arxiv_2111_01060/).

Joint satisfiability of the code, private-key, and channel definitions on non-degenerate intended-domain objects is verified unconditionally in `Counterexamples.lean` (`Papers.arxiv_2111_01060.isNonAdaptiveInsdelLDC_repCode_one`, `Papers.arxiv_2111_01060.isNonAdaptiveInsdelLCC_repCode`, `Papers.arxiv_2111_01060.isNonAdaptivePrivKeyInsdelLDCAtError_repPrivKeyScheme`, `Papers.arxiv_2111_01060.isNonAdaptiveChannelLDCOnAverage_repCode`) and `ClaimTenCounterexample.lean` (`Papers.arxiv_2111_01060.isNonAdaptiveInsdelLDC_fourBlockCode`).

## Module Map

| Module | Paper Section / Results |
| --- | --- |
| `Defs.lean` | Definitions 1–4 (`IsInsdelLDC`, `IsNonAdaptiveInsdelLDC`, `IsInsdelLCC`, `BoolChannel`, `IsChannelLDCOnAverage`, `PrivKeyScheme`, `IsPrivKeyInsdelLDCAtError`, `IsLinearEncoding`, `IsAffineEncoding`, `GapTuple`). |
| `Preliminaries.lean` | Section 2: Propositions 1–3 (`binEntropy2_half_add_le`, `fourier_decoding_bound`, `card_heavyBitSet_le`), Definition 5 (`stdGoodSet`, `stdHeavyBitSet`). |
| `DeletionMap.lean` | Section 2: Deletion preimages, oblivious deletion channels, and Lemma 1 (`prob_hit_goodSet_of_*`, `exists_key_hit_goodSet_of_privKey`). |
| `ProbBounds.lean` | Section 2: Lemma 2 (`compoundBinomMass_le`), independent deletion distributions, and Hoeffding tail bounds. |
| `TwoQueryErrorDist.lean` | Section 3: 2-query deletion distribution `twoQueryDelPMF` and Proposition 4 (`badDelProb_twoQueryDelPMF_le_of_ge`). |
| `TwoQueryGap.lean` | Section 3: Lemma 3, Item 1 (gap-expansion tail bound). |
| `TwoQueryDist.lean` | Section 3: Lemma 3, Item 2 (pair anti-concentration bound). |
| `TwoQueryAdaptive.lean` | Section 3: 2-query adaptive-to-non-adaptive reduction and private-key parameter bounds. |
| `TwoQueryClaim.lean` | Section 3: Claim 1 (`claim_fraction_of_*`). |
| `TwoQueryLinear.lean` | Section 3 & Section 1.1.1: Claims 2–5 and Theorem 1 (`twoQueryLinear_*`, public-key and private-key, adaptive and non-adaptive). |
| `TwoQueryGeneral.lean` | Section 3 & Section 1.1.1: Theorem 2 (`twoQueryGeneral_*`, public-key, private-key, and oblivious-channel settings). |
| `KatzTrevisan.lean` | Section 1.1.2: General-$q$ Katz–Trevisan adaptive-to-non-adaptive reduction (`isNonAdaptiveInsdelLDC_of_isInsdelLDC`, `isNonAdaptivePrivKey_of_privKey`, `isNonAdaptiveChannel_of_channel`). |
| `GeneralErrorDist.lean` | Section 4: Multi-layer deletion distribution `genDelPMF`, Proposition 5 (`genDelPMF_prob_card_inter_left_gt_le_exp`, `genDelStep12PMF_prob_card_gt_le_exp`, `genDelPMF_prob_card_gt_le_exp`), and Lemma 4 Item 1. |
| `ErrorDistInstances.lean` | Section 4: Claims 6–7, Lemma 4 Item 2, Corollary 4 (`oblDelPMF`), and Corollary 5 (`advDelPMF`). |
| `PrivateKeyBounds.lean` | Section 5 & Section 1.1.4: Claims 8–9, Theorem 3 Part 2 (private-key), and Theorem 5 (`strongLBChannel` and channel-on-average lower bounds). |
| `AdversarialBounds.lean` | Section 6: Claims 10–11 (`claim_beta_lb_of_isNonAdaptiveInsdelLDC`, `claim_beta_ub`), Theorem 3 Part 1, and Corollary 1 Part 1 (adversarial channels). |
| `MainCorollaries.lean` | Section 1.1.2: Query-budget monotonicity, combined Theorem 3, Corollary 1 (adaptive; declarations named `corollary3_*` / `adaptiveLB_*`), and Corollary 2 (super-constant query regimes and polynomial-length query lower bound; declarations named `corollary4_*`). |
| `DudleyVC.lean` | Appendix D: Binary VC-dimension and Lemma 6 (Dudley/Haussler-style packing bound). |
| `LCCLinearReduction.lean` | Appendix D: Theorem 7 (systematic linear/affine LCC-to-LDC reduction, public-key and private-key). |
| `LCCGeneralReduction.lean` | Section 1.1.3 & Appendix D: Lemma 5 and Theorem 4 (general injective LCC-to-LDC reduction). |
| `LCCCorollaries.lean` | Section 1.1.3: Corollary 3 (asymptotic lower bounds for linear, affine, and general injective insdel LCCs; declarations named `corollary5_*`). |
| `AppendixConstructions.lean` | Appendices A & B: Unary length-encoding note (`unaryLengthCode`) and 1-query private-key Hamming LDC construction (`privKeyOneQueryEnc`). |
| `HadamardTypeOne.lean` | Appendix C: Padded Hadamard codes for Type 1 errors, Claims 12–13, and Theorem 6. |
| `Counterexamples.lean` | Counterexamples for Proposition 5 and unguarded non-injective LCC-to-LDC reductions, plus intended-domain non-vacuity witnesses (`repCode`, `repPrivKeyScheme`). |
| `ClaimTenCounterexample.lean` | Counterexample for the truncated summation upper limit in Claim 10 (`fourBlockCode`, `claim_beta_lb_truncated_counterexample`). |

## Formalization Notes

1. **Proposition 5 (Section 4, `general-error.tex:22-27`, `arXiv:2111.01060v1`)**:
   In the multi-layer deletion distribution $\mathcal{D}(L, \mathbf{s}, \mathbf{h})$, Step 3 deletes an additional prefix of length $e_2 \in \{0, \dots, \lfloor \delta m / 4 \rfloor\}$ after producing $D_2$ (`general-error.tex:16-17`). Line 29 bounds $\Pr[|D_2| > m] \le \exp(-(1 - \delta)^2 m)$, whereas the full deletion set $D$ can exceed $D_2$ by up to $\lfloor \delta m / 4 \rfloor$ coordinates; for $\delta = 99/100 \in (0, 1)$, $L = 1$, $s_0 = 2m$, $h_0 = 1/4$, and all $m \ge 10^6$, the literal inequality $\Pr[|D| > m] \le \exp(-(1 - \delta)^2 m)$ fails (`Papers.arxiv_2111_01060.genDelPMF_prob_card_gt_counterexample`, `Papers.arxiv_2111_01060.genDelPMF_prob_card_gt_counterexample_million`). `GeneralErrorDist.lean` proves both $\Pr[|D_2| > m] \le \exp(-(1 - \delta)^2 m)$ for all $\delta \in [0, 1]$ (`Papers.arxiv_2111_01060.genDelStep12PMF_prob_card_gt_le_exp`) and $\Pr[|D| > m] \le \exp(-(1 - 5\delta/4)^2 m)$ for all $\delta \in [0, 4/5]$ (`Papers.arxiv_2111_01060.genDelPMF_prob_card_gt_le_exp`), which covers every nontrivial insdel LDC since $\delta < 1/2$ (`Papers.arxiv_2111_01060.IsInsdelLDC.delta_lt_half`).

2. **Claim 10 (Section 6, `nonlinear-general_adversarial.tex:16-19`, `arXiv:2111.01060v1`)**:
   The display in Claim 10 writes the upper summation index as $t = \lceil \log_c(2m) \rceil$ rather than $\lceil \log_2(2m) \rceil$, whereas the proof of Claim 10 (`nonlinear-general_adversarial.tex:52-60`) and its downstream applications in Claim 11 and Theorem 3 Part 1 (`nonlinear-general_adversarial.tex:67, 98`) sum over all dyadic bands $\tau \le \lceil \log_2(2m) \rceil$. For the explicit 4-block linear $(3, 1/64, 1/4)$-insdel LDC `fourBlockCode B` ($B \ge 65536$), the truncated sum over $\tau < t$ vanishes while the Claim 10 lower bound is strictly positive (`Papers.arxiv_2111_01060.claim_beta_lb_truncated_counterexample`, `Papers.arxiv_2111_01060.claim_beta_lb_truncated_counterexample_concrete`). `AdversarialBounds.lean` proves Claim 10 with the full summation range `oblNumLayers m = ⌈log₂(2m)⌉` (`Papers.arxiv_2111_01060.claim_beta_lb_of_delHitProb`, `Papers.arxiv_2111_01060.claim_beta_lb_of_isNonAdaptiveInsdelLDC`), matching Claim 11 and Theorem 3 Part 1.

3. **Definition 2, Theorem 4, and Corollary 3 (Section 1.1.3 & Appendix D, `intro.tex:169-199`, `LCCreduction.tex:55`, `arXiv:2111.01060v1`)**:
   Unlike Definition 1 (`IsInsdelLDC`), where recovering arbitrary message bits automatically implies injectivity (`Papers.arxiv_2111_01060.IsInsdelLDC.injective`), Definition 2 (`IsInsdelLCC`) only requires recovering codeword symbols $C(x)_i$, so the constant length-$1$ code $C(x) = 0$ satisfies `IsNonAdaptiveInsdelLCC q δ (1/2)` for arbitrarily large $k$ while no length-$1$ LDC has message length $k' > 1$ (`Papers.arxiv_2111_01060.isNonAdaptiveInsdelLCC_constZeroCode`, `Papers.arxiv_2111_01060.not_exists_ldc_linear_rate_of_constZeroCode`). Adding explicit message injectivity `Function.Injective C` ensures $|C| = 2^k$ at `LCCreduction.tex:55` and yields Theorem 4 (`Papers.arxiv_2111_01060.lcc_to_ldc_reduction`, `Papers.arxiv_2111_01060.nonAdaptive_lcc_to_ldc_reduction`) and Corollary 3 (`Papers.arxiv_2111_01060.corollary5_lcc_twoQuery_nonAdaptive`, `Papers.arxiv_2111_01060.corollary5_lcc_adv_nonAdaptive`, `Papers.arxiv_2111_01060.corollary5_lcc_superConstant_item1`) in full.

4. **Corollary Numbering vs. Lean Declaration Names**:
   In the compiled paper, Corollaries 1–5 are ordered as: Corollary 1 (adaptive $q \ge 3$ insdel LDCs, Section 1.1.2), Corollary 2 (super-constant query regimes, Section 1.1.2), Corollary 3 (insdel LCCs, Section 1.1.3), Corollary 4 (`oblDelPMF`, Section 4), and Corollary 5 (`advDelPMF`, Section 4). The Lean declaration identifiers in `MainCorollaries.lean` and `LCCCorollaries.lean` retain their original internal prefixes (`corollary3_*` for Corollary 1, `corollary4_*` for Corollary 2, and `corollary5_*` for Corollary 3) for stability.
