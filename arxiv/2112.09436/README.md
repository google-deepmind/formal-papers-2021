# Privacy Preserving $n$-Party Scalar Product Protocol (`arXiv:2112.09436`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the algebraic protocol, complexity analysis, commodity-server
constructions, worked example, and semi-honest privacy analysis from *Privacy preserving n-party
scalar product protocol* (`arXiv:2112.09436`).

All declarations live in `namespace Papers.arxiv_2112_09436`, are exported by
`Papers/arxiv_2112_09436.lean`, and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Every sound
algebraic, combinatorial, commodity-server, worked-example, and $2$-party security claim in
`main.tex` is proved in full; four literal discrepancies in the
compiled preprint (Algorithm 1 pseudocode signs/multiplicities/subset selection, the final line of
Appendix A, single-party privacy when Section 2.4 Step 6 outputs are revealed in the clear, and
the Section 3.2.2 mask-product shortcut) are documented with compiling counterexample/disproof
theorems and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Privacy preserving n-party scalar product protocol*
- **Author(s)**: Florian van Daalen, Inigo Bermejo, Lianne Ippel, Andre Dekker *(listed in
  `main.tex` in the order Florian van Daalen, Lianne Ippel, Andre Dekker, Inigo Bermejo)*
- **Copyright**: Copyright © 2021 Florian van Daalen, Inigo Bermejo, Lianne Ippel, Andre Dekker
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09436 (`arXiv:2112.09436v5`);
  DOI: https://doi.org/10.1109/TPDS.2023.3238768
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2112_09436.lean` | Root export module re-exporting all five submodules. |
| `Papers/arxiv_2112_09436/Defs.lean` | Core definitions: `multiScalarProduct`, `orderedMatrixProd`, `diagProduct`, $2$-party Du–Zhan and $3$-party protocols, general $n$-party accumulation (`partyAccumFinal`), recursive evaluation (`nPartyEval`), and literal Algorithm 1 variants. |
| `Papers/arxiv_2112_09436/AlgebraicCorrectness.lean` | Correctness for $n = 2$, $n = 3$, and all $n \ge 2$ over arbitrary commutative rings, Appendix B worked example (`appendixB_*`), and counterexamples for Algorithm 1 and Appendix A. |
| `Papers/arxiv_2112_09436/Complexity.lean` | Subprotocol and message recurrences matching Figure 1, factorial lower bounds, and Section 3.2.2 commodity-server sufficiency results (`linear_commodity_servers_valid`, `party_reuse_commodity_server_available`). |
| `Papers/arxiv_2112_09436/Security.lean` | Exact semi-honest simulation security of the $2$-party Du–Zhan protocol over `ZMod q` and the Section 3.1 commodity-server collusion attack. |
| `Papers/arxiv_2112_09436/PrivacyAnalysis.lean` | Disproof of single-party privacy for the clear-output $3$-party protocol (`main.tex:241, 337`), perfect single-party privacy of the secret-shared repair, and formal refutations of the Section 3.2.2 mask-product shortcut (`main.tex:441`). |

## Statement Coverage

| Source section (`main.tex`) | Primary Lean declaration(s) in `Papers.arxiv_2112_09436` | Status |
| :--- | :--- | :--- |
| §2.1 Original $2$-party protocol (`main.tex:191–201`) | `duZhan_step4_eq`, `duZhan_correct` | Faithful |
| §2.2 & Appendix A naïve $3$-party expansion (`main.tex:203–223, 479–503`) | `threePartyNaive_expansion`, `appendixA_last_line_discrepancy` | Repaired (note 2) |
| §2.3–2.4 $3$-party protocol & leftover reduction (`main.tex:225–245`) | `threeParty_u3_eq`, `threeParty_correct`, `threeParty_leftover_as_twoParty` | Faithful |
| §2.5 General $n$-party protocol & Algorithm 1 (`main.tex:247–313`) | `nParty_coord_master_identity`, `nParty_accum_eq`, `naivePartyAccum_eq`, `nPartyEval_correct`, `nPartyEval_eq_multiScalarProduct`, `nPartyEval_nondegenerate_witness`, `algorithm1_sign_counterexample_three`, `algorithm1_unweighted_counterexample_four`, `algorithm1_selection_counterexample_three` | Repaired (note 1) |
| §3.1 $2$-party semi-honest privacy (`main.tex:323–337`) | `duZhanExecDist_correct`, `duZhan_alice_perfectly_simulatable`, `duZhan_bob_perfectly_simulatable`, `duZhan_merlin_independent_of_inputs`, `duZhan_distinguisher_eq`, `duZhan_security_witness` | Faithful |
| §3.1 Commodity-server collusion (`main.tex:331`) | `collusion_attack_recovers_all_other_parties`, `duZhan_collusion_recovers_partner` | Faithful |
| §3.1 Equal-security claim for §2.4 Step 6 (`main.tex:241, 337`) | `threePartyClear_claire_recovers_inputs`, `threePartyClear_claire_recovery_witness`, `threePartyClearExecDist_correct`, `threePartyClear_claire_distinguish_gap`, `threePartyClear_not_simulatable`, `threePartySharedExecDist_correct`, `threePartyShared_bob_simulatable`, `threePartyShared_alice_simulatable`, `threePartyShared_claire_simulatable`, `threePartyPrivacy_witness` | Repaired (note 3) |
| §3.2.1 Subprotocol/message recurrences, $4$-party count, Figure 1 & factorial growth (`main.tex:341–384`) | `fourParty_leftover_decomposition`, `card_subsets_of_card`, `card_leftoverSubsets`, `card_leftoverSubsets_add_eq_two_pow`, `roundMessages_eq`, `ProtocolRandomness.nodeCount_eq_protocolCount`, `ProtocolRandomness.totalMessages_eq_messageCount`, `protocolCount_figure1`, `messageCount_figure1`, `factorial_pred_le_protocolCount`, `factorial_le_protocolCount`, `six_mul_protocolCount_le_messageCount`, `six_mul_factorial_le_messageCount` | Faithful |
| §3.2.2 Linear $n - 1$ commodity servers & party reuse (`main.tex:433–444`) | `linear_commodity_servers_valid`, `linear_commodity_servers_witness`, `party_reuse_commodity_server_available`, `party_reuse_commodity_server_witness` | Faithful |
| §3.2.2 Mask-product sharing shortcut (`main.tex:441`) | `prodUniform_not_uniform`, `sharedMaskProduct_distinguishing_gap`, `sharedMaskProduct_binary_unique_recovery`, `appendixB_shortcut_leaks_bits` | Refuted (note 4) |
| Appendix B full $3$-party numerical example (`main.tex:506–744`) | `appendixB_target`, `appendixB_share_sum`, `appendixB_u1_eq`, `appendixB_u2_eq`, `appendixB_u3_eq`, `appendixB_leftovers_eq`, `appendixB_final_eq` | Faithful |

## Formalization Notes

During formalization of `arXiv:2112.09436`, four literal discrepancies in the compiled source
`main.tex` were identified, verified by compiling Lean
counterexamples/disproofs under standard Lean axioms, and paired with exact repairs where
applicable:

1. **Algorithm 1 pseudocode (`main.tex:270–313`)**:
   - *Sign of leftover subprotocol accumulation (`main.tex:295`)*: Line 295 updates
     $y \leftarrow y - \mathrm{nPartyScalarProduct}(\dots)$, whereas leftover cross-terms carry a
     positive sign after the alternating subtraction in the main round (as in Section 2.4 Step 6,
     `main.tex:241`, and Appendix B, `main.tex:740–742`). The concrete $3$-party counterexample
     `Papers.arxiv_2112_09436.algorithm1_sign_counterexample_three` shows that subtracting the
     leftover terms yields $-1 \ne 1 = \varphi(\mathbf{A}\mathbf{B}\mathbf{C})$.
   - *Missing multiplicity $(|S| - 1)$ on leftover subsets (`main.tex:295`)*: When a leftover
     product contains $x = |S|$ random mask factors ($2 \le x \le n - 1$), its exact coefficient
     in the inclusion-exclusion identity is $(x - 1)$, not $1$ (consistent with Section 3.2,
     `main.tex:343`, which explicitly notes that each $3$-mask leftover in the $4$-party protocol
     must be multiplied by $2$). The $4$-party counterexample
     `Papers.arxiv_2112_09436.algorithm1_unweighted_counterexample_four` exhibits an unweighted
     evaluation yielding $-3 \ne 1$.
   - *Subset-selection routine `determineSubprotocols` (`main.tex:303–309`)*: The loop draws
     $k \in \{2, \dots, n - 1\}$ matrices from the data set $\mathcal{D}$ rather than choosing
     $x \in \{2, \dots, n - 1\}$ random masks from $\mathcal{R}$ (with Merlin holding the single
     merged matrix $\prod_{j \in S} \mathbf{R}_j$). For $n = 3$, selecting $k = 2$ data matrices
     and $1$ random matrix yields three terms of the wrong degree whose sum differs from the true
     leftover sum (`Papers.arxiv_2112_09436.algorithm1_selection_counterexample_three`).
   - *Sharp repair*: `Papers.arxiv_2112_09436.nPartyEval` fixes all three items, and
     `Papers.arxiv_2112_09436.nPartyEval_correct` and
     `Papers.arxiv_2112_09436.nPartyEval_eq_multiScalarProduct` prove exact algebraic
     correctness for every $n \ge 2$ over any commutative ring (instantiated at $n = 4$,
     $m = 3$, $R = \mathbb{Z}$ in `Papers.arxiv_2112_09436.nPartyEval_nondegenerate_witness`).

2. **Final algebraic line of Appendix A (`main.tex:502–503`)**:
   - The penultimate lines of Appendix A (`main.tex:500–501`) correctly cancel terms to obtain
     $-2\varphi(\mathbf{R}_a\mathbf{R}_b\mathbf{R}_c) + r_a + r_b + r_c$, which simplifies under
     $r_a + r_b + r_c = \varphi(\mathbf{R}_a\mathbf{R}_b\mathbf{R}_c)$ to
     $-\varphi(\mathbf{R}_a\mathbf{R}_b\mathbf{R}_c)$ as stated in Section 2.2 (`main.tex:218`).
     The printed final line (`main.tex:502–503`) drops the factor of $2$ and writes
     $-\varphi(\mathbf{R}_a\mathbf{R}_b\mathbf{R}_c) + r_a + r_b + r_c$ (which evaluates to $0$).
     `Papers.arxiv_2112_09436.appendixA_last_line_discrepancy` exhibits the discrepancy, and
     `Papers.arxiv_2112_09436.threePartyNaive_expansion` proves the exact Section 2.2 identity.

3. **Single-party semi-honest privacy of the literal clear-output $3$-party protocol (`main.tex:241, 337`)**:
   - In Section 2.4 Step 6 (`main.tex:241`), the three leftover $2$-party subprotocol outputs
     $L_1 = \varphi(\mathbf{A}\mathbf{R}_b\mathbf{R}_c)$,
     $L_2 = \varphi(\mathbf{B}\mathbf{R}_a\mathbf{R}_c)$, and
     $L_3 = \varphi(\mathbf{C}\mathbf{R}_a\mathbf{R}_b)$ are revealed in the clear to Claire so
     that she can add them to $u_3$. Contrary to the remark in Section 3.1 (`main.tex:337`) that
     the $n$-party extension inherits the exact security of the $2$-party Du–Zhan protocol,
     revealing $(L_1, L_2, L_3)$ breaks single-party semi-honest privacy against Claire alone
     (even with an honest commodity server and zero collusion):
     - Over any field at dimension $m = 1$, Claire deterministically recovers both Alice's scalar
       $A$ and Bob's scalar $B$ from her view alone
       (`Papers.arxiv_2112_09436.threePartyClear_claire_recovers_inputs`, concrete witness
       `Papers.arxiv_2112_09436.threePartyClear_claire_recovery_witness`).
     - Over $\mathbb{Z}/q\mathbb{Z}$ for every modulus $q \ge 2$ and every dimension $m \ge 1$,
       Claire distinguishes $(A, B, C) = (0, 0, 0)$ from $(e_0, 0, 0)$ (both having scalar product
       $0$) with probability gap at least $1/q^2 > 0$
       (`Papers.arxiv_2112_09436.threePartyClear_claire_distinguish_gap`), so no semi-honest
       simulator exists (`Papers.arxiv_2112_09436.threePartyClear_not_simulatable`).
   - *Sharp repair*: Keeping each leftover $2$-party Du–Zhan subprotocol output additively
     secret-shared $(L_j - w_j, w_j)$ between Claire and Bob (i.e., stopping the subprotocols
     before final reconstruction and combining shares at the end, formalized in
     `Papers.arxiv_2112_09436.threePartySharedExecDist`) preserves exact output correctness
     (`Papers.arxiv_2112_09436.threePartySharedExecDist_correct`) and achieves perfect
     single-party semi-honest privacy against Bob, Alice, and Claire
     (`Papers.arxiv_2112_09436.threePartyShared_bob_simulatable`,
     `Papers.arxiv_2112_09436.threePartyShared_alice_simulatable`,
     `Papers.arxiv_2112_09436.threePartyShared_claire_simulatable`, instantiated in
     `Papers.arxiv_2112_09436.threePartyPrivacy_witness`).

4. **Section 3.2.2 mask-product sharing shortcut (`main.tex:441`)**:
   - Section 3.2.2 suggests that a commodity server could share the product
     $\mathbf{R}_b \cdot \mathbf{R}_c$ directly with Alice so that she can compute
     $\varphi(\mathbf{A}\mathbf{R}_b\mathbf{R}_c)$ locally, asserting that knowing
     $\mathbf{R}_b \cdot \mathbf{R}_c$ does not reveal $\mathbf{R}_b$ or $\mathbf{R}_c$.
     We prove three formal refutations of this shortcut:
     - Over $\mathbb{Z}/q\mathbb{Z}$ ($q \ge 2$), the product of two independent uniform elements
       places mass at least $(2q - 1)/q^2 > 1/q$ on $0$ and is never uniform
       (`Papers.arxiv_2112_09436.prodUniform_not_uniform`).
     - Knowing $(\hat{B}, \hat{C}, R_b \odot R_c)$, Alice distinguishes $(B, C) = (0, 0)$ from
       $(0, e_0)$ (even when $A = 0$, so the scalar product is $0$ in both cases) with probability
       $1$ vs. $1/q$ (`Papers.arxiv_2112_09436.sharedMaskProduct_distinguishing_gap`).
     - For binary inputs $b, c \in \{0, 1\}$ over any commutative ring, the equation
       $(\hat{b} - b)(\hat{c} - c) = R_b R_c$ uniquely determines both private bits $(b, c)$
       whenever $\hat{b}, \hat{c} \notin \{0, 1\}$, $\hat{b} \ne \hat{c}$, and
       $\hat{b} + \hat{c} \ne 1$
       (`Papers.arxiv_2112_09436.sharedMaskProduct_binary_unique_recovery`). On Appendix B's
       concrete numbers (`main.tex:516–573`), this uniquely recovers Bob's and Claire's private
       bits at coordinates $0$ (`(0, 1)`) and $2$ (`(1, 1)`), and at coordinate $1$ (where
       $\hat{B}_1 = \hat{C}_1 = 357$) narrows $(b, c) \in \{0, 1\}^2$ to $\{(1, 0), (0, 1)\}$
       (`Papers.arxiv_2112_09436.appendixB_shortcut_leaks_bits`).
   - By contrast, the other two commodity-server constructions in Section 3.2.2 (sharing $n - 1$
     servers indexed by subprotocol size, and reusing non-participating original parties as
     commodity servers for subprotocols) are proved sound in
     `Papers.arxiv_2112_09436.linear_commodity_servers_valid` and
     `Papers.arxiv_2112_09436.party_reuse_commodity_server_available`.
