# A Privacy-Preserving Logistics Information System with Traceability (`arXiv:2109.05216`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Quanru Chen, Jinguang Han, Jiguo Li, Liquan Chen, and Song Li**, *"A Privacy-Preserving Logistics Information System with Traceability"* (`arXiv:2109.05216`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A Privacy-Preserving Logistics Information System with Traceability*
- **Author(s)**: Quanru Chen, Jinguang Han, Jiguo Li, Liquan Chen, Song Li
- **Copyright**: Copyright © 2021 Quanru Chen, Jinguang Han, Jiguo Li, Liquan Chen, Song Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05216 (`arXiv:2109.05216v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2109_05216` and build directly on canonical `CslibFrontier` pairing-group (`Cslib.Crypto.PairingGroupFamily`), Diffie–Hellman (`CoCDH`), discrete-logarithm (`DiscreteLog`), Sigma-protocol (`SigmaProtocol.linear`), oracle-computation (`OracleComp`, `IsCostBounded`), Bellare–Neven forking-lemma (`Cslib.Probability.Forking`), and rewinding (`Cslib.Probability.Rewinding`) carriers. Cyclic prime-order groups $G_1, G_2, G_\iota$ of prime order $q$ are written additively as $\mathbb{Z}/q\mathbb{Z}$-modules (`a • g` for $g^a$, `u + v` for $u \cdot v$, `0` for the identity).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2109_05216/Defs.lean` | Preliminaries (§2.1–§2.2), co-CDH and $G_2$-DL assumptions, all eight PPLIST algorithms (§2.3, §3.2), correctness of `Verify` and `Trace`, algebraic co-CDH extraction from forked signatures, and completeness / 2-special soundness / special HVZK of `User-Ownership-Verify`. |
| `Papers/arxiv_2109_05216/UnforgeabilityCore.lean` | Random-oracle multi-station unforgeability game (§2.4.1), deduplicating indexed oracle compiler, Bellare–Neven General Forking Lemma co-CDH reduction (`coCdhForkProgram`, `unforgeCoCdhReduction`), and fork-soundness bound. |
| `Papers/arxiv_2109_05216/Unforgeability.lean` | Repaired Theorem 1 (§4): concrete co-CDH upper bound, quadratic co-CDH lower bound, and asymptotic negligibility of `unforgeAdvantage`. |
| `Papers/arxiv_2109_05216/Traceability.lean` | Repaired traceability game (§2.4.2) and repaired Theorem 2 (§4): union bound splitting into Type-1 (co-CDH via Theorem 1) and Type-2 ($G_2$-DL via rewinding + 2-special soundness), concrete bounds, and asymptotic negligibility. |
| `Papers/arxiv_2109_05216/FormalizationNotes.lean` | Concrete `ZMod 7` prime-order pairing group family (`zmodPairingFamily`), unconditional non-degenerate joint-hypothesis witness (`pplist_joint_nonvacuity`), and compiling counterexamples for the six source discrepancies noted below. |
| `Papers/arxiv_2109_05216.lean` | Umbrella module re-exporting all five submodules. |

## Statement Correspondence

Every compiled mathematical definition, algorithm, and theorem in `main.tex` (lines 1–447, up to `\end{document}`) is formalized as follows:

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2109_05216.*`) | Notes |
| :--- | :--- | :--- |
| §2.1 Bilinear group (`main.tex:172`) | `Cslib.Crypto.PairingGroupFamily`, `pair_eq_zero_iff` | Repaired non-degeneracy on non-identity elements (Note 1). |
| §2.1 Negligible function (`main.tex:176`) | `Negligible` (`Cslib.Crypto.Negligible`) | Repaired standard exponent quantifier (Note 2). |
| §2.2 Definition 1 — co-CDH (`main.tex:178-179`) | `CoCDHAssumption`, `coCdhPMFGame`, `coCdhPMFAdvantage`, `coCdhPMFGame_eval_eq_coCdhExperiment` | Faithful to $(g_1^\alpha, g_1^\beta, g_2^\beta) \mapsto g_1^{\alpha\beta}$ via `PrimeOrderGroupFamily.CoCDH`. |
| §2.2 Definition 2 — DL (`main.tex:180-181`) | `DLAssumption`, `dlPMFGame`, `dlPMFAdvantage`, `dlPMFGame_eval_eq_dlExperiment` | Faithful via `P.G₁.toFamily.DiscreteLog`. |
| §2.3 / §3.2 `Setup` & `Key-Generation` (`main.tex:185-194, 277-286`) | `PairingGroupFamily`, `KeyPair`, `KeyPair.IsValid`, `keyGen`, `keyGen_isValid` | Shared uniform key generation `(x, x • g₂)` for stations, users, and trace party. |
| §2.3 / §3.2 `User-Pseudonym` (`main.tex:195, 287`) | `Pseudonym`, `userPseudonym` | $(k \cdot g_2, k \cdot Y_t + x_u \cdot g_2)$ with $k = H_3(x_u, m)$. |
| §2.3 / §3.2 `Public-Key-Aggregation` (`main.tex:196, 288`) | `publicKeyAggregation` | $Y_A = \sum_{Y \in AgY} H_2(Y, AgY) \cdot Y$. |
| §2.3 / §3.2 `Single-Station-Sign` & `Sign-Aggregation` (`main.tex:197-202, 289`) | `singleStationSign`, `signAggregation` | $\sigma_i = (H_2(Y_i, AgY) x_i) \cdot H_1(C_1, C_2, m)$ and $\sigma = \sum \sigma_i$. |
| §2.3 / §3.2 `User-Ownership-Verify` (`main.tex:203-209, 290-296`) | `ownershipLinearMap`, `OwnershipRelation`, `userOwnershipSigma`, `userOwnershipSigma_accepts_iff`, `userOwnershipSigma_complete`, `userOwnershipSigma_specialSoundness`, `userOwnershipSigma_specialHVZK` | Built directly on `Cslib.Crypto.Protocols.SigmaProtocol.linear` with exact verification equations. |
| §2.3 / §3.2 `Verify` & correctness (`main.tex:210, 297`) | `verify`, `verify_eq_true_iff`, `verify_eq_smul_iff`, `verify_honest_sign` | Checks $e(\sigma, -g_2) + e(h_1, Y_A) = 0$. |
| §2.3 / §3.2 `Trace` & correctness (`main.tex:211, 298`) | `trace`, `trace_eq_some_iff`, `trace_honest`, `trace_of_ownership_relation` | Verifies signature and outputs $C_2 - x_t \cdot C_1$ (or `none`). |
| §2.4.1 Definition 3 — Unforgeability game (`main.tex:214-234`) | `UnforgeQuery`, `UnforgeSpec`, `ForgeOutput`, `UnforgeForger`, `UnforgeForger.CallBounded`, `unforgeGame`, `unforgeAdvantage`, `unforgeGameFreshMsg`, `unforgeAdvantageFreshMsg`, `unforgeAdvantageFreshMsg_le` | Binds $Y_A' = \mathrm{Public\text{-}Key\text{-}Aggregation}(H_2, AgY')$ (Note 3). |
| §4 Theorem 1 — Unforgeability (`main.tex:301-349`) | `extract_cocdh_from_fork`, `coCdhForkProgram`, `unforgeCoCdhReduction`, `pplist_unforgeability_concrete`, `pplist_unforgeability_cocdh_lower`, `pplist_unforgeability_asymptotic` | Repaired one-way co-CDH reduction with Bellare–Neven quadratic forking bound (Note 4). |
| §2.4.2 Definition 4 — Traceability game (`main.tex:235-263`) | `TraceStage1Output`, `TraceAdversary`, `TraceAdversary.CallBounded`, `TraceExecution`, `traceabilityGame`, `traceabilityAdvantage`, `traceType1Game`, `traceType2Game` | Repaired two-stage game separating Type-1 multi-signature forgery and Type-2 honest-user framing with `User-Ownership-Verify` (Note 5). |
| §4 Theorem 2 — Traceability (`main.tex:351-400`) | `traceToUnforgeForger`, `traceCoCdhReduction`, `traceDlogReduction`, `traceabilityAdvantage_le_add`, `pplist_traceability_type1_concrete`, `pplist_traceability_type2_concrete`, `pplist_traceability_type2_dl_lower`, `pplist_traceability_concrete`, `pplist_traceability_asymptotic` | Repaired concrete upper and lower bounds combining Theorem 1 (Type-1) and rewinding + 2-special soundness (Type-2) (Note 6). |
| Non-vacuity witness | `zmod7GroupFamily`, `zmodPairingFamily`, `pplist_joint_nonvacuity` | Concrete `ZMod 7` prime-order pairing family jointly inhabiting all algorithms, query bounds, and Theorems 1–2. |

Section 5 (`main.tex:403-447`) reports Java/JPBC runtime benchmarks and contains no mathematical theorems.

## Formalization Notes

Six discrepancies in the compiled source (`main.tex`, `arXiv:2109.05216`) require precise formulation in Lean. Each note below is paired with a compiling counterexample theorem in `Papers/arxiv_2109_05216/FormalizationNotes.lean` proved under standard Lean axioms, together with the repaired definitions and full proofs in `Defs.lean`, `Unforgeability.lean`, and `Traceability.lean`.

1. **Bilinear-map non-degeneracy on identity elements (`main.tex:172`)**:
   The source states non-degeneracy as *"For all $g \in G_1$, $h \in G_2$, $e(g, h) \neq 1_\iota$"*, without excluding the group identity elements. By bilinearity, pairing with either identity always yields the target identity (`nondegeneracy_identity_counterexample`). The intended condition — non-degeneracy on generators (equivalently, $e(u, v) = 0 \iff u = 0 \lor v = 0$) — is captured by `PairingGroupFamily.pair_generator_ne_zero` and `pair_eq_zero_iff`.

2. **Negligibility exponent quantifier (`main.tex:176`)**:
   The source defines a function $\epsilon(x)$ as negligible if *"for any $k \in \mathbb{N}$, there exists a $z \in \mathbb{N}$ such that $\epsilon(x) < 1 / x^z$ when $x > z$"*, writing $z$ in place of $k$ in the exponent. Taking $z = 0$, the non-negligible function $\epsilon(x) = 1 / (x + 1)$ satisfies that literal condition (`negligibility_typo_counterexample`). We adopt the standard definition `Negligible` (`Cslib.Crypto.Negligible`).

3. **Unbound aggregated public key $Y_A'$ in the unforgeability game (`main.tex:226`)**:
   The literal `Output` step of §2.4.1 lets the forger output both $AgY$ and $Y_A'$ without requiring $Y_A' = \mathrm{Public\text{-}Key\text{-}Aggregation}(H_2, AgY)$. Setting $Y_A' = 0$ and $\sigma' = 0$ makes `Verify` accept for every random oracle $H_1$, pseudonym, and message with zero queries (`unbound_unforgeability_trivial_attack`). In `unforgeGame`, we bind $Y_A' = \mathrm{publicKeyAggregation}(H_2, AgY')$ as used throughout the §4 proof (`main.tex:343`).

4. **Theorem 1 biconditional phrasing and linear forking bound (`main.tex:302, 347`)**:
   Theorem 1 is phrased as *"if and only if"* and asserts the linear co-CDH reduction advantage $\epsilon'(l) \ge \frac{1}{q} \cdot \frac{1}{q-1} \cdot \frac{1}{\varrho} \cdot \epsilon(l)$ (also overloading $q$ between the group order and the random-oracle query count). The §4 argument establishes only the forward direction (co-CDH hardness implies unforgeability), and a linear forking lower bound cannot hold in general: on any prime-order group of order $q$, a 1-query oracle program accepting iff its hash reply is $0$ has acceptance probability $1 / q > 0$ and forking probability $0$ (`forking_linear_bound_counterexample`). In `Unforgeability.lean`, we prove the sound Bellare–Neven General Forking Lemma reduction with explicit query budgets $Q_1 = q_1 + \varrho + 1$ and $Q_2 = q_2 + \varrho + 1$:
   $$\varepsilon_{\mathrm{forge}} \le n \cdot Q_1 \cdot \left(\frac{Q_2}{q} + \sqrt{Q_2 \cdot \varepsilon_{\mathrm{coCDH}}}\right)$$
   (`pplist_unforgeability_concrete`), together with the equivalent quadratic co-CDH lower bound (`pplist_unforgeability_cocdh_lower`) and asymptotic negligibility (`pplist_unforgeability_asymptotic`).

5. **Literal traceability game ownership enforcement and winning predicate (`main.tex:246-247, 255`)**:
   In the literal §2.4.2 game, `Sign` does not enforce `User-Ownership-Verify` and the winning condition accepts any output tracing to $PK_{U^*}' \notin GPU$ or $PK_{U^*}' \neq PK_{U^*} \in GPU$. As verified in `literal_traceability_framing_attack`: (i) knowing only $Y_{u^*}$ and $Y_t$, an attacker can form $(k \cdot g_2, k \cdot Y_t + Y_{u^*})$ and query honest stations to obtain a verifying signature tracing to $Y_{u^*}$ without knowing $x_{u^*}$; (ii) replacing $Y_{u^*}$ with any arbitrary $Y' \notin GPU$ yields a valid signature tracing to $Y'$; and (iii) any corrupted user $U \neq U^*$ with key $x_c \neq x_{u^*}$ honestly produces a valid signature tracing to $Y_c \neq Y_{u^*}$, trivially satisfying $PK_{U^*}' \neq PK_{U^*} \in GPU$. Following the two-case structure actually analyzed in the §4 proof (`main.tex:394-399`), `Traceability.lean` formalizes the repaired two-stage game separating Type-1 (unforgeability against an honest station in $AgY'$) and Type-2 (framing the honest target user $U^*$ together with an accepting `User-Ownership-Verify` transcript).

6. **Theorem 2 advantage equality (`main.tex:352, 400`)**:
   Theorem 2 writes $\epsilon(l) = \max\{\frac{1}{2} \cdot \frac{1}{q} \cdot \frac{1}{\varrho} \cdot \epsilon_1(l), \frac{1}{2} \cdot \epsilon_2(l)\}$ (with an additional factor $\frac{1}{q-1}$ at `main.tex:400`), inverting the reduction direction so that the right-hand side is at most $1/2$ whenever $\epsilon_1, \epsilon_2 \le 1$. On `zmodPairingFamily` ($q = 7$), the concrete 1-`Sign`-query adversary `dlBreakTraceAdversary` achieves `traceabilityAdvantage = 1`, strictly exceeding both formulas for all $\epsilon_1, \epsilon_2 \le 1$ (`theorem2_inverted_bound_counterexample`). In `Traceability.lean`, we prove the sound concrete union bound combining Theorem 1 (Type-1) and rewinding + 2-special soundness of `User-Ownership-Verify` (Type-2):
   $$\varepsilon_{\mathrm{trace}} \le n \cdot Q_1 \cdot \left(\frac{Q_2}{q} + \sqrt{Q_2 \cdot \varepsilon_{\mathrm{coCDH}}}\right) + \left(\frac{1}{q} + \sqrt{\varepsilon_{\mathrm{DL}}}\right)$$
   (`pplist_traceability_concrete`) and asymptotic negligibility (`pplist_traceability_asymptotic`).
