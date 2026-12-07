# Quantum Conditional Entropy from Information-Theoretic Principles (`arXiv:2110.15330v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, theorems, operational gambling-game
characterizations, and examples in Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, and Gilad Gour,
*"Quantum conditional entropy from information-theoretic principles"*, `arXiv:2110.15330v1`.

All declarations live in `namespace Papers.arxiv_2110_15330` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external
megatheorems.

## Source & Attribution

- **Title**: *Quantum conditional entropy from information-theoretic principles*
- **Author(s)**: Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, Gilad Gour
- **Copyright**: Copyright © 2021 Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, Gilad Gour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15330 (`arXiv:2110.15330v1`); arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every compiled mathematical definition, lemma, theorem, uniqueness construction, and noisy-channel
reward calculation in `main2.tex` (`arXiv:2110.15330v1`) is
formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix/entropy carriers under
standard Lean axioms:

- **States, CPTP channels & Ky Fan norms** (`Matrix.IsDensityMatrix`, `Matrix.vonNeumannEntropy`,
  `Matrix.relativeEntropy`, `Matrix.partialTraceLeft`, `Matrix.partialTraceRight`,
  `CompletelyPositiveMap`, `LinearMap.kyFanSum`, `TauCeti.MajorizedBy`, `doublyStochastic`).
- **Axiomatic quantum conditional entropy (Section III)**: semi-causal channels (`IsSemiCausal`),
  Eggeling–Schlingemann–Werner Stinespring dilation (`exists_semiCausal_dilation`), Choi-matrix
  characterizations of semi-causality and conditional unitality (Lemmas 1–3), conditional
  majorization (`ConditionallyMajorizedBy`), axiomatic `QuantumConditionalEntropy`, reduction to
  single-system entropy on product states (Lemma 4), unconditional evaluation on maximally mixed
  states (`entropy_maxMixedState`), universal lower bound $-\log_2 \min(|A|, |B|)$ and
  nonnegativity on separable states (Theorem 1), spectral positivity criterion (Lemma 5), and the
  $3 \times 3$ antisymmetric Werner entangled witness (`exists_entangled_nonneg_conditionalEntropy`).
- **Relative entropy & conditional entropy duality (Section IV)**: axiomatic
  `QuantumRelativeEntropy` to `QuantumConditionalEntropy` construction (Theorem 2), full
  Lindblad–Uhlmann CPTP data processing inequality for `Matrix.relativeEntropy` via discrete
  Heisenberg–Weyl twirling and `Matrix.jointConvex_re_relativeEntropy_posDef`,
  `umegakiRelativeEntropy`, `vonNeumannConditionalEntropy`, bipartite purifications
  (`IsPurification`), Uhlmann purification-independence of `QuantumConditionalEntropy.dualVal`
  (Definition 5), and self-duality `vonNeumannConditionalEntropy_dualVal_eq`.
- **Classical reduction & conditional gambling games (Sections V–VI, Appendix A)**: conditionally
  doubly stochastic channels (Lemma 6), equivalence of quantum and classical conditional
  majorization on classical states (Theorem 3), quantum conditional gambling games (Definition 6),
  mutually unbiased basis adversarial value, strict entanglement advantage over product states
  (Lemma 7), trivial-$B$ eigenvalue majorization reduction (Lemma 8), classical gambling game
  reduction (Lemma 12), Hahn–Banach equivalence with classical conditional majorization over
  possibly incomplete game matrices (`subGameConditionallyMajorizedBy_classicalBipartiteState_iff`),
  and fixed-$w$ game analysis (Lemma 13).
- **Quantum channel gambling games, uniqueness & noisy qubit channels (Sections VII–X,
  Appendices B–F)**: channel gambling rewards and `ChannelMajorizedBy` (Definition 7),
  `QuantumChannelEntropy` and `choiMinChannelEntropy` (Definition 8), convex isometric
  preprocessing/postprocessing monotonicity (Theorem 5), replacement channels (Lemma 9), classical
  channels (Theorem 4), unitary channel dimension hierarchy (Lemma 10), maximal output purity
  monotonicity (Lemma 11), classical-wire and 3-tooth quantum comb games breaking unitary
  equivalence (Section IX & Appendix D), and all Table I / Appendix E qubit channel reward formulas.

Five mathematical discrepancies in compiled statements/tables of `arXiv:2110.15330v1` — together
with compiling counterexamples on canonical carriers and sharp repaired theorems — are documented in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage (`main2.tex`) | Principal Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2110_15330.lean` | Umbrella export | Re-exports all 12 modules below |
| `Papers/arxiv_2110_15330/Basic.lean` | Section II (lines 154–175) | `maxMixedState`, `maxEntangledState`, `IsPureState`, `IsSeparableState`, `choiMatrix`, `IsCPMap`, `IsQuantumChannel`, `kyFanNorm`, `IsRankOnePVM` |
| `Papers/arxiv_2110_15330/SemiCausal.lean` | Section III, Defs 1–4 & Lemmas 1–3 (lines 177–343) | `IsSemiCausal`, `exists_semiCausal_dilation`, `IsConditionallyUnital`, `IsCUSC`, `ConditionallyMajorizedBy`, `QuantumConditionalEntropy` |
| `Papers/arxiv_2110_15330/ConditionalEntropy.lean` | Section III, Lemmas 4–5 & Werner witness (lines 344–374, 455–502) | `val_kronecker_eq_entropy`, `entropy_maxMixedState`, `val_nonneg_of_eigenvalues_le_inv_card_and_marginal_maxMixed`, `antisymWerner3`, `exists_entangled_nonneg_conditionalEntropy` |
| `Papers/arxiv_2110_15330/ConditionalEntropyBounds.lean` | Section III, Theorem 1 (lines 375–451) | `weylUnitary`, `bellState`, `sum_bellState`, `val_maxEntangledState`, `neg_logb_min_card_le_val`, `val_nonneg_of_isSeparableState` |
| `Papers/arxiv_2110_15330/RelativeEntropyDuality.lean` | Section IV, Theorem 2 (lines 503–560) | `DominatesSupport`, `QuantumRelativeEntropy`, `QuantumRelativeEntropy.toConditionalEntropy`, `toConditionalEntropy_isNormalized` |
| `Papers/arxiv_2110_15330/UmegakiDuality.lean` | Section IV, Umegaki DPI & Def 5 (lines 561–586) | `relativeEntropy_map_le_of_isQuantumChannel`, `umegakiRelativeEntropy`, `vonNeumannConditionalEntropy`, `IsPurification`, `QuantumConditionalEntropy.dualVal`, `vonNeumannConditionalEntropy_dualVal_eq` |
| `Papers/arxiv_2110_15330/ClassicalReduction.lean` | Sections V–VI, Lemma 6, Thm 3, Def 6, Lemmas 7–8 (lines 587–1011) | `IsCDS.isCUSC`, `conditionallyMajorizedBy_classicalBipartiteState_iff`, `condGameReward`, `GameConditionallyMajorizedBy`, `strictGameConditionallyMajorizedBy_kronecker_maxEntangledState`, `gameConditionallyMajorizedBy_kronecker_one_iff_majorizedBy` |
| `Papers/arxiv_2110_15330/ClassicalGamblingEquiv.lean` | Section VI.A & Appendix A, Lemmas 12–13 (lines 712–717, 1503–1616) | `condGameRewardZero_classicalBipartiteState`, `gameConditionallyMajorizedBy_classicalBipartiteState_iff_prob`, `subGameConditionallyMajorizedBy_classicalBipartiteState_iff`, `exists_classical_fixedW_eq_not_classicalCondGameProb_le` |
| `Papers/arxiv_2110_15330/ChannelGambling.lean` | Section VII, Defs 7–8 (lines 1046–1110) | `channelGameReward`, `ChannelMajorizedBy`, `QuantumChannelEntropy`, `choiMinChannelEntropy` |
| `Papers/arxiv_2110_15330/ChannelClasses.lean` | Section VIII & Appendices B, C, F, Lemmas 9–11 & Thms 4–5 (lines 1111–1210, 1461–1468, 1618–1718, 1951–2006) | `channelMajorizedBy_of_convex_isometric_comp`, `channelMajorizedBy_replacementChannel_iff`, `classicalChannel_unentangledFixedInput_iff`, `strictChannelMajorizedBy_unitaryChannel_of_card_lt`, `maxOutputPurity_le_of_channelMajorizedBy` |
| `Papers/arxiv_2110_15330/ChannelUniqueness.lean` | Section IX & Appendix D (lines 1246–1286, 1722–1822) | `classicalWireGameReward_classicalIdentity_pure_eq_one`, `combGame_C3_breaks_unitary_equiv`, `combGame_C1_breaks_unitary_equiv`, `combGameReward_C2_absorbed` |
| `Papers/arxiv_2110_15330/NoisyChannels.lean` | Section X, Table I & Appendix E (lines 1289–1344, 1823–1950) | `qubitDepolarizingChannel`, `amplitudeDampingChannel`, `dephasingChannel`, exact product-pure & maximally entangled rewards, `exists_tableI_amplitudeDamping_discrepancy` |

## Formalization Notes

Source version audited: Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, and Gilad Gour,
*"Quantum conditional entropy from information-theoretic principles"*, `arXiv:2110.15330v1`
(`main2.tex`).

All items below concern compiled mathematical statements or derivations in `arXiv:2110.15330v1`
under the paper's standing assumptions, each accompanied by a compiling counterexample on canonical
carriers and a sharp repaired theorem in `namespace Papers.arxiv_2110_15330`.

---

### 1. Incomplete vs. Complete Game Transition Matrices on Classical States (Section VI.B, Definition 6 & Appendix A)

- **Compiled source location**: `main2.tex`, Section VI.A Figure 3
  caption (line 712), Section VI.B Definition 6 (lines 932–938), and Appendix A (``,
  line 1506).
- **Description**: In Section VI.A (Figure 3, line 712), classical conditional gambling games allow
  a *(possibly incomplete) distribution matrix* $T = (t_{w|z'})$ (`IsSubGameMatrix`), where
  $1 - \sum_{w=1}^{|A|} t_{w|z'} \ge 0$ represents the probability of receiving $w = 0$ guesses
  (zero payoff). Definition 6 (lines 932–938) writes $\mathcal{T} = \{t_{w'|z'}\}$ over
  $w' \in \{1, \dots, |A|\}$ without explicitly retaining incomplete columns. When $\mathcal{T}$ is
  restricted to complete column-stochastic matrices on $\{1, \dots, |A|\}$ (`IsGameMatrix`), for
  $|A| = 2$ every column satisfies $t_{1|z'} + t_{2|z'} = 1$, collapsing
  $\mathrm{Prob}_{\mathcal{T}}(Q)$ to $1 - (\min_{z'} t_{1|z'}) \sum_{b'} \min(Q_{0,b'}, Q_{1,b'})$,
  which cannot separate joint distributions with equal total conditional minimum but distinct
  conditional majorization order.
- **Counterexample**:
  `Papers.arxiv_2110_15330.exists_classical_gameConditionallyMajorizedBy_not_classicalConditionallyMajorizedBy`
  (`Papers/arxiv_2110_15330/ClassicalGamblingEquiv.lean`) constructs two joint distributions
  $Q, P$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ ($Q$ with branches $(1/2, 0)$ and $(1/4, 1/4)$,
  $P$ with two identical branches $(3/8, 1/8)$) satisfying `GameConditionallyMajorizedBy` over all
  complete `IsGameMatrix` games while $\neg (Q \precsim_C P)$.
- **Sharp repair**: Retaining possibly incomplete game matrices (`IsSubGameMatrix`,
  `SubGameConditionallyMajorizedBy`), matching Figure 3 (`main2.tex:712`), yields the exact
  three-way equivalence with classical conditional majorization $\precsim_C$ and quantum conditional
  majorization on classical states in
  `Papers.arxiv_2110_15330.subGameConditionallyMajorizedBy_classicalBipartiteState_iff` and
  `Papers.arxiv_2110_15330.conditionallyMajorizedBy_classicalBipartiteState_iff_subGame`, while
  the forward implication to complete games holds unconditionally in
  `Papers.arxiv_2110_15330.ClassicalConditionallyMajorizedBy.gameConditionallyMajorizedBy`.

---

### 2. Classical Channel Gambling Converse Across $x$-Dependent Ensembles (Section VIII, Theorem 4 & Appendix C)

- **Compiled source location**: `main2.tex`, Section VIII Theorem 4
  (lines 1133–1142) and Appendix C (``, lines 1676–1702 and 1711–1718).
- **Description**: Theorem 4 states that for classical channels $\mathcal{M}$ and $\mathcal{N}$,
  $R_{\rho_{ABX}}(\mathcal{M}) \le R_{\rho_{ABX}}(\mathcal{N})$ for all ensembles $\rho_{ABX}$
  (i.e., $\mathcal{M} \precsim_q \mathcal{N}$) if and only if
  $\mathrm{Prob}_T(\mathcal{M}) \le \mathrm{Prob}_T(\mathcal{N})$ for all joint distributions
  $T = (t_{wz})$. In Appendix C (lines 1678–1683, 1696, and 1715), the proof of the converse
  reduces the player's preprocessor $\mathcal{E}$ to preparing a single $x$-independent output
  state $\ket{z^*}\!\bra{z^*}$ (also written $\ket{x}\!\bra{x}$ at line 1681 and factoring out
  $x$-independent eigenvalues $\lambda_j^{(M)}$ and $\lambda_k^{\downarrow}(\mathcal{N}(\ket{z}\!\bra{z}))$
  at lines 1696 and 1715). When the marginal states $\rho_A^{(x)} = \mathrm{Tr}_B[\rho_{AB}^{(x)}]$
  or joint states $\rho_{AB}^{(x)}$ vary with $x$, a single quantum preprocessing channel
  $\mathcal{E}_{A \to C}$ can prepare distinct input distributions depending on $x$, distinguishing
  classical channels that yield identical classical gambling rewards for every $T$.
- **Counterexample**:
  `Papers.arxiv_2110_15330.exists_classicalChannel_prob_eq_not_channelMajorizedBy`
  (`Papers/arxiv_2110_15330/ChannelClasses.lean`) exhibits two column-stochastic matrices in
  `Matrix.colStochasticSet (Fin 3) (Fin 2)` that have equal `classicalChannelGameProb` for every
  joint probability matrix $\mathcal{T}$ yet fail `ChannelMajorizedBy` on an $x$-dependent ensemble
  $\rho_{AB}^{(x)}$.
- **Sharp repair**: The forward implication holds unconditionally in
  `Papers.arxiv_2110_15330.classicalChannelGameProb_le_of_channelMajorizedBy`, and restricting
  quantum gambling games to unentangled fixed-input ensembles
  $\rho_{AB}^{(x)} = \rho_A \otimes \rho_B^{(x)}$ (where $\rho_A = \ket{a_0}\!\bra{a_0}$) yields
  the exact equivalence with classical correlated-source games in
  `Papers.arxiv_2110_15330.classicalChannel_unentangledFixedInput_iff`.

---

### 3. Equality-Dimension Case in the Unitary Channel Hierarchy (Section VIII, Lemma 10)

- **Compiled source location**: `main2.tex`, Section VIII Lemma 10
  (lines 1191–1197).
- **Description**: Lemma 10 states strict channel majorization
  $\mathcal{U}_{C \to C} \prec \mathcal{U}'_{C' \to C'}$ under the non-strict dimension hypothesis
  $|C| \le |C'|$. When $|C| = |C'|$, any two unitary channels achieve identical rewards across all
  quantum channel gambling games and therefore mutually majorize each other, precluding strict
  majorization.
- **Counterexample**:
  `Papers.arxiv_2110_15330.not_strictChannelMajorizedBy_unitaryChannel_of_card_eq`
  (`Papers/arxiv_2110_15330/ChannelClasses.lean`) proves that whenever $|C| = |C'|$,
  $\mathcal{U} \precsim \mathcal{U}'$, $\mathcal{U}' \precsim \mathcal{U}$, and
  $\neg (\mathcal{U} \prec \mathcal{U}')$.
- **Sharp repair**: Non-strict channel majorization holds for $|C| \le |C'|$ in
  `Papers.arxiv_2110_15330.channelMajorizedBy_unitaryChannel_of_card_le`, and strict channel
  majorization holds for $|C| < |C'|$ in
  `Papers.arxiv_2110_15330.strictChannelMajorizedBy_unitaryChannel_of_card_lt`.

---

### 4. Amplitude Damping Maximally Entangled Reward Entry in Table I (Section X vs. Appendix E.3)

- **Compiled source location**: `main2.tex`, Section X Table I row 5
  (line 1304) vs. Appendix E.3 (lines 1892–1893).
- **Description**: Table I (line 1304) prints the maximally entangled gambling reward
  $R_{\phi^+_{AB} \otimes \rho_X}(\mathcal{A}_\gamma)$ of the qubit amplitude damping channel as
  $(1 - \gamma/2)p_1 + \gamma/2$, whereas the derivation in Appendix E.3 (lines 1892–1893) shows
  that the Ky Fan norms $\|\mathcal{A}_\gamma(\phi^+_{AB})\|_{(x)}$ equal $1 - \gamma/2$ for $x = 1$
  and $1$ for $x \in \{2, 3, 4\}$, yielding
  $(1 - \gamma/2)p_1 + \sum_{x=2}^4 p_x = (1 - \gamma/2)p_1 + (1 - p_1) = 1 - (\gamma/2)p_1$. Whenever
  $p_1 + \gamma/2 \neq 1$ (equivalently $1 - p_1 \neq \gamma/2$), the Table I expression differs from
  the true value.
- **Counterexample**:
  `Papers.arxiv_2110_15330.exists_tableI_amplitudeDamping_discrepancy`
  (`Papers/arxiv_2110_15330/NoisyChannels.lean`) exhibits $\gamma = 1/2 \in [0, 1]$ and an
  ordered probability distribution $p = (1/2, 1/2, 0, 0)$ (`Antitone p`) for which
  `channelGameReward (amplitudeDampingChannel γ) p (fun _ ↦ maxEntangledState (Fin 2)) ≠ (1 - γ / 2) * p 0 + γ / 2`
  ($7/8 \neq 5/8$).
- **Sharp repair**: `Papers.arxiv_2110_15330.channelGameReward_amplitudeDamping_entangled`
  (`Papers/arxiv_2110_15330/NoisyChannels.lean`) proves the exact formula $1 - (\gamma / 2) p_0$ for
  all $\gamma \in [0, 1]$ and all probability distributions $p : \mathrm{Fin}\,4 \to \mathbb{R}$.

---

### 5. Fixed-$w$ Converse for Classical Conditional Gambling Games (Appendix A, Lemma 13)

- **Compiled source location**: `main2.tex`, Appendix A
  (``), Lemma 13 and proof (lines 1571–1616).
- **Description**: Lemma 13 states that $\mathrm{Prob}_G(\sigma_{AB}) \le \mathrm{Prob}_G(\rho_{AB})$
  holds for all conditional gambling games $G = (\mathcal{T}, \mathbf{p})$ if and only if it holds
  for all fixed-$w$ games with $\mathbf{p} = (1, 0)$. In the proof (lines 1609–1615), the weights
  $\tilde{p}_{x'} = \frac{p_{x'} \|\mathbf{p}_{x'}\|_{(w)}}{\sum_{x''} p_{x''} \|\mathbf{p}_{x''}\|_{(w)}}$ depend
  on $w$, so pulling $\sum_{x'} \tilde{p}_{x'}$ outside $\sum_w$ and bounding by $\max_{x'}$ at
  lines 1610–1611 is invalid when $|B| \ge 2$ and $|Z'| \ge 2$.
- **Counterexample**:
  `Papers.arxiv_2110_15330.exists_classical_fixedW_eq_not_classicalCondGameProb_le`
  (`Papers/arxiv_2110_15330/ClassicalGamblingEquiv.lean`) constructs two classical joint
  distributions $Q, P$ on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,2$ and a complete 2-column game
  matrix $T$ (`IsGameMatrix T`, columns $(0, 1, 0)$ and $(1/3, 0, 2/3)$) such that $Q$ and $P$
  achieve identical fixed-$w$ rewards $(5/12, 5/6, 1)$ for all $w \in \{1, 2, 3\}$, yet
  $\mathrm{Prob}_T(P) = 5/6 < 8/9 = \mathrm{Prob}_T(Q)$.
- **Sharp repair**: The forward direction holds unconditionally in
  `Papers.arxiv_2110_15330.classicalCondGameProb_fixedW_le_of_forall`, and the converse holds
  when the choice space is non-adaptive (`[Unique Z']`,
  `Papers.arxiv_2110_15330.classicalCondGameProb_forall_iff_fixedW_of_unique_choice`) or when the
  conditioning systems are trivial (`[Unique B]` and `[Unique B']`,
  `Papers.arxiv_2110_15330.gameConditionallyMajorizedBy_classicalBipartiteState_iff_fixedW_of_unique_cond`
  and `Papers.arxiv_2110_15330.classicalConditionallyMajorizedBy_iff_fixedW_of_unique_cond`).
