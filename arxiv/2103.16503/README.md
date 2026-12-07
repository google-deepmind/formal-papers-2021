# Decoding Orders and Power Allocation for Untrusted NOMA: A Secrecy Perspective

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, decoding order representations, enumeration and
filtering algorithms, physical-layer secrecy rate analysis, sum secrecy rate optimization, and
Case-1 formalization notes disproofs and repairs from `arXiv:2103.16503v1`.

## Formalization Notes

The notes below record verified statement discrepancies discovered during the formalization of Sapna
Thapar, Deepak Mishra, and Ravikant Saini, *"Decoding Orders and Power Allocation for Untrusted
NOMA: A Secrecy Perspective"* (`arXiv:2103.16503v1`, `WCNC_draft.tex`),
together with their Lean 4 counterexample theorems (all proved under standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`) and exact mathematical repairs.

### 1. Sufficiency of the Lemma 2 Set $\mathbb{S}$ (`WCNC_draft.tex:174, 225`)

- **Source statement**: Section III-B (`WCNC_draft.tex:174`) states that Algorithm 2 obtains *"the
  complete set $\mathbb{S}$ of secure decoding orders that provide secrecy to all users"*, and
  Section IV-A (`WCNC_draft.tex:225`) reiterates that Lemma 2 yields *"a set $\mathbb{S}$ of $76$
  secure decoding orders out of $216$ total possible decoding orders, which can ensure positive
  secrecy rate to all users."*
- **Note**: Lemma 2 proves only necessity ($\mathbb{S}_{on}^{bn} \neq \mathbb{S}_{om}^{bn}$
  for $m < n$), not sufficiency. Under the standing model ($|h_1|^2 > |h_2|^2 > |h_3|^2 > 0$,
  $0 < \alpha_n < 1$, $\sum \alpha_n = 1$, $0 \le \zeta \le 1$, $\rho_t > 0$):
  1. Subset inclusion $\mathbb{S}_{on}^{bn} \subseteq \mathbb{S}_{om}^{bn}$ for some $m < n$
     already forces $I^o_{nm} \le I^o_{nn}$ and hence $R^o_{sn} = 0$ identically. This rules out $61$
     of the $76$ orders in $\mathbb{S}$, leaving only $15$ subset-free orders
     (`subsetFreeSecureOrders`). For example, $\mathcal{D}_{182} = \mathrm{algo1SystemDecodingOrder}\ 181$
     belongs to $\mathbb{S}$ yet satisfies $R^{182}_{s2} = R^{182}_{s3} = 0$ for all valid
     parameters.
  2. One of the $15$ subset-free orders, $\mathcal{D}_{70} = \mathrm{algo1SystemDecodingOrder}\ 69$,
     still admits no valid tuple $(\alpha, g, \zeta, \rho_t)$ yielding simultaneous positive secrecy
     rates for all three users, because simultaneous positivity of $R^{70}_{s2}$ and $R^{70}_{s3}$
     forces an algebraic contradiction with $|h_1|^2 > |h_2|^2 > |h_3|^2 > 0$.
  3. Consequently, exactly $14$ of the $216$ decoding orders (`allUserSecrecyOrders`, 0-based indices
     $\{9, 11, 27, 29, 33, 63, 65, 81, 83, 99, 101, 105, 119, 137\}$, including $\mathcal{D}_{10}$)
     can simultaneously achieve $R^o_{sn} > 0$ for all $n \in \{1, 2, 3\}$.
- **Lean 4 counterexamples & repair** (`Papers/arxiv_2103_16503/DecodingOrderStrategy.lean`):
  - Standing non-vacuity witness: `Papers.arxiv_2103_16503.nonvacuity_allUserSecrecyWitnessParams`.
  - Disproof for $\mathbb{S}$:
    - `Papers.arxiv_2103_16503.algo1SystemDecodingOrder_181_mem_secureDecodingOrders`,
    - `Papers.arxiv_2103_16503.nomaSecrecyRate_algo1SystemDecodingOrder_181_one_eq_zero`,
    - `Papers.arxiv_2103_16503.nomaSecrecyRate_algo1SystemDecodingOrder_181_two_eq_zero`,
    - `Papers.arxiv_2103_16503.not_forall_secureDecodingOrder_canAllUsersAchievePositiveSecrecy`.
  - Elimination of 61 non-subset-free orders and $\mathcal{D}_{70}$:
    - `Papers.arxiv_2103_16503.isSubsetFreeSecureOrder_of_forall_nomaSecrecyRate_pos`,
    - `Papers.arxiv_2103_16503.card_subsetFreeSecureOrders` ($= 15$),
    - `Papers.arxiv_2103_16503.card_secureDecodingOrders_sdiff_subsetFree` ($= 61$),
    - `Papers.arxiv_2103_16503.not_canAllUsersAchievePositiveSecrecy_algo1SystemDecodingOrder_69`.
  - Exact 14-order repair: `Papers.arxiv_2103_16503.allUserSecrecyOrders`,
    `Papers.arxiv_2103_16503.card_allUserSecrecyOrders` ($= 14$), and
    `Papers.arxiv_2103_16503.canAllUsersAchievePositiveSecrecy_iff_mem_allUserSecrecyOrders`.
- **Downstream impact**: All optimization definitions in Section IV (`(P1)`, `(P2)`, `(P3)`, Eqs.
  11–12, and benchmark comparisons) remain well-posed over $\mathbb{S}$ using `sSup` and are
  formalized in full in `SuboptimalOrder.lean` and `Optimization.lean`.

### 2. Existence and Uniqueness of Optimal Power Allocation in `(P3)` (`WCNC_draft.tex:279`)

- **Source statement**: Section V-B (`WCNC_draft.tex:279`) states: *"Now we present the numerical
  proof that the unique solution of PA exists for each secure decoding order $\mathcal{D}_{o}$ of
  set $\mathbb{S}$."*
- **Note**: On the open feasible two-parameter domain $(C3)$–$(C5)$ (`IsValidPA2`:
  $\alpha_1 + \alpha_2 < 1$, $0 < \alpha_1 < 1$, $0 < \alpha_2 < 1$), neither existence nor
  uniqueness holds for every $\mathcal{D}_o \in \mathbb{S}$:
  1. For $\mathcal{D}_{55} = \mathrm{algo1SystemDecodingOrder}\ 54 \in \mathbb{S}$, $U_2$ and $U_3$
     have identically zero secrecy rates for all valid parameters ($0 \le \zeta \le 1$), while $U_1$'s
     secrecy rate depends only on $\alpha_1$ (since $\alpha_2 + \alpha_3 = 1 - \alpha_1$ cancels out
     of $\mathbb{S}^{b1}_{55,m}$ and $\mathbb{S}^{a1}_{55,m}$). Hence $\mathcal{R}^{55}_s(\alpha_1,
     \alpha_2)$ is completely independent of $\alpha_2$ across all valid channel gains, refuting
     uniqueness unconditionally.
  2. At concrete valid parameters $g = (3, 2, 1)$, $\zeta = 1/10$, $\rho_t = 10$, the supremum of
     `(P3)` under $\mathcal{D}_{55}$ is $\mathcal{R}^{55*}_s = \log_2(31/21)$, which is approached as
     $\alpha_1 \to 1^-$ (boundary $\alpha_2, \alpha_3 \to 0$) and strictly unattained on `IsValidPA2`.
  3. Positively confirming Fig. 4 for the proposed sub-optimal order $\mathcal{D}_{10}$, `(P3)` does
     attain its supremum at an interior point in `IsValidPA2` at $g = (3, 2, 1)$, $\zeta = 1/10$,
     $\rho_t = 10$.
- **Lean 4 counterexamples & repair** (`Papers/arxiv_2103_16503/Optimization.lean`):
  - Membership and independence of $\alpha_2$:
    - `Papers.arxiv_2103_16503.algo1SystemDecodingOrder_54_mem_secureDecodingOrders`,
    - `Papers.arxiv_2103_16503.sumSecrecyRate_algo1SystemDecodingOrder_54_paFromPair_indep`.
  - Uniqueness and attainment disproofs:
    - `Papers.arxiv_2103_16503.not_existsUnique_optimalPA_algo1SystemDecodingOrder_54`,
    - `Papers.arxiv_2103_16503.sumSecrecyRate_algo1SystemDecodingOrder_54_lt_logb_31_21`,
    - `Papers.arxiv_2103_16503.optimalOrderSumSecrecyRate_algo1SystemDecodingOrder_54_concrete`,
    - `Papers.arxiv_2103_16503.not_exists_optimalPA_algo1SystemDecodingOrder_54`,
    - `Papers.arxiv_2103_16503.not_forall_secureDecodingOrder_exists_unique_optimalPA`.
  - Positive interior attainment for $\mathcal{D}_{10}$:
    - `Papers.arxiv_2103_16503.exists_optimalPA_suboptimalDecodingOrder_concrete`.
  - Supremum-based formulation of `(P3)` and Eqs. (11)–(12): `optimalOrderSumSecrecyRate` and
    `jointOptimalSumSecrecyRate` are defined via `sSup` over bounded nonempty achievable rate sets,
    so Section IV-C/D's two-stage joint optimization results hold without assuming interior
    attainment or uniqueness for every $\mathcal{D}_o \in \mathbb{S}$.

## Source & Attribution

- **Title**: Decoding Orders and Power Allocation for Untrusted NOMA: A Secrecy Perspective
- **Authors**: Sapna Thapar, Deepak Mishra, and Ravikant Saini
- **Copyright**: Copyright © 2021 Sapna Thapar, Deepak Mishra, and Ravikant Saini, retained under
  the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2103.16503 (`arXiv:2103.16503v1`, submitted 2021-03-30;
  DOI: `10.1109/WCNC45663.2020.9120802`, published in *2020 IEEE Wireless Communications and
  Networking Conference (WCNC)*).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is licensed and provided "as-is" without
  warranties or representations of any kind, as described in Section 5 of the Creative Commons
  Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2103_16503.lean` and
  `Papers/arxiv_2103_16503/` together with this `README.md` are an AI-generated
  formalization adapted from the source preprint `arXiv:2103.16503v1` by translating and
  formalizing its mathematical definitions, algorithms, optimization problems, and proofs in
  Lean 4. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Scope

All formalized definitions, lemmas, remarks, algorithmic equivalences, optimization properties,
and formalization notes disproofs in this package are proved inside `namespace Papers.arxiv_2103_16503` under
standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero external
megatheorems and zero open-conjecture hypotheses:

- **Formalized in full (Sections II–V)**:
  - **System model & physical channel laws (Section II-A)**: Path-loss mean channel power gain
    $\lambda_n = L_p d_n^{-e}$ (`nomaPathLossMean`), sorted channel power gains
    $|h_1|^2 > |h_2|^2 > |h_3|^2 > 0$ (`IsSortedChannelGains`), power allocation constraints
    $0 < \alpha_n < 1$ and $\sum_{n \in \mathcal{N}} \alpha_n = 1$ (`IsValidPowerAlloc`),
    superposition coding and received signal equations (`nomaTransmittedSignal`, Eq. 1;
    `nomaReceivedSignal`, Eq. 2) bridged to `InformationTheory.NomaChannel.superposedSignal`,
    complex Rayleigh fading power laws (`ProbabilityTheory.complexScalarRayleighLaw`,
    `ProbabilityTheory.expMeasure`), zero-mean/variance-$\sigma^2$ complex AWGN
    (`InformationTheory.complexGaussian1D`), and base-station transmit SNR $\rho_t = P_t / \sigma^2$
    (`nomaTransmitSNR`).
  - **Decoding order representation & Algorithm 1 (Section II-B)**: Permutation representation of
    single-user SIC decoding orders (`UserDecodingOrder 3`, $\mathbb{P} = \{P_1, \dots, P_6\}$,
    cardinality $3! = 6$) and $3 \times 3$ matrix representation of system decoding orders
    (`SystemDecodingOrder 3`, $\mathbb{D} = \{\mathcal{D}_1, \dots, \mathcal{D}_{216}\}$
    enumerated by `algo1SystemDecodingOrder` / `algo1Equiv`, cardinality $6^3 = 216$), including
    $\mathcal{D}_{216}$ (`conventionalDecodingOrder`) and $\mathcal{D}_{10}$
    (`suboptimalDecodingOrder`).
  - **SINR, rates & secrecy rates (Section II-C)**: Before/after decoding index sets
    $\mathbb{S}_{om}^{bn}$ (`decodedBefore`) and $\mathbb{S}_{om}^{an}$ (`decodedAfter`),
    imperfect-SIC interference fraction (`sicInterferenceFactor`) with subset antitonicity, SINR
    $\gamma^o_{nm}$ (`nomaSINR`, Eq. 3), achievable data rates $R^o_{nm} = \log_2(1 + \gamma^o_{nm})$
    (`nomaDataRate`, Eq. 4) bridged to `InformationTheory.NomaChannel.nomaInterfRate`, and achievable
    secrecy rates $R^o_{sn} = \{R^o_{nn} - \max_{m \in \mathcal{N} \setminus \{n\}} R^o_{nm}\}^+$
    (`nomaSecrecyRate`, Eq. 5).
  - **Conventional order analysis, Lemma 2 & Algorithm 2 (Section III & IV-A)**: Explicit
    $\mathcal{D}_{216}$ analysis (Eq. 6, Eq. 7, Lemma 1, and Remark 1), proving that no weaker user
    can achieve positive secrecy against a stronger user under $\mathcal{D}_{216}$ and that only
    $U_1$ achieves positive secrecy. Proof of Lemma 2 (Eqs. 8–9) establishing necessity of
    $\mathbb{S}_{on}^{bn} \neq \mathbb{S}_{om}^{bn}$ ($m < n$), Algorithm 2 (`algo2Check`,
    `algo2SecureDecodingOrders_eq_secureDecodingOrders`), and exact cardinality $|\mathbb{S}| = 76$
    (`card_secureDecodingOrders`).
  - **Sum secrecy rate, $\mathcal{D}_{10}$ & non-convexity (Section IV-A/B/C)**: Sum secrecy rate
    $\mathcal{R}^o_s = \sum_{n \in \mathcal{N}} R^o_{sn}$ (`sumSecrecyRate`, Eq. 10),
    equivalence of $(P1)$ and $(P2)$ (`achievableSumSecrecyRatesP1_eq_P2`), unique
    characterization and optimality properties of $\mathcal{D}_{10}$ from Insights (i) and (ii)
    (`eq_suboptimalDecodingOrder_iff`, `nomaDataRate_self_eq_suboptimalDecodingOrder_iff`,
    `nomaSecrecyRate_zero_le_suboptimalDecodingOrder`,
    `nomaDataRate_suboptimalDecodingOrder_one_zero_le`), simultaneous positive all-user secrecy
    witness (`exists_all_users_pos_secrecyRate_suboptimalDecodingOrder`), and non-convexity and
    non-concavity of secrecy rates over `IsValidPA2` (`not_convexOn_nomaSecrecyRate_user`,
    `not_convexOn_sumSecrecyRate`, `not_concaveOn_nomaSecrecyRate_two`,
    `not_concaveOn_sumSecrecyRate`).
  - **Optimization $(P3)$, joint optimization & Section V analysis (Sections IV-C/D & V)**:
    Per-order problem $(P3)$ via `sSup` (`orderAchievableRates`, `optimalOrderSumSecrecyRate`),
    two-stage joint optimization over $\mathbb{S}$ (`optimalOrderRateSet`,
    `jointOptimalSumSecrecyRate`, Eqs. 11–12), gain-monotonicity mechanisms for Section V-D
    (`nomaSINR_strictMono_gain`, `nomaDataRate_strictMono_gain`,
    `nomaSecrecyRate_anti_eavesdropperGain`), Section V constants ($L_p = 1$, $e = 3$, $\zeta = 0.1$,
    $-90\text{ dBm}$ via `RadioPropagation.dBmToWatts`), FPA/ODO/OPA benchmark dominance
    (`fpaSumSecrecyRate_le_opaSumSecrecyRate`, `fpaSumSecrecyRate_le_odoSumSecrecyRate`,
    `opaSumSecrecyRate_le_jointOptimalSumSecrecyRate`,
    `odoSumSecrecyRate_le_jointOptimalSumSecrecyRate`), and feasibility and monotonicity of
    `channelPowerAlloc`.
- **Amended Case-1 statement discrepancies (see `## Formalization Notes`)**:
  1. **Sufficiency of $\mathbb{S}$ (`WCNC_draft.tex:174, 225`)**: `IsSecureDecodingOrder`
     ($|\mathbb{S}| = 76$) is necessary but not sufficient for all-user positive secrecy; $61$ orders
     in $\mathbb{S}$ fail subset-freeness (e.g. $\mathcal{D}_{182}$) and $\mathcal{D}_{70}$ also
     fails (`not_forall_secureDecodingOrder_canAllUsersAchievePositiveSecrecy`,
     `not_canAllUsersAchievePositiveSecrecy_algo1SystemDecodingOrder_69`). The sharp feasible set is
     `allUserSecrecyOrders` of size $14$ (`canAllUsersAchievePositiveSecrecy_iff_mem_allUserSecrecyOrders`).
  2. **Existence and uniqueness of `(P3)` optimal PA (`WCNC_draft.tex:279`)**: Problem `(P3)` over
     the open simplex $(C3)$–$(C5)$ (`IsValidPA2`) neither has a unique maximizer nor an attained
     maximum for every $\mathcal{D}_o \in \mathbb{S}$, as disproved by $\mathcal{D}_{55} \in
     \mathbb{S}$ (`not_forall_secureDecodingOrder_exists_unique_optimalPA`); positive interior
     attainment for $\mathcal{D}_{10}$ (Fig. 4) is proved in
     `exists_optimalPA_suboptimalDecodingOrder_concrete`, and Eqs. (11)–(12) hold cleanly via
     `sSup`.
- **Empirical simulation plots (Section V)**:
  - The Monte Carlo simulation figures in Section V (Figs. 3–7, averaged over $10^4$ randomly
    generated Rayleigh fading channel realizations, including the numerical $\approx 27\text{ dB}$
    average performance gain reported in Fig. 7) are numerical illustrations rather than analytical
    theorems. All analytical objectives, constants, symbolic PA rules, and benchmark inequalities
    used in Section V are formalized. Note that in the plotted bar chart of Fig. 7 (`plot5.eps`),
    the `FPA` bars appear slightly taller than the `ODO` bars, whereas analytically
    `fpaSumSecrecyRate α₁ α₂ g ζ ρt ≤ odoSumSecrecyRate α₁ α₂ g ζ ρt` holds pointwise for every
    valid realization (`fpaSumSecrecyRate_le_odoSumSecrecyRate`) because $\mathcal{D}_{10} \in
    \mathbb{S}$ and `ODO` maximizes over $\mathbb{S}$ at the same fixed power allocation.

## Module Structure

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2103_16503/SystemModel.lean` | Section II (A–B), Algorithm 1, Fig. 1–2 | Downlink NOMA signal model (Eqs. 1–2), path-loss mean (`nomaPathLossMean`), complex Rayleigh fading and AWGN laws, channel gain sorting (`IsSortedChannelGains`), PA constraints (`IsValidPowerAlloc`), single-user and system decoding orders (`UserDecodingOrder`, `SystemDecodingOrder`, `userPermEquiv`, `algo1SystemDecodingOrder`, `algo1Equiv`), $\mathcal{D}_{216}$ and $\mathcal{D}_{10}$. |
| `Papers/arxiv_2103_16503/SecrecyRates.lean` | Section II-C, Section III-B | Before/after sets (`decodedBefore`, `decodedAfter`), SIC interference (`sicInterferenceFactor`) with subset antitonicity, SINR (`nomaSINR`, Eq. 3), data rates (`nomaDataRate`, Eq. 4), secrecy rates (`nomaSecrecyRate`, Eq. 5), `IsSecureDecodingOrder` / `secureDecodingOrders`, and `IsSubsetFreeSecureOrder` / `subsetFreeSecureOrders`. |
| `Papers/arxiv_2103_16503/DecodingOrderStrategy.lean` | Section III (A–B), Section IV-A, Algorithm 2 | Conventional order SINR (`nomaSINR_conventionalDecodingOrder`, Eq. 6), Eq. 7, Lemma 1, Remark 1, Lemma 2 (Eqs. 8–9), Algorithm 2 (`algo2PairPass`, `algo2Check`), `card_secureDecodingOrders : secureDecodingOrders.card = 76`, Case-1 disproof (`not_forall_secureDecodingOrder_canAllUsersAchievePositiveSecrecy`, $\mathcal{D}_{182}$, $\mathcal{D}_{70}$), and exact 14-order characterization (`allUserSecrecyOrders`). |
| `Papers/arxiv_2103_16503/SuboptimalOrder.lean` | Section IV (A–C) | Sum secrecy rate (`sumSecrecyRate`, Eq. 10), $(P1) \leftrightarrow (P2)$ (`IsValidPA2`, `paFromPair`, `achievableSumSecrecyRatesP1_eq_P2`), Insights (i)–(ii) for $\mathcal{D}_{10}$ (`DecodesSelfLast`, `DecodesOthersStrongToWeak`, `eq_suboptimalDecodingOrder_iff`, `nomaDataRate_self_eq_suboptimalDecodingOrder_iff`, `nomaSecrecyRate_zero_le_suboptimalDecodingOrder`), positive all-user secrecy witness, non-convexity and non-concavity (`not_convexOn_sumSecrecyRate`, `not_concaveOn_sumSecrecyRate`). |
| `Papers/arxiv_2103_16503/Optimization.lean` | Sections IV (C–D) and V | Uniform upper bounds, `(P3)` (`optimalOrderSumSecrecyRate`), joint optimization Eqs. 11–12 (`jointOptimalSumSecrecyRate`, `exists_optimal_secureDecodingOrder`, `exists_secureDecodingOrder_eq_jointOptimalSumSecrecyRate`), Case-1 `(P3)` disproof on $\mathcal{D}_{55}$ (`not_forall_secureDecodingOrder_exists_unique_optimalPA`), interior attainment on $\mathcal{D}_{10}$, gain monotonicity, Section V constants (`sectionVNoisePowerWatts`), FPA/ODO/OPA dominance, and `channelPowerAlloc`. |
| `Papers/arxiv_2103_16503.lean` | Umbrella | Re-exports `SystemModel`, `SecrecyRates`, `DecodingOrderStrategy`, `SuboptimalOrder`, and `Optimization`. |
