# Involutions under Bruhat order and labeled Motzkin paths (`arXiv:2106.06021v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Michael Coopman and Zachary Hamaker,
*Involutions under Bruhat order and labeled Motzkin paths* (`arXiv:2106.06021v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorem axioms.

## Source & Attribution

- **Title**: *Involutions under Bruhat order and labeled Motzkin paths*
- **Author(s)**: Michael Coopman, Zachary Hamaker
- **Copyright**: Copyright © 2021 Michael Coopman, Zachary Hamaker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.06021v1 (`arXiv:2106.06021v1`); European Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Reusable `PaperLib` Foundations (`PaperLib/GroupTheory/Coxeter/`)
- `PaperLib.GroupTheory.Coxeter.InvolutionBruhat`: Rising $2$-cycle pairs (`cycPairs`,
  `cycCount`), visible inversions (`visibleInversions`), the Hamaker--Marberg--Pawlowski identity
  $2|\widehat{\mathrm{Inv}}(\sigma)| = |\mathrm{Inv}(\sigma)| + c(\sigma)$
  (`two_mul_card_visibleInversions_of_involutive`, `ellHat_eq_card_visibleInversions`,
  `ellHatFPF_eq_card_visibleInversions_sdiff`), induced strong Bruhat posets `InvolutionBruhat n`
  and `FPFInvolutionBruhat n`, perfect-matching equivalence and cardinality $(2n - 1)!!$, and poset
  rank generating polynomial `Order.rankGenPoly`.
- `PaperLib.GroupTheory.Coxeter.InvolutionBruhatDescent`: Coxeter Bruhat subword cancellation
  at common ascents (`bruhatLE_of_bruhatLE_mul_simple_of_not_isRightDescent`) and Incitti's
  reflection-step operator `InvolutionBruhat.reflStep` with its order, length, descent, and
  $\hat{\ell}$-rank identities.
- `PaperLib.GroupTheory.Coxeter.InvolutionBruhatGraded`: Incitti's $\mathbb{N}$-grading of
  `InvolutionBruhat n` by `ellHat` (`InvolutionBruhat.instGradeMinOrder`) and the
  Deodhar--Srinivasan minimum element `fpfBot` and $\mathbb{N}$-grading of `FPFInvolutionBruhat n`
  by `ellHatFPF` (`FPFInvolutionBruhat.instGradeMinOrder`).

### Paper Formalization Modules (`Papers/arxiv_2106_06021/`)
- [Motzkin.lean](Papers/arxiv_2106_06021/Motzkin.lean): Step heights `stepHeight`, down-step labelings `MotzkinLabeling`,
  `LabeledMotzkinPath`, `LabeledDyckPath`, statistic `statH`, generating polynomials `polyH` and
  `polyHTilde`, product expansion `polyH_eq_prod`, Dyck-path relation `dyck_polyH_eq`, Watson's
  down-step height identity `stepHeight_downStepPos` and `watson_polyHTilde_eq`, Figure 2 witness
  `fig2_motzkin_witness`, and step-coordinate erratum witness `literal_swapped_motzkin_unreachable`.
- [Biane.lean](Papers/arxiv_2106_06021/Biane.lean): Biane's involution bijection `bianeEquiv` and its FPF/Dyck restriction
  `fpfBianeEquiv`, Class 1 / Class 2 visible-inversion partition (`visibleInversionsClass1_card_eq`,
  `visibleInversionsClass2_card_eq`), main rank identity `statH_bianeEquiv_eq_ellHat`,
  `sum_polyH_eq_sum_ellHat`, `sum_dyck_polyH_eq_sum_ellHatFPF`, Figure 2 bijection witness
  `bianeEquiv_fig2Sigma`, weak-order cover relation `InvolutionWeakCover`, all six Figure 3 cover
  rows (`involutionWeakCover_row1`..`involutionWeakCover_row6`) plus Row 6 counterexample
  `figWeak_row6_counterexample`, and Figure 1 poset witnesses (`card_involutionBruhat_four`,
  `figBruhat_dashed_edges`).
- [WatsonRook.lean](Papers/arxiv_2106_06021/WatsonRook.lean): English-notation Young diagram `watsonYoungDiagram` cut out by
  a Dyck path, `FullRookPlacement`, and explicit greedy rook-placement bijection
  `labeledDyckPathEquivRookPlacement`.
- [EthiopianGame.lean](Papers/arxiv_2106_06021/EthiopianGame.lean): Reverse-crossout dynamics (`aliceFirstReverseStep`,
  `bobFirstReverseStep`), forward eating sequences (`aliceFirstAlicePos`, `aliceFirstBobPos`,
  `bobFirstAlicePos`, `bobFirstBobPos`), allocations `ethiopianAlloc` and `bobFirstAlloc`,
  exponential lexicographic utilities, and backward-induction subgame-perfect equilibrium uniqueness
  (`IsSubgamePerfect`, `isSubgamePerfect_iff_eq_revOutcome`, `isSubgamePerfect_aliceFirst`,
  `isSubgamePerfect_bobFirst`).
- [EthiopianCount.lean](Papers/arxiv_2106_06021/EthiopianCount.lean): Repaired Billera--Levine--M\'esz\'aros paths
  `labeledDeltaA`, `labeledDeltaB`, and `toLabeledDyckPathHatB`, Proposition 4.1 (`prop_ethiopian`),
  fairness and $k$-fairness (`IsFair`, `FairDeviationCount`, `fairDeviationCount_eq_zero_iff`),
  Remark 4.4 (`isFair_iff_seq_eq`), Proposition 4.3 (`prop_ethiopian_order`), and FPF fairness
  (`isFair_of_isPerfectMatching`).
- [EthiopianBijection.lean](Papers/arxiv_2106_06021/EthiopianBijection.lean): Down-step matching permutation `dyckMatch`,
  explicit bijection `fairPermEquivPairLabeledDyck` between fair permutations of length $2n$ and
  pairs of labeled Dyck paths, `card_fairPerm_eq`, worked example `tau_example`, and Section 4.2
  errata counterexamples (`literal_823_not_dyck`, `literal_828_oob`,
  `literal_835_refutes_prop_ethiopian`, `literal_917_false_claim`).
- [RankIdentities.lean](Papers/arxiv_2106_06021/RankIdentities.lean): Graded poset rank generating functions
  (`rankGenPoly_involutionBruhat_eq`, `rankGenPoly_fpfInvolutionBruhat_eq`, `thm_main`), Section 2.1
  worked example `sec2Sigma_witness`, even-length Dyck path theorem `even_of_dyckPath`, Remark 3.2
  covering property `statH_bianeEquiv_of_covBy` and $\mathbb{N}$-graded weak-order poset
  `InvolutionWeakPoset` (`InvolutionWeakPoset.instGradeMinOrder`, `InvolutionWeakPoset.rankGenPoly_eq`),
  Corollary 4.2 (`cor_biane_eq_ethiopian`), and Corollary 4.5 (`cor_ethiopian_count`).
- [DeodharSrinivasan.lean](Papers/arxiv_2106_06021/DeodharSrinivasan.lean): Three-term recurrence
  `rankGenPoly_involutionBruhat_rec`, closed-form FPF product
  `rankGenPoly_fpfInvolutionBruhat_eq_prod`, full Corollary 1.2 (`cor_watson`), Equation (3.1)
  (`eq_BLM`), Equation (4.1) (`eq_watson`), modified statistic identity
  `statHTilde_bianeEquiv_eq_ellHatFPF`, and both equalities of Section 4.3 Equation (4.2)
  (`eq_deodhar_involution`, `dsInvolutionSum_eq_dsMotzkinSum`, `eq_deodhar`, `eq_deodhar_motzkin`).

## Theorem-by-Theorem Correspondence

| Paper Reference | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| **Theorem 1.1** (`t:main`) | $\sum_{\mu \in \mathcal{M}_n} H[\mu; q] = R_{\mathcal{I}_n}(q)$ | `thm_main`, `sum_polyH_eq_sum_ellHat` |
| **Corollary 1.2** (`c:watson`) | $\sum_{\delta \in \mathcal{D}_{2n}} H[\delta; q] = q^n R_{\mathcal{I}^{FPF}_{2n}}(q) = q^n \prod_{k=1}^n [2k-1]_q$ | `cor_watson`, `sum_dyck_polyH_eq_sum_ellHatFPF` |
| **Proposition 2.1** (`p:graded`) | $(\mathcal{I}_n, \le)$ and $(\mathcal{I}^{FPF}_{2n}, \le)$ are graded by $\hat{\ell}$ and $\hat{\ell}^{FPF}$ | `InvolutionBruhat.instGradeMinOrder`, `FPFInvolutionBruhat.instGradeMinOrder` |
| **Proposition 2.2** | $\hat{\ell}(\sigma) = |\widehat{\mathrm{Inv}}(\sigma)|$ and $\hat{\ell}^{FPF}(\sigma) = |\widehat{\mathrm{Inv}}(\sigma) \setminus \mathrm{Cyc}(\sigma)|$ | `ellHat_eq_card_visibleInversions`, `ellHatFPF_eq_card_visibleInversions_sdiff` |
| **Eq. (2.1) & Recurrences** | $R_{\mathcal{I}^{FPF}_{2n}}(q) = [2n-1]_q!!$ and $R_{\mathcal{I}_{n+2}}(q) = R_{\mathcal{I}_{n+1}}(q) + q[n+1]_q R_{\mathcal{I}_n}(q)$ | `rankGenPoly_fpfInvolutionBruhat_eq_prod`, `rankGenPoly_involutionBruhat_rec` |
| **Section 2.2 & Eq. (2.2)--(2.3)** | Biane bijection $\phi : \mathcal{I}_n \to \mathcal{M}_n^L$, product formula for $H[\mu; q]$, Dyck shift $q^n \tilde{H}[\delta; q]$ | `bianeEquiv`, `fpfBianeEquiv`, `polyH_eq_prod`, `dyck_polyH_eq` |
| **Section 3 Proof & Eq. (3.1)** | $H(\phi(\sigma)) = \hat{\ell}(\sigma)$ via Class 1 / Class 2 and $\sum_{\delta \in \mathcal{D}_{2n}} \tilde{H}[\delta; q] = \prod_{k=1}^n [2k-1]_q$ | `statH_bianeEquiv_eq_ellHat`, `eq_BLM` |
| **Remark 3.2 & Figure 3** | Cover step $H(\phi(\sigma)) = H(\phi(\tau)) + 1$, graded weak order $(\mathcal{I}_n, \le_W)$, 6 weak-cover rows | `statH_bianeEquiv_of_covBy`, `InvolutionWeakPoset.rankGenPoly_eq`, `involutionWeakCover_row1`..`row6` |
| **Section 4.1 & Eq. (4.1)** | Down-step height $d_i(\delta) - 2i + 1$, Watson's identity, and Young-diagram rook bijection | `stepHeight_downStepPos`, `watson_polyHTilde_eq`, `eq_watson`, `labeledDyckPathEquivRookPlacement` |
| **Section 4.2 Game** | Subgame-perfect backward-induction optimality of Ethiopian dinner game | `isSubgamePerfect_iff_eq_revOutcome`, `isSubgamePerfect_aliceFirst`, `isSubgamePerfect_bobFirst` |
| **Proposition 4.1** (`p:ethiopian`) | $(\delta^A(\pi), \lambda^A) = (\hat{\delta}^B(\pi), \lambda^B) \iff \pi \in \mathcal{I}^{FPF}_{2n}$ | `prop_ethiopian` |
| **Corollary 4.2** | For $\tau \in \mathcal{I}^{FPF}_{2n}$, $\phi(\tau) = (\delta^A(\tau), \lambda^A) = (\hat{\delta}^B(\tau), \lambda^B)$ | `cor_biane_eq_ethiopian` |
| **Proposition 4.3 & Remark 4.4** | $\pi \in \mathfrak{S}_{2n}$ is fair $\iff \hat{\delta}^B(\pi)$ is a labeled Dyck path $\iff$ identical move sequences | `prop_ethiopian_order`, `isFair_iff_seq_eq`, `isFair_of_isPerfectMatching` |
| **Corollary 4.5** (`c:ethiopian_count`) | Fair permutations of length $2n$ have cardinality $(2n - 1)!!^2$ | `cor_ethiopian_count`, `fairPermEquivPairLabeledDyck`, `card_fairPerm_eq` |
| **Section 4.3 & Eq. (4.2)** (`eq:deodhar`) | $\binom{n}{k}_q = \sum_{\sigma \in \mathcal{I}_n} (q-1)^{c(\sigma)} q^{\hat{\ell}^{FPF}(\sigma)} \binom{n-2c(\sigma)}{k-c(\sigma)} = \sum_{\mu \in \mathcal{M}_n} (q-1)^{s(\mu)} \tilde{H}[\mu; q] \binom{n-2s(\mu)}{k-s(\mu)}$ | `eq_deodhar`, `eq_deodhar_involution`, `eq_deodhar_motzkin` |

## Formalization Notes

Six source discrepancies/errata in `arXiv1.tex` (at lines `314`, `745-806`, `823`, `828`, `835/856`,
and `917`) are documented below in full detail with counterexample/obstruction witnesses and repaired
statements.

All declarations in this formalization of Michael Coopman and Zachary Hamaker,
*Involutions under Bruhat order and labeled Motzkin paths* (`arXiv:2106.06021v1`), compile without
`sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorem axioms.

During line-by-line verification against the LaTeX source (`arXiv1.tex`), six concrete
mathematical discrepancies/errata and two minor typographical slips were identified, refuted by
machine-checked counterexample/obstruction witnesses where literal statements fail, and repaired
with sharp proved theorems.

---

### 1. Mathematical Source Discrepancies (Refuted by Counterexample & Repaired)

### E1. Swapped $(x, y)$ step coordinates in Motzkin path prose (`arXiv1.tex:314`)
- **Source text (`arXiv1.tex:314`):** Defines a Motzkin path of length $n$ from $(0, 0)$ to $(n, 0)$
  using step vectors $U = (1, 1)$, $D = (-1, 1)$, and $L = (0, 1)$.
- **Mathematical issue:** Under literal step vectors $(1, 1)$, $(-1, 1)$, and $(0, 1)$, every step
  increments the second coordinate by $+1$, so any path of $n > 0$ steps starting at $(0, 0)$ ends
  at $y$-coordinate $n \neq 0$ and cannot reach $(n, 0)$. The authors reversed $(\Delta x, \Delta y)$
  into $(\Delta y, \Delta x)$ on $D$ and $L$, whereas Figure 2 (`arXiv1.tex:384-396`) draws standard
  steps $(1, 1)$, $(1, 0)$, and $(1, -1)$ from $(0, 0)$ to $(11, 0)$.
- **Lean obstruction witness:** `Papers.arxiv_2106_06021.literal_swapped_motzkin_unreachable`
  ([Motzkin.lean](Papers/arxiv_2106_06021/Motzkin.lean)).
- **Repaired formalization:** Uses canonical Motzkin paths `Combinatorics.MotzkinPath n 0 0` with
  non-trivial witness `Papers.arxiv_2106_06021.fig2_motzkin_witness` ([Motzkin.lean](Papers/arxiv_2106_06021/Motzkin.lean)).

### E2. Label update in Row 6 of Figure 3 (`arXiv1.tex:745-806`)
- **Source text (`arXiv1.tex:786-801`):** In Row 6 of Figure 3 (depicting weak-order covers
  $\tau \lessdot_W \sigma$ when $i < i + 1 < \ell < m$ with $\tau(i) = \ell$ and
  $\tau(i + 1) = m$), the diagram labels down steps $(\ell, m)$ by $(k, j)$ in $\phi(\tau)$ and by
  $(j + 1, k)$ in $\phi(\sigma)$ (copying the label swap from Row 5).
- **Mathematical issue:** Under $\sigma = s_i \tau s_i$, $\sigma(\ell) = i + 1$ and
  $\sigma(m) = i$. For $t > \ell$ with $t \neq m$, $\sigma(t) = \tau(t) \notin \{i, i + 1\}$, so
  $\sigma(t) \le i + 1 \iff \tau(t) \le i$, while at $t = m > \ell$ one gains $\sigma(m) = i \le i + 1$
  whereas $\tau(m) = i + 1 > i$. Hence $\lambda_\ell(\sigma) = \lambda_\ell(\tau) + 1 = k + 1$, and
  for $t > m$, $\sigma(t) \le i \iff \tau(t) \le i + 1$, so $\lambda_m(\sigma) = \lambda_m(\tau) = j$.
  Whenever an arc crosses from $< i$ into $(\ell, m)$, $k \neq j$ and $(k + 1, j) \neq (j + 1, k)$.
- **Lean counterexample witness:** `Papers.arxiv_2106_06021.figWeak_row6_counterexample`
  ([Biane.lean](Papers/arxiv_2106_06021/Biane.lean)) on $\tau = (0\;4)(1\;3)(2\;5) \in \mathcal{I}_6$ and
  $\sigma = s_1 \tau s_1 = (0\;4)(1\;5)(2\;3)$, where $(\lambda_3(\tau), \lambda_5(\tau)) = (2, 1)$
  and $(\lambda_3(\sigma), \lambda_5(\sigma)) = (3, 1) \neq (2, 2)$.
- **Repaired theorem:** `Papers.arxiv_2106_06021.involutionWeakCover_row6` ([Biane.lean](Papers/arxiv_2106_06021/Biane.lean)),
  proving $\lambda_\ell(\sigma) = \lambda_\ell(\tau) + 1$ and $\lambda_m(\sigma) = \lambda_m(\tau)$.

### E3. Forward $\pi_i$ instead of inverse $\pi^{-1}_i$ in $\delta^A(\pi)$ (`arXiv1.tex:822-825`)
- **Source text (`arXiv1.tex:822-825`):** Defines $\delta^A_i = D$ if $w(\pi_i) = A$ and $U$
  otherwise.
- **Mathematical issue:** In the Billera--Levine--M\'esz\'aros construction (and the paper's own
  worked example at `arXiv1.tex:837-866` and red caption `arXiv1.tex:902` writing $\sigma^{-1}_i$),
  step $i$ of $\delta^A$ records who ate the morsel of *value* $i$, i.e., position $\pi^{-1}(i)$,
  not $w(\pi_i)$. Using $w(\pi_i)$ does not even produce a valid Dyck path in general.
- **Lean counterexample witness:** `Papers.arxiv_2106_06021.literal_823_not_dyck`
  ([EthiopianBijection.lean](Papers/arxiv_2106_06021/EthiopianBijection.lean)) on $\pi = [1, 3, 0, 2] \in \mathfrak{S}_4$, where the
  literal rule starts with a down step at $i = 0$ and admits no `DyckPath`.
- **Repaired definition & non-degenerate witness:** `Papers.arxiv_2106_06021.deltaAStep` and
  `Papers.arxiv_2106_06021.deltaAPath` ([EthiopianCount.lean](Papers/arxiv_2106_06021/EthiopianCount.lean), verified on $\tau \in \mathfrak{S}_{10}$ in
  `Papers.arxiv_2106_06021.tau_example`, [EthiopianBijection.lean](Papers/arxiv_2106_06021/EthiopianBijection.lean)).

### E4. Index shift $w(j + 1)$ instead of $w(j - 1)$ in $\delta^B(\pi)$ (`arXiv1.tex:827-830`)
- **Source text (`arXiv1.tex:827-830`):** Defines $\delta^B_j = D$ if $w(j + 1) = B$ or
  $j = 2n + 2$, and immediately remarks on line 832: *"Note by construction that $\delta^B_1 = U$."*
- **Mathematical issue:** For $1$-based $j \in \{1, \dots, 2n + 2\}$, $w(j + 1)$ evaluates $w(2)$ at
  $j = 1$ (contradicting $\delta^B_1 = U$ whenever $w(2) = B$) and evaluates $w(2n + 2)$ out of
  bounds at $j = 2n + 1$. Both line 832, line 835 ($\pi_{j-1}$), line 902 ($\sigma_{j-1}$), and the
  TikZ diagram (`arXiv1.tex:885-888`) confirm the intended condition is $j > 1$ and $w(j - 1) = B$
  (or $j = 2n + 2$).
- **Lean obstruction witness:** `Papers.arxiv_2106_06021.literal_828_oob`
  ([EthiopianBijection.lean](Papers/arxiv_2106_06021/EthiopianBijection.lean)).
- **Repaired definition & non-degenerate witness:** `Papers.arxiv_2106_06021.deltaBStep` and
  `Papers.arxiv_2106_06021.deltaBPath` ([EthiopianCount.lean](Papers/arxiv_2106_06021/EthiopianCount.lean), verified in `Papers.arxiv_2106_06021.tau_example`,
  [EthiopianBijection.lean](Papers/arxiv_2106_06021/EthiopianBijection.lean)).

### E5. Reversed inequalities in $\lambda^A(i)$ (`arXiv1.tex:835`) and TikZ label (`arXiv1.tex:856`)
- **Source text (`arXiv1.tex:835`):** Defines
  $\lambda^A(i) = 1 + \#\{k < i : \delta^A_k = D,\; \pi^{-1}_k > \pi^{-1}_i\}$, and prints label
  `3` at step $7$ of $\delta^A(\tau)$ in `arXiv1.tex:856`.
- **Mathematical issue:** Comparing with $\lambda^B(j) = 1 + \#\{\ell > j : \delta^B_\ell = D,\;
  \pi_{j-1} > \pi_{\ell-1}\}$ and Proposition 4.1 (`p:ethiopian`), $\lambda^A(i)$ must count right
  inversions $k > i$ with $\delta^A_k = D$ and $\pi^{-1}_k < \pi^{-1}_i$. Under the literal
  $k < i, \pi^{-1}_k > \pi^{-1}_i$ formula, $\lambda^A$ can exceed step height $h_i(\delta^A)$ and
  disagree with $\lambda^B$ on fixed-point-free involutions, refuting Proposition 4.1. Moreover, for
  $\tau = 9\;4\;3\;2\;8\;10\;7\;5\;1\;6$ at $1$-based step $i = 7$ (red label $\tau^{-1}_7 = 7$),
  all three subsequent down steps $k \in \{8, 9, 10\}$ have red values $\{5, 1, 6\} < 7$, so
  $\lambda^A(7) = 1 + 3 = 4$ (height $h_7(\delta^A) = 4$), whereas TikZ line 856 prints `3`.
- **Lean counterexample & example witnesses:**
  `Papers.arxiv_2106_06021.literal_835_refutes_prop_ethiopian` (on
  $\pi = (0\;3)(1\;2) \in \mathcal{I}^{FPF}_4$, where literal $\lambda^A$ gives $2 > 1 = h_4(\delta^A)$
  and disagrees with $\lambda^B = 1$) and `Papers.arxiv_2106_06021.tau_example`
  ([EthiopianBijection.lean](Papers/arxiv_2106_06021/EthiopianBijection.lean)).
- **Repaired theorem:** `Papers.arxiv_2106_06021.deltaALabel0_lt_stepHeight` and
  `Papers.arxiv_2106_06021.prop_ethiopian` ([EthiopianCount.lean](Papers/arxiv_2106_06021/EthiopianCount.lean)).

### E6. Incorrect monotonicity claim $\pi(b_i) < \pi(b_j)$ in the proof of Proposition 4.1 (`arXiv1.tex:917`)
- **Source text (`arXiv1.tex:917`):** In the proof of Proposition 4.1, asserts that
  $\lambda^A = \lambda^B$ if and only if $\pi(b_i) < \pi(b_j)$ for $i < j$, and equates this on
  line 918 with $\pi \in \mathcal{I}^{FPF}_{2n}$.
- **Mathematical issue:** Proposition 4.1's statement is true (under E3--E5), but the proof's
  intermediate claim $\pi(b_i) < \pi(b_j)$ is false even for fixed-point-free involutions: on
  $\pi = (1\;4)(2\;3) \in \mathcal{I}^{FPF}_4$, $w^{-1}(B) = \{3 < 4\}$ has $\pi(3) = 2 > 1 = \pi(4)$.
  In reality, given $\pi(A) = B$ and $\pi(B) = A$, $\lambda^A(b_j) = \lambda^B(b_j)$ equates the
  right-inversion Lehmer codes of the two bijections $b_j \mapsto \pi^{-1}(b_j)$ and
  $b_j \mapsto \pi(b_j)$ from $B$ to $A$, which uniquely forces $\pi^{-1}|_B = \pi|_B$, hence
  $\pi^2 = \mathrm{id}$.
- **Lean counterexample witness:** `Papers.arxiv_2106_06021.literal_917_false_claim`
  ([EthiopianBijection.lean](Papers/arxiv_2106_06021/EthiopianBijection.lean)).
- **Repaired proof:** Proved unconditionally via Lehmer right-inversion injectivity
  (`perm_eq_of_rightInv_eq`) in `Papers.arxiv_2106_06021.prop_ethiopian`
  ([EthiopianCount.lean](Papers/arxiv_2106_06021/EthiopianCount.lean)).

---

### 2. Minor Typographical & Indexing Notes

- **Figure 3 Row 1 height-dependent label (`arXiv1.tex:542`):** The diagram draws Row 1 at
  height $0$ with down-step label `1`. In general, when $k$ arcs already cross $(i, i+1)$
  (i.e. `bianePrefixHeight τ i = k`), the new down step at $i+1$ has label `k + 1`.
  `Papers.arxiv_2106_06021.involutionWeakCover_row1` ([Biane.lean](Papers/arxiv_2106_06021/Biane.lean)) proves this
  general height-dependent formula `bianePrefixHeight τ (strand i).val + 1`.
- **Unbound summation variable in Equation (2.1) (`arXiv1.tex:255`):** Writes
  $R_{\mathcal{I}^{FPF}_{2n}}(q) = \sum_{\tau \in \mathcal{I}^{FPF}_{2n}} q^{\hat{\ell}^{FPF}(\sigma)}$
  with exponent variable $\sigma$ instead of the bound variable $\tau$. Formalized cleanly as
  `Papers.arxiv_2106_06021.rankGenPoly_fpfInvolutionBruhat_eq` ([RankIdentities.lean](Papers/arxiv_2106_06021/RankIdentities.lean)).
- **Summation set notation in Equation (2.2) (`arXiv1.tex:349`) and length in Corollary 4.5 proof (`arXiv1.tex:967`):**
  Line 349 writes $(\mu, \lambda) \in \mathcal{M}_n$ instead of $\mathcal{M}_n^L$, and line 967
  writes *"pairs of labelled Dyck paths of length $n$"* instead of length $2n$ (i.e., semilength
  $n$). Both are clear from context and formalized with exact types (`MotzkinLabeling μ` and
  `LabeledDyckPath n × LabeledDyckPath n`).
- **Negative lower-index convention in Equation (4.2) (`arXiv1.tex:980`):** In the
  Deodhar--Srinivasan identity, $\binom{n - 2c(\sigma)}{k - c(\sigma)}$ vanishes mathematically when
  $k < c(\sigma)$. Because `Nat.sub` in Lean 4 truncates $k - c(\sigma)$ to $0$ (where
  `Nat.choose m 0 = 1`), `dsInvolutionSum` and `dsMotzkinSum` ([DeodharSrinivasan.lean](Papers/arxiv_2106_06021/DeodharSrinivasan.lean))
  explicitly guard `c ≤ k` (`s(μ) ≤ k`) so `eq_deodhar` holds unconditionally for all $n, k \in \mathbb{N}$.
