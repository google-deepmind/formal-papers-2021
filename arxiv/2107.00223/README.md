# Exponential Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kei Uchizawa and Haruki Abe, *"Exponential Lower Bounds for
Threshold Circuits of Sub-Linear Depth and Energy"* (`arXiv:2107.00223`).

## Source & Attribution

- **Title**: *Exponential Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy*
- **Author(s)**: Kei Uchizawa, Haruki Abe
- **Copyright**: Kei Uchizawa and Haruki Abe
- **Source**: https://arxiv.org/abs/2107.00223 (`arXiv:2107.00223`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2107_00223` and are re-exported from
`Papers/arxiv_2107_00223.lean`. The formalization directly reuses canonical circuit, weighted
threshold, communication matrix, linear algebra, and special-function definitions from `Cslib`,
`CslibFrontier`, and `Mathlib` (including `Cslib.Circuits.Circuit`,
`Cslib.Circuits.Boolean.WeightedThreshold`, `Cslib.communicationMatrix`, `Cslib.disjointness`,
`Cslib.sum_choose_le_exp_one_mul_div_pow`, `Matrix.rank`, and `Real.sigmoid`).

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2107_00223/Defs.lean` | Two-party threshold circuits (`ThresholdCircuit`), `energy`, integer weight bounds (`HasIntWeightsLe`, `HasSimpleIntWeightsLe`), communication matrices (`commMatrix`, `circuitCommMatrix`), and Boolean functions `disjK`, `disj`, `cd`, `coincidence`, `eqFun`. |
| `Papers/arxiv_2107_00223/MatrixRank.lean` | Matrix rank subadditivity & Hadamard product bound (Fact 1), exact rank of `DISJ_{n,k}` and `DISJ_n` via Möbius factorization (Theorem 4), exact rank of `CD_n` and `¬DISJ_n` (Corollary 5), and exact rank of `EQ_n`. |
| `Papers/arxiv_2107_00223/LowerBound.lean` | Threshold-conjunction rank bound (Claim 7), internal representations and repaired inclusion-exclusion factorization (Claim 8) with counterexample to the literal `\|T\| ≤ e - 1` cutoff, main rank lower bound (Theorems 1 & 6), and exponential size lower bounds for `CD_n`, `DISJ_n`, `¬DISJ_n`, and `EQ_n` (Corollaries 9–10). |
| `Papers/arxiv_2107_00223/SelectiveNeural.lean` | Selective neural sets (`SelectiveNeuralSet`, `PairSelectiveNeuralSet`), `IsPiecewise`, universal selective neural set construction (Theorem 11), layered inhibitory threshold-circuit builder (Claim 16), and piecewise upper bound (Lemma 12). |
| `Papers/arxiv_2107_00223/UpperBound.lean` | Block coincidence gate (Claim 17), explicit tight upper bounds for `DISJ_n`, `CD_n`, `¬DISJ_n` (Theorems 2 & 13) and `EQ_n` (Theorem 14), zero-weight witness, and non-degenerate joint non-vacuity witness for Theorem 1 / Corollary 9. |
| `Papers/arxiv_2107_00223/BinarySearch.lean` | Interval silent ranges (`HasSilentRange`), ReLU and linear-discretized sigmoid silent ranges, discretized neural circuits (`DiscretizedCircuit`, `discretizedEnergy`, `HasDiscretizedWeightBound`), balanced binary search trees (`BSTree`), and Claims 18–19. |
| `Papers/arxiv_2107_00223/DiscretizedEmbed.lean` | Sparse threshold gate specs, topological BST embedding into `Program WeightedThreshold.signature`, and prefix simulation invariants. |
| `Papers/arxiv_2107_00223/DiscretizedSim.lean` | Full Appendix 7.6 simulation theorem (`exists_thresholdCircuit_simulating_discretized`) converting any silent-range discretized circuit into an equivalent threshold circuit. |
| `Papers/arxiv_2107_00223/Discretized.lean` | Polylogarithmic rank lower bound for general silent-range discretized circuits (Theorem 15) and linearly discretized sigmoid circuits (Theorem 3), plus a non-degenerate joint non-vacuity witness. |

## Paper-to-Lean Correspondence

| Paper Result (`disj.tex`) | Lean Declaration (`Papers.arxiv_2107_00223.*`) |
| --- | --- |
| Fact 1(i) (`fac:basic`, L364–367) | `rank_add_le`, `rank_sum_le` |
| Fact 1(ii) (`fac:basic`, L364–367) | `rank_hadamard_le`, `rank_hadamardProd_le` |
| Theorem 4 (`thm:rank_of_disj`, L370–374) | `rank_disjK_field`, `rank_disjK`, `rank_disj_field`, `rank_disj` |
| Corollary 5 (`thm:rank_of_conj`, L378–382) | `rank_cd_field`, `rank_cd`, `rank_coincidence_field`, `rank_coincidence` |
| Equality rank (`disj.tex:552`) | `rank_eqFun_field`, `rank_eqFun` |
| Claim 7 (`clm:UB_RankofTP`, L488–490) | `rank_thresholdAndMatrix_le` |
| Claim 8 (`clm:M_P=Prod_H`, L506–510) | `repMatrix_eq_hadamardProd_inclExcl` (repaired cutoff `\|T\| ≤ e`); counterexample to `\|T\| ≤ e - 1`: `exists_counterexample_claim_M_P_sub_one` |
| Theorem 1 (`thm:Intro`, L118–123) | `log_rank_circuitCommMatrix_le` (`10 ≤ e`), `rank_circuitCommMatrix_le` |
| Theorem 6 (`thm:LB_size`, L400–405) | `thm_LB_size` (`11 ≤ e`) |
| Corollary 9 (`cor:LB_conj`, L129–139, 541–547) | `cor_LB_conj`, `cor_LB_disj`, `cor_LB_coincidence` |
| Corollary 10 (`cor:LB_eq`, L552–561) | `cor_LB_eq` |
| Theorem 11 (`thm:neuralset`, L613–615) | `exists_selectiveNeuralSet` |
| Claim 16 (`clm:g^B_kl=F^B_kl`, L784–794) | `exists_layeredCircuit_of_neuralSets` (per-gate inhibition invariant proved internally in `LayeredBuild.eval_gate`) |
| Lemma 12 (`lem:UB`, L621–630) | `lem_UB_ceil`, `lem_UB` |
| Claim 17 (`clm:g_computes_F^B`, L856–878) | `coincidenceBlockGate_eval`, `coincidenceBlockGate_inhibitMargin` |
| Theorem 2 (`thm:Intro_UP`, L145–154) | `thm_Intro_UP`, `thm_UB_disj_family_ceil` |
| Theorem 13 (`thm:UB_conj`, L633–642) | `thm_UB_conj`, `thm_UB_coincidence` |
| Theorem 14 (`thm:UB_eq`, L645–654) | `thm_UB_eq_ceil`, `thm_UB_eq` |
| Claim 18 (`clm:t_max<p`, L990–996) | `claim_t_max_le_p` |
| Claim 19 (`clm:p<t_max`, L1049–1050) | `claim_p_lt_t_max` |
| Appendix 7.6 simulation (L934–1065) | `exists_thresholdCircuit_simulating_discretized` |
| Theorem 15 (`thm:LB_discretizer`, L661–666) | `thm_LB_discretizer` |
| Theorem 3 (`thm:Intro_Dscr`, L171–176) | `thm_Intro_Dscr` |

## Formalization Notes

During formalization of `arXiv:2107.00223`, four minor technical points in the source manuscript
required clarification or local repair; all main theorems and corollaries hold cleanly as stated
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Inclusion-exclusion cardinality cutoff in Claim 8 (`clm:M_P=Prod_H`, `disj.tex:499,506-510,734-746`)**:
   In `disj.tex:499`, the family $\mathcal{T}(Q_l)$ is defined with cardinality cutoff
   $|T| \le e - 1$, reflecting that any input with $g^{\mathrm{clf}}(\vec{a}, \vec{b}) = 1$ has at
   most $e - 1$ active gates below level $d$. However, on an input $(\vec{a}, \vec{b})$ where
   $g^{\mathrm{clf}}(\vec{a}, \vec{b}) = 0$, a lower level $l < d$ may have $e$ active gates; when
   $Q_l \subsetneq P^*_l$ and $|P^*_l| = e$, omitting $T = P^*_l$ from $\mathcal{T}(Q_l)$ leaves
   $H[Q_l](\vec{a}, \vec{b}) = \pm 1 \ne 0$, so $M_P = H[Q_1] \circ \dots \circ H[Q_d]$ does not
   hold with the literal $e - 1$ bound. A 3-gate, depth-2, energy-2, weight-2 counterexample is
   verified in `Papers.arxiv_2107_00223.exists_counterexample_claim_M_P_sub_one`.
   Raising the cutoff in $\mathcal{T}(Q_l)$ from $|T| \le e - 1$ to $|T| \le e$ completely repairs
   Claim 8 (`repMatrix_eq_hadamardProd_inclExcl`). The resulting rank bound replaces $e - 1$ by $e$
   in the binomial sums and yields $2 \cdot \mathrm{rk}(M_C) \le (swn)^{ed}$ for every $e \ge 10$
   (`two_mul_rank_circuitCommMatrix_field_le`), recovering Theorem 1 (`log_rank_circuitCommMatrix_le`
   for $e \ge 10$) and Theorem 6 (`thm_LB_size` for $e \ge 11$) unconditionally.

2. **Two definitions of $\mathrm{CD}_n$ (`disj.tex:126` vs. `disj.tex:128,377,820-824`)**:
   `disj.tex:126` displays $\mathrm{CD}_n(\vec{x}, \vec{y}) = \bigwedge_{i=1}^n (x_i \lor y_i)$
   (which equals $\mathrm{DISJ}_n(\neg \vec{x}, \neg \vec{y})$ and has exact $\mathbb{F}_2$-rank
   $2^n$, proved in `rank_cd`), whereas `disj.tex:128,377` describe $\mathrm{CD}_n$ as the Boolean
   complement of $\mathrm{DISJ}_n$ and `disj.tex:820-824` write
   $\mathrm{CD}_n(\vec{x}, \vec{y}) = \bigvee_{i=1}^n (x_i \land y_i) = \neg\mathrm{DISJ}_n(\vec{x}, \vec{y})$.
   Because the Boolean complement $\neg\mathrm{DISJ}_n$ has an all-zero row and column at $0^n$,
   its $\mathbb{F}_2$-rank is $2^n - 1 \ne 2^n$ (`rank_coincidence`,
   `rank_coincidence_ne_two_pow`). Both functions are formalized in full: thanks to the factor-of-2
   headroom in `two_mul_rank_circuitCommMatrix_field_le`, both satisfy the identical lower bound in
   Corollary 9 (`cor_LB_conj` and `cor_LB_coincidence`) as well as the matching upper bound in
   Theorem 13 (`thm_UB_conj` and `thm_UB_coincidence`).

3. **Block divisibility in Section 4 upper bounds (`disj.tex:145-154,621-654,765,816`)**:
   The proofs of Lemma 12 and Theorems 2, 13, and 14 (`disj.tex:765,816`) partition $[n]$ into
   $z = (e - 1)(d - 1)$ equal blocks of size $n / z$, implicitly assuming $z \mid n$. When $z > n$,
   the unrounded weight expressions $(n / z)^2$ and $n / z$ fall strictly below $1$, which would
   force integer weight $0$; as verified in
   `Papers.arxiv_2107_00223.not_exists_zero_weight_circuit_disj_one`, no weight-0 threshold
   circuit computes $\mathrm{DISJ}_1$, $\mathrm{CD}_1$, or $\mathrm{EQ}_1$. We therefore formalize
   both the general ceiling versions valid for all $n \ge 1, e \ge 2, d \ge 2$ (`lem_UB_ceil`,
   `thm_UB_disj_family_ceil`, `thm_UB_eq_ceil`) and the exact divisibility versions under $z \mid n$
   matching the displayed expressions verbatim (`lem_UB`, `thm_Intro_UP`, `thm_UB_conj`,
   `thm_UB_coincidence`, `thm_UB_eq`).

4. **Sign and margin adjustments in Appendix 7.6 (`disj.tex:946,967,982`)**:
   In the binary-search simulation of Appendix 7.6:
   - `disj.tex:946` swaps the inequality directions in $Q^+$ and $Q^-$ relative to the prose
     ("upper/lower half") and the proof steps at `disj.tex:1002,1032`; the formalization uses the
     consistent definitions $Q^+ = \{p \in Q \mid \mathrm{mid}(Q) \le p\}$ and
     $Q^- = \{p \in Q \mid p < \mathrm{mid}(Q)\}$.
   - `disj.tex:982` writes $t_g[\vec{s}] = \mathrm{mid}(P_{\vec{s}}) - W \cdot N_1(\vec{s})$,
     whereas the evaluations at `disj.tex:1013,1021,1029,1039` subtract $W \cdot N_1(\vec{s})$,
     matching $t_g[\vec{s}] = \mathrm{mid}(P_{\vec{s}}) + W \cdot N_1(\vec{s})$, which we use in
     `bsEval`.
   - `disj.tex:967` sets $W = 3(s + n)w$, whereas $p(\vec{a}, \vec{b}) - \mathrm{mid}(P_{\vec{s}})$
     can reach $2(2n + s)w = 4nw + 2sw$ when potentials take both signs; setting
     $W = 2(2n + s)w + 1 = O((s + n)w)$ ensures $p - \mathrm{mid}(P_{\vec{s}}) - W < 0$
     unconditionally.
   - For the linear floor discretizer $\delta(y) = \lfloor 2^b y \rfloor / 2^b$ composed with
     `Real.sigmoid`, the silent range is the open ray $(-\infty, \ln(1 / (2^b - 1)))$
     (`hasSilentRange_discretizedSigmoid`), handled uniformly by our `Set.OrdConnected` silent-range
     predicate (`HasSilentRange`).
   - With these parameters, Theorem 15 (`thm_LB_discretizer`) and Theorem 3 (`thm_Intro_Dscr`) hold
     with the explicit universal constant $C = 792$.
