# Recursive Trellis Processing of Large Polarization Kernels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Trifonov, *Recursive Trellis Processing of Large Polarization
Kernels*, `arXiv:2101.08081v2`, proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Recursive Trellis Processing of Large Polarization Kernels*
- **Author(s)**: Peter Trifonov
- **Copyright**: Copyright © 2021 Peter Trifonov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08081 (`arXiv:2101.08081v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, equations, examples, lemmas, remarks,
special trellis simplifications, min-sum successive cancellation equivalences, and sectionalization
complexity formulas in Sections II and III of `arXiv:2101.08081v2` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conjecture axioms:

1. **Polar codes, Kronecker products, kernel marginalization, and LLRs (Section II-A)**:
   - Polar codes and general mixed-kernel polar codes $K_{l_1} \otimes \dots \otimes K_{l_m}$ on
     `TauCeti.LinearCode`, connected directly to `InformationTheory.arikanKernel`,
     `InformationTheory.polarTransformMatrix`, `InformationTheory.polarCode`, and
     `Matrix.kroneckerPowerMat` (`polarLinearCode`, `polarCode`, `kroneckerPower`,
     `mixedKernelProduct`, `kroneckerPower_arikanKernel_eq_polarTransformMatrix`,
     `polarLinearCode_arikanKernel_eq_polarCode`).
   - Exact recursive kernel marginalization (Equation (1), `syntheticChannelProb_succ`), recursive
     max-log marginalization (Equation (2), `maxLogChannelProb_succ`),
     SC decision optimality (`scDecision_maximizes`), and exact derivation of the single-kernel
     max-log LLR correlation formula from $S_1^{(i)} = \ln(W_1^{(i)}(\cdot \bullet 0) /
     W_1^{(i)}(\cdot \bullet 1))$ (Equation (3),
     `kernelMaxLogLLR_eq_max_sum_log_sub`, `kernelMaxLogLLR_eq_half_max_correlation_sub`).
2. **Section codes and recursive maximum-likelihood decoding (Section II-B)**:
   - Support subcodes $C_{x,y}$, punctured section codes $p_{x,y}(C)$, shortened section codes
     $s_{x,y}(C) = p_{x,y}(C_{x,y})$ linked directly to `TauCeti.puncture` and `TauCeti.shorten`,
     and the section quotient $p_{x,y}(C) / s_{x,y}(C)$ (`SectionQuotient`, singleton on $[0, n)$).
   - Genuine minimum-span block generator decompositions (`SectionBasis`, `SplitSectionBasis`)
     linked directly to $C : \mathrm{LinearCode}\ (\mathrm{ZMod}\ 2)\ (\mathrm{Fin}\ n)$:
     proof of existence of Equation (4) (`exists_splitSectionBasis`), proof of
     existence and uniqueness of $\widehat{G}_{x,y}, \widetilde{G}_{x,y}$ (and
     $\widehat{A}_{x,y}, \widetilde{B}_{x,y}$), recursive CBT maximization (Equation (5),
     `cbtMaxCorrelation_eq_max_add`), and optimal representative concatenation
     (`exists_concat_rep_eq_cbtQ`).
3. **Extended kernel codes, final LLR extraction, and CBT reuse (Section III-A & III-B.1)**:
   - Extended $(l + 1, l - i)$ kernel codes $\overline{\mathcal{C}}^{(i)}$ with generator matrix
     $G^{(i)}$ (`extendedGeneratorMatrix`, `extendedKernelCode`, `finrank_extendedKernelCode`),
     Example 1 on `InformationTheory.arikanKernel` (`extendedGeneratorMatrix_arikanKernel_zero`,
     `extendedGeneratorMatrix_arikanKernel_one`), exact proof that
     $|p_{0,l}(\overline{\mathcal{C}}^{(i)}) / s_{0,l}(\overline{\mathcal{C}}^{(i)})| = 2$ for
     every non-singular kernel $K$ (`sectionQuotient_extendedKernelCode_zero_l_equiv`,
     `card_sectionQuotient_extendedKernelCode_zero_l`), and proof of Equation (6)
     (`kernelMaxLogLLR_eq_half_extendedCBT_sub`).
   - Monotonicity of section codes, **Lemma 1** (`kernelRowSection_mem_of_punctured_eq`,
     `extendedCBTEntryQ_succ_eq_of_sectionCodes_eq`,
     `translatedSectionCoset_family_eq_of_sectionCodes_eq`), and subvector CBT reduction including
     the dimension deduction from $k''_{i+1,x,y} = k''_{i,x,y}$ under Condition (7)
     (`shortenedSectionCode_extendedKernelCode_eq_of_k''_eq`,
     `sectionQuotient_injective_of_shortened_eq`, `subtable_extendedCBTEntryQ_of_shortened_eq`).
4. **Maximization forests, Lemma 2, Remark 1, and prior-decision offsets (Section III-B.1–2)**:
   - Successive coordinate maximization (Equation (8),
     `cbtMaxCorrelation_eq_max_maxForestSubtreeQ`, `maxForestSubtreeQ_step`).
   - Full proof of **Lemma 2** and Equation (9) (modulo
     $s_{x,z}(\mathcal{C}^{(i_0)}) + s_{z,y}(\mathcal{C}^{(i_0)})$) directly on
     `SplitSectionBasis` under Condition (7) and top-row nesting, constructing and proving
     uniqueness of $M_{i,x,y}$ and the affine-shift coordinate identity
     $w_j = \overline{w}_j + \Delta(\overline{v})_j$ (`subforestM`, `subforestM_decomp`,
     `subforestM_unique`, `subforestM_top_rows_eq_id`, `subforestM_vecMul_split`,
     `lemma2_maxForest_subtree_reduction`, `lemma2_extendedKernelCode_subtree_reduction`), which
     reduces to $w_j = \overline{w}_j$ when $\Delta(\overline{v}) = 0$ and leaves maximization over
     $\overline{w}$ invariant, plus full descending-flag **Remark 1**
     (`remark1_exists_nested_flag_bases`, `remark1_row_ops_equiv`).
   - Prior-decision position offsets $h_{x,y} = \sum_{j=0}^{i-1} u_j h_{j,x,y}$ with residual
     prior-decision tracking and zero-fallback handling for unsolvable rows connected directly to
     `extendedCBTEntryQ` (Equations (10)–(11),
     `residualPriorDecisions`, `priorDecisionWord_decomp_of_row_eq`,
     `extendedCBTEntryQ_eq_shift_of_solvable_subset`,
     `extendedCBTEntryQ_eq_cbtQ_shift_of_all_solvable`,
     `extendedCBTEntryQ_eq_max_with_priorDecisionOffset_general`,
     `canonicalSectionSolvableSet`, `canonicalSectionOffset`,
     `extendedCBTEntryQ_eq_max_with_canonicalPriorOffset`,
     `extendedCBTEntryQ_eq_max_with_priorDecisionOffset`) and forest offset indexing
     $\omega_{j,x,y}$ with partial/canonical phase-$i_0$ solvability and zero fallback on
     unsolvable rows $j < i_0$ connected directly to `maxForestSubtreeQWithTables` and
     `maxForestSubtreeQ` (Equation (12), `residualPriorPrefix`, `maxForestSubtreeQWithTables`,
     `subforest_index_with_priorDecisionOffset`,
     `extendedCBTEntryQ_eq_maxForestSubtreeQ_with_partialPriorOffset`,
     `canonicalSubforestSolvableSet`, `mem_canonicalSubforestSolvableSet_of_ge`,
     `canonicalSubforestOffset`,
     `extendedCBTEntryQ_eq_maxForestSubtreeQ_with_canonicalPriorOffset`,
     `extendedCBTEntryQ_eq_maxForestSubtreeQ_with_priorDecisionOffset`).
5. **Special trellises, Arikan $B_\mu F_2^{\otimes \mu}$ equivalence, and complexity
   (Section III-B.3–4)**:
   - Shift invariance (`finalLLR_sub_const_invariant`, `cbtOffsetMax_sub_const_covariant`) and
     Special Trellises 1–4 directly on `SplitSectionBasis` and `LinearCode`
     (`SplitSectionBasis.specialTrellis1_cbtQ_eq_shift`,
     `SplitSectionBasis.specialTrellis2_cbtQ_eq_shift`,
     `SplitSectionBasis.specialTrellis2_extendedCBTEntryQ_eq_shift`,
     `SplitSectionBasis.specialTrellis3_repaired_cbtQ_eq_shift`,
     `cosetMaxCorrelation_eq_max_abs_of_allOnes_mem`,
     `SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction`,
     `SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction_of_kS_zero`), plus concrete
     non-vacuity witnesses on the Arikan kernel (`arikanPhase0SplitBasis`,
     `arikanPhase1SplitBasis`, `arikan_lemma2_nonvacuity`).
   - Two typographical discrepancies in Special Trellis 3 (`rkp.tex:358`, `arXiv:2101.08081v2`)
     disproved under standard Lean axioms (`specialTrellis3_literal_dims_impossible`,
     `specialTrellis3_literal_counterexample`) and repaired on a genuine linear-code witness
     (`specialTrellis3WitnessCode`, `specialTrellis3WitnessBasis`,
     `SplitSectionBasis.specialTrellis3_repaired_cbtQ_eq_shift`), plus a non-singular
     $6 \times 6$ polarization kernel counterexample showing Special Trellis 4 (`rkp.tex:359`,
     `arXiv:2101.08081v2`) fails in general for recursive CBT merges when a subsection shortened
     code is nontrivial (`specialTrellis4CounterexampleKernel`,
     `isUnit_specialTrellis4CounterexampleKernel`, `specialTrellis4CounterexampleBasis`,
     `specialTrellis4_literal_counterexample`); see `## Formalization Notes`.
   - Exact multi-stage equivalence between max-log / recursive-trellis kernel processing and the
     min-sum SC decoder for $K = B_\mu F_2^{\otimes \mu}$ and $F_2^{\otimes \mu}$ for every
     $\mu \in \mathbb{N}$ (`bitReversalMatrix_mul_kroneckerPower_arikanKernel`,
     `maxLogLLR_arikanKernel_eq_minSumSCLLR`, `kernelMaxLogLLR_arikanBitReversed_eq_minSumSCLLR`,
     `arikanKernel_phase0_eq_minSum`, `arikanKernel_phase1_eq_minSum`).
   - Optimal sectionalization complexity model, binary `SectionalizationTree` inductive type,
     operation-count reduction bounds, Bellman DP recurrence, and existence of an optimal joint
     sectionalization (`localMergeCost`, `sectionComplexity`, `totalKernelComplexity`,
     `SectionalizationTree`, `exists_optimal_sectionalization`, `optSectionCost_eq_min_split`,
     `standardMergeAddCount_trick4_half`, `specialTrellis1_cost_lt_standardMergeCost`).

Section IV reports empirical simulation plots (Figures 1–3) and numerical operation counts
(Table I) for specific size-16 to size-32 polarization kernels from external references.

## Formalization Notes

### Section III-B.1 (Lemma 2 and Equation (9), `rkp.tex:280-306`, `arXiv:2101.08081v2`)

Two minor precision adjustments are handled explicitly in the formalization of Lemma 2 and
Equation (9):

1. **Modulo-shortened residual in Equation (9)**: `rkp.tex:280-294` writes
   $\begin{pmatrix} w & v \end{pmatrix} \begin{pmatrix} G_{i_0,x,y}'' \\ G_{i_0,x,y}' \end{pmatrix} = \begin{pmatrix} \overline{w} & \overline{v} \end{pmatrix} \begin{pmatrix} G_{i,x,y}'' \\ G_{i,x,y}' \end{pmatrix}$.
   Because $p_{x,y}(\mathcal{C}^{(i)}) \subseteq p_{x,y}(\mathcal{C}^{(i_0)})$ is generated by
   $(G_{i_0,x,y}'', G_{i_0,x,y}')$ together with the subsection shortened-code generators
   $G_{x,z}^{(s)}$ and $G_{z,y}^{(s)}$ of Equation (4), this equality holds modulo
   $s_{x,z}(\mathcal{C}^{(i_0)}) + s_{z,y}(\mathcal{C}^{(i_0)})$ in general. The formalization
   tracks the unique subsection shortened-code residual coordinates via `subforestShortL` and
   `subforestShortR` (`Papers.arxiv_2101_08081.subforestM_decomp`,
   `Papers.arxiv_2101_08081.subforestM_unique`), and also proves the exact equality without residual
   when the row space of $(G_{i,x,y}'', G_{i,x,y}')$ lies in the row space of
   $(G_{i_0,x,y}'', G_{i_0,x,y}')$ (`Papers.arxiv_2101_08081.subforestM_eq_exact_of_mem_span`).
2. **Affine shift in Lemma 2's coordinate relation**: In the proof of Lemma 2 (`rkp.tex:305`),
   nesting $G_{i,x,y}''$ in the top $k_{i,x,y}''$ rows of $G_{i_0,x,y}''$ yields
   $w_j = \overline{w}_j + \Delta(\overline{v})_j$ for $0 \le j < k_{i,x,y}''$ rather than
   $w_j = \overline{w}_j$, unless $G_{i,x,y}'$ is additionally reduced modulo $G_{i,x,y}''$ so that
   the shift $\Delta(\overline{v})$ vanishes (`Papers.arxiv_2101_08081.subforestM_vecMul_split`).
   Because $\overline{w} \mapsto \overline{w} + \Delta(\overline{v})$ is a bijection on
   $\mathbb{F}_2^{k_{i,x,y}''}$, the maximization over $\overline{w}$ is invariant and the
   subtree-reduction conclusion of Lemma 2 holds unconditionally
   (`Papers.arxiv_2101_08081.lemma2_maxForest_subtree_reduction`,
   `Papers.arxiv_2101_08081.lemma2_extendedKernelCode_subtree_reduction`).

### Section III-B.2 (Equation (12), `rkp.tex:339-352`, `arXiv:2101.08081v2`)

In Equation (12) (`rkp.tex:339-352`), the offset vector $\omega_{j,x,y}$ is written both as the
solution to $\omega_{j,x,y} \begin{pmatrix} G_{i_0,x,y}^{(s)} \\ G_{i_0,x,y}' \end{pmatrix} = (K_{j,x}, \dots, K_{j,y-1})$
(which has $k_{S,L} + k_{S,R} + k_{i_0,x,y}'' + k_{i_0,x,y}'$ coordinates) and as an additive shift
of $\begin{pmatrix} w & v \end{pmatrix} \in \mathbb{F}_2^{k_{i_0,x,y}'' + k_{i_0,x,y}'}$. The
formalization explicitly separates the $(k_{S,L} + k_{S,R})$ subsection shortened-code coordinates
$(f_L, f_R)$ on $s_{x,z}(\mathcal{C}^{(i_0)}) + s_{z,y}(\mathcal{C}^{(i_0)})$ (which leave the
subsection coset indices unchanged) from the $(k_{i_0,x,y}'' + k_{i_0,x,y}')$ forest offset vector
$\omega_{j,x,y}$ (`Papers.arxiv_2101_08081.subforest_index_with_priorDecisionOffset`,
`Papers.arxiv_2101_08081.extendedCBTEntryQ_eq_maxForestSubtreeQ_with_priorDecisionOffset`).

### Section III-B.3, Item 3 (Special Trellis 3, `rkp.tex:358`, `arXiv:2101.08081v2`)

The printed statement of Special Trellis 3 in `rkp.tex:358` (`arXiv:2101.08081v2`) contains two
repairable typographical discrepancies:

1. **Swapped parameters $k_{i,x,y}'$ and $k_{i,x,y}''$**: `rkp.tex:358` prints
   $k_{i,x,y}' = 0, k_{i,x,y}'' = 2$ with
   $\widehat{G}_{i,x,y} = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$ and
   $\widetilde{G}_{i,x,y} = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$. For any binary linear code $C$,
   if a row $(g_L, g_R)$ of $G_{x,y}''$ satisfies $\widetilde{G}_{r,\cdot} = 0$, then
   $g_R \in s_{z,y}(C)$ and hence $g_L \in s_{x,z}(C)$, forcing $\widehat{G}_{r,\cdot} = 0$
   (`Papers.arxiv_2101_08081.SplitSectionBasis.Ghat_inl_eq_zero_of_Gtilde_inl_eq_zero`,
   `Papers.arxiv_2101_08081.specialTrellis3_literal_dims_impossible`). The intended parameters are
   $k_{i,x,y}' = 2, k_{i,x,y}'' = 0$, which yield the four CBT entries $T_{x,y}[0..3]$ and are
   realized on the concrete length-4 linear code
   $C = \mathrm{span}\{(1,0,1,0), (0,1,0,1)\} \le \mathbb{F}_2^4$ over section $[0, 2)$ with split
   $z = 1$ (`Papers.arxiv_2101_08081.specialTrellis3WitnessCode`,
   `Papers.arxiv_2101_08081.specialTrellis3WitnessBasis`,
   `Papers.arxiv_2101_08081.specialTrellis3WitnessBasis_transitions`).
2. **Fourth CBT entry ($T_{x,y}[3].q = -a$ vs. $-(a + b)$)**: With $k_{i,x,y}' = 2, k_{i,x,y}'' = 0$,
   $\widehat{G}_{i,x,y} = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, and
   $\widetilde{G}_{i,x,y} = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$, subtracting the common midpoint
   $M = \frac{T_{x,z}[0].q + T_{x,z}[1].q}{2} + \frac{T_{z,y}[0].q + T_{z,y}[1].q}{2}$ gives
   $T_{x,y}[0].q = a + b$, $T_{x,y}[1].q = b - a$, $T_{x,y}[2].q = -(b - a)$, and
   $T_{x,y}[3].q = -(a + b) = -T_{x,y}[0].q$
   (`Papers.arxiv_2101_08081.SplitSectionBasis.specialTrellis3_repaired_cbtQ_eq_shift`).
   `rkp.tex:358` prints $T_{x,y}[3].q = -a$, which for $b \neq 0$ agrees with no uniform shift
   $M$ of the four branch sums and alters the maximum when $a < 0, b < 0$, witnessed on
   `specialTrellis3WitnessBasis` with $s = (-1, -2, 0, 0)$
   (`Papers.arxiv_2101_08081.specialTrellis3_literal_counterexample`).

### Section III-B.3, Item 4 (Special Trellis 4, `rkp.tex:359`, `arXiv:2101.08081v2`)

`rkp.tex:359` (`arXiv:2101.08081v2`) states that if there is an all-ones row in $G_{i,x,y}^{(s)}$,
then one step of maximization can be avoided in Equation (8) by
taking absolute values of the corresponding terms.

- For **direct coset maximization** over $c_{\mathrm{rep}} + s_{x,y}(C)$, $\mathbf{1} \in s_{x,y}(C)$
  unconditionally halves the maximization to $\max_{u \in S_0} |Q(c_{\mathrm{rep}} + u, r_x^{y-1})|$
  (`Papers.arxiv_2101_08081.cosetMaxCorrelation_eq_max_abs_of_allOnes_mem`).
- For **recursive CBT merging** (`SplitSectionBasis`), the absolute-value reduction holds whenever
  both subsection CBTs are antisymmetric under shifting by row $0$ of $\widehat{G}$ and
  $\widetilde{G}$
  (`Papers.arxiv_2101_08081.SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction`), which is
  satisfied automatically with no extra hypotheses whenever both subsection shortened codes are
  trivial ($k_{S,L} = k_{S,R} = 0$,
  `Papers.arxiv_2101_08081.SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction_of_kS_zero`,
  witnessed on `arikanPhase0SplitBasis`).
- However, when a subsection shortened code is nontrivial ($k_{S,L} > 0$), complementing a left
  coset turns $\max_{c \in D_L} Q(c, s)$ into $-\min_{c \in D_L} Q(c, s)$ rather than
  $-\max_{c \in D_L} Q(c, s)$, so the literal recursive merge claim fails even up to arbitrary
  input/output shifts or arbitrary scalar post-processing functions. This is proved under standard
  Lean axioms on a concrete non-singular $6 \times 6$ polarization kernel $K$ and its phase-3
  extended kernel code $\overline{\mathcal{C}}^{(3)}$ on section $[0, 6)$ split at $z = 3$
  ($k_{S,L} = 1, k_{S,R} = 0, k'' = 1, k' = 1$) with all-ones row in $G_{3,0,6}''$ and
  $G_{3,0,6}^{(s)}$ (`Papers.arxiv_2101_08081.specialTrellis4CounterexampleKernel`,
  `Papers.arxiv_2101_08081.isUnit_specialTrellis4CounterexampleKernel`,
  `Papers.arxiv_2101_08081.specialTrellis4CounterexampleBasis`,
  `Papers.arxiv_2101_08081.specialTrellis4_literal_counterexample`).

### Minor Notation Slips Handled Transparently

- `rkp.tex:69,76,86`: writes $K^{\otimes l}$ where $K^{\otimes m}$ is meant for block length
  $n = l^m$, and subscript $i$ for $j$ inside $\prod_{j=0}^{n-1} W_0^{(0)}((u_0^{n-1} K^{\otimes m})_j \mid r_j)$.
- `rkp.tex:151`: writes $T_{x,z}[\hat{b}].l$ where $T_{z,y}[\hat{b}].l$ is meant.
- `rkp.tex:163` (Example 1): labels the second matrix $G^{(0)}$ where $G^{(1)}$ is meant.
- `rkp.tex:352`: writes $\sum_{j=0}^{i-1} u_i \omega_{j,x,y}$ where $\sum_{j=0}^{i-1} u_j \omega_{j,x,y}$ is meant.
- `rkp.tex:366`: writes $\mathbf{C} = \delta_i + \sum_{i=0}^{l-1} c_{i,0,l}$ where $\sum_{i=0}^{l-1} (\delta_i + c_{i,0,l})$ is meant.

## Section-to-Module Mapping

| Source Section | Content | Lean 4 Module |
| :--- | :--- | :--- |
| Section II-A | Polar codes, Kronecker powers, mixed-kernel products, correlations, link to `InformationTheory.polarCode` | `Papers/arxiv_2101_08081/Defs.lean` |
| Section II-A (cont.) | SC decoding, exact marginalization (Eq. (1)), max-log marginalization (Eq. (2)), LLR correlation reduction (Eq. (3)) | `Papers/arxiv_2101_08081/Marginalization.lean` |
| Section II-B | Section codes $p_{x,y}(C), s_{x,y}(C)$, `SectionQuotient`, existence of block decomposition (Eq. (4)), unique transition matrices, recursive CBT maximization (Eq. (5)) | `Papers/arxiv_2101_08081/SectionCodes.lean` |
| Section III-A & III-B.1 | Extended kernel codes $\overline{\mathcal{C}}^{(i)}$, Example 1 ($F_2$), 2-coset quotient, final LLR (Eq. (6)), Lemma 1, subvector CBT reuse | `Papers/arxiv_2101_08081/ExtendedKernel.lean` |
| Section III-B.1 (cont.) | Condition (7), successive maximization (Eq. (8)), Lemma 2, Eq. (9), Remark 1 | `Papers/arxiv_2101_08081/MaximizationForest.lean` |
| Section III-B.2 | Handling prior decisions: position offsets $h_{x,y}$ (Eqs. (10)–(11)) and forest offsets $\omega_{j,x,y}$ (Equation (12)) | `Papers/arxiv_2101_08081/PriorDecisions.lean` |
| Section III-B.3 | Constant-shift invariance, Special Trellises 1–4 on `SplitSectionBasis` and `LinearCode`, Special Trellis 3 disproofs & repair, Special Trellis 4 sharp repairs, Arikan non-vacuity | `Papers/arxiv_2101_08081/SpecialTrellises.lean` |
| Section III-B.3 (cont.) | Concrete non-singular $6 \times 6$ polarization kernel counterexample for Special Trellis 4 when $k_{S,L} > 0$ | `Papers/arxiv_2101_08081/SpecialTrellis4Counterexample.lean` |
| Section III-B.3 (cont.) | Bit-reversal commutation $B_\mu F_2^{\otimes \mu} = F_2^{\otimes \mu} B_\mu$ and multi-stage min-sum SC equivalence for all $\mu \in \mathbb{N}$ | `Papers/arxiv_2101_08081/ArikanEquivalence.lean` |
| Section III-B.4 | Sectionalization trees, complexity formulas $\mathbf{C}, c_{i,x,y}, m_{i,x,y}, \delta_i$, Bellman recurrence, optimal joint sectionalization | `Papers/arxiv_2101_08081/Complexity.lean` |
| Umbrella | Public re-export of all paper modules | `Papers/arxiv_2101_08081.lean` |
