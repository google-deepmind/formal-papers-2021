# Enhanced Formulation for Guillotine 2D Cutting Problems (`arXiv:2111.06348`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2111_06348`) of all mathematical definitions, propositions, theorems, proofs, remarks, and examples in Henrique Becker, Olinto Araujo, and Luciana S. Buriol, *Enhanced Formulation for Guillotine 2D Cutting Problems* (`arXiv:2111.06348`).

## Formalization Notes

The notes below record mathematical discrepancies and tacit well-definedness conditions identified in the compiled LaTeX source (`revised_PPG2KP.tex`, `arXiv:2111.06348`) during formalization. Each discrepancy has a compiling counterexample and adjusted formulation in the Lean modules.

### 1. First Child of a Normal Cut on a Size-Normalized Plate (Remark, lines 331–333)

- **Source location**: `revised_PPG2KP.tex`, Section 3 (*Notation, Discretization, and Plate-Size Normalization*), Remark at lines 331–333.
- **Description**: The remark states: *"If a normal cut $q$ divides the size-normalized plate $j$, the first child is always size normalized, but the second child may not be size normalized."* While the first child $c_1$ is always normalized along the cut orientation $o$ ($d'_o(c_1) = d_o(c_1) = q$), shrinking $d_o(j)$ to $q$ can exclude larger pieces from $I_j = \{i \in \bar{J} : l_i \le l_j \land w_i \le w_j\}$ that were required to express the orthogonal dimension $d_{o^\perp}(j)$ as a normal sum over $I_j$. Consequently, $c_1$ need not be normalized in its orthogonal dimension.
- **Counterexample and formalization**:
  - `remark_first_child_not_always_size_normalized` in [`PlateNormalization.lean`](Papers/arxiv_2111_06348/PlateNormalization.lean) constructs two pieces $(3, 5)$ and $(10, 4)$ with demands $u = [1, 1]$ and the size-normalized plate $(10, 9)$ (where $10 = l_2$ and $9 = w_1 + w_2$). The vertical normal cut $q = 3 \in N_{(10,9)\mathrm{v}}$ produces first child $c_1 = (3, 9)$, for which $I_{c_1} = \{1\}$ excludes piece $2$; thus $c_1$ has normalized width $5 \neq 9$ and is not size-normalized.
  - `first_child_cut_dim_normalized` proves that for *every* plate $j$ and normal cut $q \in N_{jo}$, the first child $c_1$ always has nonempty $I_{c_1}$ and is normalized along the cut orientation $o$.
  - `first_child_size_normalized_of_same_fittingPieces` proves that if $j$ is size-normalized and $I_{c_1} = I_j$, then $c_1$ is fully size-normalized.

### 2. Binary Indicator vs. Multiplicity for Cut-Child Coefficient $a^o_{qkj}$ (Section 4.1, line 462)

- **Source location**: `revised_PPG2KP.tex`, Section 4.1 (*The enhanced formulation*), line 462 (and flow conservation constraint Eq. (3), line 473).
- **Description**: Line 462 defines $a^o_{qkj} \in \{0, 1\}$ as a binary indicator (*"If cutting a plate $k \in J$ with a cut of orientation $o \in O$ at position $q \in Q_{jo}$ adds a plate $j \in J$ to the stock, then $a^o_{qkj} = 1$; otherwise $a^o_{qkj} = 0$"*, where $q \in Q_{jo}$ is also a typographical slip for $q \in Q_{ko}$). When a cut occurs at the exact midpoint $q = d_o(k) / 2$ (which is retained by the enhanced cut filter $q \le \lceil d_o(k) / 2 \rceil$), a single cut of plate $k$ produces *two* identical copies of child plate $j$. With $a^o_{qkj} \in \{0, 1\}$, the inflow right-hand side $\sum_{k,o,q} a^o_{qkj} x^o_{qk}$ in Eq. (3) credits only one copy instead of two, cutting off optimal solutions.
- **Counterexample and formalization**:
  - `erratum_binary_child_coeff_suboptimal` in [`EnhancedModel.lean`](Papers/arxiv_2111_06348/EnhancedModel.lean) exhibits the $10 \times 4$ original plate with a single piece type $(5, 4)$ of profit $10$ and demand $2$: the true optimal G2KP profit is $20$ (attained by a vertical midpoint cut at $q = 5$ yielding two $(5, 4)$ children), whereas every solution satisfying Eqs. (3)–(5) with the $\{0, 1\}$ coefficient `binaryChildCoeff` has objective at most $10$.
  - Replacing `binaryChildCoeff` by the exact child multiplicity `childCount k j o q ∈ {0, 1, 2}` restores exact equivalence between the enhanced MILP and G2KP (`enhancedMILP_sound`, `enhancedMILP_complete`, and `enhancedMILP_optimal_eq_optimalProfit`), while `childCount_eq_binaryChildCoeff_of_lt_half` proves that the two definitions agree whenever $2q < d_o(k)$.

### 3. Usability Precondition in Plate-Size Normalization (Proposition 1, lines 311–316)

- **Source location**: `revised_PPG2KP.tex`, Section 3, Proposition 1 (`pro:normalization`), lines 311–316.
- **Description**: Proposition 1 defines $l'_j = \max\{q : q \in N_{kv}, q \le l_j\}$ (and analogously $w'_j$) without explicitly stating that at least one piece fits plate $j$ ($I_j \neq \emptyset$). If no piece fits $j$, then $\{q \in N_{kv} : q \le l_j\}$ can be empty, leaving $l'_j$ undefined. The formalization (`proposition_normalization_dim`, `proposition_normalization_length`, `proposition_normalization_width`, `proposition_normalization_plate`, and `normalizedDim_eq_sSup_larger` in [`PlateNormalization.lean`](Papers/arxiv_2111_06348/PlateNormalization.lean)) makes this tacit usability condition explicit via `(inst.fittingPieces j).Nonempty`, ensuring $l'_j, w'_j > 0$.

## Source & Attribution

- **Title**: *Enhanced Formulation for Guillotine 2D Cutting Problems*
- **Author(s)**: Henrique Becker, Olinto Araujo, Luciana S. Buriol
- **Copyright**: Copyright © 2021 Henrique Becker, Olinto Araujo, Luciana S. Buriol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.06348 (`arXiv:2111.06348v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2111_06348/PlateNormalization.lean`](Papers/arxiv_2111_06348/PlateNormalization.lean): formalization of Section 3 (*Notation, Discretization, and Plate-Size Normalization*), including **Proposition 1** (`pro:normalization`: `proposition_normalization_length`, `proposition_normalization_width`, `proposition_normalization_plate`, `normalizedDim_eq_sSup_larger`), normalized dimension/plate predicates (`IsLengthNormalized`, `IsWidthNormalized`, `IsSizeNormalized`, `isSizeNormalized_iff_normalizePlate_eq`), the counterexample and adjusted formulations for the child-normalization remark (`remark_first_child_not_always_size_normalized`, `first_child_cut_dim_normalized`, `first_child_size_normalized_of_same_fittingPieces`), and the Section 3 example on a plate of length `21` cut at `12` (`example_plate_21_cut_12`).
- [`Papers/arxiv_2111_06348/EnhancedCorrectness.lean`](Papers/arxiv_2111_06348/EnhancedCorrectness.lean): formalization of Sections 4.2–4.3 (*The revised variable enumeration* and *The proof of correctness*), including mid-or-before normal cuts (`IsFirstHalfCut`, `IsMidOrBeforeCut`, `midOrBeforeNormalCuts`), the restricted extraction relation `E` (`CanFitExtraPiece`, `IsExtractionPair`, `isExtractionPair_toPlate`, `canFitExtraPiece_iff_exists_twoPiece_tree`), enhanced guillotine trees (`IsEnhancedTree`), the five-case partition of cuts after the middle of a plate (`AfterMidCutCase`, `afterMidCut_five_cases`), the single-piece extraction reduction (`exists_enhancedTree_singleton`), and **Theorem 4.1** (`the:enhanced_correctness`: `theorem_enhanced_correctness`).
- [`Papers/arxiv_2111_06348/EnhancedModel.lean`](Papers/arxiv_2111_06348/EnhancedModel.lean): formalization of Sections 4.1–4.2 (*The enhanced formulation* and *The revised variable enumeration*), including cut-child multiplicity `a^o_{qkj} ∈ {0, 1, 2}` (`childCount`), the binary-coefficient counterexample (`erratum_binary_child_coeff_suboptimal`, `childCount_eq_binaryChildCoeff_of_lt_half`), the enhanced MILP formulation Eqs. (2)–(7) (`EnhancedMILPSolution`, `EnhancedMILPFeasible`, `enhancedMILPObjective`), soundness (`enhancedMILP_sound`), completeness for both raw and normalized original plates (`enhancedMILP_complete_of_enhancedTree`, `enhancedMILP_complete`, `enhancedMILP_complete_normalized`), and optimality equivalence with the exact G2KP optimal profit (`enhancedMILP_optimal_eq_optimalProfit`).
- [`Papers/arxiv_2111_06348/EnhancedMILPBridge.lean`](Papers/arxiv_2111_06348/EnhancedMILPBridge.lean): polyhedral embedding of the enhanced MILP formulation (`enhancedMILPMatrix`, `enhancedMILPRHS`, `enhancedMILPCost`, `enhancedMILPToVec`) into `Optimization.milpFeasibleSet` (`enhancedMILPCost_dotProduct`, `mem_enhancedMILP_milpFeasibleSet`).
- `## Formalization Notes`: formal counterexamples, adjusted formulations, and explicit well-definedness conditions documenting discrepancies identified in the source text.

## Scope

- Every theorem and lemma in `Papers/arxiv_2111_06348/` (as well as the reusable guillotine-cutting and normal-cut modules `PaperLib.Optimization.Combinatorial.GuillotineCutting` and `PaperLib.Optimization.Combinatorial.GuillotineNormalCuts`) is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Computational benchmark tables and solver runtime experiments in Section 5 (*Experimental results*, Tables 1–4) report empirical Gurobi measurements rather than mathematical theorems and are outside the formalization scope.
