# Formalization of `arXiv:2101.04150v1` — *Sign-restricted matrices of $0$'s, $1$'s, and $-1$'s*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Statement discrepancies and typographical slips noted in `main.tex`
(`arXiv:2101.04150v1`, *"Sign-restricted matrices of $0$'s, $1$'s, and $-1$'s"*, Richard A. Brualdi
and Geir Dahl, 2021) are recorded below together with compiling Lean 4 counterexamples (inside
`namespace Papers.arxiv_2101_04150`) and sharp amended theorems proved under standard Lean
axioms.

---

### 1. Boundary regimes in the rectangular maximum-nonzero formula $\zeta_{m,n}$ (`arXiv:2101.04150v1`, Section 2, Theorem ``, Equation `\eqref{eq:max-mn}`, lines 214–226)

1. **Source location**: `main.tex` (`arXiv:2101.04150v1`), Section 2,
   Theorem 2.3 (``), equation `\eqref{eq:max-mn}` (lines 214–226).
2. **Mathematical explanation**: For positive integers $m, n \ge 1$, equation `\eqref{eq:max-mn}`
   writes the maximum number $\zeta_{m,n}$ of nonzero entries in an $m \times n$ SRM as
   $$mn - \frac{m^2}{4} - \left\lceil \frac{1}{2}\left(n - \frac{m}{2} - 1\right)\right\rceil \quad (m \text{ even}), \qquad
     mn - \frac{m^2 - 1}{4} - \left\lceil \frac{1}{2}\left(n - \frac{m + 1}{2}\right)\right\rceil \quad (m \text{ odd}).$$
   This expression sums $1 + 3 + \dots + (2k - 1) = k^2$ across $k = \lfloor m / 2 \rfloor$ initial
   diamond columns and then alternates between $m$ and $m - 1$ nonzeros on the remaining $n - k$
   columns. It diverges from $\zeta_{m,n}$ on two boundary regimes of positive integers $(m, n)$:
   - **Regime $m = 1$, $n \ge 2$**: Every $1 \times n$ $\{0, 1\}$-vector is an SRM (as noted at
     `main.tex:124`), so the all-ones vector $[1, 1, \dots, 1]$ achieves $\zeta_{1, n} = n$ (a
     $1 \times 1$ column $[1]$ has no $-1$ entry and does not force the next column to drop to
     $m - 1 = 0$ nonzeros). At $(m, n) = (1, 2)$, $\zeta_{1, 2} = 2$, whereas the odd-$m$ branch of
     `\eqref{eq:max-mn}` gives $2 - 0 - \lceil 1/2 \rceil = 1 \ne 2$.
   - **Regime $m \ge 5$, $n < \lfloor m / 2 \rfloor$**: Before column $\lfloor m / 2 \rfloor$ is
     reached, column $j$ ($1 \le j \le n$) achieves $2j - 1$ nonzeros, giving
     $\zeta_{m, n} = \sum_{j=1}^n (2j - 1) = n^2$. At $(m, n) = (5, 1)$, $\zeta_{5, 1} = 1$,
     whereas `\eqref{eq:max-mn}` evaluates to $5 - 6 - \lceil -1 \rceil = 0 \ne 1$; at
     $(m, n) = (6, 1)$, $\zeta_{6, 1} = 1$, whereas `\eqref{eq:max-mn}` evaluates to
     $6 - 9 - \lceil -3/2 \rceil = -2 < 0$.

   Note that the diagonal specialization $\zeta_{n, n}$ in equation `\eqref{eq:max}` (lines 230–244)
   holds unconditionally for **all** $n \ge 1$ (including $n = 1$, where $(3 - 1 + 2)/4 = 1$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2101_04150/MaxNonzeros.lean`):
   - `Papers.arxiv_2101_04150.not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one_two` (`(1, 2)`)
   - `Papers.arxiv_2101_04150.not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one` (`m = 1, n ≥ 2`)
   - `Papers.arxiv_2101_04150.not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_five_one` (`(5, 1)`)
   - `Papers.arxiv_2101_04150.not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_six_one` (`(6, 1)`)
4. **Sharp amended theorems** (`Papers/arxiv_2101_04150/MaxNonzeros.lean`):
   - `Papers.arxiv_2101_04150.maxSRMNonzeros_eq` (exact unconditional closed form for all `0 < m`
     and all `n : ℕ`)
   - `Papers.arxiv_2101_04150.maxSRMNonzeros_eq_paperMaxNonzerosFormula` (exact validity of
     `\eqref{eq:max-mn}` for all `2 ≤ m` and `m / 2 ≤ n`)
   - `Papers.arxiv_2101_04150.maxSRMNonzeros_diag_eq` and
     `Papers.arxiv_2101_04150.four_mul_maxSRMNonzeros_diag_eq` (unconditional proof of
     `\eqref{eq:max}` for all `0 < n`)

---

### 2. Reverse direction of Theorem `` and Example 3.10 when both $k \ge 1$ and $l \ge 1$ (`arXiv:2101.04150v1`, Section 3, lines 523–570)

1. **Source location**: `main.tex` (`arXiv:2101.04150v1`), Section 3,
   Theorem 3.9 (``, lines 523–549) and Example 3.10 (lines 552–570).
2. **Mathematical explanation**: Assuming $\mathcal{A}(R, S) \ne \emptyset$, Theorem 3.9 states
   $\mathcal{A}(R, S) = \mathcal{A}^\pm(R, S)$ if and only if $R$ and $S$ admit the zero-block
   parametrization with $k$ rows of sum $n - p_i \le n - 2$ and $l$ columns of sum
   $m - p_{k+j} \le m - 2$. In the proof (`main.tex:543–548`), checking that *one* block matrix
   $A \in \mathcal{A}(R, S)$ has no $2 \times 2$ submatrix with at most one $1$ does not exclude
   the case where **both** $k \ge 1$ and $l \ge 1$: a $\{0, 1\}$-preserving Ryser interchange inside
   $\mathcal{A}(R, S)$ creates a $2 \times 2$ submatrix with at most one $1$, after which a second
   interchange produces a $-1$ entry in $\mathcal{A}^\pm(R, S) \setminus \mathcal{A}(R, S)$:
   - **Minimal $3 \times 3$ counterexample**: Take $R = S = (2, 2, 1)$ ($k = l = 1$, $p_1 = p_2 = 2$,
     $m_1 = m_2 = n_1 = n_2 = 0$, $m_3 = n_3 = 3$). Then
     $\bigl(\begin{smallmatrix} 1 & 1 & 0 \\ 1 & 1 & 0 \\ 0 & 0 & 1 \end{smallmatrix}\bigr) \in \mathcal{A}(R, S)$,
     yet $\bigl(\begin{smallmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \\ 1 & 1 & -1 \end{smallmatrix}\bigr) \in \mathcal{A}^\pm(R, S) \setminus \mathcal{A}(R, S)$.
   - **Example 3.10 ($6 \times 8$)**: Line 553 considers $R = (8, 7, 7, 5, 7, 7)$ and
     $S = (6, 6, 5, 5, 5, 5, 5, 4)$ ($k = 1, p_1 = 3$; $l = 1, p_2 = 2$) and states that a
     $6 \times 8$ $(0, \pm 1)$-matrix with these line sums cannot contain a $-1$. Replacing rows
     $4, 5, 6$ in columns $5..8$ of the displayed matrix $A$ by `[1, 1, 0, -1]`, `[0, 1, 1, 1]`,
     `[1, 0, 1, 1]` preserves $R$ and $S$ and places $-1$ at position $(4, 8)$.

   The forward direction of Theorem 3.9 holds unconditionally, and the sharp necessary and
   sufficient condition (given $\mathcal{A}(R, S) \ne \emptyset$) adds $k = 0 \lor l = 0$ in the
   block parametrization — equivalently, $(\forall i,\, r_i \ge n - 1) \lor (\forall j,\, s_j \ge m - 1)$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2101_04150/Interchange.lean`):
   - `Papers.arxiv_2101_04150.errata_disproof_thm39_reverse_3x3` and
     `Papers.arxiv_2101_04150.not_forall_signValued_eq_zeroOneValued_of_isZeroBlockLineSumParam`
   - `Papers.arxiv_2101_04150.errata_disproof_ex310_6x8`
4. **Sharp amended theorems** (`Papers/arxiv_2101_04150/Interchange.lean`):
   - `Papers.arxiv_2101_04150.exists_isZeroBlockLineSumParam_of_signValued_iff_zeroOneValued`
     (unconditional forward direction of Theorem 3.9)
   - `Papers.arxiv_2101_04150.signValued_rowSum_colSum_iff_zeroOneValued_iff_isZeroBlockLineSumParam`
     (sharp repaired parametrization with `k = 0 ∨ l = 0`)
   - `Papers.arxiv_2101_04150.signValued_rowSum_colSum_iff_zeroOneValued_iff_lineSum_ge` and
     `Papers.arxiv_2101_04150.tfae_signValued_eq_zeroOneValued` (3-way `List.TFAE` equivalence)

---

### 3. Contiguity condition for meet-irreducibles of $(\mathcal{S}_{m,n}, \le_B)$ when $n \ge 3$ and two table entries in Example `` (`arXiv:2101.04150v1`, Section 4, lines 964 & 985–994)

1. **Source location**: `main.tex` (`arXiv:2101.04150v1`), Section 4,
   line 964 (characterization of meet-irreducible elements of $\mathcal{S}_{m,n}$) and Example 4.4
   (``, lines 985 and 994).
2. **Mathematical explanation**: For $n \ge 3$, a matrix in $\mathcal{S}^+_{m,n}$ with a single
   nonzero row whose $1$-entries are non-contiguous is reducible under Bruhat meet (`cornerSum`
   entrywise maximum). At $(m, n) = (1, 3)$, the $1$-row matrix $A = [1, 0, 1] \in \mathcal{S}^+_{1,3}$
   has $\Sigma(A) = [1, 1, 2] = \max([0, 1, 2], [1, 1, 1]) = \max(\Sigma([0, 1, 1]), \Sigma([1, 0, 0]))$,
   so $[1, 0, 1] = [0, 1, 1] \wedge_B [1, 0, 0]$ is not meet-irreducible (matching Birkhoff's
   representation theorem, since the lattice length is $m \binom{n+1}{2}$ whereas there are
   $m(2^n - 1)$ single-nonzero-row matrices in $\mathcal{S}^+_{m,n}$). Meet-irreducibility holds
   if and only if the single nonzero row consists of a single nonempty **contiguous** interval of
   $1$'s (which coincides with all single-nonzero-row matrices in $\mathcal{S}^+_{m,n}$ iff
   $n \le 2$). In addition, in Example 4.4 ($m = n = 2$):
   - In the $(\mathcal{J}_{2,2}, \subseteq)$ table (line 985), row $(p)$ lists $\{b, c, f\}$,
     whereas $\Sigma(p) = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$ gives
     $\{u \in \mathcal{J}_{2,2} : u \le_B p\} = \{b, f, g\}$.
   - In the $(\mathcal{M}_{2,2}, \supseteq)$ table (line 994), row $(e)$ lists $\{b\}$, whereas
     $\{u \in \mathcal{M}_{2,2} : e \le_B u\} = \{e\}$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2101_04150/BruhatLattice.lean`):
   - `Papers.arxiv_2101_04150.not_infIrred_exSingleRowGap` (`[1, 0, 1]` in
     `SignRestrictedMatrix 1 3`)
   - `Papers.arxiv_2101_04150.mem_birkhoffSupIrredIso_exBruhatP_iff` and
     `Papers.arxiv_2101_04150.mem_birkhoffInfIrredIso_exBruhatE_iff`
4. **Sharp amended theorems** (`Papers/arxiv_2101_04150/BruhatLattice.lean`):
   - `Papers.arxiv_2101_04150.SignRestrictedMatrix.infIrred_iff_isContiguousSingleRow`
   - `Papers.arxiv_2101_04150.SignRestrictedMatrix.isContiguousSingleRow_iff_of_cols_le_two`

---

### 4. Necessity direction in the Bruhat cover characterization on $(\mathcal{S}^+_{m,n}, \le_B)$ (`arXiv:2101.04150v1`, Section 4, Corollary ``, lines 1136–1150)

1. **Source location**: `main.tex` (`arXiv:2101.04150v1`), Section 4,
   Corollary 4.8 (``, lines 1136–1150).
2. **Mathematical explanation**: Corollary 4.8 states that $A$ covers $C$ in
   $(\mathcal{S}^+_{m,n}, \le_B)$ if and only if $C$ is obtained from $A$ by one of the three
   operations `(i)`–`(iii)` that increase $\sum_{i,j} \Sigma_{i,j}$ by $1$. Every such operation is
   **sufficient** for $A$ to cover $C$, while **necessity** does not hold already on
   $(\mathcal{S}^+_{2,2}, \le_B)$ because $(\mathcal{S}^+_{m,n}, \le_B)$ is not graded by
   $\sum_{i,j} \Sigma_{i,j}$: in Figure 4.1 (`main.tex:698`), matrix
   $(c) = \bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$ covers
   $(b) = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$ in
   $(\mathcal{S}^+_{2,2}, \le_B)$ (as the unique element strictly between them in $\mathcal{S}_{2,2}$
   is $(p) = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & -1 \end{smallmatrix}\bigr) \notin \mathcal{S}^+_{2,2}$),
   with $\sum \Sigma(b) - \sum \Sigma(c) = 4 - 2 = 2 \ne 1$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2101_04150/BruhatCover.lean`):
   - `Papers.arxiv_2101_04150.covBy_bruhatCoverCounterexample`
   - `Papers.arxiv_2101_04150.not_forall_covBy_iff_isPaperBruhatCoverOp`
4. **Sharp amended theorems** (`Papers/arxiv_2101_04150/BruhatCover.lean`):
   - `Papers.arxiv_2101_04150.IsPaperBruhatCoverOp.covBy` (sufficiency `(⇐)`)
   - `Papers.arxiv_2101_04150.NonnegSignRestrictedMatrix.covBy_iff` (exact bidirectional
     characterization of all Bruhat covers in `NonnegSignRestrictedMatrix m n`)

---

### 5. Integrality hypothesis on $B$ in Theorem `` (`arXiv:2101.04150v1`, Section 5, lines 1203–1207)

1. **Source location**: `main.tex` (`arXiv:2101.04150v1`), Section 5,
   Theorem 5.3 (``, lines 1203–1207).
2. **Mathematical explanation**: Quoting Brualdi–Dahl (2017), Theorem 5.3 writes *"Let $B = [b_{ij}]$
   be an $n \times n$ nonnegative matrix"* without stating that $B$ is **integral**. For $n = 1$ and
   the nonnegative real matrix $B = [1/2]$, the linear system `\eqref{eq:B-maj_0}` has solution set
   $\{[1/2]\}$, whereas no integral $1 \times 1$ matrix satisfies $a_{11} = 1/2$, so the convex hull
   of integral sum-majorized matrices is $\emptyset \ne \{[1/2]\}$. When $B$ is a nonnegative
   **integral** matrix, total unimodularity of the corner-sum difference constraints yields the
   exact equality.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2101_04150/Polytope.lean`):
   - `Papers.arxiv_2101_04150.convexHull_isSumMajorized_half_fin_one_ne`
   - `Papers.arxiv_2101_04150.exists_nonneg_real_convexHull_isSumMajorized_ne`
4. **Sharp amended theorems** (`Papers/arxiv_2101_04150/Polytope.lean`):
   - `Papers.arxiv_2101_04150.convexHull_isSumMajorized_int` (for all nonnegative integer matrices
     `B : Matrix (Fin n) (Fin n) ℤ`)
   - `Papers.arxiv_2101_04150.convexHull_isAlternatingSign` (`B = J` ASM polytope specialization)

---

### 6. Disjoint-decomposition specialization in Corollary `` (`arXiv:2101.04150v1`, Section 6, lines 1329–1346)

1. **Source location**: `main.tex` (`arXiv:2101.04150v1`), Section 6,
   Corollary 6.2 (``, lines 1341–1346; cf. line 1329).
2. **Mathematical explanation**: Line 1329 defines the canonical decomposition $A = A_1 - A_2$ of
   $A \in \mathcal{A}^\pm(\cdot, \cdot)$ into **entrywise disjoint** $(0, 1)$-matrices
   ($A_1 \sqcap A_2 = \emptyset$). Corollary 6.2 then states that for nonnegative $R, S \in \mathbb{Z}^n$,
   $e = (1, \dots, 1)$, $R' = R - e$, and $S' = S - e$, there exists $A = A_1 - A_2 \in
   \mathcal{A}^\pm(e, e)$ with $A_1 \in \mathcal{A}(R, S)$ iff $\mathcal{A}(R, S) \ne \emptyset$ and
   $\mathcal{A}(R', S') \ne \emptyset$. Under the disjoint $(0, 1)$-decomposition
   $A_1 \sqcap A_2 = \emptyset$, this fails at $n = 2$, $R = S = (2, 2)$: both
   $\mathcal{A}((2, 2), (2, 2)) = \{J_2\}$ and $\mathcal{A}((1, 1), (1, 1))$ are nonempty, yet
   $A_1 = J_2$ and $A_1 \sqcap A_2 = \emptyset$ force $A_2 = 0$ and
   $A_1 - A_2 = J_2 \notin \mathcal{A}^\pm(e, e)$. Substituting $R_1 = S_1 = e$ ($k = 1$) into
   Theorem 6.1 instead characterizes $(e, e;\, R', S')$ joint realizations $A_1 = B_1 + A_2$ with
   $A_2 \le A_1$ and $A_1 - A_2 = B_1 \in \mathcal{A}(e, e)$, while dropping
   $A_1 \sqcap A_2 = \emptyset$ makes $A_1 - A_2 \in \mathcal{A}^\pm(e, e)$ hold for any
   $A_1 \in \mathcal{A}(R, S)$ and $A_2 \in \mathcal{A}(R', S')$. (Note also that Section 6's
   standing nonnegativity convention from line 1326 is carried explicitly as `0 ≤ S₁ j` in
   `hasJointRealization_iff`.)
3. **Compiling Lean counterexample** (`Papers/arxiv_2101_04150/JointRealization.lean`):
   - `Papers.arxiv_2101_04150.exists_counterexample_cor_joint_disjoint`
4. **Sharp amended theorems** (`Papers/arxiv_2101_04150/JointRealization.lean`):
   - `Papers.arxiv_2101_04150.exists_zeroOne_sub_eq_allOnes_iff` (Corollary 6.2 for general
     $\{0, 1\}$-matrix differences $A_1 - A_2 \in \mathcal{A}^\pm(e, e)$)
   - `Papers.arxiv_2101_04150.hasJointRealization_allOnes_iff` and
     `Papers.arxiv_2101_04150.hasJointRealization_allOnes_iff_exists_zeroOne_sub_le` (exact
     Theorem 6.1 specialization at $R_1 = S_1 = e$, $k = 1$)

---

### Minor Typographical Notes in Informal Prose and Index Bounds (`arXiv:2101.04150v1`)

- **Section 2, line 178 (`arXiv:2101.04150v1`)**: writes $\sum_{i=1}^n r_i$ where $\sum_{i=1}^m r_i$
  is intended (`Papers.arxiv_2101_04150.sum_rowSum_le_of_isSignRestricted`).
- **Section 3, line 398 (`arXiv:2101.04150v1`)**: writes $R' = R + e_{(m)}$ and $S' = S + e_{(n)}$ in
  prose for the line sums of $A + J$, whereas adding the $m \times n$ all-ones matrix $J$ shifts row
  sums by $n e_{(m)}$ and column sums by $m e_{(n)}$ (matching Corollary 3.4 at line 413;
  `Papers.arxiv_2101_04150.signMatrixEquivZeroOneTwo`).
- **Section 4, line 756 (`arXiv:2101.04150v1`)**: writes $(\mathcal{P}_n, \le_B)$ and
  $(\mathcal{P}^*_{m,n}, \le_B)$ where $(\mathcal{S}^+_{m,n}, \le_B)$ and $(\mathcal{S}_{m,n}, \le_B)$
  are intended as having maximum element $O_{m,n}$ and minimum element $\Upsilon_{m,n}$
  (`Papers.arxiv_2101_04150.not_isPermutationMatrix_zero`,
  `Papers.arxiv_2101_04150.not_isSubpermutationMatrix_upsilonMatrix`).
- **Section 5, Equations `\eqref{eq:B-maj}`, `\eqref{eq:A-S-rel}`, `\eqref{eq:k-ASM-S}`, lines
  1214–1265 (`arXiv:2101.04150v1`)**: prints square index ranges $1 \le i, j \le n$ for an
  $m \times n$ matrix $A = [a_{ij}]$ where $1 \le i \le m$, $1 \le j \le n$ is intended
  (`Papers.arxiv_2101_04150.cSignMatrixPolytope_eq_linear_system`).

## Source & Attribution

- **Title**: *Sign-restricted matrices of 0's, 1's, and −1's*
- **Author(s)**: Richard A. Brualdi, Geir Dahl
- **Copyright**: Copyright © 2021 Richard A. Brualdi, Geir Dahl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04150 (`arXiv:2101.04150v1`, `arXiv:2101.04150`); DOI: https://doi.org/10.1016/j.laa.2021.01.001; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source TeX**: `main.tex` (`arXiv:2101.04150v1`)
- **Root module**: `Papers/arxiv_2101_04150.lean` (`namespace Papers.arxiv_2101_04150`)
- **Axiom & Scope Disclosure**: Every definition, proposition, lemma, theorem, corollary, and concrete example in `main.tex` is formalized with `0` `sorry`s and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `PaperLib` megatheorem axioms and **zero** conditional open-conjecture hypotheses.
- **Reusable `PaperLib` prerequisites authored**:
  - `PaperLib.Combinatorics.GaleRyser.BoundedRealization`: uniform $\{0, 1, \dots, p\}$-bounded bipartite flow network on `TauCeti.Flow` and Brualdi–Ryser bounded line-sum realization criteria.
  - `PaperLib.Combinatorics.GaleRyser.Interchange`: elementary $2 \times 2$ interchanges, Ryser–Anstee uniform $[\ell, u]$-box interchange connectivity, and the Anstee–Brualdi–Ross joint $\{0, 1\}$-realization theorem.
- **Upstream `Mathlib` / `TauCeti` / `PaperLib` carriers reused**:
  - `PaperLib.Combinatorics.AlternatingSignMatrix.Basic` (`Matrix.IsAlternatingSign`, `AlternatingSignMatrix`, `List.IsAlternatingOneList`, `Matrix.nonzeroVecEntries`)
  - `PaperLib.Combinatorics.Digraph.Basic` & `PaperLib.Combinatorics.Digraph.Acyclic` (`Digraph`, `Digraph.IsLoopless`, `Digraph.IsAcyclic`, `Digraph.inDegree`, `Digraph.outDegree`)
  - `PaperLib.Optimization.IntegerProgramming.TotalUnimodularity` (`Matrix.IsTotallyUnimodular.integerHull_box_inter_eq`)
  - `TauCeti.Combinatorics.Network.ShortestAugmentation` (`TauCeti.Flow`)
  - `Mathlib.Order.Completion` (`DedekindCut`) and `Mathlib.Order.Birkhoff` (`OrderIso.lowerSetSupIrred`, `SupIrred`, `InfIrred`)

## Mathematical Overview

All paper-specific declarations below reside inside `namespace Papers.arxiv_2101_04150`:

1. **Foundations, Column Alternation, Line Sums & Corner-Sum Posets (`Defs.lean`, `CornerSum.lean`)**:
   - Formalizes sign-restricted matrices (`IsSignRestricted`), $\{0, 1\}$-valued sign-restricted matrices (`IsNonnegSignRestricted`), subpermutation matrices (`IsSubpermutationMatrix`), column $+1 / -1$ alternation and last-nonzero column-sum characterizations (`IsSignRestricted.col_nonzero_alternating`, `IsSignRestricted.colSum_eq_one_iff_getLast`, `IsSignRestricted.colSum_eq_zero_iff_getLast`), ASM and leading-submatrix inclusions, canonical staircase realizations (`staircaseSRM`, Proposition 2.1 `exists_isSignRestricted_rowSum_colSum_iff`), subset multichain bijections (`nonnegSignRestrictedEquivMultichain`), the corner-sum linear isomorphism (`cornerSumLinearEquiv`), and the bundled Bruhat posets `SignRestrictedMatrix` and `NonnegSignRestrictedMatrix`.
2. **Maximum Nonzero Counts (`MaxNonzeros.lean`) & Generalized Digraph Incidence Matrices (`DigraphIncidence.lean`)**:
   - Defines $\zeta_{m,n}$ (`maxSRMNonzeros`) with guarded `sSup` bounds, constructs the unified diamond-plus-alternating extremal SRM (`extremalNonzeroSRM`), proves the exact unconditional formula `maxSRMNonzeros_eq` for all $m \ge 1$, proves the diagonal formula `maxSRMNonzeros_diag_eq` (`\eqref{eq:max}`) unconditionally, and establishes both compiling counterexamples at $(1, 2)$, $(5, 1)$, $(6, 1)$ and the sharp validity regime $m \ge 2$, $n \ge \lfloor m / 2 \rfloor$ for `\eqref{eq:max-mn}` (`maxSRMNonzeros_eq_paperMaxNonzerosFormula`).
   - Formalizes generalized incidence matrices `genIncidenceMatrix` on loopless `Digraph V` carriers and proves Theorem 2.5 (`exists_genIncidenceMatrix_isSignRestricted_iff`) via topological vertex ordering and inductive maximal-path peeling.
3. **Interchanges for SRMs and $(0, \pm 1)$-Matrices (`Interchange.lean`)**:
   - Proves Theorem 3.1 (`exists_srm_interchange_seq_to_nonneg`, `exists_srm_interchange_seq`) via top-left $-1$ elimination and Ryser $\{0, 1\}$-interchanges.
   - Establishes the $A \mapsto A + J$ bijection `signMatrixEquivZeroOneTwo`, Lemma 3.3 (`exists_zero_one_two_rowSum_colSum_iff`), Corollary 3.4 (`exists_isSignValued_rowSum_colSum_iff`), Lemma 3.6, and Corollary 3.7 (`exists_isSignValued_interchange_seq`).
   - Resolves Theorem 3.9 (``) and Example 3.10 with compiling counterexamples on $3 \times 3$ and $6 \times 8$ together with the sharp 3-way `List.TFAE` characterization `tfae_signValued_eq_zeroOneValued` ($k = 0 \lor l = 0$, equivalently $(\forall i,\, r_i \ge n - 1) \lor (\forall j,\, s_j \ge m - 1)$).
4. **Bruhat Distributive Lattice, MacNeille Completion, Operations & Covers (`BruhatLattice.lean`, `BruhatInterchange.lean`, `BruhatCover.lean`)**:
   - Equips `SignRestrictedMatrix m n` with a computable `DistribLattice` structure (`cornerSum` `sup`/`inf` duality), proves meet-density (`inf_rowJumpNonnegSRM_eq`) and join-density (`sup_twoRowUpperNonnegSRM_eq`), and constructs the canonical Dedekind–MacNeille completion order isomorphism `SignRestrictedMatrix.equivDedekindCut : SignRestrictedMatrix m n ≃o DedekindCut (NonnegSignRestrictedMatrix m n)` (Theorem 4.2).
   - Characterizes meet-irreducibles as single-row contiguous intervals (`SignRestrictedMatrix.infIrred_iff_isContiguousSingleRow`, with $1 \times 3$ counterexample `[1, 0, 1]` to the unguarded single-row statement), establishes Birkhoff representations (`birkhoffSupIrredIso`, `birkhoffInfIrredIso`), proves the sum-matrix characterization of $\mathcal{S}^+_{m,n}$ (Lemma 4.5), proves Bruhat-interchange connectivity on $\mathcal{A}(R, \mathbf{1})$ (Lemma 4.6) and four-operation reachability on $\mathcal{S}^+_{m,n}$ (Theorem 4.7), and resolves Corollary 4.8 with sufficiency (`IsPaperBruhatCoverOp.covBy`), $2 \times 2$ necessity counterexample, and exact cover characterization (`NonnegSignRestrictedMatrix.covBy_iff`).
5. **Sign Matrix Polytopes, Total Unimodularity & Decomposition (`Polytope.lean`)**:
   - Proves Poincaré total unimodularity for directed-difference matrices and deduces the convex-hull characterizations of $\mathcal{A}^\pm(R, S)$ (Theorem 3.11), integral sum-majorized matrices (amended Theorem 5.3 + non-integral counterexample + ASM polytope corollary), and $c$-SRM / SRM polytopes $\mathcal{P}^c_{m,n}$ and $\mathcal{P}_{m,n}$ (Theorem 5.4).
   - Proves affine dimension $\dim \mathcal{P}_{m,n} = mn$, extreme-point characterizations of alternating vectors $\mathcal{X}_n$ (Lemma 5.2) and $\mathcal{P}_{m,n}$ (Theorem 5.1), and signed decomposition into pairwise disjoint subpermutation matrices (Theorem 5.5).
6. **Joint $\{0, 1\}$-Realizations (`JointRealization.lean`)**:
   - Formalizes the bijection between $(0, \pm 1)$-matrices and disjoint $\{0, 1\}$ pairs, proves the Anstee–Brualdi–Ross Theorem 6.1 (`hasJointRealization_iff`), and resolves Corollary 6.2 with a $2 \times 2$ counterexample to the disjoint-parts reading and proofs of both sharp valid formulations (`exists_zeroOne_sub_eq_allOnes_iff`, `hasJointRealization_allOnes_iff`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:2101.04150v1`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2101_04150`) |
|:--- |:--- |:--- |
| Sec. 1, SRMs, column alternation, ASM submatrices, Example 1.1 `` (lines 109–149) | `Defs.lean` | `IsSignValued`, `IsSignRestricted`, `IsNonnegSignRestricted`, `IsSubpermutationMatrix`, `IsSignRestricted.col_nonzero_alternating`, `IsSignRestricted.colSum_eq_one_iff_getLast`, `IsSignRestricted.colSum_eq_zero_iff_getLast`, `isSignRestricted_and_partialRowSum_and_sums_iff_isAlternatingSign`, `AlternatingSignMatrix_isSignRestricted_submatrix_castLE`, `isSignRestricted_exOneA1`, `isSignRestricted_exOneA2`, `isSignRestricted_exOneA3` |
| Sec. 2, Prop. 2.1 ``, row-sum & sign-count bounds (lines 159–179, 253) | `Defs.lean` | `staircaseSRM`, `existsUnique_isNonnegSignRestricted_staircase`, `exists_isSignRestricted_rowSum_colSum_iff`, `exists_isNonnegSignRestricted_rowSum_colSum_iff`, `sum_rowSum_le_of_isSignRestricted`, `oneCount_sub_negOneCount_le_of_isSignRestricted` |
| Sec. 2, Ex. 2.2 ``, Thm. 2.3 `` (`\eqref{eq:max-mn}`, `\eqref{eq:max}`) (lines 182–250) | `MaxNonzeros.lean` | `maxSRMNonzeros`, `extremalNonzeroSRM`, `maxSRMNonzeros_six_eight`, `maxSRMNonzeros_nine_eleven`, `maxSRMNonzeros_eq`, `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_one_two`, `not_maxSRMNonzeros_eq_paperMaxNonzerosFormula_five_one`, `maxSRMNonzeros_eq_paperMaxNonzerosFormula`, `maxSRMNonzeros_diag_eq` |
| Sec. 2, Ex. 2.4 ``, Thm. 2.5 `` (lines 271–325) | `DigraphIncidence.lean` | `incidenceMatrix`, `not_isSignRestricted_incidenceMatrix`, `genIncidenceMatrix`, `genIncidenceMatrix_exIncDigraph`, `exists_genIncidenceMatrix_isSignRestricted_iff` |
| Sec. 3, Thm. 3.1 ``, Ex. 3.2 `` (lines 335–392) | `Interchange.lean` | `interchangeMatrix2x2`, `IsSRMInterchangeStep`, `exists_srm_interchange_seq_to_nonneg`, `exists_srm_interchange_seq`, `exOneA3_srm_interchange_reduction` |
| Sec. 3, Shift bijection, Lem. 3.3 ``, Cor. 3.4, Ex. 3.5, Lem. 3.6 ``, Cor. 3.7 ``, Ex. 3.8 (lines 396–515) | `Interchange.lean` | `signMatrixEquivZeroOneTwo`, `exists_zero_one_two_rowSum_colSum_iff`, `exists_isSignValued_rowSum_colSum_iff`, `exThreeFive_isSignValued_and_not_exists_isZeroOneValued`, `exists_zero_one_two_interchange_seq`, `exists_isSignValued_interchange_seq`, `exThreeEight_interchange_chain` |
| Sec. 3, Thm. 3.9 ``, Ex. 3.10 (lines 523–570) | `Interchange.lean` | `IsZeroBlockLineSumParam`, `errata_disproof_thm39_reverse_3x3`, `errata_disproof_ex310_6x8`, `exists_isZeroBlockLineSumParam_of_signValued_iff_zeroOneValued`, `signValued_rowSum_colSum_iff_zeroOneValued_iff_isZeroBlockLineSumParam`, `tfae_signValued_eq_zeroOneValued` |
| Sec. 3, Thm. 3.11 `` (lines 580–597) | `Polytope.lean` | `convexHull_signValued_rowSum_colSum_rect`, `convexHull_signValued_rowSum_colSum` |
| Sec. 4, Multichains, corner sums, Bruhat posets, Ex. 4.1 `` (lines 605–760) | `CornerSum.lean`, `BruhatLattice.lean` | `SetMultichain`, `nonnegSignRestrictedEquivMultichain`, `cornerSumLinearEquiv`, `SignRestrictedMatrix`, `NonnegSignRestrictedMatrix`, `SubpermutationMatrix`, `IntPermutationMatrix`, `sum_cornerSum_upsilonSRM`, `not_exists_isLUB_exBruhatB_exBruhatG`, `isLUB_exBruhatB_exBruhatG_exBruhatP` |
| Sec. 4, Thm. 4.2 ``, Ex. 4.3 ``, meet-irreducibles, Birkhoff, Ex. 4.4 ``, Lem. 4.5 `` (lines 802–1034) | `BruhatLattice.lean` | `SignRestrictedMatrix.instDistribLattice`, `inf_rowJumpNonnegSRM_eq`, `sup_twoRowUpperNonnegSRM_eq`, `SignRestrictedMatrix.equivDedekindCut`, `not_infIrred_exSingleRowGap`, `SignRestrictedMatrix.infIrred_iff_isContiguousSingleRow`, `SignRestrictedMatrix.birkhoffSupIrredIso`, `SignRestrictedMatrix.birkhoffInfIrredIso`, `exists_isNonnegSignRestricted_cornerSum_eq_iff` |
| Sec. 4, Lem. 4.6 ``, Thm. 4.7 ``, Cor. 4.8 `` (lines 1036–1150) | `BruhatInterchange.lean`, `BruhatCover.lean` | `IsBruhatInterchangeStep`, `bruhatLE_iff_reflTransGen_isBruhatInterchangeStep`, `NonnegSRMBruhatStep`, `le_iff_reflTransGen_nonnegSRMBruhatStep`, `exists_monotone_nonnegSRMBruhatStep_chain`, `IsPaperBruhatCoverOp.covBy`, `not_forall_covBy_iff_isPaperBruhatCoverOp`, `NonnegSignRestrictedMatrix.covBy_iff` |
| Sec. 5, Polytope dim, Thm. 5.1 ``, Lem. 5.2 ``, Thm. 5.3 ``, Thm. 5.4 ``, Thm. 5.5 `` (lines 1155–1306) | `Polytope.lean` | `signMatrixPolytope`, `finrank_vectorSpan_signMatrixPolytope`, `extremePoints_convexHull_alternatingUnitFirstVecs`, `extremePoints_signMatrixPolytope`, `IsSumMajorized`, `convexHull_isSumMajorized_half_fin_one_ne`, `convexHull_isSumMajorized_int`, `IsCSignRestricted`, `cSignMatrixPolytope_eq_linear_system`, `exists_disjoint_subpermutation_signed_sum` |
| Sec. 6, Joint realizations, Thm. 6.1 ``, Cor. 6.2 `` (lines 1322–1346) | `JointRealization.lean` | `IsJointRealizationOf`, `HasJointRealization`, `signValuedEquivDisjointBinary`, `hasJointRealization_iff`, `exists_counterexample_cor_joint_disjoint`, `exists_zeroOne_sub_eq_allOnes_iff`, `hasJointRealization_allOnes_iff` |
