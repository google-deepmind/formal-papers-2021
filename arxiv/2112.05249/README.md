# Formalization of `arXiv:2112.05249v1` (*A SAT Encoding to Compute Aperiodic Tiling Rhythmic Canons*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A SAT Encoding to Compute Aperiodic Tiling Rhythmic Canons*
- **Author(s)**: Gennaro Auricchio, Luca Ferrarini, Stefano Gualandi, Greta Lanzarotto, Ludovico Pernazza
- **Copyright**: Copyright © 2021 Gennaro Auricchio, Luca Ferrarini, Stefano Gualandi, Greta Lanzarotto, Ludovico Pernazza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05249 (`arXiv:2112.05249v1`, compiled from `paper_v2.tex` and `inner-outer-image.tex`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers every mathematical definition, example, voice-onset figure, structural characterization, Integer Linear Programming (ILP) formulation, and propositional CNF / SAT encoding of the Aperiodic Tiling Complements Problem in the compiled preprint `arXiv:2112.05249v1` (`paper_v2.tex` and `inner-outer-image.tex`, Sections 1–3; Section 4 presents empirical solver runtime comparisons in Tables 1–2 and Python/PySAT software implementation details rather than mathematical theorems).

- **Direct Sums, Tiling Rhythmic Canons, and Voice-Onset Grids (`Defs.lean`, `BasicTheory.lean`)**:
  - Addition map $\sigma : A \times B \to \mathbb{Z}_n$, Minkowski sumset $A + B$, direct sum $A \oplus B$, and tiling rhythmic canons $(A, B)$ of period $n$ (Section 2, Definition 1, ).
  - Translation invariance of the tiling property and normalization to complements containing $0$ (Section 2, Remark 1).
  - Example 1 ($n = 9$, $A = \{0, 1, 5\}$, $B = \{0, 3, 6\}$) together with the $3 \times 9$ voice-onset occupancy grids of Figures 1 and 2 (`inner-outer-image.tex`, , ), proving that $(A, B)$ is a tiling rhythmic canon with $A$ aperiodic and $B$ periodic of period $3$.
  - Periodicity modulo $z \in \mathbb{Z}_n$, aperiodic rhythms, and Vuza canons (Section 2, Definitions 2–3, ), including a verified concrete Vuza canon in $\mathbb{Z}_{72}$.
  - Reduction of periodicity testing to the maximal proper divisors $\mathcal{D}_n = \{n / p \mid p \text{ prime factor of } n\}$ (Section 2, Remark 2, ).
  - Characteristic polynomial equivalence $p_A(x) \cdot p_B(x) \equiv \sum_{k=0}^{n-1} x^k \pmod{x^n - 1}$ in $\mathbb{Z}[X]$ (Section 2, Lemma 1, ).
- **Integer Linear Programming Formulation (`ILPModel.lean`)**:
  - Circulant indicator matrix $T = \mathrm{circulant}(\bm{a})$ and linear tiling constraints $(T \bm{x})_j = 1$ (Section 3, Equation (2) and surrounding discussion).
  - Linearized residue-class aperiodicity constraints using auxiliary binary variables $y_{d,i}, z_{d,i}, u_{d,i} \in \{0, 1\}$ for $d \in \mathcal{D}_n$ and $0 \le i < d$ (Section 3, Equations (4)–(8)).
  - Constructive bijection `ilpSolutionEquiv` between feasible ILP assignments and `aperiodicComplements n A`.
- **Propositional CNF / SAT Encoding (`SATEncoding.lean`, `ErrataExamples.lean`)**:
  - Propositional CNF syntax and semantics (`SATLit`, `SATClause`, `SATFormula`, `evalFormula`).
  - `Exactly-one` CNF clauses (`At-least-one` and pairwise `At-most-one`) encoding $A \oplus B = \mathbb{Z}_n$ (Section 3, Equation (3), ).
  - CNF clauses encoding $u_{d,i} \leftrightarrow (\bigwedge_{k=0}^{n/d-1} x_{i+kd}) \lor (\bigwedge_{k=0}^{n/d-1} \neg x_{i+kd})$ and $\bigvee_{l=0}^{d-1} \neg u_{d,l}$ for every $d \in \mathcal{D}_n$ (Section 3, Equation (9), ).
  - Constructive bijections `satModelEquiv` (between satisfying truth assignments of `aperiodicTilingCNF n A` and `aperiodicComplements n A`) and `satModelEquivILP` (between satisfying SAT models and feasible ILP assignments).

## Formalization Notes

Minor statement discrepancies identified in the compiled LaTeX source of `arXiv:2112.05249v1` (`paper_v2.tex`) and verified with concrete counterexamples in `Papers/arxiv_2112_05249/ErrataExamples.lean`:

### 1. Non-Divisor Period Representatives in $\mathbb{Z}_n$ (`paper_v2.tex`, line 279)

- **Source statement**: Following Definition 2, `paper_v2.tex` (line 279) remarks that if a rhythm $A \subseteq \mathbb{Z}_n$ is periodic of period $z$, then $z$ must be a strict divisor of $n$ (under the paper's identification of $\mathbb{Z}_n$ with $\{0, 1, \dots, n - 1\}$).
- **Discrepancy**: For a non-zero element $z \in \mathbb{Z}_n \setminus \{0\}$, $z + A = A$ holds if and only if $\gcd(\mathrm{val}(z), n) + A = A$; the integer representative $\mathrm{val}(z) \in \{1, \dots, n - 1\}$ itself need not divide $n$.
- **Counterexample (`non_divisor_period_example`)**: In Example 1 ($n = 9$, $B = \{0, 3, 6\} \subseteq \mathbb{Z}_9$), $z = 6 \in \mathbb{Z}_9$ satisfies $6 \neq 0$ and $6 + B = \{6, 0, 3\} = B$, yet $6 \nmid 9$ as an integer (whereas $\gcd(6, 9) = 3$ is a strict divisor of $9$).
- **Formalization resolution**: `isPeriodicMod_exists_strict_divisor` (`BasicTheory.lean`) states that any non-zero period $z \in \mathbb{Z}_n$ yields a strict divisor $d = \gcd(\mathrm{val}(z), n)$ ($0 < d < n$, $d \mid n$) at which $A$ is also periodic.

### 2. Converse Direction of Multiple-Period Equivalence in Remark 2 (`paper_v2.tex`, line 307)

- **Source statement**: Remark 2 (`paper_v2.tex` line 307) states: *"a set $A$ is periodic modulo $z$ if and only if it is periodic modulo all the non-trivial multiples of $z$ dividing $n$."*
- **Discrepancy**: The forward direction holds (`isPeriodicMod_nsmul` in `BasicTheory.lean`: if $A$ is periodic modulo $z$, it is periodic modulo every non-zero multiple $k z$). The converse direction does not hold in general when $z$ has only one non-trivial multiple dividing $n$ (or when the non-trivial multiples dividing $n$ share a common factor larger than $z$). Nevertheless, the main conclusion of Remark 2—that $A$ is periodic if and only if $A$ is periodic modulo some maximal proper divisor $m \in \mathcal{D}_n = \{n / p \mid p \text{ prime factor of } n\}$—is completely valid and proved in `isPeriodicRhythm_iff_exists_maximalDivisors`.
- **Counterexample (`remark2_converse_counterexample`)**: Take $n = 8$, $z = 2$, and $A = \{0, 4\} \subseteq \mathbb{Z}_8$. The only non-trivial multiple of $2$ dividing $8$ is $m = 4$, and $4 + A = \{4, 0\} = A$, so $A$ is periodic modulo all non-trivial multiples of $2$ dividing $8$; however, $2 + A = \{2, 6\} \neq A$, so $A$ is not periodic modulo $2$.

### 3. Matrix Index Order in Equation (2) (`paper_v2.tex`, lines 369–371)

- **Source statement**: In Section 3 (`paper_v2.tex` lines 351–371), the circulant matrix $T$ of $A$ is defined with first column $\bm{a}$ and circular downward shifts in subsequent columns, i.e. $T_{i,j} = a_{(i - j) \bmod n}$, Equation (2) (line 369) is written $\sum_{i=0}^{n-1} T_{i,j} x_i = 1$ for all $j = 0, \dots, n - 1$, and line 371 states that Equation (2) imposes that exactly one variable in $\{x_{(n + i - j) \bmod n}\}_{j \in A}$ is $1$.
- **Discrepancy**: With $T_{i,j} = a_{(i - j) \bmod n}$, the sum $\sum_{i \in \mathbb{Z}_n} T_{i,j} x_i = \sum_{i \in \mathbb{Z}_n} a_{i - j} x_i$ is $(T^\top \bm{x})_j$, which for binary $\bm{x}$ characterizes $(-A) \oplus B = \mathbb{Z}_n$ (`satisfiesTransposedTilingLinear_iff` in `ILPModel.lean`), whereas $(T \bm{x})_i = \sum_{j \in \mathbb{Z}_n} T_{i,j} x_j = \sum_{j \in \mathbb{Z}_n} a_{i - j} x_j = 1$ imposes the condition of line 371 and Equation (3) (line 380). While the full system of Equation (2) for $\{0, 1\}$-vectors $\bm{x}$ is globally equivalent to $A \oplus B = \mathbb{Z}_n$ by Fourier/character symmetry (`Finset.isDirectSumTiling_neg_left_iff` in `CyclicTiling.lean` and `satisfiesTransposedTilingLinear_iff_isTilingRhythmicCanon` in `ILPModel.lean`), the individual linear expressions $(T \bm{x})_j$ and $(T^\top \bm{x})_j$ differ pointwise on non-tiling binary vectors whenever $A$ is asymmetric.
- **Verified example (`eq2_transpose_discrepancy`)**: For Example 1's rhythm $A = \{0, 1, 5\} \subseteq \mathbb{Z}_9$ and $B = \{0, 1, 2\} \subseteq \mathbb{Z}_9$, $(T \bm{x})_0 = T_{0, 0} x_0 + T_{0, 1} x_1 + T_{0, 2} x_2 = a_0 + a_8 + a_7 = 1$, whereas $(T^\top \bm{x})_0 = T_{0, 0} x_0 + T_{1, 0} x_1 + T_{2, 0} x_2 = a_0 + a_1 + a_2 = 2$.

### 4. Non-Periodicity Criterion Typo (`paper_v2.tex`, line 391)

- **Source statement**: In Section 3 (`paper_v2.tex` line 391), the text states: *"if there exists a $b \in B$ such that $(d + b) \bmod n \neq b$, then the canon $B$ is not periodic modulo $d$."*
- **Discrepancy**: For any $d \in \mathcal{D}_n$, $0 < d < n$, so $(d + b) \bmod n \neq b$ holds for *every* $b \in B$, regardless of whether $B$ is periodic modulo $d$. The intended condition is $(d + b) \bmod n \notin B$.
- **Counterexample (`line391_periodicity_typo_example`)**: For $n = 9$, $d = 3 \in \mathcal{D}_9$, and $B = \{0, 3, 6\} \subseteq \mathbb{Z}_9$, $b = 0 \in B$ satisfies $(3 + 0) \bmod 9 = 3 \neq 0$, yet $B$ is periodic modulo $3$.

### 5. Upper Summation Limit in Equations (6)–(7) (`paper_v2.tex`, lines 418–419)

- **Source statement**: In Section 3, Equation (4) (line 407) sums over $k = 0, \dots, n / d - 1$ ($n / d$ terms), whereas the MILP linearization Equations (6) and (7) (, lines 418–419) write the upper summation limit as $k = n / d$ ($n / d + 1$ terms, repeating $x_i$ modulo $n$). (In addition, line 395 refers informally to $d \in \mathcal{D}_n$ as a *"prime divisor"*, whereas $\mathcal{D}_n$ is the set of maximal proper divisors $n / p$.)
- **Discrepancy**: In integer arithmetic, summing $n / d + 1$ binary terms instead of $n / d$ terms causes the upper bound $n / d - 1$ in Equations (6)–(7) to be exceeded whenever $x_i = 1$ and $x_{i + kd} = 0$ for $1 \le k < n / d$, forcing $y_{d,i} = 1$ and $u_{d,i} = 1$ on non-constant residue classes. (By contrast, in the Boolean formula $C_2$ on line 455, extending the conjunction to $k = n / d$ is logically equivalent to $k < n / d$ by idempotence $x_i \land x_i \equiv x_i$, as proved in `c2_upper_limit_idempotent` in `SATEncoding.lean`.)
- **Counterexample (`eq6_eq7_upper_limit_counterexample`)**: For $n = 4$, $d = 2 \in \mathcal{D}_4$, $A = \{0, 2\}$, and the aperiodic tiling complement $B = \{0, 1\} \subseteq \mathbb{Z}_4$, summing over $k \in \{0, 1, 2\}$ yields $\sum_{k=0}^{2} x_{0 + 2k} = x_0 + x_2 + x_0 = 2 = n / d$ and $\sum_{k=0}^{2} x_{1 + 2k} = x_1 + x_3 + x_1 = 2 = n / d$, forcing $u_{2,0} = u_{2,1} = 1$ and violating $u_{2,0} + u_{2,1} \le d - 1 = 1$.
- **Formalization resolution**: `SatisfiesAperiodicityLinear` (`ILPModel.lean`) uses the intended range $0 \le k < n / d$ matching Equation (4).

## File Structure

- `Papers/arxiv_2112_05249.lean`: Root module exporting all formalized components.
- `Papers/arxiv_2112_05249/Defs.lean`: Section 2 definitions and API lemmas.
- `Papers/arxiv_2112_05249/BasicTheory.lean`: Section 2 propositions, Lemma 1, Example 1, Figures 1–2, and a concrete Vuza canon in $\mathbb{Z}_{72}$.
- `Papers/arxiv_2112_05249/ILPModel.lean`: Section 3 ILP formulation and solution bijection.
- `Papers/arxiv_2112_05249/SATEncoding.lean`: Section 3 propositional CNF encoding and model bijection.
- `Papers/arxiv_2112_05249/ErrataExamples.lean`: Direct SAT–ILP equivalence, Vuza canon non-vacuity witnesses, and verified counterexamples for the discrepancies documented in `## Formalization Notes`.
- `Papers/arxiv_2112_05249/formalization.yaml`: Machine-readable formalization provenance and status metadata (`v0.4`).
