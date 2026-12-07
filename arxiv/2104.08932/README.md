# Integer Solutions of $a^2 + ab + b^2 = 7^n$ (`arXiv:2104.08932`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Integer solutions of $a^2+ab+b^2=7^n$* by Tien Nam Le and Tung Tho Nguyen (`arXiv:2104.08932`, `math.NT`, 2021).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing Tien Nam Le and Tung Tho Nguyen, *Integer solutions of $a^2+ab+b^2=7^n$* (`arXiv:2104.08932`, `main.tex`), together with Lean 4 counterexamples and amended formulations.

### 1. Section 2, Proposition 2: Missing $3 \nmid r$ Hypothesis

- **Source location**: `arXiv:2104.08932` (`main.tex`, Section 2 `\begin{Pro}`, lines 212–214).
- **Source statement**:
  > For every $r$ such that there exists $(a_0, b_0)$ a pair of relatively prime positive integers such that $r = a_0^2 + b_0^2 + a_0 b_0$ the equation $a^2 + b^2 + ab = r^n$ has at least one positive integer solution $(a_n, b_n)$ such that $\gcd(a_n, b_n) = 1$.
- **Note**: The hypothesis $3 \nmid r$ (equivalently, $a_0 \not\equiv b_0 \pmod 3$) is omitted. Whenever $3 \mid r$ and $n \ge 2$, every integer solution $(a, b)$ of $a^2 + b^2 + ab = r^n$ satisfies $3 \mid a$ and $3 \mid b$, so $\gcd(a, b) \neq 1$ (`Papers.arxiv_2104_08932.not_coprime_of_three_dvd_of_two_le` in [`ElementaryAndParametrization.lean`](Papers/arxiv_2104_08932/ElementaryAndParametrization.lean)). Concrete counterexamples satisfying all literal hypotheses of Proposition 2:
  - **Minimal counterexample ($r = 3$, $n = 2$)**: Taking $(a_0, b_0) = (1, 1)$ gives $0 < 1$, $\gcd(1, 1) = 1$, and $r = 1^2 + 1^2 + 1 \cdot 1 = 3$, yet $a^2 + b^2 + ab = 9$ has no positive integer solutions at all (`proposition_two_counterexample_no_pos`, `proposition_two_counterexample`, `proposition_two_not_forall`).
  - **Composite counterexample ($r = 21$, $n = 2$)**: Taking $(a_0, b_0) = (1, 4)$ gives $0 < 1 < 4$, $\gcd(1, 4) = 1$, and $r = 1^2 + 4^2 + 1 \cdot 4 = 21$; at $n = 2$, positive solutions exist (such as $(9, 15)$), yet no positive coprime solution exists (`proposition_two_r21_no_coprime`).
- **Formalized statement**: Adding `¬ (3 ∣ r)` yields coprime positive integer solutions for all $n \ge 1$ (`proposition_two_repaired`), and in fact $3 \nmid r$ is both necessary and sufficient for solutions to exist for all $n \ge 1$ (`proposition_two_iff_not_three_dvd`).

### 2. Section 2, Proposition 3: Missing Ordering, Positivity, Congruence, and Scaling Conditions

- **Source location**: `arXiv:2104.08932` (`main.tex`, Section 2 `\begin{Pro}`, lines 216–222).
- **Source statement**:
  > The set of all positive integer solutions of the equation $x^2 + y^2 + xy = z^2$ is $M \cup N$; in which
  > $$M = \big\{(b^2 - a^2, a^2 + 2ab, a^2 + b^2 + ab) \mid (a, b) \in \mathbb{N}, \gcd(a, b) = 1\big\},$$
  > $$N = \left\{\left(\frac{b^2 - a^2}{3}, \frac{a^2 + 2ab}{3}, \frac{a^2 + b^2 + ab}{3}\right) \;\middle|\; (a, b) \in \mathbb{N}, a \equiv b \pmod 3, \gcd(a, b) = 1\right\}.$$
- **Note**: As stated, $M \cup N$ neither is contained in the positive solutions nor contains all positive solutions:
  1. **Non-positive triples in $M$**: Even restricting to positive parameters $a, b \ge 1$, taking $(a, b) = (1, 1)$ gives $(0, 3, 3) \in M$ with $x = 0 \not> 0$ (`proposition_three_counterexample_nonpositive`), and in $\mathbb{Z}$ any $a > b$ gives $b^2 - a^2 < 0$.
  2. **Non-primitive triples missing from $M \cup N$**: Every triple in $M \cup N$ has at most a factor of $3$ common to $x$ and $y$ (e.g., $(15, 9, 21) \in M$ from $(a, b) = (1, 4)$ with $\gcd(15, 9) = 3$, see `proposition_three_nonprimitive_in_M`), whereas $2$-multiples such as $(6, 10, 14) = 2(3, 5, 7)$ are positive solutions outside $M \cup N$ (`proposition_three_counterexample_nonprimitive`, `proposition_three_ne`).
- **Formalized statement**: Restricting to $0 < a < b$ with $a \not\equiv b \pmod 3$ in `primitiveSetM` and $a \equiv b \pmod 3$ in `primitiveSetN` yields two disjoint sets (`primitiveSetM_disjoint_primitiveSetN`) related by coordinate swap (`swap_mem_primitiveSetN_iff`) whose union equals all **primitive** positive integer solutions (`mem_primitiveSetM_union_primitiveSetN_iff`), and taking all positive integer multiples $k(x_0, y_0, z_0)$ ($k \ge 1$) classifies all positive integer solutions (`positive_solution_iff_exists_mul_primitive`).

### 3. Section 2, Second Figure Caption: Segment Lengths $|B_1 C_2| = |B_2 C_3| = |C_1 B_3| = 56 \neq 55$

- **Source location**: `arXiv:2104.08932` (`main.tex`, Section 2, second `\begin{figure}...\end{figure}` caption ``, line 325).
- **Source statement**:
  > The green circle is constructed by the requirement that $A_1 C_3 = A_3 C_2 = A_2 C_1 = 16$, $C_3 A_3 = A_2 C_2 = A_1 C_1 = 39$. By Ptolemy's theorem we can see that $B_3 C_3 = B_2 C_2 = B_1 C_1 = 21$. Additionally, $A_1 B_2 = A_2 B_3 = A_3 B_1 = 56$, $B_2 C_1 = B_1 C_3 = B_3 C_2 = 35$, and $B_1 C_2 = B_2 C_3 = C_1 B_3 = 55$.
- **Note**: On the circle of radius $49/\sqrt{3}$ containing the scaled triangles $A_1 A_2 A_3$ and $B_1 B_2 B_3$ (with $|A_1 A_3| = 49$, $|A_1 B_2| = 56$, $|B_2 A_3| = 35$) and the green triangle $C_1 C_2 C_3$ placed by $|A_1 C_3| = 16$ and $|C_3 A_3| = 39$, the cyclic quadrilateral $C_3 A_1 B_2 A_3$ satisfies Ptolemy's theorem
  $$|C_3 A_1| \cdot |B_2 A_3| + |A_1 B_2| \cdot |A_3 C_3| = |C_3 B_2| \cdot |A_1 A_3|,$$
  i.e., $16 \cdot 35 + 56 \cdot 39 = 2744 = 56 \cdot 49$, so $|B_2 C_3| = 56$, and symmetrically $|B_1 C_2| = |B_2 C_3| = |C_1 B_3| = 56 \neq 55$ (`fig2_dist_BC_eq_56`, `fig2_caption_discrepancy` in [`DistanceGraphs.lean`](Papers/arxiv_2104_08932/DistanceGraphs.lean)). (The pairs that actually have distance $55$ are $A_1 C_2$, $A_2 C_3$, and $A_3 C_1$; see `fig2_dist_AC_fiftyFive`.)
- **Impact on $K_{3,3,3}$**: Because $56$ is even (whereas $55$ is odd), the corrected distances leave the pairs $(B_1, C_2)$, $(B_2, C_3)$, and $(C_1, B_3)$ non-adjacent in `oddDistanceGraph`, which is in fact necessary for $\{A_1, B_2, C_3\}$, $\{A_2, B_3, C_1\}$, and $\{A_3, B_1, C_2\}$ to form the three independent parts of the induced $K_{3,3,3}$ embedding `fig2_odd_K333`.

## Source & Attribution

- **Title**: *Integer solutions of $a^2+ab+b^2=7^n$*
- **Author(s)**: Tien Nam Le, Tung Tho Nguyen
- **Copyright**: Copyright © 2021 Tien Nam Le, Tung Tho Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08932 (`arXiv:2104.08932v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, claim, proposition, corollary, remark, and geometric distance-graph construction in `main.tex` (`arXiv:2104.08932`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, zero `sorry`s, and zero open-conjecture hypotheses:

- **Section 1 (Eisenstein integers proof)**: Models $\mathbb{Z}[\omega]$ ($\omega^2 = \omega - 1$) via the canonical norm-Euclidean maximal quadratic order `QuadraticAlgebra.OmegaOrder 1 (-3)`, constructs its complex embedding `eisensteinToComplex` sending $\omega \mapsto (1 + i\sqrt{3})/2$, derives the coupled and second-order recurrences for $(2+\omega)^n = a_n + b_n\omega$, proves $7 \nmid a_n$ and $\gcd(a_n, b_n) = 1$, extracts positive coprime solutions via `positivePairOfCoprime`, verifies the numerical table for $0 \le n \le 6$, and proves Proposition 1, Corollary 1 (with $a < b$), and Remark 1 (extending both Proposition 1 and Corollary 1 to all primes $p \equiv 1 \pmod 6$).
- **Section 2 (Elementary proof, parametrization, and distance graphs)**:
  - *Elementary induction*: Formalizes the three step identities, Claim 1 ($\gcd(a, 7) = 1$), and the elementary proof of Proposition 1 (`proposition_one_elementary`).
  - *Generalization to $r^n$ (Proposition 2)*: Exhibits explicit counterexamples at $r = 3$ and $r = 21$, proves the general $3 \mid r$ obstruction for $n \ge 2$, and proves the sharp amended criterion `proposition_two_iff_not_three_dvd` ($3 \nmid r$) via unique factorization in $\mathbb{Z}[\omega]$ (see `## Formalization Notes`).
  - *Parametrization of $x^2 + y^2 + xy = z^2$ (Proposition 3)*: Formalizes the unamended sets `paperSetM`, `paperSetN` and their counterexamples, defines the repaired disjoint primitive sets `primitiveSetM` and `primitiveSetN` ($0 < a < b$), proves coordinate-swap symmetry, characterizes all primitive positive solutions, and characterizes all positive integer solutions via positive scalar multiples (see `## Formalization Notes`).
  - *Integral and odd distance graphs*: Defines `integralDistanceGraph` and `oddDistanceGraph` on `EuclideanSpace ℝ (Fin 2)` using canonical `SimpleGraph.wheelGraph` and `EuclideanGeometry.IsIntegralDistanceSet`, embeds the $6$-point configuration ($K_{2,2,2}$ in `oddDistanceGraph`, $K_6$ and $W_5$ in `integralDistanceGraph`, odd $5$-cycle) and the $9$-point configuration ($K_{3,3,3}$ in `oddDistanceGraph`, $K_9$, $W_5$, and $W_7$ in `integralDistanceGraph`), proves the Ptolemy identities on both circumcircles, and records the true distance $56$ for $B_1 C_2, B_2 C_3, C_1 B_3$ (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv_2104_08932.lean`](Papers/arxiv_2104_08932/) | Re-exports all modules below in `namespace Papers.arxiv_2104_08932` |
| Section 1 (`Proposition 1`, table, `Corollary 1`, `Remark 1`, lines 39–165) | [`EisensteinProof.lean`](Papers/arxiv_2104_08932/EisensteinProof.lean) | `EisensteinInt`, `eisensteinToComplex`, `eisensteinPowSeq`, `seqA`, `seqB`, `not_seven_dvd_seqA`, `gcd_seqA_seqB`, `positivePairOfCoprime`, `proposition_one`, `numerical_table_n0_to_n6`, `corollary_one_lt`, `corollary_one`, `remark_one`, `remark_one_corollary` |
| Section 2 (`Claim 1`, `Proposition 2`, `Proposition 3`, lines 166–222) | [`ElementaryAndParametrization.lean`](Papers/arxiv_2104_08932/ElementaryAndParametrization.lean) | `step_identity_one`, `step_identity_two`, `step_identity_three`, `claim_one`, `proposition_one_elementary`, `proposition_two_counterexample`, `proposition_two_r21_no_coprime`, `not_coprime_of_three_dvd_of_two_le`, `proposition_two_repaired`, `proposition_two_iff_not_three_dvd`, `paperSetM`, `paperSetN`, `proposition_three_counterexample_nonprimitive`, `proposition_three_counterexample_nonpositive`, `proposition_three_nonprimitive_in_M`, `proposition_three_ne`, `primitiveSetM`, `primitiveSetN`, `swap_mem_primitiveSetN_iff`, `mem_primitiveSetM_union_primitiveSetN_iff`, `positive_solution_iff_exists_mul_primitive` |
| Section 2 (Figures 1 & 2, lines 223–328) | [`DistanceGraphs.lean`](Papers/arxiv_2104_08932/DistanceGraphs.lean) | `integralDistanceGraph`, `oddDistanceGraph`, `fig1Point`, `fig1_on_circle`, `fig1_ptolemy_B2_A1`, `fig1_odd_K222`, `fig1_integral_K6`, `fig1_isIntegralDistanceSet`, `fig1_fiveCycle_odd`, `fig1_fiveCycle_not_induced`, `fig1_integral_fiveWheel`, `fig2Point`, `fig2_on_circle`, `fig2_ptolemy_B3_C3`, `fig2_caption_discrepancy`, `fig2_odd_K333`, `fig2_integral_K9`, `fig2_isIntegralDistanceSet`, `fig2_integral_fiveWheel`, `fig2_integral_sevenWheel` |
