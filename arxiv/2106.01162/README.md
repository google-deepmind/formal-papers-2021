# Formalization of *Kashiwa Lectures on "New Approaches to the Monster"* (`arXiv:2106.01162v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source of John McKay (edited and annotated by Yang-Hui He), *Kashiwa Lectures on "New Approaches to the Monster"* (`arXiv:2106.01162v1`, `kashiwa-lect.tex`), together with the concrete counterexamples and amended statements proved under standard Lean axioms in `Papers/arxiv_2106_01162/`.

---

### 1. Faber Polynomial Recursion in Footnote 25 (§2.6, `kashiwa-lect.tex:587-588`)

- **Printed statement**: Footnote 25 states
  $$F_n(0) = 1, \qquad F_n(w) = (w - a_0) F_{n-1}(w) - n a_n - \sum_{i=0}^{n-1} a_{n-i} F_i(w).$$
- **Note**: The base condition prints $F_n(0) = 1$ in place of $F_0(w) = 1$, and the coefficient indices in the recursion are shifted by $1$ relative to $f(z) = z + a_0 + \sum_{k \ge 1} a_k z^{-k}$ (the true recursion has $-n a_{n-1}$ and $-\sum_{i=1}^{n-2} a_{n-1-i} F_i(w) = -\sum_{k=1}^{n-2} a_k F_{n-1-k}(w)$ for $n \ge 2$, with $F_1(w) = w - a_0$).
- **Counterexample**: `Papers.arxiv_2106_01162.footnote_ftFn_recursion_counterexample` (`Papers/arxiv_2106_01162/FaberGrunsky.lean`) evaluates the Joukowsky sequence $a_1 = 1$, $a_k = 0$ ($k \ne 1$), where the printed right-hand side gives $X - 2 \ne X = F_1(X)$ at $n = 1$ and $X^2 - X \ne X^2 - 2 = F_2(X)$ at $n = 2$.
- **Formalized statement**: `Polynomial.faberPoly_succ_succ` (in `PaperLib.NumberTheory.ModularForms.FaberPolynomial`) and the Hessenberg determinant characterization `Papers.arxiv_2106_01162.faberPoly_eq_charpoly_faberHessenberg`.

### 2. Index-$2$ Sublattices in Figure 2(b) Caption and Footnote (§3, `kashiwa-lect.tex:687, 699`)

- **Printed statement**: The caption of Figure 2(b) and the accompanying footnote list the three index-$2$ sublattices of $\Lambda = \mathbb{Z} + z\mathbb{Z}$ as $\mathbb{Z} + 2z\mathbb{Z}$, $\mathbb{Z} + (1 + 2z)\mathbb{Z}$, and $2\mathbb{Z} + z\mathbb{Z}$.
- **Note**: Because $1 \in \mathbb{Z}$, the second printed lattice coincides with the first ($\mathbb{Z} + (1 + 2z)\mathbb{Z} = \mathbb{Z} + 2z\mathbb{Z}$), yielding only two distinct sublattices rather than three. The third index-$2$ sublattice corresponding to $\bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 2 \end{smallmatrix}\bigr)$ is $2\mathbb{Z} + (z + 1)\mathbb{Z}$.
- **Counterexample**: `Papers.arxiv_2106_01162.sublattice_caption_printed_counterexample` (`Papers/arxiv_2106_01162/HeckeModular.lean`) proves that for every $z \in \mathbb{H}$, $\mathbb{Z} + (1 + 2z)\mathbb{Z} = \mathbb{Z} + 2z\mathbb{Z}$ as additive subgroups of $\mathbb{C}$.
- **Formalized statement**: `Papers.arxiv_2106_01162.reps_two_card_and_sublattices` (`Papers/arxiv_2106_01162/HeckeModular.lean`), proving that $2z\mathbb{Z} + \mathbb{Z}$, $z\mathbb{Z} + 2\mathbb{Z}$, and $(z + 1)\mathbb{Z} + 2\mathbb{Z}$ are pairwise distinct index-$2$ sublattices of $z\mathbb{Z} + \mathbb{Z}$.

### 3. Sign in the Elementary Symmetric Function Generating Series (§3.3, Eq. (30), `kashiwa-lect.tex:980-981`)

- **Printed statement**:
  $$1 + \sum_{n \ge 1} b_n t^n = \prod_i (1 + x_i t) = \exp\!\left(\sum_{n \ge 1} \frac{-t^n}{n} \sum_i x_i^n\right).$$
- **Note**: Expanding $\log(1 + x_i t) = \sum_{n \ge 1} (-1)^{n-1} \frac{x_i^n t^n}{n}$ yields alternating signs $(-1)^{n-1} t^n / n$ rather than $-t^n / n$.
- **Counterexample**: `Papers.arxiv_2106_01162.elem_symm_gen_sign_counterexample` (`Papers/arxiv_2106_01162/FaberGrunsky.lean`) takes a single variable $x = (1)$, where the product $\prod_i (1 + x_i t) = 1 + t$ has $t^1$-coefficient $+1$, whereas $\exp\!\left(\sum_{n \ge 1} \frac{-t^n}{n} \sum_i x_i^n\right)$ has $t^1$-coefficient $-1$.
- **Formalized statement**: `Papers.arxiv_2106_01162.esymm_generating_series_eq_exp` (with exponent coefficient $(-1)^{n-1} n^{-1} \sum_i x_i^n$).

### 4. Sign of the Shifted Third Faber Polynomial from the Newton–Girard Matrix (§3.3, `kashiwa-lect.tex:990-1004`)

- **Printed statement**: Defining the $n \times n$ matrix $A_n$ with first column $(b_1, 2b_2, \dots, n b_n)^T$, lower-triangular entries $(A_n)_{i,j} = b_{i+1-j}$, and superdiagonal $1$, the text writes $F_n(b_1, \dots, b_n) = \det(A_n)$ and $F_3(f) = f^3 - 3 b_2 f - 3 b_3$ upon setting $b_1 = f$.
- **Note**: Expanding $\det(A_3)$ directly yields $b_1^3 - 3 b_2 b_1 + 3 b_3$ (the third Newton–Girard power sum $p_3$ in terms of elementary symmetric functions $b_k = e_k$), whose $b_3$-coefficient is $+3$, whereas the third Faber polynomial of $q^{-1}(1 + \sum_{k \ge 2} b_k q^k)$ is $z^3 - 3 b_2 z - 3 b_3$ (with $-3 b_3$).
- **Counterexample**: `Papers.arxiv_2106_01162.newtonGirard_shifted_F3_counterexample` (`Papers/arxiv_2106_01162/FaberGrunsky.lean`) evaluates at $b_1 = 0, b_2 = 0, b_3 = 1$, obtaining $\det(A_3) = 3 \ne -3 = b_1^3 - 3 b_2 b_1 - 3 b_3$.
- **Formalized statement**: `Papers.arxiv_2106_01162.det_newtonGirardMatrix_three` (giving $\det(A_3) = b_1^3 - 3 b_2 b_1 + 3 b_3$) and `Papers.arxiv_2106_01162.faberPoly_three_of_zero` (giving $F_3(z) = z^3 - 3 a_1 z - 3 a_2$).

### 5. Unrestricted vs. Finite-Order Modular Fictions in Norton's Conjecture (§3.4, Conjecture, `kashiwa-lect.tex:1025-1041`)

- **Printed statement**: Norton's Conjecture is stated for a normalized integral $q$-series $f(q) = q^{-1} + \sum_{k \ge 1} a_k q^k$ with branch 0 restricted to $f(q) = q^{-1} + c q$ for $c \in \{0, -1, 1\}$, without stating a finite-order (finitely many replicates) assumption on $f$.
- **Note**: For every integer $c \in \mathbb{Z}$, the modular fiction $f(q) = q^{-1} + c q$ is completely replicable with integer coefficients and replicates $f^{(k)}(q) = q^{-1} + c^k q$, and is never a genus-zero principal modulus. Restricting branch 0 to $c \in \{0, -1, 1\}$ therefore holds only when $f$ has finitely many distinct replicates; without the finite-order hypothesis, branch 0 must include all $c \in \mathbb{Z}$.
- **Counterexample**: `Papers.arxiv_2106_01162.nortonConjecture_fiction_two_separates_finite_order` (`Papers/arxiv_2106_01162/NortonBasis.lean`) proves that $f(q) = q^{-1} + 2 q$ is completely replicable with integer coefficients, is not a unit modular fiction ($2 \notin \{0, -1, 1\}$), has infinitely many distinct replicates, and is not a genus-zero principal modulus.
- **Amended statements**: `ModularForm.NortonReplicabilityConjecture` (all integral modular fictions $c \in \mathbb{Z}$) and `ModularForm.NortonFiniteOrderConjecture` (unit modular fictions $c \in \{0, -1, 1\}$ under finitely many replicates), with positive verifications `Papers.arxiv_2106_01162.nortonConjecture_unit_fictions_replicable` and `Papers.arxiv_2106_01162.nortonConjecture_jNormalized_genusZero`.

### 6. Extraneous $\frac{1}{n}$ Factor in the Inductive Replication Formula (§3.5, `kashiwa-lect.tex:1114-1118`)

- **Printed statement**:
  $$f^{(n)}(n z) = \frac{1}{n} F_n(f(z)) - \frac{1}{n} \sum_{\substack{a d = n \\ 0 \le b < d \\ a < n}} f^{(a)}\!\left(\frac{a z + b}{d}\right).$$
- **Note**: Because $\widehat{T}_n(f)(z) = \frac{1}{n} \sum_{a d = n, 0 \le b < d} f^{(a)}((a z + b) / d) = \frac{1}{n} F_n(f(z))$, isolating the $a = n$ term $f^{(n)}(n z)$ multiplies both sides by $n$, eliminating the factor $\frac{1}{n}$ on the right-hand side. Retaining $\frac{1}{n}$ yields $\frac{1}{n} f^{(n)}(n z)$ instead of $f^{(n)}(n z)$.
- **Counterexample**: `Papers.arxiv_2106_01162.twistedHecke_inductive_printed_counterexample` (`Papers/arxiv_2106_01162/MahlerRecurrence.lean`) evaluates on $j_0 = j - 744$ ($f^{(a)} = j_0$) at $n = 2$ and $z = i/2 \in \mathbb{H}$, where $2z = i$ gives $j_0(2z) = 1728 - 744 = 984$, whereas the printed right-hand side evaluates to $492 \ne 984$.
- **Formalized statement**: `Papers.arxiv_2106_01162.twistedHecke_inductive_formula` (`Papers/arxiv_2106_01162/MahlerRecurrence.lean`).

### 7. Linear Term in Borcherds' Degree-$2$ $p = 2$ Functional Identity (§3.5, `kashiwa-lect.tex:1210-1211`)

- **Printed statement**:
  $$f\!\left(\tfrac{z}{2}\right) f^{(2)}(2z) + f\!\left(\tfrac{z+1}{2}\right) f^{(2)}(2z) + f\!\left(\tfrac{z}{2}\right) f\!\left(\tfrac{z+1}{2}\right) = 2 a_2 f - f + 2(a_4 - a_1).$$
- **Note**: For a general replicable function (where $f^{(2)} \ne f$), the linear term $-f$ must be replaced by $-f^{(2)}$, and the identity holds (assuming $f$ and $f^{(2)}$ are replicable) if and only if the replicate composition law $(a^{(2)})^{(2)} = a^{(4)}$ holds.
- **Counterexample**: `Papers.arxiv_2106_01162.borcherds_p2_e2_printed_counterexample` (`Papers/arxiv_2106_01162/MahlerRecurrence.lean`) evaluates on the completely replicable integral unit modular fiction $f(q) = q^{-1} - q$ (which satisfies $(a^{(2)})^{(2)} = a^{(4)}$ and $f^{(2)}(q) = q^{-1} + q$), where the $t^2$-coefficient of the left-hand side is $-1$ while the printed right-hand side has $t^2$-coefficient $+1$.
- **Amended statements**: `Papers.arxiv_2106_01162.borcherds_p2_e2` and `Papers.arxiv_2106_01162.borcherds_p2_e2_iff` (with $-f^{(2)}$), specializing to `Papers.arxiv_2106_01162.mahler_p2_e2_of_eq` when $a^{(2)} = a^{(4)} = a$.

### 8. Mahler–Borcherds $p = 2$ Recurrence Relations (§3.5, `kashiwa-lect.tex:1189-1203`)

All four printed recurrences contain missing terms, truncation bounds, or sign/superscript errors relative to the coefficients extracted from Borcherds' $p = 2$ identities:

1. **$a_{4k}$ (`kashiwa-lect.tex:1189`)**: The printed formula omits the leading $+ a_{2k+1}$ term.
   - **Counterexample**: `Papers.arxiv_2106_01162.mahler_printed_4k_counterexample` (and general discrepancy `mahler_printed_4k_ne`), on $j_0 = j - 744$ at $k = 1$ ($a_3 = 864299970 \ne 0$).
   - **Formalized statement**: `Papers.arxiv_2106_01162.mahler_borcherds_4k`.

2. **$a_{4k+1}$ (`kashiwa-lect.tex:1191-1195`)**: Prints `a_{4k+}` with a missing `+` between $a_{2k+3}$ and $\sum_{j=1}^k a_j a_{2k+2-j}$, and prints $+\frac{1}{2}(a_{2k}^2 - a_{2k}^{(2)})$ instead of $+\frac{1}{2}(a_{2k}^2 + a_{2k}^{(2)})$.
   - **Counterexample**: `Papers.arxiv_2106_01162.mahler_printed_4k_add_1_counterexample` (and general discrepancy `mahler_printed_4k_add_1_ne`), on $j_0 = j - 744$ at $k = 1$ ($a_2^{(2)} = a_2 = 21493760 \ne 0$).
   - **Formalized statement**: `Papers.arxiv_2106_01162.mahler_borcherds_4k_add_1`.

3. **$a_{4k+2}$ (`kashiwa-lect.tex:1197`)**: Truncates the sum upper bound at $k - 1$ instead of $k$, omitting the term $a_k a_{k+1}$.
   - **Counterexample**: `Papers.arxiv_2106_01162.mahler_printed_4k_add_2_counterexample` (and general discrepancy `mahler_printed_4k_add_2_ne`), on $j_0 = j - 744$ at $k = 1$ ($a_1 a_2 = 196884 \cdot 21493760 \ne 0$).
   - **Formalized statement**: `Papers.arxiv_2106_01162.mahler_borcherds_4k_add_2`.

4. **$a_{4k+3}$ (`kashiwa-lect.tex:1198-1202`)**: Omits `+` between $a_{2k+4}$ and $\sum_{j=1}^{k+1} a_j a_{2k+3-j}$, and prints $+\frac{1}{2}(a_{2k+1}^2 - a_{2k+1})$ instead of $-\frac{1}{2}(a_{2k+1}^2 - a_{2k+1}^{(2)})$ (inverted overall sign and missing superscript $(2)$).
   - **Counterexample**: `Papers.arxiv_2106_01162.mahler_printed_4k_add_3_counterexample` (and general discrepancy `mahler_printed_4k_add_3_ne`), on the completely replicable unit modular fiction $f(q) = q^{-1} - q$ at $k = 0$ (where the printed formula gives $1 \ne 0 = a_3$).
   - **Formalized statement**: `Papers.arxiv_2106_01162.mahler_borcherds_4k_add_3`.

## Source & Attribution

- **Title**: *Kashiwa Lectures on "New Approaches to the Monster"*
- **Author(s)**: John McKay, Yang-Hui He
- **Copyright**: Copyright © 2021 John McKay, Yang-Hui He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01162 (`arXiv:2106.01162v1`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algebraic and analytic theorems, recurrences, congruences, and numerical identities presented in John McKay (edited and annotated by Yang-Hui He), *Kashiwa Lectures on "New Approaches to the Monster"* (`arXiv:2106.01162v1`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms.

Specifically, the formalization proves:

- **Monster order and Ogg's 15 supersingular primes (§2, §2.1)**: Prime factorization of $|\mathbb{M}|$, generation of $\Gamma_0(p)^+$ by $\Gamma_0(p)$ and the Fricke involution $W_p$, and Ogg's characterization $\mathrm{genus}(\Gamma_0(p)^+) = 0 \iff p \mid |\mathbb{M}|$.
- **Balanced partitions, $S_{24}$, and Ramanujan's $\Delta$ (§2.2)**: Definition of balanced partitions, the $(1, 2, 7, 14)$ example in $S_{24}$, the partition count $p(24) = 1575$, weak multiplicativity and the prime-square relation $a_p^2 - a_{p^2} = p^{11}$ for Ramanujan's $\tau$, and the formal Euler factor identity.
- **Faber polynomials, Grunsky coefficients, and symmetric functions (§2.5–2.6, §3.1, §3.3)**: Uniqueness and low-degree formulas for Faber polynomials, the Hessenberg determinant identity $F_n(z) = \det(z I - A_n)$, isobaricity, symmetry and Norton's recursion for Grunsky coefficients, the bivariate exponential generating series, the $\gcd(r, s)$ denominator bound, complete homogeneous and elementary symmetric function generating series, and Newton–Girard matrix determinants.
- **Weight-zero Hecke operators and complete replicability of $j_0 = j - 744$ (§3, §3.4)**: Index-$2$ sublattice correspondence and explicit $T_2$ action, the analytic identity $T_n(j_0) = \frac{1}{n} F_n(j_0)$, Grunsky/divisor-sum $q$-expansion coefficients, complete replicability and uniqueness of $j_0$, the Leech lattice Weyl vector identity $\sum_{k=1}^{24} k^2 = 70^2$, the exact coefficients $c_2, c_3, c_4$ of $j$, and $\sum_{k=1}^{24} c_k^2 \equiv 42 \pmod{70}$.
- **Replicable functions, Norton's Basis Theorem, Elastica symmetry, and Norton's Conjecture (§3.1, §3.2, §3.4)**: Equivalence between formal twisted Hecke replication and Norton's $(\gcd, \mathrm{lcm})$ condition, Möbius inversion for replicate coefficients, all four cases of Cummins's reduction lemma and exactness of $B = \{1, 2, 3, 4, 5, 7, 8, 9, 11, 17, 19, 23\}$, Norton's Basis Theorem over arbitrary commutative $\mathbb{Q}$-algebras (plus $c_6 = c_4 + c_1 c_2$), Matsutani's Elastica reflection symmetry of $B$, and the statement of Norton's Conjecture (both unrestricted and finite-order forms) together with verification on unit modular fictions $q^{-1} + c q$ ($c \in \{0, -1, 1\}$), separation via $q^{-1} + 2 q$, and verification that $j_0$ is a genus-zero principal modulus.
- **Mahler's recurrences, Koike's congruence, and Borcherds' $p = 2$ identities (§3.5)**: Inductive twisted Hecke formula and $(1/n)$-periodicity, prime $U_p$/$V_p$ decompositions, Koike's congruence $f \equiv f^{(p)} \pmod{p}$ and integrality of prime replicates, Borcherds' $p = 2$ identities, all four repaired Mahler–Borcherds recurrences ($a_{4k}, a_{4k+1}, a_{4k+2}, a_{4k+3}$), and finite-order replication roots.

Historical narrative, biographical remarks, open-ended questions, and unproved survey allusions (e.g., to Erdenberger's Jacobi cusp forms, conjugacy class counts of sporadic groups, and the open Norton Conjecture itself, which is formalized as a `Prop` predicate rather than assumed as an axiom) are outside the proved theorem scope. Discrepancies in printed formulas of `arXiv:2106.01162v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2106_01162`)

- `Papers/arxiv_2106_01162.lean` — Top-level export module.
- `Papers/arxiv_2106_01162/Defs.lean` — Monster order, balanced partitions, Hessenberg and Newton–Girard matrices, Norton's basis, normalized $j$-Faber polynomials, and analytic/formal Hecke, Atkin $U_p$, and Adams $V_p$ operators.
- `Papers/arxiv_2106_01162/FaberGrunsky.lean` — Faber polynomial uniqueness, Hessenberg determinant, isobaricity, Norton's Grunsky recursion, bivariate generating series, $\gcd(r, s)$ denominator bound, symmetric-function generating series, Newton–Girard determinants, and source discrepancy counterexamples.
- `Papers/arxiv_2106_01162/HeckeModular.lean` — Monster prime factorization, Ogg's theorem, balanced partitions and $p(24) = 1575$, Ramanujan $\tau$ Euler factor, index-$2$ sublattices, $T_n(j_0) = \frac{1}{n} F_n(j_0)$, complete replicability and uniqueness of $j_0$, and the mod-$70$ identity $\sum_{k=1}^{24} c_k^2 \equiv 42 \pmod{70}$.
- `Papers/arxiv_2106_01162/NortonBasis.lean` — Twisted Hecke replication equivalence, Cummins's reduction lemma and exactness of Norton's basis, Norton's Basis Theorem, Elastica symmetry, and Norton's Conjecture witnesses and separation.
- `Papers/arxiv_2106_01162/MahlerRecurrence.lean` — Inductive replication, $(1/n)$-periodicity, prime $U_p$/$V_p$ decomposition, Koike's congruence, Borcherds' $p = 2$ identities, all four repaired Mahler–Borcherds recurrences with counterexamples, and replication roots.

### Reusable Library Additions

- `PaperLib/NumberTheory/ModularForms/ReplicableFunction.lean` (`namespace ModularForm`) — Paper-independent theory of Norton–Grunsky coefficients, Conway–Norton replicability, Möbius inversion for replicate sequences, modular fictions, normalized $j_0 = j - 744$, genus-zero principal moduli, and the canonical open-conjecture predicates `ModularForm.NortonReplicabilityConjecture` and `ModularForm.NortonFiniteOrderConjecture`.

## Verification

All modules compile with zero `sorry`s and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.NumberTheory.ModularForms.ReplicableFunction
lake exe runLinter --no-build PaperLib.NumberTheory.ModularForms.ReplicableFunction
lake exe axioms --module Papers.arxiv_2106_01162
lake exe axioms --module PaperLib.NumberTheory.ModularForms.ReplicableFunction
```
