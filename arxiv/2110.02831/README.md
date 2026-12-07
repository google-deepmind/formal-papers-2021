# Lattice Paths with a First Return Decomposition Constrained by the Maximal Height of a Pattern

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean-Luc Baril and Sergey Kirgizov, *"Lattice paths with a first return decomposition constrained by the maximal height of a pattern"* (`arXiv:2110.02831v2`), built on canonical `Mathlib` and `PaperLib` formal power series, lattice-path, and Motzkin generating-series foundations.

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing Jean-Luc Baril and Sergey Kirgizov, *"Lattice paths with a first return decomposition constrained by the maximal height of a pattern"* (`arXiv:2110.02831v2`), along with the amended Lean statements and genuine-carrier counterexamples proved in `Papers/arxiv_2110_02831/`.

---

### 1. Theorem `` (`π = DUU`) Missing Suffix Tail (`main.tex` lines 423–443)

- **Compiled statement**: Theorem `` claims that for Dyck paths with pattern $\pi = DUU$ ($r_\pi = 2$),
  $$A_2(x) = \frac{x^3(1 - x)}{(2x - 1)^2},$$
  from the decomposition $P = U \alpha D U \beta D$ ($\alpha \in \mathcal{A}_0$, $\beta \in \mathcal{A}_0 \setminus \{\epsilon\}$) and functional equation $A_2(x) = x^2 A_0(x)(A_0(x) - 1)$.
- **Note**: In the first-return decomposition $P = U \alpha D \gamma$ of a Dyck path $P \in \mathcal{D}^{h_{DUU}, \ge}$ with $h_{DUU}(P) = 2$, $\alpha$ avoids $DUU$, $\gamma$ avoids $DUU$ with $h_{DUU}(\gamma) \le 2$ (hence $\gamma \in \mathcal{A}_0$), and $\gamma$ contains an occurrence of $UU$ (`dyck_duu_height_two_iff`). By `dyck_not_infix_duu_iff`, such $\gamma$ decompose as $\gamma = U \beta D (UD)^k$ with $\beta \in \mathcal{A}_0 \setminus \{\epsilon\}$ and $k \ge 0$, so the proof's factorization $P = U \alpha D U \beta D$ omits arbitrary $(UD)^k$ suffix tails ($k \ge 0$). Equivalently, subtracting the $UU$-avoiding paths $\{(UD)^k : k \ge 0\}$ (generating function $\frac{1}{1 - x}$) from $\mathcal{A}_0$ gives the exact functional equation (`dyckConstrainedFiberSeries_duu_two_functional_eq`)
  $$A_2(x) = x A_0(x)\left(A_0(x) - \frac{1}{1 - x}\right) = \frac{x^3}{(2x - 1)^2}$$
  (since $A_0(x) = \frac{x - 1}{2x - 1}$).
  At semilength `4`, the true coefficient `[X^4] A_2(X)` is `4` rather than the claimed `3`, matching the Table 1 `DUU` count `a_4 = 13` (vs `12` under the claimed `A_2`).
- **Counterexamples (`ExplicitExamples.lean`)**:
  - `duu_suffix_counterexample`: exhibits $P = UD \cdot UUDD \cdot UD$ of semilength `4`, proving $P \in \mathcal{D}^{h_{DUU}, \ge}$ and $h_{DUU}(P) = 2$ while giving a counterexample to the existence of any $\alpha, \beta \in \mathcal{A}_0$ with $P = U \alpha D U \beta D$.
  - `dyckConstrainedFiberSeries_duu_two_ne_paper_claim`: proves $(2X - 1)^2 A_2(X) \neq X^3(1 - X)$ over `ℤ` and compares `[X^4] A_2(X) = 4` against `[X^4] (X^3(1 - X) / (2X - 1)^2) = 3`.
- **Amended theorems (`ExplicitExamples.lean`, `TablesVerification.lean`)**:
  - `dyck_duu_height_two_iff`, `dyckConstrainedFiberSeries_duu_two` ($A_2(X) = X^3 \cdot \mathrm{inverse}((2X - 1)^2)$), `duu_dyckConstrainedFiberSeries_repaired_package`, and `table1_dyck_duu_values`.

---

### 2. Boundary Failure of the $k = r_\pi + 1$ Recurrence at $r_\pi = 0, k = 1$ (`main.tex` lines 382–386, 461–465, 562–567, 598–602)

- **Compiled statement**: Sections 3.1 and 3.2 apply System `` starting at $k \ge r_\pi + 1$ for every pattern $\pi$, setting $r = r_\pi$, $u = A_{r_\pi}(x)$, and $v = \sum_{i=0}^r A_i(x) - u$ (the text writes $v = A_0(x)$ for Dyck, Motzkin, and skew Dyck paths, and $v = 0$ when $r_\pi = 0$ for skew Motzkin paths).
- **Note**: For patterns of amplitude $r_\pi = 0$ (namely $\pi = F^m$ with $m \ge 1$), the recurrence at $k = r_\pi + 1 = 1$ fails across all four path families:
  - In Dyck and skew Dyck paths (which have no `F` steps), every path avoids `F^m`, so $A_1(x) = 0$, whereas the `k = 1` right-hand side $x A_0(x) (q + A_0(x) + A_1(x))$ has nonzero $x^1$-coefficient (`1` for Dyck, `2` for skew Dyck).
  - In Motzkin and skew Motzkin paths, $P = F\gamma$ with $h_\pi(P) = 1$ is impossible when $r_\pi = 0$ because Condition ($R$) forces $h_\pi(\gamma) \le h_\pi(F) = 0$; hence $h_\pi(P) = 1$ can only arise from a leading arch $U \alpha D \beta$ (or $U \alpha L F \gamma$) whose first arch already realizes height `1` — i.e., $U \alpha D$ contains a ground occurrence of $\pi$, replacing the first factor $A_0(x)$ by the ground-occurrence subseries `motzkinGroundOccSeries` / `skewMotzkinGroundOccSeries` (`coeff 2` for $\pi = F$ at $k = 1$ is `0`, vs `1` for Motzkin and `2` for skew Motzkin on the right-hand side of Eq. ``).
- **Counterexamples (`ConstrainedDyckRecurrences.lean`, `ConstrainedPaths.lean`, `ClosedForms.lean`)**:
  - `not_isAnchoredMobiusRecurrence_zero_dyck_flat`
  - `not_isAnchoredMobiusRecurrence_zero_motzkin_flat`
  - `not_isAnchoredMobiusRecurrence_zero_skewDyck_flat`
  - `not_isAnchoredMobiusRecurrence_zero_skewMotzkin_flat`
- **Amended statements**:
  - Anchoring at $r = \max(r_\pi, 1)$ (so $k \ge 2$ when $r_\pi = 0$) holds unconditionally for all nonempty patterns across all four classes: `isAnchoredMobiusRecurrence_dyckConstrainedFiberSeries`, `isAnchoredMobiusRecurrence_motzkinConstrainedFiberSeries`, `isAnchoredMobiusRecurrence_skewDyckConstrainedFiberSeries`, and `isAnchoredMobiusRecurrence_skewMotzkinConstrainedFiberSeries`.
  - Exact `k = 1` identities when $r_\pi = 0$ for Motzkin and skew Motzkin paths are proved in `motzkinConstrainedFiberSeries_one_eq_of_amplitude_zero` and `skewMotzkinConstrainedFiberSeries_one_eq_of_amplitude_zero`.

---

### 3. Unshifted $r_\pi = 0$ Closed Forms Across All Four Families (`main.tex` lines 385–395, 464–467, 565–578, 598–605)

- **Compiled statement**: In Section 3.1 (Dyck Eq. `` and Motzkin Eq. (6) at $p = x^2$) and Section 3.2 (Skew Dyck Eq. `` and Skew Motzkin), the text sets $r = r_\pi$, $u = A_{r_\pi}(x)$, and $v = \sum_{i=0}^r A_i(x) - u = A_0(x)$ (writing $v = 0$ when $r_\pi = 0$ for skew Motzkin) without excluding $r_\pi = 0$.
- **Note**: Because the $r = 0, k = 1$ recurrence fails (§2 above), substituting $r = 0$ and $u = A_0(x)$ into Equations ``, ``, or the Skew Motzkin Möbius quadratic fails at $\pi = F$ ($r_F = 0$, which explicitly appears as a pattern in Tables 2 and 4) for both $v = 0$ and literal $v = A_0(x)$:
  - **Dyck (``)**: for $(u = A_0, v = 0)$, the quadratic residual has linear coefficient `1 ≠ 0` and the radical closed form fails over `ℚ`; for literal $(u = A_0, v = A_0)$, the quadratic residual has constant coefficient `1 ≠ 0` and the radical closed form fails over `ℚ`.
  - **Motzkin (`p = x^2` Eq. (6), Table 2 pattern $\pi = F$)**: for $(u = A_0, v = 0)$, the quadratic residual has quadratic coefficient `1 ≠ 0` and the radical fails over `ℚ`; for literal $(u = A_0, v = A_0)$, the quadratic residual has constant coefficient `1 ≠ 0` and the radical fails over `ℚ`.
  - **Skew Dyck (``)**: for $(u = A_0, v = 0)$, the true series has `[X^1] A(X) = 1` whereas the quadratic residual has linear coefficient `2 ≠ 0` and the radical closed form fails over `ℚ`; for literal $(u = A_0, v = A_0)$, the quadratic residual has constant coefficient `1 ≠ 0` and the radical fails over `ℚ`. (By contrast, for every nonempty `flat`-free skew-Dyck pattern, $r_\pi \ge 1$ automatically and Eq. `` holds verbatim.)
  - **Skew Motzkin (`p = x^2, q = x A_0 + 1`, Table 4 pattern $\pi = F$)**: for $(r = 0, u = A_0, v = 0)$, the quadratic residual has quadratic coefficient `2 ≠ 0` and the radical closed form fails over `ℚ`, as does substituting $p = x^2$ into Eq. ``.
- **Counterexamples (`ClosedForms.lean`, `ClosedFormErrata.lean`)**:
  - Dyck (`ClosedFormErrata.lean`): `dyck_flat_quadratic_zero_ne_zero`, `dyck_flat_ne_eq6_zero`, `dyck_flat_quadratic_literal_ne_zero`, `dyck_flat_ne_eq6_literal`.
  - Motzkin (`ClosedFormErrata.lean`): `motzkin_flat_quadratic_zero_ne_zero`, `motzkin_flat_ne_eq6_zero`, `motzkin_flat_quadratic_literal_ne_zero`, `motzkin_flat_ne_eq6_literal`.
  - Skew Dyck (`ClosedForms.lean` & `ClosedFormErrata.lean`): `skewDyck_flat_quadratic_zero_ne_zero`, `skewDyck_flat_ne_eq7_zero`, `skewDyck_flat_quadratic_literal_ne_zero`, `skewDyck_flat_ne_eq7_literal`.
  - Skew Motzkin (`ClosedFormErrata.lean`): `skewMotzkin_flat_quadratic_zero_ne_zero`, `skewMotzkin_flat_ne_radical_zero`, `skewMotzkin_flat_ne_eq7_at_X_sq_zero`.
- **Amended theorems (`ClosedForms.lean`)**:
  - `dyckConstrainedSeries_quadratic`, `two_mul_X_sq_mul_dyckConstrainedSeries_eq`
  - `motzkinConstrainedSeries_quadratic`, `two_mul_X_pow_four_mul_motzkinConstrainedSeries_eq`
  - `two_mul_X_sq_mul_skewDyckConstrainedSeries_eq_of_flat_free`, `two_mul_X_sq_mul_skewDyckConstrainedSeries_eq`
  - `skewMotzkinConstrainedSeries_quadratic`, `two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq`
  All hold unconditionally using anchor $r = \max(r_\pi, 1)$ (and verbatim for $r = r_\pi$ whenever $1 \le r_\pi$).

---

### 4. Skew Motzkin Closed-Form Substitution in Equation `` (`main.tex` lines 598–605)

- **Compiled statement**: Lines 599–602 correctly state that the skew Motzkin fiber recurrence satisfies System `` with $p(x) = x^2$ and $q(x) = x A_0(x) + 1$. Lines 602–605 then state that the generating function $A(x)$ is obtained by applying Eq. `` (the skew Dyck closed form) at the variable $x^2$ (keeping $u$ and $v$ evaluated at $x$).
- **Note**: Equation `` was derived under $q = 1$, not $q(x) = x A_0(x) + 1$. Substituting $p(x) = x^2$ into Eq. `` omits the $x A_0(x)$ contribution to $q(x)$ and disagrees with the true skew Motzkin generating series starting at length `5` for $\pi = U$ (`19` vs the true count `20` reported in Table 4).
- **Counterexamples (`ClosedForms.lean`)**:
  - `skewMotzkin_up_quadratic_at_X_sq_ne_zero` (degree-`5` residual `-1 ≠ 0` over `ℤ`)
  - `skewMotzkin_up_ne_eq7_at_X_sq` (radical formula Eq. `` at $x^2$ fails over `ℚ` for $\pi = U$)
- **Amended theorems (`ClosedForms.lean`)**:
  - `skewMotzkinConstrainedSeries_quadratic` and `two_mul_X_pow_four_mul_skewMotzkinConstrainedSeries_eq` (proved from Theorem `` with $p = X^2$ and $q = X A_0(X) + 1$, recovering all Table 4 counts).

---

### 5. Proof of Theorem `` (`ReversedComplementSymmetry`, `main.tex` lines 524–538)

- **Compiled statement**: Theorem `` itself ($_\pi A(x) = {}_{C(\pi)} A(x)$) is true unconditionally for both Motzkin and Dyck paths, and is proved in full in `ReversedComplementSymmetry.lean` via a prime-block first-return decomposition solving for $B_{r_\pi}(X)$ and invoking uniqueness of `IsAnchoredMobiusRecurrence`.
- **Discrepancy in proof construction**: In Cases `(i)` ($P = F\alpha$ with $h_\pi(F) = 0 = h_\pi(\alpha)$) and the first subcase of `(ii)` ($P = U\alpha D\beta$ with $h_\pi(U\alpha D) = 0 = h_\pi(\beta)$) of the paper's proof, the text defines $\phi(P) = C(P)$ directly and states that $C(P) \in \mathcal{A}^{h_{C(\pi)}, \ge}$. Taking the full reversed complement $C(P)$ moves the straddling ground-level occurrence of $C(\pi)$ into the final suffix of $C(P)$'s first-return decomposition, which can violate Condition ($R$) for $C(\pi)$ on that suffix.
- **Counterexamples (`ReversedComplementSymmetry.lean`)**:
  - Case `(i)` (Motzkin, $\pi = FU$, $P = FUDF$): `case_i_reverseComplement_not_constrained` shows $C(FUDF) = FUDF \notin \mathcal{M}^{h_{DF}, \ge}$.
  - Case `(ii)` (Motzkin, $\pi = DU$, $P = UDUDF$): `case_ii_motzkin_reverseComplement_not_constrained` shows $C(UDUDF) = FUDUD \notin \mathcal{M}^{h_{DU}, \ge}$.
  - Case `(ii)` (Dyck, $\pi = UDU$, $P = UDUUDDUD$): `case_ii_dyck_reverseComplement_not_constrained` shows $C(UDUUDDUD) = UDUUDDUD \notin \mathcal{D}^{h_{DUD}, \ge}$.

---

### Minor Presentation and Table Notes

- **Section 3 preamble (`main.tex` line 349)**: The prose writes *"sets $\mathcal{A}_k$ of Dyck paths $P \in \mathcal{A}^{h_\pi, \ge}$"* while introducing notation for all four path families; formalized cleanly for each of the four classes in `ConstrainedDefs.lean`.
- **Table 1, Row 1 (`main.tex` line 452)**: The header specifies $a_n, 1 \le n \le 9$; rows 2–5 list 9 terms ($1 \le n \le 9$), whereas row 1 lists 8 terms (`[1, 2, 4, 9, 21, 51, 127, 323]`, omitting $a_9 = 835$). Verified in `table1_dyck_all_rows`.
- **Table 4 (`main.tex` lines 609–615)**: The header reads $a_n, 1 \le n \le 9$, whereas all four data rows display 11 terms ($1 \le n \le 11$). All 11 terms of all four rows are verified in `table4_skewMotzkin_all_rows`.

## Source & Attribution

- **Title**: *Lattice paths with a first return decomposition constrained by the maximal height of a pattern*
- **Author(s)**: Jean-Luc Baril, Sergey Kirgizov
- **Copyright**: Copyright © 2021 Jean-Luc Baril, Sergey Kirgizov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02831 (`arXiv:2110.02831`, formalized from `arXiv:2110.02831v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, recurrence, theorem, corollary, explicit pattern example, Section 4 enumerative observation, and table entry in `arXiv:2110.02831v2` is formalized inside `namespace Papers.arxiv_2110_02831` with zero `sorry`s and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms or external `megatheorem` axioms are used.

- **Boundary & statement repairs**: Five verified mathematical discrepancies (four boundary, closed-form, and suffix discrepancies in Sections 3.1–3.2 — covering every $r_\pi = 0$ recurrence/closed-form failure across all four path classes — and one direct-map gap in Cases `(i)` and `(ii)` of the proof of Theorem ``) are formally refuted on genuine carriers and proved in repaired/unconditional form; see `## Formalization Notes` for full details.
- **Section 4 open research directions**: The open future-work suggestions posed in Section 4 (bijections with peak-less Motzkin paths `A004148`, bijections for Fibonacci minus one `A000071`, modular congruences, and other combinatorial classes) are open research questions rather than proved claims of the source paper and are not formalized. Both concrete enumerative results stated in Section 4 (`A000071` for $h_{UU} = 2$ and the `A004148` functional equation for `UU`-constrained Dyck paths avoiding `UDU`) are proved in `Section4Remarks.lean`.

## Module Map

### Supporting `PaperLib` Foundations

- `PaperLib.Combinatorics.Enumerative.Motzkin` — Motzkin numbers `Nat.motzkin` (`A001006`), `PowerSeries.motzkinSeries`, and the quadratic identity `X^2 * M^2 + (X - 1) * M + 1 = 0`.
- `PaperLib.Combinatorics.LatticePath.SkewMotzkin.Basic` — Lattice step alphabet `{U, D, F, L}` (`SkewMotzkinStep`), `SkewMotzkinPath` (nonnegative paths ending on the x-axis with no `L`-after-`U` overlaps), sub-predicates (`IsDyck`, `IsMotzkin`, `IsSkewDyck`), canonical equivalences with `DyckWord` and `MotzkinPath`, ordinate scans, and `pathHeight`.
- `PaperLib.Combinatorics.LatticePath.SkewMotzkin.FirstReturn` — Unambiguous five-way first-return equivalence `firstReturnEquiv` (`0`, `F γ`, `U α D β`, `U α L`, `U α L F γ` with `α ≠ 0`) and structural induction principle `firstReturnInduction`.
- `PaperLib.Combinatorics.LatticePath.SkewMotzkin.PatternHeight` — Pattern amplitude `patternAmplitude`, occurrence height `occHeight`, maximal pattern height `patternHeight`, `pathHeight = patternHeight [.up]`, and reversed-complement symmetry on patterns and Motzkin paths.

### Paper Modules (`Papers/arxiv_2110_02831/`)

- [Papers/arxiv_2110_02831.lean](Papers/arxiv_2110_02831/) — Umbrella re-exporting all 12 paper modules.
- [MobiusRecurrence.lean](Papers/arxiv_2110_02831/MobiusRecurrence.lean) — Sections 1–2: partial sums `partialSeriesSum`, combinatorial class and statistic fiber generating series, product-topology convergence (`hasSum_statFiberSeries`), the anchored nonlinear recurrence `IsAnchoredMobiusRecurrence`, Möbius linearization (`mobiusA`–`mobiusD`, `mobius_recurrence_cleared`), quadratic limit equation (`mobius_quadratic_eq_zero`), formal square-root closed form (`two_mul_mobiusD_mul_classSeries_eq_sub_posSqrt`), and Eq. (2) height-constrained Dyck / Motzkin specialization (`eq_motzkinSeries_of_heightConstrainedDyck`).
- [ConstrainedDefs.lean](Papers/arxiv_2110_02831/ConstrainedDefs.lean) — Sections 1 & 3: Condition ($R$) (`IsPatternHeightConstrained`), `IsPathHeightConstrained` and `DyckWord` equivalence (`dyckConstrainedUpEquiv`), the four constrained path classes (`DyckConstrainedPath`, `MotzkinConstrainedPath`, `SkewDyckConstrainedPath`, `SkewMotzkinConstrainedPath`), `A_0` / `A_{r_π}` structural characterizations, intermediate fiber vanishing (`1 ≤ k < r_π`), and generating series.
- [ConstrainedDyckRecurrences.lean](Papers/arxiv_2110_02831/ConstrainedDyckRecurrences.lean) — Section 3.1–3.2: anchored Möbius recurrences for Dyck and skew Dyck constrained fiber series, `U`-height recovery of `motzkinSeries`, and the `r_π = 0, k = 1` Dyck counterexample at `π = F`.
- [ConstrainedPaths.lean](Papers/arxiv_2110_02831/ConstrainedPaths.lean) — Section 3.1–3.2: anchored Möbius recurrences for Motzkin and skew Motzkin constrained fiber series, ground-occurrence `k = 1` identities when `r_π = 0`, and `r_π = 0, k = 1` counterexamples at `π = F`.
- [ClosedForms.lean](Papers/arxiv_2110_02831/ClosedForms.lean) — Section 3.1–3.2: explicit discriminants `dyckClosedDiscriminant` and `skewDyckClosedDiscriminant`, quadratic and `posSqrt` closed forms (Equations (6) and (7) and their Motzkin / skew Motzkin counterparts), `r_π = 0` skew Dyck counterexamples (`skewDyck_flat_ne_eq7_zero`), and skew Motzkin counterexamples (`skewMotzkin_up_ne_eq7_at_X_sq`).
- [ClosedFormErrata.lean](Papers/arxiv_2110_02831/ClosedFormErrata.lean) — Section 3.1–3.2: complete suite of `r_π = 0` (`π = F`) closed-form counterexamples across Dyck Eq. ``, Motzkin Eq. (6) at `x^2` (Table 2 pattern `π = F`), literal `v = A_0` skew Dyck Eq. ``, and skew Motzkin `(r = 0, p = X^2, q = X A_0 + 1, v = 0)` (Table 4 pattern `π = F`).
- [ReversedComplementSymmetry.lean](Papers/arxiv_2110_02831/ReversedComplementSymmetry.lean) — Section 3.1: prime-block proof of Theorem `` (`motzkinConstrainedSeries_reverseComplementWord`, `dyckConstrainedSeries_reverseComplementWord`) for all patterns, named specializations (`DUU`/`DDU`, `UF`/`FD`, `UFDD`/`UUFD`), and counterexamples to Cases `(i)` and `(ii)` of the paper's direct map $\phi(P) = \mathcal{C}(P)$.
- [ExplicitExamples.lean](Papers/arxiv_2110_02831/ExplicitExamples.lean) — Section 3.1: explicit fiber generating series for `π = UUD` (``), `π = UU` Motzkin equivalence, and repaired `π = DUU` (``) enumeration ($A_2(X) = X^3 / (2X - 1)^2$) with path- and series-level counterexamples (`duu_suffix_counterexample`, `dyckConstrainedFiberSeries_duu_two_ne_paper_claim`).
- [Section4Remarks.lean](Papers/arxiv_2110_02831/Section4Remarks.lean) — Section 4: `A000071` formula $F_{n+1} - 1$ for $h_{UU}(P) = 2$ and `A004148` generalized Catalan quadratic / functional equation and initial coefficients for `UU`-constrained Dyck paths avoiding `UDU`.
- [DPState.lean](Papers/arxiv_2110_02831/DPState.lean) — Exact finite-state state machine (`PathFamily`, `DPState`, `stateOfPath`) tracking first-return condition ($R$) and pattern-height status across path families.
- [ConstrainedTableDP.lean](Papers/arxiv_2110_02831/ConstrainedTableDP.lean) — Correctness proofs linking the dynamic program (`dpTableCounts`) and algebraic clearing identities (`mobius_table_values_of_clear_poly`) directly to the generating-series coefficients.
- [TablesVerification.lean](Papers/arxiv_2110_02831/TablesVerification.lean) — Path-height equivalence `h = h_U` across all four classes and `DyckWord`, plus complete row-by-row verification (`table1_dyck_all_rows`, `table2_motzkin_all_rows`, `table3_skewDyck_all_rows`, `table4_skewMotzkin_all_rows`) of every entry in Tables 1–4.
