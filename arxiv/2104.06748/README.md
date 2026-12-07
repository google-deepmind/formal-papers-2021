# Best Proximity Points in Ultrametric Spaces (`arXiv:2104.06748v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of **Karim Chaira** and **Samih Lazaiz**,
*Best proximity points in ultrametric spaces* (`arXiv:2104.06748v1`, 2021). Every definition,
lemma, proposition, theorem, corollary, remark, and concrete example in the paper is formalized in
`namespace Papers.arxiv_2104_06748` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

Local statement discrepancies in two concrete examples (together with generalizations of Corollaries
2.8 and 2.12 and standard Lean nonemptiness/totalization preconditions) are documented with formal
counterexamples and repairs in `## Formalization Notes` (none weakens any main theorem, proposition,
lemma, or corollary):
- In Example 2.5 (`main.tex`, lines 359 and 373), two intermediate sub-claims omit
  small boundary conditions ($k(x, y) \ge 2$ for the $Tx = Ty$ zero-entry case and $n > 1$ for
  $d(\overline{n}, T\overline{n}) = 1/3$), formalized with counterexamples
  `Papers.arxiv_2104_06748.example2_2Map_ne_of_firstDiff_eq_one_and_zero_at_zero` and
  `Papers.arxiv_2104_06748.dist_constNatSeq_example2_2Map_zero_one`.
- In Example 2.7 (`main.tex`, lines 406–415), permitting $0$ as a sequence entry allows
  $z_0 = (1, 2, 0, 0, \ldots) \in B(b^*, d(b^*, Tb^*))$ to be a fixed point of $T$
  (`Papers.arxiv_2104_06748.not_isMinimalInvariantBall_example2_4_nat` and
  `Papers.arxiv_2104_06748.example2_4_nat_setup_and_not_isMinimalInvariantBall`), while
  restricting to positive integers ($\mathbb{N}_+$) makes $B(b^*, d(b^*, Tb^*))$ a minimal
  $T$-invariant ball (`Papers.arxiv_2104_06748.example2_4_pnat_shift_summary` and
  `Papers.arxiv_2104_06748.example2_4_pnat_summary`).
- In Corollary 2.12 (`main.tex`, lines 453–455), the source hypothesis $b^* \in M \setminus A$ is
  contradictory with $Tb^* = b^*$, $T(A) \subseteq A$, and strict contractivity on $A \cup \{b^*\}$
  (`Papers.arxiv_2104_06748.mem_of_isFixedPt_of_isStrictlyContractiveOn`), and is omitted (as in
  Corollary 2.8) to give a strictly stronger, non-vacuous statement.

## Formalization Notes

The notes below record local boundary and statement discrepancies in Examples 2.5 and 2.7,
generalizations of Corollaries 2.8 and 2.12, and standard Lean nonemptiness/totalization
preconditions in Karim Chaira and Samih Lazaiz, *Best proximity points in ultrametric spaces*
(`arXiv:2104.06748v1`, `main.tex`), together with their formal witnesses and amended statements in
`Papers/arxiv_2104_06748/` (all proved under standard Lean axioms). None of these notes weakens any
of the main theorems, propositions, lemmas, or corollaries in the paper.

---

### 1. Example 2.5 (`main.tex`, lines 359 and 373, `arXiv:2104.06748v1`): Boundary Cases in Two Sub-Claims

#### Source statements (`main.tex`, lines 359 and 373)

In Example 2.5, $M$ is the space of 0-indexed sequences of natural numbers with
$d(x, y) = 1 / (1 + k(x, y))$ for $x \ne y$ (where $k(x, y) = \inf\{n \in \mathbb{N} : x_n \ne y_n\}$),
and $T : M \to M$ is defined by $(Tx)(0) = x_0$, $(Tx)(1) = x_1$, and
$(Tx)(n) = \prod_{i=0}^n x_i$ for $n \ge 2$. Two intermediate sub-claims omit small boundary
conditions:

1. **First case of the nonexpansiveness check (`main.tex`, line 359)**:
   > "If there exists $n$ such that $n < k(x, y)$ and $x_n = 0$. We have $y_n = 0$, hence,
   > $Tx = Ty$ which implies that $d(Tx, Ty) = 0$."

   Since $(Tx)(1) = x_1$ and $(Ty)(1) = y_1$ are not multiplied by $x_0$, the implication
   $Tx = Ty$ requires $k(x, y) \ge 2$ (so that $x_1 = y_1$ as well). When $k(x, y) = 1$ with
   $x = (0, 1, 0, \ldots)$ and $y = (0, 2, 0, \ldots)$, one has $n = 0 < 1 = k(x, y)$ and
   $x_0 = y_0 = 0$, yet $(Tx)(1) = 1 \ne 2 = (Ty)(1)$, giving $Tx \ne Ty$ and
   $d(Tx, Ty) = 1/2 = d(x, y)$ (nonexpansiveness $d(Tx, Ty) \le d(x, y)$ still holds
   unconditionally).

2. **Displacement of constant sequences (`main.tex`, line 373)**:
   > "Denote by $\overline{n}$ the constant sequence $\overline{n} := (n, n, \ldots) \in M$ and
   > set $X_n = B(\overline{n}, \frac{1}{2})$. It is clear that $T(X_n) \subset X_n$ and
   > $d(\overline{n}, T\overline{n}) = \frac{1}{3}$."

   For $n > 1$, $(T\overline{n})(2) = n^3 \ne n = \overline{n}(2)$ gives
   $d(\overline{n}, T\overline{n}) = 1/3$. For $n \in \{0, 1\}$, however, $\overline{0}$ and
   $\overline{1}$ are fixed points of $T$ (as noted on `main.tex`, line 385), so
   $d(\overline{0}, T\overline{0}) = d(\overline{1}, T\overline{1}) = 0 \ne 1/3$.

#### Formalization in `Papers/arxiv_2104_06748/SequenceExamples.lean`

- **Counterexamples**:
  - `Papers.arxiv_2104_06748.example2_2Map_ne_of_firstDiff_eq_one_and_zero_at_zero`
  - `Papers.arxiv_2104_06748.dist_constNatSeq_example2_2Map_zero_one`
- **Amended sub-claims and unaffected main conclusions**:
  - `Papers.arxiv_2104_06748.example2_2Map_eq_of_exists_zero_lt_firstDiff` ($k(x, y) \ge 2$)
  - `Papers.arxiv_2104_06748.dist_constNatSeq_example2_2Map` ($n > 1$)
  - `Papers.arxiv_2104_06748.isNonexpansive_example2_2Map`,
    `Papers.arxiv_2104_06748.exists_fixedPt_mem_closedBall_example2_2Map`, and
    `Papers.arxiv_2104_06748.example2_2_summary`

---

### 2. Example 2.7 (`main.tex`, lines 406–415, `arXiv:2104.06748v1`): Nonnegative vs. Positive Integer Sequences

#### Source statement (`main.tex`, lines 406–415)

In Example 2.7 (`main.tex`, lines 406–415), the space $M$ is taken to be the set of all infinite
sequences of nonnegative integers endowed with the reciprocal first-difference ultrametric
$d(x, y) = 1 / (1 + k(x, y))$ (with 1-based sequence indexing $x = (x_1, x_2, \ldots)$ so that
$k(x, y) = \inf\{n \ge 1 : x_n \ne y_n\}$), and $T : M \to M$ is defined by
$$(Tx)(n) = \prod_{i=1}^n x_i, \quad \forall n \ge 1.$$
With $a^* = (1, 1, \ldots)$, $b^* = (1, 2, 2, \ldots)$, $A = \{a^*\}$, and
$B = B(b^*, d(b^*, Tb^*)) = B(b^*, 1/4)$, the text argues (`main.tex`, lines 413–415):

> "let $z \in B$ then $d(z, b^*) \le \frac{1}{4}$, that is $k(z, b^*) \ge 3$ (see Example 2.5
> for notation), which implies $z = (1, 2, z_3, z_4, \ldots)$, thus $Tz = (1, 2, 2z_3, \ldots)$.
> Then $d(z, Tz) = \frac{1}{4}$, i.e., $B$ is a minimal $T$-invariant ball."

#### Mathematical analysis

The equality $d(z, Tz) = 1/4$ for $z = (1, 2, z_3, z_4, \ldots) \in B$ requires the third coordinate
of $Tz = (1, 2, 2z_3, \ldots)$ to differ from $z_3$, i.e., $2z_3 \ne z_3$, which holds if and only
if $z_3 \ne 0$.

1. **Counterexample when $0$ is permitted (nonnegative integer sequences $\mathbb{N}$)**:
   For the sequence $z_0 = (1, 2, 0, 0, \ldots) \in B$, one has $z_3 = 0$, so $2z_3 = 0 = z_3$ and
   $(Tz_0)_n = \prod_{i=1}^n (z_0)_i = 0 = (z_0)_n$ for every $n \ge 3$. Thus $Tz_0 = z_0$ is a
   fixed point of $T$ inside $B$, giving $d(z_0, Tz_0) = 0 \ne d(b^*, Tb^*)$. Consequently, $B$ is
   not a minimal $T$-invariant ball when $0$ is allowed as a sequence entry (under any indexing
   shift $s \in \mathbb{N}$, including both 0-based $s = 0$ and 1-based $s = 1$).
2. **Repair on positive integer sequences ($\mathbb{N}_+$)**:
   When $M$ consists of infinite sequences of positive integers ($\mathbb{N}_+ = \{1, 2, \ldots\}$),
   every $z \in B$ satisfies $z_3 \ge 1$, so $2z_3 \ne z_3$ and $d(z, Tz) = d(b^*, Tb^*) = 1/4$ for
   all $z \in B$. Under this restriction, $B$ is a minimal $T$-invariant ball while $a^*$ is a
   fixed point of $T$ in $A$, illustrating case (ii) of Theorem 2.3 as intended.

#### Formalization in `Papers/arxiv_2104_06748/SequenceExamples.lean`

- **Counterexample and joint-hypothesis non-vacuity on $\mathbb{N}$**:
  - `Papers.arxiv_2104_06748.not_isMinimalInvariantBall_example2_4_nat`
  - `Papers.arxiv_2104_06748.example2_4_nat_setup_and_not_isMinimalInvariantBall`
- **Amended minimal $T$-invariant ball on $\mathbb{N}_+$**:
  - `Papers.arxiv_2104_06748.example2_4_pnat_shift_summary`
  - `Papers.arxiv_2104_06748.example2_4_pnat_summary`

---

### 3. Corollary 2.8, Theorem 2.11, and Corollary 2.12 (`main.tex`, lines 417–419 and 444–455, `arXiv:2104.06748v1`)

- In **Corollary 2.8** (`Papers.arxiv_2104_06748.exists_bestApproximation_fixedPt_or_minimalInvariantBall`),
  the Lean statement omits the source restriction $b^* \in M \setminus A$ and proves the result
  for any $b^* \in M$, yielding a strictly more general theorem.
- In **Theorem 2.11** (`Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_of_isStrictlyContractive`),
  the hypotheses that $T$ is noncyclic ($T(A) \subseteq A$, $T(B) \subseteq B$) and strictly
  contractive on $A \cup B$ imply that any fixed points $a^* \in A$ and $b^* \in B$ satisfy
  $d(Ta^*, Tb^*) = d(a^*, b^*)$, hence $a^* = b^*$. Thus the hypotheses mathematically force
  $A \cap B \ne \varnothing$, $\mathrm{dist}(A, B) = 0$, and (since $\delta(B) \le \mathrm{dist}(A, B)$)
  $\delta(B) = 0$ (i.e., $B = \{b^*\} \subseteq A$). The formalization retains the exact statement of
  Theorem 2.11, which is non-vacuous in this regime.
- In **Corollary 2.12**, the source statement additionally assumes $b^* \in M \setminus A$ alongside
  $Tb^* = b^*$, $T(A) \subseteq A$, and strict contractivity of $T$ on $A \cup \{b^*\}$. Under these
  assumptions, any fixed point $a^* \in A$ satisfies $a^* = b^* \in A$, so the source condition
  $b^* \in M \setminus A$ is vacuously unsatisfiable
  (`Papers.arxiv_2104_06748.mem_of_isFixedPt_of_isStrictlyContractiveOn`). The Lean declaration
  `Papers.arxiv_2104_06748.existsUnique_bestApproximation_fixedPt_of_isStrictlyContractive`
  generalizes Corollary 2.12 by omitting the assumption $b^* \notin A$, yielding a strictly stronger,
  non-vacuous statement (satisfied when $b^* \in A$).

---

### 4. Standard Lean Nonemptiness and Totalization Preconditions

- **Nonemptiness of subspaces and ambient spaces**: In Lean, `TauCeti.SphericallyCompleteSpace (∅ : Set M)`
  holds vacuously because there are no sequences `ℕ → ∅`, whereas an empty subset has no best
  approximations, fixed points, or minimal invariant balls. Accordingly, `IsProximinalPair` and
  `IsSphericallyCompletePair` include `A.Nonempty` and `B.Nonempty` (matching `main.tex`, line 95),
  and `isProximinal_of_sphericallyCompleteSpace` (Theorem 1.6), Corollary 2.8, and Corollary 2.12
  include explicit `hA : A.Nonempty`, while `existsUnique_fixedPt_of_isStrictlyContractive` takes
  `[Nonempty M]`.
- **Nonnegative ball radii (`0 ≤ r`)**: In Mathlib, `closedBall x r = ∅` when `r < 0`. Thus
  `IsMinimalInvariantBall`, `IsMinimalInvariantBallOn`, Theorem 1.12
  (`exists_fixedPt_in_invariant_closedBall_of_hasWeakRegularProperty`),
  `sphericallyCompleteSpace_closedBall`, and `isLeast_radius_closedBall_diam` (Proposition 3.1)
  include `0 ≤ r` (`0 ≤ r₀`, `0 ≤ R`).
- **Upper boundedness in `Filter.limsup`**: Mathlib's `ℝ`-valued `Filter.limsup` defaults to `0`
  on sequences that are not bounded above. `HasWeakRegularProperty` and `HasWeakRegularPropertyOn`
  (Definition 1.11) include `IsBoundedUnder (· ≤ ·) atTop` so that unbounded sequences do not
  falsely satisfy `limsup < dist x (T x)`; for nonexpansive maps this condition holds automatically
  (`Papers.arxiv_2104_06748.IsNonexpansive.hasWeakRegularProperty_of_limsup_lt`).
- **Positive parameter `0 < p` in Example 2.6**: The source specifies "a fixed larger natural
  number" (`main.tex`, line 393); `0 < p` excludes `p = 0`, where `3⁻⁰ = 1` and
  `B(0, 1) = B(1, 1) = ℤ_[3]`.

## Source & Attribution

- **Title**: *Best proximity points in ultrametric spaces*
- **Author(s)**: Karim Chaira, Samih Lazaiz
- **Copyright**: Copyright © 2021 Karim Chaira, Samih Lazaiz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06748 (`arXiv:2104.06748v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2104_06748/Defs.lean`: Section 1 definitions and basic structural equivalences built
  on `IsUltrametricDist`, `TauCeti.SphericallyCompleteSpace`, `NormedSpace.IsProximinal`,
  `NormedSpace.metricProjSet`, `Metric.proximalSubset`, `Metric.setInfDist`,
  `Metric.IsBestProximityPoint`, and `IsEdelsteinContractive`.
- `Papers/arxiv_2104_06748/Preliminaries.lean`: Section 1 Theorems 1.6, 1.9, and 1.12, together with
  Section 2 Remark 2.4 on constant distances between disjoint ultrametric balls.
- `Papers/arxiv_2104_06748/MainResults.lean`: Section 2 Lemma 2.1, Proposition 2.2, Theorem 2.3,
  Corollary 2.8, Theorem 2.9, Corollary 2.10, Theorem 2.11, Corollary 2.12, and Section 3 concluding
  remarks on cyclic mappings and Proposition 3.1 (Dovgoshey).
- `Papers/arxiv_2104_06748/Examples.lean`: Example 2.1 (positive integers with the reciprocal
  ultrametric), Example 2.6 ($3$-adic integers $\mathbb{Z}_3$ via `ℤ_[3]`), and Example 3.2
  (four-point ultrametric space).
- `Papers/arxiv_2104_06748/SequenceExamples.lean`: Example 2.5 (prefix-product mapping on 0-indexed
  natural-number sequences) and Example 2.7 (prefix-product mapping on nonnegative and positive
  integer sequence spaces).

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) in `namespace Papers.arxiv_2104_06748` | Module |
|:--- |:--- |:--- |
| Definition 1.1 (lines 78–82) | `IsBestApproximation`, `IsProximinalPair` (with `NormedSpace.IsProximinal`) | `Defs.lean` |
| Definition 1.2 (lines 94–100) | `IsBestProximityPair` (with `Metric.proximalSubset`, `Metric.setInfDist`) | `Defs.lean` |
| Question 1.3 (lines 104–106) | `Question1Statement` | `Defs.lean` |
| Question 1.4 (lines 110–113) | `IsNoncyclicMap`, `Question2Statement` | `Defs.lean` |
| Definition 1.5 (lines 120–122) | `IsSphericallyCompletePair` (with `TauCeti.SphericallyCompleteSpace`) | `Defs.lean` |
| Theorem 1.6 (lines 127–129) | `isProximinal_of_sphericallyCompleteSpace`, `IsSphericallyCompletePair.isProximinalPair` | `Preliminaries.lean` |
| Definition 1.7 (lines 130–136) | `IsMinimalInvariantBall`, `IsMinimalInvariantBallOn` | `Defs.lean` |
| Definition 1.8 (lines 140–145) | `IsNonexpansive`, `IsNonexpansiveOn` | `Defs.lean` |
| Theorem 1.9 (lines 149–151) | `exists_minimalInvariantBall_subset_closedBall_dist_self`, `exists_fixedPt_or_minimalInvariantBall`, `exists_fixedPt_or_minimalInvariantBallOn` | `Preliminaries.lean` |
| Definition 1.10 & Remark (lines 158–166) | `IsStrictlyContractive`, `IsStrictlyContractiveOn`, `IsStrictlyContractiveOnOrbit`, `IsStrictlyContractiveOnOrbitOn`, `IsStrictlyContractive.isStrictlyContractiveOnOrbit` | `Defs.lean` |
| Definition 1.11 (lines 168–172) | `HasWeakRegularProperty`, `HasWeakRegularPropertyOn`, `IsNonexpansive.hasWeakRegularProperty_of_limsup_lt` | `Defs.lean` |
| Theorem 1.12 (lines 176–178) | `exists_fixedPt_in_invariant_closedBall_of_hasWeakRegularProperty`, `exists_fixedPt_of_hasWeakRegularProperty`, `exists_fixedPt_in_inter_closedBall_of_hasWeakRegularPropertyOn` | `Preliminaries.lean` |
| Lemma 2.1 (lines 188–221) | `proximalSubset_nonempty_and_eq_of_isProximinal`, `proximalSubset_nonempty_and_eq_of_diam_le_setInfDist`, `dist_eq_setInfDist_of_mem_proximalSubset`, `proximalSubset_eq_inter_closedBall` | `MainResults.lean` |
| Example 2.1 (lines 225–239) | `ReciprocalPosNat`, `evenPosNatSet`, `oddPosNatSet`, `isProximinalPair_even_odd`, `setInfDist_even_odd`, `diam_oddPosNatSet`, `diam_evenPosNatSet`, `example2_1_summary` | `Examples.lean` |
| Proposition 2.2 (lines 243–283) | `sphericallyCompleteSpace_proximalSubset_left`, `sphericallyCompleteSpace_proximalSubset_right`, `isSphericallyCompletePair_proximalSubset`, `question1Statement_of_isSphericallyCompletePair` | `MainResults.lean` |
| Theorem 2.3 (lines 287–343) | `mapsTo_proximalSubset_of_isNoncyclicMap`, `exists_bestProximityPair_minimalInvariantBallOn`, `exists_bestProximityPair_fixedPt_or_minimalInvariantBall`, `exists_bestProximityPair_fourWay_dichotomy` | `MainResults.lean` |
| Remark 2.4 (lines 299–301) | `dist_eq_of_mem_closedBall_of_notMem`, `dist_eq_of_disjoint_closedBall`, `dist_eq_of_mem_ball_of_notMem`, `dist_eq_of_disjoint_ball` | `Preliminaries.lean` |
| Example 2.5 (lines 345–388) | `ReciprocalSeq`, `example22Map`, `example2_2Map_ne_of_firstDiff_eq_one_and_zero_at_zero`, `dist_constNatSeq_example2_2Map_zero_one`, `isNonexpansive_example2_2Map`, `example22Ball`, `setInfDist_example2_2Ball`, `diam_example2_2Ball`, `isFixedPt_example2_2`, `exists_fixedPt_mem_closedBall_example2_2Map`, `example2_2_summary` | `SequenceExamples.lean` |
| Example 2.6 (lines 392–402) | `padicThreeBallZero`, `padicThreeBallOne`, `padicThreeShift`, `setInfDist_padicThreeBalls`, `diam_padicThreeBallOne`, `example2_3_summary` | `Examples.lean` |
| Example 2.7 (lines 406–415) | `OneBasedReciprocalSeq`, `example24Map`, `not_isMinimalInvariantBall_example2_4_nat`, `example2_4_nat_setup_and_not_isMinimalInvariantBall`, `example2_4_pnat_shift_summary`, `example2_4_pnat_summary` | `SequenceExamples.lean` |
| Corollary 2.8 (lines 417–419) | `exists_bestApproximation_fixedPt_or_minimalInvariantBall` | `MainResults.lean` |
| Theorem 2.9 (lines 424–435) | `exists_bestProximityPair_fixedPt_of_hasWeakRegularProperty` | `MainResults.lean` |
| Corollary 2.10 (lines 439–442) | `IsNonexpansive.hasWeakRegularProperty_of_isStrictlyContractiveOnOrbit`, `exists_bestProximityPair_fixedPt_of_isStrictlyContractiveOnOrbit` | `Defs.lean`, `MainResults.lean` |
| Theorem 2.11 (lines 444–449) | `existsUnique_fixedPt_of_isStrictlyContractive`, `exists_bestProximityPair_fixedPt_of_isStrictlyContractive` | `MainResults.lean` |
| Corollary 2.12 (lines 453–455) | `existsUnique_bestApproximation_fixedPt_of_isStrictlyContractive`, `mem_of_isFixedPt_of_isStrictlyContractiveOn` | `MainResults.lean` |
| Section 3 Concluding remarks (lines 459–464) | `exists_bestProximityPair_dist_apply_eq_setInfDist`, `dist_apply_eq_setInfDist_of_isCyclicMap`, `isBestProximityPoint_restrict_of_isCyclicMap` | `MainResults.lean` |
| Proposition 3.1 & observation (lines 469–476) | `closedBall_diam_eq_closedBall`, `isLeast_radius_closedBall_diam`, `inter_nonempty_and_setInfDist_eq_zero_of_closedBall` | `MainResults.lean` |
| Example 3.2 (lines 481–483) | `FourPointSpace`, `fourPointSetA`, `fourPointSetB`, `diam_fourPointSetB`, `setInfDist_fourPointSets`, `example3_1_summary` | `Examples.lean` |
