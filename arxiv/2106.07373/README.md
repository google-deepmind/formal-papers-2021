# Triangle Sides for Congruent Numbers less than 10,000

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2106.07373v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two localized typographical discrepancies in intermediate algebraic displays of
David Goldberg, *Triangle Sides for Congruent Numbers less than 10,000*, `arXiv:2106.07373v1`
(`congruent.tex`), together with machine-checked counterexamples on
the paper's $N = 5$ example and the corresponding amended identities. All numbered theorems and
published table rows in `arXiv:2106.07373v1` hold without modification.

---

### 1. Common Denominator in the Proof of Theorem 1 (`congruent.tex`, lines 146–149)

- **Source location**: `arXiv:2106.07373v1`, Section 2 ("Properties of the Representation"), proof
  of Theorem 1 (``), unnumbered display on lines 146–149:
  $$\frac{\alpha_1^2 \beta_2^2 + \alpha_2^2 \beta_1^2}{\beta_1^2 \beta_2^2}
    = \frac{\alpha_1^2}{\alpha_2^2} + \frac{\beta_1^2}{\beta_2^2}
    = \frac{\delta_1^2}{\delta_2^2}.$$
- **Note**: The denominator of the left-hand fraction is printed as $\beta_1^2 \beta_2^2$
  rather than the common denominator $\alpha_2^2 \beta_2^2$. Whenever $\alpha_2 \neq \beta_1$, the
  printed left-hand side differs from $\alpha_1^2 / \alpha_2^2 + \beta_1^2 / \beta_2^2$.
- **Counterexample on genuine carriers**: For the square-free congruent number $N = 5$ with reduced
  perpendicular sides $\alpha_1 / \alpha_2 = 3 / 2$ and $\beta_1 / \beta_2 = 20 / 3$ (Section 1,
  line 57; Section 6, row 1, line 364),
  `Papers.arxiv_2106_07373.line147_denom_typo_counterexample_five` in
  `Papers/arxiv_2106_07373/Representation.lean` verifies `Squarefree 5`,
  `Nat.IsCongruentSideRep 5 3 2 20 3`, and
  $$\frac{3^2 \cdot 3^2 + 2^2 \cdot 20^2}{20^2 \cdot 3^2} = \frac{1681}{3600}
    \neq \frac{1681}{36} = \left(\frac{3}{2}\right)^2 + \left(\frac{20}{3}\right)^2.$$
- **Formalized statement**: Replacing the denominator by $\alpha_2^2 \beta_2^2$ yields the identity
  $$\frac{\alpha_1^2 \beta_2^2 + \alpha_2^2 \beta_1^2}{\alpha_2^2 \beta_2^2}
    = \left(\frac{\alpha_1}{\alpha_2}\right)^2 + \left(\frac{\beta_1}{\beta_2}\right)^2,$$
  proved in `Papers.arxiv_2106_07373.sum_sq_div_eq_of_isCongruentSideRep`
  (`Papers/arxiv_2106_07373/Representation.lean`). Equation `(\ref{eq:pythag})`
  ($(\alpha_1 \beta_2)^2 + (\alpha_2 \beta_1)^2 = C^2$, line 152) and Theorem 1
  (`Papers.arxiv_2106_07373.coprime_and_opposite_parity_of_sqfree_sideRep`) are unaffected.

---

### 2. Denominator Sign and $\gcd$ Reduction in Section 5 (`congruent.tex`, lines 340–349)

- **Source location**: `arXiv:2106.07373v1`, Section 5 ("Details on Generating the Table"),
  unnumbered displays on lines 340–349, for a rational point $(x, y) = (s / t, u / v)$ on
  $y^2 = x^3 - N^2 x$ with $x' = s' / t' = s' / \tau^2$ and $\tau = 2 u t^2$:
  $$\alpha = \sqrt{x' + N} - \sqrt{x' - N} = \frac{\sqrt{s' + N t'} - \sqrt{s' - N t'}}{\tau}, \qquad
    \beta = \sqrt{x' + N} + \sqrt{x' - N} = \frac{\sqrt{s' + N t'} + \sqrt{s' - N t'}}{\tau},$$
  followed by
  $$\alpha_1 = \sqrt{s' + N t'} - \sqrt{s' - N t'}, \quad
    \alpha_2 = \tau, \quad
    \beta_1 = \sqrt{s' + N t'} + \sqrt{s' - N t'}, \quad
    \beta_2 = d.$$
- **Note**:
  1. Because $\sqrt{t'} = \sqrt{\tau^2} = \lvert \tau \rvert$, dividing by signed $\tau = 2 u t^2$
     agrees with $\sqrt{x' + N} \mp \sqrt{x' - N} > 0$ when $u > 0$, but negates both side lengths
     when $y = u / v < 0$ ($t, v > 0$).
  2. In Sections 1–2 (lines 73–75, 123) and the Section 6 table, $(\alpha_1, \alpha_2)$ and
     $(\beta_1, \beta_2)$ denote the reduced positive numerators and denominators of $\alpha$ and
     $\beta$ ($\gcd(\alpha_1, \alpha_2) = \gcd(\beta_1, \beta_2) = 1$). On lines 345–349, line 348
     prints an undefined symbol $d$ in place of the denominator $\tau$, and $\gcd$ reduction is
     omitted: since $(s' + N t') - (s' - N t') = 2 N t'$ is always even, $\sqrt{s' + N t'}$ and
     $\sqrt{s' - N t'}$ have the same parity while $\tau = 2 u t^2$ is even, so both
     $\sqrt{s' + N t'} \mp \sqrt{s' - N t'}$ and $\lvert \tau \rvert$ are even and have greatest
     common divisor at least $2$ for every non-$2$-torsion rational point on $E_N(\mathbb{Q})$.
- **Counterexamples on genuine carriers** (`Papers/arxiv_2106_07373/CurveGeneration.lean`):
  - *Signed $\tau$ when $u < 0$*: On $E_5 : y^2 = x^3 - 25 x$ at the reduced rational point
    $(s / t, u / v) = (-4 / 1, -6 / 1)$,
    `Papers.arxiv_2106_07373.congruentDup_signed_tau_counterexample_five` proves that
    $(\sqrt{s' + 5 t'} - \sqrt{s' - 5 t'}) / \tau = 18 / (-12) = -3 / 2 \neq 3 / 2$.
  - *Universal non-coprimality before $\gcd$ reduction*: For every $N > 0$ and every non-$2$-torsion
    point $(s / t, u / v)$ on $E_N(\mathbb{Q})$,
    `Papers.arxiv_2106_07373.even_and_not_coprime_congruentDupSqrt_tau` proves that
    $\sqrt{s' + N t'} \mp \sqrt{s' - N t'}$ and $\lvert \tau \rvert$ are even and not coprime; at
    $N = 5$ and $(s, t, u, v) = (-4, 1, 6, 1)$ ($u > 0$, $\tau = 12 > 0$),
    `Papers.arxiv_2106_07373.congruentDup_unreduced_counterexample_five` evaluates the unreduced
    pairs to $(18, 12)$ and $(80, 12)$ ($\gcd(18, 12) = 6 \neq 1$, $\gcd(80, 12) = 4 \neq 1$),
    whereas Section 6 row 1 (line 364) records the reduced tuple $(3, 2, 20, 3)$.
- **Amended statements** (`Papers/arxiv_2106_07373/CurveGeneration.lean`):
  - Replacing $\tau$ by $\lvert \tau \rvert$ yields
    `Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau` and
    `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_natAbs_tau` for all $u \neq 0$
    (and `Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_tau_of_pos`,
    `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_tau_of_pos` when $u > 0$).
  - Dividing $(\sqrt{s' + N t'} - \sqrt{s' - N t'},\, \lvert \tau \rvert)$ and
    $(\sqrt{s' + N t'} + \sqrt{s' - N t'},\, \lvert \tau \rvert)$ by their respective greatest
    common divisors in `Papers.arxiv_2106_07373.congruentDupReducedSides` recovers the exact
    reduced side representation `Nat.IsCongruentSideRep N α₁ α₂ β₁ β₂` for every non-$2$-torsion
    rational point (`Papers.arxiv_2106_07373.congruentDupReducedSides_eq_and_isCongruentSideRep`).

## Source & Attribution

- **Title**: *Triangle Sides for Congruent Numbers less than 10,000*
- **Author**: David Goldberg
- **Copyright**: Copyright © 2021 David Goldberg (retained under the source license)
- **Source**: [https://arxiv.org/abs/2106.07373](https://arxiv.org/abs/2106.07373) (`arXiv:2106.07373v1`, submitted 2021-06-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2106_07373/`, the top-level paper module `Papers/arxiv_2106_07373.lean`, and the accompanying `README.md` files are an AI-generated formalization adapted from `arXiv:2106.07373v1` by translating its mathematical definitions, theorems, derivations, and published table entries into machine-checked Lean 4 code. No endorsement by, or affiliation with, David Goldberg is implied.

## Mathematical Scope

Every theorem, bijection, algebraic derivation, parity/square-free obstruction, and printed table
entry in `arXiv:2106.07373v1` is formalized and proved under standard Lean axioms, with zero
imported megatheorems and zero open-conjecture hypotheses:

1. **Rational right triangles, reduced perpendicular leg representations, and Euclid $(P, Q)$
   parametrization**:
   - Positive rational right triangles $\alpha^2 + \beta^2 = \gamma^2$ of area
     $\alpha \beta / 2 = N$, the numerical witness $(3/2, 20/3, 41/6)$ for $N = 5$, invariance
     under square factors ($N \leftrightarrow \mathrm{sqfree}(N)$ via side scaling), Fermat's
     non-congruence of $1$ and perfect squares, and Fermat–Viète triangle doubling establishing
     infinitely many right-triangle representations for every congruent number $N$.
   - Reduced positive leg fractions $(\alpha_1 / \alpha_2, \beta_1 / \beta_2)$: Theorem 1 proving
     $\gcd(\alpha_1, \beta_1) = 1$, $\gcd(\alpha_2, \beta_2) = 1$, and opposite parity of
     $\alpha_1$ and $\beta_1$ for square-free $N$, and Theorem 2 proving that the representation
     height $\max(\alpha_1, \alpha_2, \beta_1, \beta_2)$ equals $\max(\alpha_1, \beta_1)$.
   - Explicit 1-to-1 bijections between reduced side representations of square-free $N$ and coprime
     opposite-parity Euclid parameters $(P, Q)$ ($P > Q > 0$, $P Q (P^2 - Q^2) = N D^2$), complete
     verification of the inverse reconstruction formulas via $D = \sqrt{A B / (2 N)}$ and
     $d_1 = \gcd(A, D)$, $d_2 = \gcd(B, D)$, and Theorem 3 proving existence and uniqueness of the
     positive square-free compression $P = P_0 P_1^2$, $Q = Q_0 Q_1^2$ with $P_0 Q_0 \mid N$.
2. **Elliptic-curve correspondence, height-reduction mechanics, and cleared-denominator
   duplication**:
   - Koblitz's explicit correspondence between rational right triangles of area $N > 0$ and
     non-$2$-torsion rational points on the short Weierstrass elliptic curve
     $E_N : y^2 = x^3 - N^2 x$, together with exact classification of $E_N(\mathbb{Q})[2] =
     \{O, (0, 0), (N, 0), (-N, 0)\}$.
   - Group-law mechanics of the two Section 4 height-reduction heuristics on $E_N(\mathbb{Q})$:
     linear-combination candidates $g_i, g_i \pm g_j$ ($i < j$) for multiple generators (witnessed
     on $N = 330$, where $g_0 - g_1$ reduces height from $60$ and $396$ to $55$) and $k$-division
     modulo $2$-torsion $k \cdot Q = g + t$ (proving non-divisibility of nonzero $2$-torsion points
     by $2$, necessity of the torsion shift $g + t$, preservation of $2 \cdot Q \neq 0$, and the
     Table 2 $k = 2$ witness on $N = 205$ reducing height from $70{,}292{,}040$ to $287$).
   - Cleared-denominator duplication $x(2 P) = s' / t' = s' / \tau^2$ ($\tau = 2 u t^2$) for
     $P = (s / t, u / v) \in E_N(\mathbb{Q})$, closed-form square identities for $s'$ and
     $s' \pm N t'$, and the $\gcd$-reduced radical side formulas over $|\tau|$.
3. **Machine-checked table entries and concrete obstructions**:
   - All seven reduced-height entries $n \in \{219, 323, 330, 410, 434, 609, 915\}$ in Table 1
     (verifying both the previous and new reduced representations and strict height reduction).
   - Footnote 1's digit-omission obstruction at $n = 199$ ($\forall P,\, \neg\,\mathrm{IsCongruentPQ}\;199\;P\;27{,}368{,}486{,}201$
     via Theorem 3, whereas $273{,}684{,}876{,}201 = 523{,}149^2$), the $N = 559$ odd-odd parity
     glitch ($(2{,}608{,}225, 4{,}489)$ vs. $(1{,}306{,}357, 1{,}301{,}868)$), and the $N = 53$
     compression example $(1{,}873{,}180{,}325, 1{,}158{,}313{,}156) = (53 \cdot 5945^2, 1 \cdot 34034^2)$.
   - All nineteen published rows ($5 \le n \le 47$) in the Section 6 table, plus full joint
     witnesses at $N = 5$ and $N = 47$ (height $98{,}589{,}785$).

### External Dataset and Software Statistics

In Section 1 (lines 101–104) and Section 4 (lines 263–273, 291–313), Goldberg describes
pre-screening candidate congruent numbers $N < 10{,}000$ using Tunnell's criterion (which relies on
the Birch–Swinnerton-Dyer conjecture for completeness of the candidate search) and finding rational
points on $E_N(\mathbb{Q})$ via SageMath, Cremona's `mwrank`, and PARI's `ellheegner`, reporting
aggregate empirical counts over the external GitHub dataset up to $10{,}000$ (such as 447
two-generator curves, 15 three-generator curves, an exhaustive $Q < P < 25{,}000$ comparison, and
the empirical Heegner $k$-division frequencies in Table 2). Certifying a rational right triangle or
non-$2$-torsion rational point for a given $N$ proves that $N$ is congruent without assuming the
Birch–Swinnerton-Dyer conjecture. Every mathematical definition, theorem, bijection, derivation,
and explicit table entry printed in `congruent.tex` is proved here under standard Lean axioms; the
external 10,000-entry GitHub CSV table and SageMath/PARI runtime counts are external empirical data
rather than mathematical theorems in the paper.

## Section-to-Module Mapping

| Paper Section (`congruent.tex`, `arXiv:2106.07373v1`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| General congruent-number & $E_N$ theory (Sections 1–5) | `PaperLib.NumberTheory.CongruentNumber.Basic`, `PaperLib.NumberTheory.CongruentNumber.CurveDuplication` | `Rat.IsRightTriangleWithArea`, `Nat.IsCongruentNumber`, `Nat.IsCongruentSideRep`, `Nat.IsCongruentPQ`, `Nat.congruentOddSideEquivPQ`, `Nat.congruentOrderedRatSidesEquivPQ`, `Nat.IsCongruentPQ.sqfreeCore_mul_dvd`, `Nat.infinite_rightTriangles_of_isCongruentNumber`, `WeierstrassCurve.congruentCurve`, `WeierstrassCurve.exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero` |
| Section 1: Introduction, Table 1 ($n < 1000$), Footnote 1 ($n = 199$) | `Papers.arxiv_2106_07373.Representation` | `Papers.arxiv_2106_07373.example_five_isCongruentNumber`, `Papers.arxiv_2106_07373.infinite_rightTriangles_of_isCongruentNumber`, `Papers.arxiv_2106_07373.congruentSideHeight`, `Papers.arxiv_2106_07373.CongruentHeightComparisonRow`, `Papers.arxiv_2106_07373.tableLowerHeightSevenRows`, `Papers.arxiv_2106_07373.tableLowerHeightSevenRows_certified`, `Papers.arxiv_2106_07373.congruum_199_q_typo_obstruction` |
| Section 2: Properties of the Representation (Theorems 1 & 2) | `Papers.arxiv_2106_07373.Representation` | `Papers.arxiv_2106_07373.isCongruentNumber_sqfreeCore_iff`, `Papers.arxiv_2106_07373.sqfreeCoreRightTriangleEquiv`, `Papers.arxiv_2106_07373.coprime_and_opposite_parity_of_sqfree_sideRep`, `Papers.arxiv_2106_07373.sum_sq_div_eq_of_isCongruentSideRep`, `Papers.arxiv_2106_07373.congruentSideHeight_eq_max_num` |
| Section 3: Representation using $P$ and $Q$, $N = 559$ glitch, Theorem 3, $N = 53$ compression | `Papers.arxiv_2106_07373.Representation` | `Papers.arxiv_2106_07373.congruentOddSideEquivPQ`, `Papers.arxiv_2106_07373.congruentOrderedRatSidesEquivPQ`, `Papers.arxiv_2106_07373.reconstruction_spec_of_isCongruentPQ`, `Papers.arxiv_2106_07373.glitch_559_both_odd_not_isCongruentPQ`, `Papers.arxiv_2106_07373.exists_unique_sqfree_compression_of_isCongruentPQ`, `Papers.arxiv_2106_07373.exists_sqfree_compression_of_isCongruentPQ`, `Papers.arxiv_2106_07373.compression_example_53` |
| Section 4: Strategy for Generating the Table & Table 2 witnesses | `Papers.arxiv_2106_07373.CurveGeneration` | `Papers.arxiv_2106_07373.exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero`, `Papers.arxiv_2106_07373.congruentPointReducedSides`, `Papers.arxiv_2106_07373.congruentPointHeight`, `Papers.arxiv_2106_07373.generatorComboCandidates`, `Papers.arxiv_2106_07373.rank_two_combo_witness_330`, `Papers.arxiv_2106_07373.not_exists_two_nsmul_eq_twoTorsion`, `Papers.arxiv_2106_07373.two_nsmul_ne_zero_of_nsmul_eq_add_twoTorsion`, `Papers.arxiv_2106_07373.torsion_coset_shift_needed_for_two_div`, `Papers.arxiv_2106_07373.heegner_two_div_witness_205` |
| Section 5: Details on Generating the Table | `Papers.arxiv_2106_07373.CurveGeneration` | `Papers.arxiv_2106_07373.congruentDup_chain_eq`, `Papers.arxiv_2106_07373.congruentDupSqrtAdd`, `Papers.arxiv_2106_07373.congruentDupSqrtSub`, `Papers.arxiv_2106_07373.congruentPointAlpha_eq_sqrt_sub_div_natAbs_tau`, `Papers.arxiv_2106_07373.congruentPointBeta_eq_sqrt_add_div_natAbs_tau`, `Papers.arxiv_2106_07373.congruentDupReducedSides`, `Papers.arxiv_2106_07373.congruentDupReducedSides_eq_and_isCongruentSideRep` |
| Section 6: First Rows of the Table ($5 \le n \le 47$) & joint witnesses | `Papers.arxiv_2106_07373.TableRows` | `Papers.arxiv_2106_07373.CongruentTableRow`, `Papers.arxiv_2106_07373.CongruentTableRow.IsCertified`, `Papers.arxiv_2106_07373.tableFirstNineteenRows`, `Papers.arxiv_2106_07373.tableFirstNineteenRows_certified`, `Papers.arxiv_2106_07373.tableFirstNineteenRows_all_isCongruentNumber`, `Papers.arxiv_2106_07373.joint_witness_congruent_5`, `Papers.arxiv_2106_07373.joint_witness_congruent_47` |
| Top-level paper module | `Papers.arxiv_2106_07373` | Re-exports all paper modules and congruent-number foundations |

See `## Formalization Notes` for two localized typographical discrepancies in intermediate displays
of Sections 2 and 5 and their formal repairs.
