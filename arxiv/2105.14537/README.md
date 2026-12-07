# Meditations on the Farey Fractal (`arXiv:2105.14537v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`,
with zero `sorry`) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`,
`fib.tex`, compiled lines 1–3749 up to `\end{document}`),
formalizing all sound claims, resolving eight source discrepancies, and unconditionally refuting
two false compiled assertions (Equation (1.6) conditional $\{1/2\} = 1/2$ remainder bound and
Equation (7.8) general $m \ge 7$ diagonalization; see [Conditional Hypotheses](#conditional-hypotheses), [Scope](#scope), and
[Formalization Notes](#formalization-notes)). All declarations live inside `namespace Papers.arxiv_2105_14537` and reuse
canonical carriers and analytical prerequisites from `Mathlib`, `TauCeti`, and `PaperLib`
(`PaperLib.NumberTheory.Farey.{Sequence,TotientAsymptotics}`,
`PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic`,
`PaperLib.NumberTheory.RiemannHypothesis.Quasi`,
`PaperLib.NumberTheory.LSeries.{AnalyticIdentities,Cahen}`,
`PaperLib.NumberTheory.MulChar.GaloisTrace`, and
`TauCeti.NumberTheory.LSeries.{Convergence,SumCoeff}`).

## Source & Attribution

- **Title**: *Meditations on the Farey Fractal*
- **Author(s)**: Shai Haran
- **Copyright**: Copyright © 2021 Shai Haran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14537 (`arXiv:2105.14537v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Whenever Sections 1 and 10 of the paper
  invoke the Riemann Hypothesis or Quasi-Riemann Hypothesis (Equations (1.2)–(1.3),
  (1.7), (10.8)–(10.9)), the Lean theorems explicitly take or equate
  canonical `RiemannHypothesis` (`Mathlib`) or `QuasiRiemannHypothesis`
  (`PaperLib.NumberTheory.RiemannHypothesis.Quasi`) predicates as explicit hypotheses/equivalences
  under standard Lean axioms.

## Scope

- **Compiled scope & exclusions**: Formalizes all compiled definitions, constructions, claims, lemmas,
  propositions, theorems, corollaries, diagrams, and remarks in `fib.tex:1–3749` up to
  `\end{document}`; non-compiled content after `\end{document}` (`fib.tex:3751–3772`) is excluded.
- **Formalization notes**: Ten verified mathematical and diagrammatic statement discrepancies in
  `arXiv:2105.14537v2` are documented in [Formalization Notes](#formalization-notes), paired with compiling
  genuine-carrier counterexamples/refutations and proved repairs or enumerations. Two compiled
  assertions are unconditionally refuted while all sound claims and all downstream sections remain
  formalized: the conditional $\{1/2\} = 1/2$ remainder bound in Equation (1.6)
  (`not_totient_error_isBigO_sqrt_mul_log`, while the unconditional $O(R \log R)$ bound holds)
  and the general $m \ge 7$ diagonalization in Equation (7.8) (`IdealSet.eq78_counterexample`,
  while $m \le 6$ holds).

### Refuted Source Claims

- **Equation (1.6) (`fib.tex:282`, `arXiv:2105.14537v2`)**: conditional $\{1/2\} = 1/2$ remainder bound is unconditionally refuted by `Papers.arxiv_2105_14537.not_totient_error_isBigO_sqrt_mul_log` (and `Papers.arxiv_2105_14537.not_totient_error_isLittleO_id`) via exact prime jumps `Papers.arxiv_2105_14537.totient_error_prime_sub` ([Formalization Notes](#formalization-notes) item 1); the unconditional $\{1/2\} = 1$ branch $O(R \log R)$ is proved in `Papers.arxiv_2105_14537.sum_totient_sub_div_two_mul_riemannZeta_two_isBigO`. Downstream results not formalized (depend on refuted Equation (1.6) conditional branch): None (all subsequent sections are formalized).
- **Equation (7.8) (`fib.tex:2943`, `arXiv:2105.14537v2`)**: general $m \ge 7$ diagonalization $N[c] = e_c \cdot [c]$ is unconditionally refuted at $m = 7$ by `Papers.arxiv_2105_14537.IdealSet.eq78_counterexample`, whereas diagonalization holds for all $m \le 6$ in `Papers.arxiv_2105_14537.IdealSet.coronaNumberOp_eq_diag_of_le_six` and is characterized generally by `Papers.arxiv_2105_14537.IdealSet.CommutesOffDiag` ([Formalization Notes](#formalization-notes) item 6). Downstream results not formalized (depend on refuted Equation (7.8)): None (all subsequent sections are formalized).

## Module Map

Module directory: [`Papers/arxiv_2105_14537/`](Papers/arxiv_2105_14537/) (namespace `Papers.arxiv_2105_14537`).

| Module | Sections / Compiled Counters | Mathematical Content |
| :--- | :--- | :--- |
| [`FareyGraph.lean`](Papers/arxiv_2105_14537/FareyGraph.lean) | §1 ((1.5)), §2 ((2.1)–(2.7)) | Reduced rationals $\underline{\mathbb{Q}}^+$, density in $(0, \infty)$, Farey graph $\mathcal{G}$, mediants, parallelogram/triangle areas and lattice points |
| [`ArithmeticIntro.lean`](Papers/arxiv_2105_14537/ArithmeticIntro.lean) | §1 ((1.1)–(1.4), (1.6)–(1.7)) | Prime factorizations, Euler products for $\zeta(s)^{-1}$ and $\zeta(s-1)/\zeta(s)$, Mertens sums, RH/Quasi-RH bridges, totient error disproof ((1.6)) |
| [`FareyTree.lean`](Papers/arxiv_2105_14537/FareyTree.lean) | §3 ((3.1)–(3.7)), §5 (Remark 5.6) | Monoid $\mathrm{SL}_2(\mathbb{N})$, free monoid isomorphism on $\{g_+, g_-\}$, triangle covariance, commuting involutions $\star$ and $t$ |
| [`FareyTriangulation.lean`](Papers/arxiv_2105_14537/FareyTriangulation.lean) | §2 ((2.8)) | Interior disjointness and full covering of the first quadrant minus Farey rays by $\Delta_0 \cup \bigcup_v \Delta_v$ |
| [`ContinuedFraction.lean`](Papers/arxiv_2105_14537/ContinuedFraction.lean) | §3 ((3.6), (3.8)–(3.9)) | Alternating run-length words, shifted continued fractions $\ldbrack a_0, \dots, a_\ell \rdbrack$, parity sign $\delta(v)$ |
| [`SternBrocotParents.lean`](Papers/arxiv_2105_14537/SternBrocotParents.lean) | §3 ((3.10)–(3.16)) | Stern–Brocot offsprings $v_\pm$, mother $M(v)$, father $F(v)$, CF formulas and repaired $\ell \ge 2$ father rule ((3.16)) |
| [`SternBrocotKinship.lean`](Papers/arxiv_2105_14537/SternBrocotKinship.lean) | §3 ((3.17)–(3.19), Figures 2–3) | Great-grandmother theorem $F(v) = M^{1+m}(v)$ and vertex fins $f_v = f_v^+ \amalg f_v^-$ |
| [`SternBrocotTree.lean`](Papers/arxiv_2105_14537/SternBrocotTree.lean) | §4 ((4.1), (4.5)–(4.6)), §8 ((8.1)–(8.3)) | Tree order $\unlhd$, root paths $c_v$, meet semilattice $\Lambda$, pointwise $\prec$ and fundamental $\llcurly$ orders |
| [`Zeckendorf.lean`](Papers/arxiv_2105_14537/Zeckendorf.lean) | §8 ((8.9)), §9 ((9.11)–(9.13), $(\star)_{n,m}$) | Binet/geometric formulas, binary and Zeckendorf expansions, index-shift counterexamples ((9.12)–(9.13)), 4-periodic Fibonacci multiplication |
| [`TriangleIdeals.lean`](Papers/arxiv_2105_14537/TriangleIdeals.lean) | §4 (Definition 4.2, (4.3)–(4.9)) | Triangle ideals $\mathcal{C}$, distributive lattice, leaves $c^{\max}$, ordered boundary paths $\partial c$ |
| [`IdealExtrema.lean`](Papers/arxiv_2105_14537/IdealExtrema.lean) | §5 ((5.1)–(5.4)) | Local maxima $c^{\max}$, local minima $\Phi c$ and $c^{\min}$, boundary intertwining theorem |
| [`FriezePatterns.lean`](Papers/arxiv_2105_14537/FriezePatterns.lean) | §5 (Remark 5.5, Remark 5.11, (5.12)–(5.13)) | Triangulated polygons, frieze patterns, bipartite boundary graphs, frieze indices and fin chains |
| [`IdealOperators.lean`](Papers/arxiv_2105_14537/IdealOperators.lean) | §5.1 ((5.7)–(5.10)), §5.2 (Proposition 1) | Ideal creation/annihilation/number operators, $N[c] = (m - \#c^{\max})[c]$, $\mathrm{SL}_2(\mathbb{N})$-equivariance and planar operad laws |
| [`StarSets.lean`](Papers/arxiv_2105_14537/StarSets.lean) | §6 ((6.1)–(6.4), Definition 6.5, (6.9)) | Integer ideals $\nu_n$, boundary vector composition $c \circ \nu$, $\star$-sets $\mathcal{C}^\star$ and $\Phi$-closure |
| [`Coronas.lean`](Papers/arxiv_2105_14537/Coronas.lean) | §6 (Remark 6.6–(6.13), Definition 6.11) | Boundary fin factorization $c = \Phi c \circ \lambda_c$ (repaired Remark 6.6 / (6.7)), $\star$-set fibration, coronas $\mathcal{K}$ |
| [`CoronaDNA.lean`](Papers/arxiv_2105_14537/CoronaDNA.lean) | §7.2 ((7.9)–(7.13)), §10 (Remark 10.13) | Corona height $\mathrm{ht}(c)$, full DNA bijection $\mathcal{K} \simeq \mathrm{DNA}$, binary-weighted degree formula, zero-DNA coronas |
| [`CoronaGraph.lean`](Papers/arxiv_2105_14537/CoronaGraph.lean) | §7 ((7.1)), §7.1 ((7.2)–(7.3)) | Inductive principle, connected rooted graph $\mathcal{K}^1$, closed maximal points $\mathrm{cl}(c)$ and repaired (7.2) |
| [`CoronaOperators.lean`](Papers/arxiv_2105_14537/CoronaOperators.lean) | §7.1 ((7.4)–(7.8)) | Corona annihilation $d$, open edges $\mathrm{op}(c)$, creation $d^\star$, number operator $N$, diagonalization criterion `CommutesOffDiag` |
| [`SmallCoronasBase.lean`](Papers/arxiv_2105_14537/SmallCoronasBase.lean) | §7 (Figures 4–5), §7.1 ((7.8)) | Enumerable `DNACode`, `enumByDeg`, finite equivalence `coronaDegEquivCode`, and computable boundary-path checkers |
| [`SmallCoronasCounts.lean`](Papers/arxiv_2105_14537/SmallCoronasCounts.lean) | §7 (Figures 4–5) | Exact counts of $\mathcal{K}_m$ ($m \le 7$: `1, 1, 2, 3, 6, 12, 26`), $h^\circ(c) = 0$ ($m \le 4$), $h^1(c) = 0$ ($m \le 6$), and edge counts ($m \le 5$) |
| [`SmallCoronasM7.lean`](Papers/arxiv_2105_14537/SmallCoronasM7.lean) | §7 (Figure 5) | Characterization `hOne_eq_one_m7_iff` of the four $h^1(c) = 1$ coronas at $m = 7$ |
| [`SmallCoronas.lean`](Papers/arxiv_2105_14537/SmallCoronas.lean) | §7 (Figure 5), §7.1 ((7.8)) | Omitted Figure 5 diagrams, $m \le 6$ diagonalization, $m = 7$ counterexample, and re-exported small-corona API |
| [`FundMonotoneCoronas.lean`](Papers/arxiv_2105_14537/FundMonotoneCoronas.lean) | §8 ((8.4)–(8.11), Theorem 1, Claim) | Fundamentally monotone level sets, `fibNorm`/`iterNorm`, repaired (8.10)–(8.11) and counterexamples |
| [`CoronaExamples.lean`](Papers/arxiv_2105_14537/CoronaExamples.lean) | §8 ((8.12)–(8.20)) | Lattice norms, exponential decay, $\ell_p$/$\ell_\infty$, matrix, and linear-norm coronas |
| [`LinearNormFins.lean`](Papers/arxiv_2105_14537/LinearNormFins.lean) | §9 ((9.1)–(9.10)) | Iterated linear-norm coronas $\Phi^k c_R^{(\alpha,\beta)}$, boundary fin parameters, and exact floor formulas |
| [`LinearNormDNA.lean`](Papers/arxiv_2105_14537/LinearNormDNA.lean) | §9 (Theorem 2, Corollary) | Explicit DNA layer vector `linearLambdaVec` / `linearLambdaAllVec`, top-layer boundary example, and repaired $+1$ cardinality recursion (Corollary) |
| [`FareyPotential.lean`](Papers/arxiv_2105_14537/FareyPotential.lean) | §10 ((10.1)–(10.12)) | Edge/vertex potentials $h, H$, $\ell_p$ discrepancies $\delta_p$, Franel–Landau RH criteria, partial ideals, old-vertex spacing bounds |
| [`Equidistribution.lean`](Papers/arxiv_2105_14537/Equidistribution.lean) | §10 (Remark 10.13, (10.14)) | Mediant subdivision for zero-DNA coronas $c(n)$, strict growth and non-convergence to $0$ of $S_n = \delta_2(c(n))$ |

## Formalization Notes

This document records statement discrepancies and diagrammatic omissions verified in the compiled
source `fib.tex` of Shai Haran, *Meditations on
the Farey Fractal* (`arXiv:2105.14537v2`), together with their compiling Lean 4 counterexamples
and repaired theorems inside `Papers.arxiv_2105_14537`. All non-compiled fragments after
`\end{document}` (`fib.tex:3751–3772`) are outside scope.

1. **Summatory totient remainder exponent in Equation (1.6) (`fib.tex:273–285`,
   [`ArithmeticIntro.lean`](Papers/arxiv_2105_14537/ArithmeticIntro.lean))**:
   Using the notation `{α} = 1` unconditionally and `{α} = α` under `RiemannHypothesis`
   (`fib.tex:240–241`), Equation (1.6) writes
   $$\sum_{n=1}^R \Phi(n) = \frac{R^2}{2\zeta(2)} + O\bigl(R^{\{1/2\}} \log R\bigr).$$
   While the unconditional `{1/2} = 1` branch $O(R \log R)$ holds by Mertens's 1874 theorem
   (`Papers.arxiv_2105_14537.sum_totient_sub_div_two_mul_riemannZeta_two_isBigO`), the
   conditional `{1/2} = 1/2` bound $O(R^{1/2} \log R)$ fails unconditionally regardless of the
   Riemann Hypothesis. At every prime $p$, the remainder
   $E(R) = \sum_{n=1}^R \Phi(n) - \frac{R^2}{2\zeta(2)}$ jumps by
   $E(p) - E(p - 1) = (1 - \frac{6}{\pi^2}) p - (1 - \frac{3}{\pi^2})$
   (`Papers.arxiv_2105_14537.totient_error_prime_sub`), which is at least $p / 6$ for $p \ge 6$.
   Hence $E(R)$ is neither $o(R)$ (`Papers.arxiv_2105_14537.not_totient_error_isLittleO_id`) nor
   $O(R^{1/2} \log R)$ (`Papers.arxiv_2105_14537.not_totient_error_isBigO_sqrt_mul_log`).

2. **Continued-fraction father formula for $\ell \ge 2$ in Equation (3.16) (`fib.tex:941–967`,
   [`SternBrocotParents.lean`](Papers/arxiv_2105_14537/SternBrocotParents.lean))**:
   Because the shifted continued fraction $\ldbrack a_0, \dots, a_\ell \rdbrack$ (Equation (3.9))
   ends in $a_\ell + 1$, dropping the last entry $a_\ell$ for $\ell \ge 2$ yields
   $u = \ldbrack a_0, \dots, a_{\ell-1} \rdbrack$, whereas the father $F(v) = t_{\delta(v)}(v)$ is
   $M(u)$ rather than $u$ when $a_\ell > 1$ or $\ldbrack a_0, \dots, a_{\ell-2} \rdbrack$ when
   $a_\ell = 1$.
   - *Counterexamples*: For $v = (19, 44)$ with continued-fraction word $(2, [3, 5])$ ($\ell = 2$,
     $a_2 = 5 > 1$), $F(v) = (3, 7)$ has ratio $7/3 \ne 9/4 = \ldbrack 2, 3 \rdbrack$
     (`PosRatPair.father_counterexample_gt_one`). For $v' = (7, 16)$ with word $(2, [3, 1])$
     ($\ell = 2$, $a_2 = 1$), $F(v') = (3, 7)$ has ratio $7/3 \ne 3 = \ldbrack 2 \rdbrack$
     (`PosRatPair.father_counterexample_eq_one`).
   - *Repair*: For every $\ell \ge 2$, $F(v) = M(\ldbrack a_0, \dots, a_{\ell-1} \rdbrack)$, which
     equals $\ldbrack a_0, \dots, a_{\ell-1} - 1 \rdbrack$ if $a_{\ell-1} > 1$ and
     $\ldbrack a_0, \dots, a_{\ell-2} \rdbrack$ if $a_{\ell-1} = 1$
     (`PosRatPair.father_of_two_le_length`, `PosRatPair.toRat_father_of_two_le_length`).

3. **Swapped parenthetical tree-order condition in Remark 6.6 / Equation (6.7) (`fib.tex:1575, 1590`,
   [`Coronas.lean`](Papers/arxiv_2105_14537/Coronas.lean))**:
   In Remark 6.6 / Equation (6.7), for a positive fin $(f_{c_i}^+)$ with $c_{i'} = (c_i)_+ + n c_i$, one has
   $c_{i'} \lideal c_i$ when $n = 0$ and $c_i \lideal c_{i'}$ when $n \ge 1$ (and symmetrically in
   $(f_{c_{i'}}^-)$), whereas `fib.tex:1575` and `fib.tex:1590` swap $n = 0$ and $n \ge 1$.
   - *Counterexample & repair*: `IdealSet.remark62_treeLT_counterexample` constructs an explicit
     $\star$-set with $n = 1$ where $c_i \lideal c_{i'}$ and $\neg (c_{i'} \lideal c_i)$;
     `IdealSet.starSet_fin_cases` establishes the corrected dichotomy across both fin orientations.

4. **Omitted level-7 coronas and stray diagram marker in Figure 5 (`fib.tex:2358–2869`,
   [`SmallCoronas.lean`](Papers/arxiv_2105_14537/SmallCoronas.lean))**:
   There are $26$ coronas of degree $m = 7$ (`IdealSet.card_coronaDeg_seven`), whereas Figure 5
   renders $24$ TikZ diagrams (`6 + 4 + 2 + 2 + 4 + 6`), omitting the two coronas with DNA
   `((0), (-1, -2))` and `((0), (2, 1))` (with maximal sets $\{(3, 1), (3, 4)\}$ and
   $\{(4, 3), (1, 3)\}$, verified in `IdealSet.fig5_omitted_m7_coronas`). In addition, the sixth
   (bottom-right) diagram in the rightmost column of Figure 5
   (`fib.tex:2843–2853`, for DNA `((-5))`) includes a stray closed-point dot at `(1, 2)`
   (`\close{(\x+\s,\y+5*\s)}` at `fib.tex:2844`) copied from the fifth diagram immediately above it
   (`fib.tex:2828–2838`).

5. **Missing recursive closedness guard in Equation (7.2) (`fib.tex:2872–2882`,
   [`CoronaGraph.lean`](Papers/arxiv_2105_14537/CoronaGraph.lean))**:
   For $c \in \mathcal{K}_m$ and $c_j \in c^{\max}$, when $c_{j \mp 1}, c_{j \pm 1} \in c^{\min}$
   satisfy $c_{j \mp 1} \lideal c_{j \pm 1} \lideal c_{j \pm 2}$ and collinearity
   $c_{j \pm 1} = \frac{1}{2}(c_{j \pm 2} + c_{j \mp 1})$, removing $c_j$ drops $c_{j \pm 1}$ from
   $\Phi c$, so $c \setminus \{c_j\} \in \mathcal{K}_{m-1}$ additionally requires
   $c_{j \pm 1} \in \mathrm{cl}(\Phi c)$.
   - *Counterexample & repair*: `IdealSet.eq72_counterexample` gives an explicit corona of degree
     $m = 10$ satisfying neither unguarded clause of Equation (7.2) where
     $c \setminus \{c_j\} \notin \mathcal{K}_9$; `IdealSet.mem_closedMax_iff` proves the complete
     recursive equivalence.

6. **Off-diagonal failure of $N[c] = e_c \cdot [c]$ at $m \ge 7$ in Equation (7.8)
   (`fib.tex:2943–2960`, [`CoronaOperators.lean`](Papers/arxiv_2105_14537/CoronaOperators.lean) &
   [`SmallCoronas.lean`](Papers/arxiv_2105_14537/SmallCoronas.lean))**:
   While adding a mediant $w_i = c_i + c_{i+1}$ and removing $v \in c^{\max}$ ($v \ne w_i.\mathrm{mother}$)
   commute on $\mathcal{C}$, commuting on $\mathcal{K}$ requires
   $c \cup \{w_i\} \in \mathcal{K} \iff c \setminus \{v\} \in \mathcal{K}$ whenever
   $(c \cup \{w_i\}) \setminus \{v\} \in \mathcal{K}_m$ (`IdealSet.coronaNOp_eq_diag_iff_commutesOffDiag`).
   - *Counterexample & degree bound*: $N[c] = e_c \cdot [c]$ holds for all coronas of degree
     $m \le 6$ (`IdealSet.coronaNumberOp_eq_diag_of_le_six`), while at $m = 7$ the pair $c, c'$
     with DNA `((-1), (0, -1, 0))` and `((-1), (0, 1, 0))` has $[c'](N[c]) = -1$
     (`IdealSet.eq78_counterexample`).

7. **Pointwise monotonicity hypothesis for Equations (8.10)–(8.11) (`fib.tex:3108–3152`,
   [`FundMonotoneCoronas.lean`](Papers/arxiv_2105_14537/FundMonotoneCoronas.lean))**:
   For arbitrary fundamentally monotone maps $f : \underline{\mathbb{Q}}^+ \to \mathbb{R}$,
   `isCorona_fundIdeal` (Theorem 1) holds unconditionally via the recursive norm `iterNorm`.
   For $n \ge 1$, the mother–father equality in Equation (8.10) and the recurrence in Equation (8.11)
   drop cross-terms that require pointwise monotonicity (`IsPointwiseMonotone f`, satisfied by all
   explicit norms in Equations (8.12)–(8.20)).
   - *Counterexamples & repair*: Under mere fundamental monotonicity,
     `eq90_mother_father_counterexample` refutes the mother–father equality of Equation (8.10) at
     $v = (1, 2), n = 1$, and `eq91_counterexample` constructs a map with finite sublevel sets where
     $\Phi^2 c(|\cdot| \le 5) \ne c(|\cdot|_2 \le 5)$ (missing $(1, 1)$). Under
     `IsPointwiseMonotone f`, `fibNorm_eq_mother_father_of_pointwiseMono`,
     `fibNorm_succ_of_pointwiseMono`, `iterNorm_eq_fibNorm_of_pointwiseMono`, and
     `iterate_phiCorona_fundCorona_of_pointwiseMono` prove Equations (8.10)–(8.11) for all
     $n \ge 0$.

8. **Top-layer boundary condition and $+1$ cardinality term in Theorem 2 &
   Corollary (unnumbered) (`fib.tex:3406–3498`, [`LinearNormDNA.lean`](Papers/arxiv_2105_14537/LinearNormDNA.lean))**:
   - In Theorem 2, $\Phi^{n-1} c_R^{(\alpha,\beta)} = \Phi^n c_R^{(\alpha,\beta)} \circ \lambda_R^n$
     requires $\Phi^{n-1} c_R^{(\alpha,\beta)} \ne \emptyset$, and the two-floor formulas from
     Equations (9.6)–(9.7) require $\Phi^n c_R^{(\alpha,\beta)} \ne \emptyset$ ($m \ge 2$,
     ensuring $k_0 > 0$). When $\Phi^n c_R^{(\alpha,\beta)} = \emptyset$ ($m = 1$) while
     $\Phi^{n-1} c_R^{(\alpha,\beta)} \ne \emptyset$, `thm111_topLayer_counterexample` shows at
     $\alpha = 1$, $\beta = 4$, $n = 1$, $R = 6$ that $\lambda_6^1 = (-1)$ while the two-floor
     formula gives $-2$. `linearLambdaVec` / `dnaLayer_eq_linearLambdaVec` proves the printed theorem
     for $\Phi^n c_R^{(\alpha,\beta)} \ne \emptyset$, and `linearLambdaAllVec` /
     `dnaLayer_eq_linearLambdaAllVec` extends it using the single-floor extreme-fin formula to all
     nonempty $\Phi^{n-1} c_R^{(\alpha,\beta)}$.
   - In the unnumbered Corollary following Theorem 2, substituting $m(c) = \#c + 1$ into $m(b \circ \nu) = 2m(b) + |\nu|$ yields
     $\#(b \circ \nu) = 2 \cdot \#b + 1 + |\nu|$, omitting $+1$ from the root mediant. At
     $\alpha = \beta = n = 1$, $R = 5$, all three iterates $\Phi^0, \Phi^1, \Phi^2$ are nonempty,
     $\#c_5^{(1,1)} = 9$, and the printed right-hand side evaluates to $8$ (`cor112_counterexample`).
     The repaired identity `#(Φ^{n-1} c_R^{(α,β)}) = cor112PrintedRHS α β R n + 1` is proved in
     `card_linearCoronaIter_pred`.

9. **Fibonacci index shift in Equations (9.12)–(9.13) and $(\star)_{n,m}$ (`fib.tex:3512–3542`,
   [`Zeckendorf.lean`](Papers/arxiv_2105_14537/Zeckendorf.lean))**:
   Equation (8.9) sets $a_1 = a_2 = 1$, and Equation (9.12) defines $\varphi^n := a_{1+n}$
   (`fibUnshifted`), repeating $\varphi^0 = \varphi^1 = 1$. Under $\varphi^n = a_{1+n}$, uniqueness of
   non-consecutive expansions fails at $R = 1$ (`[0]` and `[1]` both sum to $1$,
   `fibUnshifted_nonunique_one` and `not_existsUnique_fibUnshifted_one`), and the diagonal odd law
   $(\star)_{1,1}$ gives $1 \cdot 1 \ne 2 + 1$ (`fibUnshifted_mul_one_one_ne`). Shifting by one index
   to the canonical Zeckendorf basis $\tilde{\varphi}^n := a_{2+n} = F_{n+2}$ (`fibBasis`, starting
   $1, 2, 3, 5, \dots$) validates both unique non-consecutive expansion (`existsUnique_zeckendorfExpRep`,
   `zeckendorfExpEquiv`) and all branches of $(\star)_{n,m}$ (`zeckendorfExpSum_fibMulZeckendorfList`).

10. **Off-by-one shift in the $v = \underline{0}$ spacing example (`fib.tex:3720–3722`,
    [`FareyPotential.lean`](Papers/arxiv_2105_14537/FareyPotential.lean))**:
    For $v = \underline{0} = (1, 0) = c_0$ in
    $c_R = \{(x, y) \in \underline{\mathbb{Q}}^+ \mid x + y \le R\}$, `fib.tex:3720–3722` writes
    $c_1 = (R, 1)$, $c_2 = (R - 1, 1)$, $|H(c_1) - H(c_0)| = \frac{1}{R + 1}$, and
    $|H(c_2) - H(c_1)| = \frac{1}{R} - \frac{1}{R + 1} = \frac{1}{R(R + 1)}$. However,
    $|(R, 1)|_1 = R + 1 > R$, so $(R, 1) \notin c_R$ for all $R \ge 1$
    (`not_mem_posRatBoundedIdeal_R_one`).
    - *Repair*: For $R \ge 2$, the first positive vertex is $c_1 = (R - 1, 1)$ with gap
      $|H(c_1) - H(c_0)| = \frac{1}{R}$ (`posRatBoundedIdeal_vertex_one`), and for $R \ge 3$ the
      second positive vertex is $c_2 = (R - 2, 1)$ with gap
      $|H(c_2) - H(c_1)| = \frac{1}{R - 1} - \frac{1}{R} = \frac{1}{(R - 1)R}$
      (`posRatBoundedIdeal_vertex_two`).
