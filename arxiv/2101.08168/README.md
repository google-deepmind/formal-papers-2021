# Formalization of `arxiv-2101.08168`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of:

> Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration for linear ill-posed
> problems*, `arXiv:2101.08168v1` (`mainnest.tex`).

## Formalization Notes

Formalization of Stefan Kindermann, *Optimal-order convergence of Nesterov acceleration for linear
ill-posed problems* (`arXiv:2101.08168v1`, `mainnest.tex`) recorded
four statement or indexing/typographical discrepancies in `arXiv:2101.08168v1`, each paired below
with its exact compiled source location, an explanation and machine-checked Lean 4 counterexample,
and the amended statement in `namespace Papers.arxiv_2101_08168`. A separate final section
records neutral `k ≥ 1` indexing-domain notes that are not treated as differences from the source text.

---

### 1. Converse Direction of the General Orthogonal-Polynomial Representation (Theorem 2, `arXiv:2101.08168v1`)

- **Source location**: `mainnest.tex` (`arXiv:2101.08168v1`),
  Theorem 2 (Eqs. (9)–(11)), lines 322–325 and 351–353.
- **Discrepancy & counterexample**: Theorem 2 states that given any sequence of orthogonal
  polynomials defined by the symmetric three-term recurrence
  $P_0(x) = 1$, $P_1(x) = c_0 x$, $P_{k+1}(x) = c_k x P_k(x) - d_k P_{k-1}(x)$, there exists a
  momentum sequence $\alpha_k$ defined by Eq. (11) realizing
  $r_k(\lambda) = (1 - \lambda)^{k/2} P_k(\sqrt{1 - \lambda}) / P_k(1)$. When the orthogonality
  interval strictly contains $[-1, 1]$, however, $P_n(1)$ can vanish. Taking $c_n = d_n = 1$
  identically yields the rescaled Chebyshev polynomials of the second kind $P_n(x) = U_n(x / 2)$,
  which are strictly orthogonal on $[-2, 2]$ against $\sqrt{4 - x^2}\,\mathrm{d}x$ with squared
  norm $2\pi > 0$ for all $n \in \mathbb{N}$. At $n = 2$, $P_2(1) = 1^2 - 1 = 0$, so:
  - $(c_1 c_0) / d_1 = 1$, whereas $1 + 1 / \alpha_1 = 1$ has no solution $\alpha_1 \neq 0$;
  - the residual ratio divides by $P_2(1) = 0$; and
  - even after clearing $P_2(1)$, the relation $P_2(1) r_2(3/4) = (1 - 3/4) P_2(1/2)$ reads
    $0 = -3/16 \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2101_08168.counterexample_genOrthogonalPoly_converse`
  (`Papers/arxiv_2101_08168/OrthogonalSchedules.lean`).
- **Formalized statement**: `Papers.arxiv_2101_08168.exists_nesterovAlpha_of_genOrthogonalPoly`
  (`Papers/arxiv_2101_08168/OrthogonalSchedules.lean`), which includes the non-vanishing condition
  `∀ n, (genOrthogonalPoly c d n).eval 1 ≠ 0` (alongside `∀ n, c n ≠ 0` and `∀ k, 1 ≤ k → d k ≠ 0`)
  and constructs $\alpha_k$ satisfying Eq. (11) and Eq. (9).

---

### 2. Brakhage $\nu$-Method Coefficient Indexing and Step Range (Eq. (4), `arXiv:2101.08168v1`)

- **Source location**: `mainnest.tex` (`arXiv:2101.08168v1`),
  Section 2, lines 185, 191, and 195–200.
- **Discrepancy & counterexample**: For the update $k \to k + 1$, lines 195–200 write for $k > 1$:
  $$\mu_{k+1} = \frac{(k-1)(2k-2)(2k+2\nu-1)}{(k+2\nu-1)(2k+4\nu-1)(2k+2\nu-3)}, \qquad
    \omega_{k+1} = 4 \frac{(2k+2\nu-1)(k+\nu-1)}{(k+2\nu-1)(2k+4\nu-1)}.$$
  Compared with Brakhage `[Br87]` and Hanke `[Ha91]`, these displayed formulas have three indexing
  or typographical discrepancies:
  - the factors use $k$ in place of the target step index $n = k + 1$;
  - $(2k - 2)$ appears in place of $(2(k+1) - 3) = (2k - 1)$ in the second numerator factor of
    $\mu_{k+1}$;
  - restricting to $k > 1$ omits step $k = 1$ ($n = 2$), which follows the same formula at $n = 2$.
  Evaluating at $\nu = 1/2$ and $k = 2$ (satisfying $k > 1$) from the exact residuals
  $r_1^{(1/2)}(1) = -1/3$ and $r_2^{(1/2)}(1) = 1/5$ via the literal displayed formulas gives
  $\mu^{\mathrm{src}}_3 = 2/5$, $\omega^{\mathrm{src}}_3 = 12/5$, and
  $r_3^{\mathrm{src}}(1) = -1/15$, whereas the normalized Gegenbauer residual is
  $C_6^{(1)}(0) / C_6^{(1)}(1) = -1/7 \neq -1/15$.
- **Lean counterexample**: `Papers.arxiv_2101_08168.counterexample_brakhage_source_formula`
  (`Papers/arxiv_2101_08168/BrakhageNuMethod.lean`), using
  `Papers.arxiv_2101_08168.brakhageMuStepSource` and
  `Papers.arxiv_2101_08168.brakhageOmegaStepSource`.
- **Amended theorems**: `Papers.arxiv_2101_08168.brakhageMu` and
  `Papers.arxiv_2101_08168.brakhageOmega` indexed by target step $n \ge 2$ with numerator factor
  $(2n - 3)$, together with `Papers.arxiv_2101_08168.semiiterativePoly_brakhage_comp_one_sub_X_sq`
  and `Papers.arxiv_2101_08168.eval_brakhagePoly_eq_gegenbauer`
  (`Papers/arxiv_2101_08168/BrakhageNuMethod.lean`) for all $k \in \mathbb{N}$ and $\nu > 0$.

---

### 3. Theorem 4 One-Sided $O(\cdot)$ A Priori Stopping Order & Proof Misprints (Theorem 4, `arXiv:2101.08168v1`)

- **Source location**: `mainnest.tex` (`arXiv:2101.08168v1`),
  Section 3.2, Theorem 4 (Eq. (19)), lines 601, 609, 634, and 638.
- **Discrepancy & counterexample**: Theorem 4 states $k(\delta) = O(\delta^{-1/(2\mu+1)})$ (Item 1)
  and $k(\delta) = O(\delta^{-1/(\mu + (\beta+1)/4 + 1)})$ (Item 2), which literally specifies only
  an upper bound $k(\delta) \le c_2 \delta^{-p}$, whereas line 641 balances $k\delta$ against
  $C k^{-q}$ and therefore also uses a matching lower bound $c_1 \delta^{-p} \le k(\delta)$
  ($c_1 > 0$). Under a one-sided upper bound alone, on $X = Y = \ell^2(\mathbb{N}, \mathbb{R})$ with
  the compact non-closed-range diagonal operator $A = \mathrm{diag}(1 / (2(n + 1)))$
  ($\|A^\dagger A\| = 1/4 < 1$), $\beta = 3$, $\mu = 1/2$ ($\mu \le (\beta + 1)/4 = 1$),
  $\omega = e_0 \neq 0$, minimum-norm solution $x^\dagger = (A^\dagger A)^{1/2} \omega = \frac{1}{2} e_0$,
  $y = A x^\dagger = \frac{1}{4} e_0$, exact noise $y^\delta(\delta) = y + \delta e_0$ satisfying
  $\|A x^\dagger - y^\delta(\delta)\| = \delta$ for all $\delta > 0$, and positive stopping index
  $k(\delta) = 1 \le 1 \cdot \delta^{-1/2}$ (for $0 < \delta < 1$), every standing and Theorem 4
  Item 1 hypothesis holds while $(x_1^\delta - x^\dagger)_0 = \delta / 2 - 3 / 8 \to -3 / 8 \neq 0$,
  refuting $O(\delta^{1/2})$. (In addition, line 634 writes $\|x_k^\delta - x_k^\delta\|$ for
  $\|x_k^\delta - x_k\|$, and line 638 omits the factor $\sqrt{2}$ in the stability term $k \delta$.)
- **Lean counterexample**: `Papers.arxiv_2101_08168.counterexample_apriori_rate_one_sided`
  (`Papers/arxiv_2101_08168/NumericalExamples.lean`).
- **Amended theorems**: `Papers.arxiv_2101_08168.apriori_rate_optimal` and
  `Papers.arxiv_2101_08168.apriori_rate_suboptimal` (`ConvergenceAndRates.lean`), stated with
  two-sided order bounds $c_1 \delta^{-p} \le k(\delta) \le c_2 \delta^{-p}$ ($0 < c_1, c_2$) and
  paired with the ceiling schedule witness
  `Papers.arxiv_2101_08168.eventually_ceil_rpow_neg_bounds`.

---

### 4. Theorem 5 Discrepancy Stopping Order, Lower-Bound Index, and Operator Norm (Theorem 5, `arXiv:2101.08168v1`)

- **Source location**: `mainnest.tex` (`arXiv:2101.08168v1`),
  Section 3.3, Theorem 5, lines 667 (norm `< 1`), 675 (reference to
  Eq. (19)), and 697–698 (lower bound at $k = k(\delta)$).
- **Discrepancy & counterexamples**:
  - **Item 1 stopping-order reference (line 675)**: Theorem 5 Item 1 states that in the optimal
    regime $\mu + 1/2 \le (\beta + 1)/4$, the discrepancy stopping index has the order of
    Eq. (19) ($\delta^{-1/(\mu + (\beta+1)/4 + 1)}$, line 609) rather than
    $\delta^{-1/(2\mu + 1)}$ (line 601). In the strictly optimal case $\mu = 1/2$, $\beta = 7$
    ($\mu + 1/2 = 1 < 2 = (\beta+1)/4$), $1/(2\mu + 1) = 1/2 > 2/7 = 1/(\mu + (\beta+1)/4 + 1)$.
    Taking the compact non-closed-range diagonal operator $A = \mathrm{diag}(1/(2(n+1)))$ on
    $\ell^2(\mathbb{N}, \mathbb{R})$ (so $\|A^\dagger A\| = 1/4 < 1$), $\omega_n = (n+1)^{-1} \neq 0$,
    nonzero minimum-norm solution $x^\dagger = (A^\dagger A)^{1/2}\omega$, $y = A x^\dagger$,
    exact noise $y^\delta(\delta) = y + \delta e_0$ satisfying
    $\|A x^\dagger - y^\delta(\delta)\| = \delta$ for all $\delta > 0$, and $\tau = 2$, the $k$-th
    coordinate of the exact residual satisfies $|y_k - (A x_k(y))_k| \le 3\delta$ and
    $r_k(d_k^2) \ge 1 - d_k^2 k^2 \ge 3/4$, so $y_k = \frac{1}{4(k+1)^3}$ forces
    $k(\delta) \ge c\,\delta^{-1/3}$ as $\delta \to 0^+$, exceeding every $C\,\delta^{-2/7}$ bound.
  - **Proof lower-bound index (lines 697–698)**: The proof writes
    $\tau\delta \le \delta + \|(A^* A)^{\frac{1}{2}+\mu} r_k(A^* A)\omega\|$ *for $k = k(\delta)$*,
    where the stopping condition $\|A x_{k(\delta)}^\delta - y^\delta\| \le \tau\delta$ already
    holds; the lower bound holds at the preceding index $k(\delta) - 1$ when $1 \le k(\delta)$. On
    $\ell^2(\mathbb{N}, \mathbb{R})$ with the compact non-closed-range diagonal operator
    $A = \mathrm{diag}(d_n)$ where $d_0 = \sqrt{7 / 8}$ and $d_n = 1 / (2(n + 1))$ for $n \ge 1$
    (so $\|A^\dagger A\| = 7 / 8 < 1$), $\beta = 7$, $\mu = 1/2$, $\tau = 2$, $\delta = 1/4$,
    $\omega = e_0 \neq 0$, minimum-norm solution $x^\dagger = (A^\dagger A)^{1/2}\omega \neq 0$,
    $y = A x^\dagger = \frac{7}{8} e_0$, and $y^\delta = y - \frac{1}{4} e_0 = \frac{5}{8} e_0$
    (so $\|A x^\dagger - y^\delta\| = 1/4 = \delta$), we have $k(\delta) = 1$
    ($\|y^\delta\| = 5/8 > 1/2$ while $\|A x_1^\delta - y^\delta\| = 5/64 \le 1/2$) and
    $\|(A^\dagger A)^1 r_1(A^\dagger A)\omega\| = 7/64 < 1/4 = (\tau - 1)\delta$ at $k = k(\delta)$.
  - **Operator-norm boundary `‖A^* A‖ < 1` vs `≤ 1` (line 667)**: Theorem 5 assumes $\|A^* A\| < 1$,
    whereas its proof and Section 4 Example 1 (`diagEx1Op`, where $\|A^\dagger A\| = 1$) only use
    $\|A^* A\| \le 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2101_08168.counterexample_discrepancy_item_one_stopor`
    (`Papers/arxiv_2101_08168/NumericalExamples.lean`).
  - `Papers.arxiv_2101_08168.not_discrepancy_lower_at_stop`
    (`Papers/arxiv_2101_08168/NumericalExamples.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2101_08168.discrepancy_rate_optimal` proves
    `k(δ) ≤ Ck δ ^ (-(1 / (2 * μ + 1)))` and the optimal error rate under `‖A† ∘L A‖ ≤ 1`, and
    `Papers.arxiv_2101_08168.discrepancy_rate_suboptimal` likewise holds under `‖A† ∘L A‖ ≤ 1`
    (`DiscrepancyPrinciple.lean`), while
    `Papers.arxiv_2101_08168.norm_adjoint_comp_self_diagEx1Op` (`NumericalExamples.lean`)
    verifies `‖diagEx1Op† ∘L diagEx1Op‖ = 1` for Section 4 Example 1.
  - `Papers.arxiv_2101_08168.discrepancyStop_lower_bound` proves the strict lower bound at the
    preceding index $k(\delta) - 1$ whenever $1 \le k(\delta)$ (`DiscrepancyPrinciple.lean`).

---

### Boundary & Domain Notes

The following standard positive-index domain conditions (`1 ≤ k`) reflect tacit indexing conventions
for iteration counts and negative powers rather than mathematical discrepancies in `arXiv:2101.08168v1`:

- **Proposition 1 (Eq. (16), lines 504–505)**: Both individual stability bounds
  $\|x_k^\delta - x_k\| \le \sqrt{2}\sqrt{(k - 1)^2 + \frac{k + 1}{2}}\,\delta$
  (`Papers.arxiv_2101_08168.norm_sub_nesterovIterate_le_tight`) and
  $\|x_k^\delta - x_k\| \le \sqrt{2}\,k\,\delta$
  (`Papers.arxiv_2101_08168.norm_sub_nesterovIterate_le`) hold for all $k \in \mathbb{N}$ (since
  $x_0^\delta = x_0 = 0$), while the middle-to-right comparison between the two upper bounds holds
  for $1 \le k$ (`Papers.arxiv_2101_08168.norm_sub_nesterovIterate_chain`, with $k = 0$ boundary
  sharpness recorded in `Papers.arxiv_2101_08168.not_norm_sub_nesterovIterate_chain_zero`).
- **Proposition 2 & semi-saturation scalar bounds (Eq. (17), line 571; Eq. (20),
  lines 621–629)**: Because $k^{-p}$ ($p > 0$) has positive-degree domain $1 \le k$,
  `Papers.arxiv_2101_08168.abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt`,
  `Papers.arxiv_2101_08168.abs_rpow_mul_eval_nesterovResidualPoly_le_optimal`, and
  `Papers.arxiv_2101_08168.abs_rpow_mul_eval_nesterovResidualPoly_le_suboptimal` take `1 ≤ k`
  (alongside the shifted $k + 1$ form
  `Papers.arxiv_2101_08168.abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_add_one` for
  all $k \in \mathbb{N}$, with $k = 0$ sharpness recorded in
  `Polynomial.not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_natCast_zero`,
  `Papers.arxiv_2101_08168.not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_zero`,
  and `Papers.arxiv_2101_08168.not_abs_rpow_mul_eval_nesterovResidualPoly_le_zero`).

## Source & Attribution

- **Title**: *Optimal-order convergence of Nesterov acceleration for linear ill-posed problems*
- **Author(s)**: Stefan Kindermann
- **Copyright**: Copyright © 2021 Stefan Kindermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.08168 (`arXiv:2101.08168v1`); DOI: https://doi.org/10.1088/1361-6420/abf5bc; Inverse Problems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2101_08168` and its companion `PaperLib` leaf module
`PaperLib.Analysis.OrthogonalPolynomials.GegenbauerDecay` depends solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Zero `megatheorem` axioms, zero open conjectures,
and zero `sorry`/`axiom`/`admit`/`native_decide` are used anywhere in the formalization.

In particular, Proposition 2 (Eq. (17), Bernstein–Sonin–Pólya decay inequality for
normalized classical Gegenbauer polynomials across all real parameters $\lambda > 0$ and degrees
$n \ge 1$) is proved from first principles via Sturm–Liouville / Liouville normal form and
Sonin–Pólya energy monotonicity in `PaperLib/Analysis/OrthogonalPolynomials/GegenbauerDecay.lean`.

In Section 4 (`NumericalExamples.lean`), Example 1 (`diagEx1Op` on `EuclideanSpace ℝ (Fin 1000)`)
is formalized in full together with its unit operator-norm equality, fractional source
representation, and optimal/suboptimal discrepancy and oracle-stopping rates; for the numerical
benchmarks from `[Ne17]` Examples 5.1–5.3, `neubauer_examples_regime_checks` proves the smoothness
regime inequalities (`μ ∈ {1/8, 5/8, 17/8}`) and corresponding abstract Hilbert-space Theorem 5
convergence rates (rather than a 1D boundary-value-problem finite-element discretization), while
Figures 1–3 and Tables 1–2 in `mainnest.tex` are empirical benchmark plots and tables.

## Module Index

### Reusable Orthogonal-Polynomial Prerequisite (`PaperLib/`)

| Module | Summary |
|:--- |:--- |
| `PaperLib/Analysis/OrthogonalPolynomials/GegenbauerDecay.lean` | Bernstein–Sonin–Pólya uniform pointwise decay inequality for `Polynomial.gegenbauerPoly ℝ lam n` for all real `0 < lam`, closed-interval trigonometric/Cartesian/square-root forms, non-half-integer witness `lam = 1/4`, and sharpness witnesses (`n = 0`, `lam = 0`). |

### Paper Modules (`Papers/arxiv-2101.08168/`, `namespace Papers.arxiv_2101_08168`)

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv-2101.08168.lean` | Umbrella `module` re-exporting all seven paper modules. |
| `Papers/arxiv_2101_08168/ResidualPolynomials.lean` | Momentum schedule `nesterovAlpha`, residual & filter polynomials, Gegenbauer/Legendre/Chebyshev representations (Theorem 1), $\beta \to -1^+$ continuity (Remark 1), and Markov-inequality scalar estimates. |
| `Papers/arxiv_2101_08168/OrthogonalSchedules.lean` | General three-term orthogonal polynomial schedules with constructive Favard functional (Theorem 2), converse counterexample (`c = d = 1`) and sharp repaired converse, and FISTA and physicists' Hermite schedules. |
| `Papers/arxiv_2101_08168/BrakhageNuMethod.lean` | Two-step semiiterative residual/filter polynomials and Hilbert-space CFC identities, Brakhage $\nu$-method coefficients and Gegenbauer representation, pointwise contractivity and weighted decay, and the source coefficient indexing counterexample. |
| `Papers/arxiv_2101_08168/NesterovIteration.lean` | General `[RCLike 𝕜]` Hilbert-space Nesterov iteration (no finite-dimensional restriction), minimum-norm solutions, operator residual/filter identities, Remark 1 continuity, Proposition 1 data-error stability bounds, Theorem 3 strong convergence without source conditions, and an infinite-dimensional non-closed-range $\ell^2(\mathbb{N}, \mathbb{C})$ witness. |
| `Papers/arxiv_2101_08168/ConvergenceAndRates.lean` | Proposition 2 weighted Gegenbauer decay (`1 ≤ k` + $k = 0$ sharpness), Landweber weighted decay, scalar and operator semi-saturation bounds, Theorem 4 optimal/suboptimal a priori rates under two-sided stopping order, and ceiling schedule witness. |
| `Papers/arxiv_2101_08168/DiscrepancyPrinciple.lean` | Discrepancy principle stopping rule (`Nat.find`) and finite termination, spectral interpolation `[Ne17, (4.3)]`, exact-data little-$o$ estimate `[Ne17, (4.4)]`, stopping lower bound at `k(δ) - 1`, Theorem 5 optimal/suboptimal rates (under `‖A† ∘L A‖ ≤ 1`), and Remark 2 parameter thresholds. |
| `Papers/arxiv_2101_08168/NumericalExamples.lean` | Oracle stopping `IsOracleStop`, infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ exact-noise counterexamples for Theorem 4 (`counterexample_apriori_rate_one_sided`) and Theorem 5 (`not_discrepancy_lower_at_stop` and `counterexample_discrepancy_item_one_stopor`), Section 4 Example 1 (`diagEx1Op` on `EuclideanSpace ℝ (Fin 1000)`), `[Ne17]` Examples 5.1–5.3 regime and abstract-operator rate checks, and a joint non-closed-range $\ell^2(\mathbb{N}, \mathbb{R})$ witness for Theorems 3–5. |
| `## Formalization Notes` | Documentation of statement and indexing discrepancies in `arXiv:2101.08168v1` with machine-checked counterexamples and amended statements, plus boundary/domain notes. |

## Source Correspondence

All paper declarations below live in `namespace Papers.arxiv_2101_08168`:

| Source item (`mainnest.tex`, `arXiv:2101.08168v1`) | Primary Lean declaration(s) in `Papers.arxiv_2101_08168` |
|:--- |:--- |
| Eq. (1)–(2) | `nesterovAlpha`, `nesterovIterate`, `nesterovExtrapolate`, `IsMinNormSolution` |
| Eq. (3), filter & Landweber | `nesterovResidualPoly`, `nesterovFilterPoly`, `nesterovResidualPoly_const_zero`, `sub_apply_nesterovIterate_eq_aeval`, `nesterovIterate_eq_aeval_filter`, `nesterovIterate_const_zero_succ` |
| Eq. (4) & Brakhage `[Br87]` | `semiiterativePoly`, `brakhageMu`, `brakhageOmega`, `eval_brakhagePoly_eq_gegenbauer`, `abs_rpow_mul_eval_brakhagePoly_le`, `brakhageIterate`, `counterexample_brakhage_source_formula` |
| Theorem 1, Eq. (5)–(8) | `nesterovResidualPoly_comp_one_sub_X_sq_eq_gegenbauer`, `eval_nesterovResidualPoly_eq_gegenbauer` |
| Remark 1 (Legendre, Chebyshev II/I, $\beta \to -1^+$) | `eval_nesterovResidualPoly_zero_eq_legendre`, `eval_nesterovResidualPoly_one_eq_chebyshevU`, `eval_nesterovResidualPoly_neg_one_eq_chebyshevT`, `tendsto_eval_nesterovResidualPoly_neg_one`, `tendsto_nesterovIterate_neg_one` |
| Theorem 2, Eq. (9)–(11) | `genOrthogonalPoly`, `favardFunctional`, `exists_genOrthogonalPoly_of_pos`, `counterexample_genOrthogonalPoly_converse`, `exists_nesterovAlpha_of_genOrthogonalPoly` |
| Section 2 FISTA & Hermite illustrations | `fistaSeq`, `fistaAlpha`, `fistaC_mul_div_fistaD`, `hermiteNesterovAlpha`, `hermiteNesterovAlpha_eq_div_eval_one`, `eval_nesterovResidualPoly_hermite` |
| Eq. (12) & Eq. (13)–(15) | `abs_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_one`, `abs_eval_nesterovResidualPoly_le_one`, `tendsto_eval_nesterovResidualPoly_nhds_zero` |
| Proposition 1, Eq. (16) | `mul_sq_eval_nesterovFilterPoly_le_tight`, `norm_sub_nesterovIterate_le_tight`, `norm_sub_nesterovIterate_le`, `norm_sub_nesterovIterate_chain`, `not_norm_sub_nesterovIterate_chain_zero` |
| Theorem 3 | `tendsto_nesterovIterate_exact`, `tendsto_nesterovIterate_of_apriori`, `exists_nesterovIterate_apriori_witness_l2` |
| Proposition 2, Eq. (17)–(18), Eq. (20) | `abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_of_neg_one_lt`, `abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_add_one`, `not_abs_rpow_mul_gegenbauerPoly_sqrt_one_sub_div_eval_one_le_zero`, `abs_rpow_mul_one_sub_pow_le`, `abs_rpow_mul_eval_nesterovResidualPoly_le_optimal`, `abs_rpow_mul_eval_nesterovResidualPoly_le_suboptimal`, `not_abs_rpow_mul_eval_nesterovResidualPoly_le_zero` |
| Theorem 4, Eq. (19) | `apriori_rate_optimal`, `apriori_rate_suboptimal`, `eventually_ceil_rpow_neg_bounds`, `counterexample_apriori_rate_one_sided` |
| Discrepancy principle Eq. (21) & `[Ne17, (4.3)]`–`(4.4)` | `discrepancyStop`, `discrepancyStop_terminates`, `discrepancyStop_spec`, `norm_nesterovIterate_apply_sub_le_interp`, `tendsto_norm_nesterovIterate_exact_discrepancy_div_nhds_zero`, `discrepancyStop_lower_bound` |
| Theorem 5 & Remark 2 | `discrepancy_rate_optimal`, `discrepancy_rate_suboptimal`, `apriori_rate_optimal_of_beta_ge`, `discrepancy_rate_optimal_of_beta_ge`, `discrepancy_rate_suboptimal_of_beta_le`, `not_discrepancy_lower_at_stop`, `counterexample_discrepancy_item_one_stopor` |
| Section 4 Example 1, `[Ne17]` Examples 5.1–5.3 & joint witness | `IsOracleStop`, `diagEx1Op`, `norm_adjoint_comp_self_diagEx1Op`, `diagEx1Sol_eq_rpow`, `diagEx1Op_discrepancy_optimal_beta_four`, `diagEx1Op_suboptimal_beta_zero_and_neg_half`, `neubauer_examples_regime_checks`, `exists_nesterov_joint_witness_l2` |

## Formalization Notes & Domain Notes

Four statement/indexing discrepancies in `arXiv:2101.08168v1` (plus neutral boundary/domain notes
for `k ≥ 1`) are documented with machine-checked counterexamples and amended formulations in
`## Formalization Notes`:
1. Theorem 2 converse missing `∀ n, P_n(1) ≠ 0` (`counterexample_genOrthogonalPoly_converse`).
2. Brakhage $\nu$-method step-index shift, `(2k-2)` factor, and `k > 1` range (`counterexample_brakhage_source_formula`).
3. Theorem 4 one-sided `O` stopping-rule hypothesis & proof misprints (`counterexample_apriori_rate_one_sided`).
4. Theorem 5 Item 1 stopping-order reference Eq. (19) (`counterexample_discrepancy_item_one_stopor`), lower-bound index `k(δ)` vs `k(δ) - 1` (`not_discrepancy_lower_at_stop`), and `‖A† ∘L A‖ < 1` generalized to `≤ 1` (`norm_adjoint_comp_self_diagEx1Op`).
