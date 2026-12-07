# Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2107.09340v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or conditional hypotheses.

## Formalization Notes

Source: Patrick Mehlitz and Gerd Wachsmuth, *Subdifferentiation of Nonconvex Sparsity-Promoting
Functionals on Lebesgue Spaces*, `arXiv:2107.09340v1`
(`SubdifferentialsSparsity.tex`).

Two minor statement discrepancies in `arXiv:2107.09340v1` were identified during formalization;
neither affects the main subdifferential characterization theorems of the paper. Each is
accompanied below by a compiling Lean counterexample on canonical carriers satisfying the standing
and local hypotheses of the paper, together with the sharp amended statement proved in Lean.

---

### 1. Lemma 2.9 (`SubdifferentialsSparsity.tex`, lines 735–776): Limit of $\gamma_C$ as $C \searrow 0$

#### Source statement

In `arXiv:2107.09340v1` (`SubdifferentialsSparsity.tex`, lines 735–751), Lemma 2.9 assumes that
$g \colon [0, \infty) \to [0, \infty)$ is monotonically increasing and not identically $0$, fixes
$\alpha > 0$, establishes for every $C > 0$ the existence and uniqueness of $\gamma_C > 0$ such
that
$$
\lim_{\gamma \nearrow \gamma_C} g(\gamma) \le \frac{C}{\gamma_C^\alpha} \le \lim_{\gamma \searrow \gamma_C} g(\gamma),
$$
and concludes on line 750:

> *"If $C \searrow 0$ we have $\gamma_C \searrow 0$."*

#### Note

In the proof (`SubdifferentialsSparsity.tex`, lines 768–775), for arbitrary $\varepsilon > 0$ one
chooses $C > 0$ satisfying $C \le \varepsilon^\alpha g(\varepsilon)$ to infer $\gamma_C \le
\varepsilon$. Such a positive $C$ exists only when $g(\varepsilon) > 0$. If $g$ vanishes on a
nondegenerate interval $[0, \delta]$ with $\delta > 0$, then $g(\gamma) = 0 < C \gamma^{-\alpha}$
for every $\gamma \in (0, \delta]$ and every $C > 0$, so $\gamma_C \ge \delta$ for all $C > 0$ and
$\gamma_C$ converges to $\inf\{t > 0 \mid g(t) > 0\} \ge \delta > 0$ rather than $0$.

In particular, when Lemma 2.9 is applied in the proof of Theorem 2.10
to the sublevel distribution function $g(\gamma) := \lambda(\{0 < \lvert \bar u \rvert < \gamma\})$
of an order-$s$ slowly decreasing function $\bar u \in L^s((0, 1))$ that is bounded away from $0$
(for instance $\bar u \equiv 1 \in L^2((0, 1))$), $g$ vanishes on $[0, 1]$ and $\gamma_C = 1$ for
every $C \in (0, 1)$.

#### Lean counterexamples and amended statements

- **Counterexamples**:
  - `Papers.arxiv_2107_09340.counterexample_ivt_tendsto_zero` (`SlowlyDecreasing.lean`): for
    $g = \mathbf{1}_{(1, \infty)}$ and arbitrary $\alpha > 0$, `ivtRoot g α C = 1` for all
    $C \in (0, 1)$, so `ivtRoot g α C` does not converge to $0$ as $C \searrow 0$.
  - `Papers.arxiv_2107_09340.counterexample_ivt_from_const_lp`
    (`SlowlyDecreasingExamples.lean`): on $\Omega = (0, 1)$ with restricted Lebesgue measure
    $\mu_0$ and $s = 2$, the constant-$1$ function $\bar u \in L^2(\mu_0)$ satisfies
    `IsSlowlyDecreasing μ₀ uBar`, its distribution function
    $g(t) = \mu_0(\{x \mid 0 < \lvert \bar u(x) \rvert < t\})$ is monotone, nonnegative, and not
    identically zero on $[0, \infty)$, and `ivtRoot g 2 C = 1` for every $C \in (0, 1)$, so
    $\gamma_C \not\to 0$ as $C \searrow 0$.
- **Amended statements**:
  - `Papers.arxiv_2107_09340.tendsto_ivtRoot_nhdsGT_zero` (`SlowlyDecreasing.lean`): for every
    monotone nonnegative $g$ not identically $0$ on $[0, \infty)$ and $\alpha > 0$,
    `ivtRoot g α C` converges as $C \to 0^+$ to $\inf\{t > 0 \mid g(t) > 0\}$.
  - `Papers.arxiv_2107_09340.tendsto_ivtRoot_zero_iff` and
    `Papers.arxiv_2107_09340.tendsto_ivtRoot_zero_of_forall_pos` (`SlowlyDecreasing.lean`):
    $\gamma_C \to 0$ as $C \to 0^+$ holds if and only if $\forall \varepsilon > 0,\; g(\varepsilon) > 0$.
  - Theorem 2.10 holds unconditionally as stated in the paper
    (`Papers.arxiv_2107_09340.isSlowlyDecreasing_iff_tendsto_measureReal_mul_rpow_neg`): when
    $g(\varepsilon) = 0$ for some $\varepsilon > 0$, $\bar u$ is essentially bounded away from $0$
    on $\{\bar u \neq 0\}$ and is therefore $s$-SD directly by Lemma 2.5
    (`isSlowlyDecreasing_of_bounded_away_from_zero`).

---

### 2. Remark 4.5(b) (`SubdifferentialsSparsity.tex`, lines 1941–1958): Sign of $f'(\bar u)$ on $\{\bar u \neq 0\}$

#### Source statement

In `arXiv:2107.09340v1` (`SubdifferentialsSparsity.tex`, lines 1941–1957), Remark 4.5 fixes
$s \in [1, \infty)$ and a Fréchet differentiable function $f \colon L^s(\Omega) \to \mathbb{R}$,
records for any local minimizer $\bar u \in L^s(\Omega)$ of $f + q_{s,p}$ ($p \in (0, 1)$) the
necessary optimality condition $-f'(\bar u) \in \widehat\partial q_{s,p}(\bar u)$ (line 1945), and
states in item (b) (lines 1951–1953):

> *"In case $s > 1$, Theorem 4.4 implies that $f'(\bar u) \in L^r(\Omega)$ has to equal
> $p \lvert \bar u \rvert^{p-2} \bar u$ almost everywhere on $\{\bar u \neq 0\}$."*

#### Note

By Theorem 4.4, every $\eta \in
\widehat\partial q_{s,p}(\bar u)$ satisfies $\eta = p \lvert \bar u \rvert^{p-2} \bar u$ almost
everywhere on $\{\bar u \neq 0\}$. Applying this characterization to
$\eta = -f'(\bar u) \in \widehat\partial q_{s,p}(\bar u)$ yields
$$
-f'(\bar u) = p \lvert \bar u \rvert^{p-2} \bar u
\quad\Longleftrightarrow\quad
f'(\bar u) = -p \lvert \bar u \rvert^{p-2} \bar u
\quad \text{a.e. on } \{\bar u \neq 0\},
$$
whereas line 1952 omits the minus sign.

#### Lean counterexample and amended statement

- **Counterexample**:
  `Papers.arxiv_2107_09340.counterexample_rem_frechet_qsp_minimization_sign`
  (`FrechetPPos.lean`) constructs on $\Omega = (0, 1) \subset \mathbb{R}$ with restricted Lebesgue
  measure $\mu_0$ (`IsAtomless μ₀`, `NeZero μ₀`), $s = r = 2$, and $p = 1/2$ a globally Fréchet
  differentiable quadratic functional $f \colon L^2(\mu_0) \to \mathbb{R}$ for which the constant
  function $\bar u \equiv 4$ is a local (and global) minimizer of $f + q_{2, 1/2}$ with
  $\mu_0(\{\bar u \neq 0\}) = 1 > 0$, while the Riesz–dual representative of $f'(\bar u)$ equals
  $-1/4$ a.e. and therefore does not equal $p \lvert \bar u \rvert^{p-2} \bar u = +1/4$ a.e. on
  $\{\bar u \neq 0\}$.
- **Formalized statement**:
  `Papers.arxiv_2107_09340.ae_eq_neg_mul_rpow_of_isLocalMin_add_sparsityFunctional`
  (`FrechetPPos.lean`) proves that at every local minimizer $\bar u \in L^s(\mu)$ ($1 < s < \infty$)
  of $f + q_{s,p}$ with Fréchet derivative $f'$ at $\bar u$, the $L^r(\mu)$ dual representative of
  $f'$ satisfies $\lvert \bar u \rvert^{p-1}\chi_{\{\bar u \neq 0\}} \in L^r(\mu)$ and equals
  $-p \lvert \bar u \rvert^{p-2} \bar u$ almost everywhere on $\{\bar u \neq 0\}$.

## Source & Attribution

- **Title**: *Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces*
- **Author(s)**: Patrick Mehlitz, Gerd Wachsmuth
- **Copyright**: Copyright © 2022 Patrick Mehlitz, Gerd Wachsmuth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09340 (`arXiv:2107.09340v1`, submitted July 21, 2021); DOI: https://doi.org/10.1137/21m1435173; *SIAM Journal on Control and Optimization* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a finite measure space $(\Omega, \mu)$ — specializing directly to bounded measurable domains
$\Omega \subset \mathbb{R}^d$ equipped with restricted Lebesgue measure via
`isFiniteMeasure_restrict_of_isBounded`, `isAtomless_restrict_euclideanSpace`, and
`neZero_restrict_of_measure_pos` — and exponents $s \in [1, \infty)$ with Hölder conjugate
$r \in (1, \infty]$ and $p \in [0, 1)$, the paper studies the nonconvex, non-Lipschitz
sparsity-promoting integral functionals on $L^s(\mu)$ (`MeasureTheory.Lp ℝ s μ`):
$$
q_{s,p}(u) =
\begin{cases}
\displaystyle\int_\Omega \lvert u(x) \rvert^p \, \mathrm{d}\mu(x), & p \in (0, 1), \\[6pt]
\displaystyle\int_\Omega \lvert u(x) \rvert_0 \, \mathrm{d}\mu(x) = \mu(\{x \in \Omega \mid u(x) \neq 0\}), & p = 0.
\end{cases}
$$

All definitions, lemmas, propositions, theorems, corollaries, concrete examples, and
optimality-condition remarks in §§1–4 of `arXiv:2107.09340v1` (§5 consists of qualitative
concluding discussion without formal theorem statements) are proved under standard Lean axioms
inside `namespace Papers.arxiv_2107_09340`. General results hold on arbitrary finite measure
spaces `[IsFiniteMeasure μ]`, while steps that split positive-measure sets into prescribed smaller
measures assume `[MeasureTheory.IsAtomless μ]` (and `[NeZero μ]` where nonemptiness of positive
measure is required), with sharpness on atomic and zero measures verified explicitly.

Two reusable Banach-space variational analysis modules supporting the reflexive $L^s$–$L^r$
Mordukhovich Lipschitz criterion were contributed to `PaperLib`:

- `PaperLib/Optimization/VariationalAnalysis/FrechetSmoothSpace.lean`: Fréchet-smooth Banach
  spaces, reflexivity implies Asplund (`VariationalAnalysis.isAsplundSpace_of_surjective_inclusionInDoubleDual`),
  and Fréchet smoothness of `MeasureTheory.Lp` for $1 < p < \infty$.
- `PaperLib/Optimization/VariationalAnalysis/AsplundLipschitz.lean`: smooth variational
  description of analytic $\varepsilon$-subdifferentials, Fréchet-limit representations of
  Mordukhovich limiting and singular subdifferentials, and the Mordukhovich Lipschitz criterion on
  Fréchet-smooth Banach spaces.

## Section-to-Module Mapping

| Paper Section | Module | Formalized Content |
|:--- |:--- |:--- |
| §1, §§2.1–2.4 | `Papers/arxiv_2107_09340/Basic.lean` | Scalar $\ell_0$ indicator `l0Indicator`, `sparsityFunctional`, partial $L^\nu$ quantity `setLpNorm`, $L^s$–$L^r$ duality `lpDualEquiv`, `lpFrechetSubdiff`, `lpLimitingSubdiff`, `lpSingularSubdiff`, `IsLpSNECAt`, lower semicontinuity of $q_{s,0}$ (Lemma 2.2), uniform $(p)$-Hölder continuity of $q_{s,p}$ for $p \in (0, 1)$ (Lemma 2.3), and bounded Euclidean domain specialization |
| §2.3 | `Papers/arxiv_2107_09340/LipschitzBridge.lean` | Identification of $L^r$-represented limiting/singular subdifferentials and SNEC with `VariationalAnalysis.mordukhovichSubdiffReal`, `singularSubdiffReal`, and `IsSNECAtReal` on reflexive $L^s(\mu)$, Mordukhovich local Lipschitz characterization for $q_{s,p}$ (Lemma 2.1), and weak-convergence / truncation helpers |
| §2.5 | `Papers/arxiv_2107_09340/SlowlyDecreasing.lean` | Order-$s$ slowly decreasing functions `IsSlowlyDecreasing` (Definition 2.4), sufficient conditions from essential lower bounds (Lemma 2.5) and $\lvert \bar u \rvert^{-1}\chi_{\{\bar u \neq 0\}} \in L^r$ (Lemma 2.7), monotone intermediate value root `ivtRoot` (Lemma 2.9, with repaired $C \searrow 0$ asymptotics), and weak-$L^r$ tail characterization $\mu(\{0 < \lvert \bar u \rvert \le \gamma\}) \gamma^{-r} \to 0$ (Theorem 2.10) |
| §2.5 | `Papers/arxiv_2107_09340/SlowlyDecreasingExamples.lean` | Power-law characterization on $(0, 1)$ (`isSlowlyDecreasing_rpow_Ioo_iff`, Example 2.6), general dyadic step-function characterization (`isSlowlyDecreasing_dyadicStepFun_Ioo_iff`, Example 2.8), separation witnesses, and $L^2((0, 1))$ distribution-function counterexample for `ivtRoot` |
| §3.1 | `Papers/arxiv_2107_09340/FrechetPZero.lean` | Trivial upper bound $\widehat\partial q_{s,0}(\bar u) \subseteq \{\eta \in L^r \mid \eta = 0 \text{ a.e. on } \{\bar u \neq 0\}\}$ (Lemma 3.1), nonemptiness criteria (Lemma 3.2), exact formulas for $\widehat\partial q_{1,0}$ (Theorem 3.3) and $\widehat\partial q_{s,0}$ for $s > 1$ (Theorem 3.5), and necessary local optimality conditions for $f + q_{s,0}$ (Remarks 3.4 and 3.6) |
| §3.2 | `Papers/arxiv_2107_09340/LimitingPZero.lean` | Exact formulas $\partial q_{s,0}(\bar u) = \partial^\infty q_{s,0}(\bar u) = \{\eta \in L^r \mid \eta = 0 \text{ a.e. on } \{\bar u \neq 0\}\}$ for $s > 1$ (Theorems 3.7 and 3.8), failure of SNEC, nowhere local Lipschitzness of $q_{s,0}$ on nonzero atomless finite measure spaces (Corollary 3.9), and atomic/zero-measure sharpness witnesses |
| §4.1 | `Papers/arxiv_2107_09340/FrechetPPosUpper.lean` | Pointwise derivative upper bound on $\widehat\partial q_{s,p}(\bar u)$ (Lemma 4.1), $p$-exponent slow-decrease property (Eq. (4.3)), and sufficiency of $\lvert \bar u \rvert^{p-1}\chi_{\{\bar u \neq 0\}} \in L^r$ for membership of $p\lvert \bar u \rvert^{p-2}\bar u \chi_{\{\bar u \neq 0\}}$ in $\widehat\partial q_{s,p}(\bar u)$ (Lemma 4.2, sufficiency direction) |
| §4.1 | `Papers/arxiv_2107_09340/FrechetPPos.lean` | Necessity and full nonemptiness characterization for $\widehat\partial q_{s,p}(\bar u)$ (Lemma 4.2), exact formulas for $\widehat\partial q_{1,p}$ (Theorem 4.3) and $\widehat\partial q_{s,p}$ for $s > 1$ (Theorem 4.4), and necessary local optimality conditions for $f + q_{s,p}$ (Remark 4.5, with repaired minus sign in item (b)) |
| §4.2 | `Papers/arxiv_2107_09340/LimitingPPos.lean` | Exact formulas for $\partial q_{s,p}(\bar u)$ (Theorem 4.6) and $\partial^\infty q_{s,p}(\bar u)$ (Theorem 4.7) for $s > 1$, emptiness of $\partial q_{s,p}(\bar u)$ when $\lvert \bar u \rvert^{p-1}\chi_{\{\bar u \neq 0\}} \notin L^r$ versus nonemptiness of $\partial^\infty q_{s,p}(\bar u)$, failure of SNEC, nowhere local Lipschitzness of $q_{s,p}$ (Corollary 4.8), and atomic/zero-measure sharpness witnesses |

See `## Formalization Notes` for details on the two statement discrepancies recorded
during formalization (Lemma 2.9 as $C \searrow 0$ and the sign in
Remark 4.5(b)).
