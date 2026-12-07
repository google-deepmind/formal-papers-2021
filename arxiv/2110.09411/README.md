# Parametric Kinds of Generalized Apostol--Bernoulli Polynomials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Parametric kinds of generalized Apostol--Bernoulli polynomials and their
properties** (`arXiv:2110.09411v2`, 2023-02-16; v1 submitted 2021-10-11), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside
`namespace Papers.arxiv_2110_09411`.

## Formalization Notes

All references below are to the compiled source `main.tex`
(`arXiv:2110.09411v2`, `2023-02-16`). Each substantive discrepancy is accompanied by a compiling
Lean counterexample on canonical polynomial/analytic carriers and an amended theorem.

### 1. Analytic Convergence Domain in (1.1) and Theorem 2.1 ((2.1)–(2.2))

- **Location**: `main.tex` lines 206–209 (`\label{a-p}`, Eq. `(1.1)`) and lines 295–307
  (Theorem 2.1, `\label{them-2.1-2.2}`, Eqs. `(2.1)`–`(2.2)`).
- **Note**: Equation `(1.1)` states $\lvert t + \ln \lambda\rvert < 2\pi$ as the convergence domain
  for $(t / (\lambda e^t - 1))^\nu e^{xt}$ (which contains the pole $t = -\ln\lambda$ whenever
  $\lambda \ne 1$), and Theorem 2.1 states $\lvert t\rvert < 2\pi$ when $\lambda = 1$ or
  $\lvert t\rvert < \lvert \log \lambda\rvert$ when $\lambda \ne 1$ while omitting convergence
  hypotheses on $\mathcal{U}(y, t)$ (needed, for example, in Subsection 5.3 where
  $\mathcal{U}(y, t) = (1 - y t^m)^{-1}$). In the generalized $(\lambda, \mu)$ formalization
  ($\lambda e^t + \mu$, where $\mu = -1$ recovers the paper), the denominator $\lambda e^t + \mu$
  vanishes at $t = \ln(-\mu/\lambda)$ when $\lambda + \mu \ne 0$, which can lie strictly inside
  $\lvert t + \ln(\lambda/\mu)\rvert < 2\pi$ (for $\lambda = \mu = 1$, $t = i\pi$ is a pole with
  $\lvert t + \ln 1\rvert = \pi < 2\pi$, and the series diverges at $t = 4$).
- **Counterexamples**: `ApostolBernoulli.exists_pole_within_paper_disk` and
  `ApostolBernoulli.not_summable_apostolKernel_within_paper_disk` in `ApostolAnalysis.lean`.
- **Formalized statement**: The open convergence disk around $0$ is
  `ApostolBernoulli.apostolRadius lam mu` (infinite if $\lambda = 0$ or $\mu = 0$, $2\pi$ if
  $\lambda + \mu = 0$, and $\lVert \ln(-\mu/\lambda)\rVert$ otherwise). Analytic `HasSum` theorems
  (`ApostolBernoulli.hasSum_apostolKernel`, `hasSum_apostolBernoulli*`,
  `hasSum_paramApostolBernoulli*`) are proved on `‖t‖ₑ < apostolRadius lam mu` with explicit
  `HasSum`/`Summable` hypotheses on $\mathcal{U}(y, t)$.

### 2. Multiplicative Raising Operators in Theorem 2.2 ((2.3) and (2.5))

- **Location**: `main.tex` lines 331–371 (Theorem 2.2, `\label{thm-2.3-2.6}`, Eqs. `(2.3)`–`(2.6)`).
- **Note**:
  1. Equation `(2.3)` states the multiplicative raising operator $\hat{M}_{TBc}$ without
     restricting the order $v$ or parameter $\lambda$. When $\lambda + \mu$ is a unit ($\lambda \ne 1$
     when $\mu = -1$) and $v \ge 1$, $P_0(x) = 0$ whereas $P_v(x) \ne 0$ (assuming $\mathcal{U}_0$
     is a unit), so no linear operator $M : R[X] \to_R R[X]$ can satisfy $M(P_n) = P_{n+1}$ for
     all $n$.
  2. Equation `(2.5)` writes the sine multiplicative operator $\hat{M}_{TBs}$ with $z \cot(z D_x)$,
     which has a $1/D_x$ singularity at $D_x = 0$. Even at $v = 0, \mathcal{U} = 1, z = 1$, we have
     $P_0 = 0$ and $P_1 = 1 \ne 0$, so no linear operator maps $P_0$ to $P_1$; substituting the
     zero-constant-term antiderivative $q$ ($q' = S_2$, $q(0) = 0$) fails at $n = 2$ (evaluating to
     $-2/3$ at $x = 0$ versus $S_3(0, 1) = -1$).
- **Counterexamples**: `ApostolBernoulli.not_exists_linearMap_mulOp_cos`,
  `ApostolBernoulli.not_exists_linearMap_mulOp_sin`, and
  `ApostolBernoulli.sinTrigPoly_two_cot_antideriv_ne` in `ApostolAnalysis.lean`.
- **Formalized statement**: `ApostolBernoulli.paramApostolBernoulliCosMulOp_apply_eq_succ` holds on
  the removable-singularity locus `v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)` (with
  `IsUnit (constantCoeff U)`). The differential equations `(2.8)`–`(2.9)` avoid division by $D_x$
  via `PowerSeries.zCotMulSeries` and `ApostolBernoulli.apostolLogDerivSeries` and hold
  unconditionally for all $v, z$ (`paramApostolBernoulliCosDiffOp_apply`,
  `paramApostolBernoulliSinDiffOp_apply`).

### 3. Section 3 Identities: Equation (3.6) (`\label{3.7}`) & Remark, and Equation (3.13) (`\label{3.15}`)

- **Location**: `main.tex` lines 483–518 (Theorem 3.5, `\label{3.7}`, Eq. `(3.6)` and remark)
  and lines 557–571 (Theorem 3.8, `\label{3.15}`, Eq. `(3.13)`).
- **Discrepancies**:
  1. Equation `(3.6)` (`\label{3.7}`) prints degree index $n$ on the left-hand side instead of
     $n + r$ while $r$ appears as an upper summation limit on the right-hand side; the subsequent
     remark likewise retains $n$ (instead of $n + r$) and $0$ on the left-hand side while omitting
     $0$ on the right-hand side.
  2. Equation `(3.13)` (`\label{3.15}`) prints both right-hand side polynomial factors with index
     $r$ instead of $r$ and $n - r$.
- **Counterexamples**: `ApostolBernoulli.paramApostolBernoulliCos_eq_double_sum_counterexample`,
  `ApostolBernoulli.paramApostolBernoulliCos_remark_z_ne_zero_counterexample`, and
  `ApostolBernoulli.sum_choose_apostolBernoulli_mul_paramApostolBernoulliSin_paper_ne` in
  `Identities.lean` (which also retains `paramApostolBernoulliCos_add_ne_add_self_typo` and
  `paramApostolBernoulliCos_add_ne_add_one_typo` as auxiliary inequality checks).
- **Amended statements**: `ApostolBernoulli.paramApostolBernoulliCos_add_index_eq_double_sum`,
  `ApostolBernoulli.paramApostolBernoulliCos_add_index_add_eq_double_sum`, and
  `ApostolBernoulli.sum_choose_apostolBernoulli_mul_paramApostolBernoulliSin_two_mul` in
  `Identities.lean`.

### 4. Section 4 Higher-Order Partial Derivative Identities: (4.2)–(4.3) (`\label{4.6}`–`\label{4.7}`)

- **Location**: `main.tex` lines 618–636 (Theorem 4.2, `\label{4.6}`–`\label{4.7}`, Eqs.
  `(4.2)`–`(4.3)`).
- **Discrepancies**:
  Equations `(4.2)`–`(4.3)` leave $\delta$ unquantified (requiring $\delta \le v$ so that
  $v - \delta$ does not truncate in $\mathbb{N}$).
- **Counterexamples**: `ApostolBernoulli.counterexample_eq4_6_order_gt` in
  `PartialDerivatives.lean` (which also includes generalized-$\mu$ and Apostol--Genocchi
  extension lemmas and counterexamples).
- **Amended statements**: `ApostolBernoulli.iterate_derivative_paramApostolBernoulliCosPoly_split`,
  `ApostolBernoulli.iterate_derivative_paramApostolBernoulliSinPoly_split`,
  `ApostolBernoulli.iteratedDeriv_paramApostolBernoulliCos_split`, and
  `ApostolBernoulli.iteratedDeriv_paramApostolBernoulliSin_split` in `PartialDerivatives.lean`
  (proved with `hd : d ≤ v` and generalized to invertible $\mu$, where $\mu = -1$ recovers
  `(4.2)`–`(4.3)`).

### 5. Subsection 5.2 Differential Equations

- **Location**: `main.tex` lines 751–759 (Subsection 5.2, Hermite--Appell--Apostol--Bernoulli).
- **Discrepancies**:
  Both differential equations write $y D_x^2$ instead of $2 y D_x^2$ and omit the factor $D_x$ on
  $\mathcal{A}'(D_x)/\mathcal{A}(D_x)$, and the second differential equation writes the cosine
  polynomial ${}_{{}_{\mathcal{H}}\mathcal{A}} \bell_{n}^{(c,v)}$ instead of the sine polynomial
  ${}_{{}_{\mathcal{H}}\mathcal{A}} \bell_{n}^{(s,v)}$.
- **Counterexamples**: `ApostolBernoulli.hermiteAppell_paper_diffEq_ne_two`,
  `ApostolBernoulli.hermiteAppell_paper_diffEq_ne_logDeriv`, and
  `ApostolBernoulli.hermiteAppell_sin_diffEq_cos_ne` in `Examples.lean`.
- **Amended statements**: `ApostolBernoulli.hermiteAppellApostolBernoulliCosDiffOp_apply` and
  `ApostolBernoulli.hermiteAppellApostolBernoulliSinDiffOp_apply` in `Examples.lean`.

### Typographical and Normalization Notes

- Equation `(3.12)` (`\label{3.14}`, `main.tex` line 545) omits `; \lambda` on the left-hand
  side, and the proof of `(3.1)` (`main.tex` line 397) prints index $n$ instead of $n - r$ in
  the intermediate sum.
- Equation `(1.6)`/`(1.12)` (`\label{1.9}`/`\label{1.16}`, `main.tex` lines 244, 261) requires
  the normalization $\mathcal{U}_0(y) = 1$ for $T_0(x, y) = 1$ and $\exp(\hat{M}_T t)\{1\}$
  (documented by `ApostolBernoulli.khanRazaPoly_zero_ne_one_of_constantCoeff_ne_one` in
  `OperationalCalculus.lean`).
- Line 687 of `main.tex` contains the editorial query `"What is the symbol $\mathcal{A}(t)$?"`
  for the Appell generating series $\mathcal{A}(t)$ in Subsection 5.2, modeled in Lean by a formal
  power series `A : R⟦X⟧` (with `IsUnit (PowerSeries.constantCoeff A)` for logarithmic
  derivatives and `HasSum`/`Summable` hypotheses for analytic convergence).
- Subsection 5.3 in `main.tex` v2 (lines 761–793) is **Truncated exponential Apostol--Bernoulli
  type polynomials** (`truncExpApostolBernoulli*` in `Examples.lean`). The Miller--Lee family
  (`millerLee*`) in `Examples.lean` and the Apostol--Genocchi convolution identities
  (`iteratedDeriv_paramApostolBernoulli*_add_genocchi`) in `PartialDerivatives.lean` are
  additional extensions beyond `arXiv:2110.09411v2`.

## Source & Attribution

- **Title**: Parametric kinds of generalized Apostol--Bernoulli polynomials and their properties
- **Authors / Creators**: Zeynep Özat, Bayram Çekim, Can Kızılateş, and Feng Qi
- **Copyright Notice**: Copyright © 2021–2023 Zeynep Özat, Bayram Çekim, Can Kızılateş, and Feng Qi
  (retained under CC BY 4.0)
- **Source**: `arXiv:2110.09411v2` (`2023-02-16`; v1 `2021-10-11`),
  <https://arxiv.org/abs/2110.09411>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in
  Section 5 of the CC BY 4.0 legal code.
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an
  AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope & Mathematical Notes

The formalization covers Sections 1–5 of `main.tex` on canonical
`PowerSeries`, `Polynomial`, and complex/real analytic spaces (all inside
`namespace Papers.arxiv_2110_09411`):

- **Formal and analytic generating series**: All polynomial families are defined algebraically
  over arbitrary commutative $\mathbb{Q}$-algebras via the operational homomorphism
  `PowerSeries.derivAction : R⟦X⟧ →ₐ[R] Module.End R R[X]`, and bridged analytically to
  convergent exponential generating series (`HasSum`) over $\mathbb{C}$ and $\mathbb{R}$.
- **Regularity and convergence refinements**:
  - The analytic `HasSum` theorems are proved on the sharp open disk
    `‖t‖ₑ < ApostolBernoulli.apostolRadius lam mu` with explicit `HasSum`/`Summable` hypotheses
    on $\mathcal{U}(y, t)$.
  - The multiplicative raising operator in `(2.3)` is proved on the removable-singularity locus
    `v = 0 ∨ (lam + mu = 0 ∧ IsUnit lam)` (assuming `IsUnit (constantCoeff U)`), while
    counterexamples show that no linear raising operator exists when $v \ge 1$ and $\lambda + \mu$
    is a unit, or for the sine family in `(2.5)`.
  - The operational differential equations `(2.8)`–`(2.9)` and their Section 5 specializations are
    formulated without $1/D_x$ singularities (`PowerSeries.zCotMulSeries` and
    `ApostolBernoulli.apostolLogDerivSeries`) and hold for all orders $v \in \mathbb{N}$ and all $z$.
  - Minor index, parameter, and coefficient typos in Sections 3–5 are repaired and paired with
    compiling Lean counterexamples in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations (in `Papers.arxiv_2110_09411`) |
|:--- |:--- |:--- |
| `OperationalCalculus.lean` | Sec. 1 `(1.2)`–`(1.3)`, `(1.6)`–`(1.12)` | `PowerSeries.derivAction`, `ApostolBernoulli.cosPowerTrig`, `sinPowerTrig`, `khanRaza`, `khanRazaMulOp` |
| `ApostolBernoulli.lean` | Sec. 1 `(1.1)`, `(1.4)`–`(1.5)`; Sec. 2 Thms 2.1–2.2, `(2.4)`, `(2.6)` | `ApostolBernoulli.apostolKernel`, `apostolBernoulli`, `paramApostolBernoulliCos`, `paramApostolBernoulliSin`, `egf_*` |
| `ApostolAnalysis.lean` | Sec. 1–2 analytic EGFs, `(2.3)`, `(2.5)`, `(2.8)`–`(2.9)` | `ApostolBernoulli.paramApostolBernoulliCosMulOp`, `paramApostolBernoulli*DiffOp`, `apostolRadius`, `hasSum_*`, counterexamples |
| `Identities.lean` | Sec. 3 Thms 3.1–3.8, `(3.1)`–`(3.13)`, remarks | `ApostolBernoulli.paramApostolBernoulliCos_eq_sum_*`, `paramApostolBernoulliCos_add*`, `paramApostolBernoulli_add_mul_I`, `sum_choose_*` |
| `PartialDerivatives.lean` | Sec. 4 `(4.1)`–`(4.3)`, Cauchy--Riemann, extensions | `ApostolBernoulli.hasDerivAt_*`, `cauchyRiemann_*`, `iteratedDeriv_*_add`, `iteratedDeriv_*_split`, `apostolGenocchi` |
| `Examples.lean` | Sec. 5 Subsections 5.1–5.3, `(5.1)`–`(5.4)`, Miller--Lee extension | `ApostolBernoulli.gouldHopper*`, `hermiteAppell*`, `truncExp*`, `millerLee*`, `joint_witness_*`, DE counterexamples |
