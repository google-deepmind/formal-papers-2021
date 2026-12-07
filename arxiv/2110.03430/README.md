# Formalization of Formica–Ostrovsky–Sirota (`arXiv:2110.03430v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder contains a complete, `sorry`-free Lean 4 formalization (under standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`) of:

> **M. R. Formica, E. Ostrovsky, L. Sirota**,
> *Moment and exponential tail estimations for norms of random variables and random operators in
> mixed (anisotropic) Lebesgue-Riesz spaces*,
> arXiv:2110.03430v1 (submitted 2021-10-05).

## Formalization Notes

All entries below refer strictly to the compiled text of `arXiv:2110.03430v1` (`main.tex`,
submitted 2021-10-05, prior to `\end{document}`). Every discrepancy is witnessed by an explicit
Lean 4 counterexample satisfying all standing and local assumptions of the source paper, paired
with the sharp amended theorem proved under standard Lean axioms.

---

### 1. Missing logarithm in the regional Young–Fenchel tail argument (Section 2, p. 5; Section 3, Eq. (21))

- **Source location (`arXiv:2110.03430v1`)**: `main.tex`, Section 2, unnumbered display following
  Eq. (9) (lines 310–322); also referenced in Section 3, Theorem 3.1
  (line 485).
- **Description**: Defining the regional Young–Fenchel transform by
  $g_p(u) := \sup_{r \in (a, b)} (u r - r \ln \psi[p](r))$, the preprint states
  $\mathbf{P}(|\zeta| > u) \le \exp(-g_p(u))$ for $u \ge 1$. Under the Markov–Chernoff inequality
  $\mathbf{P}(|\zeta| > u) \le u^{-r} \|\zeta\|_r^r = \exp(-(\ln u \cdot r - r \ln \|\zeta\|_r))$,
  the argument entering the Young–Fenchel transform is $\ln u$ rather than $u$ (whereas
  evaluating $g_p$ at $u$ corresponds to an exponential moment $\mathbf{E} e^{r |\zeta|}$, not an
  $L^r$ norm).
- **Lean counterexample**:
  - `Papers.arxiv_2110_03430.not_measure_abs_gt_le_exp_neg_unlogged_regionalYoungFenchel`
    (`GrandLebesgue.lean`): on any probability space $(\Omega, P)$ with constant $\zeta \equiv 2$,
    majorant $\psi \equiv 2$, $a = 1$, $b \in \{3, \infty\}$, and $u = 3/2 \ge 1$, all hypotheses
    hold (`eGrandLebesgueNormReal ψ 1 b ζ P ≤ 1`), yet
    $\mathbf{P}(|\zeta| > 3/2) = 1 > \exp(-g_\psi(3/2))$.
  - `Papers.arxiv_2110_03430.not_randomFieldNorm_tail_le_exp_neg_unlogged_youngFenchel`
    (`RandomField.lean`): concrete $l = 2$ anisotropic random field counterexample on
    $X_0 = X_1 = \Omega = (0, 1)$ with normalized Lebesgue measure, $\vec p = (2, 3)$,
    $\eta(x, \omega) \equiv 2$, and $u = 3/2$.
- **Formalized statement**:
  - `Papers.arxiv_2110_03430.measure_abs_gt_le_exp_neg_eRegionalYoungFenchel`,
    `Papers.arxiv_2110_03430.measure_abs_gt_le_exp_neg_regionalYoungFenchel`,
    `Papers.arxiv_2110_03430.measure_abs_gt_le_ofReal_exp_neg_regionalYoungFenchelReal`
    (`GrandLebesgue.lean`),
    `Papers.arxiv_2110_03430.measure_randomFieldNorm_gt_le_exp_neg_eRegionalYoungFenchel`
    (`RandomField.lean`), and
    `Papers.arxiv_2110_03430.measure_gt_anisotropicNorm_randomIntegralOp_le_one`
    (`RandomOperator.lean`): replace $u$ inside $g_p$ / $g_\theta$ with $\ln u$ (and
    $\ln(u / \|g\|_{p, Y})$ when $\|g\|_{p, Y}$ is not restricted to $\le 1$), valid for all $u > 0$.

---

### 2. Example 2.1: Missing prefactor/threshold in the forward Weibull tail bound, and swapped-norm restriction in the converse (Section 2, p. 5)

- **Source location (`arXiv:2110.03430v1`)**: `main.tex`, Section 2, Example 2.1 (lines 329–335).
- **Description**: Example 2.1 states that if $\exists\, C(p) < \infty$ such that
  $\psi[p](r) \le C(p) r^{1/m}$ for all $r \ge 1$ ($m > 0$), then $\exists\, C_2(m, p) > 0$ such
  that $\mathbf{P}(|\zeta| > u) \le \exp(-C_2(m, p) u^m)$ for all $u \ge 1$, "and inverse
  conclusion is also true." Both directions require refinement as stated:
  1. *(Forward direction)*: A prefactor-free tail $\exp(-C_2 u^m)$ on *all* $u \ge 1$ fails when
     $e C(p) \ge 1$, because any variable with $|\zeta| > 1$ near $u = 1$ (including unbounded
     Weibull-tailed fields such as $\eta(x, \omega) = 2 + |\omega|$) satisfies
     $\mathbf{P}(|\zeta| > 3/2) = 1 > \exp(-C_2 (3/2)^m)$ for every $C_2 > 0$.
  2. *(Inverse direction)*: Knowing $\mathbf{P}(|\zeta| > u) \le \exp(-C_2 u^m)$ controls the
     moments $\|\zeta\|_{r, \Omega} \le C_1 r^{1/m}$ of $\zeta = \|\eta\|_{p, X}$, rather than the
     reversed iterated norm $\psi[p](r) = \|\|\eta(x, \cdot)\|_{r, \Omega}\|_{p, X}$ when
     $r > \overline{p}$ (by non-commutativity of mixed norms, $\psi[p](r)$ can be $+\infty$ even
     when $|\zeta(\omega)| = 1$ a.s.).
- **Lean counterexamples**:
  - `Papers.arxiv_2110_03430.not_prefactor_free_weibull_tail_of_eLpNorm_rpow_le` and
    `Papers.arxiv_2110_03430.not_prefactor_free_weibull_tail_add_const_weibullMeasure`
    (`GrandLebesgue.lean`), and
    `Papers.arxiv_2110_03430.not_prefactor_free_weibull_tail_of_fieldMomentMajorant_le`
    (`RandomField.lean`): on $X_0 = X_1 = (0, 1)$ with $\vec p = (1, 2)$, Weibull law
    $\mathrm{weibullMeasure}\ m\ 1$ on $\Omega = \mathbb{R}$, and $\eta(x, \omega) = 2 + |\omega|$,
    all standing hypotheses and $\psi[p](r) \le C_1 r^{1/m}$ ($r \ge 1$) hold, yet no $C_2 > 0$
    gives $\mathbf{P}(|\zeta| > u) \le \exp(-C_2 u^m)$ for all $u \ge 1$.
  - `Papers.arxiv_2110_03430.exists_weibull_tail_randomField_infinite_fieldMomentMajorant`
    (`RandomField.lean`): on $l = 1$, $X_0 = \Omega = (0, 1)$, $p = (1)$, the integrable
    moving-singularity random field $\eta(x, \omega) = \tfrac{1}{2} ((x - \omega) \bmod 1)^{-1/2}$
    has $\zeta(\omega) = 1$ for every $\omega \in (0, 1)$ (hence $\mathbf{P}(|\zeta| > u) = 0$ for
    all $u \ge 1$), yet $\psi[p](r) = \infty$ for every $r \ge 2$.
- **Amended statements**:
  - Global prefactor tail for $u \ge 0$:
    `Papers.arxiv_2110_03430.exists_prefactor_weibull_tail_of_eFieldMomentMajorant_le`,
    `Papers.arxiv_2110_03430.exists_prefactor_weibull_tail_of_fieldMomentMajorant_le`
    (`RandomField.lean`): $\mathbf{P}(|\zeta| > u) \le \exp(\overline{p}) \exp(-C_2 u^m)$.
  - Large-deviation prefactor-free tail above an explicit threshold $u_0 \ge 1$ (and for $u \ge 1$
    when $e C_1 \overline{p}^{1/m} < 1$):
    `Papers.arxiv_2110_03430.exists_threshold_weibull_tail_of_eFieldMomentMajorant_le`,
    `Papers.arxiv_2110_03430.weibull_tail_of_small_eFieldMomentMajorant_le` (`RandomField.lean`).
  - Sharp converse for $\|\zeta\|_{r, \Omega}$:
    `Papers.arxiv_2110_03430.exists_randomFieldNorm_moment_le_of_weibull_tail` (`RandomField.lean`)
    and `Papers.arxiv_2110_03430.memGrandLebesgueReal_rpow_iff_weibull_tail` (`GrandLebesgue.lean`).

---

### 3. Theorem 3.1: Missing unit-ball normalization hypothesis $\|g\|_{p, Y} \le 1$ in Eq. (21) (Section 3, p. 7)

- **Source location (`arXiv:2110.03430v1`)**: `main.tex`, Section 3, Theorem 3.1,
  Eq. (21) (lines 478–485).
- **Description**: In Eq. (18) (line 461), the moment bound retains the factor
  $\|g\|_{p, Y}$:
  $$\|\|U[g]\|_{r, X}\|_{s, \Omega} \le \theta_{p, r}(s) \cdot \|g\|_{p, Y}.$$
  However, Theorem 3.1 (lines 478–483) states $\|\|U[g]\|_{r, X}\|_{G\theta_{a, b}} \le 1$
  without recalling the normalization $\|g\|_{p, Y} \le 1$ (which fails under scaling $g \mapsto 2g$).
- **Lean counterexample**:
  - `Papers.arxiv_2110_03430.not_eGrandLebesgueNormReal_randomIntegralOp_le_one_unnormalized`
    (`RandomOperator.lean`): on $l = d = 2$ with $X_k = Y_j = \Omega = (0, 1)$ equipped with
    Lebesgue measure, $p = q = r = (2, 2)$ ($A = 2$), constant kernel $K \equiv 1$
    (so $\theta(s) = 1$ for all $s > 2$), and $g \equiv 2 \in L^p(Y)$, all standing assumptions
    and Theorem 3.1 hypotheses hold, yet $\|\|U[g]\|_{r, X}\|_{G\theta_{2, b}} = 2 > 1$ for both
    $b = \infty$ and $b = 4$.
- **Amended statements** (`RandomOperator.lean`):
  - Homogeneous form: `Papers.arxiv_2110_03430.eGrandLebesgueNorm_randomIntegralOp_le`,
    `Papers.arxiv_2110_03430.eGrandLebesgueNormReal_randomIntegralOp_le` (bound by
    $\|g\|_{p, Y}$) and scaled tail
    `Papers.arxiv_2110_03430.measure_gt_anisotropicNorm_randomIntegralOp_le` (argument
    $\ln(u / \|g\|_{p, Y})$).
  - Unit-ball form: `Papers.arxiv_2110_03430.eGrandLebesgueNormReal_randomIntegralOp_le_one`
    and `Papers.arxiv_2110_03430.measure_gt_anisotropicNorm_randomIntegralOp_le_one` with
    explicit hypothesis $\|g\|_{p, Y} \le 1$.

---

### 4. Section 4, Remark C: Moment hypothesis $\xi \in L_r(\Omega)$ vs. $s \in (a, b)$ (Section 4, p. 8)

- **Source location (`arXiv:2110.03430v1`)**: `main.tex`, Section 4, Remark C (lines 547–555).
- **Description**: Remark C introduces the degenerate random kernel $K(x, y, \omega) = V(x) \xi(\omega)$
  with $l = d = 1$, $\nu(Y) = 1$, $g \equiv 1$, and assumes only that the non-zero random variable
  $\xi$ lies in $L_r(\Omega)$ ($r > 1$). However, Theorem 3.1 evaluates $\theta_{p, r}(s)$ across
  an interval $(a, b)$ with $a \ge A = \max\{r, q\}$. When $q > r$ (so $A = q > r$), membership
  $\xi \in L_r(\Omega)$ does not imply $\xi \in L_s(\Omega)$ on *any* admissible interval $(a, b)$
  with $a \ge A$: both $\theta_{p, r}(s)$ and $\|\|U[g]\|_{r, X}\|_{s, \Omega}$ can equal $+\infty$
  for every $s > A$.
- **Lean counterexample**:
  - `Papers.arxiv_2110_03430.exists_degenerate_kernel_memLp_infinite_majorant`
    (`RandomOperator.lean`): on $l = d = 1$ with $X = Y = \Omega = (0, 1)$ equipped with Lebesgue
    measure, conjugate exponents $p = 3/2$, $q = 3$, spatial exponent $r = 2 > 1$ ($A = 3$),
    $V \equiv 1 \in L_2(X)$, $g \equiv 1 \in L_{3/2}(Y)$, and $\xi(\omega) = \omega^{-1/3}$, all
    standing and Remark C hypotheses hold ($\xi \in L_2(\Omega)$, $\xi \neq 0$), yet for every
    $(a, b)$ with $A \le a < b$ and every $s \in (a, b)$, $\xi \notin L_s(\Omega)$,
    $\theta_{p, r}(s) = \infty$, and $\|\|U[g]\|_{r, X}\|_{s, \Omega} = \infty$.
- **Formalized statement**:
  - `Papers.arxiv_2110_03430.grandLebesgueNormReal_randomIntegralOp_eq_one_of_degenerate`
    (and multidimensional `grandLebesgueNormReal_randomIntegralOp_eq_one_of_factorable_prod` in
    `RandomOperator.lean`): establishes $\|\|U[g]\|_{r, X}\|_{G\theta_{a, b}} = 1 = \|g\|_{p, Y}$
    for non-zero $V \in L_r(X)$ and non-zero $\xi$ satisfying $\xi \in L_s(\Omega)$ for all
    $s \in (a, b)$.

## Source & Attribution

- **Title**: *Moment and exponential tail estimations for norms of random variables and random
  operators in mixed (anisotropic) Lebesgue-Riesz spaces*
- **Author(s)**: M. R. Formica, E. Ostrovsky, L. Sirota
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2110.03430 (`arXiv:2110.03430v1`); arXiv math.PR (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this
  `README.md` file are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope

- **Compiled Source Coverage**: Covers all compiled mathematical definitions, theorems, examples,
  and concluding remarks (Sections 1–4) of `arXiv:2110.03430v1` (`main.tex` prior to
  `\end{document}`), together with amended statements and Lean counterexamples for every source
  discrepancy documented in `## Formalization Notes`. Passing background remarks recalling
  quotient completeness/separability of $L(\vec p)$ (§1, p. 3) and Banach function space /
  rearrangement invariance of $G\psi$ (§2, p. 4) are modeled at the function-space seminorm level
  (`anisotropicLpSubmodule`, `grandLebesgueSubmodule`, Minkowski triangle inequalities, and
  equidistribution invariance `eGrandLebesgueNorm_congr_identDistrib`); Remark 3.1 and Section 4
  Remark E are literature/future-direction remarks containing no formal statements.

## Module Architecture

| Module | Source Coverage | Main Formalized Content |
| --- | --- | --- |
| [`AnisotropicLpBase.lean`](Papers/arxiv_2110_03430/AnisotropicLpBase.lean) | §1 (Eqs. (1)–(4)) | Separable measures `IsSeparableMeasure`; inductive `l`-tuple `eAnisotropicNorm`, `anisotropicNorm`, `MemAnisotropicLp`; measurability of sections; explicit formulas for `l = 0, 1, 2, 3`; equality with product `L^p` norm when exponents coincide |
| [`AnisotropicLp.lean`](Papers/arxiv_2110_03430/AnisotropicLp.lean) | §1 (Eqs. (3), (5)), §4 Remark D | Tensor factorization (`eAnisotropicNorm_prod`, `anisotropicNorm_prod`); non-commutativity witnesses (`exists_anisotropicNorm_two_ne_swap_exp`, `exists_anisotropicNorm_two_ne_swap_vars`); Minkowski triangle inequality & `anisotropicLpSubmodule`; `l`-tuple Hölder inequality; Benedek–Panzone permutation inequality (`lpNorm_anisotropicNorm_le_of_maxExp_le`) |
| [`GrandLebesgue.lean`](Papers/arxiv_2110_03430/GrandLebesgue.lean) | §2 (Eqs. (8)–(9), Ex. 2.1) | Regional Grand Lebesgue norms `eGrandLebesgueNorm`, `grandLebesgueNormReal`, `MemGrandLebesgueReal`, `grandLebesgueSubmodule`, `eGrandLebesgueNorm_congr_identDistrib`; regional Young–Fenchel transform `eRegionalYoungFenchel`, `regionalYoungFenchel`, `regionalYoungFenchelReal`; Markov–Chernoff exponential tail bounds; Weibull moment–tail equivalences & counterexamples |
| [`RandomField.lean`](Papers/arxiv_2110_03430/RandomField.lean) | §2 (Eqs. (6)–(9), Thm. 2.1, Ex. 2.1–2.2), §4 Remarks A, D | Random field norms `eRandomFieldNorm`, `randomFieldNorm`, majorant `eFieldMomentMajorant`, `fieldMomentMajorant`; Theorem 2.1 moment bound, pathwise finiteness, `MemGrandLebesgueReal`, regional Young–Fenchel exponential tails; repaired Example 2.1 forward/inverse Weibull theorems; Example 2.2 (`l = 1`); factorable sharpness in `1` and `l` dimensions |
| [`RandomOperatorBase.lean`](Papers/arxiv_2110_03430/RandomOperatorBase.lean) | §3 (Eqs. (10)–(20), Ex. 3.1) | Deterministic integral operator `detIntegralOp`, mixed kernel norm `eDetKernelNorm`, `detKernelNorm`, anisotropic Kantorovich–Akilov boundedness & `detIntegralLinearMap`; random integral operator `randomIntegralOp`, threshold `operatorExpBound`, majorant `eOperatorMomentMajorant`, `operatorMomentMajorant`, pathwise finiteness, `L^s(Ω)` moment bounds, and Example 3.1 factorable kernel majorants |
| [`RandomOperator.lean`](Papers/arxiv_2110_03430/RandomOperator.lean) | §3 (Eq. (21), Thm. 3.1), §4 Remarks B–D | Theorem 3.1 regional Grand Lebesgue operator bounds (`eGrandLebesgueNorm_randomIntegralOp_le`, `eGrandLebesgueNormReal_randomIntegralOp_le_one`, `eGrandLebesgueNormReal_randomIntegralOp_le`), kernel norm bound, regional Young–Fenchel tail bounds; Remarks B–D unimprovability witnesses & Remark C counterexample; non-degenerate `l = d = 2` intended-domain witness |

## Source-to-Lean Correspondence

| Compiled Source Statement (`arXiv:2110.03430v1`) | Lean Declaration(s) | Status |
| --- | --- | --- |
| §1, `ρ_k(D₁, D₂) = μ_k(D₁ ∆ D₂)` separable measures (lines 118–124) | `IsSeparableMeasure`, `isSeparableMeasure_volume_restrict_Ioo`, `isSeparableMeasure_of_outerRegular_of_secondCountable` | Proved |
| §1, Eqs. (1)–(2) mixed norm `‖f‖_{\vec p}` (lines 133–148) | `eAnisotropicNorm`, `anisotropicNorm`, `MemAnisotropicLp`, `eAnisotropicNorm_succ_eq_lintegral_rpow` | Proved |
| §1, `l = 1, 2, 3` & `‖f‖_{p,p} = ‖f‖_p` (lines 152–207) | `eAnisotropicNorm_one`, `eAnisotropicNorm_two`, `eAnisotropicNorm_three`, `anisotropicNorm_const_eq_lpNorm_pi` | Proved |
| §1, `‖f‖_{p₁, p₂} ≠ ‖f‖_{p₂, p₁}` (line 166) | `exists_eAnisotropicNorm_two_ne_swap_exp`, `exists_anisotropicNorm_two_ne_swap_exp`, `exists_anisotropicNorm_two_ne_swap_vars` | Proved |
| §1, Eq. (3) factorization `‖g₁ · g₂‖_{p₁, p₂} = ‖g₁‖_{p₁} ‖g₂‖_{p₂}` (lines 171–177) | `eAnisotropicNorm_two_mul`, `anisotropicNorm_two_mul`, `eAnisotropicNorm_prod`, `anisotropicNorm_prod`, `MemAnisotropicLp.prod` | Proved |
| §1, Seminorm/`Submodule` properties & mixed Hölder (lines 181, 422) | `eAnisotropicNorm_add_le`, `anisotropicNorm_add_le`, `anisotropicLpSubmodule`, `eAnisotropicNorm_mul_le`, `abs_integral_mul_le_anisotropicNorm_mul` | Proved |
| §1, Eq. (5) Benedek–Panzone permutation inequality (lines 211–226) | `eLpNorm_eAnisotropicNorm_le`, `lpNorm_anisotropicNorm_le`, `lpNorm_anisotropicNorm_le_of_maxExp_le` | Proved |
| §2, Eq. (6) random field norm `ζ(ω) = ‖η(·, ω)‖_{p, X}` & `ψ[p](r)` (lines 238–253) | `eRandomFieldNorm`, `randomFieldNorm`, `eFieldMomentMajorant`, `fieldMomentMajorant`, `aestronglyMeasurable_randomFieldNorm` | Proved |
| §2, Theorem 2.1, Eq. (7) `(E |ζ|^r)^{1/r} ≤ ψ[p](r)` (`r ≥ \overline{p}`) (lines 249–276) | `eLpNorm_randomFieldNorm_le`, `lpNorm_randomFieldNorm_le`, `rpow_integral_abs_randomFieldNorm_le`, `ae_memAnisotropicLp_of_eFieldMomentMajorant_lt_top` | Proved |
| §2, Eqs. (8)–(9) regional Grand Lebesgue space `Gψ_{a, b}` & `‖ζ‖_{Gψ[p]} ≤ 1` (lines 280–303) | `eGrandLebesgueNorm`, `grandLebesgueNormReal`, `MemGrandLebesgueReal`, `grandLebesgueSubmodule`, `eGrandLebesgueNorm_congr_identDistrib`, `eGrandLebesgueNormReal_randomFieldNorm_le_one`, `grandLebesgueNormReal_randomFieldNorm_le_one`, `memGrandLebesgueReal_randomFieldNorm` | Proved |
| §2, Regional Young–Fenchel transform `g_p` & tail bound (lines 307–325) | `eRegionalYoungFenchel`, `regionalYoungFenchel`, `regionalYoungFenchelReal`, `measure_randomFieldNorm_gt_le_exp_neg_eRegionalYoungFenchel`, `not_randomFieldNorm_tail_le_exp_neg_unlogged_youngFenchel` | Proved (Note #1) |
| §2, Example 2.1 forward & inverse Weibull moment–tail equivalences (lines 329–335) | `exists_prefactor_weibull_tail_of_fieldMomentMajorant_le`, `exists_threshold_weibull_tail_of_fieldMomentMajorant_le`, `weibull_tail_of_small_fieldMomentMajorant_le`, `exists_randomFieldNorm_moment_le_of_weibull_tail`, `memGrandLebesgueReal_rpow_iff_weibull_tail` (+ counterexamples) | Proved (Note #2) |
| §2, Example 2.2 (`l = 1`) explicit integral inequality (lines 339–353) | `rpow_integral_lpNorm_le_rpow_integral` | Proved |
| §3, Eqs. (13)–(15) deterministic integral operator & Kantorovich–Akilov bound (lines 416–433) | `detIntegralOp`, `eDetKernelNorm`, `detKernelNorm`, `eAnisotropicNorm_detIntegralOp_le`, `anisotropicNorm_detIntegralOp_le`, `detIntegralLinearMap`, `ae_integrable_detIntegralOp_integrand` | Proved |
| §3, Eqs. (10)–(12), (16)–(20) random integral operator `U[g]`, `θ_{p, r}(s)`, `A` (lines 384–475) | `randomIntegralOp`, `operatorExpBound`, `eOperatorMomentMajorant`, `operatorMomentMajorant`, `ae_memAnisotropicLp_randomIntegralOp`, `lpNorm_anisotropicNorm_randomIntegralOp_le` | Proved |
| §3, Theorem 3.1, Eq. (21) `Gθ_{a, b}` bound & tail estimate (lines 478–485) | `eGrandLebesgueNorm_randomIntegralOp_le`, `eGrandLebesgueNormReal_randomIntegralOp_le_one`, `eGrandLebesgueNormReal_randomIntegralOp_le`, `eGrandLebesgueNormReal_detKernelNorm_le_one`, `measure_gt_anisotropicNorm_randomIntegralOp_le_one`, `measure_gt_anisotropicNorm_randomIntegralOp_le`, `not_eGrandLebesgueNormReal_randomIntegralOp_le_one_unnormalized` | Proved (Notes #1, #3) |
| §3, Example 3.1, Eq. (22) factorized kernel majorant (lines 489–509) | `operatorMomentMajorant_le_of_factorization_ae`, `operatorMomentMajorant_le_of_factorization` | Proved |
| §4, Remark A (`l = 1` factorable field sharpness) (lines 515–532) | `lpNorm_lpNorm_factorable_eq`, `lpNorm_lpNorm_factorable_eq_one` | Proved |
| §4, Remark B (`l = d = 1` deterministic operator sharpness) (lines 536–543) | `detIntegralOp_eq_of_degenerate` | Proved |
| §4, Remark C (`l = d = 1` random operator sharpness) (lines 547–555) | `grandLebesgueNormReal_randomIntegralOp_eq_one_of_degenerate`, `exists_degenerate_kernel_memLp_infinite_majorant` | Proved (Note #4) |
| §4, Remark D (multidimensional factorable sharpness & intended-domain witness) (lines 558–564) | `lpNorm_randomFieldNorm_factorable_eq`, `anisotropicNorm_detIntegralOp_eq_of_factorable`, `lpNorm_anisotropicNorm_randomIntegralOp_eq_of_factorable`, `grandLebesgueNormReal_randomIntegralOp_eq_one_of_factorable_prod`, `exists_nontrivial_anisotropic_randomOperator_witness` | Proved |
