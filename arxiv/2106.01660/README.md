# Bandit Phase Retrieval (`arXiv:2106.01660v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bandit Phase Retrieval* by Tor Lattimore and Botao Hao
(`arXiv:2106.01660v2`, <https://arxiv.org/abs/2106.01660>).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of
Tor Lattimore and Botao Hao, *"Bandit Phase Retrieval"*, `arXiv:2106.01660v2`
(<https://arxiv.org/abs/2106.01660>), together with their formalized counterexamples and repaired
statements.

---

### 1. Theorem 4 (``, `rank-1.tex` line 232 and Appendix C lines 925–938, `arXiv:2106.01660v2`)

#### Source statement

In Section 1, Theorem 4 (``, `rank-1.tex` lines 231–234, `arXiv:2106.01660v2`)
states:

> Assume that $n \geq d \geq 8$. Then there exists an $r \in [0, 1]$ such that for all policies
> $\pi$ with $(A_t)_{t=1}^n$ independent of $(X_t)_{t=1}^n$,
> $$\sup_{\theta_\star \in \mathbb{S}^{d-1}_r} \mathrm{reg}_n(\pi, \theta_\star) \geq c \sqrt{\frac{d^3}{n}}\,.$$

In Step 3 of the proof in Appendix C (`rank-1.tex` lines 925–930, `arXiv:2106.01660v2`), the source
sets $r^2 = \sqrt{d^3 / (32 n)}$ and writes
$$\int_{\mathbb{S}^{d-1}_r} \mathbb{P}_\theta(\mathcal{E}_\theta) \, \mathrm{d}\sigma(\theta)
  \leq \frac{16 n r^2}{d^3} \leq \frac{1}{2}\,.$$

#### Note

1. **Unguarded regime $n \geq d \geq 8$**: For every parameter $\theta_\star \in \mathbb{S}^{d-1}_r$
   with $r \in [0, 1]$ and every policy $\pi$, the simple regret satisfies
   $$\mathrm{reg}_n(\pi, \theta_\star)
     = \mathbb{E}_{\theta_\star}\!\left[\|\theta_\star\|^2 - \langle A_{n+1}, \theta_\star \rangle^2\right]
     \leq \|\theta_\star\|^2 = r^2 \leq 1\,.$$
   On the other hand, when $n = d$ (which satisfies the stated hypothesis $n \geq d \geq 8$), the
   right-hand side of Theorem 4 evaluates to
   $$c \sqrt{\frac{d^3}{n}} = c d\,,$$
   which exceeds $1$ whenever $d > 1 / c$. Correspondingly, any choice $r^4 = \Theta(d^3 / n)$
   satisfies $r \in [0, 1]$ only when $n = \Omega(d^3)$ (for the repaired proof below, $r^4 =
   d^3 / (480 n)$ satisfies $r \in [0, 1]$ when $n \geq d^3 / 480$, and in particular for all
   $n \geq d^3$).
2. **Step 3 numerator/exponent typo (`rank-1.tex` lines 925–930)**: Substituting Step 1
   (denominator $\geq 3 d / 16$) and Step 2 (KL integral $\leq 3 n r^4 / d^2$) into the continuous
   Fano inequality (``, line 861) gives
   $$\int_{\mathbb{S}^{d-1}_r} \mathbb{P}_\theta(\mathcal{E}_\theta) \, \mathrm{d}\sigma(\theta)
     \leq \frac{\log 2 + 3 n r^4 / d^2}{3 d / 16}
     = \frac{16 \log 2}{3 d} + \frac{16 n r^4}{d^3}\,.$$
   The source display on line 929 omits the $\frac{16 \log 2}{3 d}$ term (which is at most
   $\frac{2 \log 2}{3} < 1/2$ for $d \geq 8$, leaving room $\frac{1}{2} - \frac{16 \log 2}{3 d}
   \geq \frac{1}{30}$) and writes $16 n r^2 / d^3$ in place of $16 n r^4 / d^3$. Choosing
   $r^4 = d^3 / (480 n)$ makes the right-hand side at most $\frac{2 \log 2}{3} + \frac{1}{30}
   \leq \frac{1}{2}$ for all $d \geq 8$.

#### Formalized counterexample and amended statements (`Papers/arxiv_2106_01660/LowerBound.lean`)

1. **Counterexample to the unguarded statement for every $c > 0$**:
   - `Papers.arxiv_2106_01660.thm_simple_lower_unguarded_counterexample` proves under standard
     Lean axioms that for every $c > 0$, there exist $d \geq 8$ and $n \geq d$ (specifically
     $d = \max(8, \lfloor 1/c \rfloor + 1)$ and $n = d$) such that the non-adaptive policy
     `zeroPolicy d n` satisfies
     $$\sup_{\theta_\star \in \mathbb{S}^{d-1}_r}
       \mathrm{reg}_n(\mathrm{zeroPolicy}(d, n), \theta_\star)
       < c \sqrt{\frac{d^3}{n}}$$
     for all $r \in [0, 1]$.
2. **Amended statement for $n \geq d^3$**:
   - `Papers.arxiv_2106_01660.thm_simple_lower` proves that for all $d \geq 8$ and $n \geq d^3$,
     there exists $r \in [0, 1]$ such that for every non-adaptive policy $\pi$,
     $$\sup_{\theta_\star \in \mathbb{S}^{d-1}_r} \mathrm{reg}_n(\pi, \theta_\star)
       \geq \frac{1}{176} \sqrt{\frac{d^3}{n}}\,.$$
3. **Amended clamped statement for all $n \geq d \geq 8$**:
   - `Papers.arxiv_2106_01660.thm_simple_lower_clamped` proves that for all $n \geq d \geq 8$,
     there exists $r \in [0, 1]$ (namely $r = \min(1, (d^3 / (480 n))^{1/4})$) such that for every
     non-adaptive policy $\pi$,
     $$\sup_{\theta_\star \in \mathbb{S}^{d-1}_r} \mathrm{reg}_n(\pi, \theta_\star)
       \geq \frac{1}{176} \min\!\left(1, \sqrt{\frac{d^3}{n}}\right)\,.$$

---

### 2. Theorem 10 (``, Appendix B, `rank-1.tex` lines 791–840, `arXiv:2106.01660v2`)

#### Source statement

In Appendix B, Theorem 10 (``, `rank-1.tex` lines 791–798, `arXiv:2106.01660v2`)
states that for any $\Theta \subseteq \mathbb{B}^d_1$, deterministic actions
$A_1, \dots, A_n \in \mathbb{B}^d_1$, independent $1$-sub-Gaussian noise $(\eta_t)_{t=1}^n$, true
parameter $\theta_\star \in \Theta$, and constrained least-squares minimizer
$\hat{\theta} \in \arg\min_{\theta \in \Theta} \sum_{t=1}^n (X_t - \langle A_t, \theta \rangle^2)^2$,
for every $\delta \in (0, 1)$,
$$\mathbb{P}\!\left(\sum_{t=1}^n \langle A_t, \hat{\theta} - \theta_\star \rangle^2
  \langle A_t, \hat{\theta} + \theta_\star \rangle^2
  \geq 9 \log\!\left(\frac{N_{1/(32n)}(\Theta)}{\delta}\right)\right) \leq \delta\,.$$

#### Note

In the proof of Theorem 10 (`rank-1.tex` line 818), the continuous minimizer $\hat{\theta}$ is
replaced inside the stochastic cross term
$\sum_{t=1}^n \eta_t \langle A_t, \hat{\theta} - \theta_\star \rangle \langle A_t, \hat{\theta} +
\theta_\star \rangle$ by the nearest $\varepsilon$-net point $\alpha \in \mathcal{C}$ without
controlling the stochastic oscillation
$\sum_{t=1}^n \eta_t (\langle A_t, \hat{\theta} \rangle^2 - \langle A_t, \alpha \rangle^2)$ within
the ball of radius $\varepsilon = 1/(32n)$. When $\Theta \subseteq \mathbb{B}^d_1$ has diameter at
most $1/(32n)$ (for example $\Theta = \overline{B}(\theta_\star, 1/(32n))$), a singleton set covers
$\Theta$ at scale $\varepsilon = 1/(32n)$, so $N_{1/(32n)}(\Theta) = 1$. As $\delta \to 1^-$, the
threshold $9 \log(N_{1/(32n)}(\Theta) / \delta) = 9 \log(1 / \delta)$ converges to $0$, whereas the
least-squares error on $\Theta$ remains bounded below by a strictly positive constant with
probability $1 > \delta$.

#### Formalized counterexample and amended statements (`LeastSquares.lean` and `SubspaceConcentration.lean`)

1. **Counterexample to the single-scale formula when $N_{1/(32n)}(\Theta) = 1$**:
   - `Papers.arxiv_2106_01660.thm_conc_single_scale_counterexample` proves under standard Lean
     axioms that for $d = 1$, $m = 1$, $\theta_\star = \frac{1}{2} e_1$, $A_1 = e_1$,
     $\Theta = \overline{B}(\theta_\star, 1/32) \subseteq \mathbb{B}^1_1$, and $1$-sub-Gaussian
     Rademacher noise $\eta_1 \in \{\pm 1\}$, the covering number satisfies $N_{1/32}(\Theta) = 1$,
     while for $\delta = \exp(-(31 / 1024)^2 / 9) \in (0, 1)$ every constrained least-squares
     minimizer $\hat{\theta}$ over $\Theta$ satisfies
     $$\mathbb{P}\!\left(\langle A_1, \hat{\theta} - \theta_\star \rangle^2
       \langle A_1, \hat{\theta} + \theta_\star \rangle^2
       \geq 9 \log\!\left(\frac{N_{1/32}(\Theta)}{\delta}\right)\right) = 1 > \delta\,.$$
2. **Amended Theorem 10 and unconditional Corollary 11**:
   - `Papers.arxiv_2106_01660.thm_conc_finite_cover` and
     `Papers.arxiv_2106_01660.thm_conc_discrete_leastSquares` prove the $9 \log(|\mathcal{C}| / \delta)$
     concentration bound for finite-cover and discrete-set constrained least-squares minimizers.
   - `Papers.arxiv_2106_01660.thm_conc` proves the repaired continuous-set concentration bound for
     arbitrary constrained least-squares minimizers over $\Theta \subseteq \mathbb{B}^d_1$ ($m \ge 1$)
     using Mathlib's `Metric.externalCoveringNumber`:
     $$\mathbb{P}\!\left(\mathcal{E}(A; \theta_\star, \hat{\theta}) \ge
       9 \left(4 + \log\!\left(\frac{N_{1/(32m)}(\Theta) + 2k^2}{\delta}\right)\right)\right)
       \le \delta\,,$$
     where $k = \dim(\mathrm{span}(A_1, \dots, A_m))$.
   - `Papers.arxiv_2106_01660.cor_conc_a`, `Papers.arxiv_2106_01660.cor_conc_b`, and
     `Papers.arxiv_2106_01660.cor_conc` prove Corollary 11 (``, `rank-1.tex`
     lines 845–851) unconditionally for arbitrary measurable constrained least-squares minimizers
     over any $\Theta \subseteq \mathbb{B}^d_1$ by combining a single $\varepsilon = 1/(32m)$ net
     on $\mathrm{span}(A_1, \dots, A_m)$ with Cauchy–Schwarz and Parseval's identity over an
     orthonormal basis of $\mathrm{span}(A_1, \dots, A_m)$.

---

### 3. Appendix C Spherical Moment Displays (`rank-1.tex` line 912, `arXiv:2106.01660v2`)

#### Source statement

In Appendix C (`rank-1.tex` line 912, `arXiv:2106.01660v2`), for an action $A_t \in \mathbb{B}^d_1$
and $\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)$, the displayed equations write:
$$\int_{\mathbb{S}^{d-1}_r} \langle A_t, \theta \rangle^4 \, \mathrm{d}\sigma(\theta)
  = \frac{3 r^4}{d^2 + 2d}\,, \qquad
  \int_{\mathbb{S}^{d-1}_r} \langle A_t, \theta \rangle^2 \, \mathrm{d}\sigma(\theta)
  = \frac{1}{d^2}\,.$$

#### Note

For general $A_t \in \mathbb{R}^d$ and $\theta \sim \mathrm{Unif}(\mathbb{S}^{d-1}_r)$, the exact
second and fourth moments are $\|A_t\|^2 r^2 / d$ and $3 \|A_t\|^4 r^4 / (d^2 + 2d)$ (as used in
Section 3, lines 327 and 343, and Section 8, line 651). In particular, the second moment has
denominator $d$ (with factor $\|A_t\|^2 r^2$) rather than $d^2$, and for $A_t \in \mathbb{B}^d_1$
with $\|A_t\| < 1$ the fourth moment is strictly less than $3 r^4 / (d^2 + 2d)$ (so the upper bound
$\leq 3 r^4 / (d^2 + 2d)$ used in `` (`rank-1.tex` line 918) holds as an
inequality).

#### Formalized counterexamples and amended statements (`Papers/arxiv_2106_01660/SphericalMoments.lean`)

1. **Counterexamples to the literal displays**:
   - `Papers.arxiv_2106_01660.appendix_c_second_moment_typo_counterexample` shows that for
     $d = 8$, $r = 1$, and $A_t = e_0 \in \mathbb{B}^8_1$,
     $\int \langle A_t, \theta \rangle^2 \, \mathrm{d}\sigma(\theta) = 1/8 \neq 1/64$.
   - `Papers.arxiv_2106_01660.appendix_c_fourth_moment_equality_counterexample` shows that for
     $d = 8$, $r = 1$, and $A_t = 0 \in \mathbb{B}^8_1$,
     $\int \langle A_t, \theta \rangle^4 \, \mathrm{d}\sigma(\theta) = 0 \neq 3/80$.
2. **Exact identities and sharp upper bounds on $\mathbb{B}^d_1$**:
   - `Papers.arxiv_2106_01660.integral_inner_sq_uniformSphereMeasure` and
     `Papers.arxiv_2106_01660.integral_inner_sq_uniformSphereMeasure_le` prove
     $\int \langle a, \theta \rangle^2 \, \mathrm{d}\sigma(\theta) = \|a\|^2 r^2 / d \leq r^2 / d$.
   - `Papers.arxiv_2106_01660.integral_inner_pow_four_uniformSphereMeasure` and
     `Papers.arxiv_2106_01660.integral_inner_pow_four_uniformSphereMeasure_le` prove
     $\int \langle a, \theta \rangle^4 \, \mathrm{d}\sigma(\theta) = 3 \|a\|^4 r^4 / (d^2 + 2d)
     \leq 3 r^4 / (d^2 + 2d)$.

---

### 4. Section 1 Cumulative Regret Identity (`rank-1.tex` line 198, `arXiv:2106.01660v2`)

#### Source statement

In Section 1 (`rank-1.tex` lines 197–198, `arXiv:2106.01660v2`), the displayed identity for the
expected cumulative regret writes:
$$\mathrm{Reg}_n(\pi, \theta_\star)
  = \max_{a \in \mathbb{B}^d_1} \mathbb{E}\!\left[\sum_{t=1}^n
      \left(\langle a, \theta_\star \rangle^2 - \langle A_t, \theta_\star \rangle^2\right)\right]
  = r^2 - \mathbb{E}\!\left[\sum_{t=1}^n \langle A_t, \theta_\star \rangle^2\right]\,.$$

#### Note

Since $\max_{a \in \mathbb{B}^d_1} \langle a, \theta_\star \rangle^2 = \|\theta_\star\|^2 = r^2$
is summed over all $t = 1, \dots, n$, the leading term is $n r^2$ rather than $r^2$ (as correctly
written with the factor $n$ in Section 4, `rank-1.tex` line 421, Section 6, `rank-1.tex` line 634,
and Section 7, `lower_bound.tex` line 70). Whenever $n \ge 2$ and $r > 0$, the missing factor $n$
yields an incorrect identity.

#### Formalized counterexample and amended statement (`Papers/arxiv_2106_01660/Defs.lean`)

1. **Counterexample to the missing-$n$ formula**:
   - `Papers.arxiv_2106_01660.cumulativeRegret_missing_n_counterexample` proves under standard
     Lean axioms that for $d = 1$, $n = 2$, $r = 1$, $\theta_\star = e_0 \in \mathbb{S}^0_1$, and
     $\pi = \mathrm{zeroPolicy}(1, 2)$, one has
     $\mathrm{Reg}_2(\pi, \theta_\star) = 2 \neq 1^2 -
     \mathbb{E}[\sum_{t=1}^2 \langle A_t, \theta_\star \rangle^2]$.
2. **Exact identity**:
   - `Papers.arxiv_2106_01660.cumulativeRegret_eq` proves
     $\mathrm{Reg}_n(\pi, \theta) = n \|\theta\|^2 -
     \mathbb{E}[\sum_{t=1}^n \langle A_t, \theta \rangle^2]$.

---

### 5. Appendix A Lemma 8 (``, `rank-1.tex` lines 753–758, `arXiv:2106.01660v2`)

#### Source statement

In Appendix A, Lemma 8 (``, `rank-1.tex` lines 753–758, `arXiv:2106.01660v2`)
states that for independent standard Gaussian random variables $(X_t)_{t=1}^n$ and constants
$(a_t)_{t=1}^n$,
$$\mathbb{P}\!\left(\left|\frac{1}{n} \sum_{t=1}^n a_t X_t\right|
  \geq \sqrt{\frac{2 \sum_{t=1}^n a_t^2 \log(2/\delta)}{n}}\right) \leq \delta\,.$$

#### Note

1. **Degenerate all-zero weight vector $a = 0$**: When $a_t = 0$ for all $t \in [n]$, both
   $|\frac{1}{n} \sum_{t=1}^n a_t X_t|$ and $\sqrt{2 \sum_{t=1}^n a_t^2 \log(2/\delta) / n}$ equal
   $0$, so the weak-inequality event $\{0 \geq 0\}$ equals the entire sample space and has
   probability $1 > \delta$ for every $\delta \in (0, 1)$. Either a non-zero weight assumption
   ($\exists t, a_t \neq 0$) or replacing $\geq$ with strict inequality $>$ inside the event is
   needed.
2. **Denominator $n$ vs. $n^2$**: Since $\mathrm{Var}(\frac{1}{n} \sum_{t=1}^n a_t X_t) =
   \frac{1}{n^2} \sum_{t=1}^n a_t^2$, the sharper bound carries denominator $n^2$ inside the
   square root, which for $n \ge 1$ is strictly tighter than the literal denominator $n$ and implies
   the stated $n$-denominator bound when non-degenerate.

#### Formalized counterexample and amended statements (`Papers/arxiv_2106_01660/Defs.lean`)

1. **Counterexample at $a = 0$**:
   - `Papers.arxiv_2106_01660.lem_gaussian_zero_weights_counterexample` proves under standard Lean
     axioms that for $n = 1$, $a = 0$, and $\delta = 1/2 \in (0, 1)$, the weak-inequality event
     has probability $1 > \delta$.
2. **Non-zero weight and strict-inequality variants**:
   - `Papers.arxiv_2106_01660.lem_gaussian_sharp` and
     `Papers.arxiv_2106_01660.lem_gaussian` prove the weak-inequality $n^2$-denominator and
     literal $n$-denominator tail bounds under the explicit assumption `∃ t : Fin n, a t ≠ 0`.
   - `Papers.arxiv_2106_01660.lem_gaussian_sharp_gt` and
     `Papers.arxiv_2106_01660.lem_gaussian_gt` prove the strict-inequality tail bounds for all
     arbitrary weight vectors $a \in \mathbb{R}^n$ without requiring `∃ t, a t ≠ 0`.

## Source & Attribution

- **Title**: *Bandit Phase Retrieval*
- **Author(s)**: Tor Lattimore, Botao Hao
- **Copyright**: Copyright © 2021 Tor Lattimore, Botao Hao (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2106.01660> (`arXiv:2106.01660v2`); arXiv stat.ML (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2106_01660/` and
  `Papers/arxiv_2106_01660.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from the source preprint `arXiv:2106.01660v2`. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes the results of `arXiv:2106.01660v2` on the stochastic $d$-dimensional
bandit phase retrieval problem under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

In each round $t \in \{1, \dots, n\}$, the learner chooses an action $A_t$ from the closed unit
Euclidean ball $\mathbb{B}^d_1 = \{a \in \mathbb{R}^d : \|a\|_2 \le 1\}$ and observes
$$X_t = \langle A_t, \theta_\star \rangle^2 + \eta_t\,,$$
where $\theta_\star \in \mathbb{S}^{d-1}_r = \{\theta \in \mathbb{R}^d : \|\theta\|_2 = r\}$ with
$r \in [0, 1]$ and $(\eta_t)_{t=1}^n$ are independent standard Gaussian random variables.

All theorems across the twelve modules in `Papers/arxiv_2106_01660/` are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero
imported megatheorems. In Section 6, the full adaptive two-stage Warm-Start + Explore-Then-Commit
policy (`warmStartETCPolicy` in `RegretUpperBounds.lean`) combines the causal Stage-1 warm-start
procedure (`WarmStartExecution.lean`, Theorem 6 `thm_warm` in `WarmStartTheorem.lean`) with the
Householder-aligned Stage-2 Explore-Then-Commit algorithm (Theorem 5 `thm_opt` in
`ExploreThenCommit.lean`) and the online-to-batch uniform round-sampling reduction to prove both
Theorem 1 (`thm_main`, `thm_main_exists`) and Theorem 3 (`thm_simple_upper`,
`thm_simple_upper_exists`). Five mathematical discrepancies in `arXiv:2106.01660v2` (the
omitted factor $n$ in the Section 1 cumulative regret formula on line 198, the unguarded
$n \ge d \ge 8$ regime and Step 3 exponent typo in Theorem 4 ``, the
degenerate $a = 0$ weak-inequality failure and $n$-vs-$n^2$ denominator in Appendix A Lemma 8
``, the single-scale covering-number threshold in Theorem 10 ``
when $N_{1/(32n)}(\Theta) = 1$, and the displayed second and fourth spherical moment equations on
line 912 of Appendix C) are documented with formal counterexamples and amended theorems in
`## Formalization Notes`.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_01660/Defs.lean` | Section 1, Section 4 (``), Appendix A (``, ``) | Euclidean carriers $\mathbb{B}^d_r$ and $\mathbb{S}^{d-1}_r$, Gaussian and uniform spherical measures, adaptive and non-adaptive randomized policies, cumulative and simple regret (with `cumulativeRegret_missing_n_counterexample`), quartic least-squares loss, Lemma 7 (`lem_curve`), and Lemma 8 (`lem_gaussian`, `lem_gaussian_sharp`, `lem_gaussian_zero_weights_counterexample`). |
| `Papers/arxiv_2106_01660/SphericalMoments.lean` | Section 3 (``), Section 5 (Step 5), Section 7, Section 8, Appendix A (``), Appendix C | Orthogonal invariance of Gaussian and uniform spherical measures, exact second and fourth spherical moments, Section 3 information-gain and Section 8 unknown-radius variance identities, Lemma 9 (`lem_sphere`), and exponential spherical cap concentration $\mathbb{P}(\langle a, \theta \rangle^2 \ge \frac{3}{4} r^2) \le \exp(-3d/16)$. |
| `Papers/arxiv_2106_01660/LeastSquares.lean` | Appendix B (``, ``) | Independent $1$-sub-Gaussian noise (`IsIndepSubgaussianNoise`), quartic phase-retrieval prediction error (`phaseRetrievalError`), $\varepsilon$-net perturbation algebra, finite-cover and discrete least-squares concentration inequalities (`thm_conc_finite_cover`, `thm_conc_discrete_leastSquares`), and the single-scale covering-number counterexample (`thm_conc_single_scale_counterexample`) using Mathlib's `Metric.externalCoveringNumber`. |
| `Papers/arxiv_2106_01660/SubspaceConcentration.lean` | Appendix B (``, ``) | Volumetric covering-number bounds, repaired continuous covering-number concentration inequality (`thm_conc`) with additive $2k^2$ budget, and unconditional subspace-dimension concentration bounds in probability and expectation (`cor_conc_a`, `cor_conc_b`, `cor_conc`, `cor_conc_b_ambient_dim`). |
| `Papers/arxiv_2106_01660/ExploreThenCommit.lean` | Section 4 (``, ``), Section 6 (``) | Explore-then-commit cyclic exploration schedule, constrained least-squares set (`clsConstraintSet`), estimation error bounds (`eq_alg1`, `eq_alg2`), measurable least-squares estimator (`measurableLeastSquaresEstimator`), Theorem 5 (`thm_opt`, `thm_opt_sixty_four`), and Section 6 online-to-batch simple regret reduction (`onlineToBatchPolicy`, `simpleRegret_uniformSample_eq_cumulativeRegret_div`, `minimaxSimpleRegret_le_div_of_cumulativeRegret_le`, `simpleRegret_etcPolicy_le`). |
| `Papers/arxiv_2106_01660/WarmStart.lean` | Section 5 (``, ``) | Algorithm 1 warm-start parameters and 3-action batch design, pairwise-orthogonal invariant (`IsWarmValidSet`), and Steps 1–5 (`step1_warm_correctness`, `step2_eq_warm0`, `step2_eq_warm1`, `step3_warm_base_case`, `step4_eq_warm`, `step4_warm_inductive_step`, `step5_sample_antiConc`). |
| `Papers/arxiv_2106_01660/WarmStartSubspace.lean` | Section 5 (``, ``) | 2D-reduced subspace constrained least-squares estimator (`warmSubspaceEstimator`), explicit Gram–Schmidt orthogonal projections (`gramSchmidtProj`), stage batch lengths, global and prefix bad-noise union bounds (`badNoiseSeqUnion`, `badNoiseUpTo`), and harmonic batch-length budget (`sum_warmStageBatchLen_le`). |
| `Papers/arxiv_2106_01660/WarmStartLoop.lean` | Section 5 (``, ``) | Warm-start loop transition operator (`warmObsStep`), Borel measurability invariants, environment stopping time (`warmStoppingTime`), output direction (`warmOutputAction`), and noise-prefix locality (`warmStoppingTime_eq_iff_agree_lt`). |
| `Papers/arxiv_2106_01660/WarmStartTheorem.lean` | Section 5 (``), Section 6 | Inductive good-state invariant, Theorem 6 (`thm_warm_part1`, `thm_warm_part2`, `thm_warm`), and Stage-1 warm-start expected regret bounds (`warm_expected_regret_bound`, `stage1_warm_regret_le`). |
| `Papers/arxiv_2106_01660/WarmStartExecution.lean` | Section 5 (``) | Causal online warm-start state machine (`warmCausalHasHalted`, `warmCausalStopRound`, `warmCausalOutput`, `warmCausalPhaseAction`), adaptive Stage-1 policy (`warmBasePolicy`), and prefix synchronization with `warmStoppingTime` and `warmOutputAction` (`warmCausal_prefix_sync`). |
| `Papers/arxiv_2106_01660/RegretUpperBounds.lean` | Section 1 (``, ``), Section 6 (``) | Householder reflection alignment (`unitVecExchange`), full adaptive two-stage policy (`warmStartETCBasePolicy`, `warmStartETCPolicy`), Stage-1 + Stage-2 conditional regret decomposition, Theorem 1 (`thm_main`, `thm_main_exists`), and Theorem 3 (`thm_simple_upper`, `thm_simple_upper_exists`). |
| `Papers/arxiv_2106_01660/LowerBound.lean` | Section 1 (``, ``), Section 7 (``), Appendix C (``) | Log-likelihood process $Z_t$, triangular Gaussian change of measure, stopping-time decomposition into Bounds (A) and (B), Theorem 2 (`thm_lower`, `thm_lower_exists`), continuous Fano inequality (`eqn_fano`), non-adaptive KL divergence bound (`eqn_kl_bound`), and Theorem 4 counterexample and repairs (`thm_simple_lower_unguarded_counterexample`, `thm_simple_lower`, `thm_simple_lower_clamped`). |

## Source-to-Lean Fidelity Table

| Source Item | Kind | Source Location | Lean Declaration | Module | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Cumulative regret $\mathrm{Reg}_n(\pi, \theta_\star)$ | Definition / Identity | Section 1, `rank-1.tex` line 198 | `Papers.arxiv_2106_01660.cumulativeRegret`, `Papers.arxiv_2106_01660.cumulativeRegret_eq`, `Papers.arxiv_2106_01660.cumulativeRegret_missing_n_counterexample` | `Defs.lean` | Formalized (with formalization note counterexample) | Includes factor $n$ before $\|\theta_\star\|^2 = r^2$ (`n * ‖θ‖^2 - E[∑ ⟨A_t, θ⟩^2]`; `## Formalization Notes`). |
| Minimax cumulative regret $\mathrm{Reg}_n^\star$ | Definition | Section 1, `rank-1.tex` line 200 | `Papers.arxiv_2106_01660.minimaxRegret` | `Defs.lean` | Formalized | $\sup_{r \in [0, 1]} \inf_\pi \sup_{\theta \in \mathbb{S}^{d-1}_r} \mathrm{Reg}_n(\pi, \theta)$. |
| Simple regret $\mathrm{reg}_n(\pi, \theta_\star)$ and $\mathrm{reg}_n^\star$ | Definition / Identity | Section 1, `rank-1.tex` line 206 | `Papers.arxiv_2106_01660.simpleRegret`, `Papers.arxiv_2106_01660.simpleRegret_eq`, `Papers.arxiv_2106_01660.minimaxSimpleRegret` | `Defs.lean` | Formalized | Evaluated on recommended action $A_{n+1}$. |
| Theorem 1 (``) | Theorem | Section 1, `rank-1.tex` line 217; Section 6, lines 610–624 | `Papers.arxiv_2106_01660.thm_main`, `Papers.arxiv_2106_01660.thm_main_exists`, `Papers.arxiv_2106_01660.warmStartETCPolicy_cumulativeRegret_le` | `RegretUpperBounds.lean` | Formalized | Full two-stage policy `warmStartETCPolicy` proving $\mathrm{Reg}_n^\star \le C_{\mathrm{main}} d \sqrt{n \log n \log d}$ for all $d \in \mathbb{N}$ and $n \ge 2$. |
| Theorem 2 (``) | Theorem | Section 1, `rank-1.tex` line 221; Section 7, `lower_bound.tex` lines 10–75 | `Papers.arxiv_2106_01660.thm_lower`, `Papers.arxiv_2106_01660.thm_lower_exists` | `LowerBound.lean` | Formalized | Proves $\mathrm{Reg}_n^\star \ge \frac{1}{64} d \sqrt{n}$ for all $d \ge 32, n \ge d^2$. |
| Theorem 3 (``) | Theorem | Section 1, `rank-1.tex` line 226; Section 6, lines 629–638 | `Papers.arxiv_2106_01660.thm_simple_upper`, `Papers.arxiv_2106_01660.thm_simple_upper_exists`, `Papers.arxiv_2106_01660.warmStartETCPolicy_simpleRegret_le` | `RegretUpperBounds.lean`, `ExploreThenCommit.lean` | Formalized | Online-to-batch reduction applied to `warmStartETCBasePolicy` proving $\mathrm{reg}_n^\star \le C_{\mathrm{main}} d \sqrt{\log n \log d / n}$ for all $d \in \mathbb{N}, n \ge 2$. |
| Theorem 4 (``) | Theorem | Section 1, `rank-1.tex` line 231; Appendix C, lines 853–940 | `Papers.arxiv_2106_01660.thm_simple_lower`, `Papers.arxiv_2106_01660.thm_simple_lower_clamped`, `Papers.arxiv_2106_01660.thm_simple_lower_unguarded_counterexample` | `LowerBound.lean` | Formalized (with formalization note repair) | Counterexample at $n = d$ for unguarded $n \ge d \ge 8$; repaired for $n \ge d^3$ and in clamped form $\min(1, \sqrt{d^3/n})$ for all $n \ge d \ge 8$ (`## Formalization Notes`). |
| Information-gain variance proxy (``) | Equation / Identity | Section 3, `rank-1.tex` lines 329–355 | `Papers.arxiv_2106_01660.eqn_information_gain`, `Papers.arxiv_2106_01660.eqn_information_gain_le`, `Papers.arxiv_2106_01660.bayesian_initial_action_regret` | `SphericalMoments.lean` | Formalized | Exact variance identity $\frac{1}{2} \mathbb{V}[\langle A, \theta \rangle^2] = \frac{(d-1) r^4 \|A\|^4}{d^2(d+2)}$ and Bayesian initial regret $r^2(1 - \|A\|^2/d)$. |
| Theorem 5 (``) | Theorem | Section 4, `rank-1.tex` line 367 | `Papers.arxiv_2106_01660.thm_opt`, `Papers.arxiv_2106_01660.thm_opt_sixty_four` | `ExploreThenCommit.lean` | Formalized | Proves $\mathrm{Reg}_n(\pi_{\mathrm{ETC}}, \theta_\star) \le (C_{\mathrm{opt}}/\alpha^2) d \sqrt{n \log n}$ when $\langle \widehat{A}_w, \theta_\star \rangle^2 \ge \alpha r^2$. |
| Constrained least-squares estimator (``) | Definition / Existence | Section 4, `rank-1.tex` line 381 | `Papers.arxiv_2106_01660.clsConstraintSet`, `Papers.arxiv_2106_01660.measurableLeastSquaresEstimator`, `Papers.arxiv_2106_01660.isLeastSquaresEstimator_measurableLeastSquaresEstimator` | `ExploreThenCommit.lean` | Formalized | Measurable argmin selection over compact constraint set $\Theta \subseteq \mathbb{B}^d_1$. |
| Section 4 error lower bounds (``, ``) | Inequalities | Section 4, `rank-1.tex` lines 390–410 | `Papers.arxiv_2106_01660.eq_alg1`, `Papers.arxiv_2106_01660.eq_alg2_pointwise`, `Papers.arxiv_2106_01660.eq_alg2` | `ExploreThenCommit.lean` | Formalized | Relates quartic prediction error to $\sum_t \langle A_t, \hat{\theta} - \theta_\star \rangle^2$ and $\|\hat{\theta} - \theta_\star\|^2$. |
| Theorem 6 (``) | Theorem | Section 5, `rank-1.tex` line 434 | `Papers.arxiv_2106_01660.thm_warm`, `Papers.arxiv_2106_01660.thm_warm_part1`, `Papers.arxiv_2106_01660.thm_warm_part2` | `WarmStartTheorem.lean` | Formalized | Parts (1) and (2) of the warm-start expected stopping-time bound and alignment guarantee $\langle \widehat{A}_w, \theta_\star \rangle^2 \ge r^2 / 64$. |
| Warm-start Algorithm 1 & Steps 1–5 (``, ``, ``, ``) | Algorithm / Lemmas | Section 5, `rank-1.tex` lines 456–606 | `Papers.arxiv_2106_01660.step1_warm_correctness`, `Papers.arxiv_2106_01660.step2_eq_warm0`, `Papers.arxiv_2106_01660.step2_eq_warm1`, `Papers.arxiv_2106_01660.step3_warm_base_case`, `Papers.arxiv_2106_01660.step4_eq_warm`, `Papers.arxiv_2106_01660.step4_warm_inductive_step`, `Papers.arxiv_2106_01660.step5_sample_antiConc`, `Papers.arxiv_2106_01660.warmBasePolicy`, `Papers.arxiv_2106_01660.warmCausal_prefix_sync` | `WarmStart.lean`, `WarmStartSubspace.lean`, `WarmStartLoop.lean`, `WarmStartExecution.lean` | Formalized | Complete causal online implementation and 5-step inductive proof of Algorithm 1 and Theorem 6. |
| Section 7 stopping-time decomposition and Bounds (A), (B) | Lemmas / Inequalities | Section 7, `lower_bound.tex` lines 16–74 | `Papers.arxiv_2106_01660.integral_uniformSphereMeasure_playedAction_pow_four_indicator_le`, `Papers.arxiv_2106_01660.stoppingEvent_subset_union`, `Papers.arxiv_2106_01660.measureReal_bound_A_le_quarter`, `Papers.arxiv_2106_01660.integral_measureReal_bound_B_le_quarter`, `Papers.arxiv_2106_01660.exists_mem_euclideanSphere_cumulativeRegret_ge` | `LowerBound.lean` | Formalized | Triangular Gaussian change of measure, stopped exponential martingale Markov bound, and fourth-to-second moment Cauchy–Schwarz lower bound. |
| Unknown-radius spherical reward mean and variance | Identities | Section 8, `rank-1.tex` lines 648–654 | `Papers.arxiv_2106_01660.unknown_radius_reward_mean`, `Papers.arxiv_2106_01660.unknown_radius_reward_variance`, `Papers.arxiv_2106_01660.unknown_radius_reward_variance_of_norm_eq_one` | `SphericalMoments.lean` | Formalized | $\mathbb{E}[\langle A, \theta_\star \rangle^2] = \|\theta_\star\|^2/d$ and $\mathbb{V}[X] = 1 + \frac{2(d-1)\|\theta_\star\|^4}{d^2(d+2)}$. |
| Lemma 7 (``) | Lemma | Appendix A, `rank-1.tex` line 749 | `Papers.arxiv_2106_01660.lem_curve`, `Papers.arxiv_2106_01660.sq_inner_unit_sub_sq_inner_le` | `Defs.lean` | Formalized | Proves $\|\theta/\|\theta\| - \varphi/\|\varphi\|\| \le 2 \|\theta - \varphi\| / \|\theta\|$ and $\|\theta\|^2 - \langle \varphi/\|\varphi\|, \theta \rangle^2 \le 4 \|\theta - \varphi\|^2$. |
| Lemma 8 (``) | Lemma | Appendix A, `rank-1.tex` line 753 | `Papers.arxiv_2106_01660.lem_gaussian_sharp`, `Papers.arxiv_2106_01660.lem_gaussian`, `Papers.arxiv_2106_01660.lem_gaussian_sharp_gt`, `Papers.arxiv_2106_01660.lem_gaussian_gt`, `Papers.arxiv_2106_01660.lem_gaussian_zero_weights_counterexample` | `Defs.lean` | Formalized (with formalization note counterexample) | Counterexample at $a = 0, \delta = 1/2$; non-zero weight (`∃ t, a t ≠ 0`) weak-inequality and arbitrary-weight strict-inequality Gaussian tail bounds (`## Formalization Notes`). |
| Lemma 9 (``) | Lemma | Appendix A, `rank-1.tex` line 760 | `Papers.arxiv_2106_01660.lem_sphere`, `Papers.arxiv_2106_01660.lem_sphere_three_mul`, `Papers.arxiv_2106_01660.lem_sphere_subspace_proj` | `SphericalMoments.lean` | Formalized | Subspace unit-sphere anti-concentration via Paley–Zygmund inequality and exact fourth spherical moment. |
| Theorem 10 (``) | Theorem | Appendix B, `rank-1.tex` line 791 | `Papers.arxiv_2106_01660.thm_conc`, `Papers.arxiv_2106_01660.thm_conc_finite_cover`, `Papers.arxiv_2106_01660.thm_conc_discrete_leastSquares`, `Papers.arxiv_2106_01660.thm_conc_single_scale_counterexample` | `LeastSquares.lean`, `SubspaceConcentration.lean` | Formalized (with formalization note repair) | Counterexample when $N_{1/(32n)}(\Theta) = 1$; repaired finite-cover (`LeastSquares.lean`) and continuous `Metric.externalCoveringNumber` + $2k^2$ concentration bounds (`SubspaceConcentration.lean`; `## Formalization Notes`). |
| Corollary 11 (``) | Corollary | Appendix B, `rank-1.tex` line 845 | `Papers.arxiv_2106_01660.cor_conc_a`, `Papers.arxiv_2106_01660.cor_conc_b`, `Papers.arxiv_2106_01660.cor_conc`, `Papers.arxiv_2106_01660.cor_conc_b_ambient_dim` | `SubspaceConcentration.lean` | Formalized | Unconditional high-probability and expectation bounds for arbitrary measurable constrained least-squares minimizers over $\Theta \subseteq \mathbb{B}^d_1$. |
| Continuous Fano inequality (``) | Inequality | Appendix C, `rank-1.tex` line 860 | `Papers.arxiv_2106_01660.eqn_fano`, `Papers.arxiv_2106_01660.eqn_fano_of_le` | `LowerBound.lean` | Formalized | Proved via data-processing inequality for KL divergence and binary KL lower bound. |
| Spherical cap denominator bound (``) | Inequality | Appendix C, `rank-1.tex` lines 870–882 | `Papers.arxiv_2106_01660.uniformSphereMeasure_inner_sq_ge_three_quarters_le`, `Papers.arxiv_2106_01660.app_lower_step1_denom_le`, `Papers.arxiv_2106_01660.app_lower_step1_denom_ge` | `SphericalMoments.lean`, `LowerBound.lean` | Formalized | Proves $\mathbb{P}_0(\langle A_{n+1}, \theta \rangle^2 \ge \frac{3}{4} r^2) \le \exp(-3d/16)$ for $d \ge 8$. |
| Non-adaptive KL divergence bound (``) | Inequality | Appendix C, `rank-1.tex` lines 899–918 | `Papers.arxiv_2106_01660.klDiv_nonAdaptive_conditional_eq`, `Papers.arxiv_2106_01660.eqn_kl_bound_sharp`, `Papers.arxiv_2106_01660.eqn_kl_bound` | `LowerBound.lean` | Formalized | Exact conditional Gaussian KL divergence identity and integrated spherical fourth-moment bound $\le 3 n r^4 / d^2$. |
