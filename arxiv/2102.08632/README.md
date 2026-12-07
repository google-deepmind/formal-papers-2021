# Random Sampling and Reconstruction in Reproducing Kernel Subspace of Mixed Lebesgue Spaces (`arXiv:2102.08632v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical discrepancies identified during the Lean 4 formalization of
Prashant Goyal, Dhiraj Patel, and Sivananthan Sampath, *Random sampling and reconstruction in
reproducing kernel subspace of mixed Lebesgue spaces* (`arXiv:2102.08632v2`, compiled source
`Random.tex`). Each entry below includes an explicit Lean 4
counterexample on genuine continuous compactly supported reproducing kernel subspaces satisfying
every standing hypothesis of the paper (`ErrataCore.lean` and `Errata.lean`), together with the
corresponding amended theorem in the formalization.

---

### 1. Lemma 3.1 (`Random.tex:179–188`): Missing `1 / (n + 2)` exponent in the `N`-threshold

- **Source location**: `Random.tex`, Lemma 3.1 (`179–188`)
  and proof step at lines `270–281`.
- **Source statement**: For $\varepsilon > 0$ and $f \in V$ with $\|f\|_{L^{p,q}} = 1$,
  $\|f - f_N\|_{L^{p,q}(C_{R,S})} < \varepsilon$ is claimed whenever
  $$N > R + S + \frac{2}{n} + B C 4^{\frac{n}{p'} + \frac{1}{q'} + \frac{1}{2}} \Big( 2(4n^{-1} + S + 1)^{nq} + (4n^{-1} + R + 1)^q \Big)^{\frac{1}{q}} R^{\frac{n}{q}} S^{\frac{1}{q}} \varepsilon^{-\frac{1}{n+2}}.$$
- **Note**: In the step from `Random.tex:275` to `Random.tex:280`, the exponent
  $1/(n + 2)$ is applied only to $\varepsilon^{-1}$ rather than to the full prefactor
  $M_0 / \varepsilon$ (and $R^{n/q}$ appears instead of $R^{n/p}$). Consequently, when the product
  of the prefactor and $(R, S)$ is small enough relative to $(4 - R - S - 2/n)^{-(n+2)}$ while $R$
  is small, the stated inequality holds at $N = 4$ even though $\|f - f_N\|_{L^{p,q}(C_{R,S})} \ge
  \varepsilon$. (Proof line `215` also writes $\delta/2$ for $\eta/2$, and line `226` writes
  $d\eta/2$ for $n\eta/2$.)
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2102_08632.erratum_lemma3_1_threshold_counterexample`
  exhibits at $n = 1, p = q = 2$ a rank-1 reproducing kernel $K(z, w) = \psi(z)\psi(w)$ with
  $\psi \in V$, $\|\psi\|_{L^{2,2}} = 1$, lattice $\Gamma = (\mathbb{Z}/2)^2$, $\eta = 1$, and
  dual frame $\tilde{\Phi}$ realizing eqs. (3)–(4) (`Random.tex:156–162`) where the claimed
  threshold is strictly below $N = 4$ yet $\|f - f_N\|_{L^{2,2}(C_{R,R})} = R/8 = \varepsilon$.
- **Amended formalization**: `Papers.arxiv_2102_08632.lemma3_1_sup_repaired` and
  `Papers.arxiv_2102_08632.lemma3_1_repaired` (`Papers/arxiv_2102_08632/FiniteDimApprox.lean`),
  applying the $1/(n + 2)$ exponent to the entire constant-volume ratio and using $R^{n/p} S^{1/q}$.

---

### 2. Lemma 3.3 (`Random.tex:289–295`): Exponent in the concentration denominator

- **Source location**: `Random.tex`, Lemma 3.3 (`289–295`).
- **Source statement**: For $f \in V(R, S, \delta) := \{ f \in V^\star(R, S, \delta) : \|f\|_{L^{p,q}} = 1 \}$,
  the paper states
  $$\|f\|_{L^{\infty,\infty}(C_{R,S})} \le D \|f\|_{L^{p,q}(C_{R,S})}, \qquad D = \frac{\sup_{(x,y) \in C_{R,S}} \|K(x,y,\cdot,\cdot)\|_{L^{p',q'}(\mathbb{R}^{n+1})}}{(1 - \delta)^{1/q}}.$$
- **Note**: For $f \in V^\star(R, S, \delta)$ we have $\|f\|_{L^{p,q}} \le (1 - \delta)^{-1}
  \|f\|_{L^{p,q}(C_{R,S})}$, so Hölder's inequality $|f(z)| \le \|K(z,\cdot)\|_{L^{p',q'}}
  \|f\|_{L^{p,q}}$ yields the denominator $(1 - \delta)^1$ rather than $(1 - \delta)^{1/q}$. Because
  $(1 - \delta)^{1/q} > 1 - \delta$ when $0 < \delta < 1$ and $q > 1$, the stated constant can be
  strictly smaller than $\|f\|_{L^{\infty,\infty}(C_{R,S})} / \|f\|_{L^{p,q}(C_{R,S})}$.
- **Counterexample (`ErrataCore.lean`)**:
  `Papers.arxiv_2102_08632.erratum_lemma3_3_denominator_counterexample` constructs at
  $n = 1, p = q = 2, \delta = 1/2, R = S = 1$ a continuous compactly supported rank-1 kernel $K$
  whose generator $\psi \in V(1, 1, 1/2)$ satisfies $\|\psi\|_{2,2,C_{1,1}} = 1/2$,
  $\sup_{C_{1,1}} \|K(z, \cdot)\|_{2,2} = 1$, and $\|\psi\|_{\infty,\infty,C_{1,1}} = 1 >
  \frac{1}{(1 - 1/2)^{1/2}} \cdot \frac{1}{2} = 2^{-1/2}$.
- **Amended formalization**: `Papers.arxiv_2102_08632.lemma3_3_repaired`
  (`Papers/arxiv_2102_08632/CompactnessCovering.lean`), using the sharp denominator $(1 - \delta)$.

---

### 3. Lemma 4.1(3) and Theorem 4.5 (`Random.tex:342, 507–546`): Swapped exponents in `R` and `S`

- **Source location**: `Random.tex`, Lemma 4.1(3) (`342`)
  and Theorem 4.5 (`507–546`).
- **Source statement**: Lemma 4.1(3) states
  $$\|f\|_{L^{p,q}(C_{R,S})}^{pq} \le R^{(p-1)n} S^{q-1} D^{pq-1} \|f\|_{L^{1,1}(C_{R,S})},$$
  and Theorem 4.5 uses the resulting factors $R^{np} S^q$ (`Random.tex:510, 515`).
- **Note**: On $C_{R,S} = [-R/2, R/2]^n \times [-S/2, S/2]$, slicing in $x$ gives
  $\|f(\cdot, y)\|_{L^p}^q \le (\|f\|_{L^{\infty,\infty}(C_{R,S})} R^{n/p})^{q-1}
  \|f(\cdot, y)\|_{L^p}$, and Hölder in $y$ gives
  $(\int \|f(\cdot, y)\|_{L^p}\,dy)^p \le S^{p-1} \int \|f(\cdot, y)\|_{L^p}^p\,dy
  \le S^{p-1} \|f\|_{L^{\infty,\infty}(C_{R,S})}^{p-1} \|f\|_{L^{1,1}(C_{R,S})}$, yielding
  $$\|f\|_{L^{p,q}(C_{R,S})}^{pq} \le R^{n(q-1)} S^{p-1} \|f\|_{L^{\infty,\infty}(C_{R,S})}^{pq-1} \|f\|_{L^{1,1}(C_{R,S})}$$
  with exponents $R^{n(q-1)} S^{p-1}$ rather than $R^{(p-1)n} S^{q-1}$ whenever $p \ne q$.
  Consequently, Theorem 4.5 also inherits $R^{nq} S^p$ in place of $R^{np} S^q$ (and additionally
  at the boundary when $V(R, S, \delta) = \emptyset$, so $D = 0$ is possible if nonemptiness is
  not assumed; in our amended Theorem 4.5 that case holds trivially with probability $1$).
- **Counterexample (`ErrataCore.lean`)**:
  `Papers.arxiv_2102_08632.erratum_lemma4_1_part3_exponent_counterexample` constructs at
  $n = 1, p = 1, q = 2, R = 1000, S = 1, \delta = 1/2$ a continuous compactly supported rank-1
  kernel $K$ with $f \in V(1000, 1, 1/2)$ such that $D = 1/225$, $\|f\|_{1,1,C_{1000,1}} = 3/4$,
  $\|f\|_{1,2,C_{1000,1}} = 1$, contradicting
  $1000^{(1-1)\cdot 1} \cdot 1^{2-1} \cdot D^{2-1} (3/4) = 1/300 < 1$, and also showing that the
  stated Theorem 4.5 lower sampling bound fails deterministically for every grid $(x_i, y_j)$.
- **Amended formalization**: `Papers.arxiv_2102_08632.lemma4_1_3_repaired` and
  `Papers.arxiv_2102_08632.lemma4_1_3_unitConcentrated`
  (`Papers/arxiv_2102_08632/RandomSampling.lean`), and
  `Papers.arxiv_2102_08632.thm4_4_sampling_repaired` (`Papers/arxiv_2102_08632/MainSampling.lean`).

---

### 4. Lemma 4.2(d) (`Random.tex:355, 385–391`): Missing factor `2`

- **Source location**: `Random.tex`, Lemma 4.2(d) (`355`)
  and proof lines `385–391`.
- **Source statement**: For $f, g \in V$ with $\|f\|_{L^{p,q}} = \|g\|_{L^{p,q}} = 1$,
  $$\|Z_{i,j}(f) - Z_{i,j}(g)\|_{\ell^{\infty,\infty}} \le \|f - g\|_{L^{\infty,\infty}(C_{R,S})}.$$
- **Note**: In `Random.tex:389–390`, both terms in $Z_{i,j}(f) - Z_{i,j}(g) =
  (|f(x_i,y_j)| - |g(x_i,y_j)|) - \frac{1}{R^n S} \iint_{C_{R,S}} (|f| - |g|)$ can have opposite
  signs and each reaches magnitude up to $\|f - g\|_{L^{\infty,\infty}(C_{R,S})}$, yielding the
  triangle-inequality bound $2 \|f - g\|_{L^{\infty,\infty}(C_{R,S})}$ rather than
  $\|f - g\|_{L^{\infty,\infty}(C_{R,S})}$.
- **Counterexample (`ErrataCore.lean`)**:
  `Papers.arxiv_2102_08632.erratum_lemma4_2_d_factor_counterexample` constructs at
  $n = 1, p = q = 2, R = S = 1$ an orthonormal rank-2 kernel $K = e_0 \otimes e_0 + e_1 \otimes e_1$
  supported in $C_{1,1}$ with $e_0, e_1 \in V$, $\|e_0\|_{2,2} = \|e_1\|_{2,2} = 1$, and
  $z_0 = 0 \in C_{1,1}$ satisfying
  $\big|(|e_0(0)| - |e_1(0)|) - \iint_{C_{1,1}} (|e_0| - |e_1|)\big| = 145/8 > 18 \ge
  \|e_0 - e_1\|_{\infty,\infty,C_{1,1}}$.
- **Amended formalization**: `Papers.arxiv_2102_08632.lemma4_2_d_repaired`
  (`Papers/arxiv_2102_08632/RandomSampling.lean`) with bound
  $2 \|f - g\|_{L^{\infty,\infty}(C_{R,S})}$.

---

### 5. Example 4.1 (`Random.tex:548–586`): Normalization, Gaussian steps, constant `b`, and threshold

- **Source location**: `Random.tex`, Example 4.1 (`548–586`).
- **Source statement**: The example defines
  $$\varphi(x, y) = \Big(\frac{3}{2}\Big)^{\frac{n}{2}} \frac{3}{\sqrt{n^2 - 3n - 2}} \max\Big\{1 - 3\sum_{i=1}^n |x(i)| - 3|y|, 0\Big\}$$
  on $\mathbb{R}^n \times \mathbb{R}$, forms $K(z, w) = \sum_\gamma \varphi(z - \gamma)\varphi(w - \gamma)$
  over a separated set $\Lambda$ with gap $\ge 2/3$, estimates $|K(x, y, s, t)|$ in (`567–571`),
  claims at (`577`) that for small $\delta$,
  $b = 2^{\frac{1}{4\log 2} - 6} (\log 2)^4 / (n + 3)^4 > 2^{-10} (n + 3)^{-4}$, and at line `583`
  states the sample-size condition with an extra $lm$ factor in the right-hand denominator.
- **Note**:
  1. For $n \in \{1, 2, 3\}$, $n^2 - 3n - 2 < 0$, so $\sqrt{n^2 - 3n - 2}$ is not real. Moreover,
     the $L^2(\mathbb{R}^{n+1})$ integral of $\max(1 - 3\|x\|_1 - 3|y|, 0)^2$ equals
     $(2/3)^{n+1} \cdot 2 / (n+3)!$, so unit $L^2$-normalization—necessary for the orthogonal
     $(2/3)$-separated kernel $K$ to be idempotent—requires
     $c_{\mathrm{true}} = (3/2)^{(n+1)/2} \sqrt{(n+3)! / 2}$ (even at $n = 4$, where the paper's
     formula is real, $\|\varphi\|_{L^2}^2 = 1/840 \ne 1$ and $T_K^2 \ne T_K$).
  2. In (`567–570`), the intermediate bound reverses the exponent inequality: at $x = s = e_0$,
     $y = t = 0$, and $(\alpha, \beta) = (0, 0)$, the term in (`568`) is $e^{-2} > e^{-3}$, which
     is strictly larger than (`569–570`). Moreover, (`568`) omits a second factor of $C_n$ (and the
     tent normalization factor), leaving (`571`) linear in $C_n$: at $n = 4, (x, y) = (s, t) = 0$
     with the sharp constant $C_4 = \varphi(0, 0) = c_{\mathrm{true}}(4)$ (which satisfies
     $|\varphi(z)| \le C_4 e^{-(\|x\|_2^2 + |y|^2)}$ everywhere), $K(0, 0) = C_4^2 >
     \frac{1}{4} C_4 \frac{S_4 \sqrt{\pi}}{2} \Gamma(2) = C_4 \frac{\pi^{5/2}}{4}$ (where
     $S_4 = 2\pi^2$ is the unit sphere surface area in $\mathbb{R}^4$).
  3. At `Random.tex:577`, $b = \min(\sqrt{2}\, C_2, 3 / (4k))$ is independent of $\delta$. The
     claimed lower bound $b > 2^{-10} (n + 3)^{-4}$ fails in both branches: because $k \ge
     \|K(0, \cdot)\|_{L^{2,2}} = c_{\mathrm{true}}(n)$ grows like $\sqrt{(n+3)!}$,
     $3 / (4k) < 2^{-10} (n + 3)^{-4}$ for large $n$ (already at $n = 15$); and under the rigorous
     chaining constant $C_2 = \frac{e^4}{32768} \big(\frac{\log 2}{n + 3}\big)^4$ (`Chaining.lean`),
     $\sqrt{2}\, C_2 < 2^{-10} (n + 3)^{-4}$ for every $n \in \mathbb{N}$ (note also that
     $2^{\frac{1}{4\log 2} - 6} (\log 2)^4 / (n + 3)^4$ in `577` reflects the Lemma 4.4 chaining
     constants and ignores the $3 / (4k)$ branch of $b$).
  4. At `Random.tex:583`, rearranging $\exp(G(R+S)^{n^2+n} - b \cdot (\cdots l m \cdots)) < \varepsilon/3$
     incorrectly retains $lm$ in the denominator of the lower bound for $lm$ (alongside inheriting the
     Theorem 4.5 exponents $R^{nq} S^p$): taking $l = 1$ and $m = \lfloor \sqrt{A} \rfloor + 1$ at
     $p = q = 2, R = S = 1, \delta = \mu = \varepsilon = 1/2$ satisfies (`583`) while violating (`579`).
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2102_08632.erratum_example4_5_normalization_counterexample` proves that
    $n^2 - 3n - 2 < 0$ for $n \in \{1, 2, 3\}$, that at $n = 4$ the paper's constant gives
    $\int (c_{\mathrm{paper}} \hat{z})^2 = 1/840$ while $c_{\mathrm{true}}$ achieves unit
    normalization, and that the resulting $n = 4$ lattice kernel satisfies continuity, symmetry,
    decay, and regularity yet violates `IsIdempotentKernel`.
  - `Papers.arxiv_2102_08632.erratum_example4_5_gaussian_and_threshold_counterexample` proves
    the (`567–570`) reversal, the (`571`) $n = 4$ violation at $(0, 0)$, the (`577`) failures of
    $\sqrt{2}\, C_2 < 2^{-10}(n+3)^{-4}$ (for all $n$) and $3/(4k) < 2^{-10}(n+3)^{-4}$ (on
    `kernelExample 15`), and the (`583`) spurious $lm$-denominator violation on `kernelExample 1`.
- **Amended formalization**: `Papers.arxiv_2102_08632.phiExample`,
  `Papers.arxiv_2102_08632.phiExample_l2_norm`,
  `Papers.arxiv_2102_08632.kernelExampleGen`,
  `Papers.arxiv_2102_08632.kernelExampleGen_gaussian_decay`,
  `Papers.arxiv_2102_08632.kernelExampleGen_isIdempotentKernel`,
  `Papers.arxiv_2102_08632.tentSubspace_eq_reproducingSubspace`,
  `Papers.arxiv_2102_08632.tentSubspaceLp_eq_reproducingSubspace`,
  `Papers.arxiv_2102_08632.example4_5_sample_threshold_repaired`,
  `Papers.arxiv_2102_08632.example4_5_gen_sample_threshold_repaired`, and
  `Papers.arxiv_2102_08632.example4_5_joint_sampling_witness`
  (`Papers/arxiv_2102_08632/Example45.lean`).

---

### 6. Theorem 4.6 (`Random.tex:589–638`): Exterior complement term and uniqueness on `C_{R, S}`

- **Source location**: `Random.tex`, Theorem 4.6 (`589–596`)
  and proof lines `598–638`.
- **Source statement**: For a finite sample set $X \subseteq C_{R,S}$ satisfying the sampling
  inequality and a partition of unity $\{\beta_{i,j}\}$ supported on $B_\theta(x_i, y_j)$, the
  theorem claims that every $f \in V^\star(R, S, \delta)$ is uniquely reconstructed by the iteration
  $f_0 = S_X f$, $f_r = f_0 + f_{r-1} - S_X f_{r-1}$ with $\|f_r - f\|_{L^{p,q}} \to 0$
  exponentially at rate $\|K\|_W (\|w_\theta(K)\|_W + \delta)$.
- **Note**:
  1. Functions $f \in V^\star(R, S, \delta)$ need not be uniquely determined by their values on
     $C_{R,S}$ (let alone on finite $X \subseteq C_{R,S}$): adding an exterior perturbation
     supported outside $C_{R,S}$ changes nothing on $C_{R,S}$ while preserving $\delta$-concentration.
     Thus no reconstruction map depending only on $f|_{C_{R,S}}$ can converge to every
     $f \in V^\star(R, S, \delta)$ with error strictly smaller than $\delta$ in general (matching the
     proof's finite cover $\{B_\theta(x_i, y_j)\}$ of $C_{R,S}$, which leaves an exterior norm
     $\|f\|_{L^{p,q}(C_{R,S}^c)}$; at $p = q = 2$, $\delta$-concentration only bounds
     $\|f\|_{L^{2,2}(C_{R,S}^c)} \le \sqrt{2\delta - \delta^2} \|f\|_{L^{2,2}}$, not $\delta \|f\|_{L^{2,2}}$).
  2. When instead $\{\beta_k\}$ is a locally finite partition of unity covering all of
     $\mathbb{R}^{n+1}$ (so $S_X$ is contractive on $V$, with exterior contribution absent and the
     $\delta$ term omitted from the contraction rate), the iterative algorithm converges exponentially in
     $L^{p,q}(\mathbb{R}^{n+1})$ to $f$ for every $f \in V$.
- **Counterexample (`ErrataCore.lean`)**:
  `Papers.arxiv_2102_08632.erratum_theorem4_6_nonuniqueness_counterexample` constructs for every
  $0 < \delta < 1$ at $n = 1, p = q = 2, R = S = 1$ a continuous compactly supported orthonormal
  rank-2 kernel $K$ and distinct $f_+, f_- \in V^\star(1, 1, \delta)$ agreeing identically on
  $C_{1,1}$ with $\|f_+ - f_-\|_{2,2} = 2\delta > 0$, proving that any reconstruction map depending
  only on $f|_{C_{1,1}}$ incurs $L^{2,2}$ error at least $\delta$ on one of $f_+, f_-$.
- **Amended formalization**: `Papers.arxiv_2102_08632.thm4_6_oneStep_residual`,
  `Papers.arxiv_2102_08632.thm4_6_l2_complement_bound`,
  `Papers.arxiv_2102_08632.thm4_6_exponential_convergence`, and
  `Papers.arxiv_2102_08632.thm4_6_exponential_convergence_grid`
  (`Papers/arxiv_2102_08632/Reconstruction.lean`).

---

### 7. Remark 3.5 (`Random.tex:299–319`): Dimension bound, `1/(n+2)` exponent, and unguarded logarithm

- **Source location**: `Random.tex`, Remark 3.5 (`299–319`).
- **Source statement**: Choosing $N = R + S + 2 + B C 4^{\frac{n}{p'} + \frac{1}{q'} + 1}
  (2(4n^{-1} + S + 1)^{nq} + (4n^{-1} + R + 1)^q)^{1/q} \varepsilon^{-\frac{1}{n+2}}$ (`304`),
  Remark 3.5 states $\dim(V_N) \le N^{n+1} N_0(\Gamma) \le 2^{n+1} N_0(\Gamma)[(R + S + 2)^{n+1}
  + C_1 \varepsilon^{-\frac{n+1}{n+2}}]:= d_\varepsilon$ (`307–308`), writes
  $N_0(\Gamma) = \sup_{k \in \mathbb{Z}^{n+1}} (k + [-1/2, 1/2]^{n+1}) \cap \Gamma$ (`310`), defines
  $C_1$ with $(R, S)$-dependence (`312`), and bounds the covering number of $V(R, S, \delta)$ by
  $N(\varepsilon) \le \exp(d_\varepsilon \log(8D / \varepsilon))$ (`316`).
- **Note**:
  1. At `304`, `308`, and `312`, the $1/(n + 2)$ exponent inherited from Lemma 3.1 is missing from
     the constant factor multiplying $\varepsilon^{-1/(n+2)}$ (while `308` applies $(n+1)/(n+2)$ to
     $\varepsilon$ and `312` keeps $(R, S)$-dependence inside $C_1$ even though the chaining proof
     requires $C_1$ independent of $R, S$).
  2. At `307`, $\dim(V_N) \le N^{n+1} N_0(\Gamma)$ fails because a closed cube $[-N/2, N/2]^{n+1}$
     of side length $N$ intersects up to $(N + 2)^{n+1}$ unit cubes $k + [-1/2, 1/2]^{n+1}$.
     For $n = 1$, $\Gamma = \mathbb{Z}^2$, $\eta = 3/2 < 2/n$, and $N = 4$, one has
     $N_0(\Gamma) = 1$ while $[-2, 2]^2 \cap \mathbb{Z}^2$ has $25$ points generating $25$
     disjointly supported non-zero atoms, so $\dim(V_4) = 25 > 16 = 4^2 \cdot 1$.
  3. At `310`, $N_0(\Gamma)$ omits the set-cardinality operator `#(...)`.
  4. At `316`, when $\varepsilon > 8 D$ (e.g., $\varepsilon = 16 D$ with $D > 0$), $\log(8 D / \varepsilon) = -\log 2 < 0$,
     so $\exp(d_\varepsilon \log(8 D / \varepsilon)) < 1 \le |A|$ for every nonempty $\varepsilon$-net $A$
     (and when $V(R, S, \delta) = \emptyset$, $D = 0$ leaves $8D / \varepsilon = 0$ outside the domain of $\log$).
- **Counterexample (`Errata.lean`)**:
  `Papers.arxiv_2102_08632.erratum_remark3_5_covering_counterexample` constructs at
  $n = 1, p = q = 2$ the orthonormal $\mathbb{Z}^2$-lattice kernel
  $K(z, w) = \sum_{v \in \mathbb{Z}^2} \varphi(z - v) \varphi(w - v)$ satisfying continuity,
  symmetry, decay, regularity, and idempotency, together with $\Gamma = \mathbb{Z}^2$ satisfying
  `IsRelSeparated` and `HasGap` at $\eta = 3/2 < 2/1$ and `gridDensity 1 x y = 1`, proving
  `Module.finrank ℝ (finiteDimSubspace 1 K 2 2 (3 / 2) 4 x y) = 25 > 16 = 4 ^ 2 * gridDensity 1 x y`,
  nonemptiness of $V(1, 1, 1/2)$ with $D > 0$, and $\exp(d_\varepsilon \log(8D / (16D))) < 1 \le |A|$
  for every nonempty finite $A$.
- **Amended formalization**: `Papers.arxiv_2102_08632.gridDensity`
  (`Papers/arxiv_2102_08632/Defs.lean`) and `Papers.arxiv_2102_08632.remark3_5_covering_bound`
  (`Papers/arxiv_2102_08632/CompactnessCovering.lean`), using `C₀ = 4^{n+1} N₀(Γ)`, `(R, S)`-independent
  `C₁` with the $1/(n+2)$ exponent, and `Real.log (max 1 (8 * D / ε))`.

---

### 8. Lemma 4.4 and Theorem 4.5 (`Random.tex:403–406, 499, 507–546`): Implicit `R, S ≥ 1` and `n ≥ 1` hypotheses

- **Source location**: `Random.tex`, Lemma 4.4 (`403–406`, proof line `499`),
  Theorem 4.5 (`507–518`, proof lines `537, 543`), and Example 4.1 (`573–585`).
- **Source statement**: The statements of Lemma 4.4 and Theorem 4.5 omit `n ≥ 1` (the standing
  positive spatial-dimension convention used throughout `Random.tex:131, 155, 186, 550, 571`)
  and omit `R, S ≥ 1`, even though the proof of Lemma 4.4 explicitly states `where R, S ≥ 1`
  (`Random.tex:499`) and the proof of Theorem 4.5 relies on $R^{n/p} S^{1/q} \ge 1$,
  $R^{np} S^q \ge 1$, and $R, S \ge 1$ (`Random.tex:537, 543`).
- **Note**:
  1. In Lemma 4.4 (`Papers.arxiv_2102_08632.lemma4_3_chaining`,
     `Papers/arxiv_2102_08632/Chaining.lean`), the `R, S ≥ 1` restriction from `Random.tex:499`
     is not mathematically required: when $0 < R, S$ and $R + S < 1$ with
     $V(R, S, \delta) \ne \emptyset$, the concentration condition gives
     $1 - \delta \le \|f\|_{L^{p,q}(C_{R,S})} \le \frac{k}{1-\delta} R^{n/p} S^{1/q} \le
     \frac{k}{1-\delta} (R + S)^{n/p + 1/q}$, bounding $(R + S)^{n^2 + n}$ away from $0$
     independently of $R, S$, so `lemma4_3_chaining` holds for all $R, S > 0$.
  2. In Theorem 4.5 (`Papers.arxiv_2102_08632.thm4_4_sampling_repaired`,
     `Papers/arxiv_2102_08632/MainSampling.lean`) and Example 4.1
     (`example4_5_gen_sample_threshold_repaired`, `example4_5_sample_threshold_repaired`,
     `Papers/arxiv_2102_08632/Example45.lean`), the hypotheses `1 ≤ R` and `1 ≤ S₀` are
     genuinely necessary: when $R < 1$ or $S < 1$, a function $f \in V^\star(R, S, \delta)$
     supported inside $C_{R,S}$ has mean $|f|$ equal to $(R^n S)^{-1} \|f\|_{L^{1,1}} >
     \|f\|_{L^{1,1}}$ on $C_{R,S}$, so at $p = q = 1$ (where $1 - pq = 0$ and
     $D^{1-pq} = 1$) the sample sum $\sum_{i,j} |f(x_i, y_j)|$ concentrates around
     $l m (R^n S)^{-1} \|f\|_{L^{1,1}}$ and violates the claimed upper bound
     $l m (1 + \mu D^{1 - pq}) \|f\|_{L^{1,1}}$ with probability tending to $1$ as
     $l m \to \infty$.
- **Counterexample (`ErrataCore.lean`)**:
  `Papers.arxiv_2102_08632.erratum_theorem4_5_small_cube_counterexample` constructs at
  $n = 1, p = q = 1, R = S = 1/2, \delta = \mu = 1/2$ a continuous compactly supported rank-1
  orthonormal kernel $K(z, w) = \psi(z)\psi(w)$ supported on $C_{1/2, 1/2}$ satisfying all
  standing kernel assumptions, together with $f \in V^\star(1/2, 1/2, 1/2)$ of unit $L^{1,1}$
  norm whose i.i.d. uniform samples on $C_{1/2, 1/2}$ violate the Theorem 4.5 probability lower
  bound for every choice of constants $G > 0, C_2 > 0, k > 0$ when $l = 1$ and $m$ is
  sufficiently large.
- **Amended formalization**: `Papers.arxiv_2102_08632.lemma4_3_chaining`
  (`Papers/arxiv_2102_08632/Chaining.lean`, proved for all `0 < R, 0 < S₀` and `0 < n`),
  `Papers.arxiv_2102_08632.thm4_4_sampling_repaired`
  (`Papers/arxiv_2102_08632/MainSampling.lean`), and
  `Papers.arxiv_2102_08632.example4_5_gen_sample_threshold_repaired`,
  `Papers.arxiv_2102_08632.example4_5_sample_threshold_repaired`
  (`Papers/arxiv_2102_08632/Example45.lean`, explicitly requiring `0 < n`, `1 ≤ R`, and
  `1 ≤ S₀`).

## Source & Attribution

- **Title**: *Random sampling and reconstruction in reproducing kernel subspace of mixed Lebesgue spaces*
- **Author(s)**: Prashant Goyal, Dhiraj Patel, Sivananthan Sampath
- **Copyright**: Copyright © 2021 Prashant Goyal, Dhiraj Patel, Sivananthan Sampath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.08632 (`arXiv:2102.08632v2`); DOI: https://doi.org/10.1002/mma.8821; *Math. Methods Appl. Sci.* (Wiley)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled mathematical source `Random.tex` (`arXiv:2102.08632v2`, lines 66–717) inside `namespace Papers.arxiv_2102_08632`, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), under the paper's standing positive spatial-dimension convention `n ≥ 1` (`0 < n`, matching `x ∈ ℝ^n`, `2/n`, `S_n`, and `Γ(n/2)` in `Random.tex:131, 155, 186, 550, 571`). In Section 4's tent-frame construction (`Example45.lean`), the subspace identity `V_φ = V` is proved in full mixed `(p, q)` generality on the product lattice `(2/3)ℤ^{n+1}` (`tentSubspace_eq_reproducingSubspace`) and for diagonal exponents `p = q` (`L^p`) on arbitrary countable `(2/3)`-separated sets `Λ ⊂ ℝ^{n+1}` (`tentSubspaceLp_eq_reproducingSubspace`, as mixed `ℓ^{p, q}(Λ)` in Definition 2.1 requires a product lattice), while all kernel assumptions, Gaussian bounds, and sampling thresholds hold for arbitrary `(2/3)`-separated `Λ`.

All definitions and theorems are stated on canonical shared carriers (`MeasureTheory.eMixedLpNorm`, `MeasureTheory.mixedLpNorm`, `MeasureTheory.MemMixedLp`, `MeasureTheory.pdf.IsUniform`, `ProbabilityTheory.iIndepFun`). Rather than taking the cited frame expansion from Jiang–Sun [JS] as a black box, the formalization constructs the uniform grid `(gridX, gridY)` and dual frame `(Φ, Φ̃)` and proves the frame decomposition (`exists_frameDecomposition`) directly via mixed-norm Schur tests and Neumann series inversion under standard Lean axioms.

Eight statement discrepancies identified in `arXiv:2102.08632v2` are disproved on genuine carriers in `ErrataCore.lean` and `Errata.lean` and documented alongside their amended statements in `## Formalization Notes`.

## Source-to-Module Mapping

| Source section (`Random.tex`) | Formalized content | Lean module |
|:--- |:--- |:--- |
| Section 2 (`112–173`, unnumbered atom formula at `209`, Lemma `3.3` at `290`) | Mixed sequence/Lebesgue spaces, Wiener norm `‖·‖_W`, oscillation `kernelOsc`, `integralOp`, kernel decay/regularity/idempotency, `reproducingSubspace`, `concentratedSet`, `unitConcentratedSet`, relative separation, gap, `frameAtom`, `V_N` | `Papers/arxiv_2102_08632/Defs.lean` |
| Section 2 (`122–162`, eqs. `(3)–(4)`) | Mixed-norm Schur tests (continuous, discrete-to-continuous, continuous-to-discrete), uniform grid `(gridX, gridY)`, box density, partition of unity | `Papers/arxiv_2102_08632/SchurFrame.lean` |
| Section 2 (`122–162`, eqs. `(3)–(4)`) | `‖K‖_W < ∞`, dual `L^{p',q'}` uniform bounds, adjoint symmetry, dual idempotency, construction and proof of dual `(p, q)`-frame expansion `exists_frameDecomposition` | `Papers/arxiv_2102_08632/FrameDecomposition.lean` |
| Section 3 (`179–283`, Lemma 3.1) | Uniform pointwise `integralOp` bound, cube norm comparison, finite-dimensional `V_N` approximation on `C_{R,S}` (`lemma3_1_sup_repaired`, `lemma3_1_repaired`) | `Papers/arxiv_2102_08632/FiniteDimApprox.lean` |
| Section 3 (`285–319`, Prop. 3.2, Lemmas 3.3–3.4, Rem. 3.5) | Continuity and equicontinuity on `V`, `L^{∞,∞}(C_{R,S})` supremum, finite-dimensional ball covering (`prop3_2_openBall_covering`), repaired `L^{∞,∞}` estimate (`lemma3_3_repaired`), total boundedness (`lemma3_4_totallyBounded_mixedCubeNorm`), covering number (`remark3_5_covering_bound`) | `Papers/arxiv_2102_08632/CompactnessCovering.lean` |
| Section 4 (`589–638`, Theorem 4.6) | Oscillation norm `wOscNorm`, `quasiInterpOp`, `reconOp`, `tsumReconOp`, iterative scheme `reconIter`, one-step residual (`thm4_6_oneStep_residual`), sharp `L^{2,2}` complement bound (`thm4_6_l2_complement_bound`), exponential convergence (`thm4_6_exponential_convergence`, `thm4_6_exponential_convergence_grid`) | `Papers/arxiv_2102_08632/Reconstruction.lean` |
| Section 4 (`327–401`, Lemmas 4.1–4.2, Theorem 4.3) | Centered variable `centeredSampleRV`, sequence/cube norm inequalities (`lemma4_1_1`–`lemma4_1_3_repaired`), variance and supremum bounds (`lemma4_2_a`–`lemma4_2_d_repaired`), Bernstein's inequality (`thm4_3_bernstein`) | `Papers/arxiv_2102_08632/RandomSampling.lean` |
| Section 4 (`403–505`, Lemma 4.4) | Dyadic chaining tail bound over `ε`-nets of `unitConcentratedSet` (`lemma4_3_chaining`) | `Papers/arxiv_2102_08632/Chaining.lean` |
| Section 4 (`507–546`, Theorem 4.5) | Repaired main random sampling theorem (`thm4_4_sampling_repaired`) | `Papers/arxiv_2102_08632/MainSampling.lean` |
| Section 4 (`548–586`, Example 4.1) | Repaired tent function `phiExample`, separated/lattice kernels `kernelExampleGen` and `kernelExample`, Gaussian decay (`kernelExampleGen_gaussian_decay`), kernel assumptions, subspace identifications (`tentSubspace`, `tentSubspaceLp`), amended thresholds (`example4_5_gen_sample_threshold_repaired`, `example4_5_sample_threshold_repaired`), joint witness (`example4_5_joint_sampling_witness`) | `Papers/arxiv_2102_08632/Example45.lean` |
| Compiled discrepancies | Genuine-carrier counterexamples for Formalization notes 1–8 | `Papers/arxiv_2102_08632/ErrataCore.lean`, `Papers/arxiv_2102_08632/Errata.lean` |
