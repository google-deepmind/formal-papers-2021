# Generalized-Hukuhara Subgradient and its Application in Optimization Problem with Interval-Valued Functions (`arXiv:2104.07497v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Amit Kumar Debnath, Debdas Ghosh, Radko Mesiar, and Ram Surat Chauhan, *"Generalized-Hukuhara Subgradient and its Application in Optimization Problem with Interval-valued Functions"*, `arXiv:2104.07497v1` (`IOP_Subgradient.tex`, submitted 2021-04-15; https://arxiv.org/abs/2104.07497). Each item cites the compiled `.tex` location and section-numbered environment in `arXiv:2104.07497v1`, summarizes the mathematical issue, and lists both a compiling Lean 4 counterexample on canonical carriers satisfying the paper's standing assumptions and the amended statement(s) proved in `namespace Papers.arxiv_2104_07497` under standard Lean axioms.

---

### 1. Definition 2.17 (``, `IOP_Subgradient.tex` lines 466–472): Minkowski-Addition Remainder in `gH`-Differentiability

- **Source (`arXiv:2104.07497v1`)**: States that an interval-valued function $\mathbf{F} : \mathcal{X} \to I(\mathbb{R})$ is $gH$-differentiable at $\bar{x} \in \mathcal{X}$ if there exist $\mathbf{L}_{\bar{x}}(d) = d^T \odot \widehat{\mathbf{A}}$, an interval-valued error function $\mathbf{E}(\mathbf{F}(\bar{x}); d) \to \mathbf{0}$ as $\lVert d \rVert \to 0$, and $\delta > 0$ such that
  $$\bigl(\mathbf{F}(\bar{x}+d) \ominus_{gH} \mathbf{F}(\bar{x})\bigr) = \mathbf{L}_{\bar{x}}(d) \oplus \lVert d \rVert \odot \mathbf{E}(\mathbf{F}(\bar{x}); d)$$
  for $\lVert d \rVert < \delta$, citing Proposition 7 of Stefanini and Arana-Jiménez (2019).
- **Note**: Minkowski addition $\oplus$ sums interval lengths, so the right-hand side always has length at least $\mathrm{length}(\mathbf{L}_{\bar{x}}(d))$. Whenever $\mathbf{F}(\bar{x}+d) \ominus_{gH} \mathbf{F}(\bar{x})$ is strictly narrower than $\mathbf{L}_{\bar{x}}(d)$ for small $d$ — for instance for the smooth convex polynomial IVF $\mathbf{F}(t) = [0, t^2 + t + 1]$ at $\bar{x} = 0$ with $\mathbf{L}_0(d) = d \odot [0, 1]$ and $-\tfrac{1}{2} < d < 0$, where $\mathbf{F}(d) \ominus_{gH} \mathbf{F}(0) = [d^2 + d, 0]$ has length $-d - d^2 < -d = \mathrm{length}(d \odot [0, 1])$ — no compact interval $\mathbf{E}(\mathbf{F}(\bar{x}); d)$ can satisfy the $\oplus$-identity. Proposition 7 of Stefanini and Arana-Jiménez (2019) instead requires the $gH$-difference between $\mathbf{F}(\bar{x}+d) \ominus_{gH} \mathbf{F}(\bar{x})$ and $\mathbf{L}_{\bar{x}}(d)$ to be $o(\lVert d \rVert)$.
- **Counterexample**: `Papers.arxiv_2104_07497.exists_hasGHDiffAt_not_isGHDiffAtAdd` (`Differentiability.lean`).
- **Formalized statement**: `Papers.arxiv_2104_07497.HasGHDiffAt` and `Papers.arxiv_2104_07497.IsGHDiffAt` model the $gH$-difference remainder (`hasGHDiffAt_iff_markovSub_remainder`, equivalent to `HasMarkovFDerivAt` via `hasGHDiffAt_iff_hasMarkovFDerivAt`), while `HasGHDiffAtAdd` / `IsGHDiffAtAdd` capture the stricter Minkowski-addition condition and imply `HasGHDiffAt` via `HasGHDiffAtAdd.hasGHDiffAt`.

---

### 2. Example 3.1 (``, `IOP_Subgradient.tex` lines 550–568): Boundary Domains for $\mathbf{F}(x) = \lvert x \rvert \odot \mathbf{A}$

- **Source (`arXiv:2104.07497v1`)**: For a nonempty convex subset $\mathcal{X} \subseteq \mathbb{R}$ and $\mathbf{F}(x) = \lvert x \rvert \odot \mathbf{A}$ with $\mathbf{0} \preceq \mathbf{A}$, cancels $x$ for $x \le 0$ and $x \ge 0$ to conclude $\partial \mathbf{F}(0) = \{\mathbf{G} : (-1)\odot\mathbf{A} \preceq \mathbf{G} \preceq \mathbf{A}\}$.
- **Note**: Canceling $x < 0$ and $x > 0$ requires $\mathcal{X}$ to contain strictly negative as well as strictly positive points (i.e., $0 \in \mathrm{int}(\mathcal{X})$). On the nonempty convex set $\mathcal{X} = [0, 1]$ with $\mathbf{A} = [1, 3]$, $\mathbf{G} = [-4, -4]$ satisfies $(x - 0) \odot \mathbf{G} \preceq \lvert x \rvert \odot \mathbf{A}$ for all $x \in [0, 1]$ yet violates $(-1) \odot \mathbf{A} \preceq \mathbf{G}$.
- **Counterexample**: `Papers.arxiv_2104_07497.exists_convex_domain_ghSubdiffVec_abs_smul_ne` (`Subdifferential.lean`).
- **Amended statements**: `Papers.arxiv_2104_07497.ghSubdiffVec_abs_smul_eq` (assuming points with $x_0 < 0$ and $x_0 > 0$ in $\mathcal{X}$) and `Papers.arxiv_2104_07497.ghSubdiffVec_abs_smul_univ` (on $\mathbb{R}$).

---

### 3. Theorem 3.1 (``, `IOP_Subgradient.tex` lines 680–707): Operator-Norm Ball vs Subdifferential of $\mathbf{F}(x) = \mathbf{C} \odot \lVert x \rVert$

- **Source (`arXiv:2104.07497v1`)**: For a linear subspace $\mathcal{Y} \subseteq \mathbb{R}^n$, $\mathbf{C} \in I(\mathbb{R}_+)$, and $\mathbf{F}(x) = \mathbf{C} \odot \lVert x \rVert$, states
  $$\partial \mathbf{F}(0) = \bigl\{\mathbf{L}_0 \in \widehat{\mathcal{Y}} \;\big|\; \lVert \mathbf{L}_0 \rVert_{\widehat{\mathcal{Y}}} \le \lVert \mathbf{C} \rVert_{I(\mathbb{R})}\bigr\}.$$
- **Note**: The proof establishes only the forward inclusion $\mathbf{L}_0 \in \partial \mathbf{F}(0) \implies \lVert \mathbf{L}_0 \rVert_{\widehat{\mathcal{Y}}} \le \lVert \mathbf{C} \rVert_{I(\mathbb{R})}$. When $\mathbf{C} = [\underline{c}, \overline{c}] \in I(\mathbb{R}_+)$ is non-singleton ($\underline{c} < \overline{c}$), the reverse inclusion fails: on $\mathbb{R}$ with $\mathbf{C} = [1, 2]$ ($\lVert \mathbf{C} \rVert_{I(\mathbb{R})} = 2$), the continuous linear IVF $\mathbf{L}_0(x) = [2x, 2x]$ has $\lVert \mathbf{L}_0 \rVert_{\widehat{\mathcal{Y}}} = 2 \le \lVert \mathbf{C} \rVert_{I(\mathbb{R})}$, yet at $x = 1$ one has $\mathbf{L}_0(1) = [2, 2] \npreceq [1, 2] = \mathbf{F}(1) \ominus_{gH} \mathbf{F}(0)$.
- **Counterexample**: `Papers.arxiv_2104_07497.exists_ghOpNorm_le_not_mem_ghSubdiffLin` (`Subdifferential.lean`).
- **Amended statements**: Forward inclusion `Papers.arxiv_2104_07497.ghSubdiffLin_norm_smul_subset`, exact operator-norm equality for singleton $\mathbf{C} = [c, c]$ ($c \ge 0$) in `Papers.arxiv_2104_07497.ghSubdiffLin_norm_smul_pure_eq`, and general characterization `Papers.arxiv_2104_07497.ghSubdiffLin_norm_smul_eq`.

---

### 4. Lemma 3.2 (``, `IOP_Subgradient.tex` lines 713–736): Domain Points $h \in \mathcal{X}$ vs Feasible Directions

- **Source (`arXiv:2104.07497v1`)**: For nonempty convex $\mathcal{X} \subseteq \mathbb{R}^n$, convex $\mathbf{F}$ on $\mathcal{X}$, and arbitrary $\bar{x} \in \mathbb{R}^n$, states
  $$\partial \mathbf{F}(\bar{x}) = \bigl\{\widehat{\mathbf{G}} \in I(\mathbb{R})^n \;\big|\; h^T \odot \widehat{\mathbf{G}} \preceq \mathbf{F}'(\bar{x})(h) \text{ for all } h \in \mathcal{X}\bigr\}.$$
- **Note**: Substituting $x = \bar{x} + \lambda h$ requires $\bar{x} + \lambda h \in \mathcal{X}$ for small $\lambda > 0$ (which concerns feasible directions $h = x - \bar{x}$ rather than points $h \in \mathcal{X}$). When $0 \notin \mathcal{X}$ — for example on $\mathcal{X} = [1, 2] \subset \mathbb{R}$ at the interior point $\bar{x} = \tfrac{3}{2}$ with $\mathbf{F}(x) = [\lvert x - \tfrac{3}{2}\rvert, \lvert x - \tfrac{3}{2}\rvert]$ — every $h \in \mathcal{X}$ is positive with $\mathbf{F}'(\tfrac{3}{2})(h) = [h, h]$, so $\widehat{\mathbf{G}} = [-5, -5]$ satisfies $h \odot \widehat{\mathbf{G}} \preceq \mathbf{F}'(\tfrac{3}{2})(h)$ for all $h \in \mathcal{X}$ yet fails $(1 - \tfrac{3}{2}) \odot [-5, -5] = [\tfrac{5}{2}, \tfrac{5}{2}] \preceq [\tfrac{1}{2}, \tfrac{1}{2}] = \mathbf{F}(1) \ominus_{gH} \mathbf{F}(\tfrac{3}{2})$.
- **Counterexample**: `Papers.arxiv_2104_07497.exists_not_mem_ghSubdiffVec_of_forall_mem_domain_dirDeriv` (`DirectionalDeriv.lean`).
- **Amended statements**: `Papers.arxiv_2104_07497.mem_ghSubdiffVec_iff_forall_compLe_ghDirDeriv_of_mem_interior` (at interior points $\bar{x} \in \mathrm{int}(\mathcal{X})$, quantifying over all $h \in \mathbb{R}^n$), `Papers.arxiv_2104_07497.mem_ghSubdiffVec_iff_forall_feasible_hasGHDirDerivAt`, and `Papers.arxiv_2104_07497.mem_ghSubdiffVec_iff_forall_feasible_dir`.

---

### 5. Theorem 3.2 (``, `IOP_Subgradient.tex` lines 740–778): Convexity and Interiority in $\partial \mathbf{F}(\bar{x}) = \{\nabla \mathbf{F}(\bar{x})\}$

- **Source (`arXiv:2104.07497v1`)**: For a nonempty subset $\mathcal{X} \subseteq \mathbb{R}^n$ and an IVF $\mathbf{F} : \mathcal{X} \to I(\mathbb{R})$ that is $gH$-differentiable at $\bar{x} \in \mathcal{X}$, states $\partial \mathbf{F}(\bar{x}) = \{\nabla \mathbf{F}(\bar{x})\}$.
- **Note**: Two standing hypotheses used implicitly in the proof are needed for equality:
  1. Without convexity of $\mathbf{F}$, $\nabla \mathbf{F}(\bar{x})$ need not belong to $\partial \mathbf{F}(\bar{x})$ (for $\mathbf{F}(x) = [-x^2, -x^2]$ on $\mathbb{R}$ at $\bar{x} = 0$, $\partial \mathbf{F}(0) = \emptyset$).
  2. When $\bar{x}$ lies on the boundary of a convex set $\mathcal{X}$ (for $\mathcal{X} = [0, \infty)$, $\mathbf{F}(x) = [x, x]$ at $\bar{x} = 0$), negative directions $-h$ are unavailable in $\mathcal{X}$ and $[0, 0] \in \partial \mathbf{F}(0) \neq \{\nabla \mathbf{F}(0)\} = \{[1, 1]\}$.
- **Counterexamples**: `Papers.arxiv_2104_07497.exists_isGHDiffAt_ghSubdiffVec_eq_empty` and `Papers.arxiv_2104_07497.exists_boundary_ghSubdiffVec_ne_singleton_intervalGrad` (`DirectionalDeriv.lean`).
- **Amended statements**: Upper inclusion `Papers.arxiv_2104_07497.ghSubdiffVec_subset_singleton_intervalGrad_of_mem_interior` (requiring $\bar{x} \in \mathrm{int}(\mathcal{X})$ without convexity) and exact equality `Papers.arxiv_2104_07497.ghSubdiffVec_eq_singleton_intervalGrad` (when $\mathbf{F}$ is convex on $\mathcal{X}$ and $\bar{x} \in \mathrm{int}(\mathcal{X})$).

---

### 6. Theorem 3.3 (``, `IOP_Subgradient.tex` lines 782–802): Directional-Derivative Maximum Over Vector vs Operator Subgradients

- **Source (`arXiv:2104.07497v1`)**: For convex, $gH$-continuous $\mathbf{F} : \mathcal{Y} \to I(\mathbb{R})$ on a linear subspace $\mathcal{Y} \subseteq \mathbb{R}^n$ with $\partial \mathbf{F}(\bar{x}) \neq \emptyset$, states
  $$\mathbf{F}'(\bar{x})(h) = \max\bigl\{h^T \odot \widehat{\mathbf{G}} \;\big|\; \widehat{\mathbf{G}} \in \partial \mathbf{F}(\bar{x})\bigr\} \quad \text{for all } h \in \mathcal{Y}.$$
- **Note**: For coordinate-tuple subgradients $\widehat{\mathbf{G}} \in I(\mathbb{R})^n$, the inner product $h^T \odot \widehat{\mathbf{G}} = \bigoplus_{i=1}^n h_i \odot \mathbf{G}_i$ adds interval lengths across coordinates. On $\mathcal{Y} = \mathbb{R}^2$ with the convex, $gH$-continuous IVF $\mathbf{F}(x_1, x_2) = [0, \lvert x_1 - x_2 \rvert]$ at $\bar{x} = 0$, testing $h = \pm(1, 1)$ forces $\mathrm{length}(\mathbf{G}_1) + \mathrm{length}(\mathbf{G}_2) = 0$ and $\mathbf{G}_1 + \mathbf{G}_2 = \mathbf{0}$, and testing $h = \pm(1, 0)$ forces $\mathbf{G}_1 = \mathbf{0}$, so $\partial_{\mathrm{vec}} \mathbf{F}(0) = \{(\mathbf{0}, \mathbf{0})\}$; yet in direction $h = (1, 0)$, $\mathbf{F}'(0)(1, 0) = [0, 1] \neq [0, 0]$. When $\partial \mathbf{F}(\bar{x})$ is interpreted via Definition 3.1's second formulation (``) as continuous linear IVFs $\mathbf{L} \in \widehat{\mathcal{Y}}$ (`ghSubdiffLin`), the maximum formula holds via the classical Moreau–Rockafellar theorem applied to $\underline{f}$ and $\overline{f}$.
- **Counterexample**: `Papers.arxiv_2104_07497.exists_ghDirDeriv_ne_max_ghSubdiffVec` (`MaxFormula.lean`).
- **Amended statements**: `Papers.arxiv_2104_07497.isGreatest_eval_ghSubdiffLin_univ` and `Papers.arxiv_2104_07497.isGreatest_eval_ghSubdiffLin` (`MaxFormula.lean`).

---

### 7. Lemmas 3.3–3.4 and Theorem 3.4 (``, ``, ``, `IOP_Subgradient.tex` lines 814–867 and Appendices G–H lines 1423–1454): Weighting Map and Compact-Set Boundedness

- **Source (`arXiv:2104.07497v1`)**:
  - Lemma 3.3 (``): $d^T \odot \widehat{\mathbf{A}} \preceq [c, c] \implies d^T \mathcal{W}(\widehat{\mathbf{A}}) \le 2c$.
  - Lemma 3.4 (``): $\lVert \mathcal{W}(\widehat{\mathbf{A}}) \rVert \text{ finite} \implies \lVert \widehat{\mathbf{A}} \rVert_{I(\mathbb{R})^n} \text{ finite}$ (invoked on sequences in Theorem 3.4 to deduce boundedness of $\{\lVert \widehat{\mathbf{G}}_k \rVert_{I(\mathbb{R})^n}\}$ from a single-weight bound on $\{\lVert \mathcal{W}(\widehat{\mathbf{G}}_k) \rVert\}$).
  - Theorem 3.4 (``): For compact convex $\mathcal{X} \subseteq \mathbb{R}^n$ and convex $\mathbf{F}$ on $\mathcal{X}$, $\bigcup_{x \in \mathcal{X}} \partial \mathbf{F}(x)$ is bounded.
- **Discrepancies**:
  1. In Lemma 3.3 (`` line 1435), since $w + w' = 1$ with $w, w' \ge 0$, convex combination gives the sharper bound $d^T \mathcal{W}(\widehat{\mathbf{A}}) \le c$ for all $c \in \mathbb{R}$, whereas $2c < c$ when $c < 0$ (e.g., $w = 1$, $c = -1$, $d = 1$, $\widehat{\mathbf{A}} = [-1, -1]$ gives $d^T \mathcal{W}(\widehat{\mathbf{A}}) = -1 > -2 = 2c$).
  2. In Lemma 3.4 / Theorem 3.4, for any fixed weight $w \in [0, 1]$, a sequence $\widehat{\mathbf{A}}_k$ can satisfy $\mathcal{W}(\widehat{\mathbf{A}}_k) = 0$ for all $k$ while $\lVert \widehat{\mathbf{A}}_k \rVert_{I(\mathbb{R})^n} \to \infty$ (taking $\mathbf{A}_k = [0, k]$ for $w = 1$ and $\mathbf{A}_k = [-(1-w)k, wk]$ for $w < 1$); bounding the two weights $w = 1$ and $w = 0$ controls $\lVert \widehat{\mathbf{A}} \rVert_{I(\mathbb{R})^n} \le \sqrt{\lVert \mathcal{W}_1(\widehat{\mathbf{A}}) \rVert^2 + \lVert \mathcal{W}_0(\widehat{\mathbf{A}}) \rVert^2}$.
  3. In Theorem 3.4 (`` line 861), for $x_k$ near $\partial \mathcal{X}$ and unit vector $d_k$, $x_k + d_k$ need not lie in $\mathcal{X}$: on $\mathcal{X} = [0, 1]$ with $\mathbf{F}(x) = [0, 0]$, $[-k, 0] \in \partial \mathbf{F}(0)$ for all $k \ge 0$, so $\bigcup_{x \in \mathcal{X}} \partial \mathbf{F}(x)$ is unbounded. Boundedness holds over any compact subset $K \subseteq \mathrm{int}(\mathcal{X})$.
- **Counterexamples**: `Papers.arxiv_2104_07497.exists_inner_wmap_gt_two_mul`, `Papers.arxiv_2104_07497.exists_unbounded_intervalVecNorm_of_bounded_wmap`, and `Papers.arxiv_2104_07497.exists_unbounded_subgradient_union_on_compact` (`Regularity.lean`).
- **Amended statements**: `Papers.arxiv_2104_07497.inner_wmap_le_of_compLe`, `Papers.arxiv_2104_07497.inner_wmap_le_two_mul_of_compLe` (for $c \ge 0$), `Papers.arxiv_2104_07497.intervalVecNorm_le_of_wmap_bound`, `Papers.arxiv_2104_07497.isBounded_subdifferential_image_of_compact_subset_interior`, and `Papers.arxiv_2104_07497.isBounded_subdifferential_set_of_compact_subset_interior` (`Regularity.lean`).

---

### 8. Theorem 3.6 (``, `IOP_Subgradient.tex` lines 966–988): Pointwise Subdifferentiability on Compact Convex Sets vs $gH$-Lipschitz Continuity

- **Source (`arXiv:2104.07497v1`)**: States that if $\mathcal{X} \subseteq \mathbb{R}^n$ is nonempty, compact, and convex and a convex IVF $\mathbf{F}$ on $\mathcal{X}$ has a $gH$-subgradient at every $x \in \mathcal{X}$, then $\mathbf{F}$ is $gH$-Lipschitz continuous on $\mathcal{X}$ (taking $L = \sup_{\widehat{\mathbf{G}} \in \bigcup_{x \in \mathcal{X}} \partial \mathbf{F}(x)} \lVert \widehat{\mathbf{G}} \rVert_{I(\mathbb{R})^n}$).
- **Note**: Even when $\partial \mathbf{F}(x) \neq \emptyset$ at every $x \in \mathcal{X}$, the norms of every available subgradient can diverge near $\partial \mathcal{X}$. On the compact convex parabolic wedge $\mathcal{X} = \{(u, v) \in \mathbb{R}^2 \mid 0 \le v \le 1,\; \lvert u \rvert^{3/2} \le v\}$ with $\mathbf{F}(u, v) = [u^2/v, u^2/v]$ for $v > 0$ and $\mathbf{F}(0, 0) = [0, 0]$, $\mathbf{F}$ is convex on $\mathcal{X}$ and subdifferentiable at every point of $\mathcal{X}$ (including $(0, 0)$, where $([0, 0], [0, 0]) \in \partial \mathbf{F}(0, 0)$ since $\mathbf{F} \succeq \mathbf{0}$), yet comparing $q_t = (t, t^{3/2}) \in \mathcal{X}$ against $(0, 0)$ for small $t > 0$ gives $\lVert \mathbf{F}(q_t) \ominus_{gH} \mathbf{F}(0, 0) \rVert_{I(\mathbb{R})} = \sqrt{t}$ while $\lVert q_t \rVert \le 2t$, so $\mathbf{F}$ is not $gH$-Lipschitz on $\mathcal{X}$.
- **Counterexample**: `Papers.arxiv_2104_07497.exists_compact_convex_everywhere_subdiff_not_ghLipschitz` (`Regularity.lean`).
- **Amended statements**: `Papers.arxiv_2104_07497.isGHLipschitzOn_of_compact_subset_interior` (on compact $K \subseteq \mathrm{int}(\mathcal{X})$) and `Papers.arxiv_2104_07497.isGHLipschitzOn_of_uniformly_bounded_subgradients` (`Regularity.lean`).

---

### 9. Theorem 3.7 (``, `IOP_Subgradient.tex` lines 993–1021): Chain Rule $\partial(\mathbf{H} \circ A)(x) = A^T \odot \partial \mathbf{H}(Ax)$

- **Source (`arXiv:2104.07497v1`)**: For nonempty convex $\mathcal{X} \subseteq \mathbb{R}^n$, convex $\mathbf{H} : \mathbb{R}^m \to I(\mathbb{R})$, real $m \times n$ matrix $A$, and $\mathbf{F}(x) = \mathbf{H}(Ax)$, states $\partial \mathbf{F}(x) = \{A^T \odot \widehat{\mathbf{G}}_m \mid \widehat{\mathbf{G}}_m \in \partial \mathbf{H}(Ax)\}$.
- **Note**: Neither inclusion holds in general for interval-vector subgradients:
  1. ($\supseteq$ fails): Passing from $(A(y-x))^T \odot \widehat{\mathbf{G}}_m$ to $(y-x)^T \odot (A^T \odot \widehat{\mathbf{G}}_m)$ relies on distributivity of interval scalar multiplication over sums of scalars, which fails for non-singleton intervals and opposite-sign entries. With $n = 2, m = 1$, $A(y_1, y_2) = y_1 - y_2$, and $\mathbf{H}(z) = [0, \lvert z \rvert]$, $\mathbf{G}_m = [0, 1] \in \partial \mathbf{H}(0)$ gives $A^T \odot \mathbf{G}_m = ([0, 1], [-1, 0])$, whose inner product with $y = (1, 1)$ is $[-1, 1] \npreceq [0, 0] = \mathbf{F}(1, 1) \ominus_{gH} \mathbf{F}(0, 0)$.
  2. ($\subseteq$ fails): When $A$ is not surjective ($n = 1, m = 2$, $A(y) = (y, 0)$, $\mathbf{H}(z_1, z_2) = [0, \max(\lvert z_1 \rvert + z_2, 0)]$), $[0, 1] \in \partial \mathbf{F}(0)$, yet no $\widehat{\mathbf{G}}_m \in \partial \mathbf{H}(0, 0)$ satisfies $A^T \odot \widehat{\mathbf{G}}_m = [0, 1]$ (evaluating at $z_1 = (1, -1)$ and $z_2 = (0, 1)$ forces contradictory bounds $1 \le \underline{g}_2 \le 0$).
- **Counterexamples**: `Papers.arxiv_2104_07497.exists_image_subdiff_not_mem_comp_subdiff` and `Papers.arxiv_2104_07497.exists_comp_subdiff_not_in_image_subdiff` (`ChainRule.lean`).
- **Amended statements**: Operator-subgradient chain rule `Papers.arxiv_2104_07497.ghSubdiffLin_comp_inclusion`, singleton-subgradient inclusion `Papers.arxiv_2104_07497.matrixTransposeMul_mem_ghSubdiffVec_comp_of_pure`, and surjective real-valued equality `Papers.arxiv_2104_07497.mem_ghSubdiffVec_comp_pure_iff_of_surjective` (`ChainRule.lean`).

---

### 10. Theorem 3.8 (``, `IOP_Subgradient.tex` lines 1025–1052): Sum Rule $\partial\bigl(\bigoplus_{i=1}^m \mathbf{F}_i\bigr)(x) = \bigoplus_{i=1}^m \partial \mathbf{F}_i(x)$

- **Source (`arXiv:2104.07497v1`)**: Deduces $\partial\bigl(\bigoplus_{i=1}^m \mathbf{F}_i\bigr)(x) = \bigoplus_{i=1}^m \partial \mathbf{F}_i(x)$ for convex IVFs $\mathbf{F}_i : \mathcal{X} \to I(\mathbb{R})$ by applying Theorem 3.7 (`\ref{tcr}`) to $Ax = (x, \dots, x)^T$ and $\mathbf{H}(y_1, \dots, y_m) = \bigoplus_{i=1}^m \mathbf{F}_i(y_i)$.
- **Note**: Because $gH$-subtraction $\ominus_{gH}$ orders endpoint differences by $\min/\max$, $(\mathbf{F}_1(y) \oplus \mathbf{F}_2(y)) \ominus_{gH} (\mathbf{F}_1(x) \oplus \mathbf{F}_2(x))$ is strictly narrower than $(\mathbf{F}_1(y) \ominus_{gH} \mathbf{F}_1(x)) \oplus (\mathbf{F}_2(y) \ominus_{gH} \mathbf{F}_2(x))$ whenever the width changes of $\mathbf{F}_1$ and $\mathbf{F}_2$ have opposite signs. On $\mathbb{R}$ at $\bar{x} = 0$, the smooth convex polynomial IVFs $\mathbf{F}_1(t) = [t, t^2 + 2t + 1]$ and $\mathbf{F}_2(t) = [2t, t^2 + t + 1]$ satisfy $\partial \mathbf{F}_1(0) = \{[1, 2]\}$ and $\partial \mathbf{F}_2(0) = \{[1, 2]\}$, so $\partial \mathbf{F}_1(0) \oplus \partial \mathbf{F}_2(0) = \{[2, 4]\}$, whereas $(\mathbf{F}_1 \oplus \mathbf{F}_2)(t) = [3t, 2t^2 + 3t + 2]$ has $\partial(\mathbf{F}_1 \oplus \mathbf{F}_2)(0) = \{[3, 3]\}$ — making the two sets disjoint.
- **Counterexample**: `Papers.arxiv_2104_07497.exists_sum_subdiff_disjoint` (`SumRule.lean`).
- **Amended statements**: `Papers.arxiv_2104_07497.markovSub_sum_eq_of_length_concordant` and `Papers.arxiv_2104_07497.sum_mem_ghSubdiffVec_of_length_concordant` (under concordant interval-length changes across summands), `Papers.arxiv_2104_07497.ghSubdiffVec_add_pure_subset`, and exact 1D interior equality `Papers.arxiv_2104_07497.ghSubdiffVec_add_pure_fin_one` (`SumRule.lean`).

---

### 11. Example 4.2 (``, `IOP_Subgradient.tex` lines 1158–1160): Interiority and Sign in $\partial \mathbf{F}(x) = \{[2, 4] \odot x \ominus [0, 2]\}$

- **Source (`arXiv:2104.07497v1`)**: For $\mathcal{X} = [-1, 2]$ and $\mathbf{F}(x) = [1, 2] \odot x^2 \ominus [0, 2] \odot (x+1) \oplus [4, 6] = [x^2 - 2x + 2, 2x^2 + 6]$, writes $\partial \mathbf{F}(x) = \{\nabla \mathbf{F}(x)\} = \{[2, 4] \odot x \ominus [0, 2]\}$ for all $x \in \mathcal{X}$.
- **Formalization note**: Singleton equality $\partial \mathbf{F}(x) = \{\nabla \mathbf{F}(x)\}$ with $\nabla \mathbf{F}(x) = [2x - 2, 4x]$ holds on the interior $(-1, 2)$ (see Item 5 and `exists_boundary_ghSubdiffVec_ne_singleton_intervalGrad` for boundary behavior), and $[2, 4] \odot x \ominus [0, 2] = [2x - 2, 4x]$ holds for $x \ge 0$ (whereas for $x < 0$, $[2, 4] \odot x = [4x, 2x]$ gives $[4x - 2, 2x]$). Because $[0, 1] \subset (-1, 2) \cap \mathbb{R}_{\ge 0}$, every conclusion used in Example 4.2 and Remark 7 (that every $\bar{x} \in [0, 1]$ is an efficient solution with $\mathbf{0} \notin \partial \mathbf{F}(\bar{x})$, and that $\bar{x} = 0$ refutes the converse of Theorem 4.2 (`\ref{tsoc2}`)) holds verbatim and is proved in `Papers.arxiv_2104_07497.isEfficientSolution_quad_not_converse` (`Optimality.lean`).

## Source & Attribution

- **Title**: *Generalized-Hukuhara Subgradient and its Application in Optimization Problem with Interval-valued Functions*
- **Author(s)**: Amit Kumar Debnath, Debdas Ghosh, Radko Mesiar, Ram Surat Chauhan
- **Copyright**: Copyright © 2021 Amit Kumar Debnath, Debdas Ghosh, Radko Mesiar, Ram Surat Chauhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.07497 (`arXiv:2104.07497v1`, submitted 2021-04-15); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory formalizes `arXiv:2104.07497v1` (`IOP_Subgradient.tex`) in Lean 4 (`namespace Papers.arxiv_2104_07497`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproven conjecture hypotheses.

Every section (Sections 2–4) and every proof appendix (Appendices A–J) of the preprint is formalized on canonical mathematical carriers:

- Compact real intervals `NonemptyInterval ℝ` with Moore interval arithmetic (`+`, `*`, `mooreSub`, guarded `mooreDiv`), generalized-Hukuhara difference `markovSub`, `LU`-dominance `compLe` / `compStrictLe`, and Markov `gH`-derivatives (`HasMarkovDerivAt`, `HasMarkovLineDerivAt`, `HasIntervalPartialDerivAt`, `intervalGrad`, `HasMarkovFDerivAt`) from `PaperLib.Analysis.IntervalCalculus.Basic`, `PaperLib.Analysis.IntervalCalculus.MarkovDeriv`, and `PaperLib.Analysis.IntervalCalculus.Multivariate`.
- Euclidean spaces `EuclideanSpace ℝ (Fin n)` and real normed spaces `[NormedAddCommGroup E] [NormedSpace ℝ E]` for directional `gH`-derivatives, linear and bounded linear interval-valued operators, operator norms `ghOpNorm`, vector `gH`-subdifferentials `ghSubdiffVec`, and operator `gH`-subdifferentials `ghSubdiffLin`.

Where statements in `arXiv:2104.07497v1` omit hypotheses required due to interval width arithmetic or boundary normal cones (such as interiority, convexity, singleton/length-concordant intervals, or operator vs coordinate-vector subgradients), this formalization provides both compiling counterexamples on genuine interval-valued functions and sharp amended theorems; see `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv_2104_07497.lean`](Papers/arxiv_2104_07497/) | Re-exports all ten paper modules with full source correspondence |
| §2.1 & Appendix A | [`IntervalSpace.lean`](Papers/arxiv_2104_07497/IntervalSpace.lean) | Moore subtraction `mooreSub`, guarded division `mooreDiv`, tuple operations (`tupleMooreSub`, `tupleGHSub`, `intervalDot`), dominance bridges (`compStrictLe_iff_lt_or_lt`, `tupleCompLe`), norm `intervalVecNorm` (Appendix A), `IsBoundedSeq`, and `ConvergesToGH` |
| §2.2, §3 Norm & Appendices B, C, E, F | [`LinearOperators.lean`](Papers/arxiv_2104_07497/LinearOperators.lean) | `IsConvexIVF`, `IsGHContinuousAt`/`On` (Appendix B), `IsConvexIVF.isGHContinuousOn_of_isOpen` (Appendix C), `IsGHLipschitzOn`, `hasMarkovDerivAt_of_endpoints_eq` & converse disproof, `HasGHDirDerivAt`, `IsLinearIVF`, `IsBoundedLinearIVF`, `IsGHContinuousLinearIVF`, and `ghOpNorm` (Appendices E–F) |
| §2.2 & Appendix D | [`Differentiability.lean`](Papers/arxiv_2104_07497/Differentiability.lean) | `HasGHDiffAt`/`IsGHDiffAt`, `HasGHDiffAtAdd`/`IsGHDiffAtAdd`, separation counterexample `exists_hasGHDiffAt_not_isGHDiffAtAdd`, gradient representation, directional derivatives, and `compLe_intervalDot_intervalGrad_markovSub` (Appendix D) |
| §3 (lines 518–708) | [`Subdifferential.lean`](Papers/arxiv_2104_07497/Subdifferential.lean) | `IsGHSubgradientVec`, `ghSubdiffVec`, `IsGHSubgradientLin`, `ghSubdiffLin`, `intervalGrad_mem_ghSubdiffVec`, absolute-value example `ghSubdiffVec_abs_smul_eq`, Zhang comparison (`IsZhangSubgradientVec`, `polynomial_mem_ghSubdiffVec_not_isZhangSubgradientVec`), and norm subdifferential (`ghSubdiffLin_norm_smul_subset`, `ghSubdiffLin_norm_smul_pure_eq`, `ghSubdiffLin_norm_smul_eq`) |
| §3 (lines 711–778) & Remark 6(i) | [`DirectionalDeriv.lean`](Papers/arxiv_2104_07497/DirectionalDeriv.lean) | Directional-derivative characterizations (`mem_ghSubdiffVec_iff_forall_compLe_ghDirDeriv_of_mem_interior`, `mem_ghSubdiffVec_iff_forall_feasible_dir`), singleton criterion `ghSubdiffVec_eq_singleton_intervalGrad`, and Karaman comparison `exists_ghSubdiffLin_disjoint_pure_strongDual` |
| §3 (lines 782–803) | [`MaxFormula.lean`](Papers/arxiv_2104_07497/MaxFormula.lean) | Two-dimensional vector-subgradient counterexample `exists_ghDirDeriv_ne_max_ghSubdiffVec` and Moreau–Rockafellar maximum formulas `isGreatest_eval_ghSubdiffLin_univ` & `isGreatest_eval_ghSubdiffLin` |
| §3 (lines 806–989) & Appendices G–J | [`Regularity.lean`](Papers/arxiv_2104_07497/Regularity.lean) | Weighting map `wmap`, `inner_wmap_le_of_compLe` (Appendix G), `intervalVecNorm_le_of_wmap_bound` (Appendix H), interior compact boundedness `isBounded_subdifferential_set_of_compact_subset_interior`, sequential `gH`-closedness `convergesToGH_mem_ghSubdiffVec`, Appendices I–J, parabolic-wedge counterexample, and `gH`-Lipschitz theorems |
| §3 (lines 992–1021) | [`ChainRule.lean`](Papers/arxiv_2104_07497/ChainRule.lean) | `matrixLinearMap`, `matrixTransposeMul`, chain-rule counterexamples (`exists_image_subdiff_not_mem_comp_subdiff`, `exists_comp_subdiff_not_in_image_subdiff`), and repaired chain rules (`ghSubdiffLin_comp_inclusion`, `matrixTransposeMul_mem_ghSubdiffVec_comp_of_pure`, `mem_ghSubdiffVec_comp_pure_iff_of_surjective`) |
| §3 (lines 1025–1052) | [`SumRule.lean`](Papers/arxiv_2104_07497/SumRule.lean) | Sum-rule counterexample `exists_sum_subdiff_disjoint` and length-concordant / real-valued sum rules (`markovSub_sum_eq_of_length_concordant`, `sum_mem_ghSubdiffVec_of_length_concordant`, `ghSubdiffVec_add_pure_subset`, `ghSubdiffVec_add_pure_fin_one`) |
| §4 (lines 1066–1210) | [`Optimality.lean`](Papers/arxiv_2104_07497/Optimality.lean) | Efficient solutions `IsEfficientSolution`, sufficient conditions `isEfficientSolution_of_zero_mem_ghSubdiffVec` & `isEfficientSolution_of_not_compStrictLe_ghSubdiffVec`, worked examples (`isEfficientSolution_piecewise_abs_two`, `isEfficientSolution_quad_not_converse`), and 2D joint non-vacuity witness `nonvacuous_intended_domain_dim_two` |

---

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2104_07497'
lake exe axioms --module 'Papers.arxiv_2104_07497'
```
