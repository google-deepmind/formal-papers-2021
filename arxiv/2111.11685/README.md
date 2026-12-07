# Formalization of `arXiv:2111.11685v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified in the compiled text of Shyam Swarup Mondal, *Boundedness and Nuclearity of pseudo-differential operators on Homogeneous Trees* (`arXiv:2111.11685v1`, `main.tex`). Each entry records the compiled location, explains why the printed formulation does not hold under the stated hypotheses, specifies the repaired Lean formalization, and cites a compiling counterexample in [ErrataCounterexamples.lean](Papers/arxiv_2111_11685/ErrataCounterexamples.lean) (Formalization notes 1–3), [ErrataSymbolProducts.lean](Papers/arxiv_2111_11685/ErrataSymbolProducts.lean) (Formalization notes 4–7 and $p > 2$ in Note 8), or [ErrataProducts.lean](Papers/arxiv_2111_11685/ErrataProducts.lean) ($1 \le p < 2$ in Note 8).

### 1. Plancherel Normalizing Constant (`main.tex:235`, Section 2.2)

- **Printed statement**: The Plancherel measure $\mathrm{d}\mu(s) = c_P |c(s)|^{-2}\,\mathrm{d}s$ on $[0, \tau]$ with $\tau = \pi / \log q$ specifies $c_P = \frac{q \log q}{4\pi(q + 1)}$, together with the inversion and Plancherel formulas over $\Omega \times [0, \tau]$ (`main.tex:228–242`).
- **Note**: Because $|c(s)|^{-2}$ is even in $s$ and satisfies $\int_{-\tau}^{\tau} |c(s)|^{-2}\,\mathrm{d}s = \frac{4\pi(q + 1)}{q \log q}$, the half-period integral over $[0, \tau]$ has total mass $\int_0^\tau \frac{q \log q}{4\pi(q + 1)} |c(s)|^{-2}\,\mathrm{d}s = \frac{1}{2}$ rather than $1$. Thus $\frac{q \log q}{2\pi(q + 1)}$ is the normalizing constant for $[0, \tau]$ (whereas $\frac{q \log q}{4\pi(q + 1)}$ corresponds to integration over $[-\tau, \tau]$).
- **Amended formalization**: `ProbabilityTheory.plancherelMeasure` (in `PaperLib.Probability.TreeHeatKernel.HelgasonInversion`) and `plancherelConstant` (in [Defs.lean](Papers/arxiv_2111_11685/Defs.lean)) use $c_P = \frac{q \log q}{2\pi(q + 1)}$ on $[0, \tau]$, with `plancherelConstant_eq_two_mul_paper` relating it to `plancherelConstantPaper`.
- **Counterexample**: `erratum1_plancherelConstantPaper_fails` in [ErrataCounterexamples.lean](Papers/arxiv_2111_11685/ErrataCounterexamples.lean) evaluates the Helgason inversion integral at the root $o$ of $\delta_o$ on the cubic homogeneous tree ($q = 2$) scaled by `plancherelConstantPaper 2 / plancherelConstant 2`, obtaining $1/2 \ne 1 = \delta_o(o)$.

### 2. Omitted Exponential Weight in Corollary 3.1 (`main.tex:321–326`, Section 3)

- **Printed statement**: Corollary 3.1 asserts that an operator $T$ with symbol $\sigma$ belongs to $S_r(L^2(G/H))$ if and only if $\sum_{x \in \mathfrak{X}} \int_{\Omega \times [0, \tau]} |\sigma_1(x, \omega, s)|^2\,\mathrm{d}\nu(\omega)\,\mathrm{d}\mu(s) < \infty$, where $\sigma_1$ is the symbol of $|T|^{r/2}$ (also writing $L^2(G/H)$ instead of $L^2(\mathfrak{X})$).
- **Note**: Applying Theorem 3.1 to $|T|^{r/2}$ requires the squared $L^2$-norm of $b_1(x, \omega, s) = \overline{\sigma_1(x, \omega, s)}\, q^{(\frac{1}{2} + i s) h_\omega(x)}$, which satisfies $|b_1(x, \omega, s)|^2 = q^{h_\omega(x)} |\sigma_1(x, \omega, s)|^2$. Omitting the weight $q^{h_\omega(x)}$ makes the unweighted integral diverge for compact trace-class projections supported along a geodesic ray.
- **Amended formalization**: `corollary_schatten_symbol_criterion` in [BoundednessWeakType.lean](Papers/arxiv_2111_11685/BoundednessWeakType.lean) states the criterion on $\ell^2(V)$ with the weighted integrand $q^{h_\omega(x)} |\sigma_1(x, \omega, s)|^2$ and derives compactness and $L^2$ regularity of $b_1$ internally without extra hypotheses.
- **Counterexample**: `erratum2_cor33_unweighted_integral_diverges` in [ErrataCounterexamples.lean](Papers/arxiv_2111_11685/ErrataCounterexamples.lean) constructs on the cubic tree ($q = 2$) the rank-1 orthogonal projection $P = \mathrm{rankOne}\ \mathbb{C}\ u\ u \in S_1$ ($|P|^{1/2} = P$) for a unit vector $u$ with $u(x_n) = c_0 / (10(n+1))$ along a geodesic ray $\omega_0$, together with a measurable symbol $\sigma_1$ representing $|P|^{1/2}$. The weighted sum converges to $1$, whereas the unweighted sum $\sum_{x \in V} \int_{\Omega \times \mathbb{R}} |\sigma_1(x, \omega, s)|^2\,\mathrm{d}(\nu_o \otimes \mu)$ diverges.

### 3. Dual-Exponent Typo in Theorem 5.1 (`main.tex:523`, Section 5)

- **Printed statement**: Theorem 5.1 (lines 520–536) states that $T : L^{p_1}(X_1, \mu_1) \to L^{p_2}(X_2, \mu_2)$ ($1 \le p_1, p_2 < \infty$) is nuclear if and only if there exist sequences $\{g_n\}_{n=1}^\infty$ in $L^{p_1}(X_1, \mu_1)$ and $\{h_n\}_{n=1}^\infty$ in $L^{p_2}(X_2, \mu_2)$ representing the kernel with $\sum_{n=1}^\infty \|g_n\|_{L^{p_1'}(X_1, \mu_1)} \|h_n\|_{L^{p_2}(X_2, \mu_2)} < \infty$.
- **Note**: Line 523 prints $L^{p_1}(X_1, \mu_1)$ instead of the conjugate space $L^{p_1'}(X_1, \mu_1)$ used in the norm bound on line 534 (and in lines 543 and 565). On an infinite-measure space with $p_1 = 1$, a bounded linear functional $g \in (L^1)' \cong L^\infty$ need not belong to $L^1$.
- **Amended formalization**: `theorem_delgado_nuclear_kernel` and `theorem_delgado_nuclear_kernel_lp` in [Nuclearity.lean](Papers/arxiv_2111_11685/Nuclearity.lean) (and `MeasureTheory.Lp.mem_nuclearOperators_iff_exists_kernel` / `lp.mem_nuclearOperators_iff_exists_kernel` in `PaperLib.Analysis.OperatorIdeal.LpNuclearKernel`) place $g_n \in L^{p_1'}(X_1, \mu_1)$ and hold for all $1 \le p_1 < \infty$, $1 \le p_2 \le \infty$. (In the trace formula Eq. (5.1), `theorem_delgado_nuclear_trace` integrates the diagonal series $\sum_n h_n(x) g_n(x)$ rather than $K(x, x)$ since $K$ is determined only $\mu \otimes \mu$-a.e. off the null diagonal.)
- **Counterexample**: `erratum3_thm51_lp1_instead_of_dual_fails` in [ErrataCounterexamples.lean](Papers/arxiv_2111_11685/ErrataCounterexamples.lean) takes $X_1 = \mathbb{R}$ (Lebesgue measure), $X_2 = \mathrm{Fin}\ 1$ (counting measure), $p_1 = p_2 = 1$, and the rank-1 nuclear integration functional $T(f)(0) = \int_{\mathbb{R}} f(y)\,\mathrm{d}y$ with kernel $K(0, y) = 1$, proving that no $g \in L^1(\mathbb{R})$ satisfies $g =^{\mathrm{a.e.}} 1$, nor can $1 = \sum_{n=0}^\infty h_n(0) g_n(y)$ a.e. hold with $g_n \in L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$, $h_n \in L^1(\mathrm{Fin}\ 1)$, and $\sum_{n=0}^\infty \|g_n\|_{L^\infty} \|h_n\|_{L^1} < \infty$.

### 4. Exponent Range and Convergence Mode in Theorem 5.2 (`main.tex:564–635`, Section 5)

- **Printed statement**: Theorem 5.2 asserts for all $1 \le p_1, p_2 < \infty$ that $T_\sigma : L^{p_1}(\mathfrak{X}) \to L^{p_2}(\mathfrak{X})$ is nuclear if and only if there exist $\{g_k\} \subset L^{p_1'}(\mathfrak{X})$ and $\{f_k\} \subset L^{p_2}(\mathfrak{X})$ with $\sum_k \|g_k\|_{L^{p_1'}} \|f_k\|_{L^{p_2}} < \infty$ such that
  $$\sigma(x, \omega, s) = q^{-(\frac{1}{2} - i s) h_\omega(x)} \sum_{k=-\infty}^{\infty} f_k(x) \overline{\mathcal{H}\overline{g_k}(\omega, s)}$$
  for every $(x, \omega, s) \in \mathfrak{X} \times \Omega \times [0, \tau]$.
- **Note**: For $1 \le p_1 < 2$, the conjugate exponent satisfies $p_1' > 2$, so $\overline{g_k} \in \ell^{p_1'}(\mathfrak{X})$ need not belong to $\ell^2(\mathfrak{X})$, the Helgason transform $\mathcal{H}\overline{g_k}$ is not generally defined in $L^2(\Omega \times [0, \tau])$, and nuclear operators $\ell^{p_1}(\mathfrak{X}) \to \ell^{p_2}(\mathfrak{X})$ need not admit any integrable symbol $\sigma$ at all. Even for $2 \le p_1 < \infty$ ($1 < p_1' \le 2$), the expansion holds in $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ and almost everywhere (rather than unconditionally at every point $(x, \omega, s)$). (The printed text also mixes $k = 1 \dots \infty$ with $k = -\infty \dots \infty$ in lines 565–571 and writes $f(x, \omega, s)$ in place of $\sigma(x, \omega, s)$ at line 583.)
- **Amended formalization**: `theorem_nuclear_symbol_expansion` in [Nuclearity.lean](Papers/arxiv_2111_11685/Nuclearity.lean) assumes $2 \le p_1 < \infty$ (with $1 \le p_2 \le \infty$) and derives $b(x, \cdot) \in L^2$ together with $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ and a.e. convergence from fiberwise integrability of $\sigma$; `theorem_nuclear_of_symbol_series` states the converse for all $1 \le p_1 < \infty$, $1 \le p_2 \le \infty$ under $g_k \in \ell^{p_1'}(V) \cap \ell^2(V)$. The kernel characterization (`theorem_nuclear_iff_kernel_expansion`) remains valid for all $1 \le p_1 < \infty$, $1 \le p_2 \le \infty$.
- **Counterexample**: `erratum4_thm52_p1_lt_two_no_symbol` in [ErrataSymbolProducts.lean](Papers/arxiv_2111_11685/ErrataSymbolProducts.lean) constructs on the cubic tree ($q = 2$) for $p_1 = p_2 = 1$ the rank-1 nuclear operator $A(f)(x) = \delta_{x, o} \sum_{y \in V} f(y)$, and proves using spherical-function decay that no integrable symbol $\sigma(o, \cdot)$ can satisfy $K_\sigma(o, y) = 1$ for all $y \in V$, so no integrable symbol represents $A$.

### 5. Exponent Range and Typos in Theorem 5.4 and Corollary 5.2 (`main.tex:720–788`, Section 5.1)

- **Printed statement**: Theorem 5.4 (`main.tex:720–729`) claims for all $1 \le p_1, p_2 < \infty$ that $T_\sigma^*$ has the Helgason-series symbol $\sigma^*(x, \omega, s) = q^{-(\frac{1}{2} - i s) h_\omega(x)} \sum_k \overline{\mathcal{H} f_k(\omega, s)}\, \overline{g_k(x)}$ with $\sum_k \|g_k\|_{L^{p_1'}} \|h_k\|_{L^{p_2}} < \infty$.
- **Note**: For $p_2 > 2$, factors $f_k \in \ell^{p_2}(\mathfrak{X})$ need not belong to $\ell^2(\mathfrak{X})$, so $\mathcal{H} f_k$ is not generally defined in $L^2(\Omega \times [0, \tau])$ and $A(\delta_o)$ need not admit any adjoint symbol $\sigma^*$ with $\sigma^*(o, \cdot)$ integrable. Moreover, the proof's reliance on Theorem 5.2 fails when $1 \le p_1 < 2$ (Note 4), although Theorem 5.4 itself remains true for all $1 \le p_1 < \infty$ and $1 \le p_2 \le 2$ via the kernel expansion (Theorem 5.3). Furthermore, line 727 (and Corollary 5.2, line 782) prints $\|h_k\|_{L^{p_2}}$ instead of $\|f_k\|_{L^{p_2}}$, and line 770 prints $f_k(a)$ for $f_k(b)$.
- **Amended formalization**: In [AdjointsProducts.lean](Papers/arxiv_2111_11685/AdjointsProducts.lean), `theorem_nuclear_dualMap_nuclear` establishes Banach-dual nuclearity for all $1 \le p_1, p_2 \le \infty$, and `theorem_nuclear_adjoint_symbol` establishes the full adjoint symbol theorem for **all** $1 \le p_1 < \infty$ and $1 \le p_2 \le 2$ via Theorem 5.3 (`theorem_nuclear_iff_kernel_expansion`), connecting $\sigma$ and $\sigma^*$ through $K_{\sigma^*}(y, x) = \overline{K_\sigma(x, y)}$ with $\|f_k\|_{\ell^{p_2}}$ and $L^2$/a.e. convergence.
- **Counterexample**: `erratum5_thm55_p2_gt_two_no_adjoint_symbol` in [ErrataSymbolProducts.lean](Papers/arxiv_2111_11685/ErrataSymbolProducts.lean) exhibits for $p_1 = 2$, $p_2 = 4$ on the cubic tree ($q = 2$) the vector $f_0(x) = 2^{-d(o, x)/3} \in \ell^4(V) \setminus \ell^2(V)$, the rank-1 nuclear operator $A(u) = u(o) f_0 : \ell^2(V) \to \ell^4(V)$, and an integrable symbol $\sigma$ representing $A$, proving that $f_0 \notin \ell^2(V)$, $f_0 \notin \mathcal{H}^{-1}(L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu))$, and no symbol $\sigma^*$ with $\sigma^*(o, \cdot)$ integrable represents the adjoint $A^* : \ell^{4/3}(V) \to \ell^2(V)$.

### 6. Duplicate Right-Hand Side in Corollary 5.5 (`main.tex:891–894`, Section 5.2)

- **Printed statement**: Corollary 5.5 states that a nuclear operator $T_\sigma : L^2(\mathfrak{X}) \to L^2(\mathfrak{X})$ is normal if and only if for all $(b, \omega, s) \in \mathfrak{X} \times \Omega \times [0, \tau]$,
  $$\sum_{x \in \mathfrak{X}} q^{(\frac{1}{2} - i s) h_\omega(x)} \sigma(x, \omega, s) (\mathcal{H}^{-1}\sigma'(x, \cdot, \cdot))(b) = \sum_{x \in \mathfrak{X}} q^{(\frac{1}{2} - i s) h_\omega(x)} \sigma(x, \omega, s) (\mathcal{H}^{-1}\sigma'(x, \cdot, \cdot))(b),$$
  where $\sigma'(x, \omega, s) = q^{(\frac{1}{2} + i s) h_\omega(x)} \overline{\sigma(x, \omega, s)}$.
- **Note**: The right-hand side duplicates the left-hand side verbatim (instead of giving the product symbol of $T_\sigma T_\sigma^*$ using $\sigma^*$). As printed, the equation holds identically for every symbol, including non-normal nuclear operators.
- **Amended formalization**: `corollary_nuclear_normal_iff` in [AdjointsProducts.lean](Papers/arxiv_2111_11685/AdjointsProducts.lean) uses $\sigma^* = \mathrm{adjointIntegralSymbol}\ T\ q\ o\ \sigma$ and proves that `IsStarNormal A` holds if and only if `productSymbol T o q σ σ b` (for $A^\dagger \circL A$) agrees with `productSymbol T o q σstar σstar b` (for $A \circL A^\dagger$) almost everywhere for every $b \in V$.
- **Counterexample**: `erratum6_cor511_duplicate_rhs_satisfied_by_nonnormal` in [ErrataSymbolProducts.lean](Papers/arxiv_2111_11685/ErrataSymbolProducts.lean) constructs the non-normal rank-1 shift $A = \mathrm{rankOne}\ \mathbb{C}\ \delta_{x_1}\ \delta_o$ ($x_1 \ne o$) on $\ell^2(V)$ for the cubic tree ($q = 2$), provides an explicit representing symbol $\sigma$ satisfying the exact printed identical-sides equation (with the `helgasonInverse` factor) for all $(b, \omega, s)$, and proves `¬ IsStarNormal A`.

### 7. Pointwise Vertex-Sum Divergence in Theorem 5.5 (`main.tex:790–795`, Section 5.1)

- **Printed statement**: Theorem 5.5 states that if $T_\sigma : L^2(\mathfrak{X}) \to L^2(\mathfrak{X})$ is nuclear, then for every $(y, \omega_1, s_1) \in \mathfrak{X} \times \Omega \times [0, \tau]$,
  $$\sigma^*(y, \omega_1, s_1) = q^{-(\frac{1}{2} - i s_1) h_{\omega_1}(y)} \sum_{x \in \mathfrak{X}} q^{(\frac{1}{2} - i s_1) h_{\omega_1}(x)} \int_{\Omega} \int_0^\tau \overline{\sigma(x, \omega, s)}\, q^{(\frac{1}{2} + i s) h_\omega(x)} q^{(\frac{1}{2} - i s) h_\omega(y)}\, \mathrm{d}\nu(\omega)\, \mathrm{d}\mu(s).$$
- **Note**: Because $|q^{(\frac{1}{2} - i s_1) h_{\omega_1}(x)}| = q^{h_{\omega_1}(x)/2}$ grows exponentially ($q^{d(o, x)/2}$) along the ray $\omega_1$, square-summability of the matrix column $x \mapsto (T_\sigma \delta_y)(x) = \int \overline{\sigma(x, \cdot)} q^{(\frac{1}{2}+is)h_\omega(x)} q^{(\frac{1}{2}-is)h_\omega(y)}$ guarantees unconditional convergence of the sum in $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ (for any bounded $T_\sigma$), but the unguarded pointwise vertex sum on the right-hand side can diverge even for rank-1 nuclear operators.
- **Amended formalization**: `theorem_nuclear_adjoint_integral_formula` in [AdjointsProducts.lean](Papers/arxiv_2111_11685/AdjointsProducts.lean) establishes unconditional $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ convergence of `adjointIntegralSymbol T q o σ y` and adjoint representation for every bounded $A : \ell^2(V) \toL[\mathbb{C}] \ell^2(V)$ representing $T_\sigma$, and proves a.e. agreement with the pointwise vertex sum under the weighted summability hypothesis $\sum_{x \in V}' \|A(\delta_y)(x)\| q^{d(o, x)/2} < \infty$.
- **Counterexample**: `erratum7_thm57_pointwise_series_diverges` in [ErrataSymbolProducts.lean](Papers/arxiv_2111_11685/ErrataSymbolProducts.lean) constructs on the cubic tree ($q = 2$) the rank-1 nuclear operator $A u = u(o) u_0$ where $u_0(x_n) = (n + 1)^{-1}$ along a ray $\omega_0$ ($u_0 \in \ell^2$), with integrable symbol $\sigma(x, p) = u_0(x) q^{-(\frac{1}{2} - i s) h_\omega(x)}$, and proves that at $y = o$ and $p_1 = (\omega_0, 0)$ the pointwise vertex sum diverges (terms along $x_{2k}$ have norm $2^k / (2k + 1) \ge 1$ for $k \ge 3$).

### 8. Product Symbol Formula Outside $p = 2$ and Typo in Corollary 5.4 (`main.tex:836–890`, Section 5.2)

- **Printed statement**: Theorem 5.6 (`main.tex:836–841`) and Corollary 5.4 (`main.tex:886–890`) assert for all $1 \le p < \infty$ that when $T_\sigma : L^p(\mathfrak{X}) \to L^p(\mathfrak{X})$ is nuclear and $T_\eta : L^p(\mathfrak{X}) \to L^p(\mathfrak{X})$ is bounded (with Corollary 5.4 line 887 printing $T_\tau$ instead of $T_\eta$), the composition is nuclear with symbol $\lambda(b, \omega, s) = q^{-(\frac{1}{2} - i s) h_\omega(b)} \sum_{x \in \mathfrak{X}} q^{(\frac{1}{2} - i s) h_\omega(x)} \sigma(x, \omega, s) (\mathcal{H}^{-1}\eta'(x, \cdot, \cdot))(b)$, where $\eta'$ uses the adjoint symbol $\eta^*$.
- **Note**: Ideal nuclearity (`B ∘L A`, `A ∘L B`) holds for all $1 \le p \le \infty$, but the product-symbol derivation (`main.tex:844–883`) uses Hilbert-space duality ($p = 2$) and Helgason inversion, and fails for both $p > 2$ and $1 \le p < 2$:
  - For $p > 2$, a nuclear (or bounded) operator $B : \ell^p(\mathfrak{X}) \to \ell^p(\mathfrak{X})$ represented by an integrable symbol $\eta$ need not admit any adjoint symbol $\eta^*$ whose $o$-fiber is integrable and recovers $B(\delta_o)(b)$ via $\overline{\mathcal{H}^{-1}(\eta^*)'(o, \cdot, \cdot)(b)}$.
  - For $1 \le p < 2$, even when $A_1, B_1 : \ell^p(\mathfrak{X}) \to \ell^p(\mathfrak{X})$ are nuclear with integrable symbols $\sigma_1, \eta_1$ and canonical integrable adjoint symbols $\eta^*, \sigma^*$ representing $B_1^*, A_2^*$, the vertex series defining `productSymbol` can fail to converge at every $(\omega, s)$ (so its `tsum` vanishes and fails to represent the composition), nor can any adjoint-representing symbol yield a valid product symbol.
- **Amended formalization**: In [AdjointsProducts.lean](Papers/arxiv_2111_11685/AdjointsProducts.lean), `theorem_comp_nuclear_left_nuclear` and `corollary_comp_nuclear_right_nuclear` prove left and right ideal nuclearity for all $1 \le p \le \infty$, while `theorem_product_nuclear_bounded_symbol` and `corollary_product_bounded_nuclear_symbol` formalize the product-symbol formula on $\ell^2(V)$ via `adjointIntegralSymbol` (with $T_\tau$ repaired to $T_\eta$).
- **Counterexamples**:
  - For $p = 4 > 2$: `erratum8_thm59_cor510_p_gt_two_no_adjoint_product_symbol` in [ErrataSymbolProducts.lean](Papers/arxiv_2111_11685/ErrataSymbolProducts.lean) constructs on the cubic tree ($q = 2$) the nuclear operators $A_1 u = u(o) \delta_o$, $B_1 u = u(o) f_0$ ($f_0(x) = 2^{-d(o, x)/3} \in \ell^4(V) \setminus \ell^2(V)$), and $(A_2, B_2) = (B_1, A_1)$ on $\ell^4(V)$ with integrable symbols $\sigma_i, \eta_i$, proving that no $\eta^*$ (resp. $\sigma^*$) integrable at $o$ yields a `productSymbol` representing $B_1 \circL A_1$ (Theorem 5.6) or $A_2 \circL B_2$ (Corollary 5.4).
  - For $p = 1 < 2$: `erratum8_thm59_cor510_p_lt_two_product_symbol_diverges` in [ErrataProducts.lean](Papers/arxiv_2111_11685/ErrataProducts.lean) constructs on the cubic tree ($q = 2$) the nuclear operators $A_1 u = \sum_{k=0}^\infty (k+1)^{-2} (\sum_{a \in S_o(r_k)} u(a)) \delta_{\gamma_{k+1}}$ ($r_k = 10(\lfloor k/2 \rfloor + 1) + (k \bmod 2)$), $B_1 u = (\sum_{k=0}^\infty 2^{-(k+1)} u(\gamma_{k+1})) \delta_o$, and $(A_2, B_2) = (B_1, A_1)$ on $\ell^1(V)$ with integrable symbols $\sigma_i, \eta_i$ and canonical integrable adjoint symbols representing $B_1^*, A_2^* : \ell^\infty(V) \to \ell^\infty(V)$, proving via spherical-function pair lower bounds that the `productSymbol` vertex series diverges for every $(\omega, s)$ at $b = o$ and no symbol representing the adjoint gives a `productSymbol` representing $B_1 \circL A_1$ (Theorem 5.6) or $A_2 \circL B_2$ (Corollary 5.4).

## Source & Attribution

- **Title**: *Boundedness and Nuclearity of pseudo-differential operators on Homogeneous Trees*
- **Author(s)**: Shyam Swarup Mondal
- **Copyright**: Copyright © 2021 Shyam Swarup Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11685 (`arXiv:2111.11685v1`, 2021-11-23); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes all 21 compiled mathematical definitions, lemmas, theorems, and corollaries of Shyam Swarup Mondal's preprint `arXiv:2111.11685v1` (`main.tex`, active text prior to `\end{document}`) entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, `sorry` placeholders, or open-conjecture hypotheses. Draft statements enclosed in `%`-comments in `main.tex` (lines 359, 362, 365, and 1150) are not part of the compiled preprint and are excluded.

Eight mathematical discrepancies identified during formalization (a normalizing factor of $2$ in the Plancherel constant $c_P$, an omitted $q^{h_\omega(x)}$ weight in Corollary 3.1, an omitted dual prime on $p_1$ in Theorem 5.1, the necessity of $p_1 \ge 2$ and $L^2$/a.e. convergence in Theorem 5.2, the necessity of $p_2 \le 2$ and symbol/factor typos in Theorem 5.4, a duplicated right-hand side in Corollary 5.5, potential pointwise vertex-series divergence in Theorem 5.5, and failure of the $\ell^2$-adjoint product symbol formula outside $p = 2$ ($p > 2$ and $1 \le p < 2$) in Theorem 5.6 / Corollary 5.4) are amended in the main theorems and refuted in their printed form by explicit Lean counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2111_11685/ErrataCounterexamples.lean), [ErrataSymbolProducts.lean](Papers/arxiv_2111_11685/ErrataSymbolProducts.lean), and [ErrataProducts.lean](Papers/arxiv_2111_11685/ErrataProducts.lean); see `## Formalization Notes`.

All results live inside `namespace Papers.arxiv_2111_11685` and are built on canonical `Mathlib`, `TauCeti`, and reusable `PaperLib` foundations (`lp`, `MeasureTheory.Lp`, `SimpleGraph.regularTreeGraph`, `SimpleGraph.harmonicMeasure`, `ContinuousLinearMap.MemSchatten`, and `TauCeti.nuclearOperators`).

## Module Map

### Paper Modules (`Papers.arxiv_2111_11685`)

- [Papers/arxiv_2111_11685.lean](Papers/arxiv_2111_11685/): root module re-exporting all seven paper files.
- [Defs.lean](Papers/arxiv_2111_11685/Defs.lean): spectral period $\tau = \pi / \log q$, Plancherel measure $\mathrm{d}\mu$ and phase measure $\nu_o \otimes \mu$, Helgason–Fourier transform, pseudo-differential operators $T_\sigma$ (Definition 2.1), integral kernels $K_\sigma$, conjugate symbol kernels $b$, and weak type $(p, q)$ operators (Definition 4.1).
- [BoundednessWeakType.lean](Papers/arxiv_2111_11685/BoundednessWeakType.lean): Hilbert–Schmidt characterization (Theorem 3.1), Schatten fractional-power rescaling and weighted criterion (Lemma 3.2, Corollary 3.1), $\ell^2$ boundedness under symbol domination (Theorem 3.3), compactness (Corollary 3.2), weak-type strong boundedness estimates (Theorems 4.2 and 4.3), and $\ell^p$-boundedness from $\ell^{q'}$ kernels (Corollary 4.1).
- [Nuclearity.lean](Papers/arxiv_2111_11685/Nuclearity.lean): Delgado's $L^p$ and $\ell^p$ nuclear kernel characterization and trace formula (Theorem 5.1 and Eq. (5.1)), kernel expansion characterization (Theorem 5.3), Helgason symbol expansion characterization for $2 \le p_1 < \infty$ and converse for $\ell^{p_1'} \cap \ell^2$ (Theorem 5.2), and the symbolic trace formula (Corollary 5.1).
- [AdjointsProducts.lean](Papers/arxiv_2111_11685/AdjointsProducts.lean): Banach-dual and sesquilinear adjoint nuclearity and symbol formulas (Theorems 5.4 and 5.5), self-adjointness criteria (Corollaries 5.2 and 5.3), left/right ideal nuclearity and product symbol formulas (Theorem 5.6, Corollary 5.4), and the normality criterion (Corollary 5.5).
- [ErrataCounterexamples.lean](Papers/arxiv_2111_11685/ErrataCounterexamples.lean): explicit counterexamples on `regularTreeGraph 3`, $\mathbb{R}$, and $\mathrm{Fin}\ 1$ establishing Formalization notes 1–3 documented in `## Formalization Notes`.
- [ErrataSymbolProducts.lean](Papers/arxiv_2111_11685/ErrataSymbolProducts.lean): explicit counterexamples on `regularTreeGraph 3` establishing Formalization notes 4–7 and the $p > 2$ case of Note 8 documented in `## Formalization Notes`.
- [ErrataProducts.lean](Papers/arxiv_2111_11685/ErrataProducts.lean): explicit counterexample on `regularTreeGraph 3` establishing the $1 \le p < 2$ ($p = 1$) case of Note 8 (Theorem 5.6 and Corollary 5.4) documented in `## Formalization Notes`.

### Reusable Upstream Foundations (`PaperLib`)

- `PaperLib.Probability.TreeHeatKernel.HelgasonInversion`: Plancherel probability measure on $[0, \pi/\log q]$, orthogonality of spherical functions, and unitary Helgason–Fourier transform `SimpleGraph.helgasonEquiv` on homogeneous trees.
- `PaperLib.Analysis.OperatorIdeal.SchattenFractionalPower`: singular-value identity and Schatten rescaling `ContinuousLinearMap.memSchatten_iff_memSchatten_modulus_rpow`.
- `PaperLib.Analysis.OperatorIdeal.LpNuclearKernel`: metric approximation property for $L^p(\mu)$ and $\ell^p$, nuclear trace `NormedSpace.nuclearTrace`, and Delgado's $L^p$/$\ell^p$ nuclear kernel and trace characterization.

## Source Correspondence

| Paper Item | Location in `main.tex` (`arXiv:2111.11685v1`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2.2 (Plancherel / Helgason) | lines 220–245 | `tau`, `plancherelConstant`, `treePlancherelMeasure`, `treePhaseMeasure`, `treeHelgasonTransform` |
| Definition 2.1 | lines 246–253 | `pseudoDiffKernel`, `pseudoDiffOp`, `RepresentsPseudoDiffOp` |
| Theorem 3.1 | lines 283–314 | `theorem_symbol_memLp_of_hilbertSchmidt`, `theorem_hilbertSchmidt_of_symbol_memLp` |
| Lemma 3.2 | lines 317–319 | `lemma_schatten_modulus_rpow` |
| Corollary 3.1 | lines 321–326 | `corollary_schatten_symbol_criterion` (repaired) |
| Theorem 3.3 | lines 333–357 | `theorem_l2_bounded_of_domination` |
| Corollary 3.2 | lines 369–375 | `corollary_compact_of_symbol_memLp` |
| Definition 4.1 | lines 383–390 | `IsWeakType`, `IsWeakTypeTree` |
| Theorem 4.2 | lines 399–424 | `theorem_strong_lp_of_weak_type` |
| Corollary 4.1 | lines 427–453 | `corollary_lp_bounded_of_kernel_memLq` |
| Theorem 4.3 | lines 458–496 | `theorem_strong_lr_of_weak_type` |
| Theorem 5.1 | lines 520–536 | `theorem_delgado_nuclear_kernel`, `theorem_delgado_nuclear_kernel_lp` (repaired) |
| Trace formula (Eq. (5.1)) | lines 541–560 | `theorem_delgado_nuclear_trace`, `theorem_delgado_nuclear_trace_lp` |
| Theorem 5.2 | lines 564–635 | `theorem_nuclear_symbol_expansion`, `theorem_nuclear_of_symbol_series` (repaired) |
| Theorem 5.3 | lines 645–680 | `theorem_nuclear_iff_kernel_expansion` |
| Corollary 5.1 | lines 683–710 | `corollary_nuclear_trace_symbol` |
| Theorem 5.4 | lines 720–775 | `theorem_nuclear_dualMap_nuclear`, `theorem_nuclear_adjoint_symbol` (repaired) |
| Corollary 5.2 | lines 779–788 | `corollary_nuclear_selfAdjoint_iff_series` |
| Theorem 5.5 | lines 790–820 | `theorem_nuclear_adjoint_integral_formula` (repaired) |
| Corollary 5.3 | lines 824–830 | `corollary_nuclear_selfAdjoint_iff_integral` |
| Theorem 5.6 | lines 836–883 | `theorem_comp_nuclear_left_nuclear`, `theorem_product_nuclear_bounded_symbol` (repaired) |
| Corollary 5.4 | lines 886–890 | `corollary_comp_nuclear_right_nuclear`, `corollary_product_bounded_nuclear_symbol` (repaired) |
| Corollary 5.5 | lines 891–894 | `corollary_nuclear_normal_iff` (repaired) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2111_11685
lake exe axioms --module Papers.arxiv_2111_11685
```
