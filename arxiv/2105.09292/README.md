# Formalization of `arXiv:2105.09292`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tianqi Feng, Jun Zhao, and Liangyun Chen, *"Conformal
$(\sigma,\tau)$-Derivations on Lie conformal superalgebras"* (`arXiv:2105.09292v1`).
All formalized statements are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) over a characteristic-zero base field $K$, using
canonical carriers from `PaperLib.Algebra.LieSuperalgebra.{Conformal,ConformalDerivation,
ConformalEndomorphismBracket}` and `Mathlib`.

## Formalization Notes

The following notes record nine items in Tianqi Feng, Jun Zhao, and Liangyun Chen,
*"Conformal $(\sigma,\tau)$-Derivations on Lie conformal superalgebras"*
(`arXiv:2105.09292v1`, `main.tex`), where compiled statements either are not valid as stated
under the paper's standing assumptions or require substantive formalization adjustments
(Proposition 3.4, Lemma 4.3, and Proposition 4.12). Each item below cites the compiled location,
summarizes any compiling counterexample or witness on a finite current Lie conformal
(super)algebra in [Counterexamples.lean](Papers/arxiv_2105_09292/Counterexamples.lean),
[RankCounterexample.lean](Papers/arxiv_2105_09292/RankCounterexample.lean), or
[SuperCounterexamples.lean](Papers/arxiv_2105_09292/SuperCounterexamples.lean), and records the sharp amended statement
proved in our formalization.

### 1. Corollary 2.5 (`main.tex`, lines 473–484)

- **Compiled statement**: Suppose $\sigma$ is an involutive automorphism ($\sigma^2 = \mathrm{id}$).
  If $\sigma$ commutes with every element of $\mathrm{CDer}_\sigma(\mathcal{R})$, then
  $\mathrm{CDer}_\sigma(\mathcal{R})$ is a Lie conformal superalgebra (i.e., closed under
  $[-_\lambda -]$).
- **Note**: In the proof (line 483), the authors evaluate
  $[f_\lambda g]_\mu([a_\gamma b])$ via Proposition 2.4 into
  $\mathrm{CDer}_{\sigma^2}(\mathcal{R})$, and then write $\sigma^2 = \sigma$ instead of
  $\sigma^2 = \mathrm{id}$. For a nontrivial involution $\sigma$, Proposition 2.4 places
  $[f_{(m)} g]$ in $\mathrm{CDer}_{\sigma^2}(\mathcal{R}) = \mathrm{CDer}(\mathcal{R})$, not
  in $\mathrm{CDer}_\sigma(\mathcal{R})$.
- **Counterexample (`corollary_2_5_counterexample` in `Counterexamples.lean`)**: Let
  $\mathcal{R} = \mathrm{Cur}(\mathfrak{d}_6)$ over $\mathbb{Q}$ be the 6-dimensional diamond
  current Lie conformal algebra with basis $\{h, p_1, q_1, p_2, q_2, z\}$ and nonzero brackets
  $[h, p_i] = p_i$, $[h, q_i] = -q_i$, $[p_i, q_i] = z$ ($i \in \{1, 2\}$), and let $\sigma$
  be the involutive conformal automorphism fixing $h, z$ and negating $p_1, q_1, p_2, q_2$
  ($\sigma^2 = \mathrm{id}$, $\sigma \neq \mathrm{id}$). Every
  $d \in \mathrm{CDer}_\sigma(\mathrm{Cur}(\mathfrak{d}_6))$ commutes with $\sigma$
  (`d6Sigma_comm_of_mem_cderSigma`), and the zero-mode maps $A, B$ defined on generators by
  $A(p_1) = p_2,\ A(q_2) = q_1$ and $B(q_1) = q_2,\ B(p_2) = p_1$ both lie in
  $\mathrm{CDer}_\sigma(\mathrm{Cur}(\mathfrak{d}_6))$, yet
  $[A_{(0)} B] \in \mathrm{CDer}(\mathrm{Cur}(\mathfrak{d}_6)) \setminus
  \mathrm{CDer}_\sigma(\mathrm{Cur}(\mathfrak{d}_6))$.
- **Adjusted formulation (`FundamentalProperties.lean`)**:
  - `cor_2_5_bracket_mem_cder`: under $\sigma^2 = 1$ and commutation of $f, g$ with $\sigma$,
    $[f_{(m)} g] \in \mathrm{CDer}(\mathcal{R})$.
  - `cor_2_5_closed_of_subset_cder`: under the additional condition
    $\mathrm{CDer}(\mathcal{R}) \subseteq \mathrm{CDer}_\sigma(\mathcal{R})$,
    $\mathrm{CDer}_\sigma(\mathcal{R})$ is closed under all conformal bracket modes
    $[-_{(m)} -]$.

### 2. Example 3.2 (`main.tex`, lines 580–586)

- **Compiled statement**: Let $G = \langle\sigma\rangle$ be a cyclic group and $* \in \{-, +,
  \star\}$. Define $H(\mathrm{CDer}_{\langle\sigma\rangle}^*(\mathcal{R}), t):= \sum_{k \in
  \mathbb{Z}} \mathrm{rank}(\mathrm{CDer}_{\sigma^k}^*(\mathcal{R})) t^k$. If $\sigma$ is of
  finite order, then $H(\mathrm{CDer}_{\langle\sigma\rangle}^*(\mathcal{R}), t)$ is a polynomial
  function in $\mathbb{Z}[t]$.
- **Note**: When $\sigma$ has finite order $m = \mathrm{orderOf}(\sigma) > 0$,
  $\sigma^{k + m} = \sigma^k$ for every $k \in \mathbb{Z}$. Hence the rank sequence
  $c_k = \mathrm{rank}(\mathrm{CDer}_{\sigma^k}^*(\mathcal{R}))$ is $m$-periodic across all
  $k \in \mathbb{Z}$ (including negative exponents $k < 0$ and arbitrarily large $k > 0$). While
  the bilateral series satisfies $(1 - t^m) H(t) = 0$ (and one period $[0, m)$ defines a
  polynomial), whenever any graded piece has positive rank the bilateral series
  $\sum_{k \in \mathbb{Z}} c_k t^k$ has infinitely many nonzero positive and negative degree terms
  and belongs neither to $\mathbb{Z}[t]$ nor to $\mathbb{Z}[t, t^{-1}]$.
- **Counterexample (`example_3_2_counterexample` in `RankCounterexample.lean`)**: On the
  centerless, finite-rank current Lie conformal algebra $\mathcal{R} = \mathrm{Cur}(\mathfrak{aff})$
  over $\mathbb{Q}$ with $\sigma = \mathrm{id}$ ($\mathrm{orderOf}(\sigma) = 1$), every piece
  $\mathrm{CDer}_{\sigma^k}^*(\mathrm{Cur}(\mathfrak{aff}))$ ($k \in \mathbb{Z}$,
  $* \in \{-, +, \star\}$) equals $\mathrm{CDer}(\mathrm{Cur}(\mathfrak{aff}))$, which has
  exact $\mathbb{Q}[\partial]$-rank $3 > 0$ (`curAff_cderSubmodule_rank`). Thus for every
  $* \in \{-, +, \star\}$, the bilateral Hilbert series has coefficient $3$ in every degree
  $k \in \mathbb{Z}$ and cannot be represented in $\mathbb{Z}[t]$ or $\mathbb{Z}[t, t^{-1}]$.
- **Adjusted formulation (`Interiors.lean`)**:
  - `example_3_2_cyclic_group`, `cderSigmaMinusSubmodule_zpow_periodic`,
    `cderSigmaPlusSubmodule_zpow_periodic`, `cderSigmaSubmodule_zpow_periodic`, and
    `zpow_rank_periodic_of_isOfFinOrder`: cyclic decomposition and $\mathrm{orderOf}(\sigma)$-periodicity
    for all three families $* \in \{-, +, \star\}$.
  - `isRationalBilateralHilbertSeries_of_isOfFinOrder` and `finiteOrderHilbertLaurentPoly`:
    bilateral rationality $(1 - t^{\mathrm{orderOf}(\sigma)}) H(t) = 0$ under explicit finite-rank
    hypotheses, together with the fundamental-domain polynomial on $[0, \mathrm{orderOf}(\sigma))$.

### 3. Proposition 3.4 (`main.tex`, Section 3)

- **Compiled statement**: Let $G = \langle\sigma\rangle$ be an infinite cyclic group. If there
  exists $l_0 \in \mathbb{N}^+$ and $d \in \mathrm{CDer}_{\sigma^{l_0}}(\mathcal{R})$ such that
  $\phi_d$ is invertible restricted to $\mathrm{CDer}_{\sigma^i}(\mathcal{R})$ for all
  $i \in \mathbb{Z} \setminus \{l_0\}$, then $H(\mathrm{CDer}_G^-(\mathcal{R}), t)$ is a
  rational function.
- **Adjustments**:
  1. The operator $\phi_d$ is not defined in the source manuscript; our formalization defines it
     concretely as the $K[\partial]$-linear zero-mode adjoint shift `adZeroModeShift`
     ($f \mapsto [d_{(0)} f]$).
  2. The statement writes $d \in \mathrm{CDer}_{\sigma^{l_0}}(\mathcal{R})$ and restricts
     $\phi_d$ to $\mathrm{CDer}_{\sigma^i}(\mathcal{R})$, whereas the proof invokes
     Proposition 3.3 to obtain $K[\partial]$-module isomorphisms
     $\phi_d : \mathrm{CDer}_{\sigma^k}^-(\mathcal{R}) \to \mathrm{CDer}_{\sigma^{k+l_0}}^-(\mathcal{R})$.
     We align the hypotheses to $d \in \mathrm{CDer}_{\sigma^{l_0}}^-(\mathcal{R})$ and
     bijectivity of `adZeroModeShift` on $\mathrm{CDer}_{\sigma^i}^-(\mathcal{R})$ for all
     $i \in \mathbb{Z} \setminus \{l_0\}$.
  3. Explicit finite-rank guards (`Module.rank K[X] (...) < Cardinal.aleph0`) are added so that
     integer ranks are well-defined and never truncate infinite ranks to $0$.
  4. The proof manipulates the bilateral series via simultaneous geometric-series sums
     $(1 - t^{l_0})^{-1}$ and $(1 - t^{-l_0})^{-1}$ (which have disjoint analytic convergence
     domains) and overlooks the potential rank jump at $k = 2 l_0$ (where $k - l_0 = l_0$ is
     excluded from the invertibility hypothesis). Our formalization captures rationality
     algebraically via `IsRationalBilateralHilbertSeries`—namely $(1 - t^{l_0}) H(t) = P(t)$ for
     an explicit Laurent polynomial $P \in \mathbb{Z}[t, t^{-1}]$ (`prop34NumeratorPoly`) that
     accounts for the $k = 2 l_0$ transition.
- **Adjusted formulation (`Interiors.lean`)**:
  - `adZeroModeShift`: the concrete $K[\partial]$-linear shift map $f \mapsto [d_{(0)} f]$ from
    $\mathrm{CDer}_{\sigma^k}^-(\mathcal{R})$ to $\mathrm{CDer}_{\sigma^{k+l_0}}^-(\mathcal{R})$.
  - `cderSigmaMinusSubmodule_rank_periodic`, `prop34NumeratorPoly`,
    `cderSigmaMinusSubmodule_hilbert_eq_coeff`, and `prop_3_4_rational_hilbert_series`:
    $l_0$-periodicity away from the $k = 2 l_0$ transition and algebraic rationality of the
    bilateral Hilbert series $H(\mathrm{CDer}_G^-(\mathcal{R}), t)$.

### 4. Proposition 4.4 (`main.tex`, lines 757–788)

- **Compiled statement**: If $a \in \mathcal{R}$ and $\sigma \in G$, then
  $\mathrm{Ker}(\phi_a^\sigma) = \{d \in \mathrm{CDer}_\sigma(\mathcal{R}) \mid d_\lambda(a) \in
  \mathrm{Z}(\mathcal{R})[\lambda]\}$, and $\mathrm{Ker}(\phi_a^\sigma)$ is a subalgebra of
  $\mathrm{Cend}(\mathcal{R})$.
- **Discrepancies**:
  1. In lines 776–787, showing $[f_\lambda g]_\mu(a) \in \mathrm{Z}(\mathcal{R})[\mu]$ does not
     keep $[f_\lambda g]$ inside $\mathrm{CDer}_\sigma(\mathcal{R})$, because
     $\mathrm{CDer}_\sigma(\mathcal{R})$ itself need not be closed under the bracket of
     $\mathrm{Cend}(\mathcal{R})$ even when $\sigma$ is an involution commuting with every element
     of $\mathrm{CDer}_\sigma(\mathcal{R})$ (Note 1). Consequently, $\mathrm{Ker}(\phi_a^\sigma)$
     is not closed under $[-_\lambda -]$ for general $\sigma$.
  2. Even when $\sigma = \mathrm{id}$ (so $\mathrm{CDer}_1(\mathcal{R}) = \mathrm{CDer}(\mathcal{R})$
     is bracket-closed), the derivation calculation in lines 778–785 assigns a well-defined
     parity $|a|$ and implicitly assumes $a \in \mathcal{R}_{|a|}$ is $\mathbb{Z}_2$-homogeneous.
     For a non-homogeneous element $a = a_{\bar{0}} + a_{\bar{1}}$ in a genuine Lie conformal
     superalgebra ($\mathcal{R}_{\bar{1}} \neq 0$) and inhomogeneous derivations $f = f_{\bar{0}} +
     f_{\bar{1}}$, $f_\lambda(a) \in Z(\mathcal{R})[\lambda]$ no longer implies
     $[f_\lambda g]_\mu(a) \in Z(\mathcal{R})[\mu]$.
- **Counterexamples**:
  - `prop_4_4_counterexample` (`Counterexamples.lean`, $\sigma \neq \mathrm{id}$): On
    $\mathcal{R} = \mathrm{Cur}(\mathfrak{d}_6)$ with the involutive automorphism `d6Sigma` and
    the central homogeneous element $a = z$ (`curBasis 0 5`), every element of
    $\mathrm{CDer}_\sigma(\mathrm{Cur}(\mathfrak{d}_6))$ commutes with $\sigma$, and the same
    zero-mode maps $A, B \in \mathrm{CDer}_\sigma(\mathrm{Cur}(\mathfrak{d}_6))$ satisfy
    $A, B \in \mathrm{Ker}(\phi_z^\sigma)$ (since $A(z) = B(z) = 0$), yet
    $[A_{(0)} B] \notin \mathrm{CDer}_\sigma(\mathrm{Cur}(\mathfrak{d}_6))$ and therefore
    $[A_{(0)} B] \notin \mathrm{Ker}(\phi_z^\sigma)$.
  - `prop_4_4_counterexample_one` (`SuperCounterexamples.lean`, $\sigma = \mathrm{id}$ with
    non-homogeneous $a$): On the centerless 3-dimensional Lie conformal superalgebra
    $\mathrm{Cur}(S_3)$ ($[e_0, e_1] = 2 e_1$, $[e_0, \psi] = \psi$, $[\psi, \psi] = e_1$,
    $|e_0| = |e_1| = \bar{0}$, $|\psi| = \bar{1}$), the non-homogeneous element
    $a = -2 e_0 + e_1 - 2\psi$ and $f = \mathrm{ad}(e_0) + \mathrm{ad}(\psi) \in
    \mathrm{CDer}(\mathrm{Cur}(S_3))$ satisfy $f_{(m)}(a) = 0$ for all $m$, hence
    $f \in \mathrm{Ker}(\phi_a^1)$, yet $[f_{(0)} f]_{(0)}(a) = 4 e_1 \notin
    Z(\mathrm{Cur}(S_3)) = \{0\}$, so $[f_{(0)} f] \notin \mathrm{Ker}(\phi_a^1)$.
- **Adjusted formulation (`CentroidApplications.lean`)**:
  - `prop_4_4_ker_phiMap`: proves $\mathrm{Ker}(\phi_a^\sigma) = \{d \in
    \mathrm{CDer}_\sigma(\mathcal{R}) \mid \forall m,\ d_{(m)}(a) \in \mathrm{Z}(\mathcal{R})\}$.
  - `prop_4_4_ker_closed_of_mem_grading`: proves that for homogeneous $a \in \mathcal{R}_k$ and
    $f, g \in \mathrm{Ker}(\phi_a^\sigma)$, every bracket mode satisfies
    $[f_{(r)} g]_{(m)}(a) \in \mathrm{Z}(\mathcal{R})$.
  - `prop_4_4_ker_subalgebra_of_one`: proves bracket closure of $\mathrm{Ker}(\phi_a^1)$ inside
    $\mathrm{CDer}_1(\mathcal{R}) = \mathrm{CDer}(\mathcal{R})$ when $\sigma = \mathrm{id}$ and
    $a \in \mathcal{R}_k$ is homogeneous.

### 5. Lemma 4.3 and Corollary 4.5 (`main.tex`, Section 4.1; Corollary 4.5 at lines 791–797)

- **Compiled statements**:
  - **Lemma 4.3**: For $a \in \mathcal{R}$ and $\sigma \in G$, the map
    $\phi_a^\sigma : \mathrm{CDer}_\sigma(\mathcal{R}) \to \mathrm{ad}(\mathcal{R})_\gamma$,
    $d \mapsto \mathrm{ad}(\sigma^{-1} d_\lambda(a))$, is a $\mathbb{C}[\partial]$-module
    homomorphism.
  - **Corollary 4.5**: Suppose $\mathcal{R}$ is a centerless Lie conformal superalgebra. If
    there exists $a_0 \in \mathcal{R}$ such that $d_\lambda(a_0) \neq 0$ for all (nonzero)
    $d \in \mathrm{CDer}_\sigma(\mathcal{R})$, then
    $\mathrm{rank}(\mathrm{CDer}_\sigma(\mathcal{R})) \leq \mathrm{rank}(\mathcal{R})$.
- **Note**: In Lemma 4.3, because $d_\lambda(a) \in \mathcal{R}[\lambda]$ is a formal polynomial
  in $\lambda$, the codomain $\mathrm{ad}(\mathcal{R})_\gamma$ is ill-typed; the well-typed
  codomain is the formal polynomial module
  $\mathrm{ad}(\mathcal{R})[\lambda] \cong \bigoplus_{n \ge 0} \mathrm{ad}(\mathcal{R})\lambda^n$
  endowed with the $K[\partial]$-module action $(\partial p)_m = -m\,p_{m-1}$ (matching
  $\partial = -\lambda$ in the proof of Lemma 4.3), formalized as `AdConfPoly ℛ`. In the proof
  of Corollary 4.5 (line 796), $\mathrm{ad} : \mathcal{R} \to \mathrm{ad}(\mathcal{R})$ is a
  $\mathbb{C}[\partial]$-module isomorphism and $\phi_{a_0}^\sigma$ is injective by
  Proposition 4.4, but its codomain is $\mathrm{ad}(\mathcal{R})[\lambda]$ rather than
  $\mathrm{ad}(\mathcal{R}) \cong \mathcal{R}$. Since $\mathrm{ad}(\mathcal{R})[\lambda]$ has
  infinite $\mathbb{C}[\partial]$-rank whenever $\mathcal{R} \neq 0$, injectivity of
  $\phi_{a_0}^\sigma$ only bounds $\mathrm{rank}(\mathrm{CDer}_\sigma(\mathcal{R}))$ by
  $\mathrm{rank}(\mathrm{ad}(\mathcal{R})[\lambda])$, not by $\mathrm{rank}(\mathcal{R})$.
- **Counterexample (`cor_4_5_counterexample` in `RankCounterexample.lean`)**: Let
  $\mathcal{R} = \mathrm{Cur}(\mathfrak{aff})$ over $\mathbb{Q}$ be the centerless 2-dimensional
  non-abelian current Lie conformal algebra ($[e_0, e_1] = e_1$), with $\sigma = \mathrm{id}$
  and $a_0 = e_0 + \partial e_1$. Every nonzero $d \in \mathrm{CDer}(\mathrm{Cur}(\mathfrak{aff}))$
  satisfies $d_\lambda(a_0) \neq 0$, yet $\mathrm{rank}_{\mathbb{Q}[\partial]}(\mathrm{Cur}(\mathfrak{aff}))
  = 2 < 3 \leq \mathrm{rank}_{\mathbb{Q}[\partial]}(\mathrm{CDer}(\mathrm{Cur}(\mathfrak{aff})))$,
  witnessed by three $\mathbb{Q}[\partial]$-linearly independent conformal derivations
  $d_1, d_2, d_3$.
- **Adjusted formulation (`CentroidApplications.lean`)**:
  - `AdConfPoly`, `phiMap`, and `lemma_4_3_phiMap_linear`: repairs the codomain of Lemma 4.3 to
    `AdConfPoly ℛ` ($\mathrm{ad}(\mathcal{R})[\lambda]$) and proves $K[\partial]$-linearity of
    $\phi_a^\sigma$.
  - `cor_4_5_phiMap_injective`: injectivity of
    $\phi_{a_0}^\sigma : \mathrm{CDer}_\sigma(\mathcal{R}) \to \mathrm{ad}(\mathcal{R})[\lambda]$.
  - `cor_4_5_rank_le_adConfPoly`: $\mathrm{rank}_{K[\partial]}(\mathrm{CDer}_\sigma(\mathcal{R}))
    \leq \mathrm{rank}_{K[\partial]}(\mathrm{ad}(\mathcal{R})[\lambda])$.
  - `cor_4_5_rank_le_of_linearMap`: proves $\mathrm{rank}_{K[\partial]}(M) \leq
    \mathrm{rank}_{K[\partial]}(\mathcal{R})$ for any $K[\partial]$-submodule
    $M \subseteq \mathrm{CDer}_\sigma(\mathcal{R})$ admitting an injective $K[\partial]$-linear
    map into $\mathrm{ad}(\mathcal{R})$.

### 6. Theorem 4.9(iv) (`main.tex`, line 883)

- **Compiled statement**: Item (iv) lists the subspace
  $\mathrm{CDer}_{(\delta, 1, -1)}(\mathcal{R}) = \mathrm{CDer}_{(0, 1, -1)}(\mathcal{R}) \cap
  \mathrm{CDer}_{(1, 0, 0)}(\mathcal{R})$ without requiring $\delta \neq 0$ (whereas item (v)
  explicitly writes $\delta \in \mathbb{C}$).
- **Note**: For $\delta \neq 0$, Proposition 4.7 and Proposition 4.6(4) give
  $\mathrm{CDer}_{(\delta, 1, -1)}(\mathcal{R}) = \mathrm{CDer}_{(0, 2, -2)}(\mathcal{R}) \cap
  \mathrm{CDer}_{(2\delta, 0, 0)}(\mathcal{R}) = \mathrm{CDer}_{(0, 1, -1)}(\mathcal{R}) \cap
  \mathrm{CDer}_{(1, 0, 0)}(\mathcal{R})$. When $\delta = 0$, however, $(2\delta, 0, 0) = (0, 0, 0)$
  cannot be rescaled to $(1, 0, 0)$, so $\mathrm{CDer}_{(0, 1, -1)}(\mathcal{R}) =
  \mathrm{QC}(\mathcal{R})$ need not be contained in $\mathrm{CDer}_{(1, 0, 0)}(\mathcal{R})$.
- **Counterexample (`theorem_4_9_iv_zero_counterexample` in `SuperCounterexamples.lean`)**: On
  $\mathcal{R} = \mathrm{Cur}(\mathfrak{h}_3)$ over $\mathbb{Q}$, the zero-mode identity map
  $\mathrm{id}$ lies in $\mathrm{CDer}_{(0, 1, -1)}(\mathrm{Cur}(\mathfrak{h}_3)) =
  \mathrm{QC}(\mathrm{Cur}(\mathfrak{h}_3))$, yet $\mathrm{id}_{(0)}([e_{(0)} f]) = c \neq 0$
  so $\mathrm{id} \notin \mathrm{CDer}_{(1, 0, 0)}(\mathrm{Cur}(\mathfrak{h}_3))$.
- **Adjusted formulation (`AlphaBetaGamma.lean`)**:
  - `prop_4_9_delta_one_neg_one`: proves $\mathrm{CDer}_{(\delta, 1, -1)}(\mathcal{R}) =
    \mathrm{CDer}_{(0, 1, -1)}(\mathcal{R}) \cap \mathrm{CDer}_{(1, 0, 0)}(\mathcal{R})$ under
    the sharp hypothesis $\delta \neq 0$.
  - `theorem_4_9_six_cases`: routes $\delta = 0$ to case (iii) $\mathrm{CDer}_{(0, 1, -1)}(\mathcal{R})$
    and $\delta \neq 0$ to case (iv) $\mathrm{CDer}_{(1, 1, -1)}(\mathcal{R})$.

### 7. Lemma 4.10 (`main.tex`, lines 891–905)

- **Compiled statement**: For all $\alpha, \beta, \gamma \in \mathbb{C}$,
  $\mathrm{CDer}_{(\alpha,\beta,\gamma)}(\mathcal{R}) =
  \mathrm{CDer}_{(\frac{\alpha}{\beta+\lambda}, 1, 0)}(\mathcal{R})$.
- **Discrepancies**:
  1. Aside from the typographic slip $\beta + \lambda$ for $\beta + \gamma$ in the subscript (cf.
     $\frac{2\alpha}{\beta+\gamma}$ on line 901), the reduction divides by $\beta + \gamma$ and
     rescales $\beta - \gamma$ to $1$ using Proposition 4.6(4), which
     requires both $\beta + \gamma \neq 0$ and $\beta - \gamma \neq 0$.
  2. When $\beta + \gamma = 0$, the coefficient $\frac{\alpha}{\beta + \gamma}$ is undefined in
     the base field, and no parameter $\delta$ can recover $\mathrm{CDer}_{(\alpha,\beta,\gamma)}(\mathcal{R})
     = \mathrm{CDer}_{(\delta, 1, 0)}(\mathcal{R})$ in general; when $\beta = \gamma$ (with
     $\beta + \gamma \neq 0$), the equality with $\mathrm{CDer}_{(\frac{\alpha}{\beta+\gamma}, 1, 0)}(\mathcal{R})$
     also fails.
- **Counterexamples (`Counterexamples.lean`)**: On the 3-dimensional Heisenberg current Lie
  conformal algebra $\mathcal{R} = \mathrm{Cur}(\mathfrak{h}_3)$ ($[e, f] = c$) over
  $\mathbb{Q}$:
  - `lemma_4_10_counterexample_zero_sum`: at $(\alpha,\beta,\gamma) = (1, 0, 0)$
    ($\beta + \gamma = 0$), $\mathrm{CDer}_{(1,0,0)}(\mathrm{Cur}(\mathfrak{h}_3)) \neq
    \mathrm{CDer}_{(\delta,1,0)}(\mathrm{Cur}(\mathfrak{h}_3))$ for every $\delta \in \mathbb{Q}$.
  - `lemma_4_10_counterexample_unit_beta_gamma`: at $(\alpha,\beta,\gamma) = (1, 1, 1)$
    ($\beta = \gamma$), $\mathrm{CDer}_{(1,1,1)}(\mathrm{Cur}(\mathfrak{h}_3)) \neq
    \mathrm{CDer}_{(1/(1+1), 1, 0)}(\mathrm{Cur}(\mathfrak{h}_3))$.
- **Adjusted formulation (`AlphaBetaGamma.lean`)**:
  - `lemma_4_10_reduction`: proves
    $\mathrm{CDer}_{(\alpha,\beta,\gamma)}(\mathcal{R}) =
    \mathrm{CDer}_{(\alpha/(\beta+\gamma), 1, 0)}(\mathcal{R})$ under the exact hypotheses
    $\beta + \gamma \neq 0$ and $\beta \neq \gamma$.

### 8. Proposition 4.11 (`main.tex`, lines 907–920)

- **Compiled statement**: Suppose $(\sigma - \alpha\,\mathrm{id}_{\mathcal{R}})(\mathcal{R})
  \subseteq \mathrm{Z}(\mathcal{R})$. If $\alpha \neq 1$, then
  $\mathrm{CDer}_\sigma(\mathcal{R}) = \mathrm{CDer}_{(\frac{1}{\alpha+1}, 1, 0)}(\mathcal{R})$;
  if $\alpha = 1$, then $\mathrm{CDer}_\sigma(\mathcal{R}) = \mathrm{CDer}_{(1,1,1)}(\mathcal{R})
  = \mathrm{CDer}(\mathcal{R})$.
- **Note**: The case $\alpha \neq 1$ applies Lemma 4.10 to $(1, \alpha, 1)$ without
  excluding $\alpha = -1$, where $\beta + \gamma = \alpha + 1 = 0$ and the expression
  $1/(\alpha + 1)$ is undefined; when $\alpha = -1$, Proposition 4.7 instead gives
  $\mathrm{CDer}_{(1,-1,1)}(\mathcal{R}) = \mathrm{CDer}_{(0,1,-1)}(\mathcal{R}) \cap
  \mathrm{CDer}_{(1,0,0)}(\mathcal{R})$.
- **Counterexample (`prop_4_11_counterexample` in `Counterexamples.lean`)**: On
  $\mathcal{R} = \mathrm{Cur}(\mathfrak{h}_3)$ with $\sigma(e) = -e$, $\sigma(f) = -f$,
  $\sigma(c) = c$, and $\alpha = -1 \neq 1$, we have
  $(\sigma - (-1)\,\mathrm{id})(\mathrm{Cur}(\mathfrak{h}_3)) \subseteq
  \mathrm{Z}(\mathrm{Cur}(\mathfrak{h}_3))$, yet
  $\mathrm{CDer}_\sigma(\mathrm{Cur}(\mathfrak{h}_3)) \neq
  \mathrm{CDer}_{(\delta, 1, 0)}(\mathrm{Cur}(\mathfrak{h}_3))$ for every $\delta \in \mathbb{Q}$.
- **Adjusted formulation (`AlphaBetaGamma.lean`)**:
  - `prop_4_11_ne_one_ne_neg_one`: under $\alpha \neq 1$ and $\alpha \neq -1$,
    $\mathrm{CDer}_\sigma(\mathcal{R}) = \mathrm{CDer}_{(1/(\alpha+1), 1, 0)}(\mathcal{R})$.
  - `prop_4_11_eq_neg_one`: for $\alpha = -1$, $\mathrm{CDer}_\sigma(\mathcal{R}) =
    \mathrm{CDer}_{(0,1,-1)}(\mathcal{R}) \cap \mathrm{CDer}_{(1,0,0)}(\mathcal{R})$.
  - `prop_4_11_eq_one`: for $\alpha = 1$, $\mathrm{CDer}_\sigma(\mathcal{R}) =
    \mathrm{CDer}(\mathcal{R})$.

### 9. Proposition 4.12 (`main.tex`, Section 4.2)

- **Compiled statement**: If $\delta \neq 0$, then
  $\mathrm{CDer}_{(\delta, 1, -1)}(\mathcal{R}) =
  \mathrm{CDer}_{\mathrm{id}_{\mathcal{R}}, -\mathrm{id}_{\mathcal{R}}}(\mathcal{R})$ and
  $\mathrm{CDer}_{(\delta, 1, 1)}(\mathcal{R}) =
  \mathrm{CDer}_{\frac{1}{\delta}\mathrm{id}_{\mathcal{R}}, \frac{1}{\delta}\mathrm{id}_{\mathcal{R}}}(\mathcal{R})$.
- **Note**: Section 1 defines $\mathrm{CDer}_{\sigma,\tau}(\mathcal{R})$ for conformal
  automorphisms $\sigma, \tau \in \mathrm{Aut}(\mathcal{R})$. However, on any non-abelian Lie
  conformal superalgebra $\mathcal{R}$, a scalar multiple $c\,\mathrm{id}_{\mathcal{R}}$ with
  $c \neq 1$ (in particular $-\mathrm{id}_{\mathcal{R}}$ and
  $\delta^{-1}\mathrm{id}_{\mathcal{R}}$ for $\delta \neq 1$) is a $K[\partial]$-linear
  endomorphism rather than a conformal automorphism. (The proof also contains a minor typographic
  slip writing $\mathrm{CDer}_{(\delta, 1, 1)}(\mathcal{R})$ in its first display where
  $\mathrm{CDer}_{(\delta, 1, -1)}(\mathcal{R})$ is intended.)
- **Witness (`prop_4_12_not_conformalAut` in `SuperCounterexamples.lean`)**: On
  $\mathcal{R} = \mathrm{Cur}(\mathfrak{h}_3)$ over $\mathbb{Q}$, neither
  $-\mathrm{id}_{\mathcal{R}}$ nor $\delta^{-1}\mathrm{id}_{\mathcal{R}}$ ($\delta \neq 1$)
  is a conformal automorphism (`ConformalAut`).
- **Adjusted formulation (`Defs.lean`, `AlphaBetaGamma.lean`)**:
  - `cderLinearSigmaTauSubmodule`: generalizes $\mathrm{CDer}_{\sigma,\tau}(\mathcal{R})$ from
    `ConformalAut` to arbitrary $K[\partial]$-linear endomorphisms.
  - `prop_4_12_part1` and `prop_4_12_part2`: prove both equalities in full generality using
    `cderLinearSigmaTauSubmodule`.

## Source & Attribution

- **Title**: *Conformal $(\sigma,\tau)$-Derivations on Lie conformal superalgebras*
- **Author(s)**: Tianqi Feng, Jun Zhao, Liangyun Chen
- **Copyright**: Copyright © 2021 Tianqi Feng, Jun Zhao, Liangyun Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09292 (`arXiv:2105.09292v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this documentation are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Base field generality**: All abstract results hold for any Lie conformal superalgebra
  `ℛ : ZMod 2 → Submodule K R` over an arbitrary `[Field K]` with `[CharZero K]` (specializing
  immediately to $\mathbb{C}$ and $\mathbb{Q}$).
- **Hilbert series & finite-rank guards (`Example 3.2`, `Proposition 3.4`)**: Bilateral Hilbert
  series $H(\mathrm{CDer}_{\langle\sigma\rangle}^*(\mathcal{R}), t) =
  \sum_{k \in \mathbb{Z}} \mathrm{rank}(\mathrm{CDer}_{\sigma^k}^*(\mathcal{R})) t^k$ are
  formalized via explicit finite-rank hypotheses (`Module.rank K[X] (...) < Cardinal.aleph0`)
  so integer conversions never truncate infinite ranks to `0`, and via
  `IsRationalBilateralHilbertSeries` ($(1 - t^{l_0}) \sum c_k t^k = P(t)$ for
  $P \in \mathbb{Z}[t, t^{-1}]$). Proposition 3.4 (`prop_3_4_rational_hilbert_series`) uses
  the concrete $K[\partial]$-linear shift map `adZeroModeShift ℛ σ l₀ d k` ($f \mapsto
  [d_{(0)} f]$).
- **Linear $(\sigma,\tau)$-derivations in Proposition 4.12**: Because scalar multiples such as
  $-\mathrm{id}_{\mathcal{R}}$ and $\delta^{-1}\mathrm{id}_{\mathcal{R}}$ are $K[\partial]$-linear
  endomorphisms rather than Lie conformal superalgebra automorphisms when $\delta \neq 1$ (proved
  explicitly on $\mathrm{Cur}(\mathfrak{h}_3)$ by `prop_4_12_not_conformalAut` in
  [SuperCounterexamples.lean](Papers/arxiv_2105_09292/SuperCounterexamples.lean)), Proposition 4.12 is stated using
  `cderLinearSigmaTauSubmodule`, which generalizes `cderSigmaTauSubmodule` from conformal
  automorphisms to arbitrary $K[\partial]$-linear maps.
- **Formalization notes**: Seven compiled claims in `arXiv:2105.09292v1` (Corollary 2.5,
  Example 3.2, Proposition 4.4, Corollary 4.5, Theorem 4.9(iv), Lemma 4.10, and
  Proposition 4.11) require sharper hypotheses or are invalid as stated, and three additional
  substantive formalization adjustments (Proposition 3.4, Lemma 4.3, and Proposition 4.12) are
  documented alongside compiling counterexamples on explicit current Lie conformal superalgebras
  ($\mathrm{Cur}(\mathfrak{d}_6)$, $\mathrm{Cur}(\mathfrak{aff})$, $\mathrm{Cur}(\mathfrak{h}_3)$,
  $\mathrm{Cur}(S_3)$) and the sharp amended theorems in
  [Formalization Notes](#formalization-notes).

## Module Map

- [Umbrella.lean](Papers/arxiv_2105_09292/Umbrella.lean): Umbrella module importing all paper modules.
- [Defs.lean](Papers/arxiv_2105_09292/Defs.lean): Homogeneous and total conformal $(\sigma,\tau)$-derivations (for both
  conformal automorphisms and general $K[\partial]$-linear maps), conformal $\sigma$-derivations,
  conformal $G$-derivations, Section 3 interiors ($\mathrm{CDer}_\sigma^+$, $\mathrm{CDer}_\sigma^-$,
  $\mathrm{CDer}_G^+$, $\mathrm{CDer}_G^-$, $\mathrm{CDer}_G^\star$), Hilbert series rationality,
  conformal $(\alpha,\beta,\gamma)$-derivations, and total generalized derivation sets (`GDer`,
  `QDer`, `C`, `QC`, `ZDer`).
- [FundamentalProperties.lean](Papers/arxiv_2105_09292/FundamentalProperties.lean): Section 2 results — Proposition 2.1
  ($\mathrm{CDer}_{\sigma,\tau} \simeq \mathrm{CDer}_{\tau^{-1}\sigma}$ and rank equality),
  Proposition 2.3 (invariance modulo the center), Proposition 2.4 (bracket closure for commuting
  automorphisms), sharp Corollary 2.5 (bracket into $\mathrm{CDer}$ and closure when
  $\mathrm{CDer} \subseteq \mathrm{CDer}_\sigma$), Proposition 2.6 ($\mathrm{Aut}$ actions),
  Proposition 2.7 (intersection triviality), and Proposition 2.8 (commutator vanishing on
  $[\mathcal{R}_\lambda \mathcal{R}]$).
- [BracketStructure.lean](Papers/arxiv_2105_09292/BracketStructure.lean): Proposition 2.2 — Lie conformal superalgebra
  axioms for the transferred bracket $[-_\lambda -]^\sigma$ on $\mathrm{CDer}_{\sigma,\sigma}$
  and the Lie conformal superalgebra isomorphism $\mathrm{CDer}_{\sigma,\sigma} \cong
  \mathrm{CDer}$.
- [Interiors.lean](Papers/arxiv_2105_09292/Interiors.lean): Section 3 — inclusion chains, Example 3.1 (trivial group),
  Example 3.2 (cyclic group decomposition, periodicity, and finite-order Hilbert series for
  $* \in \{+, -, \star\}$), Proposition 3.3 (closure of $\mathrm{CDer}_G^-$ for abelian $G$),
  and Proposition 3.4 (rationality of the bilateral Hilbert series via `adZeroModeShift`).
- [CentroidApplications.lean](Papers/arxiv_2105_09292/CentroidApplications.lean): Section 4.1 — Proposition 4.1
  ($\mathrm{C}(\mathcal{R}) \cap \mathrm{CDer}_\sigma(\mathcal{R})$), Lemma 4.2 (bracket with
  $\mathrm{ad}(a)$), Lemma 4.3 ($K[\partial]$-linearity of $\phi_a^\sigma$), sharp Proposition 4.4
  (kernel characterization, homogeneous-input bracket center-vanishing, and subalgebra closure at
  $\sigma = 1$), and sharp Corollary 4.5 (injectivity of $\phi_{a_0}^\sigma$, rank bound by
  `AdConfPoly ℛ`, and rank bound into $\mathcal{R}$ under a $K[\partial]$-linear embedding into
  `ad(R)`).
- [AlphaBetaGamma.lean](Papers/arxiv_2105_09292/AlphaBetaGamma.lean): Section 4.2 — Propositions 4.6 and 4.7, Theorems 4.8
  and 4.9 (four-family and six-subspace classifications), sharp Lemma 4.10, sharp
  Proposition 4.11, and Proposition 4.12.
- [CurrentAlgebras.lean](Papers/arxiv_2105_09292/CurrentAlgebras.lean): Explicit non-abelian current Lie conformal
  algebras $\mathrm{Cur}(\mathfrak{aff})$, $\mathrm{Cur}(\mathfrak{h}_3)$, and
  $\mathrm{Cur}(\mathfrak{d}_6)$ over $\mathbb{Q}$, diagonal conformal automorphisms, and
  zero-mode conformal endomorphisms.
- [Counterexamples.lean](Papers/arxiv_2105_09292/Counterexamples.lean): Joint non-vacuity witnesses for Sections 2, 3,
  4.1, and 4.2 (including Proposition 4.12) together with compiling counterexamples for
  Corollary 2.5, Proposition 4.4 ($\sigma \neq 1$), Lemma 4.10, and Proposition 4.11.
- [RankCounterexample.lean](Papers/arxiv_2105_09292/RankCounterexample.lean): Exact rank computation
  $\mathrm{rank}_{\mathbb{Q}[\partial]}(\mathrm{CDer}(\mathrm{Cur}(\mathfrak{aff}))) = 3$ and
  compiling counterexamples to Example 3.2 and Corollary 4.5 on centerless, rank-2
  $\mathrm{Cur}(\mathfrak{aff})$.
- [SuperCounterexamples.lean](Papers/arxiv_2105_09292/SuperCounterexamples.lean): General $\mathbb{Z}/2\mathbb{Z}$-graded
  current Lie conformal superalgebras, centerless superalgebra $\mathrm{Cur}(S_3)$ with
  $\mathcal{R}_{\bar{1}} \neq 0$, odd-parity non-vacuity witnesses, $\sigma = 1$ non-homogeneous
  counterexample to Proposition 4.4, $\delta = 0$ counterexample to Theorem 4.9(iv), and
  non-automorphism disproofs for Proposition 4.12.
- [Formalization Notes](#formalization-notes): Detailed formalization notes for `arXiv:2105.09292v1`.
