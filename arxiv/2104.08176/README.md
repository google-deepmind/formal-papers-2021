# Formalization of *Istances and Brøndsted's variational principle* (`arXiv:2104.08176`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Lech Pasicki's paper *Istances and Brøndsted's variational principle*.

## Source & Attribution

- **Title**: *Istances and Brøndsted's variational principle*
- **Author(s)**: Lech Pasicki
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.08176 (`arXiv:2104.08176v1`); arXiv math.FA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

The paper develops a variational theory for uniform spaces $(X, \mathcal{U})$ equipped with a $\mathcal{U}$-istance $q \colon X \times X \to [0, \infty)$—a nonnegative mapping satisfying the triangle inequality $q(z, x) \leq q(z, y) + q(y, x)$, lower semicontinuity in its first argument, and the property that every $q$-Cauchy sequence is $\mathcal{U}$-Cauchy. Given a lower semicontinuous, bounded-below function $\psi \colon X \to \mathbb{R}$ with complete sublevel sets $\psi_\alpha = \{z \in X : \psi(z) \leq \alpha\}$, Pasicki studies the induced transitive relation
$$y \preccurlyeq x \iff \psi(y) + q(y, x) - \psi(x) \leq 0$$
and establishes minimal-element theorems for maximal chains, generalized Brøndsted variational principles, multivalued Caristi–Takahashi fixed-point theorems, and a generalized Ekeland variational principle.

All definitions, propositions, lemmas, and theorems in `main.tex` are formalized under `namespace Papers.arxiv_2104_08176` using Mathlib's `UniformSpace`, `CompleteSpace`, `IsComplete`, `LowerSemicontinuous`, `IsMaxChain`, and `sInf`:

- **Theorem 6(ii) discrepancy and sharp repair**: In Theorem 6(ii) (``, `main.tex:222-235`), the bound $\psi(x) + q(x, x_0) - \psi(x_0) \leq 0$ holds if and only if $x_0$ has a predecessor in $X$ ($\exists y \in X,\, y \preccurlyeq x_0$, proved in `brondsted_variational_principle_ii_le_zero_iff`). We formalize counterexamples on $\mathbb{R}$ for both a singleton maximal chain (`brondsted_variational_principle_ii_counterexample`) and a non-singleton maximal chain (`brondsted_variational_principle_ii_nontrivial_counterexample`), prove the sharp unconditional bound $\leq q(x_0, x_0)$ (`brondsted_variational_principle`), prove the exact necessary-and-sufficient $\leq 0$ repair under `∃ y : X, istanceRel q ψ y x₀` (`brondsted_variational_principle_of_exists_pred`), and include the self-precedence corollary (`brondsted_variational_principle_of_self_rel`). See [Formalization Notes](#formalization-notes).
- **Strengthened hypotheses**: In Lemma 4 (`exists_isSmallestIn_of_isMaxChain`, `existsUnique_isSmallestIn_of_isMaxChain`), the conclusion holds without the preprint's extra assumption that $q(x, y) = 0$ or $q(y, x) = 0$ for distinct $x, y \in C$, so the redundant assumption is omitted. In Theorems 8 and 9 (`multivalued_caristi_takahashi`, `multivalued_fixed_point`), nonemptiness of $X$ is guaranteed by `x₀ : X` (Theorem 8) and `(hX : X.Nonempty)` (Theorem 9), while nonemptiness of $F(x)$ is implied by (8) in Theorem 8 and unused in Theorem 9.
- **Intended-domain witness**: `noncomplete_asymmetric_istance_witness` verifies joint satisfiability of all hypotheses across Theorems 5–10 on the incomplete uniform space $X = (0, \infty) \subset \mathbb{R}$ with the asymmetric $\mathcal{U}$-istance $q(y, x) = |y - x| + \max(0, y - x)$, potential $\psi(x) = 4|x - 1| + x^{-1}$, and multivalued map $F(x) = \{1\}$.

## Module & Declaration Map

| Source Reference (`main.tex`) | Lean Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (``) | `Defs.lean` | `IsQCauchySeq`, `IsQCauchySeq.of_const_mul` |
| Definition 2 (``, ``) | `Defs.lean` | `IsIstance`, `IsIstance.const_mul`, `IsIstance.restrict` |
| Proposition 3 (``, ``) | `Defs.lean` | `IsIstance.eq_of_eq_zero` |
| Order & sets (``, ``, ``) | `Defs.lean` | `istanceRel`, `IsSmallestIn`, `minSet`, `sublevelSet`, `exists_isMaxChain_mem` |
| Lemma 4 (``) | `VariationalPrinciples.lean` | `exists_isSmallestIn_of_isMaxChain`, `existsUnique_isSmallestIn_of_isMaxChain` |
| Theorem 5 (``, ``) | `VariationalPrinciples.lean` | `variational_principle_minSet` |
| Theorem 6 (``) | `VariationalPrinciples.lean` | `brondsted_variational_principle`, `brondsted_variational_principle_of_exists_pred`, `brondsted_variational_principle_of_self_rel`, `brondsted_variational_principle_ii_le_zero_iff` |
| Theorem 7 (``) | `VariationalPrinciples.lean` | `brondsted_variational_principle_entourage` |
| Theorem 8 (``, ``) | `FixedPointAndEkeland.lean` | `multivalued_caristi_takahashi` |
| Theorem 9 (``, ``) | `FixedPointAndEkeland.lean` | `multivalued_fixed_point` |
| Theorem 10 (``) | `FixedPointAndEkeland.lean` | `ekeland_variational_principle` |
| Theorem 6(ii) counterexamples | `FixedPointAndEkeland.lean` | `brondsted_variational_principle_ii_counterexample`, `brondsted_variational_principle_ii_nontrivial_counterexample` |
| Non-complete asymmetric witness | `FixedPointAndEkeland.lean` | `noncomplete_asymmetric_istance_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2104_08176'
```

## Formalization Notes

This note records mathematical discrepancies between the compiled LaTeX source
(`main.tex`, `arXiv:2104.08176`) and the Lean 4 formalization.

### 1. Theorem 6(ii) (``, `main.tex:222-235`): Upper Bound Requires a Predecessor for $x_0$

### Source Statement Discrepancy

In Theorem 6 of `arXiv:2104.08176` (``, `main.tex:222-235`), $(X, \mathcal{U})$ is a uniform space, $q \colon X \times X \to [0, \infty)$ is a $\mathcal{U}$-istance satisfying either $q(x, y) = 0 \implies x = y$ or Hausdorffness of $(X, \mathcal{U})$, and $\psi \colon X \to \mathbb{R}$ is lower semicontinuous, bounded below, with complete sublevel sets $\{z \in X : \psi(z) \leq \alpha\}$. For any maximal chain $A \subset X$ containing $x_0$, part (ii) claims:
$$\psi(x) + q(x, x_0) - \psi(x_0) = \inf\{\psi(z) + q(z, x_0) - \psi(x_0) : z \in A\} \leq 0$$
without assuming that $x_0$ has a predecessor in $X$ (i.e., $\exists y \in X,\, y \preccurlyeq x_0$).

Note that $\mathcal{U}$-istances are not assumed to vanish on the diagonal in Definition 2 (``), and the paper itself accounts for $q(x_0, x_0) \neq 0$ in Theorem 6(iv) ("$q(x, x) = 0$, if $x \preccurlyeq x$"), Theorem 7 ($\leq q(x_0, x_0)$), the comparison paragraph on `main.tex:261-262` (*"If $x_0$ has no predecessor in $X$, then Theorem 7 is trivial ($x = x_0$). Assume that $x_0$ has a predecessor."*), and Theorem 10(ii) ("each $x_0 \in X$ with $q(x_0, x_0) = 0$"). Whenever $x_0$ has no predecessor in $X$ (neither a distinct $y \in X \setminus \{x_0\}$ with $y \preccurlyeq x_0$, nor $x_0 \preccurlyeq x_0$), any maximal chain $A$ containing $x_0$ has $x = x_0$ as its unique smallest element, yielding
$$\psi(x) + q(x, x_0) - \psi(x_0) = q(x_0, x_0) > 0.$$

### Counterexamples on $\mathbb{R}$

Take $X = \mathbb{R}$ with its standard complete Hausdorff uniform structure and $q(y, x) = |y - x| + 1$:

- $q(y, x) \geq 1 \geq 0$, $q$ satisfies the triangle inequality, $z \mapsto |z - x| + 1$ is continuous, and $(X, q)$ has no Cauchy sequences (for $\varepsilon = 1/2$, $|x_n - x_m| + 1 < 1/2$ is impossible), so $q$ is a $\mathcal{U}$-istance satisfying both $q(x, y) = 0 \implies x = y$ and Hausdorffness of $\mathbb{R}$.
- **Singleton maximal chain (`brondsted_variational_principle_ii_counterexample`)**: With $\psi \equiv 0$, $x_0 = 0$, and $A = \{0\}$, no two distinct points are $\preccurlyeq$-comparable, so $A = \{0\}$ is a maximal chain containing $0$ with unique smallest element $x = 0$, yet $\psi(0) + q(0, 0) - \psi(0) = 1 > 0$.
- **Non-singleton maximal chain (`brondsted_variational_principle_ii_nontrivial_counterexample`)**: With continuous $\psi(z) = 2|z|$ and $x_0 = 0$, we have $0 \preccurlyeq 2$ (since $0 + (2 + 1) - 4 = -1 \leq 0$), so by Zorn's lemma there is a non-singleton maximal chain $A \supseteq \{0, 2\}$. Because $\psi(y) + q(y, 0) - \psi(0) = 3|y| + 1 \geq 1 > 0$ for all $y \in \mathbb{R}$, $0$ has no predecessor in $\mathbb{R}$, so $x = 0$ is still the unique smallest element of $A$, yet $\psi(0) + q(0, 0) - \psi(0) = 1 > 0$.

Both counterexamples are formalized and machine-checked under standard Lean axioms in `Papers/arxiv_2104_08176/FixedPointAndEkeland.lean`.

### Formalization Resolution

Both the sharp unconditional form and the exact necessary-and-sufficient repaired form are formalized in `Papers/arxiv_2104_08176/VariationalPrinciples.lean`:

1. `Papers.arxiv_2104_08176.brondsted_variational_principle` proves the sharp unconditional bound
   $$\psi(x) + q(x, x_0) - \psi(x_0) \leq q(x_0, x_0)$$
   (matching the bound in Theorem 7 of the preprint).
2. `Papers.arxiv_2104_08176.brondsted_variational_principle_of_exists_pred` proves the stated upper bound $\leq 0$ under the sharp hypothesis `∃ y : X, istanceRel q ψ y x₀` ("$x_0$ has a predecessor in $X$"), and `Papers.arxiv_2104_08176.brondsted_variational_principle_ii_le_zero_iff` proves that this condition is both necessary and sufficient.
3. `Papers.arxiv_2104_08176.brondsted_variational_principle_of_self_rel` records the special case under self-precedence `istanceRel q ψ x₀ x₀` (equivalently, $q(x_0, x_0) = 0$).

(In Theorems 5, 8, and 10(ii), the predecessor hypothesis holds automatically from the theorem's own hypotheses: in Theorem 5 from condition (7) on $x_0 \in X \setminus B$, in Theorem 8 from condition (8) applied to $x_0$, and in Theorem 10(ii) from the explicit assumption $q(x_0, x_0) = 0$.)
