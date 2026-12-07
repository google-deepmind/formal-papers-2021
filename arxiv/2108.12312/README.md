# Algebraic Properties of the Group Inverse (`arXiv:2108.12312v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of Nikola Sarajlija, *Algebraic properties of the group inverse* (`arXiv:2108.12312v2`, `main.tex`, before `\end{document}`). All counterexamples are verified in Lean 4 on genuine unital rings (`Matrix (Fin 2) (Fin 2) ℚ`, arbitrary rings with `p ≠ 1`, and `ZMod 2`) satisfying every standing assumption of the paper.

### 1. Section 3, Theorem 3.5 (`main.tex:399–404`): Off-diagonal commutation collapse and `(1 - p)`-corner block misprints

- **Compiled statement discrepancy**: Theorem 3.5 assumes that $p$ commutes with $q_1, q_2$ in items (i–ii) and with $q_3, q_4$ in items (iii–iv), and states:
  - (ii) $\overline{p} q$ is group invertible iff $p q_4$ is group invertible and $(p q_4)^\pi p q_3 = 0$;
  - (iv) $\overline{p}\hspace{1mm}\overline{q}$ is group invertible iff $p - p q_4$ is group invertible and $(p - p q_4)^\pi p q_3 = 0$.
- **Mathematical analysis**:
  1. For Peirce blocks $q_2 = p q (1 - p)$ and $q_3 = (1 - p) q p$ of an idempotent $p$, commuting with $p$ forces $q_2 = 0$ and $q_3 = 0$ (`commute_peirceBlock12_eq_zero`, `commute_peirceBlock21_eq_zero`). When $q_3 = 0$, the product $\overline{p}\hspace{1mm}\overline{q} = \overline{p} - q_4$ is idempotent (`theorem2_2_iv_collapse`), trivializing the characterization, whereas items (i) and (iii) actually hold unconditionally without any commutation hypothesis or idempotency of $q$ (`theorem2_2_i`, `theorem2_2_iii`).
  2. In items (ii) and (iv), the source replaces the $(1 - p)$-corner blocks by $p$-multiplied blocks $p q_4$, $p - p q_4$, and $p q_3$. Since $p q_4 = 0$ and $p q_3 = 0$ identically, the literal right-hand sides reduce to trivial statements (`0` is group invertible; $p$ is group invertible) regardless of whether $\overline{p} q$ or $\overline{p}\hspace{1mm}\overline{q}$ is group invertible.
- **Lean counterexamples and repairs** (`GroupInvertibility.lean`):
  - `counterexample_theorem2_2_ii` exhibits idempotents $p = \mathrm{diag}(1, 0)$ and $q = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ in $M_2(\mathbb{Q})$ satisfying $p q_1 = q_1 p$ and $p q_2 = q_2 p$ ($q_2 = 0$), where the literal right-hand side holds trivially while $(1 - p) q = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ is nonzero and square-zero, hence not group invertible.
  - `counterexample_theorem2_2_iv` exhibits idempotents $p = \mathrm{diag}(1, 0)$ and $q = \begin{pmatrix} 0 & 0 \\ 1 & 1 \end{pmatrix}$ in $M_2(\mathbb{Q})$ satisfying $p q_4 = q_4 p$ (after dropping the collapsing $p q_3 = q_3 p$), where the literal right-hand side holds while $(1 - p)(1 - q) = \begin{pmatrix} 0 & 0 \\ -1 & 0 \end{pmatrix}$ is nonzero and square-zero.
  - `theorem2_2_ii_repaired` and `theorem2_2_iv_repaired` establish the exact characterizations using $q_4$, $(1 - p) - q_4$, and $q_3$ with no extra commutation assumptions.

### 2. Section 3, Theorem 3.6 (`main.tex:474–480`): Collapsed hypothesis, corner misprint, and reversed spectral-idempotent factor

- **Compiled statement discrepancy**: Theorem 3.6 (`main.tex:474`) assumes "$p$ commutes with $p_i$, $i = 1, 2, 3$" (meaning $q_1, q_2, q_3$) and characterizes group invertibility of $p q - q p$ via:
  1. $p q_i (1 - q_i) p$ ($i = 1, 4$) group invertible,
  2. $[p q_1 (1 - q_1) p]^\pi p q_2 = 0$, and
  3. $p q_3 [p q_4 (1 - q_4) p]^\pi = 0$.
- **Mathematical analysis**:
  1. Assuming $p$ commutes with $q_2$ and $q_3$ forces $q_2 = q_3 = 0$, collapsing $p q - q p = q_2 - q_3 = 0$ (`theoremL488_collapse`).
  2. In the $(2, 2)$ corner, $p q_4 (1 - q_4) p = 0$ and $p q_3 = 0$ identically; the true $(2, 2)$ block of $(p q - q p)^2$ is $q_3 q_2 = (1 - p) q_4 (1 - q_4) (1 - p)$ (note the proof at `main.tex:478` also misprints $q_2 p, -q_3 p$ instead of $q_2, -q_3$).
  3. Even after replacing $p q_4 (1 - q_4) p$ by $(1 - p) q_4 (1 - q_4)(1 - p)$ and $p q_3$ by $q_3$, the final condition puts $q_3$ on the **left** of $[(1 - p) q_4 (1 - q_4)(1 - p)]^\pi$ instead of the **right**. Because $q_3 \in (1 - p) R p$ satisfies $q_3 (1 - p) = 0$, $q_3 \cdot b^\pi = q_3 (1 - b b^\#) = q_3$ whenever $b \in (1 - p) R (1 - p)$, forcing $q_3 = 0$.
- **Lean counterexamples and repair** (`GroupInvertibility.lean`):
  - `counterexample_theoremL488` provides a counterexample to the literal equivalence (with $p q_1 = q_1 p$ preserved and the collapsing $q_2, q_3$ commutation dropped) on $M_2(\mathbb{Q})$ with $p = \mathrm{diag}(1, 0)$ and $q = \begin{pmatrix} 0 & 0 \\ 1 & 1 \end{pmatrix}$.
  - `counterexample_theoremL488_swap_order` takes $p = \mathrm{diag}(1, 0)$ and $q = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ in $M_2(\mathbb{Q})$ so that $p q - q p = \begin{pmatrix} 0 & 1/2 \\ -1/2 & 0 \end{pmatrix}$ is invertible, giving a counterexample to the left-multiplied condition $q_3 [(1 - p) q_4 (1 - q_4)(1 - p)]^\pi = 0$.
  - `theoremL488_repaired` proves the exact equivalence with $(1 - p) q_4 (1 - q_4)(1 - p)$ and $[(1 - p) q_4 (1 - q_4)(1 - p)]^\pi q_3 = 0$.

### 3. Section 4 (`main.tex:506, 533, 540, 547, 623, 743`): Typographical misprint `q₃ p = p` for `q₃ p = q₃`

- **Compiled statement discrepancy**: The statements of Theorem 4.2 (`main.tex:506`), Corollary 4.3 (`main.tex:533`), Corollary 4.4 (`main.tex:540`), Theorem 4.5 (`main.tex:547`), Theorem 4.6 (`main.tex:623`), and Theorem 4.10 (`main.tex:743`) write $q_3 p = p$ alongside $p q_1 = q_1 p = q_1$ and $p q_2 = q_2$.
- **Mathematical analysis**: For Peirce blocks $q_1 = p q p$, $q_2 = p q (1 - p)$, $q_3 = (1 - p) q p$, $q_4 = (1 - p) q (1 - p)$ of an idempotent $p$, the identities $p q_1 = q_1 p = q_1$, $p q_2 = q_2$, and $q_3 p = q_3$ (used in Section 3, the proof of Theorem 4.6 at `main.tex:627`, and Corollary 4.9 at `main.tex:731`) hold identically in any unital ring. Conversely, enforcing the literal misprint $q_3 p = p$ implies $p = p^2 = p (q_3 p) = (p q_3) p = 0$ (`peirceBlock21_mul_eq_self_collapse`), collapsing every such theorem to $p = 0$. All formalized theorems in `IdempotentFormulas.lean` hold unconditionally for arbitrary idempotents $p, q$.

### 4. Section 4, Theorem 4.2(ii) (`main.tex:508`): Uncornered direct sum `p° ⊕ (p - q₁)°`

- **Compiled statement discrepancy**: Theorem 4.2(ii) asserts $g^\circ = (p h)^\circ = p^\circ \oplus (p - q_1)^\circ$ in $\mathcal{R}$.
- **Mathematical analysis**: Since $p - q_1 = p (1 - q) p \in p \mathcal{R} p$, every $x \in p^\circ = (1 - p) \mathcal{R}$ satisfies $(p - q_1) x = (p - q_1) p (1 - p) r = 0$, so $p^\circ \subseteq (p - q_1)^\circ$. Thus $p^\circ \cap (p - q_1)^\circ = p^\circ \neq \{0\}$ whenever $p \neq 1$, so the internal sum $p^\circ + (p - q_1)^\circ$ is not direct (and equals $(p - q_1)^\circ$). The intended direct-sum complement to $p^\circ$ inside $(p - q_1)^\circ$ is the corner right annihilator $p \mathcal{R} \cap (p - q_1)^\circ$, as used in the proof at `main.tex:528`.
- **Lean witness and repair** (`IdempotentFormulas.lean`):
  - `theorem3_1_ii_literal_not_disjoint` shows $1 - p \in p^\circ \sqcap (p - q_1)^\circ$ for any $p \neq 1$, so the two submodules are never disjoint outside the degenerate case $p = 1$.
  - `theorem3_1_ii` proves $g^\circ = (p h)^\circ = (p - q_1)^\circ = p^\circ \oplus (p \mathcal{R} \sqcap (p - q_1)^\circ)$.

### 5. Section 4, Theorem 4.6(ii) (`main.tex:625, 690`): Omitted non-2-torsion hypothesis

- **Compiled statement discrepancy**: Under $q_2 p = q_4 p = 0$, Theorem 4.6(ii) asserts the unconditional ring equivalence
  $$(p + q)^\# = (p - q)^\#(p + q)(p - q)^\# = (2 g - h)(f + g - h) \iff p h = p.$$
- **Mathematical analysis**: In the forward direction (`main.tex:690`), the proof deduces $2 x = (p + q_1) x = 0$ for $x \in (p - q_1)^\circ$ (equivalently $2 p (1 - h) = 0$) and concludes $x = 0$, silently cancelling $2$. Over rings of characteristic $2$, $2 x = 0$ holds identically without forcing $p h = p$. (By contrast, the backward implication `p h = p → (p + q)# = x`, the $\{2, 5\}$-inverse remark in Remark 4.7 at `main.tex:708`, and the invertible unit case in Corollary 4.9 at `main.tex:731` hold in arbitrary characteristic without $2$-cancellation.)
- **Lean counterexample and repair** (`IdempotentFormulas.lean`):
  - `counterexample_theorem3_3_ii` proves in `ZMod 2` with $p = q = 1$ that all standing and local hypotheses ($p^2 = p$, $q^2 = q$, $p - q = 0$ group invertible, $q_2 p = q_4 p = 0$) and the formula $(p + q)^\# = (p - q)^\#(p + q)(p - q)^\# = (2 g - h)(f + g - h) = 0$ hold, while $p h = 0 \neq 1 = p$.
  - `theorem3_3_ii_repaired` proves the equivalence under the explicit non-$2$-torsion hypothesis `∀ y : R, (2 : R) * y = 0 → y = 0`.

## Source & Attribution

- **Title**: *Algebraic properties of the group inverse*
- **Author(s)**: Nikola Sarajlija
- **Copyright**: Copyright © 2021 Nikola Sarajlija (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12312 (`arXiv:2108.12312v2`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and explicit examples in Sections 2–4 of `arXiv:2108.12312v2` (`main.tex`), proved **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) over arbitrary unital rings `[Ring R]` with no external axioms or open conjectures.

Where the compiled source text contains typographical swaps, collapsing commutation assumptions, an uncornered direct sum, or an omitted non-$2$-torsion hypothesis (see `## Formalization Notes`), the formalization proves:

1. the exact unconditional/amended statements (`theorem2_2_i`, `theorem2_2_iii`, `theorem2_2_ii_repaired`, `theorem2_2_iv_repaired`, `theoremL488_repaired`, `theorem3_1_ii`, `theorem3_3_ii_repaired`),
2. collapse results explaining the overly strong hypotheses (`commute_peirceBlock12_eq_zero`, `commute_peirceBlock21_eq_zero`, `theorem2_2_iv_collapse`, `theoremL488_collapse`, `peirceBlock21_mul_eq_self_collapse`), and
3. explicit compiling counterexamples on $M_2(\mathbb{Q})$, general idempotents $p \neq 1$, and $\mathbb{Z}/2\mathbb{Z}$ (`counterexample_theorem2_2_ii`, `counterexample_theorem2_2_iv`, `counterexample_theoremL488`, `counterexample_theoremL488_swap_order`, `theorem3_1_ii_literal_not_disjoint`, `counterexample_theorem3_3_ii`).

Note on numbering: all theorem, lemma, corollary, definition, remark, and example numbers in this `README.md` follow the compiled PDF counters of `arXiv:2108.12312v2` (Lemma 3.1 through Remark 3.7 in Section 3; Definition 4.1 through Theorem 4.10 in Section 4). Lean declaration names (such as `theorem2_1_i`, `theorem3_3_i`) retain the source file's internal LaTeX label stems for traceability.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2108_12312` and build atop general generalized-inverse theory (`IsDrazinInverseOf`, `IsDrazinInvertible`, `IsGroupInvertible`, `drazinInverse`, `drazinSpectralIdempotent`, `Ring.elemRightAnnihilator`, `IsInnerInverse`).

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2108_12312/Prelims.lean](Papers/arxiv_2108_12312/Prelims.lean) | Section 2 (Peirce blocks & `(q² = q)` identities); Section 3, Lemma 3.1 & Lemma 3.2 | `peirceBlock11`–`peirceBlock22`, `peirceBlock_sum`, `peirceBlock12_mul_peirceBlock21`, `peirceBlock21_mul_peirceBlock12`, `isGroupInvertible_peirce_diag_add`, `peirce_diag_isGroupInvertible_of_upper`, `peirce_diag_isGroupInvertible_of_lower`, `lemma2_1`, `lemma2_1_commute`, `cline_group_inverse`, `lemma2_2`, `lemma2_2_iff`, `lemma2_2_drazinInverse` |
| [Papers/arxiv_2108_12312/GroupInvertibility.lean](Papers/arxiv_2108_12312/GroupInvertibility.lean) | Section 3, Theorem 3.3, Corollary 3.4, Theorem 3.5, Theorem 3.6 (`main.tex:474`), and Remark 3.7 (`main.tex:482`) | `theorem2_1_i`–`iii`, `corollary2_1_i`–`iii`, `theorem2_2_i`, `theorem2_2_iii`, `theorem2_2_ii_repaired`, `theorem2_2_iv_repaired`, `counterexample_theorem2_2_ii`, `theorem2_2_iv_collapse`, `counterexample_theorem2_2_iv`, `theoremL488_collapse`, `theoremL488_repaired`, `counterexample_theoremL488`, `counterexample_theoremL488_swap_order`, `remark_L497_eq`, `remark_L497_commute`, `remark_L497` |
| [Papers/arxiv_2108_12312/IdempotentFormulas.lean](Papers/arxiv_2108_12312/IdempotentFormulas.lean) | Section 4, Definition 4.1 through Theorem 4.10, including Remark 4.7 (`{2, 5}`-inverse remark) and Example 4.8 ($\mathbb{R}^4$ separating example) | `projF`, `projG`, `projH`, `theorem3_1_idempotent`, `theorem3_1_i`–`ii`, `IsComplementProjector`, `corollary3_1`, `corollary3_2`, `theoremL557_i`–`ii`, `theorem3_3_i`, `theorem3_3_ii_x_eq`, `theorem3_3_ii_repaired`, `counterexample_theorem3_3_ii`, `remark_L718_i`, `example_L724`, `corollary3_4`, `theorem3_4` |
