# Isolated Subgroups of Finite Abelian Groups (`arXiv:2102.04598v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Marius Tărnăuceanu, *Isolated subgroups of finite abelian groups*,
`arXiv:2102.04598v1` (2021).

## Source & Attribution

- **Title**: *Isolated subgroups of finite abelian groups*
- **Author**: Marius Tărnăuceanu (Faculty of Mathematics, "Al. I. Cuza" University, Iași, Romania)
- **Source**: [https://arxiv.org/abs/2102.04598](https://arxiv.org/abs/2102.04598)
  (`arXiv:2102.04598v1`, dated February 9, 2021; submitted February 8, 2021)
- **Copyright**: Copyright © 2021 Marius Tărnăuceanu, retained under the license below.
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  provided without warranties of any kind (see Section 5, Disclaimer of Warranties and Limitation
  of Liability, of `CC BY 4.0`).
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2102_04598/` (together with
  `Papers/arxiv_2102_04598.lean` and `README.md`) constitute an AI-generated formal mathematical
  adaptation modified from the preprint above.
- **Non-Endorsement**: Nothing in this formalization implies that the original author endorses this
  adapted work or its use.

## Scope

Every definition, equation, lemma, theorem, and example in the compiled preprint
`arXiv:2102.04598v1` is formalized inside `namespace Papers.arxiv_2102_04598` using canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s, zero external `megatheorem`
axioms, and zero open-conjecture assumptions. Two minor boundary statement clarifications in
Section 2 (Lemma 2.1's coprime direct-product criterion and the $H = G$ case when $r < k$ in the
line 165 remark and Lemma 2.4, already restored by Theorem 2.5(b)) are documented with
counterexamples and sharp repaired theorems under `## Formalization Notes` below.

## Mathematical Overview

A subgroup $H$ of a group $G$ is *isolated* in $G$ (`Subgroup.IsIsolated`) if for every $x \in G$,
either $x \in H$ or $\langle x \rangle \cap H = 1$.

1. **Element-order-sum characterizations (Section 1)**: Writing $\psi(G) = \sum_{x \in G} o(x)$
   (`Monoid.elementOrderSum`) and $\psi_H(G) = \sum_{x \in G} o_H(x)$
   (`Subgroup.relElementOrderSum`) for the sum of element orders and relative element orders of a
   finite group $G$, $H \le G$ is isolated if and only if
   $$\psi_H(G) = |H| + \sum_{x \in G \setminus H} o(x) = |H| + \psi(G) - \psi(H).$$
   When $H \trianglelefteq G$ (and hence for every subgroup $H$ of a finite abelian group $G$),
   $\psi_H(G) = |H|\,\psi(G / H)$, so $H$ is isolated in $G$ if and only if
   $$\psi(G) - \psi(H) = |H|\bigl(\psi(G / H) - 1\bigr).$$
   Combining this criterion with the Tărnăuceanu–Fodor prime-power formula (Theorem 1.1) expresses
   $\psi\bigl(\prod_{i = 1}^k \mathbb{Z}_{p^{\alpha_i}}\bigr)$ ($1 \le \alpha_1 \le \dots \le
   \alpha_k$) as a monic integer polynomial in $p$ of degree $2\alpha_k + \alpha_{k - 1} + \dots +
   \alpha_1$ satisfying $\psi(G) \equiv p^{k + 1} - p + 1 \pmod{p^{k + 2}}$.
2. **Sylow reduction and primary classification (Section 2, Lemmas 2.1–2.4 & Theorem 2.5)**:
   In a finite direct product $G = G_1 \times \cdots \times G_m$ of pairwise-coprime finite abelian
   groups, $H_1 \times \cdots \times H_m$ is isolated in $G$ if and only if every $H_i$ is isolated
   in $G_i$ and $H_i = 1 \lor H_j = G_j$ for all $i \neq j$; in particular, any finite abelian
   group whose order has at least two distinct prime divisors has only the trivial isolated
   subgroups $1$ and $G$. On a finite abelian $p$-group
   $G = \prod_{i = 1}^k \mathbb{Z}_{p^{\alpha_i}}$ ($1 \le \alpha_1 \le \dots \le \alpha_k$):
   - Every maximal isolated subgroup forces $G$ to be elementary abelian ($\alpha_i = 1$ for all
     $i$) and splits as a direct factor of $G$ (Lemma 2.2), whence every proper isolated subgroup
     satisfies $H \subset \Omega_1(G) = \{x \in G \mid x^p = 1\}$ strictly (Equation (3)).
   - If $\alpha_1 > 1$, the unique isolated subgroups of $G$ are $1$ and $G$ (Lemma 2.3 and
     Theorem 2.5(a)).
   - If $1 = \alpha_1 = \dots = \alpha_r < \alpha_{r + 1} \le \dots \le \alpha_k$ and
     $A = \mathbb{Z}_{p^{\alpha_{r + 1}}} \times \cdots \times \mathbb{Z}_{p^{\alpha_k}}$, then $G$
     possesses exactly $p^{k - r}\frac{p^r - 1}{p - 1}$ isolated subgroups of order $p$, and the
     isolated subgroups of $G$ are $G$ together with all subgroups $H \le G$ satisfying
     $H \cap A = 1$ (repaired Lemma 2.4 and Theorem 2.5(b)).
3. **Goursat graph-subgroup enumeration (Section 2, Example 2.6)**: For $G = B \times A$ with $B$
   elementary abelian of prime exponent $p$ and $A$ a nontrivial finite abelian $p$-group satisfying
   $\Omega_1(A) \le \mho_1(A)$, proper isolated subgroups of $B \times A$ correspond bijectively via
   Goursat's lemma to pairs $(U \le B,\, \varphi : U \to A)$, yielding $p + 2$ isolated subgroups
   for $\mathbb{Z}_p \times \mathbb{Z}_{p^m}$ ($m \ge 2$), $p^2 + 2$ for
   $\mathbb{Z}_p \times \mathbb{Z}_{p^m} \times \mathbb{Z}_{p^n}$ ($m, n \ge 2$), and
   $2p^2 + p + 2$ for $\mathbb{Z}_p \times \mathbb{Z}_p \times \mathbb{Z}_{p^m}$ ($m \ge 2$).

## Section-to-Module Mapping

| Source section (`arXiv:2102.04598v1`) | Lean module | Contents |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2102_04598.lean` | Public re-export of all paper modules |
| Section 1 (lines 49–100) | `Papers/arxiv_2102_04598/ElementOrderCharacterization.lean` | Relative element-order sum identities and characterizations, Equation (1), Sylow multiplicativity, and Theorem 1.1 / Equation (2) |
| Section 2 (lines 101–184) | `Papers/arxiv_2102_04598/Classification.lean` | Coprime direct-product criterion and Sylow reduction (Lemma 2.1), maximal isolated subgroups (Lemma 2.2), Equation (3), Lemma 2.3, order-$p$ subgroup count, Lemma 2.4, and Theorem 2.5 |
| Section 2 (lines 185–194) | `Papers/arxiv_2102_04598/GoursatExamples.lean` | Goursat graph-subgroup bijection on $B \times A$, Hom-counting formulas, and Example 2.6 (parts 1–3) |

## Formalization Notes

Two minor boundary statement clarifications in Section 2 of `arXiv:2102.04598v1` are recorded
collegially below with counterexamples and sharp repaired theorems; neither affects the main
classification (Theorem 2.5) or the Goursat counts (Example 2.6):

1. **Lemma 2.1 (`main.tex:105`, `arXiv:2102.04598v1`, lines 105–107)**: Let
   $G = G_1 \times G_2 \times \cdots \times G_m$ be a finite abelian group with
   $\gcd(|G_i|, |G_j|) = 1$ for all $i \neq j$, and let $H = H_1 \times H_2 \times \cdots \times
   H_m$ be a subgroup of $G$. Lemma 2.1 states that $H$ is isolated in $G$ if and only if there
   exist $i_1, i_2, \dots, i_k \in \{1, 2, \dots, m\}$ such that $H_{i_j}$ is isolated in
   $G_{i_j}$ for all $j = 1, \dots, k$ and $H_i = 1$ for all $i \neq i_1, \dots, i_k$.
   - *Counterexamples*: Whenever some component satisfies $H_i \neq 1$ and another index $j \neq i$
     satisfies $H_j \neq G_j$, choosing $1 \neq a \in H_i$ and $b \in G_j \setminus H_j$ produces
     an element $x \in G \setminus H$ (supported on coordinates $i$ and $j$) whose $|b|$-th power
     lies in $H \setminus \{1\}$ because $b^{|b|} = 1$ while $\gcd(|a|, |b|) = 1$ forces
     $a^{|b|} \neq 1$. Thus $\langle x \rangle \cap H \neq 1$ and $H$ is not isolated in $G$, even
     for $k = 1$:
     - `Papers.arxiv_2102_04598.not_isIsolated_pi_zmod_two_zmod_three`
       (`Papers/arxiv_2102_04598/Classification.lean`): $G_1 = \mathbb{Z}_2$, $G_2 = \mathbb{Z}_3$,
       $H_1 = G_1$, $H_2 = 1$.
     - `Papers.arxiv_2102_04598.not_isIsolated_pi_zmod_two_four_zmod_three`
       (`Papers/arxiv_2102_04598/Classification.lean`): $G_1 = \mathbb{Z}_2 \times \mathbb{Z}_4$,
       $G_2 = \mathbb{Z}_3$, $H_1 = \mathbb{Z}_2 \times \{0\} < G_1$ (nontrivial proper isolated),
       $H_2 = \{0\}$.
   - *Sharp repaired statements*:
     - `Papers.arxiv_2102_04598.isIsolated_pi_univ_iff_of_pairwise_coprime_card`
       (`Papers/arxiv_2102_04598/Classification.lean`): $H_1 \times \cdots \times H_m$ is isolated
       in $G_1 \times \cdots \times G_m$ if and only if every $H_i$ is isolated in $G_i$ and for all
       $i \neq j$, either $H_i = 1$ or $H_j = G_j$.
     - `Papers.arxiv_2102_04598.isIsolated_iff_eq_bot_or_eq_top_of_two_le_primeFactors`
       (`Papers/arxiv_2102_04598/Classification.lean`): in any finite abelian group $G$ whose
       order is divisible by at least two distinct primes, the only isolated subgroups of $G$ are
       $1$ and $G$, confirming line 109's reduction to finite abelian $p$-groups.

2. **Line 165 remark and Lemma 2.4 (`main.tex:164` and `main.tex:167`, `arXiv:2102.04598v1`, lines 164–170)**:
   For $G = \mathbb{Z}_{p^{\alpha_1}} \times \cdots \times \mathbb{Z}_{p^{\alpha_k}}$ with
   $1 = \alpha_1 = \dots = \alpha_r < \alpha_{r + 1} \le \dots \le \alpha_k$ and
   $A = \mathbb{Z}_{p^{\alpha_{r + 1}}} \times \cdots \times \mathbb{Z}_{p^{\alpha_k}}$, the
   remark on lines 164–165 states that an arbitrary subgroup $H \le G$ is isolated iff
   $H_i \nsubseteq H$ for every order-$p$ subgroup $H_i \le A$, and Lemma 2.4 (lines 167–170) states
   that $H$ is isolated in $G$ if and only if $H \cap A = 1$.
   - *Boundary case ($H = G$)*: When $r < k$, the factor $A$ is nontrivial (and contains order-$p$
     subgroups $H_i \le A$), so the improper subgroup $H = G$ is isolated in $G$ while
     $H_i \subseteq G$ and $G \cap A = A \neq 1$. (The discussion on lines 157–165 tacitly
     restricts to proper subgroups $H \neq G$ via Equation (3), $H \subset \Omega_1(G)$, and
     Theorem 2.5(b) on line 181 explicitly includes $H = G$.)
   - *Counterexample*: `Papers.arxiv_2102_04598.isIsolated_top_and_inf_piTail_ne_bot_zmod_two_four`
     (`Papers/arxiv_2102_04598/Classification.lean`), on $G = \mathbb{Z}_2 \times \mathbb{Z}_4$
     ($p = 2$, $k = 2$, $r = 1$, $\alpha_1 = 1 < \alpha_2 = 2$) with $H = G$.
   - *Sharp repaired statements*:
     - `Papers.arxiv_2102_04598.isIsolated_iff_eq_top_or_forall_le_piTail_card_eq_prime_not_le`
       (`Papers/arxiv_2102_04598/Classification.lean`): for every subgroup $H \le G$, $H$ is isolated
       in $G$ if and only if $H = G$ or $H_i \nsubseteq H$ for every order-$p$ subgroup $H_i \le A$.
     - `Papers.arxiv_2102_04598.isIsolated_iff_inf_piTail_eq_bot_of_ne_top`
       (`Papers/arxiv_2102_04598/Classification.lean`): for every proper subgroup $H \neq G$, $H$ is
       isolated in $G$ if and only if $H \cap A = 1$.
     - `Papers.arxiv_2102_04598.isIsolated_iff_eq_top_or_inf_piTail_eq_bot`
       (`Papers/arxiv_2102_04598/Classification.lean`, Theorem 2.5(b)): for every subgroup $H \le G$,
       $H$ is isolated in $G$ if and only if $H = G$ or $H \cap A = 1$.
