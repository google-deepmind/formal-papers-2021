# Formalization of `arXiv:2110.13318`: *Generalizing the Lehmer's totient problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

These notes document minor boundary discrepancies encountered when formalizing Marius Tărnăuceanu's *Generalizing the Lehmer's totient problem* (`main.tex`, `arXiv:2110.13318v1`) in Lean 4 under standard Lean axioms.

### 1. Trivial Group Boundary Case in Corollary 2.2

- **Source location**: `main.tex`, Section 2, Corollary 2.2 and its proof (lines 95–101).
- **Source statement**: *"Let $G$ be a finite abelian $p$-group. If $p \nmid |\mathrm{Aut}(G)|$, then $G \cong \mathbb{Z}_p$."*
- **Note**: The trivial group $G = 1$ (corresponding to $k = 0$ empty direct product factors $\prod_{i=1}^k \mathbb{Z}_{p^{n_i}}$) is a finite abelian $p$-group ($|G| = p^0 = 1$) with $|\mathrm{Aut}(G)| = 1$. Hence $p \nmid |\mathrm{Aut}(G)|$ holds for every prime $p$, whereas $|G| = 1 \ne p = |\mathbb{Z}_p|$ so $G \not\cong \mathbb{Z}_p$. In the source proof (line 100), the empty product $\prod_{i=1}^0 (p^k - p^{i-1}) = 1$ also fails to be divisible by $p$, so $k = 0$ is only ruled out when $G$ is nontrivial ($k \ge 1$).
- **Compiled counterexample**: `Papers.arxiv_2110_13318.punit_isPGroup_and_not_dvd_card_mulAut_and_isEmpty_mulEquiv` proves for every prime $p$ that `IsPGroup p PUnit`, `¬ p ∣ Nat.card (MulAut PUnit)`, and `IsEmpty (PUnit ≃* Multiplicative (ZMod p))`.
- **Amended formalizations**:
  - `Papers.arxiv_2110_13318.nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut` and `Papers.arxiv_2110_13318.nonempty_mulEquiv_zmod_prime_of_not_dvd_card_mulAut` add `[Nontrivial A]` / `[Nontrivial G]`.
  - `Papers.arxiv_2110_13318.not_dvd_card_addAut_iff_subsingleton_or_nonempty_addEquiv` and `Papers.arxiv_2110_13318.not_dvd_card_mulAut_iff_subsingleton_or_nonempty_mulEquiv` give the exact unconditional equivalence `Subsingleton G ∨ Nonempty (G ≃* Multiplicative (ZMod p))` without assuming nontriviality.

### 2. Trivial Group Boundary Case in Theorem 1.1

- **Source location**: `main.tex`, Section 1, Theorem 1.1 (lines 63–65), contrasted with lines 58–61.
- **Source statement**: *"A finite group $G$ satisfies the relation $(1)$ if and only if it is cyclic and its order is a prime or a Lehmer number."* (where $(1)$ is $|G| - 1 \equiv 0 \pmod{|\mathrm{Aut}(G)|}$).
- **Note**: Although lines 58–61 introduce the congruence for cyclic groups of order $n \ge 2$, Theorem 1.1 quantifies over arbitrary finite groups $G$ without excluding the trivial group ($|G| = 1$). When $|G| = 1$, $|G| - 1 = 0$ and $|\mathrm{Aut}(G)| = 1$, so $|\mathrm{Aut}(G)| \mid |G| - 1$ holds and $G$ is cyclic, yet $|G| = 1$ is neither a prime nor a composite Lehmer number.
- **Compiled counterexamples**:
  - `Papers.arxiv_2110_13318.isAutLehmerGroup_punit_and_not_prime_or_lehmer` (`PUnit`),
  - `Papers.arxiv_2110_13318.isAutLehmerGroup_multiplicative_zmod_one_and_not_prime_or_lehmer` (`Multiplicative (ZMod 1)`).
- **Amended formalizations**:
  - `Papers.arxiv_2110_13318.isAutLehmerGroup_iff_isCyclic_and_prime_or_lehmer` adds `[Nontrivial G]`.
  - `Papers.arxiv_2110_13318.isAutLehmerGroup_iff_subsingleton_or` and `Papers.arxiv_2110_13318.isAutLehmerGroup_iff_isCyclic_and_eq_one_or_prime_or_lehmer` establish the exact unconditional classification for all finite groups.

## Source & Attribution

- **Title**: *Generalizing the Lehmer's totient problem*
- **Author(s)**: Marius Tărnăuceanu
- **Copyright**: Copyright © 2021 Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.13318 (`arXiv:2110.13318v1`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalized definitions and theorems compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms.

- **Formalized results**:
  - Arithmetic and Carmichael properties of Lehmer numbers (`IsLehmerNumber`: oddness, squarefreeness, Korselt congruences $p - 1 \mid n - 1$, `Nat.IsCarmichael`, at least $3$ prime factors, separation from Carmichael numbers at $n = 561$), classical characterization $\varphi(n) = n - 1 \iff n$ prime, and `LehmerTotientProblem`.
  - The automorphism congruence $|\mathrm{Aut}(G)| \mid |G| - 1$ (`IsAutLehmerGroup`), its cyclic equivalence for $|G| \ge 2$, and the full classification theorem (Theorem 1.1) proved via centrality/abelianness ($G / Z(G) \simeq_* \mathrm{Inn}(G) \le \mathrm{Aut}(G)$), primary decomposition, and the $p$-group automorphism formula.
  - The three-product automorphism cardinality formula for finite abelian $p$-groups (Theorem 2.1) and the criterion $p \nmid |\mathrm{Aut}(G)| \implies G \cong \mathbb{Z}_p$ (Corollary 2.2).
  - The generalized group totient $\varphi(G) = |\{a \in G \mid o(a) = \exp(G)\}|$ (`groupTotient`), Euler totient divisibility $\varphi(\exp(G)) \mid \varphi(G)$, agreement with $\varphi(|G|)$ on finite cyclic groups, cyclic solutions of $\varphi(G) \mid |G| - 1$ (`IsGroupTotientLehmer`), and prime-exponent non-cyclic solutions illustrated by $\mathbb{Z}_2 \times \mathbb{Z}_2$.
- **Statement boundary refinements**:
  - In `arXiv:2110.13318v1`, both Corollary 2.2 and the forward implication of Theorem 1.1 omit excluding the trivial group $|G| = 1$. Every trivial group satisfies $p \nmid |\mathrm{Aut}(G)| = 1$ and $|\mathrm{Aut}(G)| \mid |G| - 1 = 0$, yet is not isomorphic to $\mathbb{Z}_p$ and does not have prime or Lehmer order. Both `[Nontrivial G]`-amended forms and exact unconditional classifications (together with compiled `PUnit` and `Multiplicative (ZMod 1)` counterexamples) are proved; see `## Formalization Notes`.
- **Abstract computational survey remarks**:
  - The abstract cites external computational search bounds for putative Lehmer numbers ($n > 10^{30}$ and $\ge 15$ distinct prime factors). Those external computational bounds are background remarks and are not proved; the structural algebraic consequences (odd, squarefree, Korselt, Carmichael, $\ge 3$ prime factors) are proved unconditionally.

## Modules

- [`Papers/arxiv_2110_13318.lean`](Papers/arxiv_2110_13318/): Root export module importing the full formalization.
- [`Papers/arxiv_2110_13318/LehmerGroup.lean`](Papers/arxiv_2110_13318/LehmerGroup.lean): Lehmer numbers, Lehmer's totient problem, `IsAutLehmerGroup`, Tărnăuceanu's `groupTotient`, and `IsGroupTotientLehmer`.
- [`Papers/arxiv_2110_13318/AbelianPGroup.lean`](Papers/arxiv_2110_13318/AbelianPGroup.lean): Theorem 2.1 (`card_addAut_pi_zmod_prime_pow`, `card_mulAut_pi_zmod_prime_pow`) and Corollary 2.2 (`nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut`, `nonempty_mulEquiv_zmod_prime_of_not_dvd_card_mulAut`, and trivial-group counterexamples).
- [`Papers/arxiv_2110_13318/MainTheorem.lean`](Papers/arxiv_2110_13318/MainTheorem.lean): Theorem 1.1 (`center_eq_top_of_isAutLehmerGroup`, `isCyclic_of_isAutLehmerGroup`, `isAutLehmerGroup_iff_isCyclic_and_prime_or_lehmer`, unconditional classifications, conditional `LehmerTotientProblem` corollaries, and concrete non-degenerate witnesses).
- `## Formalization Notes`: Formalization notes and compiled counterexamples for the trivial-group boundary discrepancies.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2110_13318'
lake exe axioms --module 'Papers.arxiv_2110_13318'
```
