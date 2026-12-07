# $r$-Hyperideals and Generalizations of $r$-Hyperideals in Krasner Hyperrings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peng Xu, Melis Bolat, Elif Kaya, Serkan Onar, Bayram Ali Ersoy, and Kostaq Hila, *"$r$-Hyperideals and Generalizations of $r$-Hyperideals in Krasner Hyperrings"* (`arXiv:2110.10264v2`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of `arXiv:2110.10264v2` (*"$r$-Hyperideals and Generalizations of $r$-Hyperideals in Krasner Hyperrings"*, by Peng Xu, Melis Bolat, Elif Kaya, Serkan Onar, Bayram Ali Ersoy, and Kostaq Hila), using the paper's compiled shared-section numbering.

1. **Section 2, Example 2.12 (`main.tex:285-293`)**:
   - **Note**: In Kemprasit's unit-interval Krasner hyperring $H = [0, 1]$ with $x \oplus y = \{\max\{x, y\}\}$ for $x \neq y$ and $x \oplus x = [0, x]$, the text states that $I = [0, a]$ is an $r$-hyperideal for every $a \in [0, 1)$. While $I = [0, 0] = \{0\}$ is indeed an $r$-hyperideal, for any $0 < a < 1$ the elements $x = y = \sqrt{a} \in (0, 1)$ satisfy $\mathrm{ann}(x) = \{0\}$ and $x \cdot y = a \in [0, a]$, whereas $y = \sqrt{a} > a$ so $y \notin [0, a]$.
   - **Lean formalization**: `UnitIntervalHyper`, `example_3_interval_zero_rHyperideal`, `example_3_interval_not_rHyperideal`, and `example_3_interval_quarter_not_rHyperideal` in `Papers/arxiv_2110_10264/Examples.lean`.

2. **Section 3, Theorem 3.1(c) (`main.tex:365`), Corollary 3.15(c) (`main.tex:685`), and Section 4, Theorem 4.5(ii)–(iii) (`main.tex:851-853`)**:
   - **Note**: Restricting the colon condition $(N : a) = N$ (respectively $\sqrt{N} = \sqrt{(N : r)}$ in Corollary 3.15(c), and $(N : r) = N \cup (\phi(N) : r)$ in Theorem 4.5(ii)–(iii)) to $a \in r(\Re) \setminus N$ omits elements of $r(\Re) \cap N$, so the converse implication to "$N$ is an $r$-hyperideal" (respectively "$pr$-hyperideal" or "$\phi$-$r$-hyperideal") need not hold. In $\mathrm{DiscreteHyper}(\mathbb{Z})$ with $N = 2\mathbb{Z}$ (and $\phi(N) = \emptyset$), every $a \in r(\mathbb{Z}) \setminus 2\mathbb{Z}$ is odd and satisfies $(2\mathbb{Z} : a) = 2\mathbb{Z}$, yet $2\mathbb{Z}$ is not an $r$-hyperideal since $2 \cdot 1 \in 2\mathbb{Z}$ with $\mathrm{ann}(2) = \{0\}$ and $1 \notin 2\mathbb{Z}$. Quantifying over all $a \in r(\Re)$ (removing the $\setminus N$ restriction) restores the equivalences in Theorem 3.1(c), Corollary 3.15(c), and Theorem 4.5(ii)–(iii).
   - **Lean formalization**: `theorem_1`, `theorem_1_c_counterexample`, `corollary_3_abc` (`Papers/arxiv_2110_10264/RHyperideals.lean`), `theorem_10`, and `theorem_10_counterexample` (`Papers/arxiv_2110_10264/Generalizations.lean`).

3. **Section 3, Theorem 3.7 (`main.tex:512-516`) and Theorem 3.8 (`main.tex:537-541`)**:
   - **Note**:
     - For a surjective good homomorphism $\rho : \Re \to S$ with $\ker \rho \subseteq N$, $\mathrm{ann}_S(\rho(a)) = 0$ only implies $\mathrm{ann}_\Re(a) \subseteq \ker \rho$, not $\mathrm{ann}_\Re(a) = 0$. Under the projection $\mathrm{fst} : \mathbb{Z} \ltimes (\mathbb{Z}/2\mathbb{Z}) \to \mathbb{Z}$, $N = \{(n, c) : 2 \mid n\}$ is an $r$-ideal containing $\ker(\mathrm{fst}) = \{0\} \times (\mathbb{Z}/2\mathbb{Z})$, yet $\mathrm{fst}(N) = 2\mathbb{Z}$ is not an $r$-ideal of $\mathbb{Z}$. Requiring $\rho$ to reflect regular elements ($\mathrm{ann}_S(\rho(a)) = 0 \implies \mathrm{ann}_\Re(a) = 0$) repairs Theorem 3.7.
     - For an injective unital good homomorphism $\rho : \Re \to S$, $\mathrm{ann}_\Re(r) = 0$ does not imply $\mathrm{ann}_S(\rho(r)) = 0$. Under the diagonal embedding $n \mapsto (n, n \bmod 2) : \mathbb{Z} \to \mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})$, $M = \mathbb{Z} \times \{0\}$ is an $r$-ideal of $\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})$ whose contraction is $2\mathbb{Z}$, which is not an $r$-ideal of $\mathbb{Z}$. Requiring $\rho$ to preserve regular elements ($\mathrm{ann}_\Re(r) = 0 \implies \mathrm{ann}_S(\rho(r)) = 0$) repairs Theorem 3.8.
   - **Lean formalization**: `theorem_3`, `theorem_3_counterexample`, `theorem_4`, and `theorem_4_counterexample` in `Papers/arxiv_2110_10264/RHyperideals.lean`.

4. **Section 3, Corollary 3.12(b), first sentence (`main.tex:624-625`)**:
   - **Note**: The first sentence states that the direct sum of $r$-hyperideals is an $r$-hyperideal (before deducing the converse: if $N = M \oplus K$ is an $r$-hyperideal, then $M$ and $K$ are $r$-hyperideals). In $\mathrm{DiscreteHyper}(\mathbb{Z}/6\mathbb{Z})$, $M = \{0, 2, 4\}$ and $K = \{0, 3\}$ are $r$-hyperideals with $M \cap K = \{0\}$, while $M \oplus K = \mathbb{Z}/6\mathbb{Z} = \top$ is not proper and therefore not an $r$-hyperideal.
   - **Lean formalization**: `corollary_2_b_counterexample` and `corollary_2_b_summands` in `Papers/arxiv_2110_10264/RHyperideals.lean`.

5. **Section 3, Corollary 3.15(d) (`main.tex:687`)**:
   - **Note**: The equivalence "$N$ is a $pr$-hyperideal $\iff N = M^c$ for a primary hyperideal $M$ of $Q(\Re)$" does not hold in general. In $\mathrm{DiscreteHyper}(\mathbb{Z}/6\mathbb{Z})$, $N = \{0\}$ is an $r$-hyperideal (hence a $pr$-hyperideal), whereas $Q(\mathbb{Z}/6\mathbb{Z}) \cong \mathbb{Z}/6\mathbb{Z}$ has $\{0\}$ as the sole hyperideal contracting to $\{0\}$, and $\{0\}$ is not primary ($2 \cdot 3 = 0$ with $2 \neq 0$ and $3^n \neq 0$). Moreover, in the discrete dual numbers $\mathbb{Z}[\varepsilon]/(\varepsilon^2)$, $N = (2\varepsilon)$ is a $pr$-hyperideal ($\sqrt{N} = (\varepsilon)$), yet $2 \in r(\mathbb{Z}[\varepsilon]/(\varepsilon^2))$ and $2\varepsilon \in N$ imply $\varepsilon \in M^c$ for every ideal $M$ of $Q(\mathbb{Z}[\varepsilon]/(\varepsilon^2))$, so $N \neq M^c$ for all $M$.
   - **Lean formalization**: `corollary_3_abc`, `corollary_3_d_counterexample_zmod6`, and `corollary_3_d_counterexample_dual` in `Papers/arxiv_2110_10264/RHyperideals.lean`.

6. **Section 3, Theorem 3.17 (`main.tex:699-701`) and Theorem 3.18 (`main.tex:707-709`)**:
   - **Note**:
     - Theorem 3.17 states "Every hyperideal which contains zero divisors is contained by a prime $r$-hyperideal." Taken literally ($N \cap zd(\Re) \neq \emptyset$), every hyperideal contains $0 \in zd(\Re)$, and in $\mathrm{DiscreteHyper}(\mathbb{Z})$ the ideal $N = 2\mathbb{Z}$ is not contained in the unique $r$-ideal $\{0\}$. Under the intended condition $N \subseteq zd(\Re)$ (every element of $N$ is a zero divisor), the theorem holds.
     - Theorem 3.18 states "If $N$ is a hyperideal and $I \in \mathrm{Min}(N)$ in hyperring $\Re$, then $I$ is an $r$-hyperideal", omitting the hypothesis "$N$ is an $r$-hyperideal" (which is used explicitly in the proof at `main.tex:717`). In $\mathrm{DiscreteHyper}(\mathbb{Z})$, $2\mathbb{Z} \in \mathrm{Min}(2\mathbb{Z})$ is not an $r$-ideal. Assuming $N$ is an $r$-hyperideal repairs Theorem 3.18.
   - **Lean formalization**: `theorem_7`, `theorem_7_counterexample`, `theorem_8`, and `theorem_8_counterexample` in `Papers/arxiv_2110_10264/RHyperideals.lean`.

7. **Section 4, reduction hypothesis $\phi(N) \subseteq N$ in Theorems 4.5 (`main.tex:845-854`) and 4.12 (`main.tex:955-958`)**:
   - **Note**: Although Section 4 introduces $\phi : \mathrm{Id}(\Re) \to \mathrm{Id}(\Re) \cup \{\emptyset\}$ as an arbitrary function, the proofs of Theorems 4.5 and 4.12 implicitly use the reduction condition $\phi(N) \subseteq N$ (for $(\phi(N) : r) \subseteq (N : r)$ in Theorem 4.5 and for $b \in \phi(N) \subseteq N$ in Theorem 4.12; without $\phi(N) \subseteq N$, Theorem 4.12 fails e.g. for $N = \{0\} \times 2\mathbb{Z}$ and $\phi(N) = \{0\} \times \mathbb{Z}$ in $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}$). The formalization makes the hypothesis $\phi(N) \subseteq N$ explicit in both theorems (while Theorem 4.8, `theorem_12`, holds without $\phi(N) \subseteq N$).
   - **Lean formalization**: `theorem_10` and `theorem_16` in `Papers/arxiv_2110_10264/Generalizations.lean`.

8. **Section 4, Theorem 4.13 (`main.tex:973-977`)**:
   - **Note**: The source statement assumes $N \subseteq r(\Re)$ for hyperideals $N \subseteq M$. Because every hyperideal contains $0$ and $0 \notin r(\Re)$ in any nontrivial hyperring, the hypothesis $N \subseteq r(\Re)$ is vacuously unsatisfiable whenever $M \neq \top$. Replacing $N \subseteq r(\Re)$ by $N \setminus \{0\} \subseteq r(\Re)$ yields a non-vacuous theorem (witnessed e.g. by $(4) \subseteq (2) \subseteq \mathbb{Z}$), while the literal implication under $N \subseteq r(\Re)$ is also recorded as a corollary.
   - **Lean formalization**: `theorem_17` and `theorem_17_of_subset_regularSet` in `Papers/arxiv_2110_10264/Generalizations.lean`.

9. **Section 4, Theorem 4.15 (`main.tex:1004-1007`)**:
   - **Note**: Order-preservation of $\phi$ alone does not ensure that $(N : A)$ is a $\phi$-$r$-hyperideal when $N$ is a $\phi$-$r$-hyperideal and $A \nsubseteq N$. In $\mathrm{DiscreteHyper}(\mathbb{Z})$ with constant $\phi(I) = 6\mathbb{Z}$, $N = 6\mathbb{Z}$ is vacuously a $\phi$-$r$-hyperideal and $A = \{2\} \nsubseteq 6\mathbb{Z}$, yet $(6\mathbb{Z} : \{2\}) = 3\mathbb{Z}$ is not a $\phi$-$r$-hyperideal ($3 \cdot 1 \in 3\mathbb{Z} \setminus 6\mathbb{Z}$ with $\mathrm{ann}(3) = \{0\}$). Requiring $(\phi(N) : A) \subseteq \phi(N : A)$ (used in the proof at `main.tex:1010-1012`) repairs Theorem 4.15.
   - **Lean formalization**: `theorem_19` and `theorem_19_counterexample` in `Papers/arxiv_2110_10264/Generalizations.lean`.

## Source & Attribution

- **Title**: *$r$-Hyperideals and Generalizations of $r$-Hyperideals in Krasner Hyperrings*
- **Author(s)**: Peng Xu, Melis Bolat, Elif Kaya, Serkan Onar, Bayram Ali Ersoy, Kostaq Hila
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.10264 (`arXiv:2110.10264v2`); arXiv math.GM (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 2–4 of `arXiv:2110.10264v2` are formalized inside `namespace Papers.arxiv_2110_10264` on `CommKrasnerHyperring`, `Hyperideal`, `KrasnerHom`, `UnitalKrasnerHom`, `KrasnerLocalization`, `KrasnerProd`, and `DiscreteHyper`.
- Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- Where statements in `arXiv:2110.10264v2` require sharpened hypotheses (see `## Formalization Notes`), both the amended theorems and compiling Lean counterexamples to the unamended statements are included.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Preliminaries (`main.tex:108-347`) | `Papers/arxiv_2110_10264/Defs.lean` | `ann`, `annSet`, `colonElem`, `colonSet`, `regularSet`, `zeroDivisorSet`, `quotientHyperring`, `IsRHyperideal`, `IsPRHyperideal`, `IsZZeroHyperideal`, `IsPureHyperideal`, `IsVNRegularHyperideal`, `IsPrimaryHyperideal`, `IsReducedHyperring`, `SatisfiesPropertyA`, `SatisfiesAC`, `SatisfiesSAC`, `MinPrimeOver`, `socle` |
| Section 2: Examples 2.10–2.12 (`main.tex:239-293`) | `Papers/arxiv_2110_10264/Examples.lean` | `example_1_zmod6_rHyperideal`, `HilaThree`, `example_2_hila_rHyperideal`, `UnitIntervalHyper`, `example_3_interval_zero_rHyperideal`, `example_3_interval_not_rHyperideal`, `example_3_interval_quarter_not_rHyperideal` |
| Section 3: $r$-Hyperideals — Theorems 3.1–3.18, Propositions 3.5–3.22, Lemma 3.4, Remark 3.3, Corollaries 3.2–3.15 (`main.tex:349-766`) | `Papers/arxiv_2110_10264/RHyperideals.lean` | `theorem_1`–`theorem_8`, `proposition_1_a`–`proposition_9`, `lemma_2_a`–`lemma_2_b`, `corollary_1_a`–`corollary_3_abc`, `remark_1_a`–`remark_1_b`, plus counterexamples (`theorem_1_c_counterexample`, `theorem_3_counterexample`, `theorem_4_counterexample`, `corollary_2_b_counterexample`, `corollary_3_d_counterexample_zmod6`, `corollary_3_d_counterexample_dual`, `theorem_7_counterexample`, `theorem_8_counterexample`) |
| Section 4: Generalizations — Theorems 4.4–4.15, Corollary 4.16 (`main.tex:768-1026`) | `Papers/arxiv_2110_10264/Generalizations.lean` | `IsPhiPrime`, `IsPhiPrimary`, `IsPhiRHyperideal`, `IsPhiPRHyperideal`, `IsPhiPure`, `IsPhiVNRegular`, `IsStronglyPhiRHyperideal`, `phiEmpty`, `phiZero`, `phiOne`, `phiPow`, `phiOmega`, `phiQuot`, `theorem_9_i`–`theorem_19`, `corollary_4`, plus counterexamples (`theorem_10_counterexample`, `theorem_19_counterexample`) |
