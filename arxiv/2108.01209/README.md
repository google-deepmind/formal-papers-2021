# `arXiv:2108.01209` — On $(1,C_4)$ One-Factorization and Two Orthogonal $(2,C_4)$ One-Factorizations of Complete Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adrián Vázquez-Ávila, *On ($1,C_4$) one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs* (`arXiv:2108.01209v1`, 2021-08-02), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2108_01209`. Two key compiled claims in Section 3—Lemma 3.2 and Theorem 1.5 (restated as Theorem 3.3)—do not hold as stated under all standing and local hypotheses and are formally disproved below; Lemma 2.6, Theorem 1.4 (restated as Theorem 2.7), Lemma 3.1, and a Section 2 remark fail in their literal statements and are both refuted and proved in sharp amended form, while all remaining compiled results (including Corollary 3.4 unconditionally for all $q \equiv 11 \pmod{24}$) are formally proved.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2108_01209.lean` | Root export umbrella for all paper modules |
| `Papers/arxiv_2108_01209/Defs.lean` | Orthogonal, $(l, C_k)$, $C_k$-free, and uniform $1$-factorizations; group starters, strong starters, negation, orthogonality, induced $1$-factorizations, and Theorem 1.1 |
| `Papers/arxiv_2108_01209/HortonStarters.lean` | Quadratic residues/non-residues, Horton strong starters $S_\beta$ (Proposition 1.2, Theorem 1.3), Mullin–Nemeth starters, uniformity (Theorem 2.1), and quadratic cyclotomic numbers (Remark 1) |
| `Papers/arxiv_2108_01209/ResidueObstructions.lean` | Quadratic reciprocity special values, Lemma 2.3, cubic root criterion (`main.tex:165`), and Stepanov / character-sum nonemptiness of $M_1, M_2, M_3$ for $q \equiv 11 \pmod{24}, q \ge 59$ plus emptiness at $q = 11$ (amended Lemma 2.6) |
| `Papers/arxiv_2108_01209/FourCycleCriterion.lean` | Alternating $4$-cycle counting criterion for unions of two $1$-factors and Lemma 2.2 |
| `Papers/arxiv_2108_01209/OneC4Factorization.lean` | Theorem 2.4, Example 1 ($q = 19, \beta = 8$), Lemma 2.5, Example 2 ($q = 59, \beta = 32$), and amended Theorem 1.4 and Theorem 2.7 ($q \ge 59$) |
| `Papers/arxiv_2108_01209/ElevenObstruction.lean` | Complete kernel-verified proof that $K_{12}$ admits no $(1, C_4)$ $1$-factorization and refutation of literal Theorem 1.4 and Theorem 2.7 |
| `Papers/arxiv_2108_01209/OrthogonalTwoC4.lean` | Amended Lemma 3.1, diagonal obstruction for all Horton pairs, and exact $C_4$-count classification on $M_2$ (all `0`) and $M_3$ (`2` vs `0`) |
| `Papers/arxiv_2108_01209/OrthogonalDisproofs.lean` | Disproofs of literal Lemma 3.1, Lemma 3.2, Theorem 1.5, and Theorem 3.3, $K_{12}$ orthogonal $(2, C_4)$ impossibility, and unconditional Corollary 3.4 |

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2108_01209.*`) | Status |
|---|---|---|
| Theorem 1.1 (`main.tex:103`) | `IsStrongStarter.areOrthogonalStarters_negStarter` | Proved |
| Proposition 1.2 (`main.tex:111`) | `hortonStarter_isStrongStarter` | Proved |
| Theorem 1.3 (`main.tex:119`) | `hortonStarter_orthogonal` | Proved |
| Theorem 1.4 (`main.tex:125`) | `not_theorem_main_1_literal`, `exists_isLCkOneFactorization_one_four`, `exists_isLCkOneFactorization_one_four_of_ne_eleven` | Refuted at $q = 11$; adjusted formulation proved for $q \ge 59$ |
| Theorem 1.5 (`main.tex:129`) | `not_theorem_main_2_literal`, `not_exists_areOrthogonalLCkOneFactorizations_two_four_twelve`, `not_areOrthogonalLCkOneFactorizations_two_four_horton` | Refuted |
| Mullin–Nemeth starter (`main.tex:138`) | `mullinNemethStarter_eq_hortonStarter`, `mullinNemethStarter_isStrongStarter` | Proved |
| Theorem 2.1 (`main.tex:142`) | `hortonFactor_union_iso`, `hortonFactor_isUniform` | Proved |
| Lemma 2.2 (`main.tex:147`) | `hortonFactor_has_c4_at_infty_iff` | Proved (sharp iff) |
| Lemma 2.3 (`main.tex:158`) | `sq_sub_add_one_ne_zero_of_card_mod_twelve_eq_eleven` | Proved |
| Section 2 remark (`main.tex:165`) | `not_exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_one`, `exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_seven` | Refuted for $q \equiv 1 \pmod{12}$; adjusted formulation proved for $q \equiv 7 \pmod{12}$ |
| Theorem 2.4 (`main.tex:167`) | `hortonFactor_isLCk_one_four_of_cubic` | Proved |
| Example 1 (`main.tex:215`) | `example_nineteen_isLCk_one_four`, `example_nineteen_unique_c4_verts` | Proved |
| Lemma 2.5 (`main.tex:220`) | `hortonFactor_isLCk_one_four_of_mem_hortonM1Set` | Proved |
| Example 2 (`main.tex:270`) | `example_fifty_nine_isLCk_one_four`, `example_fifty_nine_unique_c4_verts` | Proved |
| Remark 1 (`main.tex:274`) | `quadCyclotomicNumber_mod_four_eq_three`, `quadCyclotomicNumber_mod_four_eq_one` | Proved |
| Lemma 2.6 (`main.tex:282`) | `hortonM1Set_zmod_eleven_eq_empty`, `hortonM1Set_nonempty`, `hortonM1Set_nonempty_iff_card_ne_eleven` | Refuted at $q = 11$; sharp iff proved for $q \ne 11$ |
| Theorem 2.7 (`main.tex:292`) | `not_theorem_main_1_literal`, `exists_isLCkOneFactorization_one_four`, `exists_isLCkOneFactorization_one_four_of_ne_eleven` | Refuted at $q = 11$; adjusted formulation proved for $q \ge 59$ |
| Lemma 3.1 (`main.tex:302`) | `not_lemma_beta_betamedios_orto_literal`, `hortonOrth_has_c4_at_infty_iff`, `hortonOrth_no_c4_at_infty` | Literal typo refuted; adjusted formulation proved |
| Lemma 3.2 (`main.tex:312`) | `not_lemma_final_2_literal`, `hortonOrth_isLCk_zero_four_of_mem_hortonM2Set`, `hortonOrth_copyCount_of_mem_hortonM3Set` | Refuted; exact counts proved on $M_2$ and $M_3$ |
| Theorem 3.3 (`main.tex:358`) | `not_theorem_main_2_literal`, `not_exists_areOrthogonalLCkOneFactorizations_two_four_twelve`, `not_areOrthogonalLCkOneFactorizations_two_four_horton` | Refuted |
| Corollary 3.4 (`main.tex:368`) | `exists_orthogonal_atMost_two_c4`, `exists_orthogonal_atMost_two_c4_attained` | Proved unconditionally for all $q \equiv 11 \pmod{24}$ |

## Formalization Notes

Source: Adrián Vázquez-Ávila, *On ($1,C_4$) one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs*, `arXiv:2108.01209v1` (2021-08-02), `main.tex`.

All disproofs and non-vacuity witnesses below are proved in `namespace Papers.arxiv_2108_01209` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 2.6 (`main.tex:282–288`), Theorem 1.4 (`main.tex:125–127`), and Theorem 2.7 (`main.tex:292–294`)

- **Compiled claim**: For every odd prime power $q \equiv 3 \pmod{8}$ with $q \equiv -1 \pmod{12}$ (equivalently $q \equiv 11 \pmod{24}$), the parameter set
  $$M = \{\beta \in \mathrm{NQR}(q) \setminus \{-1\} : \beta - 1 \in \mathrm{NQR}(q),\; \beta^2 + 1 \in \mathrm{QR}(q)\}$$
  is nonempty (Lemma 2.6), and there exists a $(1, C_4)$ $1$-factorization of $K_{q+1}$ (Theorem 1.4 and its Section 2 restatement Theorem 2.7).
- **Note**: Both statements fail at the smallest qualifying prime power $q = 11$ ($11 \equiv 3 \pmod{8}$ and $11 \equiv -1 \pmod{12}$):
  1. Over $\mathbb{F}_{11}$, the set $M$ is empty: checking all $\beta \in \mathrm{NQR}(11) \setminus \{-1\} = \{2, 6, 7, 8\}$ yields no element with both $\beta - 1 \in \mathrm{NQR}(11)$ and $\beta^2 + 1 \in \mathrm{QR}(11)$. In the paper's proof (`main.tex:286–288`), the final step conflates $(\alpha^2 - 1)(\alpha^2 + 1) = \alpha^4 - 1$ with $\alpha^4 + 1$.
  2. More strongly, the complete graph $K_{12}$ admits no $(1, C_4)$ $1$-factorization whatsoever (not merely none from Horton starters).
- **Formal disproofs & non-vacuity**:
  - `Papers.arxiv_2108_01209.zmod_eleven_satisfies_main_1_hypotheses` (`ElevenObstruction.lean`): confirms `ZMod 11` satisfies $|F| \equiv 3 \pmod{8}$ and $|F| \equiv 11 \pmod{12}$.
  - `Papers.arxiv_2108_01209.hortonM1Set_zmod_eleven_eq_empty` (`ResidueObstructions.lean`): $M(\mathbb{F}_{11}) = \emptyset$.
  - `Papers.arxiv_2108_01209.not_exists_isLCkOneFactorization_one_four_twelve` and `Papers.arxiv_2108_01209.not_exists_isLCkOneFactorization_one_four_eleven` (`ElevenObstruction.lean`): no $(1, C_4)$ $1$-factorization of $K_{12}$ exists over any finite index type.
  - `Papers.arxiv_2108_01209.not_theorem_main_1_literal` (`ElevenObstruction.lean`): formal refutation of literal Theorem 1.4 and Theorem 2.7.
- **Formalization**: Since $35$ is not a prime power, the next prime power $q \equiv 11 \pmod{24}$ is $q = 59$. Using Stepanov's method for quadratic character sums ($q \ge 445$) together with explicit witnesses for the prime powers $59 \le q < 445$, Lemma 2.6, Theorem 1.4, and Theorem 2.7 hold sharply for all $q \equiv 11 \pmod{24}$ with $q \ge 59$ (equivalently $q \ne 11$):
  - `Papers.arxiv_2108_01209.hortonM1Set_nonempty` and `Papers.arxiv_2108_01209.hortonM1Set_nonempty_iff_card_ne_eleven` (`ResidueObstructions.lean`).
  - `Papers.arxiv_2108_01209.exists_isLCkOneFactorization_one_four` and `Papers.arxiv_2108_01209.exists_isLCkOneFactorization_one_four_of_ne_eleven` (`OneC4Factorization.lean`).

---

### 2. Lemma 3.2 (`main.tex:312–356`) — Refuted

- **Compiled claim**: Let $q \equiv 3 \pmod{8}$ be an odd prime power with $q \equiv -1 \pmod{12}$ and $\beta \in \mathrm{NQR}(q) \setminus \{-1, 2, 2^{-1}\}$ satisfy $\beta + 1, \beta - 1 \in \mathrm{NQR}(q)$ and $\beta^2 + 1 \in \mathrm{QR}(q)$. Then the pair of orthogonal $1$-factorizations generated by $S_\beta$ and $-S_\beta$ is $(2, C_4)$ (every mixed union $F_g \cup G_h$ contains exactly two $4$-cycles).
- **Note**: The statement is false for **every** qualifying $(F, \beta)$ (for example $F = \mathbb{F}_{59}$, $\beta = 32$), for two independent reasons:
  1. **Diagonal obstruction**: For every finite field $F$ with $|F| \equiv 3 \pmod{4}$ ($|F| \ne 3$), every $\beta \in \mathrm{NQR}(F) \setminus \{-1\}$, and every $g \in F$, the diagonal mixed union $F_g \cup G_g$ is always $C_4$-free (`0` copies of $C_4$). In particular, no Horton pair $(S_\beta, -S_\beta)$ ever forms an orthogonal $(l, C_4)$ pair for any $l > 0$.
  2. **Sign inversion on the parameter set**: On the exact parameter set $M_2 = \{\beta \in \mathrm{NQR}(F) \setminus \{-1, 2, 2^{-1}\} : \beta - 1 \in \mathrm{NQR}(F),\; \beta + 1 \in \mathrm{NQR}(F),\; \beta^2 + 1 \in \mathrm{QR}(F)\}$ of Lemma 3.2, every off-diagonal union $F_g \cup G_h$ is also $C_4$-free; thus $(S_\beta, -S_\beta)$ is actually orthogonal $(0, C_4)$ ($C_4$-free), not $(2, C_4)$. By contrast, on the companion set $M_3$ where $\beta - 1 \in \mathrm{QR}(F)$, $\beta + 1 \in \mathrm{NQR}(F)$, and $\beta^2 + 1 \in \mathrm{QR}(F)$, each mixed union $F_g \cup G_h$ has `2` copies of $C_4$ when $h - g \in \mathrm{QR}(F)$ and `0` copies when $h - g \in \mathrm{NQR}(F)$ or $h = g$.
- **Formal disproofs & exact classification**:
  - `Papers.arxiv_2108_01209.lemma_final_2_hypotheses_nonvacuous` (`OrthogonalDisproofs.lean`): non-vacuity witness (`ZMod 59`, $\beta = 32$).
  - `Papers.arxiv_2108_01209.not_lemma_final_2_literal` (`OrthogonalDisproofs.lean`): formal refutation of Lemma 3.2 under all standing and local hypotheses.
  - `Papers.arxiv_2108_01209.hortonOrth_copyCount_self_eq_zero` and `Papers.arxiv_2108_01209.not_areOrthogonalLCkOneFactorizations_two_four_horton` (`OrthogonalTwoC4.lean`): diagonal obstruction and impossibility for all Horton pairs $(S_\beta, -S_\beta)$ and all $l > 0$.
  - `Papers.arxiv_2108_01209.hortonOrth_isLCk_zero_four_of_mem_hortonM2Set` (`OrthogonalTwoC4.lean`): exact $(0, C_4)$ classification on $M_2$.
  - `Papers.arxiv_2108_01209.hortonOrth_copyCount_of_mem_hortonM3Set` and `Papers.arxiv_2108_01209.hortonFactor_isCkFree_of_mem_hortonM3Set` (`OrthogonalTwoC4.lean`): exact $2$-vs-$0$ classification on $M_3$.

---

### 3. Theorem 1.5 (`main.tex:129–131`) and Theorem 3.3 (`main.tex:358–364`) — Refuted

- **Compiled claim**: For every odd prime power $q \equiv 3 \pmod{8}$ with $q \equiv -1 \pmod{12}$, there exists a pair of orthogonal $(2, C_4)$ $1$-factorizations of $K_{q+1}$ (Theorem 1.5 and its Section 3 restatement Theorem 3.3).
- **Note**:
  1. **Universal refutation at $q = 11$ ($K_{12}$)**: No pair of orthogonal $(2, C_4)$ $1$-factorizations of $K_{12}$ exists at all. In any pair of orthogonal $1$-factorizations $(\mathcal{F}, \mathcal{G})$ of $K_{12}$, picking $F_i \in \mathcal{F}$ and $G_j \in \mathcal{G}$ sharing an edge $e = \{0, v\}$ leaves $12 - 2 = 10$ remaining vertices; two vertex-disjoint $4$-cycles in $F_i \cup G_j$ consume $8$ vertices, forcing the remaining $2$ vertices to form a second shared edge in $F_i \cap G_j$, contradicting $|F_i \cap G_j| \le 1$.
  2. **Failure of the paper's proof for all $q$**: The proof (`main.tex:362–364`) relies on Lemma 3.2 and nonemptiness of $M_2$ (which is empty at $q = 11$ by `hortonM2Set_zmod_eleven_eq_empty`, and for all $q \ge 59$ produces orthogonal $(0, C_4)$ pairs rather than $(2, C_4)$ pairs, with no Horton pair $(S_\beta, -S_\beta)$ ever achieving $(2, C_4)$ by `not_areOrthogonalLCkOneFactorizations_two_four_horton`).
- **Formal disproofs & non-vacuity**:
  - `Papers.arxiv_2108_01209.theorem_main_2_hypotheses_nonvacuous` (`OrthogonalDisproofs.lean`): non-vacuity witness (`ZMod 11`).
  - `Papers.arxiv_2108_01209.not_exists_areOrthogonalLCkOneFactorizations_two_four_twelve` and `Papers.arxiv_2108_01209.not_exists_areOrthogonalLCkOneFactorizations_two_four_eleven` (`OrthogonalDisproofs.lean`): universal impossibility on $K_{12}$.
  - `Papers.arxiv_2108_01209.not_theorem_main_2_literal` (`OrthogonalDisproofs.lean`): formal refutation of Theorem 1.5 and Theorem 3.3.
- **Note on Corollary 3.4 (`main.tex:368–370`)**: Although the paper states Corollary 3.4 as a consequence of Theorem 2.7 and Theorem 3.3, Corollary 3.4 itself holds **unconditionally** for every finite field $F$ with $|F| \equiv 3 \pmod{8}$ and $|F| \equiv 11 \pmod{12}$ (including $q = 11$), and is proved directly via an explicit $C_4$-free orthogonal Horton pair at $q = 11$ and via $M_3$ (attaining exact maximum $2$) for $q \ge 59$: `Papers.arxiv_2108_01209.exists_orthogonal_atMost_two_c4` and `Papers.arxiv_2108_01209.exists_orthogonal_atMost_two_c4_attained` (`OrthogonalDisproofs.lean`).

---

### 4. Lemma 3.1 (`main.tex:302–304`)

- **Compiled claim**: States that for $q \equiv 3 \pmod{8}$ and $\beta \in \mathrm{NQR}(q) \setminus \{-1, 2, 2^{-1}\}$, the orthogonal pair $(S_\beta, -S_\beta)$ "doesn't include a cycle of length four, $C_4$, with $\infty \notin V(C_4)$."
- **Note**: Sign typo ($\infty \notin V(C_4)$ instead of $\infty \in V(C_4)$). The proof (`main.tex:309`) establishes absence of $4$-cycles *containing* $\infty$, whereas $4$-cycles *avoiding* $\infty$ do occur (for example over $\mathbb{F}_{59}$ with $\beta = 54 \in M_3(\mathbb{F}_{59})$).
- **Formal disproof & adjusted formulation**:
  - `Papers.arxiv_2108_01209.not_lemma_beta_betamedios_orto_literal` (`OrthogonalDisproofs.lean`): disproof of the literal $\infty \notin V(C_4)$ statement.
  - `Papers.arxiv_2108_01209.hortonOrth_has_c4_at_infty_iff` and `Papers.arxiv_2108_01209.hortonOrth_no_c4_at_infty` (`OrthogonalTwoC4.lean`): sharp iff characterization ($\exists g, h, C$ with $\infty \in V(C)$ iff $\beta = 2$ or $\beta = 2^{-1}$) and intended Lemma 3.1.

---

### 5. Section 2 Remark Before Theorem 2.4 (`main.tex:165`)

- **Compiled claim**: "It is not hard to check that, if $q \equiv 1 \pmod{3}$ is an odd prime power with $q \ge 7$, then there exist $\beta \in \mathrm{NQR}(q) \setminus \{-1\}$ such that $\beta^2 - \beta + 1 = 0$."
- **Note**: Omits the standing congruence $q \equiv 3 \pmod{4}$. When $q \equiv 1 \pmod{12}$ (for example $q = 13$), $3 \in \mathrm{QR}(q)$ and $(\beta + 1)^2 = 3\beta$ forces every root $\beta$ of $\beta^2 - \beta + 1 = 0$ to be a quadratic residue, so no such $\beta \in \mathrm{NQR}(q)$ exists.
- **Formal counterexample & adjusted formulation**:
  - `Papers.arxiv_2108_01209.not_exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_one` (`ResidueObstructions.lean`): refutation for all $q \equiv 1 \pmod{12}$ (instantiated at `ZMod 13`).
  - `Papers.arxiv_2108_01209.exists_nonSquare_sq_sub_add_one_eq_zero` and `Papers.arxiv_2108_01209.exists_nonSquare_sq_sub_add_one_eq_zero_of_card_mod_twelve_eq_seven` (`ResidueObstructions.lean`): adjusted formulation for all $q \equiv 7 \pmod{12}$ ($q \equiv 3 \pmod{4}$ and $q \equiv 1 \pmod{3}$).

---

### 6. Example 2 Prose Equation (`main.tex:271`)

- **Compiled prose**: States that for $q = 59$, $i = 4$, $\beta = 32$, "$a = 36 \in QR(59)$ is such that $2i = a(\beta - 1)$."
- **Note**: Minor sign typo in the prose explanation: $36 \cdot (32 - 1) \equiv 54 \ne 8 \pmod{59}$, whereas $36 \cdot (32 + 1) \equiv 8 = 2i \pmod{59}$ (matching Case (i) of Lemma 2.5, $2i = a(\beta + 1)$). The claimed conclusion—that $S_{32}$ induces a $(1, C_4)$ $1$-factorization of $K_{60}$ whose unique $4$-cycle in $F_0 \cup F_4$ has vertex set $\{5, 31, 36, 42\}$—is correct and formally proved in `Papers.arxiv_2108_01209.example_fifty_nine_isLCk_one_four` and `Papers.arxiv_2108_01209.example_fifty_nine_unique_c4_verts` (`OneC4Factorization.lean`).

## Source & Attribution

- **Title**: *On ($1,C_4$) one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs*
- **Author(s)**: Adrián Vázquez-Ávila
- **Copyright**: Copyright © 2021 Adrián Vázquez-Ávila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01209 (`arXiv:2108.01209v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
