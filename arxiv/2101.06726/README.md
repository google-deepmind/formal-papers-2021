# `arXiv:2101.06726v1` — A Construction for Bipartite Turán Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> **Ivan Livinsky**, *A construction for bipartite Turán numbers*, `arXiv:2101.06726v1` (2021).

Every compiled definition, lemma, theorem, exact counting identity, and asymptotic bipartite Turán
formula in Sections 1–3 of `arXiv:2101.06726v1` is formalized unconditionally in Lean with standard
axioms (`0` `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses).

---

## Source & Attribution

- **Title**: *A construction for bipatite Tur\'an numbers*
- **Author(s)**: Ivan Livinsky
- **Copyright**: Copyright © 2021 Ivan Livinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06726 (`arXiv:2101.06726`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Mapping

- **Umbrella**: `Papers/arxiv_2101_06726.lean` (`Papers.arxiv_2101_06726`)
- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2101_06726`.

| Section in `arXiv:2101.06726v1` | Module (`Papers/arxiv_2101_06726/`) | Contents |
|:--- |:--- |:--- |
| Section 1 — Introduction (`lines 35–82`) | `FurediGraph.lean` | Quotient vertex set `Papers.arxiv_2101_06726.FurediVertex F H` on $(F \times F \setminus \{(0, 0)\}) / H$, bilinear adjacency $a x + b y \in H$ (`Papers.arxiv_2101_06726.furediSubgroupGraph`), canonical finite-field realization $G(q, t)$ (`Papers.arxiv_2101_06726.furediGraph`) and uniqueness up to graph isomorphism (`Papers.arxiv_2101_06726.nonempty_iso_furediGraph`), vertex count $(q^2 - 1) / t$, affine-line injectivity, vertex degrees ($q$ or $q - 1$), edge lower bound $\frac{1}{2 t}(q^2 - 1)(q - 1)$, and Theorem 1.1 ($K_{2, t + 1}$-freeness). |
| Section 2 — Construction for $K_{3, 3}$ (`lines 83–187`) | `ThreeByThree.lean` | Lemma 2.2 (``: at most $2$ solutions in $H \times H$ to $a x + b y = 1$ over $\mathrm{GF}(q^2)$ when $|H| = q + 1$, via reduction to a proper quadratic equation), Theorem 2.1 (``: $G(q^2, q + 1)$ is $K_{3, 3}$-free), vertex count $q^3 - q^2 + q - 1$, circle counts for $x^2 + y^2 = c$, Theorem 2.3 (exact edge counts $\frac{1}{2}(q^5 - q^4 + q^3 - 2 q^2 + 1)$ for odd $q$ and $\frac{1}{2}(q^5 - q^4 + q^3 - 2 q^2)$ for $q = 2^k$), and Theorem 2.4 (``: $G(q^2, t(q + 1))$ is $K_{3, 2 t^2 + 1}$-free for $t \mid q - 1$). |
| Section 3 — General case (`lines 195–272`) | `GeneralConstruction.lean` | Lemma 3.1 (``: Kollár–Rónyai–Szabó $r!$ bound for shifted norm systems $N(x + d_i) = c_i$ over $\mathrm{GF}(q^r)$), Theorem 3.2 (``: $G(q^{r - 1}, q^{r - 2} + \cdots + q + 1)$ is $K_{r, (r - 1)! + 1}$-free for $r \ge 2$), vertex count $(q^{r - 1} + 1)(q - 1)$ and edge lower bound $\frac{1}{2}(q^{2 r - 2} - 1)(q - 1)$, and Theorem 3.3 (``: $G(q^{r - 1}, t(q^{r - 2} + \cdots + q + 1))$ is $K_{r, t^{r - 1}(r - 1)! + 1}$-free for $r \ge 2$ and $t \mid q - 1$). |
| Sections 1–3 — Asymptotic Turán bounds (`lines 32, 168–171, 188–191, 252–255, 272–275`) | `TuranAsymptotics.lean` | Vertex-padding monotonicity of `SimpleGraph.extremalNumber` for $K_{s, t}$, primes $p \equiv 1 \pmod{t}$ in short multiplicative intervals via Dirichlet's density theorem and the prime ideal theorem over $\mathbb{Q}$, second-order edge expansion $\frac{1}{2} n^{5/3} + \frac{1}{3} n^{4/3} + \mathrm{O}(n)$ for $G(q^2, q + 1)$, the exact Brown–Füredi formula $\mathrm{ex}(n, K_{3, 3}) = \frac{1}{2} n^{5/3}(1 + o(1))$ (combining $G(p^2, p + 1)$ with Füredi's 1996 Zarankiewicz upper bound), and the asymptotic lower bounds for $\mathrm{ex}(n, K_{2, t + 1})$, $\mathrm{ex}(n, K_{3, 2 t^2 + 1})$, $\mathrm{ex}(n, K_{r, (r - 1)! + 1})$, and $\mathrm{ex}(n, K_{r, t^{r - 1}(r - 1)! + 1})$. |

Supporting domain-general prerequisites proved under standard Lean axioms live in:
- `PaperLib.FieldTheory.Finite.NormSystem`: Segre cube homogeneous ideals, Hilbert function
  $(t + 1)^r$ and projective degree $r!$, the multilinear Segre Bézout theorem over arbitrary
  fields, and Kollár–Rónyai–Szabó norm-system bounds over finite fields.
- `PaperLib.Combinatorics.ExtremalGraphTheory.FurediZarankiewicz`: Füredi's 1996
  dependent-neighborhood upper bound $z(m, m; 3, t) \le (t - 2)^{1/3} m^{5/3} + 2 m^{4/3} + m$ and
  $\mathrm{ex}(n, K_{3, 3}) \le \frac{1}{2} n^{5/3} + n^{4/3} + \frac{1}{2} n$.

---

## Source Correspondence Table (`main.tex`, `arXiv:2101.06726v1`)

All paper declarations below are in `namespace Papers.arxiv_2101_06726`.

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2101_06726` | Module |
|:--- |:--- |:--- |
| Definition of $V(G(q, t))$ and adjacency $a x + b y \in H$ (`lines 38–48`) | `furediSetoid`, `FurediVertex`, `memUnitsSubgroup`, `furediSubgroupGraph`, `furediGraph`, `nonempty_iso_furediGraph` | `FurediGraph.lean` |
| Vertex count $(q^2 - 1) / t$, line size $q$, degrees $q$ or $q - 1$, edge bound $\frac{1}{2 t}(q^2 - 1)(q - 1)$ (`lines 43–53, 155`) | `card_furediQTVertex`, `card_furediAffineLine`, `injOn_mk_furediAffineLine`, `degree_furediSubgroupGraph_mk_eq_card_sub_one_iff`, `degree_furediGraph_eq_or`, `div_le_card_edgeFinset_furediGraph` | `FurediGraph.lean` |
| Theorem 1.1 (``, `lines 55–79`) | `det_ne_zero_of_common_furediRawAdj`, `injOn_commonRawAdjRatio`, `free_completeBipartiteGraph_two_furediSubgroupGraph`, `free_completeBipartiteGraph_two_furediGraph` | `FurediGraph.lean` |
| Asymptotic lower bound for $\mathrm{ex}(n, K_{2, t + 1})$ (`line 32`) | `eventually_le_extremalNumber_completeBipartiteGraph_two`, `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_two` | `TuranAsymptotics.lean` |
| Theorem 2.1 (``, `lines 86–88, 114–141`) | `natCard_commonRawAdj_three_le_two`, `free_completeBipartiteGraph_three_three_furediSubgroupGraph`, `free_completeBipartiteGraph_three_three_furediGraph_sq` | `ThreeByThree.lean` |
| Lemma 2.2 (``, `lines 91–112`) | `quadratic_eq_zero_of_memUnitsSubgroup_add_eq_one`, `natCard_subgroup_prod_add_eq_one_le_two`, `ncard_memUnitsSubgroup_add_eq_one_le_two`, `card_filter_memUnitsSubgroup_add_eq_one_le_two` | `ThreeByThree.lean` |
| Vertex count $\|V(G(q^2, q + 1))\| = (q^2 + 1)(q - 1) = q^3 - q^2 + q - 1$ (`line 142`) | `card_furediQTVertex_sq_mul_sub`, `card_furediQTVertex_sq` | `ThreeByThree.lean` |
| Theorem 2.3 (exact edge counts of $G(q^2, q + 1)$ for odd $q$ and $q = 2^k$, `lines 143–166`) | `isPrimePow_even_iff_exists_two_pow`, `card_edgeFinset_furediGraph_sq_of_odd`, `cast_card_edgeFinset_furediGraph_sq_of_odd`, `card_edgeFinset_furediGraph_sq_of_exists_two_pow`, `cast_card_edgeFinset_furediGraph_sq_of_exists_two_pow`, `card_edgeFinset_furediGraph_two_pow_sq` | `ThreeByThree.lean` |
| Second-order edge expansion $\frac{1}{2} n^{5/3} + \frac{1}{3} n^{4/3} + \mathrm{O}(n)$ (`line 168`) | `abs_card_edgeFinset_furediGraph_sq_sub_rpow_le`, `isBigO_card_edgeFinset_furediGraph_sq_sub_rpow` | `TuranAsymptotics.lean` |
| Asymptotic formula $\mathrm{ex}(n, K_{3, 3}) = \frac{1}{2} n^{5/3}(1 + o(1))$ (`lines 168–171`) | `tendsto_extremalNumber_completeBipartiteGraph_three_three_div_rpow`, `tendsto_extremalNumber_completeBipartiteGraph_three_three_div_half_rpow`, `isEquivalent_extremalNumber_completeBipartiteGraph_three_three`, `exists_isLittleO_one_extremalNumber_completeBipartiteGraph_three_three_eq` | `TuranAsymptotics.lean` |
| Theorem 2.4 (``, `lines 173–186`) | `ncard_memUnitsSubgroup_add_eq_one_le_two_mul_sq`, `free_completeBipartiteGraph_three_two_mul_sq_furediSubgroupGraph`, `free_completeBipartiteGraph_three_two_mul_sq_furediGraph` | `ThreeByThree.lean` |
| Asymptotic lower bound $\mathrm{ex}(n, K_{3, 2 t^2 + 1}) \ge \frac{1}{2} t^{2/3} n^{5/3}(1 + o(1))$ (`lines 188–191`) | `eventually_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`, `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq` | `TuranAsymptotics.lean` |
| Lemma 3.1 (``, `lines 198–211`) | `ncard_norm_add_eq_le_factorial`, `card_filter_norm_add_eq_le_factorial`, `ncard_pow_geomSum_add_eq_galoisFieldOfPrimePow_le_factorial`, `card_filter_pow_geomSum_add_eq_galoisFieldOfPrimePow_le_factorial` | `GeneralConstruction.lean` |
| Theorem 3.2 (``, `lines 215–251`) | `natCard_commonRawAdj_le_factorial`, `free_completeBipartiteGraph_factorial_furediSubgroupGraph`, `free_completeBipartiteGraph_factorial_furediGraph` | `GeneralConstruction.lean` |
| Vertex count $(q^{r - 1} + 1)(q - 1)$ and edge bound $\frac{1}{2}(q^{2 r - 2} - 1)(q - 1)$ (`line 252`) | `card_furediQTVertex_pow_geomSum`, `le_two_mul_card_edgeFinset_furediGraph_pow_geomSum`, `div_two_le_card_edgeFinset_furediGraph_pow_geomSum` | `GeneralConstruction.lean` |
| Asymptotic lower bound $\mathrm{ex}(n, K_{r, (r - 1)! + 1}) \ge \frac{1}{2} n^{2 - 1/r}(1 + o(1))$ (`lines 252–255`) | `eventually_le_extremalNumber_completeBipartiteGraph_factorial`, `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_factorial` | `TuranAsymptotics.lean` |
| Theorem 3.3 (``, `lines 258–271`) | `natCard_commonRawAdj_le_pow_mul_factorial`, `free_completeBipartiteGraph_pow_mul_factorial_furediSubgroupGraph`, `free_completeBipartiteGraph_pow_mul_factorial_furediGraph` | `GeneralConstruction.lean` |
| Asymptotic lower bound $\mathrm{ex}(n, K_{r, t^{r - 1}(r - 1)! + 1}) \ge \frac{1}{2} t^{(r - 1)/r} n^{2 - 1/r}(1 + o(1))$ (`lines 272–275`) | `eventually_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`, `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial` | `TuranAsymptotics.lean` |
