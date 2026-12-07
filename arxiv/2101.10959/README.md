# On the Two-Parameter Erdős–Falconer Distance Problem over Finite Fields (`arXiv:2101.10959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Clément Francois, Hossein Nassajian Mojarrad, Duc Hiep Pham, and Chun-Yen Shen**, *"On the two-parameter Erdős–Falconer distance problem over finite fields"*, `arXiv:2101.10959v1` (2021-01-26).

## Formalization Notes

The notes below record statement and intermediate-step clarifications identified while formalizing `main.tex` (`arXiv:2101.10959v1`, submitted 2021-01-26), together with the corresponding Lean counterexamples and amended formulations.

### 1. Odd-Characteristic Hypothesis in Theorems 1.1 and 1.2 (`main.tex` lines 92–98)

- **Compiled statement**: Theorems 1.1 and 1.2 state the two-parameter squared Euclidean distance bounds of Birklbauer and Iosevich (2017) for subsets $E \subseteq \mathbb{F}_q^d \times \mathbb{F}_q^d$ over an arbitrary finite field $\mathbb{F}_q$, without explicitly excluding characteristic $2$ (an assumption maintained in Iosevich–Rudnev 2007 and Birklbauer–Iosevich 2017).
- **Behavior in characteristic $2$**: Over any finite field $F$ of characteristic $2$, Frobenius additivity collapses the planar squared Euclidean distance to
  $$\|x - y\| = (x_1 - y_1)^2 + (x_2 - y_2)^2 = \bigl((x_1 + x_2) - (y_1 + y_2)\bigr)^2.$$
  Restricting $x_1 + x_2$ (and $y_1 + y_2$) to proper $\mathbb{F}_2$-linear subspaces of $\mathbb{F}_{2^k}$ confines $\Delta_{d, d}(E)$ to a subgroup image of vanishing density:
  - `Papers.arxiv_2101_10959.not_birklbauer_iosevich_surjective_char_two` (`Papers/arxiv_2101_10959/BirklbauerIosevich.lean`) constructs subsets $E \subseteq \mathbb{F}_{2^k}^2 \times \mathbb{F}_{2^k}^2$ of size $\frac{1}{2} q^4 \ge C q^{7/2}$ with $|\Delta_{2, 2}(E)| \le \frac{1}{2} q^2 < q^2$.
  - `Papers.arxiv_2101_10959.not_birklbauer_iosevich_planar_char_two` (`Papers/arxiv_2101_10959/BirklbauerIosevich.lean`) constructs subsets $E \subseteq \mathbb{F}_{2^{3 m}}^2 \times \mathbb{F}_{2^{3 m}}^2$ of size $|E| = q^{10/3}$ with $|\Delta_{2, 2}(E)| \le q^{4/3} = o(q^2)$.
- **Formalized statement**: Making `ringChar F ≠ 2` (and the ambient dimension hypothesis `2 ≤ d` from `main.tex` line 86 in Theorem 1.1) explicit yields `birklbauer_iosevich_twoParamEuclidDistSet_eq_univ`, `birklbauer_iosevich_card_twoParamEuclidDistSet_eq`, and `birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge` under standard Lean axioms.

### 2. Coprimality of Degree $s$ to the Field Characteristic in Lemma 2.1 and Theorem 1.3 (`main.tex` lines 120–122 and 102–109)

- **Compiled statement**: `main.tex` introduces $\|x - y\|_s = \sum_{i=1}^d a_i (x_i - y_i)^s$ for any integer $s \ge 2$ and nonzero weights $a_i \in \mathbb{F}_q^\times$, and states Lemma 2.1 (citing Vinh 2013, Theorem 2.3) and Theorem 1.3 without carrying over Vinh's hypothesis $\gcd(s, q) = 1$ (equivalently $\mathrm{char}(\mathbb{F}_q) \nmid s$, i.e., `(s : F) ≠ 0`).
- **Behavior when $\mathrm{char}(F) \mid s$**: When $s = p = \mathrm{char}(F) \ge 2$ and $a_i = 1$, Frobenius additivity gives $\sum_{i=1}^d (x_i - y_i)^p = (\sum_{i=1}^d x_i - \sum_{i=1}^d y_i)^p$. On the zero-sum hyperplane $H = \{x \in F^3 : x_1 + x_2 + x_3 = 0\} \subseteq F^3$ of size $|H| = q^2$, one has $|H||H| = q^{3 + 1}$ with $\Delta^p(H, H) = \{0\}$, and $E = H \times F^3 \subseteq F^3 \times F^3$ has size $|E| = q^5 = q^{(3 \cdot 3 + 1)/2}$ while $\Delta_{3, 3}^p(E) \subseteq \{0\} \times F$ has cardinality at most $q = o(q^2)$. This is formalized under standard Lean axioms in `Papers.arxiv_2101_10959.frob_hyperplane_twoParamGenDistSet_card_le`, `Papers.arxiv_2101_10959.not_exists_const_vinh_without_char_coprime`, and `Papers.arxiv_2101_10959.not_exists_const_twoParamGenDistSet_without_char_coprime` (`Papers/arxiv_2101_10959/GeneralizedDistances.lean`).
- **Formalized statement**: Including `(s : F) ≠ 0` alongside `2 ≤ s` restores Lemma 2.1 (`vinh_genDistSet_card_ge`, `exists_const_vinh_genDistSet_card_ge`) and Theorem 1.3 (`card_twoParamGenDistSet_ge`, `exists_const_card_twoParamGenDistSet_ge`) under standard Lean axioms.

### 3. Unrestricted vs. Nonzero-Distance Isosceles Triples in the Proof of Lemma 3.1 (`main.tex` lines 154–155)

- **Compiled proof step**: In the proof of Lemma 3.1, `main.tex` defines $T'$ on $Z = X \cup Y \subseteq \mathbb{F}_p^2$ as the count of all ordered triples $(a, b, c) \in Z^3$ satisfying $\|a - b\| = \|a - c\|$ (including zero squared Euclidean distance) and invokes Theorem 4 of Murphy–Petridis–Pham–Rudnev–Stevens (published as B. Murphy, G. Petridis, T. Pham, M. Rudnev, and S. Stevens, *J. London Math. Soc.* (2) 105 (2022), no. 1, 469–499, Theorem 4) for the upper bound
  $$T' \ll \frac{|Z|^3}{p} + p^{2/3}|Z|^{5/3} + p^{1/4}|Z|^2.$$
- **Behavior on isotropic lines when $p \equiv 1 \pmod 4$**: Theorem 4 of Murphy–Petridis–Pham–Rudnev–Stevens applies to *nonzero-distance* isosceles triples ($\|a - b\| = \|a - c\| \ne 0$). Whenever $-1$ is a quadratic residue modulo $p$, each isotropic line of slope $\pm i$ has $p^3$ zero-distance triples; taking $Z$ to be the union of $\lceil p^{1/4} \rceil$ parallel isotropic lines gives $p^{5/4} \le |Z| \le 2 p^{5/4}$ with $T' \ge \lceil p^{1/4} \rceil p^3 \asymp p^{13/4}$, whereas $|Z|^3 / p + p^{2/3}|Z|^{5/3} + p^{1/4}|Z|^2 \asymp p^{11/4}$. This refutation of the intermediate $T'$ display in the regime $p^{5/4} \le |Z| \le 2 p^{5/4}$ is proved under standard Lean axioms in `Papers.arxiv_2101_10959.not_exists_const_unrestrictedIsoscelesTriples_lemma_3_1_step` (`Papers/arxiv_2101_10959/PrimeFieldPlanar.lean`).
- **Impact on Lemma 3.1 and Theorem 1.4**: The compiled statements of Lemma 3.1 and Theorem 1.4 hold unconditionally for all primes $p$. Restricting the Cauchy–Schwarz counting chain to nonzero squared distances (`nonzeroDistPairs`, `nonzeroDistQuadruples`, `nonzeroBipartiteTriples`) and bounding zero-distance pairs in $X \times Y$ by $2 p |X|$ (`card_nonzeroDistPairs_ge`) recovers both `exists_const_card_euclidDistSet_prime_planar_ge` and `exists_const_card_twoParamEuclidDistSet_prime_planar_ge` without any congruence restriction on $p$.

## Source & Attribution

- **Title**: *On the two-parameter Erdős-Falconer distance problem over finite fields*
- **Author(s)**: Clément Francois, Hossein Nassajian Mojarrad, Duc Hiep Pham, Chun-Yen Shen
- **Copyright**: Copyright © 2021 Clément Francois, Hossein Nassajian Mojarrad, Duc Hiep Pham, Chun-Yen Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.10959v1 (`arXiv:2101.10959v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) above are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, and theorem of `main.tex` (`arXiv:2101.10959v1`) is formalized inside `namespace Papers.arxiv_2101_10959` across four modules under `Papers/arxiv_2101_10959/`:

- Two-parameter Euclidean and weighted degree-$s$ distance sets $\Delta_{d, d}(E)$ and $\Delta_{d, d}^s(E)$, coordinate slices $E_y$, heavy-slice averaging, and disjoint-fiber Cartesian lower bounds (`Papers/arxiv_2101_10959/Defs.lean`).
- Theorem 1.1 (Birklbauer–Iosevich 2017 two-parameter surjectivity $|\Delta_{d, d}(E)| = q^2$ for $|E| \gg q^{(3d + 1)/2}$, `ringChar F ≠ 2`, $d \ge 2$) and Theorem 1.2 (Birklbauer–Iosevich 2017 planar bound $|\Delta_{2, 2}(E)| \gg q^2$ for $|E| \gg q^{10/3}$, `ringChar F ≠ 2`), via Kloosterman/Salié sphere Fourier decay and planar circle-chord $L^4$ restriction (`Papers/arxiv_2101_10959/BirklbauerIosevich.lean`).
- Lemma 2.1 (Vinh 2013 Theorem 2.3 polynomial distance bound $|\Delta^s(X, Y)| \gg q$ for $|X||Y| \gg q^{d + 1}$, $s \ge 2$, `(s : F) ≠ 0`) via the Bombieri–Weil binomial character-sum bound over rational function fields, and Theorem 1.3 ($|\Delta_{d, d}^s(E)| \gg q^2$ for $|E| \gg q^{(3d + 1)/2}$, $s \ge 2$, `(s : F) ≠ 0`) (`Papers/arxiv_2101_10959/GeneralizedDistances.lean`).
- Lemma 3.1 ($|\Delta(X, Y)| \gg p$ for $X, Y \subseteq \mathbb{F}_p^2$ with $|X|, |Y| \gg p^{5/4}$), Theorem 1.4 ($|\Delta_{2, 2}(E)| \gg p^2$ for $E \subseteq \mathbb{F}_p^2 \times \mathbb{F}_p^2$ with $|E| \gg p^{13/4}$), all Section 3 Cauchy–Schwarz intermediate inequalities, zero-distance pair bounds, concrete finite-field witnesses, and counterexamples documenting omitted characteristic and nonzero-distance hypotheses (`Papers/arxiv_2101_10959/PrimeFieldPlanar.lean`, [Formalization Notes](#formalization-notes)).

## Module & Declaration Map

| Source item (`main.tex`) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Two-parameter distance sets $\Delta_{d, d}(E)$, $\Delta_{d, d}^s(E)$ & Section 2 slice averaging (`lines 88–105, 124–144`) | `Papers/arxiv_2101_10959/Defs.lean` | `twoParamEuclidDistSet`, `twoParamGenDistSet`, `sndSlice`, `fstSlice`, `heavySndSlices`, `heavyFstSlices`, `card_heavySndSlices_ge`, `card_twoParamGenDistSet_ge_mul_of_sndSlice_bound`, `card_twoParamEuclidDistSet_ge_mul_of_sndSlice_bound` |
| Theorem 1.1 (`lines 92–94`) & char-2 counterexample | `Papers/arxiv_2101_10959/BirklbauerIosevich.lean` | `birklbauer_iosevich_twoParamEuclidDistSet_eq_univ`, `birklbauer_iosevich_card_twoParamEuclidDistSet_eq`, `exists_const_birklbauer_iosevich_card_twoParamEuclidDistSet_eq`, `not_birklbauer_iosevich_surjective_char_two` |
| Theorem 1.2 (`lines 96–98`) & char-2 counterexample | `Papers/arxiv_2101_10959/BirklbauerIosevich.lean` | `birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge`, `exists_const_birklbauer_iosevich_card_twoParamEuclidDistSet_planar_ge`, `not_birklbauer_iosevich_planar_char_two` |
| Lemma 2.1 (`lines 120–122`) & char-coprime counterexample | `Papers/arxiv_2101_10959/GeneralizedDistances.lean` | `vinh_genDistSet_card_ge`, `exists_const_vinh_genDistSet_card_ge`, `not_exists_const_vinh_without_char_coprime` |
| Theorem 1.3 (`lines 107–109, 123–144`) & char-coprime counterexamples | `Papers/arxiv_2101_10959/GeneralizedDistances.lean` | `card_twoParamGenDistSet_ge`, `exists_const_card_twoParamGenDistSet_ge`, `frob_hyperplane_twoParamGenDistSet_card_le`, `not_exists_const_twoParamGenDistSet_without_char_coprime` |
| Section 3 Cauchy–Schwarz chain & isotropic-line counterexample (`lines 151–161`) | `Papers/arxiv_2101_10959/PrimeFieldPlanar.lean` | `nonzeroDistPairs`, `nonzeroDistQuadruples`, `nonzeroBipartiteTriples`, `card_nonzeroDistPairs_sq_le_card_euclidDistSet_mul_quadruples`, `card_nonzeroDistQuadruples_le_card_mul_triples`, `card_nonzeroBipartiteTriples_le_nonzeroIsoscelesTriples_union`, `card_nonzeroDistPairs_ge`, `not_exists_const_unrestrictedIsoscelesTriples_lemma_3_1_step` |
| Lemma 3.1 (`lines 147–162`) | `Papers/arxiv_2101_10959/PrimeFieldPlanar.lean` | `exists_const_card_euclidDistSet_prime_planar_ge`, `exists_const_card_euclidDistSet_zmod_planar_ge` |
| Theorem 1.4 (`lines 113–115, 146`) | `Papers/arxiv_2101_10959/PrimeFieldPlanar.lean` | `exists_const_card_twoParamEuclidDistSet_prime_planar_ge`, `exists_const_card_twoParamEuclidDistSet_zmod_planar_ge` |

Reusable finite-field distance, sphere-Fourier, polynomial-character-sum, and planar isosceles-triple foundations live in `PaperLib/Combinatorics/FiniteFieldIncidence/{GeneralizedDistance,IsoscelesTriples,PolynomialDistance,EuclideanDistance}.lean` and `PaperLib/Combinatorics/Additive/FiniteFieldIncidence/IsoscelesPillar.lean`.
