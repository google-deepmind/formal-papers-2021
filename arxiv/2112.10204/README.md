# New Fixed Figure Results with the Notion of $k$-Ellipse (`arXiv:2112.10204v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nihal Taş, Hülya Aytimur, and Şaban Güvenç, *New Fixed Figure Results with the Notion of $k$-Ellipse* (`arXiv:2112.10204v1`; *Mathematica Moravica*, vol. 27, no. 1, pp. 37–52, Jan. 2023).

## Formalization Notes

Notes on mathematical statements and typographic slips identified while formalizing Nihal Taş, Hülya Aytimur, and Şaban Güvenç, *New Fixed Figure Results with the Notion of $k$-Ellipse*, `arXiv:2112.10204v1` (`fixed_k-ellipse.tex`).

### 1. Uniqueness Boundary in Theorems 2.1–2.4 (`fixed_k-ellipse.tex`, lines 477–498, 725–744, 830–842, 913–960)

- **Source statement**: Theorems 2.1, 2.2, 2.3, and 2.4 conclude that $E[x_1, \dots, x_k; r]$ is a unique fixed $k$-ellipse of $T$.
- **Mathematical observation**: Conditions $(E_k 3)$, $(E_k' 3)$, and $(E_k''' 4)$ bound $d(Tx, Ty)$ only for $x \in E[x_1, \dots, x_k; r]$ and $y \in X \setminus E[x_1, \dots, x_k; r]$. Whenever $E[x_1, \dots, x_k; r]$ is nonempty, those hypotheses force $\mathrm{Fix}(T) = E[x_1, \dots, x_k; r]$ (`fixedPoints_eq_kEllipse_of_ek`, `fixedPoints_eq_kEllipse_of_ekPrime`, `fixedPoints_eq_kEllipse_of_ekDoublePrime`, `fixedPoints_eq_kEllipse_of_ekTriplePrime`) and therefore imply $E[x_1', \dots, x_k'; r'] \subseteq E[x_1, \dots, x_k; r]$ for every fixed $k$-ellipse $E[x_1', \dots, x_k'; r']$ of $T$ (`subset_kEllipse_of_isFixedKEllipse_of_ek`, `subset_kEllipse_of_isFixedKEllipse_of_ekPrime`, `subset_kEllipse_of_isFixedKEllipse_of_ekDoublePrime`, `subset_kEllipse_of_isFixedKEllipse_of_ekTriplePrime`). Moreover, in Theorem 2.4 for $k \ge 2$, $(E_k''' 1)$–$(E_k''' 3)$ force $E[x_1, \dots, x_k; r]$ to contain at most one point (`subsingleton_kEllipse_of_ekTriplePrime`), yielding exact set equality $E[x_1', \dots, x_k'; r'] = E[x_1, \dots, x_k; r]$ for every nonempty fixed $k$-ellipse whenever $E[x_1, \dots, x_k; r]$ is nonempty (`eq_kEllipse_of_isFixedKEllipse_of_ekTriplePrime`). Without restricting to nonempty fixed $k$-ellipses or excluding proper subsets and distinct focal tuples with identical loci:
  1. When $E[x_1, \dots, x_k; r] = \emptyset$, $\mathrm{id}_X$ vacuously satisfies all hypotheses of Theorems 2.1–2.4 (`empty_kEllipse_id_satisfies_all`) and fixes every $k$-ellipse; similarly, any empty $k$-ellipse ($r' < 0$) is vacuously fixed by $T$ (`isFixedKEllipse_of_neg`).
  2. A nonempty proper sub-ellipse $E[x_1', \dots, x_k'; r'] \subsetneq E[x_1, \dots, x_k; r]$ can also be fixed by $T$:
     - For Theorems 2.1–2.3, in `threePt_exists_proper_sub_fixedKEllipse` (`Papers/arxiv_2112_10204/FixedKEllipse.lean`), on $X = \{-3, 3, 100\} \subset \mathbb{R}$ with $T(-3) = -3$, $T(3) = 3$, and $T(100) = 3$, $T$ satisfies all conditions of Theorems 2.1, 2.2, and 2.3 for $E[-3, 3; 6] = \{-3, 3\}$, while $E[3, 100; 109] = \{-3\} \subsetneq \{-3, 3\}$ is a distinct nonempty fixed $2$-ellipse.
     - For Theorem 2.4 at $k = 1$, in `fourPt_exists_proper_sub_fixedKEllipse_ekTriplePrime` (`Papers/arxiv_2112_10204/FixedKEllipse.lean`), on $X = \{(-1, 0), (1, 0), (0, 1), (0, -10)\} \subset (\mathbb{R}^2, \ell^\infty)$ with $T$ fixing $(\pm 1, 0)$ and mapping $(0, 1) \mapsto (0, -10) \mapsto (-1, 0)$, $T$ satisfies $(E_k''' 1)$–$(E_k''' 4)$ for $E[(0, 1); 1] = \{(-1, 0), (1, 0)\}$, while $E'[(-1, 0); 0] = \{(-1, 0)\} \subsetneq E$ is a distinct nonempty fixed $1$-ellipse.
  3. Distinct focal tuples or radii can generate the same point set. In `threePt_exists_alt_foci_fixedKEllipse` (`Papers/arxiv_2112_10204/FixedKEllipse.lean`), on $X = \{-3, 3, 100\} \subset \mathbb{R}$ with constant map $S(x) = -3$, $S$ satisfies $(E_k''' 1)$–$(E_k''' 4)$ for $E[3; 6] = \{-3\}$, while both the empty $1$-ellipse $E[3; 50] = \emptyset$ and the differently parametrized $1$-ellipse $E[100; 103] = \{-3\} = E[3; 6]$ are also fixed by $S$.

### 2. Contraction Constant in Example 2.10 (`fixed_k-ellipse.tex`, lines 804–828)

- **Source statement**: On $X = \{-4, -1, 0, 1, 2, 18\}$ with $E[-1, 0, 1, 2; 18] = \{-4\}$, $T(-1) = 0$, and $T(x) = -4$ for $x \in X \setminus \{-1\}$, the text states that $T$ satisfies $(E_k' 3)$ with $h = \frac{4}{9}$.
- **Mathematical observation**: Evaluating $(E_k' 3)$ at $x = -4 \in E[-1, 0, 1, 2; 18]$ and $y = -1 \notin E[-1, 0, 1, 2; 18]$ yields
  $$d(T(-4), T(-1)) = d(-4, 0) = 4, \qquad d(T(-4), -1) + d(T(-1), -4) = d(-4, -1) + d(0, -4) = 3 + 4 = 7,$$
  so $d(Tx, Ty) \le h [d(Tx, y) + d(Ty, x)]$ requires $4 \le 7h$, i.e., $h \ge \frac{4}{7} > \frac{1}{2}$. Hence $(E_k' 3)$ does not hold for $h = \frac{4}{9}$ or any $h \in [0, \frac{1}{2})$ (`not_satisfiesEkPrime3_exmp4` in `Papers/arxiv_2112_10204/Examples.lean`). Nevertheless, $\mathrm{Fix}(T) = \{-4\}$, so $E[-1, 0, 1, 2; 18]$ remains the unique nonempty fixed $4$-ellipse of $T$ (`example10Map_ekPrime12_unique_nonempty`).

### 3. Parameter Range for $E[-\alpha, 0, \alpha; 9]$ in Section 3 (`fixed_k-ellipse.tex`, lines 1250–1262)

- **Source statement**: Section 3 writes $E[-\alpha, 0, \alpha; 9] = \{x \in \mathbb{R} : |x + \alpha| + |x| + |x - \alpha| = 9,\ \alpha \in \mathbb{R}\} = \{-3, 3\}$.
- **Mathematical observation**: Solving $|x + \alpha| + |x| + |x - \alpha| = 9$ for $x \in \mathbb{R}$ splits into three regimes:
  - For $|\alpha| \le 3$, $E[-\alpha, 0, \alpha; 9] = \{-3, 3\}$ (`sreluEllipse3_eq`).
  - For $3 < |\alpha| \le \frac{9}{2}$, $E[-\alpha, 0, \alpha; 9] = \{2|\alpha| - 9, 9 - 2|\alpha|\}$ (`sreluEllipse3_eq_of_three_lt`).
  - For $|\alpha| > \frac{9}{2}$, $|x + \alpha| + |x| + |x - \alpha| \ge 2|\alpha| > 9$ for all $x \in \mathbb{R}$, so $E[-\alpha, 0, \alpha; 9] = \emptyset$ (`sreluEllipse3_eq_empty_of_nine_halves_lt`).
  In every regime $E[-\alpha, 0, \alpha; 9] \subseteq [-6, 6]$, so `sreluExample` fixes $E[-\alpha, 0, \alpha; 9]$ for all $\alpha \in \mathbb{R}$ (`sreluExample_fixes_ellipses` in `Papers/arxiv_2112_10204/SReLU.lean`).

### 4. Separation & Non-Degeneracy Hypotheses in Examples 2.7–2.8 (`fixed_k-ellipse.tex`, lines 570–635)

- **Example 2.7 (lines 570–600)**: The source assumes only the pointwise inequality $2 d(x, z) < d(y, z)$ for all $x \in E, y \in X \setminus E$ and concludes $(E_k 3)$ for some $h \in (0, \frac{1}{2})$. On infinite metric spaces the ratio $d(x, z) / d(y, z)$ can tend to $\frac{1}{2}$ so no uniform $h < \frac{1}{2}$ exists (`example7_pointwise_not_suff_ek3` on $\{-1, 1\} \cup (3, \infty)$ with $E[-1, 1; 2] = \{-1, 1\}$ and $z = -1$). `example7_satisfiesEk123` therefore uses the sharp uniform bound $\exists h \in (0, \frac{1}{2}), \forall x \in E, \forall y \notin E, d(x, z) \le h \, d(y, z)$.
- **Example 2.8 (lines 605–635)**: Lines 611–612 print $x$ instead of $z$ in the off-ellipse condition for $z$, and refuting $(E_k 3)$ and $(E_k' 3)$ on $E_1$ via $E_2$ requires $E_1$ and $E_2 \setminus E_1$ to be nonempty (when $E_2 \subseteq E_1$, `piecewisePairMap` reduces to `example7Map` and can satisfy $(E_k 3)$, see `example8_degenerate_satisfiesEk3`). `example8_fixes_both_not_ek3` takes explicit non-degeneracy witnesses $x_0 \in E_1$ and $y_0 \in E_2 \setminus E_1$.

### 5. Minor Typographic Slips & Totalization Notes

- **Definition 2.1 (lines 196–200)**: Printed as $E[x_1, \dots, x_r; r]$ with $i = 2, i = 1$ in the text for $k = 2, k = 1$ (`kEllipse` in `Papers/arxiv_2112_10204/Defs.lean`).
- **Example 2.2 (line 264)**: Printed with $\sqrt{x^2 + (y - 1)^2}$ for the third focus $x_3 = (0, 4)$ (`mem_example2Ellipse_iff` in `Papers/arxiv_2112_10204/Examples.lean`).
- **Example 2.3 (line 290)**: Printed as $\max\{|u_1 - u_2| + |v_1 - v_2|\}$ with `+` instead of `,` (`mem_example3Ellipse_iff` in `Papers/arxiv_2112_10204/Examples.lean`).
- **Example 2.12 (line 1047)**: Printed as $\{-2.-1\} \cup [0, \infty)$ instead of $\{-2, -1\} \cup [0, \infty)$ (`Exmp6Set` in `Papers/arxiv_2112_10204/Examples.lean`).
- **Example 2.13 (lines 1090, 1093, and 1116)**: Introduced in prose as $E[-1, 0, 1; 27]$ and written in display as $E[-2, 0, 2; 27] = \{-9, 9\}$ (both equal $\{-9, 9\}$: `example13Ellipse_eq` and `example13AltEllipse_eq` in `Papers/arxiv_2112_10204/Examples.lean`); the off-ellipse formula `1 / (x + 1)` in `example13Map` uses Lean's totalized division at $x = -1$ and is never evaluated in `example13Map_fixes_not_ekTriplePrime2`.

## Source & Attribution

- **Title**: *New Fixed Figure Results with the Notion of $k$-Ellipse*
- **Author(s)**: Nihal Taş, Hülya Aytimur, Şaban Güvenç
- **Copyright**: Copyright © 2021 Nihal Taş, Hülya Aytimur, Şaban Güvenç (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10204 (`arXiv:2112.10204v1`); DOI: https://doi.org/10.5937/MatMor2301037A; *Mathematica Moravica*, vol. 27, no. 1, pp. 37–52, Jan. 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, remarks, metric-space examples (Examples 2.1–2.13), and the Section 3 application to the $S$-Shaped Rectified Linear Activation Unit ($SReLU$) from `fixed_k-ellipse.tex` (`arXiv:2112.10204v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms:

- **Definitions & Contraction Conditions** (`Papers.arxiv_2112_10204.Defs`):
  - $k$-ellipses `kEllipse` ($E[x_1, \dots, x_k; r] = \{x \in X : \sum_{i=1}^k d(x, x_i) = r\}$) on pseudometric and metric spaces, specializing at $k = 1$ to `Metric.sphere` (`kEllipse_one_eq_sphere`) and `Function.IsFixedCircle` (`isFixedKEllipse_one_iff_isFixedCircle`).
  - Focal distance-sum functional `focusDistSum` ($\xi(x) = \sum_{i=1}^k d(x, x_i)$), threshold function `psiThreshold` ($\psi$), Caristi/Kannan conditions $(E_k 1)$–$(E_k 3)$, Chatterjea conditions $(E_k' 1)$–$(E_k' 3)$, relaxed inwardness condition $(E_k'' 2)$, Ćirić conditions $(E_k''' 1)$–$(E_k''' 4)$, and identity-characterizing inequality $(I_k)$.
- **Main Theoretical Results** (`Papers.arxiv_2112_10204.FixedKEllipse`):
  - **Proposition 2.1 & Remark 2.1(2)**: existence of self-mappings fixing any pair (`exists_isFixedKEllipse_pair`, `exists_ne_id_isFixedKEllipse_pair`) or finite family (`exists_isFixedKEllipse_family`) of $k$-ellipses.
  - **Theorems 2.1–2.4 & Remarks 2.2–2.4, 2.6**: existence of fixed $k$-ellipses (`isFixedKEllipse_of_ek`, `isFixedKEllipse_of_ekPrime`, `isFixedKEllipse_of_ekDoublePrime`, `isFixedKEllipse_of_ekTriplePrime`), exact fixed-point set characterization $\mathrm{Fix}(T) = E[x_1, \dots, x_k; r]$ and subset uniqueness $E[x_1', \dots, x_k'; r'] \subseteq E[x_1, \dots, x_k; r]$ whenever $E[x_1, \dots, x_k; r]$ is nonempty (plus set equality `eq_kEllipse_of_isFixedKEllipse_of_ekTriplePrime` for $k \ge 2$ and nonempty $E'$), $k = 1$ specializations to fixed circles, Banach-contraction variant (`fixedPoints_eq_kEllipse_of_banach`), self-invariance $T(E) \subseteq E$, converse implications (`ek1_ek2_of_isFixedKEllipse`, `ekPrime1_ekPrime2_of_isFixedKEllipse`, `ekDoublePrime2_of_isFixedKEllipse`), and counterexamples characterizing the empty, proper sub-ellipse, and alternate-foci uniqueness boundary (`empty_kEllipse_id_satisfies_all`, `threePt_exists_proper_sub_fixedKEllipse`, `fourPt_exists_proper_sub_fixedKEllipse_ekTriplePrime`, `threePt_exists_alt_foci_fixedKEllipse`).
  - **Theorem 2.5 & Remark 2.7**: equivalence `satisfiesIk_iff_eq_id` ($T$ satisfies $(I_k)$ iff $T = \mathrm{id}_X$) and contrapositive exclusion `ne_id_of_not_satisfiesIk`.
- **Illustrative Metric-Space Examples** (`Papers.arxiv_2112_10204.Examples`):
  - **Examples 2.1–2.6**: coordinate equations for $3$- and $4$-ellipses on $(\mathbb{R}^2, \ell^1)$, $(\mathbb{R}^2, \ell^2)$, $(\mathbb{R}^2, \ell^\infty)$, $(\mathbb{R}^3, \ell^2)$, $(\mathbb{R}^3, \ell^4)$, and $(\mathbb{R}^2, \ell^2)$.
  - **Examples 2.7–2.13 & Remark 2.5**: piecewise and finite/half-line metric-space maps illustrating condition independence, non-uniqueness, the pointwise-vs.-uniform separation gap in Example 2.7 (`example7_pointwise_not_suff_ek3`), the non-degeneracy witness role in Example 2.8 (`example8_degenerate_satisfiesEk3`), and the corrected contraction-constant analysis in Example 2.10 (`not_satisfiesEkPrime3_exmp4`).
- **Application to $SReLU$** (`Papers.arxiv_2112_10204.SReLU`):
  - General four-parameter activation function `srelu`, concrete specialization `sreluExample` ($t_l = -6, t_r = 6, a_l = 2, a_r = 3$), exact fixed-point set `fixedPoints_sreluExample` ($\mathrm{Fix}(\mathrm{sreluExample}) = [-6, 6]$), exact evaluation of $E[-1, 0, 1; 15]$, $E[-2, 0, 2; 6]$, and $E[-\alpha, 0, \alpha; 9]$ across all $\alpha \in \mathbb{R}$, condition checks (`sreluExample_satisfies_ek12_not_ek3`), and infinitude of fixed $3$-ellipses (`sreluExample_infinite_fixedKEllipses`).

## Module Map

- [`Papers/arxiv_2112_10204/Defs.lean`](Papers/arxiv_2112_10204/Defs.lean) — Definition 2.1, `IsFixedKEllipse`, `focusDistSum`, `psiThreshold`, and contraction predicates.
- [`Papers/arxiv_2112_10204/FixedKEllipse.lean`](Papers/arxiv_2112_10204/FixedKEllipse.lean) — Proposition 2.1, Theorems 2.1–2.5, Remarks 2.1–2.4 and 2.6–2.7, and uniqueness counterexamples.
- [`Papers/arxiv_2112_10204/Examples.lean`](Papers/arxiv_2112_10204/Examples.lean) — Examples 2.1–2.13 and Remark 2.5.
- [`Papers/arxiv_2112_10204/SReLU.lean`](Papers/arxiv_2112_10204/SReLU.lean) — Section 3 application to $SReLU$ and infinitude of fixed $3$-ellipses.
- `## Formalization Notes` — Mathematical statement notes and counterexamples.
