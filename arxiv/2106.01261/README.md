# Integral Mixed Circulant Graphs (`arXiv:2106.01261`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Monu Kadyan** and **Bikash Bhattacharjya**, *Integral Mixed Circulant
Graphs* (`arXiv:2106.01261v2`, compiled source `Mixed_circulant_20May.tex`, revised 2022-06-22),
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no
external axioms or open-conjecture assumptions.

## Scope

Every formalizable definition, lemma, proposition, theorem, and corollary across Sections 1–6 of
`Mixed_circulant_20May.tex` (all 45 numbered statements) is formalized faithfully inside
`namespace Papers.arxiv_2106_01261` under standard Lean axioms. One sign swap in Corollary 8
(Section 4, `n = 2^k`, `k ≥ 2`) and three boundary-condition clarifications in Section 6
(Theorem 6.2(i), Theorem 6.3, and Corollary 12) are documented in `## Formalization Notes`.

## Shared Mathematical Carriers

The formalization is stated directly on canonical `Mathlib` and `PaperLib` carriers:

- **Digraphs, Cayley graphs, and graph integrality**: `Digraph`, `Digraph.cayley`,
  `SimpleGraph.toDigraph`, `Digraph.Iso` (`PaperLib.Combinatorics.Digraph.Cayley`) and
  `SimpleGraph.IsIntegral` (`PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy`).
- **Circulant matrices**: `Matrix.rowCirculant` and `Matrix.det_rowCirculant_eq_prod_eval`
  (`PaperLib.LinearAlgebra.Matrix.CirculantSpectral`).
- **Cyclotomic polynomials and Gaussian numbers**: `Polynomial.cyclotomic`, `GaussianInt`, and
  `IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)`.
- **Ramanujan sums**: `Nat.ramanujanSum`, `Complex.ramanujanExpSum`
  (`PaperLib.NumberTheory.Cyclotomic.RamanujanSum`) and `ZMod.intRamanujanSum`,
  `ZMod.intRamanujanSum_eq_holder` (`PaperLib.NumberTheory.DirichletCharacter.RamanujanSum`).
- **Cohen generalized Möbius inversion**: `Nat.IsDirectFactorPair`,
  `ArithmeticFunction.directMoebius`, `ArithmeticFunction.forall_sum_divisors_mem_iff_directMoebius`,
  and `ArithmeticFunction.directMoebius_powTwo_apply`
  (`PaperLib.NumberTheory.ArithmeticFunction.DirectFactor`).

## Section-to-Module Map

| Paper section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 (Definitions) | [`Basic.lean`](Papers/arxiv_2106_01261/Basic.lean) | `hermitianAdjMatrix`, `hermitianSpectrum`, `IsHermitianIntegral`, `isHermitianIntegral_toDigraph_iff`, `mixedCirculantGraph`, `mixedCirculantGraphIsoCayley`, `primRoot`, `mSet`, `gSet`, `mSetMod`, `gSetMod`, `sineSum`, `orientRamanujanSum` |
| Section 2 (Mixed circulant spectra) | [`Spectrum.lean`](Papers/arxiv_2106_01261/Spectrum.lean) | `charpoly_hermitianAdjMatrix_mixedCirculantGraph`, `charpoly_hermitianAdjMatrix_simpleCirculantGraph`, `charpoly_hermitianAdjMatrix_orientedCirculantGraph`, `mSet_eq_biUnion_gSet`, `sum_gSet_pow_mem_range_intCast`, `isHermitianIntegral_simpleCirculant_iff`, `isHermitianIntegral_mixedCirculant_iff_parts` |
| Section 3 (Sufficient condition for `4 ∣ n`) | [`Sufficient.lean`](Papers/arxiv_2106_01261/Sufficient.lean) | `mSetMod_one_union_three`, `mSetMod_two_eq_biUnion`, `mSetMod_zero_eq_insert`, `sum_mSetMod_zero_mem_range_intCast`, `sum_mSetMod_two_mem_range_intCast`, `I_mul_sum_mSetMod_one_sub_three_mem_range_intCast`, `disjoint_gSetMod_one_three`, `gSet_eq_gSetMod_one_union_three`, `mSetMod_one_eq_biUnion_gSetMod`, `mSetMod_three_eq_biUnion_gSetMod`, `I_mul_sum_gSetMod_one_sub_three_mem_range_intCast` |
| Section 4 (Cyclotomic factorization over `ℚ(i)`) | [`CyclotomicQi.lean`](Papers/arxiv_2106_01261/CyclotomicQi.lean) | `prod_cyclotomic_eq_X_pow_sub_one_int`, `cyclotomic_irreducible_int`, `cyclotomic_irreducible_gaussianRat_of_not_four_dvd`, `phiHalfOne`, `phiHalfThree`, `X_pow_div_four_sub_I_eq_prod`, `X_pow_div_four_add_I_eq_prod`, `exists_gaussianInt_poly_phiHalfOne`, `exists_gaussianInt_poly_phiHalfThree`, `sum_oddDivisors_totient_of_four_dvd`, `sum_oddDivisors_totient_of_even`, `phiHalfOne_two_pow`, `phiHalfThree_two_pow`, `not_source_corollary_two_pow_signs`, `irreducible_phiHalfOneQ`, `irreducible_phiHalfThreeQ` |
| Sections 3 & 5 (Main characterization & counts) | [`Characterization.lean`](Papers/arxiv_2106_01261/Characterization.lean) | `isHermitianIntegral_orientedCirculant_of_biUnion_gSetMod`, `isHermitianIntegral_mixedCirculant_of_biUnion`, `uVec`, `eMat`, `isUnit_det_eMat`, `uSubspace`, `uSpan`, `range_eMapU_le_uSpan`, `uSubspace_eq_uSpan`, `isHermitianIntegral_orientedCirculant_iff_not_four_dvd`, `isHermitianIntegral_orientedCirculant_iff_four_dvd`, `isHermitianIntegral_mixedCirculant_iff`, `card_integral_simpleCirculant_isoClasses`, `card_integral_mixedCirculant_isoClasses`, `exists_strictlyMixed_integral_circulant_twelve` |
| Section 6, Part 1 (Ramanujan sums & `s_n(q)`) | [`SineSum.lean`](Papers/arxiv_2106_01261/SineSum.lean) | `IsSkewSymmInUnitSet`, `card_of_isSkewSymmInUnitSet`, `ramanujanSum_eq_sum_cos`, `ramanujanSum_eq_sum_skewSymm_cos`, `ramanujanSum_eq_holder`, `orientRamanujanSum_eq_of_modEq`, `orientRamanujanSum_sub`, `orientRamanujanSum_zero`, `orientRamanujanSum_div_two`, `orientRamanujanSum_div_four`, `orientRamanujanSum_three_mul_div_four`, `gSetModZMod_one_eq_affine`, `gSetModZMod_three_eq_affine`, `gSetZMod_one_eq_affine_union`, `orientRamanujanSum_two_pow_mul_odd`, `orientRamanujanSum_two_pow` |
| Section 6, Part 2 (Sine-sum integrality & spectra) | [`RamanujanSpectrum.lean`](Papers/arxiv_2106_01261/RamanujanSpectrum.lean) | `not_exists_integral_sineSum_of_not_four_dvd`, `forall_sineSum_mem_int_iff`, `orientRamanujanSum_mem_int`, `simpleCirculantEig_gSetZMod`, `hermitianSpectrum_simpleCirculant_gSetZMod`, `orientedCirculantEig_gSetModZMod_one`, `orientedCirculantEig_gSetModZMod_three`, `hermitianSpectrum_orientedCirculant_gSetModZMod_one`, `orientedCirculantEig_eq_sum_orientRamanujanSum`, `mixedCirculantEig_eq_sum_ramanujan_orientRamanujan` |
| Section 6, Part 3 (Cohen inversion & formula for `s_n(t)`) | [`SineFormula.lean`](Papers/arxiv_2106_01261/SineFormula.lean) | `sum_divisors_moebius`, `sum_divisors_mem_directMoebius_bridge`, `cohen_moebius_inversion_bridge`, `directMoebius_powTwo_eval`, `auxSineSum`, `auxSineSum_eval`, `auxSineSum_eq_sum_orientRamanujanSum`, `orientRamanujanSum_eq_sum_moebius`, `orientRamanujanSum_of_coprime_div_four`, `orientRamanujanSum_four_mul_odd` |

## Formalization Notes

Notes on minor adjustments made during formalization of Monu Kadyan and Bikash Bhattacharjya,
*Integral Mixed Circulant Graphs* (`arXiv:2106.01261v2`, compiled source
`Mixed_circulant_20May.tex`):

### 1. Swapped signs in Corollary 8 (`n = 2^k`) for `\Phi_n^1(x)` and `\Phi_n^3(x)`

- **Source location**: Section 4, Corollary 8 (`Mixed_circulant_20May.tex:382-384`,
  `arXiv:2106.01261v2`).
- **Source statement**: For $n = 2^k$ with $k \ge 2$,
  $$\Phi_n^1(x) = x^{n/4} + i \quad\text{and}\quad \Phi_n^3(x) = x^{n/4} - i.$$
- **Note**: The constant-term signs are interchanged. By Lemma 4.3
  (`Mixed_circulant_20May.tex:337-342`),
  $$x^{n/4} - i = \prod_{d \in D_n^1} \Phi_{n/d}^1(x) \prod_{d \in D_n^3} \Phi_{n/d}^3(x)
  \quad\text{and}\quad
  x^{n/4} + i = \prod_{d \in D_n^1} \Phi_{n/d}^3(x) \prod_{d \in D_n^3} \Phi_{n/d}^1(x).$$
  For $n = 2^k$ ($k \ge 2$), the only odd divisor of $n$ is $d = 1 \in D_n^1$, while
  $D_n^3 = \emptyset$. Substituting directly into Lemma 4.3 yields
  $$\Phi_{2^k}^1(x) = x^{2^k / 4} - i \quad\text{and}\quad \Phi_{2^k}^3(x) = x^{2^k / 4} + i.$$
  For instance, at $k = 2$ ($n = 4$), $G_4^1(1) = \{1\}$ and $w_4^1 = i$, so
  $\Phi_4^1(x) = x - i \ne x + i$, while $G_4^3(1) = \{3\}$ and $w_4^3 = -i$, so
  $\Phi_4^3(x) = x + i \ne x - i$.
- **Lean counterexample**: `Papers.arxiv_2106_01261.not_source_corollary_two_pow_signs` in
  [`CyclotomicQi.lean`](Papers/arxiv_2106_01261/CyclotomicQi.lean), evaluating the printed identity at $k = 2$ ($n = 4$)
  and $x = 0$ to obtain $-i = i$.
- **Amended Lean statements**: `Papers.arxiv_2106_01261.phiHalfOne_two_pow`
  ($\Phi_{2^k}^1(x) = x^{2^k/4} - i$) and `Papers.arxiv_2106_01261.phiHalfThree_two_pow`
  ($\Phi_{2^k}^3(x) = x^{2^k/4} + i$) in [`CyclotomicQi.lean`](Papers/arxiv_2106_01261/CyclotomicQi.lean).
- **Downstream impact**: None; the rest of Sections 4–6 relies on Lemma 4.3 and the
  irreducibility theorem (Theorem 4.4) rather than Corollary 8.

### 2. Boundary hypothesis `2 ≤ n` in Theorem 6.2(i)

- **Source location**: Section 6, Theorem 6.2(i) (`Mixed_circulant_20May.tex`,
  `arXiv:2106.01261v2`).
- **Note**: Theorem 6.2(i) states that for $n \not\equiv 0 \pmod 4$, there is no skew-symmetric
  subset $\mathcal{C} \subseteq G_n(1)$ with $s_n^{\mathcal{C}}(q) \in \mathbb{Z}$ for all
  $q, n \in \mathbb{N}$. At the degenerate value $n = 1$ (which satisfies $1 \not\equiv 0 \pmod 4$),
  $G_1(1) = \emptyset$, so $\mathcal{C} = \emptyset \subseteq G_1(1)$ is vacuously skew-symmetric
  with $s_1^{\emptyset}(q) = 0 \in \mathbb{Z}$ for all $q$. In Lean,
  `Papers.arxiv_2106_01261.not_exists_integral_sineSum_of_not_four_dvd` in
  [`RamanujanSpectrum.lean`](Papers/arxiv_2106_01261/RamanujanSpectrum.lean) therefore includes the standing hypothesis
  `hn : 2 ≤ n` (matching Section 2) and quantifies over `q : ℕ` for the fixed `n`.

### 3. Proper-divisor hypothesis `d < n` in Theorem 6.3

- **Source location**: Section 6, Theorem 6.3 (`Mixed_circulant_20May.tex`,
  `arXiv:2106.01261v2`).
- **Note**: Theorem 6.3 states that for $\mathcal{C} = G_n(d)$ with $d \mid n$, the eigenvalues
  of $\operatorname{Circ}(\mathbb{Z}_n, G_n(d))$ are $\lambda_j = c_{n/d}(j)$ for
  $0 \le j \le n - 1$. When $d = n$, $G_n(n) = \emptyset$ gives an empty graph with every
  eigenvalue $\lambda_j = 0$, whereas the Ramanujan sum evaluates to $c_{n/n}(j) = c_1(j) = 1$.
  In Lean, `Papers.arxiv_2106_01261.simpleCirculantEig_gSetZMod` and
  `Papers.arxiv_2106_01261.hermitianSpectrum_simpleCirculant_gSetZMod` in
  [`RamanujanSpectrum.lean`](Papers/arxiv_2106_01261/RamanujanSpectrum.lean) make the proper-divisor condition
  `hd_lt : d < n` explicit.

### 4. Proper-divisor restriction `D₁ ⊆ n.properDivisors` in Corollary 12

- **Source location**: Section 6, Corollary 12 (`Mixed_circulant_20May.tex`,
  `arXiv:2106.01261v2`).
- **Note**: Corollary 12 writes the eigenvalues of an integral mixed circulant graph on $n$
  vertices as $\gamma_j = \sum_{d \in \mathscr{D}_1} c_{n/d}(j) + \sum_{d \in \mathscr{D}_2} \pm s_{n/d}(j)$
  with $\mathscr{D}_1 \subseteq \{d : d \mid n\}$ and $\mathscr{D}_2 \subseteq \{d : d \mid n/4\}$.
  As in Theorem 6.3, excluding the improper divisor $d = n$ avoids the $G_n(n) = \emptyset$ versus
  $c_1(j) = 1$ mismatch. In Lean,
  `Papers.arxiv_2106_01261.mixedCirculantEig_eq_sum_ramanujan_orientRamanujan` in
  [`RamanujanSpectrum.lean`](Papers/arxiv_2106_01261/RamanujanSpectrum.lean) takes `D₁ ⊆ n.properDivisors` (and sets the
  oriented divisor set to `∅` when `¬ 4 ∣ n`, matching Theorem 5.4).

## Source & Attribution

- **Title**: Integral Mixed Circulant Graphs (arXiv metadata title: *Integral mixed circulant graph*)
- **Authors**: Monu Kadyan, Bikash Bhattacharjya
- **Identifier**: `arXiv:2106.01261` (version `v2`, <https://arxiv.org/abs/2106.01261>)
- **Source file formalized**: `Mixed_circulant_20May.tex` (arXiv `v2` revision dated `2022-06-22`;
  initial `v1` submission dated `2021-06-02`; the archive also includes an uncompiled earlier draft
  `4368465.tex`, which is not formalized)
- **Source License**: CC0 1.0 Universal Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>, legal code at
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization adapted from
  the source manuscript above. No endorsement by the original authors is implied.
