# Weighted Inequalities for Fractional Maximal Functions on the Infinite Rooted $k$-Ary Tree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abhishek Ghosh and Ezequiel Rela, *Weighted Inequalities for Fractional
maximal functions on the infinite rooted $k$-ary tree* (`arXiv:2112.05494v1`).

## Formalization Notes

All references below are to the LaTeX source `main.tex` (`arXiv:2112.05494v1`).

### 1. Exact Self-Adjointness of $A_{r,\alpha}$ (`main.tex:181, 278`)

- **Note**: In the derivation of the necessary condition (`necessary-cond`, `main.tex:181`) and in the proof of Lemma 2.1 (`main-lemma`, `main.tex:278`), the paper writes
  $$\int_{\mathcal{T}^k} \chi_E(x) A_{r,\alpha}(w \chi_F)(x)\,dx = \int_{\mathcal{T}^k} A_{r,\alpha}(\chi_E)(x) w(x) \chi_F(x)\,dx,$$
  invoking exact self-adjointness of $A_{r,\alpha}$ with respect to counting measure on $\mathcal{T}^k$. Because sphere cardinalities $|S(x, r)|$ on the rooted $k$-ary tree depend on the distance of $x$ from the root ($|S(\mathrm{root}, r)| = k^r$, whereas $|S(y, r)| > k^r$ for $y \ne \mathrm{root}$ and $r \ge 1$), the normalization $|S(x, r)|^{-(1-\alpha)}$ breaks exact symmetry between $x$ and $y$.
- **Lean counterexample**: [`not_selfAdjoint_sphericalFracAvg`](Papers/arxiv_2112_05494/FractionalMaximal.lean) exhibits $k = 2$, $\alpha = 0$, $r = 1$, $x = \mathrm{root}$, and its child $y = [0]$, giving $A_{1,0}(\chi_{\{y\}})(x) = 1/2 \ne 1/3 = A_{1,0}(\chi_{\{x\}})(y)$.
- **Formalization**: Since $k^r \le |S(x, r)| \le 2 k^r$ for all $x \in \mathcal{T}^k$ and $r \ge 0$, every pairing admits the uniform $2^{1-\alpha}$ comparison bound proved in [`sphericalFracAvg_pairing_le`](Papers/arxiv_2112_05494/FractionalMaximal.lean), which replaces exact self-adjointness in both [`necessary_cond_of_bounded`](Papers/arxiv_2112_05494/FractionalMaximal.lean) and [`twoWeight_sphericalFracAvg_distribution_le`](Papers/arxiv_2112_05494/DistributionLemma.lean).

### 2. Missing Lower Bound on $\beta$ in Theorem 1.5 (`main.tex:220-224, 469`)

- **Note**: Theorem 1.5 (`Thm-Ex`, `main.tex:220-224`) asserts that for $0 < \alpha < 1$, $1 < p < 1/\alpha$, $1/q = 1/p - \alpha$, and $0 \le \beta \le p(p-1)/q$, the weight $w(x) = \sum_{j \ge 0} k^{\beta j} \chi_{\mathcal{T}_j}(x)$ belongs to $\mathcal{Z}_{p,q}^{\epsilon,\alpha}$ for $\epsilon = (1 - p\alpha)/(1 - \alpha)$. In the proof (`main.tex:469`), the inequality $(r - m)(1 + 2\beta q/p - p + \delta) \le r(1 + 2\beta q/p - p + \delta)$ is used after noting $r - m \le r$, which requires $1 + 2\beta q/p - p + \delta \ge 0$. When $\delta = (1 - \alpha p - \alpha p^2)/(1 - \alpha p) < 0$ (i.e. $\alpha p(p+1) > 1$), $\beta = 0$ satisfies $0 \le \beta \le p(p-1)/q$ while $1 - p + \delta < 0$, and the conclusion $w \in \mathcal{Z}_{p,q}^{\epsilon,\alpha}$ fails for $\beta = 0$.
- **Lean counterexample**: [`not_inWeightClass_powerWeight_literal`](Papers/arxiv_2112_05494/PowerWeights.lean) shows that at $k = 2$, $p = 2$, $q = 6$, $\alpha = 1/3$, $\epsilon = 1/2$, and $\beta = 0$ (constant weight $w \equiv 1$), all literal hypotheses of Theorem 1.5 hold, yet testing $E = \mathcal{T}_r$ and $F = \{\mathrm{root}\}$ yields $2^r \le C \cdot 2^{5r/6}$, which fails for sufficiently large $r$.
- **Formalization**: Splitting into the terms `(j - m) * (β - β * q / p) + (r - m) * (1 + β - p) - m * (δ + β * q / p)` (using `i = j + r - 2m` and `j - m ≥ 0`) shows that the single-scale condition (`cond-weight-1`) holds for `w(x) = k^{β|x|}` across all `(r, i, j)` with `|i - j| ≤ r` when `max(0, -p * δ / q) ≤ β ≤ p - 1` (since `-p * δ / q = α p^2 + α p - 1`, this repaired parameter range is nonempty if and only if `α * (p + 1) ≤ 1`). Adding `-p * δ / q ≤ β` repairs the missing lower bound when `δ < 0`, while `β ≤ p - 1` strictly generalizes `β ≤ p * (p - 1) / q` (since `p < q`, and in fact at `p = 2, α = 1/3, q = 6` we have `-p * δ / q = 1 = p - 1 > p * (p - 1) / q = 1/3`, so `β = 1` lies in the valid range while `[-p * δ / q, p * (p - 1) / q]` would be empty). [`powerWeight_inWeightClass`](Papers/arxiv_2112_05494/PowerWeights.lean) and [`powerWeight_sphericalFracMaximal_bound`](Papers/arxiv_2112_05494/PowerWeights.lean) prove the amended theorem under `max(0, -p * δ / q) ≤ β ≤ p - 1`, with concrete witnesses at `k = 2, p = 2, q = 3, α = 1/6` (`δ = 0`) and `k = 2, p = 2, q = 6, α = 1/3, β = 1` (`δ = -3`) in [`powerWeight_const_witness`](Papers/arxiv_2112_05494/PowerWeights.lean), [`powerWeight_nonconst_witness`](Papers/arxiv_2112_05494/PowerWeights.lean), and [`powerWeight_negDelta_witness`](Papers/arxiv_2112_05494/PowerWeights.lean).

### 3. Minor Proof Typography Notes

- **`main.tex:241, 245, 249, 253, 261, 308-325`**: The proof of Lemma 2.1 writes $\{f \ge \frac{1}{2} k^{r\alpha}\}$ where $\{f \ge \frac{1}{2} k^r\}$ is needed so the dyadic sum $1 \le 2^n \le k^r$ covers $[1/2, \frac{1}{2} k^r)$ and the $A_{r,\alpha}(\chi_{\{f \ge \dots\}})$ term matches the upper bound; the statement of Lemma 2.1 itself is unaffected and proved directly in [`DistributionLemma.lean`](Papers/arxiv_2112_05494/DistributionLemma.lean).
- **`main.tex:403`**: The expression inside the minimum prints $k^{m+j} B_i$; since $w(F_i) = k^i B_i$, the product $k^m w(F_i)$ equals $k^{m+i} B_i$, which is the form used on `main.tex:405` and formalized in [`WeightExamples.lean`](Papers/arxiv_2112_05494/WeightExamples.lean).

## Source & Attribution

- **Title**: *Weighted Inequalities for Fractional maximal functions on the infinite rooted $k$-ary tree*
- **Author(s)**: Abhishek Ghosh, Ezequiel Rela
- **Copyright**: Copyright © 2021 Abhishek Ghosh, Ezequiel Rela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05494v1 (`arXiv:2112.05494v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- The infinite rooted $k$-ary tree $\mathcal{T}^k$ ($k \ge 2$) is modeled directly on `SimpleGraph.homogeneousTree k` over `SphericallySymmetricVertex (fun _ ↦ k)`, equipped with graph distance `SimpleGraph.dist`, counting measure `Measure.count`, and weighted measures `Measure.count.withDensity (fun x ↦ (w x : ℝ≥0∞))`.
- The formalization covers all definitions, operators, geometric estimates, necessary and sufficient weight conditions, distribution estimates, main $L^p \to L^q$ weighted bounds, two-weight extensions, the single-scale weight criterion, and the power-weight examples (including amended statements and Lean counterexamples documented in `## Formalization Notes`).
- For the background unweighted remark in Section 1 (`main.tex:172`) summarizing the classical weak $(1, 1)$ inequality of $M$ from Naor–Tao (2010), the formalization proves the endpoint pointwise $L^1$–$M$ interpolation inequality and the $L^{1/\alpha} \to L^\infty$ bound, while leaving the external weak $(1, 1)$ theorem of Naor–Tao outside the scope of this paper's formalization.

## Section-to-Module Map

| Paper section (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1 Tree geometry, spheres, balls, level structure (`main.tex:157-169, 209`) | [`TreeGeometry.lean`](Papers/arxiv_2112_05494/TreeGeometry.lean) | `KaryTreeVertex`, `karyTree`, `karyLevel`, `karySphere`, `karyBall`, `dist_eq_iff_exists_confluent_depth`, `ncard_karyLevel_inter_karySphere_le`, `ncard_filter_karySphere_le`, `ncard_karySphere_eq`, `pow_le_ncard_karySphere`, `ncard_karySphere_le`, `ncard_karyBall_le_two_mul_ncard_karySphere` |
| §1 Operators, unweighted bounds, weight classes, necessary condition (`main.tex:158-197`) | [`FractionalMaximal.lean`](Papers/arxiv_2112_05494/FractionalMaximal.lean) | `weightedMeasure`, `fracBallAvg`, `fracMaximal`, `hlMaximal`, `sphericalFracAvg`, `sphericalFracMaximal`, `sphericalFracMaximal_mul_le_fracMaximal`, `fracMaximal_le_mul_sphericalFracMaximal`, `sphericalFracMaximal_le_l1_hlMaximal`, `sphericalFracMaximal_le_eLpNorm_inv`, `InWeightClass`, `InTwoWeightClass`, `sphericalFracAvg_pairing_le`, `not_selfAdjoint_sphericalFracAvg`, `necessary_cond_of_bounded` |
| §2 Lemma 2.1 (`main-lemma`, `main.tex:229-336`) and $r = 0$ embedding | [`DistributionLemma.lean`](Papers/arxiv_2112_05494/DistributionLemma.lean) | `inTwoWeightClass_self_of_inWeightClass`, `twoWeight_sphericalFracAvg_distribution_le`, `sphericalFracAvg_distribution_le` |
| §2 Theorem 1.3 (`mainthm`, `main.tex:199-202, 341-366`), §1 transfer, §3 Remark (`main.tex:475-484`) | [`WeightedBounds.lean`](Papers/arxiv_2112_05494/WeightedBounds.lean) | `twoWeight_sphericalFracMaximal_bound`, `sphericalFracMaximal_bound`, `twoWeight_fracMaximal_bound`, `fracMaximal_bound` |
| §3 Theorem 1.4 (`Example-Thm`, `main.tex:210-218, 370-447`) | [`WeightExamples.lean`](Papers/arxiv_2112_05494/WeightExamples.lean) | `IsLevelScaleWeight`, `inWeightClass_of_levelScale_cond`, `sphericalFracMaximal_bound_of_levelScale_cond`, `fracMaximal_bound_of_levelScale_cond` |
| §3 Theorem 1.5 (`Thm-Ex`, `main.tex:220-224, 449-473`) and concrete witnesses | [`PowerWeights.lean`](Papers/arxiv_2112_05494/PowerWeights.lean) | `powerWeight`, `not_inWeightClass_powerWeight_literal`, `powerWeight_isLevelScaleWeight`, `powerWeight_inWeightClass`, `powerWeight_sphericalFracMaximal_bound`, `powerWeight_fracMaximal_bound`, `powerWeight_const_witness`, `powerWeight_nonconst_witness`, `powerWeight_negDelta_witness` |
