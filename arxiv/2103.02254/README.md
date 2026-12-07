# Hausdorff Dimension of Escaping Sets of Class $\mathcal{B}$ Meromorphic Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Volker Mayer and Mariusz Urbański, *"The exact value of Hausdorff dimension of escaping sets of class $\mathcal{B}$ meromorphic functions"* (`arXiv:2103.02254v2`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The exact value of Hausdorff dimension of escaping sets of class $\mathcal{B}$ meromorphic functions*
- **Author(s)**: Volker Mayer, Mariusz Urbański
- **Copyright**: Copyright © 2021 Volker Mayer, Mariusz Urbański (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02254v2 (`arXiv:2103.02254v2`); DOI: https://doi.org/10.1007/s00039-021-00582-4; *Geometric and Functional Analysis*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization is an AI-generated mathematical adaptation of the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized source**: `main.tex` (`arXiv:2103.02254v2`, published in *Geometric and Functional Analysis*, DOI `10.1007/s00039-021-00582-4`).
* **Coverage**: All theorems, propositions, lemmas, corollaries, concrete examples, and quantitative remarks in Sections 1–7 of `main.tex`, including:
  * **Theorem 1.1** (Bergweiler–Kotus order bound) and **Proposition 3.4** (covering upper bound);
  * **Theorem 1.3** (exact Hausdorff dimension $\dim_{\mathrm{H}}(\mathcal{I}(f)) = \lim_{R \to \infty} \dim_{\mathrm{H}}(\mathcal{I}_R(f)) = \delta(f)$) and **Corollary 1.4** (finite-order dichotomy);
  * **Theorem 6.1** and **Corollary 6.2** (orbits escaping through poles of multiplicity $\le M$ for general class $\mathcal{B}$ maps), plus **Equation (6.1)** and **Lemma 6.3** for translated Euler Gamma functions $\Gamma_a(z) = \Gamma(z + a)$;
  * **Theorem 7.1** (Claims 7.2–7.4), **Remark 7.5** (strict gap $\dim_{\mathrm{H}}(\mathcal{I}_R(f)) > \delta(f)$ under divergence at $t = \delta(f)$), **Theorem 7.6**, and **Theorem 1.5** (finite- and infinite-order examples in class $\mathcal{B}$ with $\dim_{\mathrm{H}}(\mathcal{I}(f)) = 0$).

## Section-to-Module Map

| Paper section / result | Lean module | Main declarations |
| :--- | :--- | :--- |
| Sec. 1 (Thm. 1.3, Cor. 1.4), Sec. 7.1 (Rem. 7.5) | `Papers/arxiv_2103_02254/MainResults.lean` | `theorem1_3`, `theorem1_3_uniform`, `corollary1_4`, `corollary1_4_cofinite`, `remark7_5_case1`, `remark7_5_case2` |
| Sec. 1 ($\mathbb{D}_R^*$, $\delta$), Sec. 3.1 (Lem. 3.1–3.3), Sec. 6 ($\mathcal{U}_{M,R}$) | `Papers/arxiv_2103_02254/Setup.lean` | `exteriorDisk`, `poleTractUnion`, `escapingThroughPoles`, `exists_poleTract_conformal_map`, `poleTract_koebe_inclusions`, `norm_deriv_inverse_branch_on_poleTract_le` |
| Sec. 3.2 (Rem. 3.5 counterexample & repairs) | `Papers/arxiv_2103_02254/Remark35Erratum.lean` | `exists_inClassB_remark3_5_offDiagonal_counterexample`, `remark3_5_repaired_contraction`, `remark3_5_uniform_scale_contraction` |
| Sec. 1 (Thm. 1.1), Sec. 3.2 (Prop. 3.4) | `Papers/arxiv_2103_02254/UpperBound.lean` | `dimH_escapingThroughPoles_le`, `proposition3_4`, `proposition3_4_uniform`, `bergweilerKotus_upper_bound`, `dimH_meromorphicEscapingSet_le_bergweilerKotus` |
| Sec. 5.1–5.2 (Lem. 5.1–5.2, $M = 1$ cone convexity) | `Papers/arxiv_2103_02254/ConeDesingularization.lean` | `openCone`, `openExteriorCone`, `desingPow`, `desingInv`, `not_convex_desingInv_seven_pi_div_four`, `convex_desingInv_repaired_cone_one`, `exists_divergence_openCone`, `poleTract_subset_openExteriorCone` |
| Sec. 5.2–5.3 (Lem. 5.3–5.5) | `Papers/arxiv_2103_02254/BranchContraction.lean` | `desingBranch`, `norm_deriv_desingBranch_bounds`, `norm_deriv_threeStepBranch_bounds`, `norm_deriv_threeStepBranch_le_quarter`, `norm_deriv_comp_threeStep_le` |
| Sec. 5.3–5.4 (Lem. 5.6, Prop. 5.7), Sec. 7.1 (Rem. 7.5 engine) | `Papers/arxiv_2103_02254/LowerBound.lean` | `exists_subexponential_interpolation_blocks`, `le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentLE`, `le_dimH_meromorphicEscapingSet_of_inClassB`, `lt_dimH_meromorphicEventuallyLargeSet_of_divergent_at_criticalExponent` |
| Sec. 6 (Thm. 6.1, Cor. 6.2) | `Papers/arxiv_2103_02254/GeneralClassB.lean` | `poleSeriesCriticalExponentInf`, `theorem6_1_eq`, `theorem6_1`, `corollary6_2` |
| Sec. 6 ($\Gamma_a$, Eq. (6.1), Lem. 6.3) | `Papers/arxiv_2103_02254/GammaExample.lean` | `gammaTranslate`, `inClassB_gammaTranslate`, `dimH_meromorphicEscapingSet_gammaTranslate`, `lemma6_3_gammaTranslate` |
| Sec. 7.1 (Thm. 7.1, Claims 7.2–7.4) | `Papers/arxiv_2103_02254/FiniteOrderExamples.lean` | `latticePoleSeries`, `claim7_2`, `claim7_3`, `claim7_4`, `nevanlinnaOrder_latticePoleSeries`, `theorem7_1`, `theorem7_1_case1`, `theorem7_1_case2` |
| Sec. 7.2 (Thm. 7.6), Sec. 1 (Thm. 1.5) | `Papers/arxiv_2103_02254/InfiniteOrderExample.lean` | `infOrderExample`, `nevanlinnaOrder_infOrderExample`, `theorem7_6`, `theorem1_5` |
| Root umbrella export | `Papers/arxiv_2103_02254.lean` | Re-exports all 11 paper modules inside `Papers.arxiv_2103_02254` |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2103.02254v2`), three localized statement adjustments were identified and formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). None of them affects the main theorems or corollaries of the paper.

---

### 1. Off-Diagonal Uniform Contraction in Remark 3.5 (`main.tex:883–898`)

#### Source Statement
In Section 3.2 (Remark 3.5, `main.tex:883–898`), combining the inverse-branch derivative estimate (Equation (3.5))
$$|g'_{j,k}(z)| \le L \frac{|b_j|}{|a_k|^{1 + 1/M}} \quad (z \in U_k, \; L = 2MK)$$
with the pole-scale growth bound $|b_j| \le K 2^M R_0 |a_j|$ (Equation (3.4)), the remark writes
$$|g'_{j,k}| \le L K 2^M R_0 \frac{1}{|a_k|^{1/M}} \le L K 2^M R_0 \frac{1}{R_1^{1/M}} \le \frac{1}{2}$$
for all $j, k \ge 1$ once $R_1^{1/M} \ge L K 2^{M+1} R_0$ (Equation (3.7)).

#### Mathematical Note
Substituting $|b_j| \le K 2^M R_0 |a_j|$ into $L |b_j| / |a_k|^{1+1/M}$ leaves a ratio $|a_j| / |a_k|$; it cancels to $|a_k|^{-1/M}$ only when $|a_j| \le |a_k|$ (or under an independent uniform bound on $|b_j|$), not for arbitrary off-diagonal pairs $(j, k)$. Whenever $|b_j| \to \infty$ (in particular when $|b_j| \gg |a_k|^{1+1/M}$ with $j$ large and $k$ fixed), the derivative $|g'_{j,k}(z)|$ can be arbitrarily large for every threshold $R \ge 2 R_0$.

#### Formalized Counterexample
In `Papers/arxiv_2103_02254/Remark35Erratum.lean`, `Papers.arxiv_2103_02254.exists_inClassB_remark3_5_offDiagonal_counterexample` constructs the explicit Mittag-Leffler series
$$f(z) = \sum_{n=0}^{\infty} \frac{2^{n+4}}{z - 4^{n+4}}$$
and proves under standard Lean axioms that:
1. $f$ satisfies every standing hypothesis of Sections 2–3 (`ValueDistribution.IsTranscendental f`, `Dynamics.InClassB f`, `¬ Dynamics.IsMeromorphicAsymptoticValue f ∞`, and all poles simple with `poleMultiplicity f a = 1`);
2. for every $R_0 > 0$ enclosing $\overline{S(f)}$ and every threshold $R \ge 2 R_0$, there exist poles $a_k, a_j \in \mathcal{P}(f)$ with $U_k(R) \subseteq \mathbb{D}_R^*$ and a holomorphic inverse branch $g : U_k(R) \to U_j(R)$ satisfying $1/2 < \lVert g'(a_k) \rVert$.

#### Formalized Repairs
* **Non-increasing pole norms (`|a_j| ≤ |a_k|`, including diagonal `j = k`)**: `remark3_5_repaired_contraction` (`Remark35Erratum.lean`) proves $\lVert g'(w) \rVert \le 1/2$ on $U_k(R)$ for sufficiently large $R$.
* **Uniformly bounded pole scales (`poleScale f a_j ≤ C`)**: `remark3_5_uniform_scale_contraction` (`Remark35Erratum.lean`) proves $\lVert g'(w) \rVert \le 1/2$ once $R^{1+1/\mu} \ge 96 C$.
* **Covering argument independence**: Proposition 3.4 (`UpperBound.lean`) only requires the self-paired contraction ratio $|b_a| / |a|^{1+1/\mu}$ (`poleScale_div_norm_rpow_le_self_contraction` in `Setup.lean`), so the upper bound is unaffected.

---

### 2. Cone Convexity After Desingularization for $M = 1$ (Section 5.1–5.2, `main.tex:1009–1014, 1045–1047`)

#### Source Statement
In Section 5.1, Lemma 5.1 (`main.tex:989–993`) selects a cone $\mathcal{C}(\alpha, \alpha + 3\pi/2)$ of angular width $3\pi/2$, and Lemma 5.2 (`main.tex:1009–1014`) pads it by $\pi/8$ on each side to form
$$\widehat{\Omega} = \mathcal{C}_{R_2}(\alpha - \pi/8, \alpha + 13\pi/8)$$
of total angular width $7\pi/4$. Section 5.2 (`main.tex:1045–1047`) applies a holomorphic branch $u_*^{-1}$ of $\xi \mapsto \xi^{-M}$ ($u(\xi) = \xi^{-M}$) to define $\Omega := u_*^{-1}(\widehat{\Omega})$ and states that $\Omega$ is bounded and convex (a hypothesis of Theorem 4.1, Bowen's formula for non-autonomous conformal iterated function systems).

#### Mathematical Note
The inverse branch $u_*^{-1}$ divides angular width by $M$, so $\Omega = u_*^{-1}(\widehat{\Omega})$ is a truncated sector of angular width $7\pi / (4M)$. While $7\pi / (4M) \le 7\pi/8 < \pi$ holds for every $M \ge 2$ (yielding convexity of $\Omega$), when $M = 1$ the domain $\Omega$ has angular width $7\pi/4 > \pi$ and is not convex: the midpoint of two points at equal modulus on opposite rays $\theta_0 \pm 3\pi/4$ inside $\Omega$ lies along the opposite ray $\theta_0 + \pi$, which is outside $\Omega$.

#### Formalized Counterexample
In `Papers/arxiv_2103_02254/ConeDesingularization.lean`:
* `Papers.arxiv_2103_02254.not_convex_inv_image_seven_pi_div_four` and
* `Papers.arxiv_2103_02254.not_convex_desingInv_seven_pi_div_four`

prove for every $\alpha \in \mathbb{R}$ and every $R > 0$ that `desingInv (α + 3 * π / 4) 1 '' openExteriorCone (α - π / 8) (α + 13 * π / 8) R` is not convex in $\mathbb{C}$.

#### Formalized Repair
In `ConeDesingularization.lean`:
* `desingInv_image_openExteriorCone_props` proves boundedness and convexity of `desingInv ((θ₁ + θ₂) / 2) M '' openExteriorCone θ₁ θ₂ R` whenever $(\theta_2 - \theta_1) \le M \pi$ (together with $\theta_2 - \theta_1 < 2\pi$).
* `exists_divergence_openCone` (Lemma 5.1) and `exists_divergence_openCone_at` branch on $M = 1$ versus $M \ge 2$: for $M = 1$ they cover $\mathbb{C} \setminus \{0\}$ by five open cones of angular width $\pi/2$, whose $\pi/8$-padded cone has total angular width $3\pi/4 < \pi$, guaranteeing convexity of $\Omega$ (`convex_desingInv_repaired_cone_one`); for $M \ge 2$ they use the $3\pi/2$ cones padded to $7\pi/4 \le 2\pi \le M\pi$. All downstream bounds in Section 5, Section 6, and Section 1 then go through unchanged.

---

### 3. Quantifier Adjustment in Proposition 5.7 (Section 5.4)

#### Source Statement
In Section 5.4, Proposition 5.7 states that for the limit set $\mathcal{J} = \mathcal{J}_t$ of the non-autonomous conformal IFS constructed in Section 5.3 for a fixed parameter $t < \delta$, one has $u(\mathcal{J}) \subseteq \mathcal{I}(f)$ and $\mathrm{HD}(\mathcal{J}) \ge \delta$.

#### Mathematical Note & Formalization
For a single fixed $t < \delta$, Equation (5.6) establishes positivity of the lower pressure $\underline{P}(t) \ge \log 2 > 0$, from which Theorem 4.1 (Bowen's formula) gives $\mathrm{HD}(\mathcal{J}_t) \ge t$ rather than $\mathrm{HD}(\mathcal{J}_t) \ge \delta$. Because $u(\mathcal{J}_t) \subseteq \mathcal{I}(f)$ holds for every $t < \delta$ and the desingularizing map $u$ preserves Hausdorff dimension on $\Omega$, taking the supremum as $t \uparrow \delta$ directly yields the intended lower bound $\dim_{\mathrm{H}}(\mathcal{I}(f)) \ge \delta$. This is formalized in `Papers/arxiv_2103_02254/LowerBound.lean` as `Papers.arxiv_2103_02254.le_dimH_meromorphicOrbitInSet_poleSeriesCriticalExponentLE` and `Papers.arxiv_2103_02254.le_dimH_meromorphicEscapingSet_of_inClassB`.
