# Parabolic Rectifiability, Tangent Planes and Tangent Measures (`arXiv:2103.16401v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pertti Mattila, *"Parabolic rectifiability, tangent planes and tangent measures"* (`arXiv:2103.16401v4`, https://arxiv.org/abs/2103.16401).

## Formalization Notes

This document records five statement discrepancies identified while formalizing Pertti Mattila, *"Parabolic rectifiability, tangent planes and tangent measures"* (`arXiv:2103.16401v4`, https://arxiv.org/abs/2103.16401) in Lean 4. For each item, the formalization provides both:

1. public counterexample and standing-hypothesis non-vacuity theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and
2. sharp amended theorems proved under standard Lean axioms that preserve all downstream arguments in the paper (in particular Corollary 3.4, Theorem 1.1, Theorem 4.12, Corollary 4.13, Theorem 6.1, Theorem 6.2, Theorem 7.1, and Examples 8.1–8.5).

---

### 1. Remark 3.2(2) (`main.tex:256–258`) and Proposition 4.11 (`main.tex:576–580`) for $3 \le m \le n$

- **Source text (`arXiv:2103.16401v4`, `main.tex:256–258`, `576–580`)**:
  Remark 3.2(2) states that for any horizontal $m$-Lipschitz graph $G = G_g$ over $A \subseteq V \in H(n, m)$, the temporal coordinate $f = P_t \circ g : A \to \mathbb{R}$ satisfies $|f(x) - f(y)| \le L^2 |x - y|^2$ and concludes $\mathcal{L}^1(P_t(G)) = 0$ without restricting $m$; Proposition 4.11 deduces that every $\mathcal{H}^m$-measurable horizontally LG $m$-rectifiable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ admits $N \subseteq \mathbb{R}$ with $\mathcal{L}^1(N) = 0$ and $\mathcal{H}^m(E \setminus P_t^{-1}(N)) = 0$.
- **Mechanism**:
  A $(1, 2)$-Hölder (quadratic-oscillation) map $f : A \subseteq \mathbb{R}^m \to \mathbb{R}$ sends sets of finite $\mathcal{H}^m$-measure to $\mathcal{L}^1$-null sets when $m \le 2$, because covering a bounded subset of $\mathbb{R}^m$ at scale $r$ requires $O(r^{-m})$ balls whose images have length $O(r^2)$ (giving total length $O(r^{2 - m})$). For $m \ge 3$ (Whitney's $C^1$-Sard phenomenon; `m < 2` is not required for quadratic oscillation on $m = 2$ compact sets via Vitali covering + Lebesgue differentiation at zero-derivative points, whereas $m = 3 > 2$ crosses the Sard threshold $k = m - 1$), taking a fat binary Cantor set $C \subseteq [0, 1]$ with $\mathcal{L}^1(C) \ge 1/2$ and gap scale $\ge c (10/21)^k$ at generation $k$, the octal-digit aggregation map $f : C^3 \times [0, 1]^{m - 3} \to [0, 1]$ satisfies $|f(u) - f(v)| = o(\|u - v\|^2)$ uniformly as $\|u - v\| \to 0$ (hence defines a compact horizontal $m\text{-}C^1$ and $(m, 50)$-Lipschitz graph $G \subseteq \mathbb{P}^n$ with $0 < \mathcal{H}^m(G) < \infty$), while $P_t(G) = [0, 1]$ and $f_*(\mathcal{L}^m \mathbin{\llcorner} A) \ll \mathcal{L}^1$, so $\mathcal{H}^m(G \setminus P_t^{-1}(N)) > 0$ for every $\mathcal{L}^1$-null set $N$.
- **Lean counterexamples & non-vacuity (`HorizontalGraphCounterexamples.lean`)**:
  - `Papers.arxiv_2103_16401.ParabolicSpace.exists_quadratic_bound_volume_image_pos`
  - `Papers.arxiv_2103_16401.ParabolicSpace.exists_horizontalGraph_time_image_pos_and_not_null_cover`
  - `Papers.arxiv_2103_16401.ParabolicSpace.not_forall_volume_image_t_eq_zero_of_three_le`
  - `Papers.arxiv_2103_16401.ParabolicSpace.not_forall_exists_null_time_set_of_three_le`
  - `Papers.arxiv_2103_16401.ParabolicSpace.nonvacuous_horizontalGraph_three_le`
- **Lean adjusted formulations (`LipschitzGraphs.lean`, `HorizontalVerticalGraphs.lean`)**:
  For $1 \le m \le 2$ (using parabolic Rademacher differentiability of horizontal Lipschitz graphs together with Vitali covering at $m = 2$):
  - `Papers.arxiv_2103_16401.ParabolicSpace.volume_image_eq_zero_of_quadratic_bound`
  - `Papers.arxiv_2103_16401.ParabolicSpace.volume_image_t_eq_zero_of_isHorizontalLipschitzGraph`
  - `Papers.arxiv_2103_16401.ParabolicSpace.exists_null_time_set_of_isHorizontallyLGRectifiable`
  Note that Corollary 3.4 ($\mathcal{H}^m(G \cap G') = 0$ for horizontal $G$ and vertical $G'$) holds for **all** $1 \le m \le n + 1$ via approximate tangent plane incompatibility (`Papers.arxiv_2103_16401.ParabolicSpace.hausdorffMeasure_inter_eq_zero_of_horizontal_vertical`), without relying on Proposition 4.11 when $m \ge 3$.

---

### 2. Lemma 3.3 (`main.tex:263–271`) and Theorem 6.1 (`main.tex:756–758`)

- **Source text (`arXiv:2103.16401v4`, `main.tex:263–271`, `756–758`)**:
  Lemma 3.3 states that if $G \subseteq \mathbb{P}^n$ is a vertical $m$-Lipschitz graph, then $\dim_{\mathrm{H}, E}(G) \le m - 1 / 2$ (and $\mathcal{H}^{n + 1}_E(G) = 0$ when $m = n + 1$); Theorem 6.1 repeats $\dim_{\mathrm{H}, E}(E) \le m - 1 / 2$ for vertically parabolic $m$-rectifiable sets.
- **Mechanism**:
  In the proof of Lemma 3.3 (`main.tex:268–270`), a parabolic $r$-ball on a vertical $m$-plane $V \in V(n, m)$ is a rectangle of $m - 2$ spatial sides $2 r$ and temporal height $2 r^2$. Covering its image in $\mathbb{R}^{n + 1}$ by Euclidean $r^2$-balls uses $O((r / r^2)^n) = O(r^{-n})$ balls after accounting for $1/2$-Hölder displacement in the $(n + 2 - m)$ transverse spatial directions of $V^\perp \subseteq H$. Since the Euclidean covering radius is $\rho = C r^2$, $(C r^{-n}) (r^2)^s = C r^{2 s - n}$ matches the $r^m$-packing bound at $2 s - n = m$, i.e. $s = (m + n) / 2$, which equals $m - 1 / 2$ in the codimension-$1$ case $m = n + 1$ and satisfies $(m + n) / 2 > m - 1 / 2$ whenever $2 \le m \le n$. Concretely, in $\mathbb{P}^2$ ($n = 2, m = 2$), over $V = T = \{0\} \times \mathbb{R}$, intertwining two $(9/20)^k$-Cantor spatial coordinates over a fat $(10/21)^m$-Cantor temporal domain yields a compact vertical $2\text{-}C^1$ and $(2, 15)$-Lipschitz graph $G$ with $0 < \mathcal{H}^2(G) < \infty$ whose spatial projection admits a $4/5$-Hölder surjection onto $[0, 1]^2$; hence $2 = \dim_{\mathrm{H}}([0, 1]^2) \le (5 / 4) \dim_{\mathrm{H}, E}(G)$, giving $\dim_{\mathrm{H}, E}(G) \ge 8 / 5 > 3 / 2 = 2 - 1 / 2$.
- **Lean counterexamples (`VerticalGraphCounterexamples.lean`)**:
  - `Papers.arxiv_2103_16401.ParabolicSpace.exists_verticalGraph_two_two_gt_euclideanDimH`
  - `Papers.arxiv_2103_16401.ParabolicSpace.not_forall_euclideanDimH_le_sub_half_vertical`
- **Lean adjusted formulations (`HorizontalVerticalGraphs.lean`, `EuclideanRectifiability.lean`)**:
  For all $2 \le m \le n + 1$, $\dim_{\mathrm{H}, E}(E) \le (m + n) / 2$ (specializing at $m = n + 1$ to $\dim_{\mathrm{H}, E}(E) \le m - 1 / 2$ and $\mathcal{H}^{n + 1}_E(E) = 0$), and $\mathcal{H}^m_E(E) = 0$ holds for every vertically parabolic $m$-rectifiable set across all $2 \le m \le n + 1$:
  - `Papers.arxiv_2103_16401.ParabolicSpace.euclideanDimH_le_of_isVerticalLipschitzGraph`
  - `Papers.arxiv_2103_16401.ParabolicSpace.euclideanHausdorff_eq_zero_of_isVerticalLipschitzGraph_top`
  - `Papers.arxiv_2103_16401.ParabolicSpace.IsVerticallyParabolicRectifiable.euclideanDimH_le`
  - `Papers.arxiv_2103_16401.ParabolicSpace.IsVerticallyParabolicRectifiable.euclideanDimH_le_codim_one`
  - `Papers.arxiv_2103_16401.ParabolicSpace.IsVerticallyParabolicRectifiable.euclideanHausdorff_eq_zero`

---

### 3. Section 4 Unpunctured AD-$m$-Regular Approximate Tangent Cone Display (`main.tex:408`)

- **Source text (`arXiv:2103.16401v4`, `main.tex:283`, `407–408`)**:
  Line 283 defines $X(p, V, s) = \{q \in \mathbb{P}^n : \|P_{V^\perp}(q - p)\| < s \|q - p\|\}$ with strict inequality $<$, so the vertex $p$ never belongs to $X(p, V, s)$ (consistent with the punctured difference $(G \setminus \{p\}) \setminus X(p, V, s) = \emptyset$ in Lemma 3.5(1), line 296, and line 343). On line 408, however, the geometric AD-$m$-regular characterization writes $E \cap B(a, r) \setminus X(a, V, s) = \emptyset$ without puncturing $a$, which fails whenever $a \in E$.
- **Lean counterexamples & non-vacuity (`Counterexamples.lean`)**:
  - `Papers.arxiv_2103_16401.ParabolicSpace.isADRegular_and_approxTangent_sdiff_cone_nonempty`
  - `Papers.arxiv_2103_16401.ParabolicSpace.not_forall_adRegular_approxTangent_sdiff_cone_eq_empty`
- **Lean adjusted formulation (`ApproxTangentPlanes.lean`)**:
  Puncturing the basepoint $((E \setminus \{a\}) \cap B(a, r)) \setminus X(a, V, s) = \emptyset$ when $a \in E$:
  - `Papers.arxiv_2103_16401.ParabolicSpace.isParabolicApproxTangentPlaneAt_iff_of_isADRegular`

---

### 4. Theorem 4.5 (`main.tex:466–472`), Implication `(2) ⇒ (1)`

- **Source text (`arXiv:2103.16401v4`, `main.tex:466–472`)**:
  Theorem 4.5 states for an arbitrary Radon measure $\mu$ on $\mathbb{P}^n$ and integer $m$ that `(1)` $\mu$-a.e. $a$ admits an $m$-flat measure $\nu$ with $\mathrm{Tan}(\mu, a) = \{c \nu : 0 < c < \infty\}$ is equivalent to `(2)` $\mu$ has a unique tangent measure (up to positive scalar) at $\mu$-a.e. $a$.
- **Mechanism**:
  Condition `(2)` does not mention the dimension $m$. Even for the smooth non-atomic compactly supported finite Radon measure $\mu = \mathcal{L}^{n+1} \mathbin{\llcorner} \overline{B}(0, 1)$ on $\mathbb{P}^n$ (where every $\nu \in \mathrm{Tan}(\mu, a)$ at interior points is non-atomic with $\nu(\{0\}) = 0$), $\mathrm{Tan}(\mu, a) = \{c \cdot \mathcal{L}^{n+1} : c > 0\}$ at $\mu$-a.e. $a$; since $\mathcal{L}^{n+1}$ scales homogeneously of degree $n + 2$, it is not an $m$-flat measure for any $1 \le m \le n + 1$. Likewise, for the atomic measure $\mu = \delta_0$, $\mathrm{Tan}(\delta_0, 0) = \{c \delta_0 : c > 0\}$ contains no $m$-flat measure. (Theorem 4.5 cites `[Mat05]`, Theorem 3.2 without an inline proof; passing from a closed homogeneous subgroup $G \le \mathbb{P}^n$ to a plane of dimension $m$ requires $m$-dimensional upper/lower density bounds pinning the homogeneous dimension of $G$ to $m$, as holds automatically for $\mu = \mathcal{H}^m \mathbin{\llcorner} E$ in Theorem 1.1 and Theorem 4.12.)
- **Lean counterexamples (`Counterexamples.lean`)**:
  - `Papers.arxiv_2103_16401.ParabolicSpace.tangentMeasures_volume_eq_ray`
  - `Papers.arxiv_2103_16401.ParabolicSpace.exists_radon_uniqueTangent_not_ae_isFlatMeasure`
  - `Papers.arxiv_2103_16401.ParabolicSpace.tangentMeasures_dirac_zero_not_isFlatMeasure`
- **Lean adjusted formulations (`UniqueTangentSubgroup.lean`)**:
  - `Papers.arxiv_2103_16401.ParabolicSpace.ae_tangentMeasures_eq_ray_homogeneous_of_hasUniqueTangentMeasure` (general subgroup ray theorem for arbitrary locally finite Radon measures)
  - `Papers.arxiv_2103_16401.ParabolicSpace.ae_hasUniqueTangentMeasure_iff_ae_isFlatMeasure_of_density_bounds` (under $0 < \Theta^{*m}(\mu, a) < \infty$ $\mu$-a.e.)
  - `Papers.arxiv_2103_16401.ParabolicSpace.ae_hasUniqueTangentMeasure_restrict_iff_ae_isFlatMeasure` (specialized to $\mu = \mathcal{H}^m \mathbin{\llcorner} E$)

---

### 5. Definition 5.1 (`main.tex:606–612`) and Lemma 5.4 (`main.tex:717–719`)

- **Source text (`arXiv:2103.16401v4`, `main.tex:606–612`, `717–719`)**:
  Definition 5.1 defines parabolic differentiability of $g : A \subseteq V \to V^\perp$ using "a linear mapping $\Lambda_p : V \cap H \to V^\perp$" (without restricting the image of $\Lambda_p$ to the spatial subspace $V^\perp \cap H$, i.e. homogeneous group homomorphisms), and Lemma 5.4 asserts that if $g : A \to V^\perp$ is parabolically differentiable everywhere on $A$, then $G_g$ is LG $m$-rectifiable.
- **Mechanism**:
  When $V \in H(n, m)$ is horizontal, $T \subseteq V^\perp$. If an ordinary linear map $\Lambda : V \cap H \to V^\perp$ is allowed a nonzero $T$-component, $\Lambda$ has parabolic homogeneity degree $1/2$ rather than $1$: in $\mathbb{P}^1$ ($n = 1, m = 1$) with $V = H = \mathbb{R} \times \{0\}$ and $A = [0, 1] \times \{0\}$, the map $g(x, 0) = (0, x) \in T = V^\perp$ satisfies $g(q) - g(p) - \Lambda(q - p) = 0$ identically for $\Lambda(u, 0) = (0, u)$, yet $G_g = \{(x, x) : x \in [0, 1]\}$ has $\mathcal{H}^1(G_g) = \infty$ and $\mathcal{L}^1(P_t(G_g)) = 1$, so $G_g$ is not LG $1$-rectifiable (the proof of Lemma 5.4 at lines 729, 733–737 implicitly assumes $\|\Lambda_p(v)\| \le M \|v\|$ with respect to the parabolic norm, which holds if and only if $\mathrm{im}(\Lambda_p) \subseteq V^\perp \cap H$).
- **Lean counterexample (`Counterexamples.lean`)**:
  - `Papers.arxiv_2103_16401.ParabolicSpace.HasUnrestrictedParabolicDerivWithinAt`
  - `Papers.arxiv_2103_16401.ParabolicSpace.exists_unrestrictedParabolicDeriv_not_isLGRectifiable`
- **Lean adjusted formulations (`RectifiabilityDefs.lean`, `ParabolicDifferentiability.lean`)**:
  Requiring homogeneous differentials $\Lambda_p : V \cap H \to V^\perp \cap H$ (equivalently group homomorphisms commuting with $\delta_r$, matching Theorem 5.2 line 631):
  - `Papers.arxiv_2103_16401.ParabolicSpace.HasParabolicDerivWithinAt`
  - `Papers.arxiv_2103_16401.ParabolicSpace.isLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt`

## Source & Attribution

- **Title**: *Parabolic rectifiability, tangent planes and tangent measures*
- **Author(s)**: Pertti Mattila
- **Copyright**: Copyright © 2021 Pertti Mattila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16401 (`arXiv:2103.16401v4`, `arXiv:2103.16401`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2103_16401` (primarily within `ParabolicSpace`) and are proved under standard Lean axioms:

- **Sections 1–6 & 8 (`main.tex` lines 136–835, 893–1170)**: Every numbered and unnumbered definition, remark, lemma, proposition, theorem, corollary, and example in the compiled source of `arXiv:2103.16401v4` is formalized on genuine parabolic metric spaces $\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$ (`d((x, t), (y, u)) = (\|x - y\|^2 + |t - u|)^{1/2}`), homogeneous subspaces $P(n, m) = H(n, m) \cup V(n, m)$, parabolic and Euclidean Hausdorff measures ($\mathcal{H}^s$, $\mathcal{H}^s_E$), vague Radon measure limits (`C_c(ParabolicSpace n, ℝ)`), parabolic $C^1$ / Lipschitz graphs, and Ambrosio–Kirchheim metric rectifiability.
- **Section 7 (`main.tex` lines 836–891)**: Subsection 7.2 (Theorem 7.1 and Theorem 7.2) is formalized directly in $\mathbb{P}^n$ under standard Lean axioms (`MetricRectifiability.lean`). Subsections 7.1 (*Uniform rectifiability*, lines 838–849) and 7.3 (*Heisenberg groups*, lines 880–891) are narrative comparisons to external literature containing no new definitions or theorem statements.
- **Statement discrepancies (`## Formalization Notes`)**: Five statement discrepancies identified during formalization (Remark 3.2(2) and Proposition 4.11 for $3 \le m \le n$; Lemma 3.3 and Theorem 6.1 on Euclidean Hausdorff dimension of vertical graphs; the unpunctured AD-$m$-regular cone display at line 408; Theorem 4.5 `(2) ⇒ (1)` without dimension-pinning density hypotheses; and Definition 5.1 / Lemma 5.4 under unrestricted linear differentials) are accompanied by formal counterexamples, standing-hypothesis non-vacuity witnesses, and sharp amended theorems proved under standard Lean axioms. See `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Space.lean` | Parabolic space `ParabolicSpace n`, Korányi-type metric, dilations $\delta_r$, blow-ups $T_{a, r}$, $(n+2)$-Ahlfors regularity |
| `Planes.lean` | Horizontal/vertical planes $H(n, m)$, $V(n, m)$, $P(n, m)$, `orthCompl`, `proj`, Pythagorean identity `(2.1)`, Grassmannian metric $D(V, W)$ |
| `HausdorffDensities.lean` | Euclidean vs. parabolic Hausdorff measures (Lemma 2.1), parabolic densities $\Theta^{*s}, \Theta_*^s$, Theorem 2.2 |
| `PlaneMeasures.lean` | Plane Lebesgue scaling $p(V)$ (Lemma 2.3), plane densities (Lemma 2.4), flat Radon measures |
| `ParabolicBesicovitch.lean` | Parabolic dyadic/anisotropic box Vitali covering family and Radon–Nikodym differentiation on $\mathbb{P}^n$ |
| `TangentMeasures.lean` | Vague topology on Radon measures, `tangentMeasures`, compactness, Preiss blow-up shifting, localization (Lemma 4.6) |
| `TangentMeasureClassification.lean` | Radial bump smoothing and conical scaling invariance of unique tangent measures |
| `UniqueTangentSubgroup.lean` | Closed homogeneous subgroup support classification and amended Theorem 4.5 |
| `RectifiabilityDefs.lean` | Parabolic Lipschitz/$C^1$ graphs, cones $X(p, V, s)$ (Lemma 3.5), approximate tangent planes, LG/$(m, L)$/$C^1G$/parabolic/Euclidean/AK rectifiability |
| `LipschitzGraphs.lean` | Bilipschitz graph map (Remark 3.2(1)), Kirszbraun-type extension, AD-$m$-regularity, horizontal Rademacher differentiation, $m \le 2$ Sard bound |
| `ConeRectifiability.lean` | Cone continuity, Lemma 3.9, and Theorem 3.8 |
| `ApproxTangentPlanes.lean` | Repaired AD-$m$-regular cone criterion, Lemma 4.2, and Lemma 4.3 |
| `HorizontalVerticalGraphs.lean` | Repaired Remark 3.2(2) ($m \le 2$), amended Lemma 3.3, Corollary 3.4, amended Proposition 4.11 |
| `WeierstrassHolder.lean` | Sawtooth Weierstrass $1/2$-Hölder curve with chord oscillation lower bounds (for Example 8.1 and Example 8.2(1)) |
| `SingularHolder.lean` | $1/2$-Hölder curve with divergent $L^2$ difference-quotient integral on a positive-measure Cantor-like set (for Example 8.2(2)) |
| `ExamplesWeierstrass.lean` | Example 8.1 (also referenced after Definition 3.7) and Example 8.2 |
| `ExamplesCantor.lean` | Example 8.3: compact Euclidean $m$-rectifiable set that is purely parabolic $m$-unrectifiable |
| `RectifiableDecompositions.lean` | Rectifiable/purely unrectifiable decompositions, horizontal slice criteria, dimension obstructions ($m = 1$ vs. $m = n + 1$) |
| `TangentGraphDensity.lean` | Lemma 4.7, Lemma 4.8, and Theorem 4.9 |
| `TangentRectifiability.lean` | Approximate tangent plane and flat tangent measure equivalences for LG, horizontal LG, and vertical LG rectifiability |
| `ParabolicDifferentiability.lean` | Theorem 5.2 and amended Lemma 5.4: Whitney/Stepanov $C^1G \Leftrightarrow \mathrm{LG}$ equivalence |
| `MainRectifiabilityEquivalences.lean` | Theorem 1.1, Theorem 4.12, and Corollary 4.13 ($H \cup V$ decomposition) |
| `EuclideanRectifiability.lean` | Amended Theorem 6.1: parabolic $m$-rectifiability implies Euclidean $m$-rectifiability and sharp vertical dimension bounds |
| `EuclideanConesAndRectifiability.lean` | Lemma 6.3 and Theorem 6.2: Euclidean $m$-rectifiability implies parabolic $(m+1)$-rectifiability |
| `MetricRectifiability.lean` | Theorem 7.1 and Theorem 7.2: Ambrosio–Kirchheim metric $m$-rectifiability in $\mathbb{P}^n$ |
| `ExamplesHorizontalCantor.lean` | Example 8.5: compact horizontally parabolic $m$-rectifiable Lipschitz graph with uncountable Cantor time projection |
| `ExamplesVertical.lean` | Example 8.4: compact vertically parabolic $2$-rectifiable set in $\mathbb{P}^1$ with no Euclidean approximate tangent $1$-plane |
| `HorizontalGraphCounterexamples.lean` | Counterexamples and non-vacuity witnesses for Remark 3.2(2) and Proposition 4.11 when $3 \le m \le n$ |
| `VerticalGraphCounterexamples.lean` | Counterexamples for Lemma 3.3 and Theorem 6.1 in $\mathbb{P}^2$ ($n = m = 2$) |
| `Counterexamples.lean` | Counterexamples for `main.tex:408` (AD-$m$-regular cone), Theorem 4.5 `(2) ⇒ (1)`, and Definition 5.1 / Lemma 5.4 |

## Source Correspondence (`main.tex` ↔ Lean 4)

All declarations below are inside `Papers.arxiv_2103_16401.ParabolicSpace`.

| Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| **Section 1: Introduction** | |
| Theorem 1.1 (L141–150) | `parabolicRectifiable_tfae` |
| Definition (Parabolic $m$-rectifiability, L152–154) | `IsParabolicRectifiable` |
| **Section 2: Preliminaries** | |
| Parabolic space $\mathbb{P}^n$, norm $\|(x, t)\|$, dilations $\delta_r$ (L175–183) | `ParabolicSpace`, `homNorm`, `dilate`, `blowUp` |
| Lemma 2.1 (L184–189) | `euclideanHausdorff_le_hausdorffMeasure`, `exists_pos_mul_hausdorffMeasure_succ_le_euclideanHausdorff`, `exists_hausdorffMeasure_comparison` |
| Densities $\Theta^{*s}, \Theta_*^s$ and Theorem 2.2 (L191–203) | `upperDensity`, `lowerDensity`, `density`, `ae_upperDensity_bounds_and_eq_zero` |
| Homogeneous planes $H(n, m), V(n, m), P(n, m)$, `(2.1)` (L205–218) | `IsHorizontalPlane`, `IsVerticalPlane`, `IsHomogeneousPlane`, `homNorm_sq_eq_proj_add_orthCompl`, `dist_homogeneousPlane_eq` |
| Lemma 2.3 (L220–226) | `hausdorffMeasure_restrict_eq_smul_planeLebesgue`, `hausdorffMeasure_inter_closedBall_eq` |
| Lemma 2.4 (L232–234) | `ae_hasParabolicDensity_of_subset_plane`, `ae_density_eq_of_subset_plane` |
| **Section 3: Lipschitz graphs, cones and rectifiable sets** | |
| Definition 3.1 (L246–249) | `IsLipschitzGraphOver`, `IsLipschitzGraphWith`, `IsLipschitzGraph`, `IsHorizontalLipschitzGraph`, `IsVerticalLipschitzGraph` |
| Remarks 3.2(1)–(3) (L251–262) | `dist_le_dist_graphMap`, `dist_graphMap_le`, `IsParabolicLipschitzGraphFun.isADRegular_parabolicGraph`; $m \le 2$: `volume_image_t_eq_zero_of_isHorizontalLipschitzGraph`; $m \ge 3$ counterexample: `exists_horizontalGraph_time_image_pos_and_not_null_cover`; local Euclidean comparison: `lipschitzOnWith_toEuclidean_graphMap_of_isHorizontalPlane`, `isVerticalLipschitzGraphWith_inter_closedBall_of_euclideanLipschitz` |
| Lemma 3.3 (L263–271) | Adjusted formulation: `euclideanDimH_le_of_isVerticalLipschitzGraph`, `euclideanHausdorff_eq_zero_of_isVerticalLipschitzGraph_top`; counterexample: `exists_verticalGraph_two_two_gt_euclideanDimH` |
| Corollary 3.4 (L273–279) | `hausdorffMeasure_inter_eq_zero_of_horizontal_vertical` |
| Parabolic cones $X(p, V, s)$ and Lemma 3.5 (L281–306) | `parabolicCone`, `parabolicGraph_diff_singleton_subset_parabolicCone`, `isLipschitzGraphOver_of_subset_parabolicCone` |
| Definition 3.6 (L312–316) & Definition 3.7 (L318–322) | `IsLGRectifiable`, `IsPurelyLGUnrectifiable`, `IsParabolicLipRectifiableWith`, `IsPurelyParabolicLipUnrectifiableWith` |
| Theorem 3.8 (L331–340) & Lemma 3.9 (L349–358) | `ae_cone_density_zero_of_isParabolicLipRectifiableWith`, `isParabolicLipRectifiableWith_of_ae_cone_density_zero`, `exists_cone_unrectifiable_ball_bound` |
| **Section 4: Approximate tangent planes and tangent measures** | |
| Definition 4.1 (L401–404) & AD-$m$-regular cone remark (L408) | `IsParabolicApproxTangentPlaneAt`, `isParabolicApproxTangentPlaneAt_iff_of_isADRegular`; unpunctured counterexample: `isADRegular_and_approxTangent_sdiff_cone_nonempty` |
| Lemma 4.2 (L410–416) & Lemma 4.3 (L425–427) | `ae_isParabolicApproxTangentPlaneAt_iff_tendsto_infDist`, `ae_unique_isParabolicApproxTangentPlaneAt` |
| Tangent measures (L458–460) & Theorem 4.5 (L466–472) | `tangentMeasures`, `HasUniqueTangentMeasure`, `ae_hasUniqueTangentMeasure_iff_ae_isFlatMeasure_of_density_bounds`, `ae_hasUniqueTangentMeasure_restrict_iff_ae_isFlatMeasure`; unrestricted counterexample: `exists_radon_uniqueTangent_not_ae_isFlatMeasure` |
| Lemma 4.6 (L476–482), Lemma 4.7 (L488–490), Lemma 4.8 (L503–506) | `tangentMeasures_restrict_eq`, `ae_tangentMeasures_eq_of_absolutelyContinuous`, `ae_closure_image_proj_support_eq_of_isParabolicLipschitzGraphFun`, `ae_isParabolicApproxTangentPlaneAt_of_tangentMeasures_eq_flat_ray`, `ae_support_subset_of_isParabolicApproxTangentPlaneAt` |
| Theorem 4.9 (L529–532) | `ae_hasParabolicDensity_of_isLGRectifiable`, `ae_density_eq_of_isLGRectifiable` |
| Definition 4.10 (L568–572) & Proposition 4.11 (L578–580) | `IsHorizontallyLGRectifiable`, `IsVerticallyLGRectifiable`, `IsHorizontallyParabolicRectifiable`, `IsVerticallyParabolicRectifiable`; $m \le 2$: `exists_null_time_set_of_isHorizontallyLGRectifiable`; $m \ge 3$ counterexample: `not_forall_exists_null_time_set_of_three_le` |
| Theorem 4.12 (L586–594) & Corollary 4.13 (L598–600) | `horizontallyParabolicRectifiable_tfae`, `verticallyParabolicRectifiable_tfae`, `IsParabolicRectifiable.exists_horizontal_vertical_decomposition`, `exists_unique_horizontal_vertical_parabolicRectifiable_decomposition` |
| **Section 5: Parabolic differentiability** | |
| Definition 5.1 (L606–612) & Definition 5.3 (L704–706) | `HasParabolicDerivWithinAt`, `ParabolicDifferentiableWithinAt`, `IsParabolicC1Graph`, `IsC1GRectifiable`; unrestricted predicate: `HasUnrestrictedParabolicDerivWithinAt` |
| Theorem 5.2 (L620–622) & Lemma 5.4 (L717–719) | `ae_parabolicDifferentiableWithinAt_of_isLGRectifiable`, `isLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt`, `isC1GRectifiable_iff_isLGRectifiable`; unrestricted counterexample: `exists_unrestrictedParabolicDeriv_not_isLGRectifiable` |
| **Section 6: Euclidean rectifiability** | |
| Theorem 6.1 (L756–758) | `IsParabolicRectifiable.isEuclideanRectifiable`, `IsVerticallyParabolicRectifiable.euclideanHausdorff_eq_zero`, `IsVerticallyParabolicRectifiable.euclideanDimH_le`; counterexample to $m - 1/2$: `not_forall_euclideanDimH_le_sub_half_vertical` |
| Theorem 6.2 (L773–779) & Lemma 6.3 (L783–787) | `IsEuclideanRectifiable.isVerticallyParabolicRectifiable_succ`, `IsEuclideanRectifiable.isParabolicRectifiable_succ`, `hausdorffMeasure_succ_eq_zero_of_ae_approxTangent_le_horizontal`, `exists_euclideanCone_inter_closedBall_subset_parabolicCone` |
| **Section 7: Other notions of rectifiability** | |
| Theorem 7.1 (L856–858) & Theorem 7.2 (L864–866) | `isHorizontallyParabolicRectifiable_iff_isAmbrosioKirchheimRectifiable`, `hausdorffMeasure_image_eq_zero_of_lipschitzOnWith` |
| **Section 8: Examples** | |
| Example 8.1 (L898–900) | `exists_lipschitzGraph_not_parabolicRectifiable`, `isPurelyLGUnrectifiable_weierstrassGraph` |
| Example 8.2 (L936–938) | `exists_parabolicRectifiable_inter_regularVerticalLipschitzGraph_null` |
| Example 8.3 (L1079–1080) | `exists_compact_euclideanRectifiable_not_isParabolicRectifiable` |
| Example 8.4 (L1112–1113, (8.2)) | `exists_compact_verticallyParabolicRectifiable_not_isEuclideanRectifiable`, `hausdorffMeasure_two_eq_volume_image_t_of_subset_ex3Set` |
| Example 8.5 (L1154–1156) | `exists_compact_horizontallyParabolicRectifiable_lipschitzGraph_uncountable_t` |
