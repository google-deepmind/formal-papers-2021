# Contractions, Inwardness, Tool Theorems (`arXiv:2104.12393v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lech Pasicki's preprint *Contractions, inwardness, tool theorems* (`arXiv:2104.12393v1`, `main.tex`).

## Source & Attribution

- **Title**: *Contractions, inwardness, tool theorems*
- **Author(s)**: Lech Pasicki
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.12393 (`arXiv:2104.12393v1`, submitted 2021-04-26); arXiv math.GN (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

Every definition, lemma, proposition, theorem, and corollary in `main.tex` is formalized inside `namespace Papers.arxiv_2104_12393` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom `axiom` declarations.

- **Open problem (``)**: Problem 2.9 asks whether every bounded compact-valued Hausdorff-nonexpansive correspondence on a complete bead space admits a sequence $(x_n)$ with $\lim_{n \to \infty} d(x_n, F(x_n)) = 0$. This open property is defined as the `Prop` predicate `Papers.arxiv_2104_12393.BeadNonexpansiveApproxFixedPtProperty`, and `exists_fixedPt_of_beadNonexpansiveApproxFixedPtProperty` proves the conditional extension of Theorem 2.7 under that hypothesis.
- **Source discrepancies**: Five statement discrepancies in `arXiv:2104.12393v1`—(1) Lemma 1.1 at $\alpha = 0$ without closed values, (2) the $\widetilde{I}_X(x)$ display and Lemma 3.5 without $t \neq x$ (and $X \subseteq C$), (3) topological versus uniform metric equivalence in Theorem 3.8, (4) the target-set index $v \in F(x)$ versus $v \in F(z)$ in `\eqref{co16}`, `\eqref{co18}`, and `\eqref{co20}`, and (5) the omitted lower-semicontinuity hypothesis on $(x, t) \mapsto d(x, t)$ in Theorem 3.12—are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2104_12393.BeadNonexpansiveApproxFixedPtProperty` (``, passed as an explicit `Prop` hypothesis to `Papers.arxiv_2104_12393.exists_fixedPt_of_beadNonexpansiveApproxFixedPtProperty`).

## Module Map

- [`Papers/arxiv_2104_12393.lean`](Papers/arxiv_2104_12393/): top-level entry module importing all four paper modules.
- [`Papers/arxiv_2104_12393/Contractions.lean`](Papers/arxiv_2104_12393/Contractions.lean): introductory Banach and Nadler fixed-point theorems (``, ``) and Section 1 generalized contractive step conditions (`IsAlphaStepMap.isAlphaEpsStep_zero`, orbit Cauchy-sequence lemmas, lower semicontinuity of point-to-set distances, fixed-point theorems ``–``), the $\alpha = 0$ counterexample to Lemma 1.1 (`lemma11_literal_counterexample`), and the separating witness `jumpShrinkMap` on $[0, 1]$ (`isAlphaStepMap_jumpShrinkMap`).
- [`Papers/arxiv_2104_12393/Nonexpansive.lean`](Papers/arxiv_2104_12393/Nonexpansive.lean): Lim's fixed-point theorem (``) and Section 2 bead spaces, asymptotic centers, regular and almost-convergent sequences, nonexpansive fixed-point theorems (``–``, including `exists_isRegularSeq_approx_center_of_isDistShrinkStep`), nearest-point selections (``), the Problem 2.9 conditional corollary (``), and a non-degenerate witness on $[-1, 1]$.
- [`Papers/arxiv_2104_12393/ToolTheorems.lean`](Papers/arxiv_2104_12393/ToolTheorems.lean): Section 3 variational and metric-graph tool theorems (``, ``, ``, ``, ``), the direct equivalence between Caristi's theorem and Pasicki's first tool theorem, the two-point counterexample for literal $v \in F(x)$ in `\eqref{co16}` and `\eqref{co20}` (`twoPointSwapMap` / `tool2_literal_counterexample`), the $[1, \infty)$ counterexample showing the necessity of uniform rather than mere topological metric equivalence in Theorem 3.8 (`recipShiftMap` / `tool2_topological_equiv_counterexample`), and the $[0, 1]$ counterexample showing the necessity of lower semicontinuity of $(x, t) \mapsto d(x, t)$ in Theorem 3.12 (`unitJumpMap` / `tool3_without_lsc_counterexample`).
- [`Papers/arxiv_2104_12393/InwardMappings.lean`](Papers/arxiv_2104_12393/InwardMappings.lean): Section 3 generalized inwardness distance-drop lemmas (``) and the $t = x$ counterexample (`lemma35_at_self_counterexample`), Maciejewski's inward inclusion theorem, generalized inward contraction fixed-point theorems and Zorn-constructed convergent graph sequences (``, ``, ``, ``, ``, ``, `exists_convergent_sequences_from_genInward_cor311`), the $\{0, 3\}$ counterexample for literal $v \in F(x)$ in `\eqref{co18}` (`co18CounterexampleMap` / `co18_literal_counterexample`), the compact-space distance-drop theorem (``), and non-degenerate witnesses on $[0, 1]$.

## Reusable Library Modules

General, paper-independent infrastructure developed alongside this formalization is housed in `PaperLib`:
- `PaperLib.Topology.FixedPoint.Nadler`: closed-bounded-valued and compact-valued correspondences, multivalued contractions, and Nadler's fixed-point theorem.
- `PaperLib.Topology.FixedPoint.BeadSpace`: metric bead spaces, closed-ball characterization, uniform convexity equivalence, asymptotic radii and centers, Goebel's regular subsequence theorem, Pasicki's almost-convergence lemma, and Lim's multivalued fixed-point theorem.
- `PaperLib.Topology.FixedPoint.Caristi`: Caristi's fixed-point theorem, Pasicki's multivalued Caristi variational principle, equivalence bridges, and sharpness counterexamples.
- `PaperLib.Topology.FixedPoint.InwardSet`: punctured metric segments, Halpern inward and weakly inward sets, Maciejewski's generalized inward sets and inclusion theorem, the generalized-inward distance-drop lemma, and closed-graph and infimum-distance semicontinuity results for upper semicontinuous and Hausdorff-continuous correspondences.

## Formalization Notes

The following five statement discrepancies were identified while formalizing Lech Pasicki, *Contractions, inwardness, tool theorems* (`arXiv:2104.12393v1`, `main.tex`). Each has a compiling counterexample and sharp repaired theorem(s) in the formalization.

### 1. Lemma 1.1 (``, `main.tex:164-169`): Omission of $\alpha \neq 0$ or Closed Values

- **Compiled statement (`arXiv:2104.12393v1`)**: Lemma 1.1 states that if $(X, d)$ is a metric space and $F : X \to 2^X$ satisfies `\eqref{co3}`—for each $x \in X$ there exists $y \in F(x)$ with $d(y, F(y)) \le \alpha d(y, x) \le (\alpha + \varepsilon) d(x, F(x))$—with $\alpha + \varepsilon < 1$, then there exists a Cauchy sequence $(x_n)_{n \in \mathbb{N}}$ with $x_{n+1} \in F(x_n)$. Its proof begins with the sentence *"It is sufficient to consider $\alpha > 0$."*
- **Discrepancy**: When $\alpha = 0$ and the values $F(x)$ are not closed, `\eqref{co3}` reduces to finding $y \in F(x)$ with $d(y, F(y)) = 0$, which does not prevent $y$ from advancing by a uniform positive step at every iteration.
- **Counterexample**: `Papers.arxiv_2104_12393.lemma11_literal_counterexample` (via `Papers.arxiv_2104_12393.lemma11CounterexampleMap` on $X = \mathbb{R}$, defined by $F(k) = (k, k + 1/2) \cup \{k + 2\}$ for $k \in \mathbb{Z}$ and $F(x) = \{\lceil x \rceil + 2\}$ for $x \notin \mathbb{Z}$) has nonempty bounded values and satisfies `IsAlphaEpsStep 0 (1 / 2)` ($\alpha + \varepsilon = 1/2 < 1$), yet every orbit satisfies $x_{n+2} \ge x_n + 2$ (`Papers.arxiv_2104_12393.not_exists_cauchySeq_orbit_lemma11CounterexampleMap`).
- **Repaired statements**:
  - `Papers.arxiv_2104_12393.exists_cauchySeq_orbit_of_isAlphaEpsStep`: assumes $\alpha \neq 0$ and $\alpha + \varepsilon < 1$ (valid for all $\alpha < 0$ and all $\alpha > 0$ without closedness).
  - `Papers.arxiv_2104_12393.exists_cauchySeq_orbit_of_isAlphaEpsStep_of_isClosed`: assumes closed nonempty values and $\alpha + \varepsilon < 1$ (including $\alpha = 0$), which matches the hypotheses of Theorem 1.4 (``).

### 2. Definition of $\widetilde{I}_X(x)$ and Lemma 3.5 (``, `main.tex:580-584, 593-604, 630`): Omission of $t \neq x$ (and $\exists z \in X$ / $X \subseteq C$)

- **Compiled statement (`arXiv:2104.12393v1`)**: The display on `main.tex:581-583` writes $\widetilde{I}_X(x) = \{t \in Y : \text{for each } \beta > 0 \text{ there exists an } s \in (x, t] \text{ such that } d(z, s) \le \beta d(x, s)\}$, omitting the existential quantifier $\exists z \in X$ as well as the self-point $t = x$ (compare Maciejewski, *J. Math. Anal. Appl.* 330 (2007), p. 1209). Lemma 3.5 (`main.tex:595-603`) then states that for $x \in X \subset C$ and each $\varepsilon > 0$, $t \in C \cap \widetilde{I}_X(x)$ (without $t \neq x$), there exists $z \in X \setminus \{x\}$ with $(1 - \varepsilon) d(x, z) \le d(x, t) - d(z, t)$, and similarly $(1 - \varepsilon) d(x, z) \le d(x, C) - d(z, C)$ when $t$ is the nearest point of $C$ to $x$; line 630 then applies Lemma 3.5 to $C = F(x)$, where $X \subseteq C$ need not hold.
- **Discrepancy**: Under Maciejewski's generalized inward set (`Metric.genInwardSet`, which includes $t = x$ so $X \subseteq \widetilde{I}_X(x)$), Lemma 3.5 fails at $t = x$: when $t = x \in X \subseteq C$, $d(x, t) - d(z, t) = -d(z, x) < 0$ and $d(x, C) - d(z, C) = 0 - 0 = 0$ for all $z \in X \setminus \{x\}$, whereas $(1 - \varepsilon) d(x, z) > 0$ for $\varepsilon \in (0, 1)$.
- **Counterexample**: `Papers.arxiv_2104_12393.lemma35_at_self_counterexample` takes $X = C = [0, 1] \subseteq \mathbb{R}$, $x = t = 0 \in [0, 1] \cap \widetilde{I}_{[0, 1]}(0)$, and $\varepsilon = 1/2$, proving $d(0, 0) = d(0, [0, 1])$ and refuting both distance-drop conclusions for all $z \in [0, 1] \setminus \{0\}$.
- **Repaired statements**: `Papers.arxiv_2104_12393.genInward_dist_drop` and `Papers.arxiv_2104_12393.genInward_nearest_infDist_drop` explicitly include `htx : t ≠ x`, and `genInward_nearest_infDist_drop` omits the unnecessary inclusion $X \subseteq C$.

### 3. Theorem 3.8 (``, `main.tex:662`): Topological vs. Uniform Equivalence of $\delta$ and $d$

- **Compiled statement (`arXiv:2104.12393v1`)**: Theorem 3.8 states that $F : X \to 2^Y$ has closed graph (with $(Y, d)$ complete) and $\delta$ is *"a metric on $X \cup F(X)$ equivalent to $d$."*
- **Discrepancy**: Mere topological equivalence of $\delta$ and $d$ on $S = X \cup F(X)$ does not imply that a $\delta$-Cauchy sequence in $S$ is $d$-Cauchy or converges in $Y$; the proof on `main.tex:684-685, 690` relies on uniform equivalence so that $\delta$-Cauchy sequences $(x_n), (t_n)$ converge in $(Y, d)$ to a point $(x, t) \in \mathrm{graph}(F)$.
- **Counterexample**: `Papers.arxiv_2104_12393.tool2_topological_equiv_counterexample` takes $X = [1, \infty) \subseteq \mathbb{R}$ (`recipShiftSet`), $F(x) = \{x + 1/x\}$ (`recipShiftMap`), and $\delta(a, b) = |1/(4a) - 1/(4b)|$ on $S = X \cup \bigcup_{x \in X} F(x)$. Then $\delta$ induces the Euclidean subspace topology on $S$, $F$ is nonempty-valued with closed graph in $\mathbb{R} \times \mathbb{R}$, and the repaired condition `\eqref{co16}` holds with $v \in F(z)$ and $k = 1$, yet $F$ has no fixed point.
- **Repaired statements**: `Papers.arxiv_2104_12393.exists_mem_tool2_th38` requires uniform equivalence (`hmS : mS.toUniformSpace = instUniformSpaceSubtype`), and `Papers.arxiv_2104_12393.exists_mem_tool2_th38_of_biLipschitz` specializes it to bi-Lipschitz equivalent metrics.

### 4. Equations `\eqref{co16}`, `\eqref{co18}`, and `\eqref{co20}` (`main.tex:666, 723, 783`): Target Membership $v \in F(x)$ vs. $v \in F(z)$

- **Compiled statements (`arXiv:2104.12393v1`)**: In Theorem 3.8 (`\eqref{co16}`, `main.tex:666`), Theorem 3.9 (`\eqref{co18}`, `main.tex:723`), and Theorem 3.12 (`\eqref{co20}`, `main.tex:783`), the existential clause is typeset as *"for each $x \in X \setminus F(x)$, $t \in F(x)$ there exist $z \in X \setminus \{x\}$, $v \in F(x)$ such that ..."*.
- **Discrepancy**: Requiring $v \in F(x)$ rather than $v \in F(z)$ is a typographical slip: in the proof of Theorem 3.8 (`main.tex:673, 703`) and Theorem 3.12 (`main.tex:808, 813`), $(z, v)$ is placed into $A \subseteq \mathrm{graph}(F)$, which requires $v \in F(z)$, and in the proof of Theorem 3.9 (`main.tex:730`), $v \in F(z)$ is chosen via the Hausdorff contraction bound $D(F(x), F(z)) \le \alpha d(x, z)$. With literal $v \in F(x)$, Theorems 3.8, 3.9 (as a standalone implication), and 3.12 fail.
- **Counterexamples**:
  - `Papers.arxiv_2104_12393.tool2_literal_counterexample` (`twoPointSwapSet` / `twoPointSwapMap` on $X = \{0, 1\} \subseteq \mathbb{R}$ with $F(0) = \{1\}$, $F(1) = \{0\}$, $\delta = d$, $k = 1$) satisfies literal `\eqref{co16}` and `\eqref{co20}` with $v = t \in F(x)$, yet has no fixed point.
  - `Papers.arxiv_2104_12393.co18_literal_counterexample` (`co18CounterexampleMap` on $X = \{0, 3\} \subseteq \mathbb{R}$ with $F(0) = \{2\}$, $F(3) = \{1\}$, $\alpha = 1/3$, $\varepsilon = 1/2$) gives a closed-valued $(1/3)$-contraction satisfying literal `\eqref{co18}` with $v = t \in F(x)$, yet having no fixed point.
- **Repaired statements**: `Papers.arxiv_2104_12393.exists_mem_tool2_th38`, `Papers.arxiv_2104_12393.exists_fixedPt_of_isAlphaContractionMap_co17_th39`, `Papers.arxiv_2104_12393.exists_fixedPt_genInward_closed_th310`, and `Papers.arxiv_2104_12393.exists_mem_tool3_th312` use the intended graph-membership condition $v \in F(z)$.

### 5. Theorem 3.12 (``, `main.tex:775-787`): Omitted Lower Semicontinuity of $(x, t) \mapsto d(x, t)$ on $(G, \delta)$

- **Compiled statement (`arXiv:2104.12393v1`)**: Theorem 3.12 assumes only that $\delta$ is an arbitrary complete metric on $G = \mathrm{graph}(F)$ without specifying compatibility between $\delta$ and the ambient distance $d$ on $Y$. Its proof (`main.tex:798-808`) passes to the limit $p_n \to p$ in $(G, \delta)$ and assumes that $d(p_n) \to \gamma$ implies $d(p) \le \gamma$.
- **Discrepancy**: For an arbitrary complete metric $\delta$ on $G$, the function $(x, t) \mapsto d(x, t)$ need not be lower semicontinuous with respect to $\delta$, and Theorem 3.12 fails.
- **Counterexample**: `Papers.arxiv_2104_12393.tool3_without_lsc_counterexample` takes $X = [0, 1] \subseteq \mathbb{R}$, defines $F(x) = \{1\}$ for $x < 1$ and $F(1) = \{0\}$ (`unitJumpMap`), and equips $G = \mathrm{graph}(F)$ with the complete metric $\delta((x, t), (z, v)) := |x - z|$. Every $(x, t) \in G$ with $x \notin F(x)$ admits $(z, v) \in G$ with $z \neq x$ and $\delta((x, t), (z, v)) \le d(x, t) - d(z, v)$ (taking $(z, v) = ((x + 1)/2, 1)$ for $x < 1$ and $(z, v) = (1/2, 1)$ for $x = 1$), yet $F$ has no fixed point.
- **Repaired statement**: `Papers.arxiv_2104_12393.exists_mem_tool3_th312` includes the hypothesis that $(x, t) \mapsto d(x, t)$ is lower semicontinuous with respect to $\delta$.
