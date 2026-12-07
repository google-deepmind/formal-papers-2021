# A Maximum Theorem for Generalized Convex Functions (`arXiv:2112.10181v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Zsolt Páles, *A maximum theorem for
generalized convex functions* (`arXiv:2112.10181v1`).

## Formalization Notes

### 1. Primal Admissibility Hypothesis in the Converse of Section 4's Karush–Kuhn–Tucker Theorem

1. **Compiled source location (`arXiv:2112.10181v1`)**:
   - `main.tex`, Section 4 (*An application*), Theorem 12
     (written with `\Thm{*}` in `main.tex`, lines 352–365), converse clause (lines 364–365) and its proof (lines 386–395):
     > *"Let $X$ be a nonempty set, $\circ : X \times X \to X$ be a binary operation, and $p, q > 0$
     > be constants. Let $f_0, f_1, \dots, f_n : X \to \mathbb{R}$ be $(\circ, p, q)$-convex
     > functions and assume that $f_0(x_0) = 0$ and $x_0 \in X$ is a solution of the constrained
     > optimization problem*
     > *(MP) Minimize $f_0(x)$ subject to $f_1(x), \dots, f_n(x) \le 0$.*
     > *Then there exist $(\lambda_0, \lambda_1, \dots, \lambda_n) \in S_{n+1}$ such that*
     > *(TR) $\lambda_1 f_1(x_0) = \dots = \lambda_1 f_1(x_0) = 0$ [i.e. $\lambda_n f_n(x_0) = 0$]*
     > *and*
     > *(EL) $0 \le \lambda_0 f_0(x) + \lambda_1 f_1(x) + \cdots + \lambda_n f_n(x)$ ($x \in X$).*
     > *Conversely, if conditions (TR) and (EL) hold for some
     > $(\lambda_0, \lambda_1, \dots, \lambda_n) \in S_{n+1}$ with $\lambda_0 > 0$, then $x_0$ is a
     > solution of the optimization problem (MP)."*

2. **Mathematical explanation of the statement discrepancy**:
   - Being a solution of the constrained optimization problem `(MP)` requires both primal
     admissibility $f_1(x_0), \dots, f_n(x_0) \le 0$ — which the forward proof invokes explicitly on
     line 379 (*"Being a solution to (MP), $x_0$ is admissible for the optimization problem, that
     is, we have that $f_1(x_0), \dots, f_n(x_0) \le 0$"*) — and optimality $f_0(x_0) \le f_0(x)$
     among all admissible points $x \in X$.
   - In the converse clause (lines 364–365), conditions `(TR)` and `(EL)` with $\lambda_0 > 0$
     (retaining the normalization $f_0(x_0) = 0$ from line 352, which is used on line 391) imply
     $f_0(x_0) \le f_0(x)$ for every admissible point $x \in X$, exactly as shown on lines 386–395.
     However, when an inactive multiplier vanishes ($\lambda_i = 0$), neither `(TR)`
     ($\lambda_i f_i(x_0) = 0$) nor `(EL)` constrains the sign of $f_i(x_0)$, so $x_0$ itself need
     not be admissible for `(MP)`.
   - Concrete example under all standing assumptions: take $X = \mathbb{R}$ with midpoint operation
     $x \circ y = \frac{x + y}{2}$, $p = q = \frac{1}{2} > 0$, $n = 1$, convex (hence
     $(\circ, \frac{1}{2}, \frac{1}{2})$-convex) functions $f_0(x) = x^2$ and $f_1(x) = x + 1$,
     base point $x_0 = 0$ satisfying $f_0(x_0) = 0$, and simplex weights
     $(\lambda_0, \lambda_1) = (1, 0) \in S_2$ with $\lambda_0 = 1 > 0$. Then `(TR)` holds
     ($0 \cdot f_1(0) = 0$), `(EL)` holds everywhere ($1 \cdot x^2 + 0 \cdot (x + 1) = x^2 \ge 0$),
     and the feasible set $\{x \in \mathbb{R} \mid x + 1 \le 0\} = (-\infty, -1]$ is nonempty, yet
     $f_1(x_0) = 1 > 0$, so $x_0 = 0$ is not admissible for `(MP)`. (Similarly, if $f_0(x_0) = 0$
     is not carried into the converse, $f_0(x) = x^2 + 1$, $f_1(x) = -1$, $x_0 = 1$, and
     $(\lambda_0, \lambda_1) = (1, 0)$ satisfy admissibility, `(TR)`, and `(EL)` while
     $f_0(1) = 2 > 1 = f_0(0)$.)
   - *(Minor typographical notes in the same theorem, handled silently in Lean without separate
     formalization notes: line 358 writes `\lambda_1 f_1(x_0) = \dots = \lambda_1 f_1(x_0) = 0` for
     `\lambda_1 f_1(x_0) = \dots = \lambda_n f_n(x_0) = 0`, and line 387 writes
     `f_1(x_0), \dots, f_n(x_0) \le 0` for admissibility of the variable point $x$.)*

3. **Compiling Lean counterexamples** (`Papers/arxiv_2112_10181/KarushKuhnTucker.lean`):
   - `Papers.«arxiv_2112_10181».kkt_infeasible_counterexample_real` and
     `Papers.«arxiv_2112_10181».not_forall_isConstrainedSolution_of_kkt_without_feasible`: verify on $X = \mathbb{R}$
     with `midpoint ℝ` and $p = q = 1 / 2$ that $f_0(x) = x^2$, $f_1(x) = x + 1$, $x_0 = 0$, and
     $w = (1, 0) \in S_2$ satisfy every standing and converse hypothesis (including
     `IsGenConvex (midpoint ℝ) (1 / 2) (1 / 2)`, nonemptiness of `constrainedFeasibleSet f`,
     $f_0(x_0) = 0$, $\lambda_0 > 0$, `(TR)`, and `(EL)`), while `x₀ ∉ constrainedFeasibleSet f`
     and `¬ IsConstrainedSolution f₀ f x₀`.
   - `Papers.«arxiv_2112_10181».kkt_nonzero_objective_counterexample_real`: verifies on $X = \mathbb{R}$ with
     `midpoint ℝ` and $p = q = 1 / 2$ that if $f_0(x_0) \le 0$ is omitted, even an admissible point
     $x_0 = 1$ satisfying `(TR)` and `(EL)` with $\lambda_0 = 1 > 0$ fails `IsMinOn` on
     `constrainedFeasibleSet f`.

4. **Sharp amended statements in Lean** (`Papers/arxiv_2112_10181/KarushKuhnTucker.lean`):
   - `Papers.«arxiv_2112_10181».isMinOn_constrainedFeasibleSet_of_kkt` (and `isMinOn_constrainedFeasibleSet_of_kkt_nonpos`
     for $f_0(x_0) \le 0$): proves the exact inequality established on lines 386–395, namely
     `IsMinOn f₀ (constrainedFeasibleSet f) x₀` ($f_0(x_0) \le f_0(x)$ for all admissible $x \in X$),
     without requiring $x_0$ itself to be admissible.
   - `Papers.«arxiv_2112_10181».isConstrainedSolution_of_kkt` (and `isConstrainedSolution_of_kkt_nonpos`,
     `isConstrainedSolution_of_option_kkt`, and the two-way Slater equivalence
     `isConstrainedSolution_iff_exists_pos_stdSimplex_kkt_of_slater`): proves full constrained
     optimality `IsConstrainedSolution f₀ f x₀` once primal admissibility `∀ i, f i x₀ ≤ 0` (together
     with $f_0(x_0) = 0$, or more generally $f_0(x_0) \le 0$) is included.

### 2. Minor Typographical Notes

- **Section 2, Theorem 5 (`main.tex`, line 163)**: `S^n` is written once in place of the
  $(n - 1)$-dimensional standard simplex $S_n$ defined in Definition 4 and used throughout the proof
  (lines 171, 175, 185, 203). The formalization uses `Convexity.StdSimplex ℝ (Fin n)`.

## Source & Attribution

- **Title**: *A maximum theorem for generalized convex functions*
- **Author / Creator**: Zsolt Páles (Institute of Mathematics, University of Debrecen, Debrecen,
  Hungary)
- **Source e-print**: `arXiv:2112.10181v1` (submitted 2021-12-19),
  https://arxiv.org/abs/2112.10181v1 (`main.tex`)
- **Copyright**: Copyright © 2021 Zsolt Páles, retained under the source license below.
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties of any kind,
  as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2112_10181.lean` and
  `Papers/arxiv_2112_10181/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2112.10181v1`, translating the informal
  mathematical definitions, lemmas, theorems, corollaries, and proofs into machine-checked Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization or documentation constitutes or implies
  endorsement by the original author.

## Mathematical Scope

- **Scope**: Complete formalization of every definition, theorem, lemma, and corollary in
  Sections 1–4 of `arXiv:2112.10181v1` (`main.tex`, lines 63–396).
- **Statement notes**: See `## Formalization Notes` for a formalization note on primal
  admissibility $f_1(x_0), \dots, f_n(x_0) \le 0$ (and retention of $f_0(x_0) = 0$) in the converse
  clause of Section 4's Karush–Kuhn–Tucker theorem (Theorem 12 in `main.tex`, lines 364–365),
  accompanied by both the unconditional `IsMinOn` inequality over admissible points and the full
  constrained optimality theorem together with compiling counterexamples on $\mathbb{R}$.

## Module Architecture

| Module | Scope (`main.tex`) |
|:--- |:--- |
| `Papers/arxiv_2112_10181.lean` | Top-level re-export umbrella for `Papers.«arxiv_2112_10181»`. |
| `Papers/arxiv_2112_10181/ConvexSubdifferential.lean` | Section 1 (Theorems 1–2, lines 67–125): Dubovitskii–Milyutin maximum theorem for convex functions on convex subsets of real vector spaces, domain-restricted convex subdifferentials (`Papers.«arxiv_2112_10181».subdifferentialOn`) on arbitrary real topological vector spaces (without local-convexity or finite-dimensionality restrictions), directional-derivative max-formula, Moreau–Rockafellar simplex sum inclusion, Dubovitskii–Milyutin subdifferential formula for pointwise maxima of continuous convex functions, and concrete witnesses on $\mathbb{R}$. |
| `Papers/arxiv_2112_10181/GeneralizedConvex.lean` | Section 3 foundations (Definition 7, Theorem 8, Lemma 10, lines 227–297): $(\circ, p, q)$-convex functions (`Papers.«arxiv_2112_10181».IsGenConvex`), Jensen midpoint and `Subadditive` equivalences, closure under addition, positive/nonnegative scalar multiplication, and pointwise maxima, Páles's weight set `Papers.«arxiv_2112_10181».genConvexWeightSet` and unit-interval multiplicative subsemigroup `Papers.«arxiv_2112_10181».genConvexWeightSubsemigroup`, central symmetry $1 - S \subseteq S$, multiplicative closure, $\inf S = 0$, $\sup S = 1$, density in $[0, 1]$, and concrete benchmark witnesses. |
| `Papers/arxiv_2112_10181/MaximumTheorem.lean` | Section 1 (Theorem 3, lines 128–140), Section 2 (Definition 4, Theorem 5, Corollary 6, lines 142–226), and Section 3 main results (Theorems 9 and 11, lines 245–255 & 298–345): discrete maximum property (`Papers.«arxiv_2112_10181».HasDiscreteMaxProperty`), two-set partition refutation on `[Nontrivial X]` and `Subsingleton X` equivalence for `Set.univ`, Helly–simplex minimax characterization for $n$ functions and two-function $[0, 1]$ corollary, two-function and $n$-function maximum theorems for $(\circ, p, q)$-convex functions, Fuchssteiner–Lusky subadditive maximum theorem on Abelian semigroups, and non-convex asymmetric generalized-convex witnesses. |
| `Papers/arxiv_2112_10181/KarushKuhnTucker.lean` | Section 4 (Theorem 12, written `\Thm{*}` in `main.tex`, problems `(MP)`, `(TR)`, `(EL)`, lines 347–395): constrained optimization feasible set and solution predicate (`Papers.«arxiv_2112_10181».constrainedFeasibleSet`, `Papers.«arxiv_2112_10181».IsConstrainedSolution`), necessary simplex multiplier existence with complementary slackness `(TR)` and Lagrangian nonnegativity `(EL)`, Slater strict-feasibility positivity $\lambda_0 > 0$, feasible-set optimality `IsMinOn` and repaired constrained-solution converse under primal admissibility, compiling counterexamples on $\mathbb{R}$, and active-constraint witnesses. |

## Source-to-Lean Correspondence

| Source item (`main.tex`, `arXiv:2112.10181v1`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, Theorem 1 (lines 69–77): Dubovitskii–Milyutin maximum theorem for convex functions $f_1, \dots, f_n : D \to \mathbb{R}$ | `ConvexSubdifferential.lean` | `Papers.«arxiv_2112_10181».dubovitskii_milyutin_convex_max`, `Papers.«arxiv_2112_10181».dubovitskii_milyutin_convex_max_weights`, `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_convexOn`, `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_convexOn` |
| Section 1, Theorem 2 (lines 81–124): Dubovitskii–Milyutin subdifferential formula $\partial f(p) = \mathrm{conv}(\partial f_1(p) \cup \dots \cup \partial f_n(p))$ on open convex $D \subseteq X$ | `ConvexSubdifferential.lean` | `Papers.«arxiv_2112_10181».subdifferentialOn`, `Papers.«arxiv_2112_10181».rightDirDerivOn_finsetSupFun_eq`, `Papers.«arxiv_2112_10181».tendsto_finsetSupFun_slope_nhdsWithin_Ioi`, `Papers.«arxiv_2112_10181».subdifferentialOn_sum_stdSimplex_subset_convexHull`, `Papers.«arxiv_2112_10181».dubovitskii_milyutin_subdifferential_max`, `Papers.«arxiv_2112_10181».subdifferentialOn_finsetSupFun_eq_convexHull`, `Papers.«arxiv_2112_10181».subdifferential_finsetSupFun_univ_eq_convexHull` |
| Section 1, Theorem 3 (lines 130–138): Fuchssteiner–Lusky maximum theorem for subadditive functions on Abelian semigroups | `MaximumTheorem.lean` | `Papers.«arxiv_2112_10181».fuchssteiner_lusky_subadditive_max`, `Papers.«arxiv_2112_10181».fuchssteiner_lusky_subadditive_max_weights`, `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_subadditive`, `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_subadditive` |
| Section 2, Definition 4 (lines 146–157): discrete maximum property of $\mathcal{F} \subseteq \{f : X \to \mathbb{R}\}$ | `MaximumTheorem.lean` | `Papers.«arxiv_2112_10181».HasDiscreteMaxProperty`, `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_def`, `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_iff`, `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_iff_fintype` |
| Section 2, partition remark (lines 159–160): $\{f : X \to \mathbb{R}\}$ fails the discrete maximum property when $\lvert X \rvert \ge 2$ | `MaximumTheorem.lean` | `Papers.«arxiv_2112_10181».exists_partition_pair_max_zero_and_comb_neg`, `Papers.«arxiv_2112_10181».not_hasDiscreteMaxProperty_univ`, `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_univ_iff` |
| Section 2, Theorem 5 (lines 163–213): Helly–simplex characterization of nonnegative convex combinations of $f_1, \dots, f_n$ | `MaximumTheorem.lean` | `Papers.«arxiv_2112_10181».exists_stdSimplex_fin_nonneg_sum_iff`, `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_iff` |
| Section 2, Corollary 6 (lines 217–225): two-function $[0, 1]$ characterization | `MaximumTheorem.lean` | `Papers.«arxiv_2112_10181».exists_unitInterval_nonneg_comb_iff` |
| Section 3, Definition 7 (lines 231–237): $(\circ, p, q)$-convexity and Jensen midpoint / subadditive specializations | `GeneralizedConvex.lean` | `Papers.«arxiv_2112_10181».IsGenConvex`, `Papers.«arxiv_2112_10181».isGenConvex_midpoint_iff`, `Papers.«arxiv_2112_10181».ConvexOn.isGenConvex_midpoint`, `Papers.«arxiv_2112_10181».ConvexOn.isGenConvex_midpoint_univ`, `Papers.«arxiv_2112_10181».isGenConvex_add_one_one_iff_subadditive` |
| Section 3, Theorem 8 (line 241): closure of $(\circ, p, q)$-convex functions under addition, positive scalar multiplication, and pointwise maximum | `GeneralizedConvex.lean` | `Papers.«arxiv_2112_10181».IsGenConvex.add`, `Papers.«arxiv_2112_10181».IsGenConvex.sum`, `Papers.«arxiv_2112_10181».IsGenConvex.smul`, `Papers.«arxiv_2112_10181».IsGenConvex.const_mul`, `Papers.«arxiv_2112_10181».IsGenConvex.max`, `Papers.«arxiv_2112_10181».IsGenConvex.sup`, `Papers.«arxiv_2112_10181».IsGenConvex.finsetSupFun` |
| Section 3, Theorem 9 (lines 245–254 & 323–344): discrete maximum theorem for $(\circ, p, q)$-convex functions $f_1, \dots, f_n$ | `MaximumTheorem.lean` | `Papers.«arxiv_2112_10181».pales_genConvex_max`, `Papers.«arxiv_2112_10181».pales_genConvex_max_weights`, `Papers.«arxiv_2112_10181».exists_stdSimplex_nonneg_sum_of_isGenConvex`, `Papers.«arxiv_2112_10181».hasDiscreteMaxProperty_isGenConvex` |
| Section 3, Lemma 10 (lines 258–296): $1 - S \subseteq S$ and density of the multiplicative weight subsemigroup $S \subseteq [0, 1]$ | `GeneralizedConvex.lean` | `Papers.«arxiv_2112_10181».genConvexWeightSet`, `Papers.«arxiv_2112_10181».genConvexWeightSubsemigroup`, `Papers.«arxiv_2112_10181».one_sub_mem_genConvexWeightSet`, `Papers.«arxiv_2112_10181».one_sub_image_genConvexWeightSet_subset`, `Papers.«arxiv_2112_10181».mul_mem_genConvexWeightSet`, `Papers.«arxiv_2112_10181».pow_mem_genConvexWeightSet`, `Papers.«arxiv_2112_10181».sInf_genConvexWeightSet`, `Papers.«arxiv_2112_10181».sSup_genConvexWeightSet`, `Papers.«arxiv_2112_10181».nonempty_genConvexWeightSet_inter_Icc`, `Papers.«arxiv_2112_10181».closure_genConvexWeightSet`, `Papers.«arxiv_2112_10181».dense_genConvexWeightSubsemigroup`, `Papers.«arxiv_2112_10181».genConvexWeightSet_symm_mul_dense` |
| Section 3, Theorem 11 (lines 300–321): two-function maximum theorem for $(\circ, p, q)$-convex functions | `MaximumTheorem.lean` | `Papers.«arxiv_2112_10181».exists_unitInterval_nonneg_comb_of_isGenConvex` |
| Section 4, Theorem 12 (`\Thm{*}` in `main.tex`, problems `(MP)`, `(TR)`, `(EL)`, lines 352–395): Karush–Kuhn–Tucker extension for $(\circ, p, q)$-convex constrained minimization | `KarushKuhnTucker.lean` | `Papers.«arxiv_2112_10181».constrainedFeasibleSet`, `Papers.«arxiv_2112_10181».IsConstrainedSolution`, `Papers.«arxiv_2112_10181».exists_stdSimplex_kkt_of_isConstrainedSolution`, `Papers.«arxiv_2112_10181».exists_stdSimplex_kkt_weights_of_isConstrainedSolution`, `Papers.«arxiv_2112_10181».exists_option_stdSimplex_kkt_of_isConstrainedSolution`, `Papers.«arxiv_2112_10181».pos_weight_zero_of_slater`, `Papers.«arxiv_2112_10181».exists_pos_stdSimplex_kkt_of_slater`, `Papers.«arxiv_2112_10181».isMinOn_constrainedFeasibleSet_of_kkt`, `Papers.«arxiv_2112_10181».isConstrainedSolution_of_kkt`, `Papers.«arxiv_2112_10181».isConstrainedSolution_iff_exists_pos_stdSimplex_kkt_of_slater`, `Papers.«arxiv_2112_10181».kkt_infeasible_counterexample_real`, `Papers.«arxiv_2112_10181».not_forall_isConstrainedSolution_of_kkt_without_feasible`, `Papers.«arxiv_2112_10181».kkt_nonzero_objective_counterexample_real`, `Papers.«arxiv_2112_10181».kkt_active_constraint_witness_real` |
