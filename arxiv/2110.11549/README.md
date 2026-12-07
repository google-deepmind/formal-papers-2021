# On the Ehrhart Polynomial of Schubert Matroids (`arXiv:2110.11549`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Neil J. Y. Fan and Yao Li, *On the Ehrhart Polynomial
of Schubert Matroids* (`arXiv:2110.11549v2`, *Discrete & Computational Geometry*).

## Formalization Notes

All theorem, proposition, lemma, corollary, conjecture, equation, and line citations below refer
to the staged arXiv v2 source `main.tex` (1,924 lines; `arXiv:2110.11549v2`, Neil J. Y. Fan and
Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, DOI `10.1007/s00454-023-00495-z`).
Where a localized statement boundary, formula, or proof step requires clarification or repair, the
formalization provides both a compiling Lean 4 witness and a formally verified theorem under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Statement and Formula Clarifications

#### 1.1 Classification of sparse paving Schubert matroids (Proposition 6.1, `main.tex:312–313, 1481–1486`)
- **Source statement**: Proposition 6.1 (`main.tex:1481–1486`, previewed at `main.tex:312–313`)
  states that a Schubert matroid $\mathrm{SM}_n(S)$ is sparse paving if and only if it is a
  uniform matroid or $r(S) = (k-1, 1, 1, n-k-1)$ (with $n > k \ge 2$), i.e.,
  $S = \{k+1, \ldots, n\}$ or $S = \{k, k+2, \ldots, n\}$.
- **Formalization note**:
  1. **Boundary cases**: When quantifying over all subsets $S \subseteq [n]$ without restricting to
     $n > k \ge 2$ or $1 \notin S, n \in S$, the full classification also includes the degenerate
     uniform sets $r = 0$ and $r = n$ (`unifSet r n` for all $0 \le r \le n$) and the boundary
     cases $k = 1$ ($S = \{1, 3, \ldots, n\}$) and $k = n - 1$ ($S = \{n - 1\}$, which is
     isomorphic to $U_{1,n}$ when $n \ge 2$).
  2. **Connectedness proof step**: The proof of Proposition 6.1 (`main.tex:1491`) restricts to
     connected Schubert matroids; the Lean proof classifies all subsets $S \subseteq \mathrm{Fin}\,n$
     directly without assuming connectedness.
  3. **Witness**: `Papers.arxiv_2110_11549.prop_sps_counterexample` in
     [SparsePavingClass.lean](Papers/arxiv_2110_11549/SparsePavingClass.lean) records that $U_{2,4} = \mathrm{SM}_4(\{3, 4\})$
     (`0`-indexed `unifSet 2 4 = {2, 3}`) is sparse paving and distinct from `spSet k 4` for every
     `k : ℕ`, illustrating why both the uniform and `spSet` families in Proposition 6.1 are needed.
- **Formalized statement**: `Papers.arxiv_2110_11549.isSparsePaving_schubertMatroid_iff` (and its
  specialization `isSparsePaving_schubertMatroid_of_last_mem_iff` under `0 ∉ S`, `n - 1 ∈ S`)
  proves that `schubertMatroid S` is sparse paving if and only if `S` is `unifSet r n`
  (`r ≤ n`) or `spSet k n` (`1 ≤ k`, `k + 1 ≤ n`). Theorem 1.10 is proved both for `spSet k n`
  with `2 ≤ k` and `k + 2 ≤ n` (`theorem_spp`) and for all sparse paving Schubert matroids
  (`isEhrhartPositive_of_isSparsePaving`).

#### 1.2 Boundary convention for $F(0, 0, 0, t)$ (Eq. (1.3), Theorem 4.2, `main.tex:116–118, 786–791`)
- **Source statements**: Eq. (1.3) (`main.tex:116–118`) defines $F(a,b,c,t)$ for all integers
  $a, b, t \ge 0$ and $c \in \mathbb{Z}$ as
  $\sum_{j=0}^{a+b} (-1)^j \binom{a+b}{j}\binom{(t+1)(b-j)+a+c-1}{a+b-1}$ with $\binom{0}{0}=1$
  and $\binom{n}{k}=0$ when $k < 0$ or $n < k$; Theorem 4.2 (`main.tex:786–791`) states Eq. (4.6)
  for all nonnegative integers $a, b, c, d \ge 0$.
- **Note**: When $a = b = c = 0$, the lattice-point count from Eq. (4.1) is `1` (the empty
  $0$-tuple), whereas Eq. (1.3) yields $\binom{-1}{-1} = 0$. Similarly, when $a = b = 0$ (or
  $c = d = 0$), Eq. (4.6) holds under the lattice-point convention $F(0, 0, 0, t) = 1$ (or under
  $1 \le a + b$ and $1 \le c + d$ when evaluating via Eq. (1.3)).
- **Formal witness**: `Papers.arxiv_2110_11549.fFabct_zero_zero_counterexample` and
  `Papers.arxiv_2110_11549.paperChoose_neg_one_zero_eq_zero` in [SparsePaving.lean](Papers/arxiv_2110_11549/SparsePaving.lean)
  (`fFabct 0 0 0 1 = 0 ≠ 1 = fCount 0 0 0 1`).
- **Amended formulations**: `fFabct_eq_fCount` ([Basic.lean](Papers/arxiv_2110_11549/Basic.lean)) and
  `ehrhartCount_fourBlock_add_fFabct` ([FourBlock.lean](Papers/arxiv_2110_11549/FourBlock.lean)) include `1 ≤ a + b` (and
  `1 ≤ c + d`), while `ehrhartCount_fourBlock_add` holds unconditionally for all `a, b, c, d : ℕ`
  via `fCount`.
- **Scope note on non-v2 auxiliary formulas**: The modules [Identities.lean](Papers/arxiv_2110_11549/Identities.lean) and
  [FourBlock.lean](Papers/arxiv_2110_11549/FourBlock.lean) also retain verified sharp-range identities and witnesses
  (`fCount_zero_right`, `fCount_one_middle_nonneg`, `fCount_one_middle_nonneg_counterexample`,
  `ehrhartCount_a1b1c1`, `eq959_counterexample`) for auxiliary $F(a, 0, c, t)$, $F(a, 1, c, t)$, and
  3-block $(a, 1, b, 1, c, 1)$ formulas that appeared in earlier preprint revisions and are not
  present in staged arXiv v2 `main.tex`.

#### 1.3 Isomorphism between $\mathbf{C}_n^{1,1}$ and Ardila's Catalan matroid $\mathbf{C}_{n+1}$ (`main.tex:248`)
- **Source statement**: `main.tex:248` defines $\mathbf{C}_n$ on $[2n]$ as
  $\mathrm{SM}_{2n-1}(\{1,3,\ldots,2n-1\})$ with an additional loop $2n$, and states that
  $\mathbf{C}_n^{1,1}$ is isomorphic to $\mathbf{C}_{n+1}$.
- **Note**: $\mathbf{C}_n^{1,1}$ has ground set cardinality $2n$, whereas $\mathbf{C}_{n+1}$
  has ground set cardinality $2n + 2$ (carrying an extra coloop $1$ and loop $2n + 2$ in `1`-based
  indexing), so the two matroids are isomorphic only after deleting that coloop and loop.
- **Formal witness**: `Papers.arxiv_2110_11549.not_nonempty_iso_catalanSchubert_catalanMatroid`
  in [CatalanPaths.lean](Papers/arxiv_2110_11549/CatalanPaths.lean) proves
  `¬ Nonempty ((catalanSchubert n 1 1).Iso (Matroid.catalanMatroid (n + 1)))` for all `n : ℕ`.
- **Formalized statement**: `Papers.arxiv_2110_11549.catalanSchubertOneOneIsoDelete` proves that
  $\mathbf{C}_n^{1,1}$ is isomorphic to $\mathbf{C}_{n+1}$ after deleting its initial coloop and
  terminal loop, preserving both Ehrhart counts (`ehrhartCount_catalanSchubert_one_one`) and
  Ehrhart positivity (`isEhrhartPositive_catalanSchubert_one_one_iff`).

#### 1.4 Missing square in the $n = 4$ formula (`main.tex:275`)
- **Source statement**: For $n = 4$, `main.tex:275` displays
  $i(\mathbf{C}_4^{a,b}, t) = \frac{1}{4} i(U_{4b, 4a+4b}, t) - \frac{1}{4} i(U_{b, a+b}, t)^4 + i(U_{b, a+b}, t) \cdot i(\mathbf{C}_3^{a,b}, t) + \frac{1}{2} i(\overline{\mathbf{C}}_2^{a,b}, t)$.
- **Note**: Because $\Gamma_4 = \{(2, 2)\}$ has two parts equal to $2$, the term
  $i(\overline{\mathbf{C}}_{(2,2)}^{a,b}, t)$ equals $i(\overline{\mathbf{C}}_2^{a,b}, t)^2$, so
  the exponent `^2` was omitted in print.
- **Formal witness**: `Papers.arxiv_2110_11549.catalan_four_erratum_counterexample` in
  [CatalanTheorem.lean](Papers/arxiv_2110_11549/CatalanTheorem.lean) proves at `(a, b, t) = (1, 1, 2)` that
  `((catalanSchubert 4 1 1).ehrhartCount 2 : ℝ) = 509` whereas the printed unsquared formula
  evaluates to `499`.
- **Formalized statement**: `Papers.arxiv_2110_11549.catalanEhrhartPoly_four` proves the exact
  formula with `C (1 / 2 : ℝ) * catalanBarEhrhartPoly 2 a b ^ 2`.

#### 1.5 Implicit nonzero hypothesis in Proposition 5.6 (`main.tex:1461`)
- **Source statement**: Proposition 5.6 (`main.tex:1461`) states that if $\mathbf{c} \ge 0$ and
  $c_n = 0$, then $\mathbf{c}$ appears once in Eq. (5.10).
- **Note**: The proof (`main.tex:1466`) selects the largest index $q$ with $c_q \ne 0$, implicitly
  assuming $\mathbf{c} \ne (0, \ldots, 0)$. The all-zero path $\mathbf{c} = (0, \ldots, 0)$ is
  accounted for separately as $\mathrm{wt}((0, \ldots, 0))$ in Eq. (5.9) and has multiplicity $0$
  in Eq. (5.10).
- **Formalized statement**: `Papers.arxiv_2110_11549.prop_nonneg_last_zero` in
  [CatalanTheorem.lean](Papers/arxiv_2110_11549/CatalanTheorem.lean) makes this assumption explicit via `hc0 : c ≠ 0`
  (together with `hn : 2 ≤ n`).

---

### 2. Proof-Step Formalization Notes (Statements Remain True)

The following proof arguments in `main.tex` contain localized gaps or inequalities that fail for
some parameter values; in every case the theorem statement itself holds unconditionally and is
proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

#### 2.1 Zero final coordinate in the shift construction for Proposition 5.5 (`main.tex:1394–1398`)
- **Source step**: Given a negative path $\mathbf{c} < 0$ and the largest index $k$ minimizing
  $d_k = c_1 + \cdots + c_k$, `main.tex:1394–1398` claims
  $\mathbf{c}' = L^{n-k}(\mathbf{c}) \in \overline{\mathcal{C}}_n^{a,b}$, which requires
  $c'_{n-1} \ne 0$ (in `0`-based indexing).
- **Note**: When $c_k = 0$ for the last entry after the minimum prefix sum, $c'_{n-1} = 0$ can
  occur, so $\mathbf{c}' \in \mathcal{C}_n^{a,b} \setminus \overline{\mathcal{C}}_n^{a,b}$.
- **Formal witness**: `Papers.arxiv_2110_11549.rightmost_min_shift_last_eq_zero_counterexample`
  in [CatalanPaths.lean](Papers/arxiv_2110_11549/CatalanPaths.lean) proves for `c = ![-1, 0, 1]` at `(n, a, b, t) = (3, 1, 1, 1)`
  that `cyclicShiftL (3 - 2) c` lies in `catalanPathSet 3 1 1 1` yet not in `catalanBarPathSet 3 1 1 1`.
- **Proof completion**: `Papers.arxiv_2110_11549.prop_pp56` in [CatalanTheorem.lean](Papers/arxiv_2110_11549/CatalanTheorem.lean)
  proves Proposition 5.5 unconditionally by routing the `c'_{n-1} = 0` branch through
  Proposition 5.6 (`prop_nonneg_last_zero`).

#### 2.2 Weighted Lah inequality in Case 2 of Lemma 6.3 (`main.tex:1562–1563`)
- **Source step**: For $k = m = 3$ and $n \ge 6$, `main.tex:1562–1563` writes
  $W(1, n, 4) \le W(2, n, 4)$.
- **Note**: Weighted Lah numbers peak near the midpoint $(n - 4)/2$; at $n = 6$, the midpoint
  is $1$, so $W(1, 6, 4) = 130 > 85 = W(2, 6, 4)$.
- **Formal witness**: `Papers.arxiv_2110_11549.not_weightedLah_one_six_four_le` in
  [SparsePavingClass.lean](Papers/arxiv_2110_11549/SparsePavingClass.lean) establishes `Nat.weightedLah 1 6 4 = 130`,
  `Nat.weightedLah 2 6 4 = 85`, and `¬ (Nat.weightedLah 1 6 4 ≤ Nat.weightedLah 2 6 4)`.
- **Proof completion**: `Papers.arxiv_2110_11549.coeff_unifEhrhartPoly_two_le` in
  [SparsePavingClass.lean](Papers/arxiv_2110_11549/SparsePavingClass.lean) proves Lemma 6.3 unconditionally by
  comparing $4 W(1, n, 4) + W(2, n, 4) \ge 4 W(0, n, 4) + W(1, n, 4)$ directly via weighted-Lah
  unimodality and the weight-`1` Stirling identity.

#### 2.3 Induction base and termwise inequalities in the proof of Theorem 1.10 (`main.tex:1718, 1748, 1764–1771`)
- **Source steps**:
  1. `main.tex:1718, 1748` state that $f(n, m) \ge 0$ and $g(n, m) \ge 0$ hold for all $n \ge 4$
     (with $g(4, m) = 0$) by induction starting at $n = 4$.
  2. `main.tex:1764–1771` bound each $j$-summand of $h(n, m)$ termwise using positive scalar
     multipliers on $(j - k + 2 + j/(n - k - 1))$.
- **Note**:
  1. For $k \ge 3$, $n = 4$ lies outside $n \ge 2k$, and $g(k, n, m)$ can be negative when $4 \le n < 2k$:
     at `(k, n, m) = (3, 5, 1)`, $g(3, 5, 1) = -1 < 0$.
  2. Whenever $j \le k - 3$, the coefficient $w_1 = j - k + 2 + j/(n - k - 1)$ can be negative,
     reversing the displayed termwise inequalities: at `(k, n, j) = (3, 6, 0)`, $w_1 = -1 < 0$,
     yielding $-2 > -4$ and $-1 > -2$.
- **Formal witnesses**: `Papers.arxiv_2110_11549.spp_proof_g_neg_counterexample` (`g351 = -1 < 0`)
  and `Papers.arxiv_2110_11549.spp_proof_step_neg_counterexample` in
  [SparsePaving.lean](Papers/arxiv_2110_11549/SparsePaving.lean).
- **Proof completion**: `Papers.arxiv_2110_11549.theorem_spp` in [SparsePaving.lean](Papers/arxiv_2110_11549/SparsePaving.lean)
  proves Theorem 1.10 unconditionally for all $2 \le k$ and $k + 2 \le n$ by anchoring the
  induction at $n = 2k$ (`isPolyCoeffNonneg_gDiff_diag`) and pairing negative $j = 0$ contributions
  against positive higher-$j$ and $(n - 2)\genfrac{[}{]}{0pt}{}{n-2}{m+1}$ terms.

## Source & Attribution

- **Title**: *On the Ehrhart Polynomial of Schubert Matroids*
- **Author(s)**: Neil J. Y. Fan, Yao Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.11549 (`arXiv:2110.11549v2`); DOI: https://doi.org/10.1007/s00454-023-00495-z; *Discrete & Computational Geometry*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 24 formalizable statements (all 8 proved headline theorems/corollaries, 4 open conjectures,
and 12 supporting propositions/lemmas) in staged arXiv v2 `main.tex` are formalized and proved
**unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero external axiomatized theorems.

- **Open Conjectures**: The four open positivity conjectures posed in arXiv v2 `main.tex`
  (Conjecture 1.6 / `Problem45`, Conjecture 1.8 / `CatalanDiffPosConjecture`, Conjecture 1.9 /
  `CatalanBarPosConjecture`, and Conjecture 4.4 / `ConjectureCF`, along with the companion open
  problem `Problem44`) are formalized as explicit `Prop` definitions, accompanied by proved
  partial characterizations and conditional implications (`conjectureCF_iff_pm_one`,
  `not_isPolyCoeffNonneg_fPoly_one_one`, `problem45_implies_twoBlock_cases`, and
  `isEhrhartPositive_catalanSchubert_of_barPos`).
- **Source Clarifications & Repairs**: Verified statement boundary clarifications, print errata,
  and proof-step repairs in `main.tex`—together with compiling Lean 4 witnesses and amended
  formulations—are documented in `## Formalization Notes`.

## Canonical Library Foundations

The formalization builds directly on `Mathlib`, `TauCeti`, and reusable mathematical modules in
`PaperLib`:

- **Schubert matroids, base polytopes, and Ehrhart theory**: `Matroid.lowerSchubertMatroid`
  (`PaperLib.Combinatorics.FlaggedWeyl.Diagram`), `Matroid.basePolytope`, `Matroid.ehrhartCount`,
  `Matroid.IsEhrhartPoly`, and `Matroid.IsEhrhartPositive`
  (`PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart`), `Matroid.IsPaving`
  (`PaperLib.Combinatorics.Matroid.Paving`), `Matroid.catalanMatroid`
  (`PaperLib.Combinatorics.Matroid.Catalan`), and `Matroid.unifKatzmanPoly` /
  `Matroid.unifEhrhartPoly` (`PaperLib.Combinatorics.Matroid.UniformEhrhart`).
- **Key polynomials, Newton polytopes, and Kohnert diagrams**: `keyPolynomial`, `newtonPolytope`,
  `kohnertDiagrams`, `kohnertPlacementSet`, and `IsSaturatedNewtonPolytope`
  (`PaperLib.Algebra.Tropical.NewtonPolytope`,
  `PaperLib.Combinatorics.KeyPolynomial.{Demazure,Kohnert,KohnertTheorem,KohnertPlacement}`).
- **Simplicial Ehrhart polynomials and weighted Lah numbers**: `Nat.weightedLah`, generating
  polynomials, Stirling identities, and unimodality
  (`PaperLib.Combinatorics.Enumerative.{WeightedLah,WeightedLahStirling,WeightedLahUnimodal}`),
  and simplicial simplex counts (`PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart`).

## Module Map & Result Inventory

Root import module: [Papers/arxiv_2110_11549.lean](Papers/arxiv_2110_11549/), inside namespace
`Papers.arxiv_2110_11549`.

| Module | Paper Coverage (`main.tex`) | Key Lean Declarations |
|:--- |:--- |:--- |
| [RunBlocks.lean](Papers/arxiv_2110_11549/RunBlocks.lean) | Sec. 1 & 3 (run-block encoding, $u$/$v$ sequences, connectedness) | `schubertMatroid`, `schubertInd`, `blocksLen`, `blocksSet`, `blocksSchubert`, `IsValidRunSeq`, `runBlocks`, `uSeq`, `vSeq`, `connected_lowerSchubertMatroid_of_zero_notMem_of_last_mem`, `basePolytopeDim_lowerSchubertMatroid_of_zero_notMem_of_last_mem` |
| [Basic.lean](Papers/arxiv_2110_11549/Basic.lean) | Sec. 1 & 4 (Eq. (1.3), Eq. (4.1), Conjecture 4.4) | `paperChoose`, `fFabct`, `fCount`, `fPoly`, `fFabct_eq_fCount`, `fPoly_eval_eq_fCount`, `ConjectureCF`, `isPolyCoeffNonneg_fPoly_one_one_iff` |
| [Identities.lean](Papers/arxiv_2110_11549/Identities.lean) | Sec. 1 & 4 (Corollary 1.2, Lemma 4.1, Conjecture 4.4) | `fCount_zero_right`, `fCount_t_one`, `fCount_one_middle_neg`, `fCount_one_middle_nonneg`, `fCount_one_middle_nonneg_counterexample`, `fCount_swap`, `fCount_shift`, `fCount_sum_zero_left`, `katzman_uniform_ehrhart`, `fPoly_zero_eq_unifEhrhartPoly`, `conjectureCF_iff_pm_one` |
| [KohnertBridge.lean](Papers/arxiv_2110_11549/KohnertBridge.lean) | Sec. 3 (Lemma 3.1, SNP, Kohnert map) | `newtonPolytope_keyPolynomial_schubertInd`, `IsSchubertKohnertWeight`, `exists_kohnertDiagram_schubertInd_iff`, `saturated_newtonPolytope_keyPolynomial_schubertInd`, `ehrhartCount_schubertMatroid_eq_card_weights` |
| [MainTheorem.lean](Papers/arxiv_2110_11549/MainTheorem.lean) | Sec. 1 & 3 (Theorem 1.1, lattice-path formula, Ehrhart polynomial existence) | `latticePathSet`, `pathWeightCount`, `pathWeightFabct`, `ehrhartCount_blocksSchubert`, `ehrhartCount_schubertMatroid`, `ehrhartCount_schubertMatroid_eq_sum_fFabct`, `latticePathSet_rFig_one`, `isEhrhartPoly_schubertMatroidEhrhartPoly`, `isEhrhartPoly_natDegree_and_coeff_pos` |
| [MinimalMatroid.lean](Papers/arxiv_2110_11549/MinimalMatroid.lean) | Sec. 1 & 4 (Corollary 1.3, $T_{k,n}$) | `minimalSet`, `minimalMatroid`, `minimal_binomial_identity`, `minimalEhrhartPoly`, `isEhrhartPoly_minimalMatroid`, `isEhrhartPositive_minimalMatroid` |
| [FourBlock.lean](Papers/arxiv_2110_11549/FourBlock.lean) | Sec. 1 & 4 (Theorem 1.5, Conjecture 1.6, Theorem 4.2, Corollary 4.3, duality) | `schubertDualSet`, `ehrhartCount_dual_eq`, `ehrhartCount_fourBlock_add`, `schubertEhrhartPoly_fourBlock_add`, `schubertEhrhartPoly_one_one_add`, `schubertEhrhartPoly_abab`, `schubertEhrhartPoly_aabb`, `schubertEhrhartPoly_one_one_a_succ`, `isEhrhartPositive_abab`, `isEhrhartPositive_aabb`, `isEhrhartPositive_one_one_a_succ`, `schubertEhrhartPoly_1137`, `ehrhartCount_a1b1`, `ehrhartCount_a1b1c1`, `eq959_counterexample`, `Problem44`, `Problem45`, `problem45_implies_twoBlock_cases` |
| [CatalanPaths.lean](Papers/arxiv_2110_11549/CatalanPaths.lean) | Sec. 1 & 5 (Lemma 5.1, Lemma 5.2, cyclic shifts, `GammaSet`) | `catalanSchubert`, `not_nonempty_iso_catalanSchubert_catalanMatroid`, `catalanSchubertOneOneIsoDelete`, `ehrhartCount_catalanSchubert_one_one`, `freePathSet`, `catalanPathSet`, `catalanBarPathSet`, `cyclicShiftR`, `cyclicShiftL`, `exists_least_cyclicShiftL_isNonnegPath`, `rightmost_min_shift_last_eq_zero_counterexample`, `GammaSet`, `pathComp`, `IsBlockMerge`, `mem_catalanBarCompPathSet_iff_isBlockMerge` |
| [Catalan.lean](Papers/arxiv_2110_11549/Catalan.lean) | Sec. 5 (Proposition 5.3, Proposition 5.4) | `catalanBarEhrhartCount`, `ehrhartCount_catalanSchubert_eq_add`, `catalanEhrhartPoly`, `catalanBarEhrhartPoly`, `catalanBarCompEhrhartPoly`, `contractedComp`, `compAppearanceCount`, `prop_lemma55`, `signedAppearanceCount`, `prop_53` |
| [CatalanTheorem.lean](Papers/arxiv_2110_11549/CatalanTheorem.lean) | Sec. 1 & 5 (Proposition 5.5, Proposition 5.6, Theorem 1.7, Conjectures 1.8–1.9, $n = 2, 3, 4, 9$) | `prop_nonneg_last_zero`, `prop_pp56`, `sum_freePathSet_catalanPathWeight`, `catalan_ehrhartCount_rec`, `catalanEhrhartPoly_rec`, `GammaSet_two`, `GammaSet_three`, `GammaSet_four`, `GammaSet_six`, `example_exm`, `catalanEhrhartPoly_two`, `catalanEhrhartPoly_three`, `catalanEhrhartPoly_four`, `catalan_four_erratum_counterexample`, `GammaSet_nine`, `catalanEhrhartPoly_nine`, `CatalanDiffPosConjecture`, `CatalanBarPosConjecture`, `isEhrhartPositive_catalanSchubert_of_barPos` |
| [SparsePavingClass.lean](Papers/arxiv_2110_11549/SparsePavingClass.lean) | Sec. 1, 2 & 6 (Proposition 6.1, Lemma 6.3, Lemma 6.4) | `IsSparsePaving`, `isSparsePaving_iff_isBase_or_circuit_hyperplane`, `spSet`, `sparsePavingSchubert`, `prop_sps_counterexample`, `isSparsePaving_schubertMatroid_iff`, `not_weightedLah_one_six_four_le`, `coeff_unifEhrhartPoly_two_le`, `stirlingFirst_succ_succ_eq_sum` |
| [SparsePaving.lean](Papers/arxiv_2110_11549/SparsePaving.lean) | Sec. 1 & 6 (Lemma 6.2, Theorem 1.10) | `sparsePavingSchubert_ehrhartCount_symm`, `sparsePavingSchubert_ehrhartCount_eq_sub`, `schubertMatroidEhrhartPoly_spSet`, `spp_proof_g_neg_counterexample`, `spp_proof_step_neg_counterexample`, `fFabct_zero_zero_counterexample`, `isPolyCoeffNonneg_fDiff`, `theorem_spp`, `isEhrhartPositive_of_isSparsePaving` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2110_11549
lake exe axioms --module Papers.arxiv_2110_11549
```
