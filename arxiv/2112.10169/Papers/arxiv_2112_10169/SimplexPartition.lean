module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Ordered Simplices, Partition Intervals, and Interlacing Regularity Sets

This module develops the geometric, combinatorial, and topological foundations of ordered node
systems in the unit interval $[0, 1]$ for the sum-of-translates method of Farkas, Nagy, and
Révész (`arXiv:2112.10169v3`):

1. **Open, closed, and degenerate simplices**: `Papers.arxiv_2112_10169.openSimplex` ($S_n$),
   `Papers.arxiv_2112_10169.closedSimplex` ($\overline{S}_n$), and
   `Papers.arxiv_2112_10169.degenerateSimplex` ($\partial S_n = \overline{S}_n \setminus S_n$) on
   the
   sup-normed space `Fin n → ℝ`, together with openness, closedness, compactness, convexity,
   nonemptiness, closure `closure (openSimplex n) = closedSimplex n`, interior
   `interior (closedSimplex n) = openSimplex n`, and frontier
   `frontier (openSimplex n) = degenerateSimplex n`.
2. **Extended nodes, partition intervals, and $[0, 1]$-relative interior**:
   `Papers.arxiv_2112_10169.extNode` ($y_0 = 0, y_1, \dots, y_n, y_{n+1} = 1$),
   `Papers.arxiv_2112_10169.nodeInterval` ($I_j(\mathbf{y}) = [y_j, y_{j+1}]$), and
   `Papers.arxiv_2112_10169.relInteriorUnit` ($\mathrm{rint}\, s$ in the subspace topology of $[0,
   1]$),
   including the uniform non-degenerate characterization
   `Papers.arxiv_2112_10169.mem_relInteriorUnit_nodeInterval_iff`, explicit boundary and interior
   interval
   formulas (`Ico`, `Ioo`, `Ioc`), and the complement decomposition
   `Papers.arxiv_2112_10169.Icc_diff_relInteriorUnit_nodeInterval`.
3. **Weighted point counting and interlacing regularity sets**:
   `Papers.arxiv_2112_10169.weightedPointCount` (half-weight at $0$ and $1$, full weight on $(0,
   1)$,
   scaled by $2$ in $\mathbb{N}_\infty$) and `Papers.arxiv_2112_10169.interlacingSet` ($Y_n(A)$),
   proving
   node avoidance (`Papers.arxiv_2112_10169.exists_mem_avoiding_nodes_of_weightedPointCount`),
   existence of
   strictly monotone $(n+1)$-tuples
   (`Papers.arxiv_2112_10169.exists_strictMono_mem_of_weightedPointCount`),
   nonemptiness, openness (`Papers.arxiv_2112_10169.isOpen_interlacingSet`), path-connectedness
   (`Papers.arxiv_2112_10169.isPathConnected_interlacingSet`), and the exact characterization of
   when
   `interlacingSet n (Set.Icc 0 1 \ X) = openSimplex n`.

## Main declarations

- `Papers.arxiv_2112_10169.openSimplex`, `Papers.arxiv_2112_10169.closedSimplex`,
  `Papers.arxiv_2112_10169.degenerateSimplex`, `Papers.arxiv_2112_10169.uniformNodes`: ordered
  simplices on
  `Fin n → ℝ` and canonical interior points.
- `Papers.arxiv_2112_10169.closure_openSimplex_eq_closedSimplex`,
  `Papers.arxiv_2112_10169.interior_closedSimplex_eq_openSimplex`,
  `Papers.arxiv_2112_10169.frontier_openSimplex_eq_degenerateSimplex`: topological closure,
  interior, and
  frontier identities.
- `Papers.arxiv_2112_10169.extNode`, `Papers.arxiv_2112_10169.nodeInterval`,
  `Papers.arxiv_2112_10169.relInteriorUnit`:
  extended node tuples, partition intervals $I_j(\mathbf{y})$, and relative interior in $[0, 1]$.
- `Papers.arxiv_2112_10169.mem_relInteriorUnit_nodeInterval_iff`,
  `Papers.arxiv_2112_10169.Icc_diff_relInteriorUnit_nodeInterval`: uniform characterization and
  complement
  union formula for $\mathrm{rint}\, I_j(\mathbf{y})$ when $\mathbf{y} \in S_n$.
- `Papers.arxiv_2112_10169.weightedPointCount`,
  `Papers.arxiv_2112_10169.two_mul_lt_weightedPointCount_iff`,
  `Papers.arxiv_2112_10169.exists_mem_avoiding_nodes_of_weightedPointCount`,
  `Papers.arxiv_2112_10169.exists_strictMono_mem_of_weightedPointCount`: weighted cardinality of
  finiteness sets and witness extraction.
- `Papers.arxiv_2112_10169.interlacingSet`,
  `Papers.arxiv_2112_10169.mem_interlacingSet_iff_exists_interlacing`,
  `Papers.arxiv_2112_10169.nonempty_interlacingSet_of_weightedPointCount`,
  `Papers.arxiv_2112_10169.isOpen_interlacingSet`,
  `Papers.arxiv_2112_10169.isPathConnected_interlacingSet`:
  the regularity set $Y_n(A)$ and its openness and path-connectedness.
- `Papers.arxiv_2112_10169.interlacingSet_Icc_diff_eq_openSimplex_iff`,
  `Papers.arxiv_2112_10169.interlacingSet_one_Icc_diff_eq_openSimplex_iff`,
  `Papers.arxiv_2112_10169.nonempty_interior_and_interlacingSet_one_eq_openSimplex`: sharp
  conditions for
  $Y_n([0, 1] \setminus X) = S_n$.

## Source correspondence

Anchored to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`):

- `\label{sec:basics}` (lines 318–332, 354–357): `Papers.arxiv_2112_10169.openSimplex`,
  `Papers.arxiv_2112_10169.closedSimplex`, `Papers.arxiv_2112_10169.weightedPointCount`,
  `Papers.arxiv_2112_10169.two_mul_lt_weightedPointCount_iff`,
  `Papers.arxiv_2112_10169.exists_mem_avoiding_nodes_of_weightedPointCount`.
- `\label{sec:basics}`, `\eqref{eq:Xdef}` (lines 365–388):
  `Papers.arxiv_2112_10169.degenerateSimplex`,
  `Papers.arxiv_2112_10169.extNode`, `Papers.arxiv_2112_10169.nodeInterval`,
  `Papers.arxiv_2112_10169.relInteriorUnit`,
  `Papers.arxiv_2112_10169.mem_relInteriorUnit_nodeInterval_iff`.
- `\label{sec:basics}`, `\eqref{eq:Ydef}`, `\eqref{eq:Ydef-sing}` (lines 415–453, 478–482):
  `Papers.arxiv_2112_10169.interlacingSet`,
  `Papers.arxiv_2112_10169.nonempty_interlacingSet_of_weightedPointCount`,
  `Papers.arxiv_2112_10169.isOpen_interlacingSet`,
  `Papers.arxiv_2112_10169.isPathConnected_interlacingSet`,
  `Papers.arxiv_2112_10169.interlacingSet_Icc_diff_eq_openSimplex_iff`.

## Formalization Notes

- In `arXiv:2112.10169v3`, Section 2 (lines 451–452), the text remarks that $S = Y$ holds if and
  only if the singularity set $X \subseteq [0, 1]$ has empty interior. For $n \ge 2$ this
  equivalence holds verbatim
  (`Papers.arxiv_2112_10169.interlacingSet_Icc_diff_eq_openSimplex_iff`). For
  $n = 1$, however, the two partition intervals of any $y_1 \in (0, 1)$ have $[0, 1]$-relative
  interiors $[0, y_1)$ and $(y_1, 1]$, neither of which can be contained in an interior subinterval
  such as $X = [1/3, 2/3]$
  (`Papers.arxiv_2112_10169.nonempty_interior_and_interlacingSet_one_eq_openSimplex`). The exact
  $n = 1$
  criterion is $0 \notin \mathrm{rint}\, X \wedge 1 \notin \mathrm{rint}\, X$
  (`Papers.arxiv_2112_10169.interlacingSet_one_Icc_diff_eq_openSimplex_iff`).
-/

public section

namespace Papers.arxiv_2112_10169

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Open, Closed, and Degenerate Simplices -/

/-- The open ordered $n$-simplex
$S_n = \{\mathbf{y} \in (0, 1)^n : 0 < y_0 < \dots < y_{n-1} < 1\}$. -/
def openSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 < y i ∧ y i < 1) ∧ StrictMono y}

/-- The closed ordered $n$-simplex
$\overline{S}_n = \{\mathbf{y} \in [0, 1]^n : 0 \le y_0 \le \dots \le y_{n-1} \le 1\}$. -/
def closedSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Monotone y}

/-- The degenerate node locus $\partial S_n = \overline{S}_n \setminus S_n$. -/
def degenerateSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  closedSimplex n \ openSimplex n

/-- Defining equation for `Papers.arxiv_2112_10169.openSimplex`. -/
theorem openSimplex_def (n : ℕ) :
    openSimplex n = {y | (∀ i, 0 < y i ∧ y i < 1) ∧ StrictMono y} := by rfl

/-- Defining equation for `Papers.arxiv_2112_10169.closedSimplex`. -/
theorem closedSimplex_def (n : ℕ) :
    closedSimplex n = {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Monotone y} := by rfl

/-- Defining equation for `Papers.arxiv_2112_10169.degenerateSimplex`. -/
theorem degenerateSimplex_def (n : ℕ) :
    degenerateSimplex n = closedSimplex n \ openSimplex n := by rfl

@[simp, grind =]
theorem mem_openSimplex_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ openSimplex n ↔ (∀ i, 0 < y i ∧ y i < 1) ∧ StrictMono y := by rfl

@[simp, grind =]
theorem mem_closedSimplex_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ closedSimplex n ↔ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ Monotone y := by rfl

@[simp, grind =]
theorem mem_degenerateSimplex_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ degenerateSimplex n ↔ y ∈ closedSimplex n ∧ y ∉ openSimplex n := by rfl

@[simp]
theorem openSimplex_zero : openSimplex 0 = Set.univ := by
  ext y; simp [Subsingleton.strictMono]

@[simp]
theorem closedSimplex_zero : closedSimplex 0 = Set.univ := by
  ext y; simp [Subsingleton.monotone]

@[simp]
theorem degenerateSimplex_zero : degenerateSimplex 0 = ∅ := by
  simp [degenerateSimplex_def]

/-- Every non-degenerate node system belongs to the closed simplex. -/
theorem openSimplex_subset_closedSimplex (n : ℕ) : openSimplex n ⊆ closedSimplex n :=
  fun _ hy ↦ ⟨fun i ↦ ⟨(hy.1 i).1.le, (hy.1 i).2.le⟩, hy.2.monotone⟩

/-- Every degenerate node system belongs to the closed simplex. -/
theorem degenerateSimplex_subset_closedSimplex (n : ℕ) : degenerateSimplex n ⊆ closedSimplex n :=
  Set.sdiff_subset

/-- The open ordered $n$-simplex is open in `Fin n → ℝ`. -/
theorem isOpen_openSimplex (n : ℕ) : IsOpen (openSimplex n) := by
  have heq : openSimplex n =
      (⋂ i : Fin n, {y : Fin n → ℝ | 0 < y i} ∩ {y : Fin n → ℝ | y i < 1}) ∩
        ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {y : Fin n → ℝ | y p.1.1 < y p.1.2} := by
    ext y
    simp only [mem_openSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall, StrictMono]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)).inter
    (isOpen_iInter_of_finite fun p ↦
      isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2))

/-- The closed ordered $n$-simplex is closed in `Fin n → ℝ`. -/
theorem isClosed_closedSimplex (n : ℕ) : IsClosed (closedSimplex n) := by
  have heq : closedSimplex n =
      (⋂ i : Fin n, {y : Fin n → ℝ | 0 ≤ y i} ∩ {y : Fin n → ℝ | y i ≤ 1}) ∩
        ⋂ p : {p : Fin n × Fin n // p.1 ≤ p.2}, {y : Fin n → ℝ | y p.1.1 ≤ y p.1.2} := by
    ext y
    simp only [mem_closedSimplex_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall, Monotone]
  rw [heq]
  exact (isClosed_iInter fun i ↦
    (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
    (isClosed_iInter fun p ↦ isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2))

/-- The closed ordered $n$-simplex is compact in `Fin n → ℝ`. -/
theorem isCompact_closedSimplex (n : ℕ) : IsCompact (closedSimplex n) :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin n ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    (isClosed_closedSimplex n) fun _ hy i _ ↦ hy.1 i

/-- The open ordered $n$-simplex is convex. -/
theorem convex_openSimplex (n : ℕ) : Convex ℝ (openSimplex n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact convex_Ioo (0 : ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab
  · rcases ha.eq_or_lt with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using hy.2 hij
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx.2 hij) ha')
        (mul_le_mul_of_nonneg_left (hy.2 hij).le hb)

/-- The closed ordered $n$-simplex is convex. -/
theorem convex_closedSimplex (n : ℕ) : Convex ℝ (closedSimplex n) := by
  intro x hx y hy a b ha hb hab
  exact ⟨fun i ↦ convex_Icc (0 : ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab,
    fun i j hij ↦ add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2 hij) hb)⟩

/-- The canonical equally spaced interior node tuple $y_i = (i + 1) / (n + 1)$ in $S_n$. -/
noncomputable def uniformNodes (n : ℕ) : Fin n → ℝ :=
  fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)

/-- Defining equation for `Papers.arxiv_2112_10169.uniformNodes`. -/
theorem uniformNodes_def (n : ℕ) :
    uniformNodes n = fun i : Fin n ↦ ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) := by rfl

@[simp, grind =]
theorem uniformNodes_apply {n : ℕ} (i : Fin n) :
    uniformNodes n i = ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1) := by rfl

/-- The equally spaced node tuple belongs to the open ordered $n$-simplex. -/
theorem uniformNodes_mem_openSimplex (n : ℕ) : uniformNodes n ∈ openSimplex n := by
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun i ↦ ⟨by rw [uniformNodes_apply]; positivity, ?_⟩, fun i j hij ↦ ?_⟩
  · rw [uniformNodes_apply, div_lt_one hden]
    have hi : ((i : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr i.2
    linarith
  · rw [uniformNodes_apply, uniformNodes_apply, div_lt_div_iff_of_pos_right hden]
    have hij' : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
    linarith

/-- The open ordered $n$-simplex is nonempty for every $n$. -/
theorem nonempty_openSimplex (n : ℕ) : (openSimplex n).Nonempty :=
  ⟨uniformNodes n, uniformNodes_mem_openSimplex n⟩

/-- The closed ordered $n$-simplex is nonempty for every $n$. -/
theorem nonempty_closedSimplex (n : ℕ) : (closedSimplex n).Nonempty :=
  (nonempty_openSimplex n).mono (openSimplex_subset_closedSimplex n)

/-- The closure of the open ordered $n$-simplex equals the closed ordered $n$-simplex. -/
theorem closure_openSimplex_eq_closedSimplex (n : ℕ) :
    closure (openSimplex n) = closedSimplex n := by
  refine Set.Subset.antisymm (closure_minimal (openSimplex_subset_closedSimplex n)
    (isClosed_closedSimplex n)) fun y hy ↦ ?_
  let x₀ := uniformNodes n
  have hx₀ : x₀ ∈ openSimplex n := uniformNodes_mem_openSimplex n
  let t : ℕ → ℝ := fun k ↦ (1 / ((k : ℝ) + 1)) / 2
  let seq : ℕ → Fin n → ℝ := fun k i ↦ (1 - t k) * y i + t k * x₀ i
  have hlim : Filter.Tendsto seq Filter.atTop (nhds y) := by
    rw [tendsto_pi_nhds]
    intro i
    have ht : Filter.Tendsto t Filter.atTop (nhds (0 / 2)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul
      (tendsto_const_nhds (x := y i))).add (ht.mul (tendsto_const_nhds (x := x₀ i)))
    simpa [seq] using h1
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
  have htpos : 0 < t k := by dsimp [t]; positivity
  have h1t : 0 < 1 - t k := by
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    dsimp [t]; linarith
  have hsum : (1 - t k) + t k = 1 := sub_add_cancel _ _
  refine ⟨fun i ↦ ⟨add_pos_of_nonneg_of_pos (mul_nonneg h1t.le (hy.1 i).1)
    (mul_pos htpos (hx₀.1 i).1), ?_⟩, fun i j hij ↦
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hy.2 hij.le) h1t.le)
      (mul_lt_mul_of_pos_left (hx₀.2 hij) htpos)⟩
  calc
    seq k i < (1 - t k) * 1 + t k * 1 :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hy.1 i).2 h1t.le)
        (mul_lt_mul_of_pos_left (hx₀.1 i).2 htpos)
    _ = 1 := by linear_combination hsum

/-- The topological interior of the closed ordered $n$-simplex equals the open ordered
$n$-simplex. -/
theorem interior_closedSimplex_eq_openSimplex (n : ℕ) :
    interior (closedSimplex n) = openSimplex n := by
  refine Set.Subset.antisymm ?_
    (interior_maximal (openSimplex_subset_closedSimplex n) (isOpen_openSimplex n))
  intro y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hupd_mem : ∀ (i : Fin n) (δ : ℝ), |δ| < ε →
      Function.update y i (y i + δ) ∈ closedSimplex n := by
    intro i δ hδ
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    by_cases hji : j = i
    · subst hji; simpa [Real.dist_eq] using hδ
    · simp [hji, hε]
  have hhalf : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have hnhalf : |-(ε / 2)| < ε := by rwa [abs_neg]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
  · by_contra! hle
    have hz := ((hupd_mem i (-(ε / 2)) hnhalf).1 i).1
    simp only [Function.update_self] at hz; linarith
  · by_contra! hge
    have hz := ((hupd_mem i (ε / 2) hhalf).1 i).2
    simp only [Function.update_self] at hz; linarith
  · by_contra! hge
    have hz := (hupd_mem i (ε / 2) hhalf).2 hij.le
    simp only [Function.update_self, Function.update_of_ne hij.ne'] at hz; linarith

/-- The topological frontier of the open ordered $n$-simplex equals the degenerate locus
$\partial S_n = \overline{S}_n \setminus S_n$. -/
theorem frontier_openSimplex_eq_degenerateSimplex (n : ℕ) :
    frontier (openSimplex n) = degenerateSimplex n := by
  rw [frontier, closure_openSimplex_eq_closedSimplex, (isOpen_openSimplex n).interior_eq,
    degenerateSimplex_def]

/-- The topological frontier of the closed ordered $n$-simplex equals the degenerate locus
$\partial S_n = \overline{S}_n \setminus S_n$. -/
theorem frontier_closedSimplex_eq_degenerateSimplex (n : ℕ) :
    frontier (closedSimplex n) = degenerateSimplex n := by
  rw [frontier, (isClosed_closedSimplex n).closure_eq, interior_closedSimplex_eq_openSimplex,
    degenerateSimplex_def]

/-! ### 2. Extended Nodes, Partition Intervals, and Relative Interior -/

/-- Extended node tuple $(y_0, y_1, \dots, y_n, y_{n+1}) = (0, y_0, \dots, y_{n-1}, 1)$
indexed by `Fin (n + 2)`. -/
def extNode {n : ℕ} (y : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  Fin.cases 0 (Fin.lastCases 1 y) k

/-- Defining equation for `Papers.arxiv_2112_10169.extNode`. -/
theorem extNode_def {n : ℕ} (y : Fin n → ℝ) (k : Fin (n + 2)) :
    extNode y k = Fin.cases 0 (Fin.lastCases 1 y) k := by rfl

@[simp, grind =]
theorem extNode_zero {n : ℕ} (y : Fin n → ℝ) : extNode y 0 = 0 := by
  simp [extNode_def]

@[simp, grind =]
theorem extNode_last {n : ℕ} (y : Fin n → ℝ) : extNode y (Fin.last (n + 1)) = 1 := by
  rw [← Fin.succ_last, extNode_def, Fin.cases_succ, Fin.lastCases_last]

@[simp, grind =]
theorem extNode_castSucc_succ {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    extNode y i.castSucc.succ = y i := by
  rw [extNode_def, Fin.cases_succ, Fin.lastCases_castSucc]

/-- Evaluation of `extNode` at `i.succ.castSucc` agrees with `y i`. -/
theorem extNode_succ_castSucc {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    extNode y i.succ.castSucc = y i := by
  rw [← Fin.succ_castSucc, extNode_castSucc_succ]

/-- Every coordinate of the extended node tuple depends continuously on `y`. -/
theorem continuous_extNode {n : ℕ} (k : Fin (n + 2)) :
    Continuous fun y : Fin n → ℝ ↦ extNode y k := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
  · simpa using continuous_const
  · rcases Fin.eq_castSucc_or_eq_last m with ⟨i, rfl⟩ | rfl
    · simpa using continuous_apply i
    · simpa [Fin.succ_last] using continuous_const

private lemma extNode_mem_Icc {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (k : Fin (n + 2)) : 0 ≤ extNode y k ∧ extNode y k ≤ 1 := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨m, rfl⟩
  · simp
  · rcases Fin.eq_castSucc_or_eq_last m with ⟨i, rfl⟩ | rfl
    · simpa using hy i
    · simp [Fin.succ_last]

/-- Membership in the closed simplex is equivalent to monotonicity of the extended node tuple. -/
theorem mem_closedSimplex_iff_extNode_mono {n : ℕ} {y : Fin n → ℝ} :
    y ∈ closedSimplex n ↔ Monotone (extNode y) := by
  constructor
  · rintro ⟨hbnd, hmono⟩ a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · simpa using (extNode_mem_Icc hbnd b).1
    · rcases Fin.eq_castSucc_or_eq_last a' with ⟨i, rfl⟩ | rfl
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact absurd hab (not_le_of_gt (Fin.succ_pos _))
        · rcases Fin.eq_castSucc_or_eq_last b' with ⟨j, rfl⟩ | rfl
          · simpa using hmono (Fin.castSucc_le_castSucc_iff.mp (Fin.succ_le_succ_iff.mp hab))
          · simpa [Fin.succ_last] using (hbnd i).2
      · rw [Fin.succ_last] at hab ⊢
        rw [le_antisymm (Fin.le_last b) hab]
  · intro hmono
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · simpa using hmono (Fin.zero_le i.castSucc.succ)
    · simpa using hmono (Fin.le_last i.castSucc.succ)
    · simpa using hmono (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hij))

/-- Membership in the open simplex is equivalent to strict monotonicity of the extended node
tuple. -/
theorem mem_openSimplex_iff_extNode_strictMono {n : ℕ} {y : Fin n → ℝ} :
    y ∈ openSimplex n ↔ StrictMono (extNode y) := by
  constructor
  · rintro ⟨hbnd, hmono⟩ a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl 0)
      · rcases Fin.eq_castSucc_or_eq_last b' with ⟨j, rfl⟩ | rfl
        · simpa using (hbnd j).1
        · simp [Fin.succ_last]
    · rcases Fin.eq_castSucc_or_eq_last a' with ⟨i, rfl⟩ | rfl
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact absurd hab (not_lt_of_ge (Fin.zero_le _))
        · rcases Fin.eq_castSucc_or_eq_last b' with ⟨j, rfl⟩ | rfl
          · simpa using hmono (Fin.castSucc_lt_castSucc_iff.mp (Fin.succ_lt_succ_iff.mp hab))
          · simpa [Fin.succ_last] using (hbnd i).2
      · rw [Fin.succ_last] at hab
        exact absurd hab (not_lt_of_ge (Fin.le_last b))
  · intro hmono
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩
    · simpa using hmono (Fin.succ_pos i.castSucc)
    · have h1 : i.castSucc.succ < Fin.last (n + 1) := by
        rw [← Fin.succ_last, Fin.succ_lt_succ_iff]
        exact Fin.castSucc_lt_last i
      simpa using hmono h1
    · simpa using hmono (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))

/-- The $j$-th partition interval $I_j(\mathbf{y}) = [y_j, y_{j+1}]$ associated with a node tuple
$\mathbf{y}$ and an index $j \in \mathrm{Fin}(n + 1)$. -/
def nodeInterval {n : ℕ} (y : Fin n → ℝ) (j : Fin (n + 1)) : Set ℝ :=
  Set.Icc (extNode y j.castSucc) (extNode y j.succ)

/-- Defining equation for `Papers.arxiv_2112_10169.nodeInterval`. -/
theorem nodeInterval_def {n : ℕ} (y : Fin n → ℝ) (j : Fin (n + 1)) :
    nodeInterval y j = Set.Icc (extNode y j.castSucc) (extNode y j.succ) := by rfl

@[simp, grind =]
theorem mem_nodeInterval_iff {n : ℕ} {y : Fin n → ℝ} {j : Fin (n + 1)} {t : ℝ} :
    t ∈ nodeInterval y j ↔ extNode y j.castSucc ≤ t ∧ t ≤ extNode y j.succ := by rfl

@[simp]
theorem nodeInterval_zero_zero (y : Fin 0 → ℝ) : nodeInterval y 0 = Set.Icc 0 1 := by
  have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
  rw [nodeInterval_def, Fin.castSucc_zero, extNode_zero, h1, extNode_last]

/-- Leftmost partition interval $I_0(\mathbf{y}) = [0, y_0]$ for $n > 0$. -/
theorem nodeInterval_zero_of_pos {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    nodeInterval y 0 = Set.Icc 0 (y ⟨0, hn⟩) := by
  have h1 : (0 : Fin (n + 1)).succ = (⟨0, hn⟩ : Fin n).castSucc.succ := by ext; simp
  rw [nodeInterval_def, Fin.castSucc_zero, extNode_zero, h1, extNode_castSucc_succ]

/-- Interior partition interval $I_{i+1}(\mathbf{y}) = [y_i, y_{i+1}]$. -/
theorem nodeInterval_succ_of_lt {n : ℕ} (y : Fin n → ℝ) {i : Fin n} (hi : i.1 + 1 < n) :
    nodeInterval y i.succ = Set.Icc (y i) (y ⟨i.1 + 1, hi⟩) := by
  have h1 : i.succ.castSucc = i.castSucc.succ := (Fin.succ_castSucc i).symm
  have h2 : i.succ.succ = (⟨i.1 + 1, hi⟩ : Fin n).castSucc.succ := by ext; simp
  rw [nodeInterval_def, h1, h2, extNode_castSucc_succ, extNode_castSucc_succ]

/-- Rightmost partition interval $I_n(\mathbf{y}) = [y_{n-1}, 1]$ for $n > 0$. -/
theorem nodeInterval_last_of_pos {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    nodeInterval y (Fin.last n) = Set.Icc (y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) 1 := by
  have h1 : (Fin.last n).castSucc =
      (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).castSucc.succ := by
    ext; simp only [Fin.val_castSucc, Fin.val_last, Fin.val_succ]; omega
  rw [nodeInterval_def, h1, extNode_castSucc_succ, Fin.succ_last, extNode_last]

/-- Every partition interval $I_j(\mathbf{y})$ is compact. -/
theorem isCompact_nodeInterval {n : ℕ} (y : Fin n → ℝ) (j : Fin (n + 1)) :
    IsCompact (nodeInterval y j) :=
  isCompact_Icc

/-- Every partition interval of a node system in $\overline{S}_n$ is nonempty. -/
theorem nonempty_nodeInterval_of_mem_closedSimplex {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) :
    (nodeInterval y j).Nonempty :=
  Set.nonempty_Icc.mpr (mem_closedSimplex_iff_extNode_mono.mp hy (Fin.castSucc_le_succ j))

/-- Every partition interval of a node system in $\overline{S}_n$ is contained in $[0, 1]$. -/
theorem nodeInterval_subset_Icc {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) (j : Fin (n + 1)) :
    nodeInterval y j ⊆ Set.Icc 0 1 := by
  have hmono := mem_closedSimplex_iff_extNode_mono.mp hy
  exact Set.Icc_subset_Icc (by simpa using hmono (Fin.zero_le j.castSucc))
    (by simpa using hmono (Fin.le_last j.succ))

/-- Every point of $[0, 1]$ belongs to at least one partition interval $I_j(\mathbf{y})$. -/
theorem exists_mem_nodeInterval {n : ℕ} (y : Fin n → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin (n + 1), t ∈ nodeInterval y j := by
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun j : Fin (n + 1) ↦ extNode y j.castSucc ≤ t
  have h0 : (0 : Fin (n + 1)) ∈ S := by simp [S, ht.1]
  let j := S.max' ⟨0, h0⟩
  have hjS : j ∈ S := Finset.max'_mem S ⟨0, h0⟩
  refine ⟨j, (Finset.mem_filter.mp hjS).2, ?_⟩
  by_cases hlast : j = Fin.last n
  · rw [hlast, Fin.succ_last, extNode_last]
    exact ht.2
  · have hjlt : j.1 + 1 < n + 1 := by
      have hne : j.1 ≠ n := fun h ↦ hlast (Fin.ext h)
      omega
    let m : Fin (n + 1) := ⟨j.1 + 1, hjlt⟩
    have hm_gt : j < m := by change j.1 < j.1 + 1; omega
    have hm_not : m ∉ S := fun hmS ↦ not_le_of_gt hm_gt (Finset.le_max' S m hmS)
    have hgt : t < extNode y m.castSucc := by simpa [S] using hm_not
    have hcast : m.castSucc = j.succ := by ext; rfl
    exact (hcast ▸ hgt).le

/-- For any $\mathbf{y} \in \overline{S}_n$, the partition intervals $I_j(\mathbf{y})$ cover
$[0, 1]$. -/
theorem iUnion_nodeInterval_eq_Icc {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    (⋃ j : Fin (n + 1), nodeInterval y j) = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset (nodeInterval_subset_Icc hy)) fun t ht ↦ ?_
  obtain ⟨j, hj⟩ := exists_mem_nodeInterval y ht
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- Topological interior of a set $s \subseteq \mathbb{R}$ relative to the unit interval $[0, 1]$,
denoted $\mathrm{rint}\, s$. -/
def relInteriorUnit (s : Set ℝ) : Set ℝ :=
  ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' interior (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' s)

/-- Defining equation for `Papers.arxiv_2112_10169.relInteriorUnit`. -/
theorem relInteriorUnit_def (s : Set ℝ) :
    relInteriorUnit s =
      ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' interior (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' s) := by rfl

/-- Ambient-open-set characterization of membership in `relInteriorUnit s`. -/
theorem mem_relInteriorUnit_iff {s : Set ℝ} {t : ℝ} :
    t ∈ relInteriorUnit s ↔
      t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ∩ Set.Icc 0 1 ⊆ s := by
  constructor
  · rintro ⟨⟨x, hxIcc⟩, hxint, rfl⟩
    obtain ⟨V, hVs, hVopen, hxV⟩ := mem_interior.mp hxint
    obtain ⟨U, hUopen, rfl⟩ := isOpen_induced_iff.mp hVopen
    exact ⟨hxIcc, U, hUopen, hxV, fun z hz ↦ @hVs ⟨z, hz.2⟩ hz.1⟩
  · rintro ⟨htIcc, U, hUopen, htU, hUs⟩
    exact ⟨⟨t, htIcc⟩, mem_interior.mpr ⟨((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' U,
      fun z hz ↦ hUs ⟨hz, z.2⟩, isOpen_induced hUopen, htU⟩, rfl⟩

/-- The $[0, 1]$-relative interior of $s$ is contained in $s \cap [0, 1]$. -/
theorem relInteriorUnit_subset (s : Set ℝ) : relInteriorUnit s ⊆ s ∩ Set.Icc 0 1 := by
  intro t ht
  obtain ⟨htIcc, U, _, htU, hUs⟩ := mem_relInteriorUnit_iff.mp ht
  exact ⟨hUs ⟨htU, htIcc⟩, htIcc⟩

/-- Monotonicity of `relInteriorUnit`. -/
theorem relInteriorUnit_mono {s₁ s₂ : Set ℝ} (h : s₁ ⊆ s₂) :
    relInteriorUnit s₁ ⊆ relInteriorUnit s₂ := by
  intro t ht
  obtain ⟨htIcc, U, hUo, htU, hUs⟩ := mem_relInteriorUnit_iff.mp ht
  exact mem_relInteriorUnit_iff.mpr ⟨htIcc, U, hUo, htU, hUs.trans h⟩

@[simp]
theorem relInteriorUnit_Icc_zero_one : relInteriorUnit (Set.Icc 0 1) = Set.Icc 0 1 := by
  refine Set.Subset.antisymm (fun t ht ↦ (relInteriorUnit_subset _ ht).2) fun t ht ↦ ?_
  exact mem_relInteriorUnit_iff.mpr ⟨ht, Set.univ, isOpen_univ, trivial, by simp⟩

/-- A singleton interval $[c, c]$ has empty $[0, 1]$-relative interior. -/
theorem relInteriorUnit_Icc_self (c : ℝ) : relInteriorUnit (Set.Icc c c) = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  obtain ⟨hts, htIcc⟩ := relInteriorUnit_subset _ ht
  have htc : t = c := le_antisymm hts.2 hts.1
  subst htc
  obtain ⟨_, U, hUo, htU, hUs⟩ := mem_relInteriorUnit_iff.mp ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo t htU
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  by_cases hhalf : t ≤ 1 / 2
  · have hmemU : t + δ ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ_ε)
    have heq := hUs ⟨hmemU, by linarith [htIcc.1], by linarith⟩
    linarith [heq.2]
  · have hmemU : t - δ ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact hδ_ε)
    have heq := hUs ⟨hmemU, by linarith, by linarith [htIcc.2]⟩
    linarith [heq.1]

/-- A degenerate partition interval with coinciding endpoints has empty $[0, 1]$-relative
interior. -/
theorem relInteriorUnit_nodeInterval_eq_empty_of_eq {n : ℕ} {y : Fin n → ℝ} {j : Fin (n + 1)}
    (h : extNode y j.castSucc = extNode y j.succ) :
    relInteriorUnit (nodeInterval y j) = ∅ := by
  rw [nodeInterval_def, h, relInteriorUnit_Icc_self]

/-- Master uniform characterization of the $[0, 1]$-relative interior of $I_j(\mathbf{y})$ for a
non-degenerate node system $\mathbf{y} \in S_n$: a point lies in $\mathrm{rint}\, I_j(\mathbf{y})$
if and only if it belongs to $I_j(\mathbf{y})$ and avoids all interior nodes $y_i$. -/
theorem mem_relInteriorUnit_nodeInterval_iff {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) {j : Fin (n + 1)} {t : ℝ} :
    t ∈ relInteriorUnit (nodeInterval y j) ↔ t ∈ nodeInterval y j ∧ ∀ i : Fin n, t ≠ y i := by
  have hmono : StrictMono (extNode y) := mem_openSimplex_iff_extNode_strictMono.mp hy
  constructor
  · intro ht
    obtain ⟨htj, _⟩ := relInteriorUnit_subset _ ht
    refine ⟨htj, fun i hti ↦ ?_⟩
    obtain ⟨_, U, hUo, htU, hUs⟩ := mem_relInteriorUnit_iff.mp ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo t htU
    have hyi := hy.1 i
    let δ := min (ε / 2) (min (t / 2) ((1 - t) / 2))
    have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (by linarith) (by linarith))
    have hδ_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_t : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_1t : δ ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hsub : t - δ ∈ nodeInterval y j := hUs ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact hδ_ε), by linarith, by linarith⟩
    have hadd : t + δ ∈ nodeInterval y j := hUs ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      exact hδ_ε), by linarith, by linarith⟩
    have hij1 : j.castSucc < i.castSucc.succ := hmono.lt_iff_lt.mp
      (by rw [extNode_castSucc_succ, ← hti]; linarith [hsub.1])
    have hij2 : i.castSucc.succ < j.succ := hmono.lt_iff_lt.mp
      (by rw [extNode_castSucc_succ, ← hti]; linarith [hadd.2])
    change j.1 < i.1 + 1 at hij1
    change i.1 + 1 < j.1 + 1 at hij2
    omega
  · rintro ⟨htj, hne⟩
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := nodeInterval_subset_Icc
      (openSimplex_subset_closedSimplex n hy) j htj
    refine mem_relInteriorUnit_iff.mpr ⟨htIcc,
      (if j = 0 then Set.univ else Set.Ioi (extNode y j.castSucc)) ∩
        (if j = Fin.last n then Set.univ else Set.Iio (extNode y j.succ)), ?_, ?_, ?_⟩
    · refine IsOpen.inter ?_ ?_
      · split_ifs <;> [exact isOpen_univ; exact isOpen_Ioi]
      · split_ifs <;> [exact isOpen_univ; exact isOpen_Iio]
    · refine ⟨?_, ?_⟩
      · split_ifs with hj0
        · trivial
        · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
          exact lt_of_le_of_ne htj.1 fun h ↦ hne i (h.symm.trans (extNode_succ_castSucc y i))
      · split_ifs with hjl
        · trivial
        · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hjl
          exact lt_of_le_of_ne htj.2 fun h ↦ hne i (h.trans (extNode_castSucc_succ y i))
    · rintro s ⟨⟨hs1, hs2⟩, hsIcc⟩
      refine ⟨?_, ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0; simpa using hsIcc.1
        · simp only [hj0, ↓reduceIte, Set.mem_Ioi] at hs1; exact hs1.le
      · by_cases hjl : j = Fin.last n
        · subst hjl; simpa [Fin.succ_last] using hsIcc.2
        · simp only [hjl, ↓reduceIte, Set.mem_Iio] at hs2; exact hs2.le

/-- For $\mathbf{y} \in S_n$ with $n > 0$, the leftmost partition interval has relative interior
$[0, y_0)$. -/
theorem relInteriorUnit_nodeInterval_zero {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) :
    relInteriorUnit (nodeInterval y 0) = Set.Ico 0 (y ⟨0, hn⟩) := by
  ext t
  rw [mem_relInteriorUnit_nodeInterval_iff hy, nodeInterval_zero_of_pos hn]
  refine ⟨fun ⟨⟨ht0, hty⟩, hne⟩ ↦ ⟨ht0, lt_of_le_of_ne hty (hne ⟨0, hn⟩)⟩,
    fun ⟨ht0, hty⟩ ↦ ⟨⟨ht0, hty.le⟩, fun i hti ↦ ?_⟩⟩
  have hle : y ⟨0, hn⟩ ≤ y i := hy.2.monotone (show (0 : ℕ) ≤ i.1 from Nat.zero_le _)
  linarith

/-- For $\mathbf{y} \in S_n$ and $i + 1 < n$, the interior partition interval $I_{i+1}(\mathbf{y})$
has relative interior $(y_i, y_{i+1})$. -/
theorem relInteriorUnit_nodeInterval_succ {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ openSimplex n)
    {i : Fin n} (hi : i.1 + 1 < n) :
    relInteriorUnit (nodeInterval y i.succ) = Set.Ioo (y i) (y ⟨i.1 + 1, hi⟩) := by
  ext t
  rw [mem_relInteriorUnit_nodeInterval_iff hy, nodeInterval_succ_of_lt y hi]
  refine ⟨fun ⟨⟨ht1, ht2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne ht1 (Ne.symm (hne i)),
    lt_of_le_of_ne ht2 (hne ⟨i.1 + 1, hi⟩)⟩,
    fun ⟨ht1, ht2⟩ ↦ ⟨⟨ht1.le, ht2.le⟩, fun k htk ↦ ?_⟩⟩
  by_cases hki : k ≤ i
  · linarith [hy.2.monotone hki]
  · have hik : (⟨i.1 + 1, hi⟩ : Fin n) ≤ k := by change i.1 + 1 ≤ k.1; omega
    linarith [hy.2.monotone hik]

/-- For $\mathbf{y} \in S_n$ with $n > 0$, the rightmost partition interval has relative interior
$(y_{n-1}, 1]$. -/
theorem relInteriorUnit_nodeInterval_last {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) :
    relInteriorUnit (nodeInterval y (Fin.last n)) =
      Set.Ioc (y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) 1 := by
  ext t
  rw [mem_relInteriorUnit_nodeInterval_iff hy, nodeInterval_last_of_pos hn]
  refine ⟨fun ⟨⟨ht1, ht2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne ht1 (Ne.symm (hne _)), ht2⟩,
    fun ⟨ht1, ht2⟩ ↦ ⟨⟨ht1.le, ht2⟩, fun i hti ↦ ?_⟩⟩
  have hle : y i ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
    hy.2.monotone (show i.1 ≤ n - 1 by omega)
  linarith

/-- For $\mathbf{y} \in S_n$, the complement in $[0, 1]$ of $\mathrm{rint}\, I_j(\mathbf{y})$
equals the union of all remaining partition intervals $I_i(\mathbf{y})$ ($i \ne j$). -/
theorem Icc_diff_relInteriorUnit_nodeInterval {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) (j : Fin (n + 1)) :
    Set.Icc (0 : ℝ) 1 \ relInteriorUnit (nodeInterval y j) =
      ⋃ i ∈ ({j}ᶜ : Set (Fin (n + 1))), nodeInterval y i := by
  have hmono : StrictMono (extNode y) := mem_openSimplex_iff_extNode_strictMono.mp hy
  have hycl : y ∈ closedSimplex n := openSimplex_subset_closedSimplex n hy
  ext t
  simp only [Set.mem_sdiff, mem_relInteriorUnit_nodeInterval_iff hy, Set.mem_iUnion,
    Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨htIcc, hnot⟩
    obtain ⟨k, htk⟩ := exists_mem_nodeInterval y htIcc
    by_cases hkj : k = j
    · subst hkj
      push Not at hnot
      obtain ⟨m, rfl⟩ := hnot htk
      have hm1 : k.castSucc ≤ m.castSucc.succ := hmono.le_iff_le.mp (by simpa using htk.1)
      have hm2 : m.castSucc.succ ≤ k.succ := hmono.le_iff_le.mp (by simpa using htk.2)
      change k.1 ≤ m.1 + 1 at hm1
      change m.1 + 1 ≤ k.1 + 1 at hm2
      rcases Nat.eq_or_lt_of_le hm2 with hkeq | hklt
      · have hmk : m.castSucc = k := by ext; simp only [Fin.val_castSucc]; omega
        refine ⟨m.succ, hmk ▸ Fin.castSucc_lt_succ.ne', ?_, ?_⟩
        · rw [extNode_succ_castSucc]
        · rw [← extNode_succ_castSucc y m]
          exact hmono.monotone (Fin.castSucc_le_succ m.succ)
      · have hmk : m.succ = k := by ext; simp only [Fin.val_succ]; omega
        refine ⟨m.castSucc, hmk ▸ Fin.castSucc_lt_succ.ne, ?_, by simp⟩
        rw [← extNode_castSucc_succ y m]
        exact hmono.monotone (Fin.castSucc_le_succ m.castSucc)
    · exact ⟨k, hkj, htk⟩
  · rintro ⟨i, hij, hti⟩
    refine ⟨nodeInterval_subset_Icc hycl i hti, fun ⟨htj, hne⟩ ↦ ?_⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have his : i.succ ≤ j.castSucc := by change i.1 + 1 ≤ j.1; exact hlt
      have heq : t = extNode y i.succ := le_antisymm hti.2 ((hmono.monotone his).trans htj.1)
      have hi_lt : i.1 < n := by change i.1 < j.1 at hlt; omega
      have hidx : i.succ = (⟨i.1, hi_lt⟩ : Fin n).castSucc.succ := by ext; rfl
      exact hne ⟨i.1, hi_lt⟩ (heq.trans (by rw [hidx, extNode_castSucc_succ]))
    · exact hij rfl
    · have hjs : j.succ ≤ i.castSucc := by change j.1 + 1 ≤ i.1; exact hgt
      have heq : t = extNode y j.succ := le_antisymm htj.2 ((hmono.monotone hjs).trans hti.1)
      have hj_lt : j.1 < n := by change j.1 < i.1 at hgt; omega
      have hidx : j.succ = (⟨j.1, hj_lt⟩ : Fin n).castSucc.succ := by ext; rfl
      exact hne ⟨j.1, hj_lt⟩ (heq.trans (by rw [hidx, extNode_castSucc_succ]))

/-! ### 3. Weighted Point Counting and Interlacing Regularity Sets -/

/-- Twice the weighted cardinality of $A \cap [0, 1]$ in $\mathbb{N}_\infty$, counting the
endpoints $0$ and $1$ with weight $1$ (representing $1/2$ before scaling) and interior points in
$(0, 1)$ with weight $2$ (representing $1$ before scaling). -/
noncomputable def weightedPointCount (A : Set ℝ) : ℕ∞ :=
  (if (0 : ℝ) ∈ A then 1 else 0) + (if (1 : ℝ) ∈ A then 1 else 0) +
    2 * Set.encard (A ∩ Set.Ioo 0 1)

/-- Defining equation for `Papers.arxiv_2112_10169.weightedPointCount`. -/
theorem weightedPointCount_def (A : Set ℝ) :
    weightedPointCount A =
      (if (0 : ℝ) ∈ A then 1 else 0) + (if (1 : ℝ) ∈ A then 1 else 0) +
        2 * Set.encard (A ∩ Set.Ioo 0 1) := by rfl

/-- Explicit cardinal characterization of the field admissibility condition
$2 n < \mathrm{weightedPointCount}(A)$: either $A \cap (0, 1)$ contains strictly more than $n$
points, or it contains exactly $n$ points together with at least one of the endpoints $0, 1$. -/
theorem two_mul_lt_weightedPointCount_iff {n : ℕ} {A : Set ℝ} :
    2 * (n : ℕ∞) < weightedPointCount A ↔
      (n : ℕ∞) < Set.encard (A ∩ Set.Ioo 0 1) ∨
        (Set.encard (A ∩ Set.Ioo 0 1) = n ∧ ((0 : ℝ) ∈ A ∨ (1 : ℝ) ∈ A)) := by
  rw [weightedPointCount_def]
  generalize Set.encard (A ∩ Set.Ioo 0 1) = k
  cases k with
  | top =>
    simp only [ENat.mul_top (OfNat.ofNat_ne_zero 2), add_top, ENat.natCast_lt_top, true_or,
      iff_true]
    exact_mod_cast ENat.natCast_lt_top (2 * n)
  | coe m =>
    by_cases h0 : (0 : ℝ) ∈ A <;> by_cases h1 : (1 : ℝ) ∈ A
    · simp only [h0, h1, ↓reduceIte, or_self, and_true]
      exact_mod_cast (by omega : 2 * n < 1 + 1 + 2 * m ↔ n < m ∨ m = n)
    · simp only [h0, h1, ↓reduceIte, or_false, and_true]
      exact_mod_cast (by omega : 2 * n < 1 + 0 + 2 * m ↔ n < m ∨ m = n)
    · simp only [h0, h1, ↓reduceIte, false_or, and_true]
      exact_mod_cast (by omega : 2 * n < 0 + 1 + 2 * m ↔ n < m ∨ m = n)
    · simp only [h0, h1, ↓reduceIte, or_self, and_false, or_false]
      exact_mod_cast (by omega : 2 * n < 0 + 0 + 2 * m ↔ n < m)

/-- If $A$ has weighted point count exceeding $n$, then for every $\mathbf{y} \in \overline{S}_n$
there exists $t \in A \cap [0, 1]$ such that $t - y_i \in (-1, 0) \cup (0, 1)$ for all $i$. -/
theorem exists_mem_avoiding_nodes_of_weightedPointCount {n : ℕ} {A : Set ℝ}
    (hA : 2 * (n : ℕ∞) < weightedPointCount A) {y : Fin n → ℝ} (hy : y ∈ closedSimplex n) :
    ∃ t ∈ A ∩ Set.Icc 0 1, ∀ i : Fin n, t - y i ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 := by
  let S := A ∩ Set.Ioo (0 : ℝ) 1
  have hrange_fin : (Set.range y).Finite := Set.finite_range y
  have hrange_le : (Set.range y).encard ≤ n := by
    calc
      (Set.range y).encard = (y '' Set.univ).encard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin n)).encard := Set.encard_image_le y Set.univ
      _ = n := by simp
  have hin_diff : ∀ t ∈ S, t ∉ Set.range y →
      t ∈ A ∩ Set.Icc 0 1 ∧ ∀ i : Fin n, t - y i ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 := by
    intro t ht hnot
    refine ⟨⟨ht.1, Set.Ioo_subset_Icc_self ht.2⟩, fun i ↦ ?_⟩
    have hyi := hy.1 i
    rcases lt_or_gt_of_ne (fun heq ↦ hnot ⟨i, heq.symm⟩ : t ≠ y i) with hlt | hgt
    · exact Or.inl ⟨by linarith [ht.2.1, hyi.2], by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith [ht.2.2, hyi.1]⟩
  rcases two_mul_lt_weightedPointCount_iff.mp hA with hlt | ⟨heq, hend⟩
  · obtain ⟨t, htS, htnot⟩ := Set.not_subset.mp fun hsub ↦
      not_le_of_gt hlt ((Set.encard_le_encard hsub).trans hrange_le)
    exact ⟨t, (hin_diff t htS htnot).1, (hin_diff t htS htnot).2⟩
  · by_cases hsub : S ⊆ Set.range y
    · have hSfin : S.Finite := hrange_fin.subset hsub
      have hcard_le : hrange_fin.toFinset.card ≤ hSfin.toFinset.card := by
        have hc1 : (hSfin.toFinset.card : ℕ∞) = n :=
          hSfin.encard_eq_coe_toFinset_card.symm.trans heq
        have hc2 : (hrange_fin.toFinset.card : ℕ∞) ≤ n :=
          hrange_fin.encard_eq_coe_toFinset_card.symm ▸ hrange_le
        exact_mod_cast hc2.trans_eq hc1.symm
      have hfsub : hSfin.toFinset ⊆ hrange_fin.toFinset :=
        fun _ hz ↦ hrange_fin.mem_toFinset.mpr (hsub (hSfin.mem_toFinset.mp hz))
      have hfeq := Finset.eq_of_subset_of_card_le hfsub hcard_le
      have hy_in_S : ∀ i : Fin n, y i ∈ S := fun i ↦
        hSfin.mem_toFinset.mp (hfeq ▸ hrange_fin.mem_toFinset.mpr ⟨i, rfl⟩)
      rcases hend with h0 | h1
      · exact ⟨0, ⟨h0, le_rfl, zero_le_one⟩, fun i ↦
          Or.inl ⟨by linarith [(hy_in_S i).2.2], by linarith [(hy_in_S i).2.1]⟩⟩
      · exact ⟨1, ⟨h1, zero_le_one, le_rfl⟩, fun i ↦
          Or.inr ⟨by linarith [(hy_in_S i).2.2], by linarith [(hy_in_S i).2.1]⟩⟩
    · obtain ⟨t, htS, htnot⟩ := Set.not_subset.mp hsub
      exact ⟨t, (hin_diff t htS htnot).1, (hin_diff t htS htnot).2⟩

/-- If $A$ has weighted point count exceeding $n$, then $A \cap [0, 1]$ contains a strictly
increasing $(n + 1)$-tuple. -/
theorem exists_strictMono_mem_of_weightedPointCount {n : ℕ} {A : Set ℝ}
    (hA : 2 * (n : ℕ∞) < weightedPointCount A) :
    ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ ∀ j, t j ∈ A ∩ Set.Icc 0 1 := by
  have hencard : ((n + 1 : ℕ) : ℕ∞) ≤ (A ∩ Set.Icc 0 1).encard := by
    rcases two_mul_lt_weightedPointCount_iff.mp hA with hlt | ⟨heq, hend⟩
    · exact (Order.add_one_le_of_lt hlt).trans
        (Set.encard_le_encard (Set.inter_subset_inter_right A Set.Ioo_subset_Icc_self))
    · rcases hend with h0 | h1
      · have hnot : (0 : ℝ) ∉ A ∩ Set.Ioo 0 1 := fun h ↦ lt_irrefl 0 h.2.1
        have hsub : insert (0 : ℝ) (A ∩ Set.Ioo 0 1) ⊆ A ∩ Set.Icc 0 1 := by
          rintro x (rfl | hx)
          · exact ⟨h0, le_rfl, zero_le_one⟩
          · exact ⟨hx.1, Set.Ioo_subset_Icc_self hx.2⟩
        calc
          ((n + 1 : ℕ) : ℕ∞) = (A ∩ Set.Ioo 0 1).encard + 1 := by simp [heq]
          _ = (insert (0 : ℝ) (A ∩ Set.Ioo 0 1)).encard :=
            (Set.encard_insert_of_notMem hnot).symm
          _ ≤ (A ∩ Set.Icc 0 1).encard := Set.encard_le_encard hsub
      · have hnot : (1 : ℝ) ∉ A ∩ Set.Ioo 0 1 := fun h ↦ lt_irrefl 1 h.2.2
        have hsub : insert (1 : ℝ) (A ∩ Set.Ioo 0 1) ⊆ A ∩ Set.Icc 0 1 := by
          rintro x (rfl | hx)
          · exact ⟨h1, zero_le_one, le_rfl⟩
          · exact ⟨hx.1, Set.Ioo_subset_Icc_self hx.2⟩
        calc
          ((n + 1 : ℕ) : ℕ∞) = (A ∩ Set.Ioo 0 1).encard + 1 := by simp [heq]
          _ = (insert (1 : ℝ) (A ∩ Set.Ioo 0 1)).encard :=
            (Set.encard_insert_of_notMem hnot).symm
          _ ≤ (A ∩ Set.Icc 0 1).encard := Set.encard_le_encard hsub
  have hexF : ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∩ Set.Icc 0 1 ∧ F.card = n + 1 := by
    by_cases hfin : (A ∩ Set.Icc 0 1).Finite
    · have hcard : n + 1 ≤ hfin.toFinset.card := by
        exact_mod_cast (hfin.encard_eq_coe_toFinset_card ▸ hencard)
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨F, fun x hx ↦ hfin.mem_toFinset.mp (hFsub hx), hFcard⟩
    · exact Set.Infinite.exists_subset_card_eq hfin (n + 1)
  obtain ⟨F, hFsub, hFcard⟩ := hexF
  exact ⟨fun j ↦ F.orderEmbOfFin hFcard j, (F.orderEmbOfFin hFcard).strictMono,
    fun j ↦ hFsub (F.orderEmbOfFin_mem hFcard j)⟩

/-- The interlacing regularity set $Y_n(A)$ of non-degenerate node systems $\mathbf{y} \in S_n$ for
which every partition interval $I_j(\mathbf{y})$ meets $A$ in its $[0, 1]$-relative interior. -/
def interlacingSet (n : ℕ) (A : Set ℝ) : Set (Fin n → ℝ) :=
  {y ∈ openSimplex n | ∀ j : Fin (n + 1), (relInteriorUnit (nodeInterval y j) ∩ A).Nonempty}

/-- Defining equation for `Papers.arxiv_2112_10169.interlacingSet`. -/
theorem interlacingSet_def (n : ℕ) (A : Set ℝ) :
    interlacingSet n A =
      {y ∈ openSimplex n |
        ∀ j : Fin (n + 1), (relInteriorUnit (nodeInterval y j) ∩ A).Nonempty} := by rfl

@[simp, grind =]
theorem mem_interlacingSet_iff {n : ℕ} {A : Set ℝ} {y : Fin n → ℝ} :
    y ∈ interlacingSet n A ↔
      y ∈ openSimplex n ∧
        ∀ j : Fin (n + 1), (relInteriorUnit (nodeInterval y j) ∩ A).Nonempty := by rfl

/-- Every element of the interlacing regularity set belongs to the open simplex. -/
theorem interlacingSet_subset_openSimplex (n : ℕ) (A : Set ℝ) :
    interlacingSet n A ⊆ openSimplex n :=
  fun _ hy ↦ hy.1

/-- Monotonicity of `interlacingSet` in the target set $A$. -/
theorem interlacingSet_mono {n : ℕ} {A B : Set ℝ} (h : A ⊆ B) :
    interlacingSet n A ⊆ interlacingSet n B :=
  fun _ hy ↦ ⟨hy.1, fun j ↦ (hy.2 j).mono (Set.inter_subset_inter_right _ h)⟩

/-- Explicit interlacing-witness characterization of membership in `interlacingSet n A`. -/
theorem mem_interlacingSet_iff_exists_interlacing {n : ℕ} {A : Set ℝ} {y : Fin n → ℝ} :
    y ∈ interlacingSet n A ↔
      y ∈ openSimplex n ∧
        ∃ t : Fin (n + 1) → ℝ,
          (∀ j, t j ∈ A ∩ nodeInterval y j) ∧
            ∀ i : Fin n, t i.castSucc < y i ∧ y i < t i.succ := by
  constructor
  · rintro ⟨hy, hj⟩
    choose t ht using hj
    refine ⟨hy, t, fun j ↦ ⟨(ht j).2, ((mem_relInteriorUnit_nodeInterval_iff hy).mp (ht j).1).1⟩,
      fun i ↦ ?_⟩
    have hL := (mem_relInteriorUnit_nodeInterval_iff hy).mp (ht i.castSucc).1
    have hR := (mem_relInteriorUnit_nodeInterval_iff hy).mp (ht i.succ).1
    exact ⟨lt_of_le_of_ne (by simpa using hL.1.2) (hL.2 i),
      lt_of_le_of_ne (by simpa [extNode_succ_castSucc] using hR.1.1) (Ne.symm (hR.2 i))⟩
  · rintro ⟨hy, t, htA, hlt⟩
    refine ⟨hy, fun j ↦ ⟨t j, (mem_relInteriorUnit_nodeInterval_iff hy).mpr ⟨(htA j).2, ?_⟩,
      (htA j).1⟩⟩
    intro i
    by_cases hji : j ≤ i.castSucc
    · rcases eq_or_lt_of_le hji with rfl | hjlt
      · exact (hlt i).1.ne
      · have hm_lt : j.1 < n := lt_trans (by exact hjlt) i.2
        let m : Fin n := ⟨j.1, hm_lt⟩
        have hjm : j = m.castSucc := by ext; rfl
        have hmi : m < i := by change j.1 < i.1; exact hjlt
        exact ((hjm ▸ (hlt m).1).trans (hy.2 hmi)).ne
    · have hij : i.succ ≤ j := by change i.1 + 1 ≤ j.1; change ¬ j.1 ≤ i.1 at hji; omega
      rcases eq_or_lt_of_le hij with hjeq | hjgt
      · subst hjeq; exact (hlt i).2.ne'
      · have hm_lt : j.1 - 1 < n := by omega
        let m : Fin n := ⟨j.1 - 1, hm_lt⟩
        have hjm : j = m.succ := by
          ext; change j.1 = j.1 - 1 + 1; change i.1 + 1 < j.1 at hjgt; omega
        have him : i < m := by change i.1 < j.1 - 1; change i.1 + 1 < j.1 at hjgt; omega
        exact ((hy.2 him).trans (hjm ▸ (hlt m).2)).ne'

private theorem mem_interlacingSet_iff_exists_strict_Icc {n : ℕ} {A : Set ℝ} {y : Fin n → ℝ} :
    y ∈ interlacingSet n A ↔
      ∃ t : Fin (n + 1) → ℝ,
        (∀ j, t j ∈ A ∩ Set.Icc 0 1) ∧
          ∀ i : Fin n, t i.castSucc < y i ∧ y i < t i.succ := by
  rw [mem_interlacingSet_iff_exists_interlacing]
  constructor
  · rintro ⟨hy, t, ht, hlt⟩
    exact ⟨t, fun j ↦ ⟨(ht j).1, nodeInterval_subset_Icc
      (openSimplex_subset_closedSimplex n hy) j (ht j).2⟩, hlt⟩
  · rintro ⟨t, ht, hlt⟩
    have ht_mono : StrictMono t :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hlt i).1.trans (hlt i).2
    have hy : y ∈ openSimplex n := by
      refine ⟨fun i ↦ ⟨lt_of_le_of_lt (ht i.castSucc).2.1 (hlt i).1,
        lt_of_lt_of_le (hlt i).2 (ht i.succ).2.2⟩, fun i₁ i₂ hi ↦ ?_⟩
      have hsucc : i₁.succ ≤ i₂.castSucc := by change i₁.1 + 1 ≤ i₂.1; exact hi
      exact ((hlt i₁).2.trans_le (ht_mono.monotone hsucc)).trans (hlt i₂).1
    refine ⟨hy, t, fun j ↦ ⟨(ht j).1, ?_, ?_⟩, hlt⟩
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa using (ht 0).2.1
      · simpa [extNode_succ_castSucc] using (hlt i).2.le
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [Fin.succ_last] using (ht (Fin.last n)).2.2
      · simpa using (hlt i).1.le

/-- If $A$ has weighted point count exceeding $n$, then the interlacing regularity set $Y_n(A)$
is nonempty. -/
theorem nonempty_interlacingSet_of_weightedPointCount {n : ℕ} {A : Set ℝ}
    (hA : 2 * (n : ℕ∞) < weightedPointCount A) :
    (interlacingSet n A).Nonempty := by
  obtain ⟨t, ht_mono, htA⟩ := exists_strictMono_mem_of_weightedPointCount hA
  refine ⟨fun i ↦ (t i.castSucc + t i.succ) / 2,
    mem_interlacingSet_iff_exists_strict_Icc.mpr ⟨t, htA, fun i ↦ ?_⟩⟩
  have hlt : t i.castSucc < t i.succ := ht_mono Fin.castSucc_lt_succ
  constructor <;> linarith

/-- The interlacing regularity set $Y_n(A)$ is open in `Fin n → ℝ`. -/
theorem isOpen_interlacingSet (n : ℕ) (A : Set ℝ) : IsOpen (interlacingSet n A) := by
  have heq : interlacingSet n A =
      ⋃ t : {t : Fin (n + 1) → ℝ // ∀ j, t j ∈ A ∩ Set.Icc 0 1},
        ⋂ i : Fin n, {y : Fin n → ℝ | t.1 i.castSucc < y i} ∩
          {y : Fin n → ℝ | y i < t.1 i.succ} := by
    ext y
    rw [mem_interlacingSet_iff_exists_strict_Icc]
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Subtype.exists, exists_prop]
  rw [heq]
  exact isOpen_iUnion fun t ↦ isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

private lemma strictMono_fin_upper_bound {n m : ℕ} (hm : n + 1 ≤ m) {φ : Fin (n + 1) → Fin m}
    (hφ : StrictMono φ) (j : Fin (n + 1)) :
    (φ j).1 ≤ m - (n + 1) + j.1 := by
  suffices ∀ d : ℕ, ∀ j : Fin (n + 1), n - j.1 = d → (φ j).1 ≤ m - (n + 1) + j.1 from
    this (n - j.1) j rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have hlt : (φ j).1 < m := (φ j).2
    omega
  | succ d ih =>
    intro j hj
    have hjlt : j.1 + 1 < n + 1 := by omega
    let j' : Fin (n + 1) := ⟨j.1 + 1, hjlt⟩
    have hj'val : j'.1 = j.1 + 1 := rfl
    have hφlt : (φ j).1 < (φ j').1 := hφ (show j.1 < j'.1 by omega)
    have hih := ih j' (by omega)
    omega

private lemma joinedIn_interlacingSet_finset_to_topMid {n : ℕ} {F : Finset ℝ}
    (hF : (F : Set ℝ) ⊆ Set.Icc 0 1) (hm : n + 1 ≤ F.card)
    {z : Fin n → ℝ} (hz : z ∈ interlacingSet n (F : Set ℝ)) :
    let m := F.card
    let c := F.orderEmbOfFin rfl
    let w : Fin n → ℝ := fun i ↦
      (c ⟨m - (n + 1) + i.1, by omega⟩ + c ⟨m - n + i.1, by omega⟩) / 2
    JoinedIn (interlacingSet n (F : Set ℝ)) z w := by
  intro m c w
  have hc_mem : ∀ r : Fin m, c r ∈ (F : Set ℝ) ∩ Set.Icc 0 1 := fun r ↦
    ⟨F.orderEmbOfFin_mem rfl r, hF (F.orderEmbOfFin_mem rfl r)⟩
  suffices ∀ k : ℕ, (hk : k ≤ n) →
      ∀ u ∈ interlacingSet n (F : Set ℝ),
        (∀ i : Fin n, k ≤ i.1 → u i = w i) →
        JoinedIn (interlacingSet n (F : Set ℝ)) u w from
    this n le_rfl z hz fun i hi ↦ absurd hi (not_le_of_gt i.2)
  intro k
  induction k with
  | zero =>
    intro _ u hu halign
    have huw : u = w := funext fun i ↦ halign i (Nat.zero_le _)
    subst huw
    exact JoinedIn.refl hu
  | succ k ih =>
    intro hk u hu halign
    obtain ⟨tu, htu, hltu⟩ := mem_interlacingSet_iff_exists_strict_Icc.mp hu
    have htu_mono : StrictMono tu :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hltu i).1.trans (hltu i).2
    have hφ_ex : ∀ j : Fin (n + 1), ∃ r : Fin m, c r = tu j := by
      intro j
      have hrange : Set.range c = (F : Set ℝ) := Finset.range_orderEmbOfFin F rfl
      exact Set.mem_range.mp (hrange.symm ▸ (htu j).1)
    choose φ hφ_eq using hφ_ex
    have hφ_mono : StrictMono φ := fun a b hab ↦
      c.strictMono.lt_iff_lt.mp (by rw [hφ_eq, hφ_eq]; exact htu_mono hab)
    let i₀ : Fin n := ⟨k, hk⟩
    let idxL : Fin m := ⟨m - (n + 1) + k, by omega⟩
    let idxR : Fin m := ⟨m - n + k, by omega⟩
    have hcL_lt_cR : c idxL < c idxR :=
      c.strictMono (show m - (n + 1) + k < m - n + k by omega)
    have hw_i0 : w i₀ = (c idxL + c idxR) / 2 := rfl
    have htu_left_le : tu i₀.castSucc ≤ c idxL := by
      rw [← hφ_eq]
      exact c.strictMono.monotone (strictMono_fin_upper_bound hm hφ_mono i₀.castSucc)
    have htu_right_le : tu i₀.succ ≤ c idxR := by
      rw [← hφ_eq]
      have hb := strictMono_fin_upper_bound hm hφ_mono i₀.succ
      refine c.strictMono.monotone (show (φ i₀.succ).1 ≤ m - n + k by
        change (φ i₀.succ).1 ≤ m - (n + 1) + (k + 1) at hb; omega)
    let u' : Fin n → ℝ := Function.update u i₀ (w i₀)
    let γ : unitInterval → Fin n → ℝ := fun s ↦
      Function.update u i₀ ((1 - (s : ℝ)) * u i₀ + (s : ℝ) * w i₀)
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun i ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp only [γ, Function.update_self]
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      · simp only [γ, Function.update_of_ne hi]; exact continuous_const
    have hγ0 : γ 0 = u := by ext i; by_cases hi : i = i₀ <;> simp [γ, hi]
    have hγ1 : γ 1 = u' := by ext i; by_cases hi : i = i₀ <;> simp [γ, u', hi]
    have hγ_mem : ∀ s : unitInterval, γ s ∈ interlacingSet n (F : Set ℝ) := by
      intro s
      refine mem_interlacingSet_iff_exists_strict_Icc.mpr
        ⟨fun j ↦ if j.1 ≤ k then tu j else c ⟨m - (n + 1) + j.1, by omega⟩,
          fun j ↦ ?_, fun i ↦ ?_⟩
      · dsimp only
        split_ifs
        · exact htu j
        · exact hc_mem _
      · rcases lt_trichotomy i.1 k with hilt | hiek | higt
        · have hne : i ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl k hilt
          have hc1 : i.castSucc.1 ≤ k := by change i.1 ≤ k; omega
          have hc2 : i.succ.1 ≤ k := by change i.1 + 1 ≤ k; omega
          simp only [γ, Function.update_of_ne hne, hc1, hc2, ↓reduceIte]
          exact hltu i
        · have hieq : i = i₀ := Fin.ext hiek
          subst hieq
          have hc1 : i₀.castSucc.1 ≤ k := le_rfl
          have hc2 : ¬ i₀.succ.1 ≤ k := by change ¬ k + 1 ≤ k; omega
          have hidx_eq : (⟨m - (n + 1) + i₀.succ.1, by omega⟩ : Fin m) = idxR := by
            ext; change m - (n + 1) + (k + 1) = m - n + k; omega
          simp only [γ, Function.update_self, hc1, hc2, ↓reduceIte, hidx_eq]
          have hu_mem : u i₀ ∈ Set.Ioo (tu i₀.castSucc) (c idxR) :=
            ⟨(hltu i₀).1, lt_of_lt_of_le (hltu i₀).2 htu_right_le⟩
          have hw_mem : w i₀ ∈ Set.Ioo (tu i₀.castSucc) (c idxR) := ⟨by linarith, by linarith⟩
          simpa [smul_eq_mul] using convex_Ioo (tu i₀.castSucc) (c idxR) hu_mem hw_mem
            (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))
        · have hne : i ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl k higt
          have hc1 : ¬ i.1 ≤ k := by omega
          have hc2 : ¬ i.succ.1 ≤ k := by change ¬ i.1 + 1 ≤ k; omega
          have hu_eq : u i = w i := halign i higt
          have hidxR_eq : (⟨m - (n + 1) + i.succ.1, by omega⟩ : Fin m) =
              ⟨m - n + i.1, by omega⟩ := by
            ext; change m - (n + 1) + (i.1 + 1) = m - n + i.1; omega
          simp only [γ, Function.update_of_ne hne, hu_eq, Fin.val_castSucc, hc1, hc2, ↓reduceIte,
            hidxR_eq]
          have hci_lt : c ⟨m - (n + 1) + i.1, by omega⟩ < c ⟨m - n + i.1, by omega⟩ :=
            c.strictMono (show m - (n + 1) + i.1 < m - n + i.1 by omega)
          have hwi_def : w i =
              (c ⟨m - (n + 1) + i.1, by omega⟩ + c ⟨m - n + i.1, by omega⟩) / 2 := rfl
          constructor <;> linarith
    have hjoin_step : JoinedIn (interlacingSet n (F : Set ℝ)) u u' :=
      ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := hγ0, target' := hγ1 }, hγ_mem⟩
    have hu'_mem : u' ∈ interlacingSet n (F : Set ℝ) := hγ1 ▸ hγ_mem 1
    have hu'_align : ∀ i : Fin n, k ≤ i.1 → u' i = w i := by
      intro i hi
      rcases eq_or_lt_of_le hi with hkeq | hklt
      · subst i₀; have hieq : i = ⟨k, hk⟩ := Fin.ext hkeq.symm; subst hieq; simp [u']
      · have hne : i ≠ i₀ := fun h ↦ by subst h; exact lt_irrefl k hklt
        simp [u', hne, halign i hklt]
    exact hjoin_step.trans (ih (Nat.le_of_succ_le hk) u' hu'_mem hu'_align)

/-- Whenever nonempty, the interlacing regularity set $Y_n(A)$ is path-connected. -/
theorem isPathConnected_interlacingSet {n : ℕ} {A : Set ℝ}
    (h : (interlacingSet n A).Nonempty) :
    IsPathConnected (interlacingSet n A) := by
  obtain ⟨x₀, hx₀⟩ := h
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  obtain ⟨tx, htx, hltx⟩ := mem_interlacingSet_iff_exists_strict_Icc.mp hx₀
  obtain ⟨ty, hty, hlty⟩ := mem_interlacingSet_iff_exists_strict_Icc.mp hy
  let F : Finset ℝ := Finset.univ.image tx ∪ Finset.univ.image ty
  have hF_sub : (F : Set ℝ) ⊆ A ∩ Set.Icc 0 1 := by
    intro r hr
    simp only [F, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hr
    rcases hr with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact htx j
    · exact hty j
  have htx_mono : StrictMono tx :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hltx i).1.trans (hltx i).2
  have hm : n + 1 ≤ F.card := by
    calc
      n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := by simp
      _ = (Finset.univ.image tx).card := (Finset.card_image_of_injective _ htx_mono.injective).symm
      _ ≤ F.card := Finset.card_le_card Finset.subset_union_left
  have hxF : x₀ ∈ interlacingSet n (F : Set ℝ) := by
    refine mem_interlacingSet_iff_exists_strict_Icc.mpr ⟨tx, fun j ↦ ⟨?_, (htx j).2⟩, hltx⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_image_of_mem tx (Finset.mem_univ j)))
  have hyF : y ∈ interlacingSet n (F : Set ℝ) := by
    refine mem_interlacingSet_iff_exists_strict_Icc.mpr ⟨ty, fun j ↦ ⟨?_, (hty j).2⟩, hlty⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Finset.mem_image_of_mem ty (Finset.mem_univ j)))
  have hFIcc : (F : Set ℝ) ⊆ Set.Icc 0 1 := fun r hr ↦ (hF_sub hr).2
  have hFA : (F : Set ℝ) ⊆ A := fun r hr ↦ (hF_sub hr).1
  exact ((joinedIn_interlacingSet_finset_to_topMid hFIcc hm hxF).trans
    (joinedIn_interlacingSet_finset_to_topMid hFIcc hm hyF).symm).mono (interlacingSet_mono hFA)

/-! ### 4. Full-Simplex Regularity Criterion ($Y_n([0, 1] \setminus X) = S_n$) -/

/-- If $X \subseteq \mathbb{R}$ has empty interior in $\mathbb{R}$, then the regularity set of
$[0, 1] \setminus X$ equals the full open simplex $S_n$. -/
theorem interlacingSet_Icc_diff_eq_openSimplex_of_interior_eq_empty {n : ℕ} {X : Set ℝ}
    (hInt : interior X = ∅) :
    interlacingSet n (Set.Icc 0 1 \ X) = openSimplex n := by
  refine Set.Subset.antisymm (interlacingSet_subset_openSimplex n _) fun y hy ↦ ⟨hy, fun j ↦ ?_⟩
  have hab : extNode y j.castSucc < extNode y j.succ :=
    mem_openSimplex_iff_extNode_strictMono.mp hy Fin.castSucc_lt_succ
  have hIoo_sub_Icc : Set.Ioo (extNode y j.castSucc) (extNode y j.succ) ⊆ Set.Icc 0 1 :=
    Set.Ioo_subset_Icc_self.trans
      (nodeInterval_subset_Icc (openSimplex_subset_closedSimplex n hy) j)
  have hnot_sub : ¬ Set.Ioo (extNode y j.castSucc) (extNode y j.succ) ⊆ X := fun hsub ↦ by
    have hsub_int := interior_maximal hsub isOpen_Ioo
    rw [hInt, Set.subset_empty_iff] at hsub_int
    exact (Set.nonempty_Ioo.mpr hab).ne_empty hsub_int
  obtain ⟨t, htIoo, htX⟩ := Set.not_subset.mp hnot_sub
  exact ⟨t, mem_relInteriorUnit_iff.mpr ⟨hIoo_sub_Icc htIoo,
    Set.Ioo (extNode y j.castSucc) (extNode y j.succ), isOpen_Ioo, htIoo,
    Set.inter_subset_left.trans Set.Ioo_subset_Icc_self⟩, hIoo_sub_Icc htIoo, htX⟩

/-- For $n \ge 2$ and $X \subseteq [0, 1]$, the interlacing regularity set of $[0, 1] \setminus X$
equals the open simplex $S_n$ if and only if $X$ has empty interior. -/
theorem interlacingSet_Icc_diff_eq_openSimplex_iff {n : ℕ} (hn : 2 ≤ n) {X : Set ℝ}
    (hX : X ⊆ Set.Icc 0 1) :
    interlacingSet n (Set.Icc 0 1 \ X) = openSimplex n ↔ interior X = ∅ := by
  refine ⟨fun heq ↦ ?_, interlacingSet_Icc_diff_eq_openSimplex_of_interior_eq_empty⟩
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hx₀Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [interior_Icc] using interior_mono hX hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let δ := min (ε / 2) (min (x₀ / 2) ((1 - x₀) / 2))
  have hδ : 0 < δ :=
    lt_min (half_pos hε) (lt_min (by linarith [hx₀Ioo.1]) (by linarith [hx₀Ioo.2]))
  have hδ_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_x0 : δ ≤ x₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1x0 : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a := x₀ - δ
  let b := x₀ + δ
  have ha0 : 0 < a := by linarith [hx₀Ioo.1]
  have hab : a < b := by linarith
  have hb1 : b < 1 := by linarith [hx₀Ioo.2]
  have hIcc_X : Set.Icc a b ⊆ X := fun t ht ↦ interior_subset (hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]))
  let y : Fin n → ℝ := fun i ↦
    if i.1 = 0 then a else b + ((i.1 - 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ)
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hy : y ∈ openSimplex n := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi0 : i.1 = 0
      · simp [y, hi0, ha0, hab.trans hb1]
      · simp only [y, hi0, ↓reduceIte]
        have hnonneg : 0 ≤ ((i.1 - 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hnpos.le
        have hlt_n : ((i.1 - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i.1 - 1 < n)
        have hlt_1b : ((i.1 - 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) < 1 - b := by
          rw [div_lt_iff₀ hnpos]; nlinarith
        exact ⟨by linarith, by linarith⟩
    · have hj0 : j.1 ≠ 0 := by change i.1 < j.1 at hij; omega
      by_cases hi0 : i.1 = 0
      · simp only [y, hi0, hj0, ↓reduceIte]
        have hnonneg : 0 ≤ ((j.1 - 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hnpos.le
        linarith
      · simp only [y, hi0, hj0, ↓reduceIte]
        have hij_sub : ((i.1 - 1 : ℕ) : ℝ) < ((j.1 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by change i.1 < j.1 at hij; omega : i.1 - 1 < j.1 - 1)
        have hstep : ((i.1 - 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) <
            ((j.1 - 1 : ℕ) : ℝ) * (1 - b) / (n : ℝ) := by
          rw [div_lt_div_iff_of_pos_right hnpos]
          exact mul_lt_mul_of_pos_right hij_sub (by linarith)
        linarith
  let j₁ : Fin (n + 1) := ⟨1, by omega⟩
  obtain ⟨t, htrint, ht_diff⟩ := (heq ▸ hy).2 j₁
  have htj : t ∈ nodeInterval y j₁ := (relInteriorUnit_subset _ htrint).1
  have hleft : extNode y j₁.castSucc = a := by
    have hidx : j₁.castSucc = (⟨0, by omega⟩ : Fin n).castSucc.succ := by ext; rfl
    rw [hidx, extNode_castSucc_succ]; simp [y]
  have hright : extNode y j₁.succ = b := by
    have hidx : j₁.succ = (⟨1, by omega⟩ : Fin n).castSucc.succ := by ext; rfl
    rw [hidx, extNode_castSucc_succ]; simp [y]
  rw [nodeInterval_def, hleft, hright] at htj
  exact ht_diff.2 (hIcc_X htj)

/-- Exact $n = 1$ criterion: the interlacing regularity set of $[0, 1] \setminus X$ equals the open
simplex $S_1$ if and only if neither $0$ nor $1$ belongs to the $[0, 1]$-relative interior of
$X$. -/
theorem interlacingSet_one_Icc_diff_eq_openSimplex_iff {X : Set ℝ} :
    interlacingSet 1 (Set.Icc 0 1 \ X) = openSimplex 1 ↔
      (0 : ℝ) ∉ relInteriorUnit X ∧ (1 : ℝ) ∉ relInteriorUnit X := by
  constructor
  · intro heq
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · obtain ⟨_, U, hUo, h0U, hUX⟩ := mem_relInteriorUnit_iff.mp h0
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
      let c := min (ε / 2) (1 / 2)
      have hc0 : 0 < c := lt_min (half_pos hε) (by norm_num)
      have hc1 : c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let y : Fin 1 → ℝ := fun _ ↦ c
      have hy : y ∈ openSimplex 1 := ⟨fun _ ↦ ⟨hc0, hc1⟩, Subsingleton.strictMono y⟩
      obtain ⟨t, htrint, htdiff⟩ := (heq ▸ hy).2 0
      have htj := (relInteriorUnit_subset _ htrint).1
      rw [nodeInterval_zero_of_pos zero_lt_one] at htj
      have htU : t ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg htj.1]
        exact lt_of_le_of_lt htj.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)))
      exact htdiff.2 (hUX ⟨htU, htj.1, htj.2.trans hc1.le⟩)
    · obtain ⟨_, U, hUo, h1U, hUX⟩ := mem_relInteriorUnit_iff.mp h1
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo 1 h1U
      let δ := min (ε / 2) (1 / 2)
      have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
      let c := 1 - δ
      have hc0 : 0 < c := by linarith [min_le_right (ε / 2) (1 / 2)]
      have hc1 : c < 1 := by linarith
      let y : Fin 1 → ℝ := fun _ ↦ c
      have hy : y ∈ openSimplex 1 := ⟨fun _ ↦ ⟨hc0, hc1⟩, Subsingleton.strictMono y⟩
      obtain ⟨t, htrint, htdiff⟩ := (heq ▸ hy).2 (Fin.last 1)
      have htj := (relInteriorUnit_subset _ htrint).1
      rw [nodeInterval_last_of_pos zero_lt_one] at htj
      have htU : t ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hδ_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        constructor <;> linarith [htj.1, htj.2])
      exact htdiff.2 (hUX ⟨htU, hc0.le.trans htj.1, htj.2⟩)
  · rintro ⟨h0, h1⟩
    refine Set.Subset.antisymm (interlacingSet_subset_openSimplex 1 _) fun y hy ↦ ⟨hy, fun j ↦ ?_⟩
    fin_cases j
    · change (relInteriorUnit (nodeInterval y 0) ∩ (Set.Icc 0 1 \ X)).Nonempty
      rw [relInteriorUnit_nodeInterval_zero zero_lt_one hy]
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      refine h0 (mem_relInteriorUnit_iff.mpr
        ⟨⟨le_rfl, zero_le_one⟩, Set.Iio (y ⟨0, zero_lt_one⟩), isOpen_Iio, (hy.1 _).1, ?_⟩)
      rintro t ⟨htlt, ht0, ht1⟩
      by_contra htX
      exact Set.eq_empty_iff_forall_notMem.mp h_empty t ⟨⟨ht0, htlt⟩, ⟨ht0, ht1⟩, htX⟩
    · change (relInteriorUnit (nodeInterval y (Fin.last 1)) ∩ (Set.Icc 0 1 \ X)).Nonempty
      rw [relInteriorUnit_nodeInterval_last zero_lt_one hy]
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      refine h1 (mem_relInteriorUnit_iff.mpr
        ⟨⟨zero_le_one, le_rfl⟩, Set.Ioi (y ⟨0, zero_lt_one⟩), isOpen_Ioi, (hy.1 _).2, ?_⟩)
      rintro t ⟨htgt, ht0, ht1⟩
      by_contra htX
      exact Set.eq_empty_iff_forall_notMem.mp h_empty t ⟨⟨htgt, ht1⟩, ⟨ht0, ht1⟩, htX⟩

/-- Explicit $n = 1$ counterexample showing that $X = [1/3, 2/3] \subseteq [0, 1]$ has nonempty
interior yet $Y_1([0, 1] \setminus X) = S_1$. -/
theorem nonempty_interior_and_interlacingSet_one_eq_openSimplex :
    Set.Icc (1 / 3 : ℝ) (2 / 3) ⊆ Set.Icc 0 1 ∧
      (interior (Set.Icc (1 / 3 : ℝ) (2 / 3))).Nonempty ∧
      interlacingSet 1 (Set.Icc 0 1 \ Set.Icc (1 / 3 : ℝ) (2 / 3)) = openSimplex 1 := by
  refine ⟨fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
  · rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  · rw [interlacingSet_one_Icc_diff_eq_openSimplex_iff]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have h := (relInteriorUnit_subset _ h0).1; norm_num at h
    · have h := (relInteriorUnit_subset _ h1).1; norm_num at h

end Papers.arxiv_2112_10169

end
