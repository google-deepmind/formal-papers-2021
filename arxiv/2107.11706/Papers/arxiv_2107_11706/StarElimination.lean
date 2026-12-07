module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_11706.Basic
public import Papers.arxiv_2107_11706.ExtremalRows

/-!
# Complete-Graph Well-Spaced Rows, Greedy Upper Bound, and Graph-Level Star-Elimination

This module bridges the finite-set well-spaced row and set-level star-elimination machinery of
`WellSpacedRow.lean` and `ExtremalRows.lean` with proper total difference labelings and
$\chi_{td}(G)$ from `Basic.lean`, completing the graph-theoretic core of Section 2 ("Well-spaced
rows and star-elimination") of `arXiv:2107.11706v3` under standard Lean axioms:

1. **Complete graphs and cliques via well-spaced rows**: A proper $k$-total difference vertex
   labeling of the complete graph `⊤` on `V` is equivalent to an injective labeling into
   `{1, ..., k}` whose range is a well-spaced row. Consequently, every clique maps to a
   well-spaced row of the same cardinality, and
   `totalDiffChromaticNumber (⊤ : SimpleGraph V) = (minWellSpacedMax (Fintype.card V) : ℕ∞)`
   (yielding exact values $\chi_{td}(K_n) = E(n)$ for `n = 1, ..., 7`), while
   `totalDiffChromaticNumber_lt_edgeWeightingNumber_completeGraph_three` establishes
   $\chi_{td}(K_3) = 4 < 5 = \mu'(K_3)$.
2. **General greedy upper bound**: For every finite simple graph `G` with `Fintype.card V ≤ n`,
   `totalDiffChromaticNumber G ≤ (3 ^ Nat.clog 2 n : ℕ∞)` and
   `totalDiffChromaticNumber G ≤ (3 ^ ⌈Real.logb 2 (n : ℝ)⌉₊ : ℕ∞)` unconditionally for all
   `n : ℕ`, together with the real-analytic upper bound
   `(3 : ℝ) ^ ⌈Real.logb 2 (n : ℝ)⌉₊ < 3 * (n : ℝ) ^ Real.logb 2 3` for `1 ≤ n`.
3. **Graph-level star-elimination**: Around any vertex `v` in a graph admitting a proper $n$-total
   difference vertex labeling, any neighbor finset `N` maps injectively to a `f v`-acceptable
   subset of the available label set, so no vertex with at least `k` neighbors can carry a
   `k`-star-vulnerable label. Propagating along a star-elimination sequence yields both a localized
   metric-ball theorem (requiring degree `≥ k` only on a ball of radius `S.length - 1` around a
   chosen vertex `v₀`, suitable for rooted trees with a lower-degree root) and global/regular-graph
   lower bounds for `k = 3, 4, 6`, plus label-set restrictions at `(k, n) = (4, 8)` and `(5, 9)`.

## Main declarations

* `isTotalDiffVertexLabeling_top_iff`, `isWellSpacedFinset_image_of_isClique`,
  `minWellSpacedMax_le_of_isClique`, `totalDiffChromaticNumber_top`,
  `totalDiffChromaticNumber_completeGraph_fin`, and small-order evaluations
  `totalDiffChromaticNumber_completeGraph_fin_one` through
  `totalDiffChromaticNumber_completeGraph_fin_seven`,
  `edgeWeightingNumber_completeGraph_three`,
  `totalDiffChromaticNumber_lt_edgeWeightingNumber_completeGraph_three`.
* `totalDiffChromaticNumber_le_three_pow_clog`, `ceil_logb_two_eq_clog`,
  `totalDiffChromaticNumber_le_three_pow_ceil_logb`, `three_pow_ceil_logb_lt_three_mul_rpow`.
* `isStarAcceptable_image_of_isTotalDiffVertexLabeling`, `not_isStarVulnerable_of_neighbors`,
  `mem_getLast_of_isStarEliminationSeq_ball`,
  `not_hasTotalDiffLabeling_of_isStarEliminationSeq_ball`,
  `not_hasTotalDiffLabeling_of_isStarEliminationSeq`,
  `not_hasTotalDiffLabeling_of_isStarEliminationSeq_regular`.
* Concrete degree lower bounds and label-set restrictions:
  `seven_le_totalDiffChromaticNumber_of_neighbors_three_ball`,
  `seven_le_totalDiffChromaticNumber_of_neighbors_three`,
  `seven_le_totalDiffChromaticNumber_of_isRegularOfDegree_three`,
  `eight_le_totalDiffChromaticNumber_of_neighbors_four`,
  `eight_le_totalDiffChromaticNumber_of_isRegularOfDegree_four`,
  `twelve_le_totalDiffChromaticNumber_of_neighbors_six`,
  `twelve_le_totalDiffChromaticNumber_of_isRegularOfDegree_six`,
  `mem_labelSet_of_neighbors_four_eight`, `mem_labelSet_of_isRegularOfDegree_four_eight`,
  `mem_labelSet_of_neighbors_five_nine`, `mem_labelSet_of_isRegularOfDegree_five_nine`.

## Source correspondence

Corresponds to Section 2 ("Well-spaced rows and star-elimination", lines 220–426, plus complete
graph remarks on lines 59, 150, 229, and 1180 and the Section 1 line 91 $\mu'$ comparison on $K_3$)
of `arXiv:2107.11706v3` (`main.tex`):
* Lines 59, 150, 229, 1180 ($\chi_{td}(K_n) = E(n)$):
  `isTotalDiffVertexLabeling_top_iff`, `totalDiffChromaticNumber_top`,
  `totalDiffChromaticNumber_completeGraph_fin`, and small-order evaluations for `n = 1, ..., 7`.
* Line 91 ($K_3$ refutation of $\chi_{td}(G) \ge \mu'(G)$):
  `edgeWeightingNumber_completeGraph_three`,
  `totalDiffChromaticNumber_lt_edgeWeightingNumber_completeGraph_three`.
* Theorem 7 (`\label{General greedy bound for a graph}`, lines 222–227):
  `totalDiffChromaticNumber_le_three_pow_clog`,
  `totalDiffChromaticNumber_le_three_pow_ceil_logb`,
  `three_pow_ceil_logb_lt_three_mul_rpow`.
* Lines 281–426 (graph-level star-elimination):
  `isStarAcceptable_image_of_isTotalDiffVertexLabeling`,
  `not_isStarVulnerable_of_neighbors`,
  `mem_getLast_of_isStarEliminationSeq_ball`,
  `not_hasTotalDiffLabeling_of_isStarEliminationSeq_ball`,
  `not_hasTotalDiffLabeling_of_isStarEliminationSeq`,
  `not_hasTotalDiffLabeling_of_isStarEliminationSeq_regular`, and the degree-`3`, `4`, `5`, and
  `6` corollaries.

## Formalization Notes

* **Edge-weighting inequality $\chi_{td}(G) \ge \mu'(G)$ (Section 1, line 91)**: Under the
  literal edge-sum cap `f u + f v ≤ k`, $\mu'(K_3) = 5 > 4 = \chi_{td}(K_3)$
  (`totalDiffChromaticNumber_lt_edgeWeightingNumber_completeGraph_three`), because distinct incident
  edge sums force all three vertex weights of $K_3$ to be distinct positive integers, making the
  largest two have sum at least $2 + 3 = 5$.
* **Star-elimination terminal cardinality (lines 370 & 420–426)**: Line 426 summarizes
  star-elimination by stating that the existence of a star-elimination sequence with respect to `k`
  and `n` rules out a `k`-regular `n`-total-difference labeling. As noted on line 370 (and
  witnessed at `k = 4, n = 8` by `isStarEliminationSeq_four_eight_partial`), ruling out an
  `n`-labeling additionally requires the terminal set to satisfy `(S.getLast h).card ≤ k` (and
  nonemptiness of the vertex set); `not_hasTotalDiffLabeling_of_isStarEliminationSeq` and its
  ball/regular variants state this explicit terminal-cardinality hypothesis.
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Complete Graphs, Cliques, and Well-Spaced Rows -/

section CompleteGraphAndCliques

variable {V : Type*}

/-- A vertex labeling `f : V → ℕ` is a proper `k`-total difference vertex labeling of the complete
graph `⊤` on `V` if and only if `f` is injective, `Set.range f` is a well-spaced row, and
`f v ≤ k` for every `v : V`. -/
theorem isTotalDiffVertexLabeling_top_iff {k : ℕ} {f : V → ℕ} :
    IsTotalDiffVertexLabeling (⊤ : SimpleGraph V) k f ↔
      Function.Injective f ∧ IsWellSpacedRow (Set.range f) ∧ ∀ v, f v ≤ k := by
  rw [isTotalDiffVertexLabeling_iff, isWellSpacedRow_iff]
  constructor
  · rintro ⟨hIcc, hne, hnd, -, hnst⟩
    have hinj : Function.Injective f := fun u v huv ↦ by
      by_contra hne_uv
      exact hne ((top_adj u v).mpr hne_uv) huv
    refine ⟨hinj, ⟨?_, ?_, ?_⟩, fun v ↦ (Set.mem_Icc.mp (hIcc v)).2⟩
    · rintro _ ⟨v, rfl⟩
      exact (Set.mem_Icc.mp (hIcc v)).1
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ h2
      have huv : u ≠ v := by
        rintro rfl
        have hpos := (Set.mem_Icc.mp (hIcc u)).1
        omega
      exact hnd (hasLabelDouble_iff.mpr ⟨u, v, (top_adj u v).mpr huv, h2⟩)
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hap
      by_contra hfu_ne_fv
      have huv : u ≠ v := fun h ↦ hfu_ne_fv (congrArg f h)
      have hvw : v ≠ w := by
        rintro rfl
        apply hfu_ne_fv
        omega
      have huw : u ≠ w := by
        rintro rfl
        apply hfu_ne_fv
        omega
      exact hnst (hasLabelStaircase_iff.mpr
        ⟨u, v, w, (top_adj u v).mpr huv, (top_adj v w).mpr hvw, huw, by omega⟩)
  · rintro ⟨hinj, ⟨hpos, h2, h3ap⟩, hle⟩
    refine ⟨fun v ↦ Set.mem_Icc.mpr ⟨hpos _ ⟨v, rfl⟩, hle v⟩,
      fun u v hadj hEq ↦ ((top_adj u v).mp hadj) (hinj hEq), ?_, ?_, ?_⟩
    · intro hd
      obtain ⟨u, v, -, hEq⟩ := hasLabelDouble_iff.mp hd
      exact h2 _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hEq
    · intro hs
      obtain ⟨u, -, w, -, -, huw, hEq⟩ := hasLabelSandwich_iff.mp hs
      exact huw (hinj hEq)
    · intro hst
      obtain ⟨u, v, w, huv, -, -, hap⟩ := hasLabelStaircase_iff.mp hst
      have hfu_eq_fv : f u = f v := h3ap ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩ (by omega)
      exact ((top_adj u v).mp huv) (hinj hfu_eq_fv)

/-- Under any proper `k`-total difference vertex labeling `f` of `G`, every finite clique `s` maps
to a well-spaced finset `s.image f` of the same cardinality bounded above by `k`. -/
theorem isWellSpacedFinset_image_of_isClique {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} {s : Finset V}
    (hf : IsTotalDiffVertexLabeling G k f) (hs : G.IsClique (s : Set V)) :
    IsWellSpacedFinset (s.image f) ∧ (s.image f).card = s.card ∧ ∀ x ∈ s.image f, x ≤ k := by
  classical
  let φ : (⊤ : SimpleGraph s) →g G :=
    { toFun := Subtype.val
      map_rel' := fun {u v} h ↦ hs u.2 v.2 (fun hval ↦ ((top_adj u v).mp h) (Subtype.ext hval)) }
  have htop : IsTotalDiffVertexLabeling (⊤ : SimpleGraph s) k (f ∘ φ) :=
    hf.comp_injective_hom φ Subtype.val_injective
  obtain ⟨hinj, hwsr, hle⟩ := isTotalDiffVertexLabeling_top_iff.mp htop
  have hrange : ((s.image f : Finset ℕ) : Set ℕ) = Set.range (f ∘ φ) := by
    ext x
    simp [φ]
  refine ⟨?_, ?_, ?_⟩
  · rw [← coe_isWellSpacedRow_iff, hrange]
    exact hwsr
  · refine Finset.card_image_of_injOn fun u hu v hv huv ↦ ?_
    exact congrArg Subtype.val (hinj (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact hle ⟨v, hv⟩

/-- If `G` contains a finite clique `s` and admits a proper `k`-total difference vertex labeling,
then `minWellSpacedMax s.card ≤ k`. -/
theorem minWellSpacedMax_le_of_isClique {G : SimpleGraph V} {k : ℕ} {f : V → ℕ} {s : Finset V}
    (hf : IsTotalDiffVertexLabeling G k f) (hs : G.IsClique (s : Set V)) :
    minWellSpacedMax s.card ≤ k := by
  classical
  obtain ⟨hwsr, hcard, hle⟩ := isWellSpacedFinset_image_of_isClique hf hs
  rw [← hcard]
  exact minWellSpacedMax_le_of_isWellSpacedFinset hwsr hle

/-- The total difference chromatic number of the complete graph `⊤` on a finite vertex type `V`
equals `minWellSpacedMax (Fintype.card V)`. -/
theorem totalDiffChromaticNumber_top [Fintype V] :
    totalDiffChromaticNumber (⊤ : SimpleGraph V) = (minWellSpacedMax (Fintype.card V) : ℕ∞) := by
  classical
  have hiff : ∀ k : ℕ, HasTotalDiffLabeling (⊤ : SimpleGraph V) k ↔
      minWellSpacedMax (Fintype.card V) ≤ k := by
    intro k
    rw [hasTotalDiffLabeling_iff_vertex, minWellSpacedMax_le_iff]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨hwsr, hcard, hle⟩ :=
        isWellSpacedFinset_image_of_isClique hf (s := Finset.univ)
          (fun _ _ _ _ h ↦ (top_adj _ _).mpr h)
      exact ⟨Finset.univ.image f, hwsr, by simpa using hcard, hle⟩
    · rintro ⟨R, hwsr, hcard, hle⟩
      let e : V ≃ R := (Fintype.equivFin V).trans (R.equivFinOfCardEq hcard).symm
      refine ⟨fun v ↦ (e v).1, isTotalDiffVertexLabeling_top_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · intro u v huv
        exact e.injective (Subtype.ext huv)
      · have hrange : Set.range (fun v : V ↦ (e v).1) = (R : Set ℕ) := by
          ext x
          simp only [Set.mem_range, Finset.mem_coe]
          exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ (e v).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        rw [hrange, coe_isWellSpacedRow_iff]
        exact hwsr
      · intro v
        exact hle _ (e v).2
  apply le_antisymm
  · exact totalDiffChromaticNumber_le_coe_iff.mpr ((hiff _).mpr le_rfl)
  · rw [totalDiffChromaticNumber_def]
    refine le_sInf ?_
    rintro _ ⟨k, rfl, hk⟩
    exact Nat.cast_le.mpr ((hiff k).mp hk)

/-- The total difference chromatic number of `completeGraph (Fin n)` ($K_n$) equals
`minWellSpacedMax n` ($E(n)$). -/
theorem totalDiffChromaticNumber_completeGraph_fin (n : ℕ) :
    totalDiffChromaticNumber (completeGraph (Fin n)) = (minWellSpacedMax n : ℕ∞) := by
  simpa using totalDiffChromaticNumber_top (V := Fin n)

/-- $\chi_{td}(K_1) = 1$. -/
@[simp]
theorem totalDiffChromaticNumber_completeGraph_fin_one :
    totalDiffChromaticNumber (completeGraph (Fin 1)) = 1 := by
  rw [totalDiffChromaticNumber_completeGraph_fin, minWellSpacedMax_one]
  rfl

/-- $\chi_{td}(K_2) = 3$. -/
@[simp]
theorem totalDiffChromaticNumber_completeGraph_fin_two :
    totalDiffChromaticNumber (completeGraph (Fin 2)) = 3 := by
  rw [totalDiffChromaticNumber_completeGraph_fin, minWellSpacedMax_two]
  rfl

/-- $\chi_{td}(K_3) = 4$. -/
@[simp]
theorem totalDiffChromaticNumber_completeGraph_fin_three :
    totalDiffChromaticNumber (completeGraph (Fin 3)) = 4 := by
  rw [totalDiffChromaticNumber_completeGraph_fin, minWellSpacedMax_three]
  rfl

/-- Under the literal edge-sum cap `f u + f v ≤ k`, `completeGraph (Fin 3)` ($K_3$) has
edge-weighting number `5`. -/
theorem edgeWeightingNumber_completeGraph_three :
    edgeWeightingNumber (completeGraph (Fin 3)) = 5 := by
  apply le_antisymm
  · rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl]
    simp only [edgeWeightingNumber_le_coe_iff, isEdgeColoringVertexWeighting_iff]
    refine ⟨![1, 2, 3], fun v ↦ by fin_cases v <;> decide, ?_, ?_⟩
    · intro u v hadj; fin_cases u <;> fin_cases v <;> revert hadj <;> decide
    · intro u v w h₁ h₂ huw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> revert h₁ h₂ huw <;> decide
  · have hnot : ¬ edgeWeightingNumber (completeGraph (Fin 3)) ≤ (4 : ℕ) := by
      simp only [edgeWeightingNumber_le_coe_iff, isEdgeColoringVertexWeighting_iff]
      rintro ⟨f, hIcc, hsum, hdistinct⟩
      have h01 : (completeGraph (Fin 3)).Adj 0 1 := by decide
      have h02 : (completeGraph (Fin 3)).Adj 0 2 := by decide
      have h12 : (completeGraph (Fin 3)).Adj 1 2 := by decide
      have hf0 := Set.mem_Icc.mp (hIcc 0); have hf1 := Set.mem_Icc.mp (hIcc 1)
      have hf2 := Set.mem_Icc.mp (hIcc 2)
      have hs01 := hsum h01; have hs02 := hsum h02; have hs12 := hsum h12
      have hne02 : f 0 + f 1 ≠ f 1 + f 2 := hdistinct h01 h12 (by decide)
      have hne01 : f 0 + f 2 ≠ f 2 + f 1 := hdistinct h02 h12.symm (by decide)
      have hne12 : f 1 + f 0 ≠ f 0 + f 2 := hdistinct h01.symm h02 (by decide)
      omega
    rcases lt_or_ge (edgeWeightingNumber (completeGraph (Fin 3))) 5 with hlt | hge
    · exact False.elim (hnot (Order.le_of_lt_add_one hlt))
    · exact hge

/-- On `completeGraph (Fin 3)` ($K_3$), the total difference chromatic number (`4`) is strictly
smaller than the edge-weighting number (`5`), refuting $\chi_{td}(G) \ge \mu'(G)$ under the
literal edge-sum cap `f u + f v ≤ k`. -/
theorem totalDiffChromaticNumber_lt_edgeWeightingNumber_completeGraph_three :
    totalDiffChromaticNumber (completeGraph (Fin 3)) <
      edgeWeightingNumber (completeGraph (Fin 3)) := by
  rw [totalDiffChromaticNumber_completeGraph_fin_three, edgeWeightingNumber_completeGraph_three]
  decide

/-- $\chi_{td}(K_4) = 8$. -/
@[simp]
theorem totalDiffChromaticNumber_completeGraph_fin_four :
    totalDiffChromaticNumber (completeGraph (Fin 4)) = 8 := by
  rw [totalDiffChromaticNumber_completeGraph_fin, minWellSpacedMax_four]
  rfl

/-- $\chi_{td}(K_5) = 10$. -/
@[simp]
theorem totalDiffChromaticNumber_completeGraph_fin_five :
    totalDiffChromaticNumber (completeGraph (Fin 5)) = 10 := by
  rw [totalDiffChromaticNumber_completeGraph_fin, minWellSpacedMax_five]
  rfl

/-- $\chi_{td}(K_6) = 12$. -/
@[simp]
theorem totalDiffChromaticNumber_completeGraph_fin_six :
    totalDiffChromaticNumber (completeGraph (Fin 6)) = 12 := by
  rw [totalDiffChromaticNumber_completeGraph_fin, minWellSpacedMax_six]
  rfl

/-- $\chi_{td}(K_7) = 13$. -/
@[simp]
theorem totalDiffChromaticNumber_completeGraph_fin_seven :
    totalDiffChromaticNumber (completeGraph (Fin 7)) = 13 := by
  rw [totalDiffChromaticNumber_completeGraph_fin, minWellSpacedMax_seven]
  rfl

end CompleteGraphAndCliques

/-! ### 2. General Greedy Upper Bound -/

section GeneralGreedyBound

variable {V : Type*}

/-- Every finite simple graph `G` with `Fintype.card V ≤ n` satisfies
`totalDiffChromaticNumber G ≤ (3 ^ Nat.clog 2 n : ℕ∞)`. -/
theorem totalDiffChromaticNumber_le_three_pow_clog [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hcard : Fintype.card V ≤ n) :
    totalDiffChromaticNumber G ≤ (3 ^ Nat.clog 2 n : ℕ∞) := by
  calc totalDiffChromaticNumber G
      ≤ totalDiffChromaticNumber (⊤ : SimpleGraph V) := totalDiffChromaticNumber_mono le_top
    _ = (minWellSpacedMax (Fintype.card V) : ℕ∞) := totalDiffChromaticNumber_top
    _ ≤ (minWellSpacedMax n : ℕ∞) :=
        Nat.cast_le.mpr (strictMono_minWellSpacedMax.monotone hcard)
    _ ≤ ((3 ^ Nat.clog 2 n : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (minWellSpacedMax_le_three_pow_clog n)
    _ = (3 ^ Nat.clog 2 n : ℕ∞) := by push_cast; rfl

/-- For every natural number `n`, `⌈Real.logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n`. -/
theorem ceil_logb_two_eq_clog (n : ℕ) : ⌈Real.logb 2 (n : ℝ)⌉₊ = Nat.clog 2 n := by
  simpa using Real.natCeil_logb_natCast 2 n

/-- Every finite simple graph `G` with `Fintype.card V ≤ n` satisfies
`totalDiffChromaticNumber G ≤ (3 ^ ⌈Real.logb 2 (n : ℝ)⌉₊ : ℕ∞)`. -/
theorem totalDiffChromaticNumber_le_three_pow_ceil_logb [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hcard : Fintype.card V ≤ n) :
    totalDiffChromaticNumber G ≤ (3 ^ ⌈Real.logb 2 (n : ℝ)⌉₊ : ℕ∞) := by
  rw [ceil_logb_two_eq_clog]
  exact totalDiffChromaticNumber_le_three_pow_clog hcard

/-- For every `1 ≤ n`, `3 ^ ⌈log₂ n⌉₊ < 3 * n ^ (log₂ 3)`. -/
theorem three_pow_ceil_logb_lt_three_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ ⌈Real.logb 2 (n : ℝ)⌉₊ < 3 * (n : ℝ) ^ Real.logb 2 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hceil_lt : (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) < 1 + Real.logb 2 (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one hlog_nonneg
    linarith
  have hpow_lt : (3 : ℝ) ^ ⌈Real.logb 2 (n : ℝ)⌉₊ < (3 : ℝ) ^ (1 + Real.logb 2 (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hceil_lt
  have hbase : (3 : ℝ) ^ Real.logb 2 (n : ℝ) = (n : ℝ) ^ Real.logb 2 3 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      Real.rpow_def_of_pos hn_pos, Real.logb, Real.logb]
    congr 1
    ring
  calc (3 : ℝ) ^ ⌈Real.logb 2 (n : ℝ)⌉₊
      < (3 : ℝ) ^ (1 + Real.logb 2 (n : ℝ)) := hpow_lt
    _ = 3 * (3 : ℝ) ^ Real.logb 2 (n : ℝ) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    _ = 3 * (n : ℝ) ^ Real.logb 2 3 := by rw [hbase]

end GeneralGreedyBound

/-! ### 3. Graph-Level Star-Elimination -/

section StarElimination

variable {V : Type*}

/-- Around any vertex `v` in a graph with a proper `n`-total difference vertex labeling `f`, any
finset `N` of neighbors of `v` whose labels lie in `A` maps injectively to a `(f v)`-acceptable
subset `N.image f ⊆ A`. -/
theorem isStarAcceptable_image_of_isTotalDiffVertexLabeling {G : SimpleGraph V} {n : ℕ}
    {f : V → ℕ} (hf : IsTotalDiffVertexLabeling G n f) {v : V} {N : Finset V}
    (hN : ∀ w ∈ N, G.Adj v w) {A : Finset ℕ} (hNA : ∀ w ∈ N, f w ∈ A) :
    IsStarAcceptable (f v) A (N.image f) ∧ (N.image f).card = N.card := by
  classical
  obtain ⟨-, hne, hnd, hns, hnst⟩ := isTotalDiffVertexLabeling_iff.mp hf
  have hinj : Set.InjOn f (N : Set V) := by
    intro u hu w hw hfuw
    by_contra huw
    exact hns (hasLabelSandwich_iff.mpr ⟨u, v, w, (hN u hu).symm, hN w hw, huw, hfuw⟩)
  refine ⟨isStarAcceptable_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact hNA w hw
  · intro hmem
    obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hmem
    exact hne (hN w hw) hfw.symm
  · intro hmem
    obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hmem
    exact hnd (hasLabelDouble_iff.mpr ⟨w, v, (hN w hw).symm, hfw⟩)
  · rintro ⟨r, hr⟩ hmem
    obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp hmem
    exact hnd (hasLabelDouble_iff.mpr ⟨v, w, hN w hw, by omega⟩)
  · intro a ha b hb hap
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    have huw : u ≠ w := by
      rintro rfl
      exact hne (hN u hu) (by omega)
    exact hnst (hasLabelStaircase_iff.mpr ⟨u, v, w, (hN u hu).symm, hN w hw, huw, hap⟩)

/-- If vertex `v` has at least `k` neighbors whose labels under a proper `n`-total difference
vertex labeling `f` all lie in `A`, then `f v` cannot be `k`-star-vulnerable in `A`. -/
theorem not_isStarVulnerable_of_neighbors {G : SimpleGraph V} {k n : ℕ} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G n f) {v : V} {N : Finset V} (hcard : k ≤ N.card)
    (hN : ∀ w ∈ N, G.Adj v w) {A : Finset ℕ} (hNA : ∀ w ∈ N, f w ∈ A) :
    ¬ IsStarVulnerable k A (f v) := by
  intro hvul
  obtain ⟨hacc, hcard_img⟩ := isStarAcceptable_image_of_isTotalDiffVertexLabeling hf hN hNA
  have hlt := (isStarVulnerable_iff.mp hvul) (N.image f) hacc
  omega

private lemma mem_getLast_of_isChain_ball {G : SimpleGraph V} {k n : ℕ} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G n f) :
    ∀ (l : List (Finset ℕ)) (hl : l ≠ []),
      l.IsChain (fun A B ↦ B ⊆ A ∧ ∀ j ∈ A \ B, IsStarVulnerable k A j) →
      ∀ {v₀ : V},
        (∀ u : V, G.edist v₀ u < (l.length : ℕ∞) → f u ∈ l.head hl) →
        (∀ u : V, G.edist v₀ u < ((l.length - 1 : ℕ) : ℕ∞) →
          ∃ N : Finset V, k ≤ N.card ∧ ∀ w ∈ N, G.Adj u w) →
        f v₀ ∈ l.getLast hl := by
  intro l
  induction l with
  | nil => intro hl; exact (hl rfl).elim
  | cons A tl ih =>
    intro hl hchain v₀ hmem hball
    cases tl with
    | nil => exact hmem v₀ (by simp)
    | cons B rest =>
      rw [List.isChain_cons_cons] at hchain
      refine ih (List.cons_ne_nil B rest) hchain.2 (v₀ := v₀) ?_ ?_
      · intro u hu
        have hlt_cons : G.edist v₀ u < (((B :: rest).length : ℕ) : ℕ∞) := by simpa using hu
        have huA : f u ∈ A := by
          apply hmem u
          refine lt_of_lt_of_le hlt_cons ?_
          simp only [List.length_cons]
          exact Nat.cast_le.mpr (Nat.le_succ _)
        obtain ⟨N, hNcard, hNadj⟩ := hball u (by simpa using hlt_cons)
        have hNA : ∀ w ∈ N, f w ∈ A := by
          intro w hw
          apply hmem w
          have hadj_edist : G.edist u w ≤ 1 := (Walk.cons (hNadj w hw) .nil).edist_le
          have htri : G.edist v₀ w ≤ G.edist v₀ u + 1 :=
            G.edist_triangle.trans (add_le_add_right hadj_edist _)
          have hne_top : G.edist v₀ u ≠ ⊤ := ne_top_of_lt hlt_cons
          lift G.edist v₀ u to ℕ using hne_top with d hd
          have hd_lt : d < (B :: rest).length := Nat.cast_lt.mp hlt_cons
          refine lt_of_le_of_lt htri ?_
          simp only [List.length_cons]
          exact_mod_cast (show d + 1 < (B :: rest).length + 1 by omega)
        by_contra huB
        have hvul : IsStarVulnerable k A (f u) :=
          hchain.1.2 (f u) (Finset.mem_sdiff.mpr ⟨huA, huB⟩)
        exact not_isStarVulnerable_of_neighbors hf hNcard hNadj hNA hvul
      · intro u hu
        apply hball u
        refine lt_of_lt_of_le hu ?_
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact Nat.cast_le.mpr (Nat.le_succ _)

/-- **Localized ball star-elimination membership**: if `S` is a star-elimination sequence for
`(k, n)`, `f` is a proper `n`-total difference vertex labeling of `G`, and every vertex `u` at
extended distance `< S.length - 1` from `v₀` has at least `k` neighbors in `G`, then `f v₀` lies
in the terminal set `S.getLast hseq.ne_nil`. -/
theorem mem_getLast_of_isStarEliminationSeq_ball {G : SimpleGraph V} {k n : ℕ}
    {S : List (Finset ℕ)} (hseq : IsStarEliminationSeq k n S) {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G n f) {v₀ : V}
    (hball : ∀ u : V, G.edist v₀ u < (S.length - 1 : ℕ) →
      ∃ N : Finset V, k ≤ N.card ∧ ∀ w ∈ N, G.Adj u w) :
    f v₀ ∈ S.getLast hseq.ne_nil := by
  obtain ⟨hne, hhead, hchain⟩ := isStarEliminationSeq_iff.mp hseq
  have hf_Icc := (isTotalDiffVertexLabeling_iff.mp hf).1
  exact mem_getLast_of_isChain_ball hf S hne hchain
    (fun u _ ↦ hhead.symm ▸ Finset.mem_Icc.mpr (Set.mem_Icc.mp (hf_Icc u))) hball

/-- **Localized ball star-elimination obstruction**: if `S` is a star-elimination sequence for
`(k, n)` whose terminal set has cardinality at most `k`, and every vertex `u` at extended distance
`≤ S.length - 1` from a vertex `v₀` has at least `k` neighbors in `G`, then `G` admits no proper
`n`-total difference labeling. -/
theorem not_hasTotalDiffLabeling_of_isStarEliminationSeq_ball {G : SimpleGraph V} {k n : ℕ}
    {S : List (Finset ℕ)} (hseq : IsStarEliminationSeq k n S)
    (hlast : (S.getLast hseq.ne_nil).card ≤ k) {v₀ : V}
    (hball : ∀ u : V, G.edist v₀ u ≤ (S.length - 1 : ℕ) →
      ∃ N : Finset V, k ≤ N.card ∧ ∀ w ∈ N, G.Adj u w) :
    ¬ HasTotalDiffLabeling G n := by
  classical
  rw [hasTotalDiffLabeling_iff_vertex]
  rintro ⟨f, hf⟩
  have hv₀ : f v₀ ∈ S.getLast hseq.ne_nil :=
    mem_getLast_of_isStarEliminationSeq_ball hseq hf fun u hu ↦ hball u hu.le
  obtain ⟨N, hNcard, hNadj⟩ := hball v₀ (by simp)
  have hNw : ∀ w ∈ N, f w ∈ S.getLast hseq.ne_nil := by
    intro w hw
    refine mem_getLast_of_isStarEliminationSeq_ball hseq hf fun u hu ↦ ?_
    apply hball u
    have hvw : G.edist v₀ w ≤ 1 := (Walk.cons (hNadj w hw) .nil).edist_le
    have htri : G.edist v₀ u ≤ 1 + G.edist w u :=
      G.edist_triangle.trans (add_le_add_left hvw _)
    have hne_top : G.edist w u ≠ ⊤ := ne_top_of_lt hu
    lift G.edist w u to ℕ using hne_top with d hd
    have hd_lt : d < S.length - 1 := Nat.cast_lt.mp hu
    exact htri.trans (by exact_mod_cast (show 1 + d ≤ S.length - 1 by omega))
  obtain ⟨hacc, hcard_img⟩ :=
    isStarAcceptable_image_of_isTotalDiffVertexLabeling hf hNadj hNw
  have hacc' := isStarAcceptable_iff.mp hacc
  have hsub : insert (f v₀) (N.image f) ⊆ S.getLast hseq.ne_nil :=
    Finset.insert_subset_iff.mpr ⟨hv₀, hacc'.1⟩
  have hcard_ins : (insert (f v₀) (N.image f)).card = N.card + 1 := by
    rw [Finset.card_insert_of_notMem hacc'.2.1, hcard_img]
  have hle : N.card + 1 ≤ (S.getLast hseq.ne_nil).card := by
    rw [← hcard_ins]
    exact Finset.card_le_card hsub
  omega

/-- **Global star-elimination obstruction**: if `V` is nonempty, every vertex of `G` has at least
`k` neighbors, and there is a star-elimination sequence for `(k, n)` ending with cardinality at
most `k`, then `G` admits no proper `n`-total difference labeling. -/
theorem not_hasTotalDiffLabeling_of_isStarEliminationSeq [Nonempty V] {G : SimpleGraph V}
    {k n : ℕ} {S : List (Finset ℕ)} (hseq : IsStarEliminationSeq k n S)
    (hlast : (S.getLast hseq.ne_nil).card ≤ k)
    (hdeg : ∀ u : V, ∃ N : Finset V, k ≤ N.card ∧ ∀ w ∈ N, G.Adj u w) :
    ¬ HasTotalDiffLabeling G n := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact not_hasTotalDiffLabeling_of_isStarEliminationSeq_ball hseq hlast (v₀ := v₀)
    fun u _ ↦ hdeg u

/-- **Regular-graph star-elimination obstruction**: if `G` is a nonempty locally finite
`k`-regular simple graph and there is a star-elimination sequence for `(k, n)` ending with
cardinality at most `k`, then `G` admits no proper `n`-total difference labeling. -/
theorem not_hasTotalDiffLabeling_of_isStarEliminationSeq_regular [Nonempty V] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {k n : ℕ} {S : List (Finset ℕ)}
    (hseq : IsStarEliminationSeq k n S) (hlast : (S.getLast hseq.ne_nil).card ≤ k)
    (hreg : G.IsRegularOfDegree k) :
    ¬ HasTotalDiffLabeling G n :=
  not_hasTotalDiffLabeling_of_isStarEliminationSeq hseq hlast fun u ↦
    ⟨G.neighborFinset u, by rw [card_neighborFinset_eq_degree, hreg u],
      fun w hw ↦ (mem_neighborFinset G u w).mp hw⟩

/-! #### Ready-to-call degree lower bounds (`k = 3, 4, 6`) and `(4, 8)`, `(5, 9)` restrictions -/

/-- If every vertex within extended distance `3` of some vertex `v₀` in `G` has at least `3`
neighbors, then `(7 : ℕ∞) ≤ totalDiffChromaticNumber G`. -/
theorem seven_le_totalDiffChromaticNumber_of_neighbors_three_ball {G : SimpleGraph V} {v₀ : V}
    (hball : ∀ u : V, G.edist v₀ u ≤ 3 → ∃ N : Finset V, 3 ≤ N.card ∧ ∀ w ∈ N, G.Adj u w) :
    (7 : ℕ∞) ≤ totalDiffChromaticNumber G := by
  have hseq := isStarEliminationSeq_three_six_step
  have hlast :
      ([Finset.Icc 1 6, (Finset.Icc 1 6).erase 3, ((Finset.Icc 1 6).erase 3).erase 2,
          (((Finset.Icc 1 6).erase 3).erase 2).erase 5].getLast (List.cons_ne_nil _ _)).card ≤ 3 :=
    by decide
  have hgt : ((6 : ℕ) : ℕ∞) < totalDiffChromaticNumber G :=
    coe_lt_totalDiffChromaticNumber_iff.mpr
      (not_hasTotalDiffLabeling_of_isStarEliminationSeq_ball hseq hlast (v₀ := v₀)
        fun u hu ↦ hball u (by simpa using hu))
  exact Order.add_one_le_of_lt hgt

/-- Any nonempty simple graph in which every vertex has at least `3` neighbors satisfies
`(7 : ℕ∞) ≤ totalDiffChromaticNumber G`. -/
theorem seven_le_totalDiffChromaticNumber_of_neighbors_three [Nonempty V] {G : SimpleGraph V}
    (hdeg : ∀ u : V, ∃ N : Finset V, 3 ≤ N.card ∧ ∀ w ∈ N, G.Adj u w) :
    (7 : ℕ∞) ≤ totalDiffChromaticNumber G := by
  obtain ⟨S, hseq, hne, hlast⟩ := exists_starEliminationSeq_three_six
  have hgt : ((6 : ℕ) : ℕ∞) < totalDiffChromaticNumber G :=
    coe_lt_totalDiffChromaticNumber_iff.mpr
      (not_hasTotalDiffLabeling_of_isStarEliminationSeq hseq hlast hdeg)
  exact Order.add_one_le_of_lt hgt

/-- Any nonempty locally finite `3`-regular simple graph satisfies
`(7 : ℕ∞) ≤ totalDiffChromaticNumber G`. -/
theorem seven_le_totalDiffChromaticNumber_of_isRegularOfDegree_three [Nonempty V]
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] (hreg : G.IsRegularOfDegree 3) :
    (7 : ℕ∞) ≤ totalDiffChromaticNumber G :=
  seven_le_totalDiffChromaticNumber_of_neighbors_three fun u ↦
    ⟨G.neighborFinset u, by rw [card_neighborFinset_eq_degree, hreg u],
      fun w hw ↦ (mem_neighborFinset G u w).mp hw⟩

/-- Any nonempty simple graph in which every vertex has at least `4` neighbors satisfies
`(8 : ℕ∞) ≤ totalDiffChromaticNumber G`. -/
theorem eight_le_totalDiffChromaticNumber_of_neighbors_four [Nonempty V] {G : SimpleGraph V}
    (hdeg : ∀ u : V, ∃ N : Finset V, 4 ≤ N.card ∧ ∀ w ∈ N, G.Adj u w) :
    (8 : ℕ∞) ≤ totalDiffChromaticNumber G := by
  obtain ⟨S, hseq, hne, hlast⟩ := exists_starEliminationSeq_four_seven
  have hgt : ((7 : ℕ) : ℕ∞) < totalDiffChromaticNumber G :=
    coe_lt_totalDiffChromaticNumber_iff.mpr
      (not_hasTotalDiffLabeling_of_isStarEliminationSeq hseq hlast hdeg)
  exact Order.add_one_le_of_lt hgt

/-- Any nonempty locally finite `4`-regular simple graph satisfies
`(8 : ℕ∞) ≤ totalDiffChromaticNumber G`. -/
theorem eight_le_totalDiffChromaticNumber_of_isRegularOfDegree_four [Nonempty V]
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] (hreg : G.IsRegularOfDegree 4) :
    (8 : ℕ∞) ≤ totalDiffChromaticNumber G :=
  eight_le_totalDiffChromaticNumber_of_neighbors_four fun u ↦
    ⟨G.neighborFinset u, by rw [card_neighborFinset_eq_degree, hreg u],
      fun w hw ↦ (mem_neighborFinset G u w).mp hw⟩

/-- Any nonempty simple graph in which every vertex has at least `6` neighbors satisfies
`(12 : ℕ∞) ≤ totalDiffChromaticNumber G`. -/
theorem twelve_le_totalDiffChromaticNumber_of_neighbors_six [Nonempty V] {G : SimpleGraph V}
    (hdeg : ∀ u : V, ∃ N : Finset V, 6 ≤ N.card ∧ ∀ w ∈ N, G.Adj u w) :
    (12 : ℕ∞) ≤ totalDiffChromaticNumber G := by
  obtain ⟨S, hseq, hne, hlast⟩ := exists_starEliminationSeq_six_eleven
  have hgt : ((11 : ℕ) : ℕ∞) < totalDiffChromaticNumber G :=
    coe_lt_totalDiffChromaticNumber_iff.mpr
      (not_hasTotalDiffLabeling_of_isStarEliminationSeq hseq hlast hdeg)
  exact Order.add_one_le_of_lt hgt

/-- Any nonempty locally finite `6`-regular simple graph satisfies
`(12 : ℕ∞) ≤ totalDiffChromaticNumber G`. -/
theorem twelve_le_totalDiffChromaticNumber_of_isRegularOfDegree_six [Nonempty V]
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] (hreg : G.IsRegularOfDegree 6) :
    (12 : ℕ∞) ≤ totalDiffChromaticNumber G :=
  twelve_le_totalDiffChromaticNumber_of_neighbors_six fun u ↦
    ⟨G.neighborFinset u, by rw [card_neighborFinset_eq_degree, hreg u],
      fun w hw ↦ (mem_neighborFinset G u w).mp hw⟩

/-- In any simple graph where every vertex has at least `4` neighbors, every proper `8`-total
difference vertex labeling `f` takes values exclusively in `{1, 2, 3, 5, 6, 7, 8}` (eliminating
label `4`). -/
theorem mem_labelSet_of_neighbors_four_eight {G : SimpleGraph V} {f : V → ℕ}
    (hdeg : ∀ u : V, ∃ N : Finset V, 4 ≤ N.card ∧ ∀ w ∈ N, G.Adj u w)
    (hf : IsTotalDiffVertexLabeling G 8 f) :
    ∀ v : V, f v ∈ ({1, 2, 3, 5, 6, 7, 8} : Finset ℕ) := by
  intro v
  have hmem := mem_getLast_of_isStarEliminationSeq_ball isStarEliminationSeq_four_eight_partial hf
    (v₀ := v) (fun u _ ↦ hdeg u)
  have hlast :
      [Finset.Icc 1 8, (Finset.Icc 1 8).erase 4].getLast (List.cons_ne_nil _ _) =
        {1, 2, 3, 5, 6, 7, 8} := by decide
  rwa [hlast] at hmem

/-- In any locally finite `4`-regular simple graph, every proper `8`-total difference vertex
labeling `f` takes values exclusively in `{1, 2, 3, 5, 6, 7, 8}`. -/
theorem mem_labelSet_of_isRegularOfDegree_four_eight {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (hreg : G.IsRegularOfDegree 4) {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G 8 f) :
    ∀ v : V, f v ∈ ({1, 2, 3, 5, 6, 7, 8} : Finset ℕ) :=
  mem_labelSet_of_neighbors_four_eight
    (fun u ↦ ⟨G.neighborFinset u, by rw [card_neighborFinset_eq_degree, hreg u],
      fun w hw ↦ (mem_neighborFinset G u w).mp hw⟩) hf

/-- In any simple graph where every vertex has at least `5` neighbors, every proper `9`-total
difference vertex labeling `f` takes values exclusively in `{1, 2, 3, 6, 7, 8, 9}` (eliminating
labels `4` and `5`). -/
theorem mem_labelSet_of_neighbors_five_nine {G : SimpleGraph V} {f : V → ℕ}
    (hdeg : ∀ u : V, ∃ N : Finset V, 5 ≤ N.card ∧ ∀ w ∈ N, G.Adj u w)
    (hf : IsTotalDiffVertexLabeling G 9 f) :
    ∀ v : V, f v ∈ ({1, 2, 3, 6, 7, 8, 9} : Finset ℕ) := by
  intro v
  have hmem := mem_getLast_of_isStarEliminationSeq_ball isStarEliminationSeq_five_nine_step hf
    (v₀ := v) (fun u _ ↦ hdeg u)
  have hlast :
      [Finset.Icc 1 9, (Finset.Icc 1 9).erase 5, ((Finset.Icc 1 9).erase 5).erase 4].getLast
        (List.cons_ne_nil _ _) = {1, 2, 3, 6, 7, 8, 9} := by decide
  rwa [hlast] at hmem

/-- In any locally finite `5`-regular simple graph, every proper `9`-total difference vertex
labeling `f` takes values exclusively in `{1, 2, 3, 6, 7, 8, 9}`. -/
theorem mem_labelSet_of_isRegularOfDegree_five_nine {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (hreg : G.IsRegularOfDegree 5) {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G 9 f) :
    ∀ v : V, f v ∈ ({1, 2, 3, 6, 7, 8, 9} : Finset ℕ) :=
  mem_labelSet_of_neighbors_five_nine
    (fun u ↦ ⟨G.neighborFinset u, by rw [card_neighborFinset_eq_degree, hreg u],
      fun w hw ↦ (mem_neighborFinset G u w).mp hw⟩) hf

end StarElimination

end Papers.arxiv_2107_11706
