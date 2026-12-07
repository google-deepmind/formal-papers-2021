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

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2107_11706.Basic

/-!
# Total Difference Chromatic Numbers of Paths, Cycles, Stars, and Chromatic Bound

This module evaluates the total difference chromatic number $\chi_{td}(G)$ on the classical
graph families reviewed in Section 1 of `arXiv:2107.11706v3` under standard Lean axioms:
path graphs $P_n$ (`pathGraph n`) together with $\mu''(P_4) = 5 > 4 = \chi_{td}(P_4)$ under the
literal edge-sum bound $f(u) + f(v) \le k$; cycle graphs $C_n$ (`cycleGraph n`, $n > 2$); star
graphs $K_{1, m}$ (`optionStarGraph m` and `completeBipartiteGraph Unit (Fin m)`); and the strict
inequality $\chi(G) < \chi_{td}(G)$ for every connected graph on at least two vertices with finite
chromatic number $\chi(G) < \top$ (together with the `(⊤ : SimpleGraph ℕ)` boundary witness where
$\chi = \chi_{td} = \top$).

## Main declarations

- **Paths and edge-weighting comparison**: `totalDiffChromaticNumber_pathGraph_one`,
  `totalDiffChromaticNumber_pathGraph_two`, `totalDiffChromaticNumber_pathGraph_three`,
  `totalDiffChromaticNumber_pathGraph`, `properEdgeWeightingNumber_pathGraph_four`,
  `totalDiffChromaticNumber_lt_properEdgeWeightingNumber_pathGraph_four`.
- **Cycles and stars**: `totalDiffChromaticNumber_cycleGraph`,
  `totalDiffChromaticNumber_optionStarGraph`,
  `totalDiffChromaticNumber_completeBipartiteGraph_unit_fin`,
  `totalDiffChromaticNumber_optionStarGraph_le_of_neighbors`.
- **Complete-graph and chromatic-number strict bounds**:
  `coe_card_lt_totalDiffChromaticNumber_top`,
  `chromaticNumber_lt_totalDiffChromaticNumber_of_exists_adj`,
  `chromaticNumber_lt_totalDiffChromaticNumber`,
  `chromaticNumber_lt_totalDiffChromaticNumber_finite`,
  `not_chromaticNumber_lt_totalDiffChromaticNumber_top_nat`.

## Source correspondence

Corresponds to Section 1 ("Earlier work", lines 91 and 152–162) of `arXiv:2107.11706v3`
(`main.tex`):
- Line 91 (edge-weighting comparison on $P_4$): `properEdgeWeightingNumber_pathGraph_four`,
  `totalDiffChromaticNumber_lt_properEdgeWeightingNumber_pathGraph_four`.
- Proposition 3 (`\label{RZ path result}`, line 152): `totalDiffChromaticNumber_pathGraph`,
  `totalDiffChromaticNumber_pathGraph_one`, `totalDiffChromaticNumber_pathGraph_two`,
  `totalDiffChromaticNumber_pathGraph_three`.
- Proposition 4 (`\label{RZ cycle result}`, line 155): `totalDiffChromaticNumber_cycleGraph`.
- Proposition 5 (`\label{RZ star result}`, line 158): `totalDiffChromaticNumber_optionStarGraph`,
  `totalDiffChromaticNumber_completeBipartiteGraph_unit_fin`,
  `totalDiffChromaticNumber_optionStarGraph_le_of_neighbors`.
- Line 161 (strict inequality $\chi(G) < \chi_{td}(G)$):
  `coe_card_lt_totalDiffChromaticNumber_top`,
  `chromaticNumber_lt_totalDiffChromaticNumber_of_exists_adj`,
  `chromaticNumber_lt_totalDiffChromaticNumber`,
  `chromaticNumber_lt_totalDiffChromaticNumber_finite`,
  `not_chromaticNumber_lt_totalDiffChromaticNumber_top_nat`.

## Formalization Notes

- Section 1, line 91 defines an edge-coloring $k$-vertex weighting as a map from the vertices and
  edges of $G$ into $\{1, \dots, k\}$ with $f(\{u, v\}) = f(u) + f(v)$ and remarks that
  $\chi_{td}(G) \ge \mu''(G) \ge \mu'(G)$. Under the literal codomain requirement
  $f(u) + f(v) \le k$, $\chi_{td}(G) \ge \mu''(G)$ does not hold in general: on $P_4$,
  $\chi_{td}(P_4) = 4 < 5 = \mu''(P_4)$
  (`totalDiffChromaticNumber_lt_properEdgeWeightingNumber_pathGraph_four`), because distinct
  positive integers with sum at most $4$ must contain $1$, which cannot occur on both disjoint
  edges of $P_4$ without adjacent equal labels or equal adjacent edge sums. (Under the vertex-only
  weight convention where only vertex labels lie in $\{1, \dots, k\}$ without bounding edge sums,
  `IsTotalDiffVertexLabeling.proper_edgeSum_ne` in `Papers.arxiv_2107_11706.Basic` confirms that
  every proper $k$-total difference vertex labeling satisfies proper adjacent-edge-sum
  distinctness.)
- Section 1, line 161 asserts $\chi(G) < \chi_{td}(G)$ for any connected graph $G$ with more than
  one vertex. While this holds for every finite or infinite connected graph with
  $\chi(G) < \top$ (`chromaticNumber_lt_totalDiffChromaticNumber`, proved unconditionally by merging
  labels `1` and `2`), on `(⊤ : SimpleGraph ℕ)` one has
  $\chi(K_\mathbb{N}) = \chi_{td}(K_\mathbb{N}) = \top$
  (`not_chromaticNumber_lt_totalDiffChromaticNumber_top_nat`).
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph
open scoped Finset

private lemma nat_dist_eq_nat_dist_iff {a b c : ℕ} :
    Nat.dist a b = Nat.dist b c ↔ a = c ∨ a + c = 2 * b := by
  change (a - b) + (b - a) = (b - c) + (c - b) ↔ _
  omega

/-! ### 1. Path Graphs and the $P_4$ Edge-Weighting Comparison -/

section Paths

private def pathModThreeLabel (m : ℕ) : ℕ :=
  match m % 3 with | 0 => 1 | 1 => 4 | _ => 3

private abbrev ValidPair (a b : ℕ) : Prop := a ≠ b ∧ a ≠ 2 * b ∧ b ≠ 2 * a
private abbrev ValidTriple (a b c : ℕ) : Prop := a ≠ c ∧ a + c ≠ 2 * b

private lemma pathModThreeLabel_step (a : ℕ) :
    pathModThreeLabel a ∈ Set.Icc 1 4 ∧
    ValidPair (pathModThreeLabel a) (pathModThreeLabel (a + 1)) ∧
    ValidTriple (pathModThreeLabel a) (pathModThreeLabel (a + 1))
      (pathModThreeLabel (a + 2)) := by
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h0 | h1 | h2
  · simp [pathModThreeLabel, ValidPair, ValidTriple, h0,
      show (a + 1) % 3 = 1 by omega, show (a + 2) % 3 = 2 by omega]
  · simp [pathModThreeLabel, ValidPair, ValidTriple, h1,
      show (a + 1) % 3 = 2 by omega, show (a + 2) % 3 = 0 by omega]
  · simp [pathModThreeLabel, ValidPair, ValidTriple, h2,
      show (a + 1) % 3 = 0 by omega, show (a + 2) % 3 = 1 by omega]

private lemma hasTotalDiffLabeling_pathGraph_four_all (n : ℕ) :
    HasTotalDiffLabeling (pathGraph n) 4 := by
  rw [hasTotalDiffLabeling_iff_vertex]
  refine ⟨fun i ↦ pathModThreeLabel i.val, ?_⟩
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  refine ⟨fun i ↦ (pathModThreeLabel_step i.val).1, ?_, ?_⟩
  · intro u v hadj
    rcases pathGraph_adj.mp hadj with huv | hvu
    · rw [← huv]; exact (pathModThreeLabel_step u.val).2.1
    · rw [← hvu]
      obtain ⟨h1, h2, h3⟩ := (pathModThreeLabel_step v.val).2.1
      exact ⟨h1.symm, h3, h2⟩
  · intro u v w h₁ h₂ huw hdist
    have huw_val : u.val ≠ w.val := fun h ↦ huw (Fin.ext h)
    rcases pathGraph_adj.mp h₁ with h₁ | h₁ <;> rcases pathGraph_adj.mp h₂ with h₂ | h₂
    · have hs := (pathModThreeLabel_step u.val).2.2
      rw [← h₁, show w.val = u.val + 2 by omega] at hdist
      exact (nat_dist_eq_nat_dist_iff.mp hdist).elim hs.1 hs.2
    · omega
    · omega
    · have hs := (pathModThreeLabel_step w.val).2.2
      rw [← h₂, show u.val = w.val + 2 by omega] at hdist
      exact (nat_dist_eq_nat_dist_iff.mp hdist).elim (fun h ↦ hs.1 h.symm)
        (fun h ↦ hs.2 (by omega))

private lemma not_hasTotalDiffLabeling_pathGraph_four_three :
    ¬ HasTotalDiffLabeling (pathGraph 4) 3 := by
  simp only [hasTotalDiffLabeling_iff_vertex, isTotalDiffVertexLabeling_iff, hasLabelDouble_iff,
    hasLabelSandwich_iff]
  rintro ⟨f, hIcc, hne, hnd, hns, -⟩
  have h01 : (pathGraph 4).Adj 0 1 := by decide
  have h12 : (pathGraph 4).Adj 1 2 := by decide
  have h23 : (pathGraph 4).Adj 2 3 := by decide
  have hf0 := Set.mem_Icc.mp (hIcc 0); have hf1 := Set.mem_Icc.mp (hIcc 1)
  have hf2 := Set.mem_Icc.mp (hIcc 2); have hf3 := Set.mem_Icc.mp (hIcc 3)
  have hne01 := hne h01; have hne12 := hne h12; have hne23 := hne h23
  have hd01 : f 0 ≠ 2 * f 1 ∧ f 1 ≠ 2 * f 0 :=
    ⟨fun h ↦ hnd ⟨0, 1, h01, h⟩, fun h ↦ hnd ⟨1, 0, h01.symm, h⟩⟩
  have hd12 : f 1 ≠ 2 * f 2 ∧ f 2 ≠ 2 * f 1 :=
    ⟨fun h ↦ hnd ⟨1, 2, h12, h⟩, fun h ↦ hnd ⟨2, 1, h12.symm, h⟩⟩
  have hd23 : f 2 ≠ 2 * f 3 ∧ f 3 ≠ 2 * f 2 :=
    ⟨fun h ↦ hnd ⟨2, 3, h23, h⟩, fun h ↦ hnd ⟨3, 2, h23.symm, h⟩⟩
  have hs012 : f 0 ≠ f 2 := fun h ↦ hns ⟨0, 1, 2, h01, h12, by decide, h⟩
  have hs123 : f 1 ≠ f 3 := fun h ↦ hns ⟨1, 2, 3, h12, h23, by decide, h⟩
  omega

/-- The single-vertex path graph `pathGraph 1` has total difference chromatic number `1`. -/
@[simp]
theorem totalDiffChromaticNumber_pathGraph_one :
    totalDiffChromaticNumber (pathGraph 1) = 1 := by
  rw [show pathGraph 1 = ⊥ from Subsingleton.elim _ _, totalDiffChromaticNumber_bot]

/-- The two-vertex path graph `pathGraph 2` has total difference chromatic number `3`. -/
theorem totalDiffChromaticNumber_pathGraph_two :
    totalDiffChromaticNumber (pathGraph 2) = 3 := by
  apply le_antisymm
  · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_le_coe_iff,
      hasTotalDiffLabeling_iff_vertex]
    refine ⟨![1, 3], ?_⟩
    rw [isTotalDiffVertexLabeling_iff_dist_ne]
    refine ⟨fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
    · intro u v hadj; fin_cases u <;> fin_cases v <;> revert hadj <;> decide
    · intro u v w h₁ h₂ huw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> revert h₁ h₂ huw <;> decide
  · calc (3 : ℕ∞) = (pathGraph 2).totalGraph.chromaticNumber :=
          chromaticNumber_totalGraph_pathGraph_two.symm
      _ ≤ totalDiffChromaticNumber (pathGraph 2) :=
          chromaticNumber_totalGraph_le_totalDiffChromaticNumber _

/-- The three-vertex path graph `pathGraph 3` has total difference chromatic number `3`. -/
theorem totalDiffChromaticNumber_pathGraph_three :
    totalDiffChromaticNumber (pathGraph 3) = 3 := by
  apply le_antisymm
  · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_le_coe_iff,
      hasTotalDiffLabeling_iff_vertex]
    refine ⟨![1, 3, 2], ?_⟩
    rw [isTotalDiffVertexLabeling_iff_dist_ne]
    refine ⟨fun i ↦ by fin_cases i <;> decide, ?_, ?_⟩
    · intro u v hadj; fin_cases u <;> fin_cases v <;> revert hadj <;> decide
    · intro u v w h₁ h₂ huw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> revert h₁ h₂ huw <;> decide
  · calc (3 : ℕ∞) = (pathGraph 3).totalGraph.chromaticNumber :=
          chromaticNumber_totalGraph_pathGraph_three.symm
      _ ≤ totalDiffChromaticNumber (pathGraph 3) :=
          chromaticNumber_totalGraph_le_totalDiffChromaticNumber _

/-- For every `n ≥ 4`, the path graph `pathGraph n` on `n` vertices has total difference chromatic
number `4`. -/
theorem totalDiffChromaticNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    totalDiffChromaticNumber (pathGraph n) = 4 := by
  apply le_antisymm
  · rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_le_coe_iff]
    exact hasTotalDiffLabeling_pathGraph_four_all n
  · let φ : pathGraph 4 →g pathGraph n :=
      { toFun := fun i ↦ ⟨i.val, by omega⟩
        map_rel' := fun h ↦ by rw [pathGraph_adj] at h ⊢; exact h }
    have hφ : Function.Injective φ := fun i j h ↦
      Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    have hgt : (3 : ℕ∞) < totalDiffChromaticNumber (pathGraph 4) := by
      rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, coe_lt_totalDiffChromaticNumber_iff]
      exact not_hasTotalDiffLabeling_pathGraph_four_three
    exact Order.add_one_le_of_lt
      (lt_of_lt_of_le hgt (totalDiffChromaticNumber_le_of_injective_hom φ hφ))

/-- The four-vertex path graph `pathGraph 4` has proper edge-weighting number `5`. -/
theorem properEdgeWeightingNumber_pathGraph_four :
    properEdgeWeightingNumber (pathGraph 4) = 5 := by
  apply le_antisymm
  · rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl]
    simp only [properEdgeWeightingNumber_le_coe_iff, isProperEdgeColoringVertexWeighting_iff,
      isEdgeColoringVertexWeighting_iff]
    refine ⟨![2, 1, 3, 2], ⟨fun v ↦ by fin_cases v <;> decide, ?_, ?_⟩, ?_⟩
    · intro u v hadj; fin_cases u <;> fin_cases v <;> revert hadj <;> decide
    · intro u v w h₁ h₂ huw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> revert h₁ h₂ huw <;> decide
    · intro u v hadj; fin_cases u <;> fin_cases v <;> revert hadj <;> decide
  · have hnot : ¬ properEdgeWeightingNumber (pathGraph 4) ≤ (4 : ℕ) := by
      simp only [properEdgeWeightingNumber_le_coe_iff, isProperEdgeColoringVertexWeighting_iff,
        isEdgeColoringVertexWeighting_iff]
      rintro ⟨f, ⟨hIcc, hsum, hdistinct⟩, hne⟩
      have h01 : (pathGraph 4).Adj 0 1 := by decide
      have h12 : (pathGraph 4).Adj 1 2 := by decide
      have h23 : (pathGraph 4).Adj 2 3 := by decide
      have hf0 := Set.mem_Icc.mp (hIcc 0); have hf1 := Set.mem_Icc.mp (hIcc 1)
      have hf2 := Set.mem_Icc.mp (hIcc 2); have hf3 := Set.mem_Icc.mp (hIcc 3)
      have hs01 := hsum h01; have hs12 := hsum h12; have hs23 := hsum h23
      have hn01 := hne h01; have hn12 := hne h12; have hn23 := hne h23
      have hd012 := hdistinct h01 h12 (by decide)
      have hd123 := hdistinct h12 h23 (by decide)
      omega
    rcases lt_or_ge (properEdgeWeightingNumber (pathGraph 4)) 5 with hlt | hge
    · exact False.elim (hnot (Order.le_of_lt_add_one hlt))
    · exact hge

/-- On `pathGraph 4`, the total difference chromatic number (`4`) is strictly smaller than the
proper edge-weighting number (`5`). -/
theorem totalDiffChromaticNumber_lt_properEdgeWeightingNumber_pathGraph_four :
    totalDiffChromaticNumber (pathGraph 4) < properEdgeWeightingNumber (pathGraph 4) := by
  rw [totalDiffChromaticNumber_pathGraph (by decide), properEdgeWeightingNumber_pathGraph_four]
  decide

end Paths

/-! ### 2. Cycle Graphs -/

section Cycles

private lemma cycleGraph_adj_iff_succ {n : ℕ} (hn : 2 < n) [NeZero n] (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  rw [cycleGraph_adj]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (sub_eq_iff_eq_add'.mp h))
      (fun h ↦ Or.inl (sub_eq_iff_eq_add'.mp h)),
    fun h ↦ h.elim (fun h ↦ h ▸ Or.inr (add_sub_cancel_left u 1))
      (fun h ↦ h ▸ Or.inl (add_sub_cancel_left v 1))⟩

private lemma fin_val_add_one {n : ℕ} (hn : 2 < n) [NeZero n] (i : Fin n) :
    (i + 1).val = if i.val + 1 = n then 0 else i.val + 1 := by
  rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma isTotalDiffVertexLabeling_cycleGraph_of_nat {n k : ℕ} (hn : 2 < n) {g : ℕ → ℕ}
    (hIcc : ∀ m < n, g m ∈ Set.Icc 1 k)
    (hadj : ∀ m, m + 1 < n → ValidPair (g m) (g (m + 1)))
    (hadj_wrap : ValidPair (g (n - 1)) (g 0))
    (htri : ∀ m, m + 2 < n → ValidTriple (g m) (g (m + 1)) (g (m + 2)))
    (htri_wrap1 : ValidTriple (g (n - 2)) (g (n - 1)) (g 0))
    (htri_wrap2 : ValidTriple (g (n - 1)) (g 0) (g 1)) :
    IsTotalDiffVertexLabeling (cycleGraph n) k (fun i ↦ g i.val) := by
  have : NeZero n := ⟨by omega⟩
  have hconsec_adj : ∀ i : Fin n, ValidPair (g i.val) (g (i + 1).val) := fun i ↦ by
    rw [fin_val_add_one hn i]
    split_ifs with h
    · simpa [show i.val = n - 1 by omega] using hadj_wrap
    · exact hadj i.val (by omega)
  have hconsec_tri : ∀ i : Fin n, ValidTriple (g i.val) (g (i + 1).val) (g (i + 1 + 1).val) := by
    intro i
    have hv1 := fin_val_add_one hn i
    have hv2 := fin_val_add_one hn (i + 1)
    by_cases h1 : i.val + 1 = n
    · have hv1' : (i + 1).val = 0 := by simp [hv1, h1]
      have hv2' : (i + 1 + 1).val = 1 := by simp [hv2, hv1', show 0 + 1 ≠ n by omega]
      simpa [hv1', hv2', show i.val = n - 1 by omega] using htri_wrap2
    · have hv1' : (i + 1).val = i.val + 1 := by simp [hv1, h1]
      by_cases h2 : i.val + 2 = n
      · have hv2' : (i + 1 + 1).val = 0 := by simp [hv2, hv1', show i.val + 1 + 1 = n by omega]
        rw [hv1', hv2', show i.val + 1 = n - 1 by omega, show i.val = n - 2 by omega]
        exact htri_wrap1
      · have hv2' : (i + 1 + 1).val = i.val + 2 := by
          simp [hv2, hv1', show i.val + 1 + 1 ≠ n by omega]
        simpa [hv1', hv2'] using htri i.val (by omega)
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  refine ⟨fun i ↦ hIcc i.val i.isLt, ?_, ?_⟩
  · intro u v h
    rcases (cycleGraph_adj_iff_succ hn u v).mp h with rfl | rfl
    · exact hconsec_adj u
    · obtain ⟨a, b, c⟩ := hconsec_adj v; exact ⟨a.symm, c, b⟩
  · intro u v w h₁ h₂ huw hdist
    rcases (cycleGraph_adj_iff_succ hn u v).mp h₁ with rfl | rfl <;>
      rcases (cycleGraph_adj_iff_succ hn _ w).mp h₂ with h₂' | h₂'
    · rw [h₂'] at hdist
      exact (nat_dist_eq_nat_dist_iff.mp hdist).elim (hconsec_tri u).1 (hconsec_tri u).2
    · exact huw (add_right_cancel h₂')
    · exact huw h₂'.symm
    · rw [h₂'] at hdist
      exact (nat_dist_eq_nat_dist_iff.mp hdist).elim (fun h ↦ (hconsec_tri w).1 h.symm)
        (fun h ↦ (hconsec_tri w).2 (by omega))

private def cycleModOneLabel (m : ℕ) : ℕ :=
  match m with
  | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 5
  | k + 4 => pathModThreeLabel k

private def cycleModTwoTail (m : ℕ) : ℕ :=
  match m % 3 with | 0 => 3 | 1 => 4 | _ => 1

private def cycleModTwoLabel (m : ℕ) : ℕ :=
  match m with
  | 0 => 3 | 1 => 2 | 2 => 5 | 3 => 4 | 4 => 1
  | k + 5 => cycleModTwoTail k

private lemma cycleModTwoTail_step (a : ℕ) :
    cycleModTwoTail a ∈ Set.Icc 1 5 ∧
    ValidPair (cycleModTwoTail a) (cycleModTwoTail (a + 1)) ∧
    ValidTriple (cycleModTwoTail a) (cycleModTwoTail (a + 1)) (cycleModTwoTail (a + 2)) := by
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h0 | h1 | h2
  · simp [cycleModTwoTail, ValidPair, ValidTriple, h0,
      show (a + 1) % 3 = 1 by omega, show (a + 2) % 3 = 2 by omega]
  · simp [cycleModTwoTail, ValidPair, ValidTriple, h1,
      show (a + 1) % 3 = 2 by omega, show (a + 2) % 3 = 0 by omega]
  · simp [cycleModTwoTail, ValidPair, ValidTriple, h2,
      show (a + 1) % 3 = 0 by omega, show (a + 2) % 3 = 1 by omega]

private lemma hasTotalDiffLabeling_cycleGraph_four_of_mod_zero {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 0) : HasTotalDiffLabeling (cycleGraph n) 4 := by
  rw [hasTotalDiffLabeling_iff_vertex]
  refine ⟨fun i ↦ pathModThreeLabel i.val, isTotalDiffVertexLabeling_cycleGraph_of_nat hn
    (fun m _ ↦ (pathModThreeLabel_step m).1)
    (fun m _ ↦ (pathModThreeLabel_step m).2.1) ?_
    (fun m _ ↦ (pathModThreeLabel_step m).2.2) ?_ ?_⟩
  · simp [pathModThreeLabel, ValidPair, show (n - 1) % 3 = 2 by omega]
  · simp [pathModThreeLabel, ValidTriple, show (n - 2) % 3 = 1 by omega,
      show (n - 1) % 3 = 2 by omega]
  · simp [pathModThreeLabel, ValidTriple, show (n - 1) % 3 = 2 by omega]

private lemma hasTotalDiffLabeling_cycleGraph_five_of_mod_one {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 1) : HasTotalDiffLabeling (cycleGraph n) 5 := by
  have hn4 : 4 ≤ n := by omega
  rw [hasTotalDiffLabeling_iff_vertex]
  refine ⟨fun i ↦ cycleModOneLabel i.val,
    isTotalDiffVertexLabeling_cycleGraph_of_nat hn ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rintro (_ | _ | _ | _ | k) _ <;> try decide
    exact Set.Icc_subset_Icc_right (by decide) (pathModThreeLabel_step k).1
  · rintro (_ | _ | _ | _ | k) _ <;> try decide
    exact (pathModThreeLabel_step k).2.1
  · rcases eq_or_lt_of_le hn4 with rfl | hgt
    · decide
    · obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 4 := ⟨n - 5, by omega⟩
      simp [hk, cycleModOneLabel, pathModThreeLabel, ValidPair, show k % 3 = 2 by omega]
  · rintro (_ | _ | _ | _ | k) _ <;> try decide
    exact (pathModThreeLabel_step k).2.2
  · rcases eq_or_lt_of_le hn4 with rfl | hgt
    · decide
    · obtain ⟨k, hk⟩ : ∃ k, n - 2 = k + 4 := ⟨n - 6, by omega⟩
      have hk1 : n - 1 = (k + 1) + 4 := by omega
      simp [hk, hk1, cycleModOneLabel, pathModThreeLabel, ValidTriple,
        show k % 3 = 1 by omega, show (k + 1) % 3 = 2 by omega]
  · rcases eq_or_lt_of_le hn4 with rfl | hgt
    · decide
    · obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 4 := ⟨n - 5, by omega⟩
      simp [hk, cycleModOneLabel, pathModThreeLabel, ValidTriple, show k % 3 = 2 by omega]

private lemma hasTotalDiffLabeling_cycleGraph_five_of_mod_two {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 = 2) : HasTotalDiffLabeling (cycleGraph n) 5 := by
  have hn5 : 5 ≤ n := by omega
  rw [hasTotalDiffLabeling_iff_vertex]
  refine ⟨fun i ↦ cycleModTwoLabel i.val,
    isTotalDiffVertexLabeling_cycleGraph_of_nat hn ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rintro (_ | _ | _ | _ | _ | k) _ <;> try decide
    exact (cycleModTwoTail_step k).1
  · rintro (_ | _ | _ | _ | _ | k) _ <;> try decide
    exact (cycleModTwoTail_step k).2.1
  · rcases eq_or_lt_of_le hn5 with rfl | hgt
    · decide
    · obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 5 := ⟨n - 6, by omega⟩
      simp [hk, cycleModTwoLabel, cycleModTwoTail, ValidPair, show k % 3 = 2 by omega]
  · rintro (_ | _ | _ | _ | _ | k) _ <;> try decide
    exact (cycleModTwoTail_step k).2.2
  · rcases eq_or_lt_of_le hn5 with rfl | hgt
    · decide
    · obtain ⟨k, hk⟩ : ∃ k, n - 2 = k + 5 := ⟨n - 7, by omega⟩
      have hk1 : n - 1 = (k + 1) + 5 := by omega
      simp [hk, hk1, cycleModTwoLabel, cycleModTwoTail, ValidTriple,
        show k % 3 = 1 by omega, show (k + 1) % 3 = 2 by omega]
  · rcases eq_or_lt_of_le hn5 with rfl | hgt
    · decide
    · obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 5 := ⟨n - 6, by omega⟩
      simp [hk, cycleModTwoLabel, cycleModTwoTail, ValidTriple, show k % 3 = 2 by omega]

private lemma not_hasTotalDiffLabeling_cycleGraph_three {n : ℕ} (hn : 2 < n) :
    ¬ HasTotalDiffLabeling (cycleGraph n) 3 := by
  have : NeZero n := ⟨by omega⟩
  simp only [hasTotalDiffLabeling_iff_vertex, isTotalDiffVertexLabeling_iff, hasLabelDouble_iff,
    hasLabelSandwich_iff]
  rintro ⟨f, hIcc, hne, hnd, hns, -⟩
  have hprev_ne_next : ∀ v : Fin n, v - 1 ≠ v + 1 := fun v hEq ↦ by
    have hv := congrArg Fin.val (show v + 1 + 1 = v by rw [← hEq, sub_add_cancel])
    rw [fin_val_add_one hn (v + 1), fin_val_add_one hn v] at hv
    split_ifs at hv <;> omega
  have hall3 : ∀ v : Fin n, f v = 3 := fun v ↦ by
    have h1 : (cycleGraph n).Adj (v - 1) v :=
      (cycleGraph_adj_iff_succ hn _ _).mpr (Or.inl (sub_add_cancel v 1).symm)
    have h2 : (cycleGraph n).Adj v (v + 1) := (cycleGraph_adj_iff_succ hn _ _).mpr (Or.inl rfl)
    have hfv := Set.mem_Icc.mp (hIcc v)
    have hfp := Set.mem_Icc.mp (hIcc (v - 1)); have hfn := Set.mem_Icc.mp (hIcc (v + 1))
    have hne1 := hne h1; have hne2 := hne h2
    have hd1 : f (v - 1) ≠ 2 * f v ∧ f v ≠ 2 * f (v - 1) :=
      ⟨fun h ↦ hnd ⟨v - 1, v, h1, h⟩, fun h ↦ hnd ⟨v, v - 1, h1.symm, h⟩⟩
    have hd2 : f v ≠ 2 * f (v + 1) ∧ f (v + 1) ≠ 2 * f v :=
      ⟨fun h ↦ hnd ⟨v, v + 1, h2, h⟩, fun h ↦ hnd ⟨v + 1, v, h2.symm, h⟩⟩
    have hs : f (v - 1) ≠ f (v + 1) :=
      fun h ↦ hns ⟨v - 1, v, v + 1, h1, h2, hprev_ne_next v, h⟩
    omega
  have hadj01 : (cycleGraph n).Adj 0 1 := (cycleGraph_adj_iff_succ hn 0 1).mpr (Or.inl (by simp))
  exact hne hadj01 ((hall3 0).trans (hall3 1).symm)

private lemma not_hasTotalDiffLabeling_cycleGraph_four_of_mod_ne_zero {n : ℕ} (hn : 2 < n)
    (hmod : n % 3 ≠ 0) : ¬ HasTotalDiffLabeling (cycleGraph n) 4 := by
  have : NeZero n := ⟨by omega⟩
  simp only [hasTotalDiffLabeling_iff_vertex, isTotalDiffVertexLabeling_iff, hasLabelDouble_iff,
    hasLabelSandwich_iff]
  rintro ⟨f, hIcc, hne, hnd, hns, -⟩
  have hstep_ne : ∀ v : Fin n, v ≠ v + 1 + 1 := fun v hEq ↦ by
    have hv := congrArg Fin.val hEq
    rw [fin_val_add_one hn (v + 1), fin_val_add_one hn v] at hv
    split_ifs at hv <;> omega
  have hno2 : ∀ v : Fin n, f v ≠ 2 := fun v hv2 ↦ by
    have h1 : (cycleGraph n).Adj v (v + 1) := (cycleGraph_adj_iff_succ hn _ _).mpr (Or.inl rfl)
    have hp : (cycleGraph n).Adj (v - 1) v :=
      (cycleGraph_adj_iff_succ hn _ _).mpr (Or.inl (sub_add_cancel v 1).symm)
    have hfp := Set.mem_Icc.mp (hIcc (v - 1)); have hfn := Set.mem_Icc.mp (hIcc (v + 1))
    have hnep := hne hp; have hnen := hne h1
    have hdp : f (v - 1) ≠ 2 * f v ∧ f v ≠ 2 * f (v - 1) :=
      ⟨fun h ↦ hnd ⟨v - 1, v, hp, h⟩, fun h ↦ hnd ⟨v, v - 1, hp.symm, h⟩⟩
    have hdn : f v ≠ 2 * f (v + 1) ∧ f (v + 1) ≠ 2 * f v :=
      ⟨fun h ↦ hnd ⟨v, v + 1, h1, h⟩, fun h ↦ hnd ⟨v + 1, v, h1.symm, h⟩⟩
    have hpn_ne : v - 1 ≠ v + 1 := fun hEq ↦
      hstep_ne (v - 1) (by rw [sub_add_cancel]; exact hEq)
    have hspn : f (v - 1) ≠ f (v + 1) := fun h ↦ hns ⟨v - 1, v, v + 1, hp, h1, hpn_ne, h⟩
    omega
  have hper3 : ∀ v : Fin n, f (v + 1 + 1 + 1) = f v := fun v ↦ by
    have h01 : (cycleGraph n).Adj v (v + 1) := (cycleGraph_adj_iff_succ hn _ _).mpr (Or.inl rfl)
    have h12 : (cycleGraph n).Adj (v + 1) (v + 1 + 1) :=
      (cycleGraph_adj_iff_succ hn _ _).mpr (Or.inl rfl)
    have h23 : (cycleGraph n).Adj (v + 1 + 1) (v + 1 + 1 + 1) :=
      (cycleGraph_adj_iff_succ hn _ _).mpr (Or.inl rfl)
    have hf0 := Set.mem_Icc.mp (hIcc v); have hf1 := Set.mem_Icc.mp (hIcc (v + 1))
    have hf2 := Set.mem_Icc.mp (hIcc (v + 1 + 1))
    have hf3 := Set.mem_Icc.mp (hIcc (v + 1 + 1 + 1))
    have hn0 := hno2 v; have hn1 := hno2 (v + 1)
    have hn2 := hno2 (v + 1 + 1); have hn3 := hno2 (v + 1 + 1 + 1)
    have he01 := hne h01; have he12 := hne h12; have he23 := hne h23
    have hs02 : f v ≠ f (v + 1 + 1) :=
      fun h ↦ hns ⟨v, v + 1, v + 1 + 1, h01, h12, hstep_ne v, h⟩
    have hs13 : f (v + 1) ≠ f (v + 1 + 1 + 1) :=
      fun h ↦ hns ⟨v + 1, v + 1 + 1, v + 1 + 1 + 1, h12, h23, hstep_ne (v + 1), h⟩
    omega
  let g : ℕ → ℕ := fun m ↦ f ⟨m % n, Nat.mod_lt _ (by omega)⟩
  have hg_succ : ∀ m : ℕ, (⟨(m + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
      ⟨m % n, Nat.mod_lt _ (by omega)⟩ + 1 := fun m ↦ by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
    simp [Nat.add_mod]
  have hg3 : ∀ m : ℕ, g (m + 3) = g m := fun m ↦ by
    dsimp only [g]
    rw [show m + 3 = (m + 2) + 1 by omega, hg_succ (m + 2),
      show m + 2 = (m + 1) + 1 by omega, hg_succ (m + 1), hg_succ m]
    exact hper3 _
  have hg_mul : ∀ q r : ℕ, g (3 * q + r) = g r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by omega, hg3, ih]
  have hadj01 : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    (cycleGraph_adj_iff_succ hn _ _).mpr (Or.inl (Fin.ext (by
      rw [fin_val_add_one hn ⟨0, by omega⟩]; simp [show 1 ≠ n by omega])))
  have hne01 : g 0 ≠ g 1 := by
    simpa [g, Nat.mod_eq_of_lt (by omega : 0 < n), Nat.mod_eq_of_lt (by omega : 1 < n)] using
      hne hadj01
  rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h1 | h2
  · have hgn : g n = g 0 := by simp [g]
    have hgn' : g n = g 1 := by
      conv_lhs => rw [show n = 3 * (n / 3) + 1 by omega]
      exact hg_mul (n / 3) 1
    exact hne01 (hgn.symm.trans hgn')
  · have hgn : g (n + 1) = g 1 := by
      dsimp only [g]
      have hm : (n + 1) % n = 1 := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)]
      simp [hm, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hgn' : g (n + 1) = g 0 := by
      conv_lhs => rw [show n + 1 = 3 * (n / 3 + 1) + 0 by omega]
      exact hg_mul (n / 3 + 1) 0
    exact hne01 (hgn'.symm.trans hgn)

/-- For every `n > 2`, the cycle graph `cycleGraph n` has total difference chromatic number `4`
when `n % 3 = 0` and `5` otherwise. -/
theorem totalDiffChromaticNumber_cycleGraph {n : ℕ} (hn : 2 < n) :
    totalDiffChromaticNumber (cycleGraph n) = if n % 3 = 0 then 4 else 5 := by
  split_ifs with hmod
  · rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_eq_coe_iff]
    exact ⟨hasTotalDiffLabeling_cycleGraph_four_of_mod_zero hn hmod,
      fun _ hm htdl ↦ not_hasTotalDiffLabeling_cycleGraph_three hn (htdl.mono (by omega))⟩
  · rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, totalDiffChromaticNumber_eq_coe_iff]
    refine ⟨?_, fun _ hm htdl ↦
      not_hasTotalDiffLabeling_cycleGraph_four_of_mod_ne_zero hn hmod (htdl.mono (by omega))⟩
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h1 | h2
    · exact hasTotalDiffLabeling_cycleGraph_five_of_mod_one hn h1
    · exact hasTotalDiffLabeling_cycleGraph_five_of_mod_two hn h2

end Cycles

/-! ### 3. Star Graphs -/

section Stars

variable {V : Type*}

private lemma ediam_optionStarGraph_le_two (m : ℕ) : (optionStarGraph m).ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  rcases u with _ | i <;> rcases v with _ | j
  · simp
  · exact (Walk.cons (optionStarGraph_adj_none_some m j) .nil).edist_le.trans
      (show ((1 : ℕ) : ℕ∞) ≤ 2 by decide)
  · exact (Walk.cons (optionStarGraph_adj_some_none m i) .nil).edist_le.trans
      (show ((1 : ℕ) : ℕ∞) ≤ 2 by decide)
  · by_cases hij : i = j
    · subst hij; simp
    · exact (Walk.cons (optionStarGraph_adj_some_none m i)
        (.cons (optionStarGraph_adj_none_some m j) .nil)).edist_le

private lemma hasTotalDiffLabeling_optionStarGraph_of_odd_center (m c : ℕ) (hmc : m < c)
    (hodd : Odd c) : HasTotalDiffLabeling (optionStarGraph m) c := by
  rw [hasTotalDiffLabeling_iff_vertex]
  refine ⟨fun u ↦ match u with | none => c | some i => i.val + 1, ?_⟩
  rw [isTotalDiffVertexLabeling_iff_dist_ne]
  obtain ⟨r, rfl⟩ := hodd
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i)
    · dsimp only; exact ⟨by omega, le_rfl⟩
    · dsimp only; have := i.isLt; exact ⟨by omega, by omega⟩
  · intro u v hadj
    rcases (optionStarGraph_adj m u v).mp hadj with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
    · obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hv
      dsimp only; have := j.isLt; exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu
      dsimp only; have := i.isLt; exact ⟨by omega, by omega, by omega⟩
  · intro u v w h₁ h₂ huw hdist
    rcases (optionStarGraph_adj m u v).mp h₁ with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
    · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hv
      rcases (optionStarGraph_adj m (some k) w).mp h₂ with ⟨h, -⟩ | ⟨-, rfl⟩
      · cases h
      · exact huw rfl
    · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu
      rcases (optionStarGraph_adj m none w).mp h₂ with ⟨-, hw⟩ | ⟨h, -⟩
      · obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hw
        have hij : i.val ≠ j.val := fun h ↦ huw (congrArg some (Fin.ext h))
        have hi := i.isLt; have hj := j.isLt
        rcases nat_dist_eq_nat_dist_iff.mp hdist with heq | hap <;> dsimp only at * <;> omega
      · simp at h

private lemma not_hasTotalDiffLabeling_optionStarGraph_add_one_of_odd {m : ℕ} (hm : Odd m) :
    ¬ HasTotalDiffLabeling (optionStarGraph m) (m + 1) := by
  classical
  rw [hasTotalDiffLabeling_iff_vertex]
  rintro ⟨f, hf⟩
  have hinj := hf.injective_of_ediam_le_two (ediam_optionStarGraph_le_two m)
  obtain ⟨hIcc, -, hnd, -, hnst⟩ := isTotalDiffVertexLabeling_iff.mp hf
  rw [hasLabelDouble_iff] at hnd; rw [hasLabelStaircase_iff] at hnst
  have hsub : Finset.univ.image f ⊆ Finset.Icc 1 (m + 1) := fun y hy ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (hIcc v)
  have himg_eq : Finset.univ.image f = Finset.Icc 1 (m + 1) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
        Fintype.card_fin]; simp)
  have hleaf : ∀ y, 1 ≤ y → y ≤ m + 1 → y ≠ f none → ∃ i : Fin m, f (some i) = y := by
    intro y hy1 hym hyne
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_Icc.mpr ⟨hy1, hym⟩)
    rcases u with _ | i
    · exact False.elim (hyne rfl)
    · exact ⟨i, rfl⟩
  obtain ⟨r, rfl⟩ := hm
  have hc := Set.mem_Icc.mp (hIcc none)
  rcases (show f none ≤ r + 1 ∨ f none = 2 * r + 2 ∨ (r + 2 ≤ f none ∧ f none ≤ 2 * r + 1) by
    omega) with hle | heq | ⟨hlo, hhi⟩
  · obtain ⟨i, hi⟩ := hleaf (2 * f none) (by omega) (by omega) (by omega)
    exact hnd ⟨some i, none, optionStarGraph_adj_some_none _ i, hi⟩
  · obtain ⟨i, hi⟩ := hleaf (r + 1) (by omega) (by omega) (by omega)
    exact hnd ⟨none, some i, optionStarGraph_adj_none_some _ i, by omega⟩
  · obtain ⟨i, hi⟩ := hleaf (2 * r + 2) (by omega) (by omega) (by omega)
    obtain ⟨j, hj⟩ := hleaf (2 * f none - (2 * r + 2)) (by omega) (by omega) (by omega)
    have hij : some i ≠ some j := fun h ↦ by have := congrArg f h; omega
    exact hnst ⟨some i, none, some j, optionStarGraph_adj_some_none _ i,
      optionStarGraph_adj_none_some _ j, hij, by omega⟩

/-- For every `m : ℕ`, the star graph `optionStarGraph m` ($K_{1, m}$) has total difference
chromatic number `m + 1` when `m` is even and `m + 2` when `m` is odd. -/
theorem totalDiffChromaticNumber_optionStarGraph (m : ℕ) :
    totalDiffChromaticNumber (optionStarGraph m) =
      if Even m then (m + 1 : ℕ) else (m + 2 : ℕ) := by
  have hcard : ((m + 1 : ℕ) : ℕ∞) ≤ totalDiffChromaticNumber (optionStarGraph m) := by
    simpa [Fintype.card_option, Fintype.card_fin] using
      card_le_totalDiffChromaticNumber_of_ediam_le_two (ediam_optionStarGraph_le_two m)
  split_ifs with hm
  · refine le_antisymm ?_ hcard
    rw [totalDiffChromaticNumber_le_coe_iff]
    obtain ⟨r, rfl⟩ := hm
    exact hasTotalDiffLabeling_optionStarGraph_of_odd_center (r + r) (r + r + 1) (by omega)
      ⟨r, by omega⟩
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
    rw [totalDiffChromaticNumber_eq_coe_iff]
    refine ⟨?_, fun _ hk htdl ↦
      not_hasTotalDiffLabeling_optionStarGraph_add_one_of_odd hodd (htdl.mono (by omega))⟩
    obtain ⟨r, rfl⟩ := hodd
    exact hasTotalDiffLabeling_optionStarGraph_of_odd_center (2 * r + 1) (2 * r + 3) (by omega)
      ⟨r + 1, by omega⟩

/-- For every `m : ℕ`, `completeBipartiteGraph Unit (Fin m)` ($K_{1, m}$) has total difference
chromatic number `m + 1` when `m` is even and `m + 2` when `m` is odd. -/
theorem totalDiffChromaticNumber_completeBipartiteGraph_unit_fin (m : ℕ) :
    totalDiffChromaticNumber (completeBipartiteGraph Unit (Fin m)) =
      if Even m then (m + 1 : ℕ) else (m + 2 : ℕ) := by
  rw [← totalDiffChromaticNumber_eq_of_iso (optionStarGraphIsoCompleteBipartite m),
    totalDiffChromaticNumber_optionStarGraph]

/-- If vertex `v` in `G` has `m` distinct neighbors, then `optionStarGraph m` embeds as a subgraph
of `G`, yielding `totalDiffChromaticNumber (optionStarGraph m) ≤ totalDiffChromaticNumber G`. -/
theorem totalDiffChromaticNumber_optionStarGraph_le_of_neighbors {G : SimpleGraph V} (v : V)
    {m : ℕ} (nbr : Fin m → V) (hnbr : Function.Injective nbr) (hadj : ∀ i, G.Adj v (nbr i)) :
    totalDiffChromaticNumber (optionStarGraph m) ≤ totalDiffChromaticNumber G := by
  let φ : optionStarGraph m →g G :=
    { toFun := fun u ↦ match u with | none => v | some i => nbr i
      map_rel' := fun {u w} h ↦ by
        rcases (optionStarGraph_adj m u w).mp h with ⟨rfl, hw⟩ | ⟨hu, rfl⟩
        · obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hw; exact hadj j
        · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu; exact (hadj i).symm }
  refine totalDiffChromaticNumber_le_of_injective_hom φ ?_
  rintro (_ | i) (_ | j) hEq
  · rfl
  · exact False.elim ((hadj j).ne hEq)
  · exact False.elim ((hadj i).ne hEq.symm)
  · exact congrArg some (hnbr hEq)

end Stars

/-! ### 4. Complete-Graph Lower Bound and Brooks's Theorem Consequence -/

section BrooksConsequence

variable {V : Type*}

/-- Every complete graph `⊤` on a finite vertex type with `1 < Fintype.card V` satisfies
`(Fintype.card V : ℕ∞) < totalDiffChromaticNumber (⊤ : SimpleGraph V)`. -/
theorem coe_card_lt_totalDiffChromaticNumber_top [Fintype V] (hcard : 1 < Fintype.card V) :
    (Fintype.card V : ℕ∞) < totalDiffChromaticNumber (⊤ : SimpleGraph V) := by
  classical
  simp only [coe_lt_totalDiffChromaticNumber_iff, hasTotalDiffLabeling_iff_vertex,
    isTotalDiffVertexLabeling_iff, hasLabelDouble_iff]
  rintro ⟨f, hIcc, hne, hnd, -, -⟩
  have hinj : Function.Injective f := fun u v hEq ↦
    by_contra fun huv ↦ hne (by simp [huv]) hEq
  have hsub : Finset.univ.image f ⊆ Finset.Icc 1 (Fintype.card V) := fun y hy ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (hIcc v)
  have himg_eq : Finset.univ.image f = Finset.Icc 1 (Fintype.card V) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; simp)
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (Fintype.card V) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2 : (2 : ℕ) ∈ Finset.Icc 1 (Fintype.card V) := Finset.mem_Icc.mpr ⟨by decide, by omega⟩
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (himg_eq ▸ h1)
  obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (himg_eq ▸ h2)
  have huv : u ≠ v := fun h ↦ by subst h; omega
  exact hnd ⟨u, v, by simp [huv], by omega⟩

/-- Any simple graph `G` containing at least one edge and having finite chromatic number
`G.chromaticNumber < ⊤` satisfies `G.chromaticNumber < totalDiffChromaticNumber G` (proved by
merging vertex labels `1` and `2` into a single proper color class). -/
theorem chromaticNumber_lt_totalDiffChromaticNumber_of_exists_adj {G : SimpleGraph V}
    (hadj : ∃ u v : V, G.Adj u v) (hχ : G.chromaticNumber < ⊤) :
    G.chromaticNumber < totalDiffChromaticNumber G := by
  by_cases htop : totalDiffChromaticNumber G = ⊤
  · exact htop ▸ hχ
  · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have htdl : HasTotalDiffLabeling G k :=
      totalDiffChromaticNumber_le_coe_iff.mp (le_of_eq hk.symm)
    obtain ⟨f, hf⟩ := hasTotalDiffLabeling_iff_vertex.mp htdl
    rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff] at hf
    obtain ⟨u₀, v₀, huv₀⟩ := hadj
    have hu₀ := Set.mem_Icc.mp (hf.1 u₀); have hv₀ := Set.mem_Icc.mp (hf.1 v₀)
    have hne₀ : f u₀ ≠ f v₀ := hf.2.1 huv₀
    have hd₀ : f u₀ ≠ 2 * f v₀ ∧ f v₀ ≠ 2 * f u₀ :=
      ⟨fun h ↦ hf.2.2.1 ⟨u₀, v₀, huv₀, h⟩, fun h ↦ hf.2.2.1 ⟨v₀, u₀, huv₀.symm, h⟩⟩
    have hk3 : 3 ≤ k := by omega
    let c : G.Coloring (Fin (k - 1)) :=
      Coloring.mk (fun v ↦ ⟨if f v ≤ 2 then 0 else f v - 2, by
          have hv := Set.mem_Icc.mp (hf.1 v); split_ifs <;> omega⟩)
        fun {u v} hadj_uv hEq ↦ by
          have hfin : (if f u ≤ 2 then 0 else f u - 2) = (if f v ≤ 2 then 0 else f v - 2) :=
            congrArg Fin.val hEq
          have hu := Set.mem_Icc.mp (hf.1 u); have hv := Set.mem_Icc.mp (hf.1 v)
          have hne := hf.2.1 hadj_uv
          have hd1 : f u ≠ 2 * f v := fun h ↦ hf.2.2.1 ⟨u, v, hadj_uv, h⟩
          have hd2 : f v ≠ 2 * f u := fun h ↦ hf.2.2.1 ⟨v, u, hadj_uv.symm, h⟩
          split_ifs at hfin <;> omega
    have hcol : G.Colorable (k - 1) := ⟨c⟩
    rw [← hk]
    exact lt_of_le_of_lt hcol.chromaticNumber_le (Nat.cast_lt.mpr (by omega))

/-- For every connected simple graph `G` on a nontrivial vertex type with finite chromatic number
`G.chromaticNumber < ⊤` (finite or infinite), `G.chromaticNumber < totalDiffChromaticNumber G`. -/
theorem chromaticNumber_lt_totalDiffChromaticNumber {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (hχ : G.chromaticNumber < ⊤) :
    G.chromaticNumber < totalDiffChromaticNumber G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact False.elim (huv rfl)
  | @cons _ z _ hadj _ =>
    exact chromaticNumber_lt_totalDiffChromaticNumber_of_exists_adj ⟨u, z, hadj⟩ hχ

/-- Finite specialization: every finite connected simple graph `G` with `1 < Fintype.card V`
satisfies `G.chromaticNumber < totalDiffChromaticNumber G`. -/
theorem chromaticNumber_lt_totalDiffChromaticNumber_finite [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 1 < Fintype.card V) :
    G.chromaticNumber < totalDiffChromaticNumber G := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  exact chromaticNumber_lt_totalDiffChromaticNumber hconn
    (G.colorable_of_fintype.chromaticNumber_le.trans_lt (WithTop.coe_lt_top _))

/-- On `(⊤ : SimpleGraph ℕ)` (which is connected on a nontrivial vertex type), both the
chromatic number and the total difference chromatic number equal `⊤`, so strict inequality
`G.chromaticNumber < totalDiffChromaticNumber G` fails without a finiteness hypothesis. -/
theorem not_chromaticNumber_lt_totalDiffChromaticNumber_top_nat :
    (⊤ : SimpleGraph ℕ).Connected ∧ Nontrivial ℕ ∧
      (⊤ : SimpleGraph ℕ).chromaticNumber = ⊤ ∧
      totalDiffChromaticNumber (⊤ : SimpleGraph ℕ) = ⊤ ∧
      ¬ ((⊤ : SimpleGraph ℕ).chromaticNumber <
        totalDiffChromaticNumber (⊤ : SimpleGraph ℕ)) := by
  have hconn : (⊤ : SimpleGraph ℕ).Connected :=
    ⟨fun u v ↦ by
      by_cases h : u = v
      · subst h; exact ⟨.nil⟩
      · exact ⟨.cons (by simp [h]) .nil⟩⟩
  have hχ : (⊤ : SimpleGraph ℕ).chromaticNumber = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hcol : (⊤ : SimpleGraph ℕ).Colorable n :=
      chromaticNumber_le_iff_colorable.mp (le_of_eq hn.symm)
    obtain ⟨c⟩ := hcol
    have hinj : Function.Injective c := fun a b hab ↦
      by_contra fun hne_ab ↦ c.valid (by simp [hne_ab]) hab
    have : Finite ℕ := Finite.of_injective c hinj
    exact not_finite ℕ
  have htd : totalDiffChromaticNumber (⊤ : SimpleGraph ℕ) = ⊤ :=
    eq_top_iff.mpr (hχ ▸ chromaticNumber_le_totalDiffChromaticNumber (⊤ : SimpleGraph ℕ))
  exact ⟨hconn, inferInstance, hχ, htd, by rw [hχ, htd]; exact lt_irrefl _⟩

end BrooksConsequence

end Papers.arxiv_2107_11706

end
