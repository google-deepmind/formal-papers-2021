module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08943.NecessarySubcases

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Tactic.FinCases

/-!
# Backtracking Lower-Bound Algorithm and Certified Torus Instantiation

Top-level backtracking lower-bound predicate (`GridProvedLowerBound`), cyclic window cost
averaging (`exists_window_cost_mul_le`), main inductive lower-bound theorem
(`le_limitedBroadcastDomNum_of_gridProvedLowerBound`), and a non-vacuous certified instantiation
on $C_3 \mathbin{\square} C_n$ (`cycleGraph_three_div_three_le_limitedBroadcastDomNum`), proved
under standard Lean axioms:
1. **Backtracking certificate (`GridProvedLowerBound`)**: requires every $2$-limited broadcast
   $g$ supported on `gridCoreCols V k` with $s \le \mathrm{cost}(g) \le t$ to satisfy at least
   one of `GridDoesNotDominate`, `GridForbiddenBroadcast`, strict `GridHasBroadcast`,
   `GridInductiveArgument`, `GridNecessaryBroadcast`, or `GridAllSubcases`.
2. **Cyclic window averaging (`exists_window_cost_mul_le`)**: averages the core window cost over
   all $n$ cyclic shifts on $G \mathbin{\square} C_n$ to locate an offset $j_0$ with
   $n \cdot \mathrm{cost}(g) \le (k - 8) \cdot \mathrm{cost}(f)$.
3. **Global inductive lower-bound theorem (`le_limitedBroadcastDomNum_of_gridProvedLowerBound`)**:
   combines strong induction on $n$, $2$-packing normal form, clamping retraction (`s`), cyclic
   averaging (`t`), monotonicity of `boundStepMax`, and the six soundness theorems to deduce
   $B(n) \le \gamma_{b,2}(G \mathbin{\square} C_n)$ for all $n \ge 3$.
4. **Non-vacuous certified instantiation (`cycleGraph_three_div_three_le_limitedBroadcastDomNum`)**:
   instantiates `le_limitedBroadcastDomNum_of_gridProvedLowerBound` on $G = C_3$ with $k = 14$,
   $n_0 = 17$, and $B(n) = \lfloor(n + 2) / 3\rfloor$, where
   $s = \gamma_{b,2}(C_3 \mathbin{\square} P_2) = 2 \le t = 2$ exercises all $171$ candidate core
   broadcasts of cost $2$ across `GridDoesNotDominate`, `GridForbiddenBroadcast`, and
   `GridNecessaryBroadcast` + `GridInductiveArgument`.

## Main declarations

- **Backtracking lower-bound certificate**: `Papers.arxiv_2110_08943.GridProvedLowerBound`,
  `Papers.arxiv_2110_08943.gridProvedLowerBound_def`,
  `Papers.arxiv_2110_08943.gridProvedLowerBound_iff`.
- **Window averaging and main lower-bound theorem**:
  `Papers.arxiv_2110_08943.exists_window_cost_mul_le`,
  `Papers.arxiv_2110_08943.le_limitedBroadcastDomNum_of_gridProvedLowerBound`.
- **Non-vacuous $C_3 \mathbin{\square} C_n$ instantiation**:
  `Papers.arxiv_2110_08943.cycleGraph_three_div_three_le_limitedBroadcastDomNum`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943v4`):
- ``, ``: `GridProvedLowerBound`,
  `exists_window_cost_mul_le`.
- ``: `le_limitedBroadcastDomNum_of_gridProvedLowerBound`.
- ``: `cycleGraph_three_div_three_le_limitedBroadcastDomNum` (cost-$2$
  window layer on $C_3 \mathbin{\square} C_n$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Backtracking Certificate and Main Lower-Bound Theorem -/

section MainLowerBoundTheorem

/-- Top-level backtracking certificate: every `2`-limited broadcast `g` supported on
`gridCoreCols V k` with `s ≤ broadcastCost g ≤ t` satisfies at least one of the six elimination or
inductive reduction predicates (`GridDoesNotDominate`, `GridForbiddenBroadcast`, strict
`GridHasBroadcast`, `GridInductiveArgument`, `GridNecessaryBroadcast`, or `GridAllSubcases`). -/
noncomputable def GridProvedLowerBound {V : Type*} [Fintype V] (G : SimpleGraph V) (k s t : ℕ)
    (mStep : ℕ → ℕ∞) : Prop :=
  ∀ g : V × Fin k → ℕ, IsLimitedBroadcast 2 g → (∀ x, 0 < g x → x ∈ gridCoreCols V k) →
    s ≤ broadcastCost g → broadcastCost g ≤ t →
    GridDoesNotDominate G k g ∨
      GridForbiddenBroadcast G k g ∨
      (0 < broadcastCost g ∧
        GridHasBroadcast G k ((G □ pathGraph k).broadcastRange g) (broadcastCost g - 1)) ∨
      GridInductiveArgument G k ((G □ pathGraph k).broadcastRange g) (broadcastCost g) mStep ∨
      GridNecessaryBroadcast G k g mStep ∨
      GridAllSubcases G k g mStep

lemma gridProvedLowerBound_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k s t : ℕ)
    (mStep : ℕ → ℕ∞) :
    GridProvedLowerBound G k s t mStep =
      (∀ g : V × Fin k → ℕ, IsLimitedBroadcast 2 g → (∀ x, 0 < g x → x ∈ gridCoreCols V k) →
        s ≤ broadcastCost g → broadcastCost g ≤ t →
        GridDoesNotDominate G k g ∨
          GridForbiddenBroadcast G k g ∨
          (0 < broadcastCost g ∧
            GridHasBroadcast G k ((G □ pathGraph k).broadcastRange g) (broadcastCost g - 1)) ∨
          GridInductiveArgument G k ((G □ pathGraph k).broadcastRange g) (broadcastCost g) mStep ∨
          GridNecessaryBroadcast G k g mStep ∨
          GridAllSubcases G k g mStep) := Eq.symm rfl

@[grind =] lemma gridProvedLowerBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k s t : ℕ} {mStep : ℕ → ℕ∞} :
    GridProvedLowerBound G k s t mStep ↔
      ∀ g : V × Fin k → ℕ, IsLimitedBroadcast 2 g → (∀ x, 0 < g x → x ∈ gridCoreCols V k) →
        s ≤ broadcastCost g → broadcastCost g ≤ t →
        GridDoesNotDominate G k g ∨
          GridForbiddenBroadcast G k g ∨
          (0 < broadcastCost g ∧
            GridHasBroadcast G k ((G □ pathGraph k).broadcastRange g) (broadcastCost g - 1)) ∨
          GridInductiveArgument G k ((G □ pathGraph k).broadcastRange g) (broadcastCost g) mStep ∨
          GridNecessaryBroadcast G k g mStep ∨
          GridAllSubcases G k g mStep := Iff.rfl

/-- Cyclic window averaging: for any `f : V × Fin n → ℕ` with `13 ≤ k ≤ n`, some cyclic offset
`j₀ : Fin n` induces a sub-broadcast on `gridCoreCols V k` whose cost satisfies
`n * broadcastCost (window) ≤ (k - 8) * broadcastCost f`. -/
theorem exists_window_cost_mul_le {V : Type*} [Fintype V] {k n : ℕ} (hk : 13 ≤ k) (hn : k ≤ n)
    (f : V × Fin n → ℕ) :
    ∃ j₀ : Fin n,
      n * broadcastCost (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)) ≤
        (k - 8) * broadcastCost f := by
  have : NeZero n := ⟨by omega⟩
  let wCost : Fin n → ℕ := fun j₀ ↦
    broadcastCost (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀))
  have hsum : ∑ j₀ : Fin n, wCost j₀ = (k - 8) * broadcastCost f := by
    let coreCols : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ 4 ≤ j.val ∧ j.val + 5 ≤ k
    have hcore_card : coreCols.card = k - 8 := by
      have himg : coreCols.image Fin.val = Finset.Ico 4 (k - 4) := by
        ext a
        simp only [coreCols, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨j, ⟨h1, h2⟩, hja⟩ ↦ ⟨by omega, by omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨a, by omega⟩, ⟨h1, by dsimp; omega⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injective coreCols Fin.val_injective, himg, Nat.card_Ico]
      omega
    have hw_eq : ∀ j₀ : Fin n, wCost j₀ =
        ∑ v : V, ∑ j ∈ coreCols, f (v, j₀ + Fin.ofNat n j.val) := by
      intro j₀
      rw [show wCost j₀ = broadcastCost
          (broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)) from rfl,
        broadcastCost_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hzero : ∀ j ∈ Finset.univ \ coreCols,
          broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀) (v, j) = 0 := by
        intro j hj
        simp only [coreCols, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
          true_and] at hj
        exact broadcastInduce_of_notMem _ fun hmem ↦ hj (mem_gridCoreCols.mp hmem)
      rw [← Finset.sum_sdiff (Finset.subset_univ coreCols), Finset.sum_eq_zero hzero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hvj : (v, j) ∈ gridCoreCols V k := mem_gridCoreCols.mpr (Finset.mem_filter.mp hj).2
      simp [broadcastInduce_of_mem _ hvj, stripEmbed_apply]
    calc ∑ j₀ : Fin n, wCost j₀
        = ∑ j₀ : Fin n, ∑ v : V, ∑ j ∈ coreCols, f (v, j₀ + Fin.ofNat n j.val) :=
          Finset.sum_congr rfl fun j₀ _ ↦ hw_eq j₀
      _ = ∑ v : V, ∑ j ∈ coreCols, ∑ j₀ : Fin n, f (v, j₀ + Fin.ofNat n j.val) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
      _ = ∑ v : V, ∑ _j ∈ coreCols, ∑ c : Fin n, f (v, c) := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.addRight (Fin.ofNat n j.val)) _ _ fun _ ↦ rfl
      _ = ∑ v : V, coreCols.card * ∑ c : Fin n, f (v, c) := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ = (k - 8) * broadcastCost f := by
          rw [hcore_card, ← Finset.mul_sum, broadcastCost_def, Fintype.sum_prod_type]
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ wCost Finset.univ_nonempty
  refine ⟨j₀, ?_⟩
  calc n * wCost j₀
      = ∑ _j : Fin n, wCost j₀ := by simp
    _ ≤ ∑ j : Fin n, wCost j := Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
    _ = (k - 8) * broadcastCost f := hsum

/-- Global inductive lower-bound theorem: if `13 ≤ k`, `k + 3 ≤ n₀`, `B n` is a lower bound on
`(G □ cycleGraph n).limitedBroadcastDomNum 2` for all `3 ≤ n < n₀`, `t` is the greatest integer
`ℓ` with `∃ n ≥ n₀, n * ℓ < (k - 8) * B n`, and
`GridProvedLowerBound G k ((G □ pathGraph (k - 12)).limitedBroadcastDomNum 2) t
  (boundStepMax B n₀)` holds, then `B n ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2` for all
`3 ≤ n`. -/
theorem le_limitedBroadcastDomNum_of_gridProvedLowerBound {V : Type*} [Fintype V]
    (G : SimpleGraph V) {B : ℕ → ℕ} {k n₀ t : ℕ} (hk : 13 ≤ k) (hn₀ : k + 3 ≤ n₀)
    (hbase : ∀ n, 3 ≤ n → n < n₀ → B n ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2)
    (ht : IsGreatest {ℓ : ℕ | ∃ n ≥ n₀, n * ℓ < (k - 8) * B n} t)
    (hproved : GridProvedLowerBound G k ((G □ pathGraph (k - 12)).limitedBroadcastDomNum 2)
      t (boundStepMax B n₀)) :
    ∀ n, 3 ≤ n → B n ≤ (G □ cycleGraph n).limitedBroadcastDomNum 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn3
    rcases lt_or_ge n n₀ with hlt | hn_ge
    · exact hbase n hn3 hlt
    · have hk_le_n : k ≤ n := by omega
      have hn₀'_le : k + 3 ≤ n := by omega
      have hbase_n : ∀ m, 3 ≤ m → m < n → B m ≤ (G □ cycleGraph m).limitedBroadcastDomNum 2 :=
        fun m hm3 hmn ↦ ih m hmn hm3
      obtain ⟨f, hf, hopt, hpack, h21, -⟩ :=
        (G □ cycleGraph n).exists_optimal_isLimitedDominatingBroadcast_two_packing
      obtain ⟨hf_lim, _⟩ := isLimitedDominatingBroadcast_iff.mp hf
      obtain ⟨j₀, hj₀_avg⟩ := exists_window_cost_mul_le hk hk_le_n f
      let g := broadcastInduce (gridCoreCols V k) (f ∘ stripEmbed V j₀)
      have hg_sub : ∀ x, g x = 0 ∨ g x = f (stripEmbed V j₀ x) :=
        broadcastInduce_eq_zero_or_eq (gridCoreCols V k) (f ∘ stripEmbed V j₀)
      have hg_lim : IsLimitedBroadcast 2 g :=
        broadcastInduce_isLimitedBroadcast
          (isLimitedBroadcast_iff.mpr fun x ↦ isLimitedBroadcast_iff.mp hf_lim (stripEmbed V j₀ x))
      have hg_supp_core : ∀ x, 0 < g x → x ∈ gridCoreCols V k := fun x hx ↦ by
        by_contra hnot
        simp only [g, broadcastInduce_of_notMem _ hnot] at hx
        exact Nat.lt_irrefl 0 hx
      have hg_supp3 : ∀ x, 0 < g x → 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k := fun x hx ↦ by
        have hmem := mem_gridCoreCols.mp (hg_supp_core x hx)
        omega
      have hdomInner : (G □ pathGraph k).BroadcastDominates g (gridInnerCols V k) := by
        have hnd := not_gridDoesNotDominate_of_dominating hk_le_n j₀ hf
        rwa [gridDoesNotDominate_iff, Classical.not_not] at hnd
      have hs_le : (G □ pathGraph (k - 12)).limitedBroadcastDomNum 2 ≤ broadcastCost g :=
        limitedBroadcastDomNum_strip_sub_twelve_le G hk hg_lim hdomInner
      by_cases hgt_t : t < broadcastCost g
      · have hnot_lt : ¬ (n * broadcastCost g < (k - 8) * B n) := fun hlt ↦
          not_le_of_gt hgt_t (ht.2 ⟨n, hn_ge, hlt⟩)
        have hBn_le : B n ≤ broadcastCost f := by
          have : (k - 8) * B n ≤ (k - 8) * broadcastCost f :=
            (le_of_not_gt hnot_lt).trans hj₀_avg
          exact Nat.le_of_mul_le_mul_left this (by omega)
        exact hBn_le.trans_eq hopt
      · have hle_t : broadcastCost g ≤ t := le_of_not_gt hgt_t
        have hstep_le : ∀ i, boundStepMax B n i ≤ boundStepMax B n₀ i := fun i ↦
          boundStepMax_anti B hn_ge i
        rcases gridProvedLowerBound_iff.mp hproved g hg_lim hg_supp_core hs_le hle_t with
          hnd | hforb | hhas | hind | hnec | hall
        · exact absurd hnd (not_gridDoesNotDominate_of_dominating hk_le_n j₀ hf)
        · exact absurd hforb
            (not_gridForbiddenBroadcast_of_two_packing hk_le_n j₀ hpack h21 hg_sub)
        · exact absurd hhas
            (not_gridHasBroadcast_lt_of_optimal hk_le_n j₀ hf hopt hg_sub hg_supp3)
        · have hrange := broadcastRange_stripPush_eq_image G hk_le_n j₀ hg_lim hg_supp3
          exact le_limitedBroadcastDomNum_of_gridInductiveArgument hn₀'_le hbase_n j₀ hf hopt
            hg_sub hrange (hind.mono_step hstep_le)
        · exact le_limitedBroadcastDomNum_of_gridNecessaryBroadcast hk hn₀'_le hbase_n j₀ hf hopt
            (hnec.mono_step hstep_le)
        · exact le_limitedBroadcastDomNum_of_gridAllSubcases hk hn₀'_le hbase_n j₀ hf hopt
            hpack h21 hdomInner (hall.mono_step hstep_le)

end MainLowerBoundTheorem

/-! ### 2. Certified Non-Vacuous Instantiation on `cycleGraph 3 □ cycleGraph n` -/

section CycleGraphThreeInstantiation

private lemma div_three_le_cycleGraph_three_box_cycleGraph {n : ℕ} (hn3 : 3 ≤ n) :
    (n + 2) / 3 ≤ (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [le_limitedBroadcastDomNum_iff (by decide)]
  intro f hf
  obtain ⟨hf_lim, hf_dom⟩ := isLimitedDominatingBroadcast_iff.mp hf
  let d1 : Fin n := Fin.ofNat n 1
  let d2 : Fin n := Fin.ofNat n 2
  let colCov (u : Fin 3 × Fin n) : Finset (Fin n) :=
    if f u = 0 then ∅
    else if f u = 1 then {u.2, u.2 + d1, u.2 - d1}
    else {u.2, u.2 + d1, u.2 - d1, u.2 + d2, u.2 - d2}
  have hcov_card : ∀ u : Fin 3 × Fin n, (colCov u).card ≤ 3 * f u := by
    intro u
    dsimp [colCov]
    split_ifs with h0 h1
    · simp [h0]
    · rw [h1]
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
    · have hle2 : f u ≤ 2 := isLimitedBroadcast_iff.mp hf_lim u
      have h2 : f u = 2 := by omega
      rw [h2]
      calc ({u.2, u.2 + d1, u.2 - d1, u.2 + d2, u.2 - d2} : Finset (Fin n)).card
          ≤ ({u.2 + d1, u.2 - d1, u.2 + d2, u.2 - d2} : Finset (Fin n)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({u.2 - d1, u.2 + d2, u.2 - d2} : Finset (Fin n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({u.2 + d2, u.2 - d2} : Finset (Fin n)).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ ≤ ({u.2 - d2} : Finset (Fin n)).card + 1 + 1 + 1 + 1 :=
            Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1
        _ ≤ 3 * 2 := by simp
  have huniv_sub : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion colCov := by
    intro c _
    obtain ⟨u, hu⟩ := isDominatingBroadcast_iff.mp hf_dom (0, c)
    rw [broadcastHears_iff] at hu
    have hfu_le2 : f u ≤ 2 := isLimitedBroadcast_iff.mp hf_lim u
    have hcd_enat : (cycleDist n u.2 c : ℕ∞) ≤ f u := by
      have h := hu.2
      rw [edist_boxProd, edist_cycleGraph, edist_cycleGraph] at h
      exact le_add_self.trans h
    have hcd : cycleDist n u.2 c ≤ f u := Nat.cast_le.mp hcd_enat
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, ?_⟩
    rw [cycleDist_def] at hcd
    have hpos_eq : ∀ d : ℕ, (c - u.2).val = d → c = u.2 + Fin.ofNat n d := by
      intro d hd
      have hf : Fin.ofNat n d = c - u.2 := by ext; simp [← hd]
      rw [hf, add_sub_cancel]
    have hneg_eq : ∀ d : ℕ, (u.2 - c).val = d → c = u.2 - Fin.ofNat n d := by
      intro d hd
      have hf : Fin.ofNat n d = u.2 - c := by ext; simp [← hd]
      rw [hf, sub_sub_cancel]
    have hof0 : Fin.ofNat n 0 = 0 := by ext; simp
    dsimp [colCov]
    split_ifs with h0 h1
    · exact absurd h0 (ne_of_gt hu.1)
    · rw [h1] at hcd
      rcases min_choice (c - u.2).val (u.2 - c).val with hm | hm
      · have hle1 : (c - u.2).val ≤ 1 := hm ▸ hcd
        rcases (show (c - u.2).val = 0 ∨ (c - u.2).val = 1 by omega) with hd0 | hd1
        · rw [hpos_eq 0 hd0, hof0, add_zero]; simp
        · rw [hpos_eq 1 hd1]; simp [d1]
      · have hle1 : (u.2 - c).val ≤ 1 := hm ▸ hcd
        rcases (show (u.2 - c).val = 0 ∨ (u.2 - c).val = 1 by omega) with hd0 | hd1
        · rw [hneg_eq 0 hd0, hof0, sub_zero]; simp
        · rw [hneg_eq 1 hd1]; simp [d1]
    · rcases min_choice (c - u.2).val (u.2 - c).val with hm | hm
      · have hle2 : (c - u.2).val ≤ 2 := (hm ▸ hcd).trans hfu_le2
        rcases (show (c - u.2).val = 0 ∨ (c - u.2).val = 1 ∨ (c - u.2).val = 2 by omega) with
          hd0 | hd1 | hd2
        · rw [hpos_eq 0 hd0, hof0, add_zero]; simp
        · rw [hpos_eq 1 hd1]; simp [d1]
        · rw [hpos_eq 2 hd2]; simp [d2]
      · have hle2 : (u.2 - c).val ≤ 2 := (hm ▸ hcd).trans hfu_le2
        rcases (show (u.2 - c).val = 0 ∨ (u.2 - c).val = 1 ∨ (u.2 - c).val = 2 by omega) with
          hd0 | hd1 | hd2
        · rw [hneg_eq 0 hd0, hof0, sub_zero]; simp
        · rw [hneg_eq 1 hd1]; simp [d1]
        · rw [hneg_eq 2 hd2]; simp [d2]
  have hn_le : n ≤ 3 * broadcastCost f := by
    calc n
        = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ ≤ (Finset.univ.biUnion colCov).card := Finset.card_le_card huniv_sub
      _ ≤ ∑ u : Fin 3 × Fin n, (colCov u).card := Finset.card_biUnion_le
      _ ≤ ∑ u : Fin 3 × Fin n, 3 * f u := Finset.sum_le_sum fun u _ ↦ hcov_card u
      _ = 3 * broadcastCost f := by rw [← Finset.mul_sum, broadcastCost_def]
  omega

private lemma edist_cycleGraph_three (r s : Fin 3) :
    (cycleGraph 3).edist r s = if r = s then 0 else 1 := by
  rw [edist_cycleGraph, cycleDist_def]
  fin_cases r <;> fin_cases s <;> decide

private lemma limitedBroadcastDomNum_cycleGraph_three_box_pathGraph_two :
    (cycleGraph 3 □ pathGraph 2).limitedBroadcastDomNum 2 = 2 := by
  refine le_antisymm ?_ ?_
  · let f₀ : Fin 3 × Fin 2 → ℕ := fun x ↦ if x = (0, 0) then 2 else 0
    have hf₀_lim : IsLimitedBroadcast 2 f₀ := by
      rw [isLimitedBroadcast_iff]; decide
    have hf₀_dom : (cycleGraph 3 □ pathGraph 2).IsDominatingBroadcast f₀ := by
      rw [isDominatingBroadcast_iff]
      rintro ⟨r, c⟩
      refine ⟨(0, 0), broadcastHears_iff.mpr ⟨by decide, ?_⟩⟩
      rw [edist_boxProd, edist_cycleGraph_three, edist_pathGraph]
      fin_cases r <;> fin_cases c <;> decide
    have hf₀_cost : broadcastCost f₀ = 2 := by
      rw [broadcastCost_def]; decide
    exact ((cycleGraph 3 □ pathGraph 2).limitedBroadcastDomNum_le_of_isLimitedDominatingBroadcast
      (isLimitedDominatingBroadcast_iff.mpr ⟨hf₀_lim, hf₀_dom⟩)).trans_eq hf₀_cost
  · rw [le_limitedBroadcastDomNum_iff (by decide)]
    intro f hf
    obtain ⟨_, hf_dom⟩ := isLimitedDominatingBroadcast_iff.mp hf
    by_contra hlt
    obtain ⟨u₀, hu₀⟩ := isDominatingBroadcast_iff.mp hf_dom (0, 0)
    rw [broadcastHears_iff] at hu₀
    have hcost_le1 : ∑ x : Fin 3 × Fin 2, f x ≤ 1 := by
      rw [← broadcastCost_def]; omega
    have hpair : ∀ u : Fin 3 × Fin 2, u ≠ u₀ → f u₀ + f u ≤ 1 := by
      intro u hne
      calc f u₀ + f u
          = ∑ x ∈ ({u₀, u} : Finset (Fin 3 × Fin 2)), f x := (Finset.sum_pair hne.symm).symm
        _ ≤ ∑ x : Fin 3 × Fin 2, f x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ ≤ 1 := hcost_le1
    let y : Fin 3 × Fin 2 := (if u₀.1 = 0 then 1 else 0, if u₀.2 = 0 then 1 else 0)
    obtain ⟨u, hu⟩ := isDominatingBroadcast_iff.mp hf_dom y
    rw [broadcastHears_iff] at hu
    have hu_eq : u = u₀ := by
      by_contra hne
      have := hpair u hne
      omega
    subst u
    have hfu₀_le1 : f u₀ ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u₀)).trans hcost_le1
    have hdist_le1 : (cycleGraph 3 □ pathGraph 2).edist u₀ y ≤ 1 :=
      hu.2.trans (Nat.cast_le.mpr hfu₀_le1)
    have hdist_eq2 : (cycleGraph 3 □ pathGraph 2).edist u₀ y = 2 := by
      rcases u₀ with ⟨r₀, c₀⟩
      rw [edist_boxProd, edist_cycleGraph_three, edist_pathGraph]
      dsimp [y]
      fin_cases r₀ <;> fin_cases c₀ <;> decide
    rw [hdist_eq2] at hdist_le1
    exact absurd hdist_le1 (by decide)

private lemma boundStepMax_div_three_six :
    boundStepMax (fun n ↦ (n + 2) / 3) 17 6 = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, coe_nat_eq_boundStepMax_iff_int]
  exact ⟨fun n hn ↦ by omega, 17, le_rfl, by decide⟩

private def cyc3Path14RangeDec (b : Fin 3 × Fin 14 → ℕ) (x : Fin 3 × Fin 14) : Bool :=
  (List.finRange 3).any fun r ↦
    (List.finRange 14).any fun c ↦
      let v := b (r, c)
      0 < v && (if r = x.1 then 0 else 1) + Int.natAbs ((c.val : ℤ) - (x.2.val : ℤ)) ≤ v

private lemma mem_broadcastRange_cyc3Path14 (b : Fin 3 × Fin 14 → ℕ) (x : Fin 3 × Fin 14) :
    x ∈ (cycleGraph 3 □ pathGraph 14).broadcastRange b ↔ cyc3Path14RangeDec b x = true := by
  rw [mem_broadcastRange]
  simp only [broadcastHears_iff, edist_boxProd, edist_cycleGraph_three, edist_pathGraph,
    cyc3Path14RangeDec, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨u, hpos, hdist⟩
    refine ⟨u.1, u.2, hpos, ?_⟩
    split_ifs at hdist ⊢ <;> exact_mod_cast hdist
  · rintro ⟨r, c, hpos, hdist⟩
    refine ⟨(r, c), hpos, ?_⟩
    split_ifs at hdist ⊢ <;> exact_mod_cast hdist

private def c3SingleTwoG (r₀ : Fin 3) (j₀ : Fin 14) (x : Fin 3 × Fin 14) : ℕ :=
  if x = (r₀, j₀) then 2 else 0

private def c3NecExtG (r₀ : Fin 3) (isSeven : Bool) (x : Fin 3 × Fin 14) : ℕ :=
  if isSeven then (if x = (r₀, 7) ∨ (x.2 = 3 ∧ x.1 ≠ r₀) then 2 else 0)
  else (if x = (r₀, 6) ∨ (x.2 = 10 ∧ x.1 ≠ r₀) then 2 else 0)

private def c3NecColCnt (r₀ : Fin 3) (isSeven : Bool) (j : Fin 14) : ℕ :=
  ((List.finRange 3).filter fun v ↦ cyc3Path14RangeDec (c3NecExtG r₀ isSeven) (v, j)).length

private def c3CompH (r₀ : Fin 3) (isSeven : Bool) (y : Fin 3 × Fin 8) : ℕ :=
  if isSeven then (if y = (r₀, 2) then 2 else 0) else (if y = (r₀, 5) then 2 else 0)

private lemma singleTwo_gridNecessaryBroadcast (r₀ : Fin 3) (j₀ : Fin 14)
    (hj₀ : j₀ = 6 ∨ j₀ = 7) :
    GridNecessaryBroadcast (cycleGraph 3) 14 (c3SingleTwoG r₀ j₀)
      (boundStepMax (fun n ↦ (n + 2) / 3) 17) := by
  rw [gridNecessaryBroadcast_iff]
  right
  let isSeven : Bool := decide (j₀ = 7)
  have hg'_eq :
      gridNecessaryExt (cycleGraph 3) 14 (c3SingleTwoG r₀ j₀) = c3NecExtG r₀ isSeven := by
    funext x
    let instDec : DecidablePred
        (· ∈ (cycleGraph 3 □ pathGraph 14).broadcastRange (c3SingleTwoG r₀ j₀)) :=
      fun y ↦ decidable_of_iff (cyc3Path14RangeDec (c3SingleTwoG r₀ j₀) y = true)
        (mem_broadcastRange_cyc3Path14 _ y).symm
    rw [@gridNecessaryExt_of_thirteen_le _ _ _ (by decide) _ instDec x]
    have hm5 := mem_broadcastRange_cyc3Path14 (c3SingleTwoG r₀ j₀) (x.1, 5)
    have hm8 := mem_broadcastRange_cyc3Path14 (c3SingleTwoG r₀ j₀) (x.1, 8)
    have h5 : ((x.1, (⟨5, by decide⟩ : Fin 14)) ∉
        (cycleGraph 3 □ pathGraph 14).broadcastRange (c3SingleTwoG r₀ j₀)) ↔
        cyc3Path14RangeDec (c3SingleTwoG r₀ j₀) (x.1, 5) = false := by
      change ¬ ((x.1, (5 : Fin 14)) ∈ _) ↔ _
      rw [hm5, Bool.not_eq_true]
    have h8 : ((x.1, (⟨14 - 6, by decide⟩ : Fin 14)) ∉
        (cycleGraph 3 □ pathGraph 14).broadcastRange (c3SingleTwoG r₀ j₀)) ↔
        cyc3Path14RangeDec (c3SingleTwoG r₀ j₀) (x.1, 8) = false := by
      change ¬ ((x.1, (8 : Fin 14)) ∈ _) ↔ _
      rw [hm8, Bool.not_eq_true]
    have hrew :
        (if x.2.val = 3 ∧ (x.1, (⟨5, by decide⟩ : Fin 14)) ∉
            (cycleGraph 3 □ pathGraph 14).broadcastRange (c3SingleTwoG r₀ j₀) then 2
          else if x.2.val = 14 - 4 ∧ (x.1, (⟨14 - 6, by decide⟩ : Fin 14)) ∉
              (cycleGraph 3 □ pathGraph 14).broadcastRange (c3SingleTwoG r₀ j₀) then 2
          else c3SingleTwoG r₀ j₀ x) =
        (if x.2.val = 3 ∧
            cyc3Path14RangeDec (c3SingleTwoG r₀ j₀) (x.1, 5) = false then 2
          else if x.2.val = 10 ∧
              cyc3Path14RangeDec (c3SingleTwoG r₀ j₀) (x.1, 8) = false then 2
          else c3SingleTwoG r₀ j₀ x) := by
      simp only [h5, h8]
    rw [hrew]
    dsimp [isSeven]
    rcases hj₀ with rfl | rfl <;> fin_cases r₀ <;> revert x <;> decide
  rw [hg'_eq]
  have hcost_g' : broadcastCost (c3NecExtG r₀ isSeven) = 6 := by
    rw [broadcastCost_def]
    dsimp [isSeven]
    rcases hj₀ with rfl | rfl <;> fin_cases r₀ <;> decide
  have hcolCount : ∀ j : Fin 14,
      colRangeCount ((cycleGraph 3 □ pathGraph 14).broadcastRange (c3NecExtG r₀ isSeven)) j =
        c3NecColCnt r₀ isSeven j := by
    intro j
    let instDec : DecidablePred
        (· ∈ (cycleGraph 3 □ pathGraph 14).broadcastRange (c3NecExtG r₀ isSeven)) :=
      fun y ↦ decidable_of_iff (cyc3Path14RangeDec (c3NecExtG r₀ isSeven) y = true)
        (mem_broadcastRange_cyc3Path14 _ y).symm
    rw [@colRangeCount_eq_card_filter _ _ _ _ instDec]
    have hfilt :
        @Finset.filter (Fin 3)
          (fun v ↦ (v, j) ∈ (cycleGraph 3 □ pathGraph 14).broadcastRange (c3NecExtG r₀ isSeven))
          (fun v ↦ instDec (v, j)) Finset.univ =
        Finset.univ.filter
          (fun v : Fin 3 ↦ cyc3Path14RangeDec (c3NecExtG r₀ isSeven) (v, j) = true) :=
      Finset.filter_congr fun v _ ↦ mem_broadcastRange_cyc3Path14 _ (v, j)
    rw [hfilt]
    dsimp [isSeven]
    rcases hj₀ with rfl | rfl <;> fin_cases r₀ <;> revert j <;> decide
  let L : List (Fin 14) :=
    if isSeven then [2, 3, 4, 5, 6, 7, 8, 1, 9] else [5, 6, 7, 8, 9, 10, 11, 12, 4]
  have hsorted :
      sortedRangeCols ((cycleGraph 3 □ pathGraph 14).broadcastRange (c3NecExtG r₀ isSeven)) =
        L := by
    refine sortedRangeCols_eq_of_perm_of_pairwise hcolCount ?_ ?_
    · dsimp [L, isSeven]; rcases hj₀ with rfl | rfl <;> fin_cases r₀ <;> decide
    · dsimp [L, isSeven]; rcases hj₀ with rfl | rfl <;> fin_cases r₀ <;> decide
  have hlen : 6 ≤ (sortedRangeCols
      ((cycleGraph 3 □ pathGraph 14).broadcastRange (c3NecExtG r₀ isSeven))).length := by
    rw [hsorted]; dsimp [L, isSeven]; rcases hj₀ with rfl | rfl <;> decide
  let S : Finset (Fin 14) :=
    if isSeven then {2, 3, 4, 5, 6, 7} else {5, 6, 7, 8, 9, 10}
  have hS_eq :
      ((sortedRangeCols
        ((cycleGraph 3 □ pathGraph 14).broadcastRange (c3NecExtG r₀ isSeven))).take 6).toFinset =
        S := by
    rw [hsorted]; dsimp [L, S, isSeven]; rcases hj₀ with rfl | rfl <;> decide
  have hlim_h : IsLimitedBroadcast 2 (c3CompH r₀ isSeven) := by
    rw [isLimitedBroadcast_iff]; dsimp [isSeven]
    rcases hj₀ with rfl | rfl <;> fin_cases r₀ <;> decide
  have hcost_h : broadcastCost (c3CompH r₀ isSeven) = 2 := by
    rw [broadcastCost_def]; dsimp [isSeven]
    rcases hj₀ with rfl | rfl <;> fin_cases r₀ <;> decide
  have hdom_h : (cycleGraph 3 □ pathGraph 8).BroadcastDominates (c3CompH r₀ isSeven)
      (deleteStripColsSet S
        ((cycleGraph 3 □ pathGraph 14).broadcastRange (c3NecExtG r₀ isSeven))) := by
    rw [broadcastDominates_iff]
    rintro y hy
    rw [mem_deleteStripColsSet] at hy
    rcases hy with ⟨j, hjS, hjIdx, hjR⟩
    rw [mem_broadcastRange_cyc3Path14] at hjR
    have hcov : ∀ (y : Fin 3 × Fin 8) (j : Fin 14),
        j ∉ S →
        stripRetainedIndex S j = y.2.val →
        cyc3Path14RangeDec (c3NecExtG r₀ isSeven) (y.1, j) = true →
        ∃ u : Fin 3 × Fin 8, 0 < c3CompH r₀ isSeven u ∧
          (if u.1 = y.1 then 0 else 1) +
            Int.natAbs ((u.2.val : ℤ) - (y.2.val : ℤ)) ≤ c3CompH r₀ isSeven u := by
      simp_rw [stripRetainedIndex_def]
      dsimp [S, isSeven]
      rcases hj₀ with rfl | rfl <;> fin_cases r₀ <;> decide
    obtain ⟨u, hu_pos, hu_dist⟩ := hcov y j hjS hjIdx hjR
    refine ⟨u, broadcastHears_iff.mpr ⟨hu_pos, ?_⟩⟩
    rw [edist_boxProd, edist_cycleGraph_three, edist_pathGraph]
    split_ifs at hu_dist ⊢ <;> exact_mod_cast hu_dist
  refine gridInductiveArgument_iff.mpr ⟨6, by decide, hlen, c3CompH r₀ isSeven, hlim_h, ?_, ?_⟩
  · simpa [hS_eq] using hdom_h
  · rw [hcost_g', hcost_h, boundStepMax_div_three_six]; norm_num

private lemma cycleGraph_three_adj_of_ne {a b : Fin 3} (hab : a ≠ b) :
    (cycleGraph 3).Adj a b := by
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide

private lemma pathGraph_fourteen_adj_six_seven {a b : Fin 14} (hab : a ≠ b)
    (ha : a = 6 ∨ a = 7) (hb : b = 6 ∨ b = 7) :
    (pathGraph 14).Adj a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact (hab rfl).elim | decide

/-- Non-vacuous instantiation of `le_limitedBroadcastDomNum_of_gridProvedLowerBound` on
`cycleGraph 3` with `k = 14`, `n₀ = 17`, `B n = (n + 2) / 3`, and `t = 2`: here
`s = (cycleGraph 3 □ pathGraph 2).limitedBroadcastDomNum 2 = 2 ≤ t = 2`, so `GridProvedLowerBound`
certifies all `171` core sub-broadcasts of cost `2` via `GridDoesNotDominate`,
`GridForbiddenBroadcast`, and `GridNecessaryBroadcast`. -/
theorem cycleGraph_three_div_three_le_limitedBroadcastDomNum :
    let B : ℕ → ℕ := fun n ↦ (n + 2) / 3
    let s : ℕ := (cycleGraph 3 □ pathGraph (14 - 12)).limitedBroadcastDomNum 2
    let t : ℕ := 2
    s = 2 ∧
      s ≤ t ∧
      (∀ n, 3 ≤ n → n < 17 → B n ≤ (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2) ∧
      IsGreatest {ℓ : ℕ | ∃ n ≥ 17, n * ℓ < (14 - 8) * B n} t ∧
      GridProvedLowerBound (cycleGraph 3) 14 s t (boundStepMax B 17) ∧
      (∀ n, 3 ≤ n → B n ≤ (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2) := by
  let B : ℕ → ℕ := fun n ↦ (n + 2) / 3
  have hs2 : (cycleGraph 3 □ pathGraph (14 - 12)).limitedBroadcastDomNum 2 = 2 :=
    limitedBroadcastDomNum_cycleGraph_three_box_pathGraph_two
  have hbase : ∀ n, 3 ≤ n → n < 17 →
      B n ≤ (cycleGraph 3 □ cycleGraph n).limitedBroadcastDomNum 2 :=
    fun n hn3 _ ↦ div_three_le_cycleGraph_three_box_cycleGraph hn3
  have ht : IsGreatest {ℓ : ℕ | ∃ n ≥ 17, n * ℓ < (14 - 8) * B n} 2 := by
    refine ⟨⟨19, by decide, by decide⟩, fun ℓ ⟨n, hn17, hlt⟩ ↦ ?_⟩
    by_contra hgt
    have h3 : 3 ≤ ℓ := by omega
    have hmul : n * 3 ≤ n * ℓ := Nat.mul_le_mul_left n h3
    dsimp [B] at hlt
    omega
  have hproved : GridProvedLowerBound (cycleGraph 3) 14
      ((cycleGraph 3 □ pathGraph (14 - 12)).limitedBroadcastDomNum 2) 2
      (boundStepMax B 17) := by
    rw [hs2, gridProvedLowerBound_iff]
    intro g hg_lim hg_supp hs_le hle_t
    have hcost : ∑ x : Fin 3 × Fin 14, g x = 2 := by
      rw [← broadcastCost_def]; omega
    have hg_le2 : ∀ x, g x ≤ 2 := isLimitedBroadcast_iff.mp hg_lim
    by_cases hex2 : ∃ u₀ : Fin 3 × Fin 14, g u₀ = 2
    · obtain ⟨u₀, hu₀⟩ := hex2
      have hother0 : ∀ x : Fin 3 × Fin 14, x ≠ u₀ → g x = 0 := by
        intro x hne
        have hpair : g u₀ + g x ≤ 2 := by
          calc g u₀ + g x
              = ∑ z ∈ ({u₀, x} : Finset (Fin 3 × Fin 14)), g z := (Finset.sum_pair hne.symm).symm
            _ ≤ ∑ z : Fin 3 × Fin 14, g z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ = 2 := hcost
        omega
      by_cases hj67 : u₀.2 = 6 ∨ u₀.2 = 7
      · have hg_eq : g = c3SingleTwoG u₀.1 u₀.2 := by
          funext x
          dsimp [c3SingleTwoG]
          by_cases hx : x = u₀
          · subst x; simp [hu₀]
          · have hx' : x ≠ (u₀.1, u₀.2) := hx
            simp [hx', hother0 x hx]
        rw [hg_eq]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (singleTwo_gridNecessaryBroadcast u₀.1 u₀.2 hj67)))))
      · left
        rw [gridDoesNotDominate_iff, broadcastDominates_iff]
        push Not
        have hu₀_core := mem_gridCoreCols.mp (hg_supp u₀ (by omega))
        let j₁ : Fin 14 := if u₀.2.val ≤ 5 then 7 else 6
        let r₁ : Fin 3 := u₀.1 + 1
        refine ⟨(r₁, j₁), ?_, fun u hu ↦ ?_⟩
        · rw [mem_gridInnerCols]
          dsimp [j₁]; split_ifs <;> decide
        · rw [broadcastHears_iff] at hu
          have hu_eq : u = u₀ := by
            by_contra hne
            have := hother0 u hne; omega
          subst u
          have hr_ne : u₀.1 ≠ r₁ := by
            have h : ∀ r : Fin 3, r ≠ r + 1 := by decide
            exact h u₀.1
          have hj_gap : 2 ≤ Int.natAbs ((u₀.2.val : ℤ) - (j₁.val : ℤ)) := by
            have hne6 : u₀.2.val ≠ 6 := fun h ↦ hj67 (Or.inl (Fin.ext h))
            have hne7 : u₀.2.val ≠ 7 := fun h ↦ hj67 (Or.inr (Fin.ext h))
            dsimp [j₁]
            split_ifs with hle5
            · change 2 ≤ Int.natAbs ((u₀.2.val : ℤ) - 7); omega
            · change 2 ≤ Int.natAbs ((u₀.2.val : ℤ) - 6); omega
          have hdist : (3 : ℕ∞) ≤ (cycleGraph 3 □ pathGraph 14).edist u₀ (r₁, j₁) := by
            rw [edist_boxProd, edist_cycleGraph_three]
            simp only [hr_ne, ↓reduceIte, edist_pathGraph]
            exact_mod_cast (by omega : 3 ≤ 1 + Int.natAbs ((u₀.2.val : ℤ) - (j₁.val : ℤ)))
          have hbad : (3 : ℕ∞) ≤ 2 := hdist.trans (hu.2.trans (by simp [hu₀]))
          exact absurd hbad (by decide)
    · push Not at hex2
      have hg_le1 : ∀ x, g x ≤ 1 := fun x ↦ by have := hg_le2 x; have := hex2 x; omega
      have hex_pos1 : ∃ u₁ : Fin 3 × Fin 14, 0 < g u₁ := by
        by_contra hall0
        push Not at hall0
        have hsum0 : ∑ x : Fin 3 × Fin 14, g x = 0 :=
          Finset.sum_eq_zero fun x _ ↦ Nat.le_zero.mp (hall0 x)
        omega
      obtain ⟨u₁, hu₁_pos⟩ := hex_pos1
      have hu₁ : g u₁ = 1 := by have := hg_le1 u₁; omega
      have herase1 : ∑ x ∈ (Finset.univ : Finset (Fin 3 × Fin 14)).erase u₁, g x = 1 := by
        have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin 3 × Fin 14)) g
          (Finset.mem_univ u₁)
        omega
      have hex_pos2 : ∃ u₂ ∈ (Finset.univ : Finset (Fin 3 × Fin 14)).erase u₁, 0 < g u₂ := by
        by_contra hall0
        push Not at hall0
        have hsum0 : ∑ x ∈ (Finset.univ : Finset (Fin 3 × Fin 14)).erase u₁, g x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ Nat.le_zero.mp (hall0 x hx)
        omega
      obtain ⟨u₂, hu₂_mem, hu₂_pos⟩ := hex_pos2
      have hu₂_ne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_mem).1
      have hu₂ : g u₂ = 1 := by have := hg_le1 u₂; omega
      have hother0 : ∀ x : Fin 3 × Fin 14, x ≠ u₁ → x ≠ u₂ → g x = 0 := by
        intro x hx₁ hx₂
        have hle := Finset.add_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hu₂_ne, Finset.mem_univ u₂⟩)
          (Finset.mem_erase.mpr ⟨hx₁, Finset.mem_univ x⟩) hx₂.symm
        omega
      by_cases hboth : (u₁.2 = 6 ∨ u₁.2 = 7) ∧ (u₂.2 = 6 ∨ u₂.2 = 7)
      · right; left
        rw [gridForbiddenBroadcast_iff]
        by_cases hr_eq : u₁.1 = u₂.1
        · have hc_ne : u₁.2 ≠ u₂.2 := fun hc ↦ hu₂_ne (Prod.ext hr_eq hc).symm
          have hadj : (cycleGraph 3 □ pathGraph 14).Adj u₁ u₂ :=
            boxProd_adj.mpr (Or.inr ⟨pathGraph_fourteen_adj_six_seven hc_ne hboth.1 hboth.2,
              hr_eq⟩)
          exact Or.inr (Or.inr ⟨u₁, u₂, hadj, hu₁, hu₂⟩)
        · by_cases hc_eq : u₁.2 = u₂.2
          · have hadj : (cycleGraph 3 □ pathGraph 14).Adj u₁ u₂ :=
              boxProd_adj.mpr (Or.inl ⟨cycleGraph_three_adj_of_ne hr_eq, hc_eq⟩)
            exact Or.inr (Or.inr ⟨u₁, u₂, hadj, hu₁, hu₂⟩)
          · let w : Fin 3 × Fin 14 := (u₁.1, u₂.2)
            have hwu₁ : (cycleGraph 3 □ pathGraph 14).Adj w u₁ :=
              boxProd_adj.mpr (Or.inr
                ⟨pathGraph_fourteen_adj_six_seven (Ne.symm hc_eq) hboth.2 hboth.1, rfl⟩)
            have hwu₂ : (cycleGraph 3 □ pathGraph 14).Adj w u₂ :=
              boxProd_adj.mpr (Or.inl ⟨cycleGraph_three_adj_of_ne hr_eq, rfl⟩)
            exact Or.inr (Or.inl ⟨u₁, w, u₂, hu₂_ne.symm, hwu₁, hwu₂, hu₁, hu₂⟩)
      · left
        rw [gridDoesNotDominate_iff, broadcastDominates_iff]
        push Not
        let j₁ : Fin 14 :=
          if u₁.2 = 6 ∨ u₁.2 = 7 then (if u₁.2 = 6 then 7 else 6)
          else (if u₂.2 = 6 then 7 else 6)
        have hj₁_67 : j₁ = 6 ∨ j₁ = 7 := by
          dsimp [j₁]; split_ifs <;> simp
        have hu₁_j : u₁.2 ≠ j₁ := by
          dsimp [j₁]
          split_ifs with h1 h16 h26
          · rw [h16]; decide
          · rcases h1 with h6 | h7
            · exact (h16 h6).elim
            · rw [h7]; decide
          · intro heq; exact h1 (Or.inr heq)
          · intro heq; exact h1 (Or.inl heq)
        have hu₂_j : u₂.2 ≠ j₁ := by
          dsimp [j₁]
          split_ifs with h1 h16 h26
          · intro heq; exact hboth ⟨h1, Or.inr heq⟩
          · intro heq; exact hboth ⟨h1, Or.inl heq⟩
          · rw [h26]; decide
          · intro heq; exact h26 heq
        have hex_r : ∀ a b : Fin 3, ∃ r : Fin 3, r ≠ a ∧ r ≠ b := by decide
        obtain ⟨r₁, hr₁_1, hr₁_2⟩ := hex_r u₁.1 u₂.1
        refine ⟨(r₁, j₁), ?_, fun u hu ↦ ?_⟩
        · rw [mem_gridInnerCols]; dsimp
          rcases hj₁_67 with hj6 | hj7
          · rw [hj6]; decide
          · rw [hj7]; decide
        · rw [broadcastHears_iff] at hu
          have hu_12 : u = u₁ ∨ u = u₂ := by
            by_contra hnot
            push Not at hnot
            have := hother0 u hnot.1 hnot.2; omega
          rcases hu_12 with hu_eq | hu_eq <;> subst u
          · have hgap : 1 ≤ Int.natAbs ((u₁.2.val : ℤ) - (j₁.val : ℤ)) := by
              have hne : u₁.2.val ≠ j₁.val := Fin.val_ne_of_ne hu₁_j
              omega
            have hdist : (2 : ℕ∞) ≤ (cycleGraph 3 □ pathGraph 14).edist u₁ (r₁, j₁) := by
              rw [edist_boxProd, edist_cycleGraph_three]
              have hne_r : u₁.1 ≠ r₁ := hr₁_1.symm
              simp only [hne_r, ↓reduceIte, edist_pathGraph]
              exact_mod_cast (by omega : 2 ≤ 1 + Int.natAbs ((u₁.2.val : ℤ) - (j₁.val : ℤ)))
            have hbad : (2 : ℕ∞) ≤ 1 := hdist.trans (hu.2.trans (by simp [hu₁]))
            exact absurd hbad (by decide)
          · have hgap : 1 ≤ Int.natAbs ((u₂.2.val : ℤ) - (j₁.val : ℤ)) := by
              have hne : u₂.2.val ≠ j₁.val := Fin.val_ne_of_ne hu₂_j
              omega
            have hdist : (2 : ℕ∞) ≤ (cycleGraph 3 □ pathGraph 14).edist u₂ (r₁, j₁) := by
              rw [edist_boxProd, edist_cycleGraph_three]
              have hne_r : u₂.1 ≠ r₁ := hr₁_2.symm
              simp only [hne_r, ↓reduceIte, edist_pathGraph]
              exact_mod_cast (by omega : 2 ≤ 1 + Int.natAbs ((u₂.2.val : ℤ) - (j₁.val : ℤ)))
            have hbad : (2 : ℕ∞) ≤ 1 := hdist.trans (hu.2.trans (by simp [hu₂]))
            exact absurd hbad (by decide)
  exact ⟨hs2, hs2.le, hbase, ht, hproved,
    le_limitedBroadcastDomNum_of_gridProvedLowerBound (cycleGraph 3) (k := 14) (n₀ := 17)
      (by decide) (by decide) hbase ht hproved⟩

end CycleGraphThreeInstantiation

end Papers.arxiv_2110_08943
