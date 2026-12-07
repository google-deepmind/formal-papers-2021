module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.ReductionAndTwoApprox
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Hungarian Algorithm on the Reduction Graph (`arXiv:2109.07524`, Section 3)

Formalizes Section 3 (`main.tex:498-555`):
* Feasible matchings (`IsTightMatching`, Equations (1)–(2)), augmentation net-cost `φ(P)`,
  and optimality of tight feasible perfect matchings (reusing
  `Cslib.Algorithms.Lean.MaxFlow.IsPerfectMatching.isMinCostPerfectMatching_of_tight` and
  `Cslib.Algorithms.Lean.MaxFlow.IsAugmentingPath`).
* The Hungarian search forest with cumulative dual offset `Δ` and frozen vertex weights `σ`
  (**Observation**, `main.tex:537-539`, and the equivalent `δ` formula at `main.tex:541`).
* The 3-component dynamic bichromatic closest-pair decomposition
  `𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)` over `E₀`, `E₁`, and `E₂ ∪ E₃` (`main.tex:547-554`).
* The full exact Hungarian algorithm on `I` returning an exact minimum-cost perfect matching
  (and hence exact minimum-cost many-to-many matching) in at most `n` searches and `n²`
  closest-pair steps, yielding **Theorem 1** (`thm:exact-perfect`, `main.tex:503-505`).

## Main results

* `isMinCostPerfectMatching_of_tightMatching`: feasible tight perfect matchings are optimal.
* `augNetCost_altCycle_nonneg`: feasible matchings admit no negative net-cost alternating cycle.
* `exactSearch_dual_offset_inv`: **Observation** (`main.tex:537-539`) on `y u = σR u + Δ` and
  `z v = σB v - Δ`.
* `exactSearch_delta_eq`: exact `δ` reduction (`main.tex:541`).
* `exactDS_min_eq`: exact 3-component minimum decomposition of `𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)`.
* `exactHungarian_correct`, `exactManyToMany_correct`, `thm_exact_perfect`: **Theorem 1**
  (`thm:exact-perfect`, `main.tex:503-505`).
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow

section FeasibilityAndNetCost

variable {L R : Type*}

/-- A matching `M` and dual potentials `(y, z)` are **feasible and tight** on `(G, c)`
(`main.tex:515-518`, Equations (1)–(2)). -/
def IsTightMatching (G : L × R → Bool) (c : L × R → ℝ)
    (y : L → ℝ) (z : R → ℝ) (M : Finset (L × R)) : Prop :=
  IsMatching G M ∧ IsFeasiblePotential G c y z ∧ ∀ e ∈ M, y e.1 + z e.2 = c e

theorem isTightMatching_iff {G : L × R → Bool} {c : L × R → ℝ}
    {y : L → ℝ} {z : R → ℝ} {M : Finset (L × R)} :
    IsTightMatching G c y z M ↔
      IsMatching G M ∧ IsFeasiblePotential G c y z ∧ ∀ e ∈ M, y e.1 + z e.2 = c e := by
  rfl

variable [DecidableEq L] [DecidableEq R]

/-- Net augmentation cost `φ(P) = ∑_{e ∈ P \ M} c(e) - ∑_{e ∈ P ∩ M} c(e)` (`main.tex:521`). -/
def augNetCost (c : L × R → ℝ) (M P : Finset (L × R)) : ℝ :=
  (∑ e ∈ P \ M, c e) - ∑ e ∈ P ∩ M, c e

/-- Augmenting `M` by symmetric difference with `P` changes total cost by `augNetCost c M P`
(`main.tex:523`). -/
theorem matchingCost_symmDiff (c : L × R → ℝ) (M P : Finset (L × R)) :
    matchingCost c (symmDiff M P) = matchingCost c M + augNetCost c M P := by
  have hdisj : Disjoint (M \ P) (P \ M) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hMsplit : M = (M \ P) ∪ (P ∩ M) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hMdisj : Disjoint (M \ P) (P ∩ M) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hMcost : matchingCost c M = (∑ e ∈ M \ P, c e) + ∑ e ∈ P ∩ M, c e := by
    rw [matchingCost]
    conv_lhs => rw [hMsplit]
    rw [Finset.sum_union hMdisj]
  rw [matchingCost, symmDiff_def, Finset.sum_union hdisj, augNetCost]
  linarith

/-- Any tight feasible perfect matching is a minimum-cost perfect matching (`main.tex:525`),
directly applying
`Cslib.Algorithms.Lean.MaxFlow.IsPerfectMatching.isMinCostPerfectMatching_of_tight`. -/
theorem isMinCostPerfectMatching_of_tightMatching [Fintype L] [Fintype R]
    {G : L × R → Bool} {c : L × R → ℝ} {y : L → ℝ} {z : R → ℝ} {M : Finset (L × R)}
    (hperf : IsPerfectMatching G M) (htight : IsTightMatching G c y z M) :
    IsMinCostPerfectMatching G c M :=
  hperf.isMinCostPerfectMatching_of_tight htight.2.1 htight.2.2

/-- An alternating cycle relative to `M` splits into non-matching edges `C_unm` and matching edges
`C_mat ⊆ M` that cover the same left and right vertex sets (`main.tex:525`). -/
def IsAlternatingCycle (G : L × R → Bool) (M C_unm C_mat : Finset (L × R)) : Prop :=
  IsMatching G C_unm ∧ C_mat ⊆ M ∧ Disjoint C_unm C_mat ∧
    matchedLeft C_unm = matchedLeft C_mat ∧ matchedRight C_unm = matchedRight C_mat

/-- Every feasible tight matching admits no negative net-cost alternating cycle (`main.tex:525`). -/
theorem augNetCost_altCycle_nonneg {G : L × R → Bool} {c : L × R → ℝ}
    {y : L → ℝ} {z : R → ℝ} {M C_unm C_mat : Finset (L × R)}
    (htight : IsTightMatching G c y z M)
    (hcyc : IsAlternatingCycle G M C_unm C_mat) :
    0 ≤ matchingCost c C_unm - matchingCost c C_mat := by
  obtain ⟨hM, hfeas, ht⟩ := htight
  obtain ⟨hCu, hCm_sub, _, hL, hR⟩ := hcyc
  have hCm : IsMatching G C_mat :=
    ⟨fun e he => hM.1 e (hCm_sub he),
      fun u v₁ v₂ h1 h2 => hM.2.1 u v₁ v₂ (hCm_sub h1) (hCm_sub h2),
      fun u₁ u₂ v h1 h2 => hM.2.2 u₁ u₂ v (hCm_sub h1) (hCm_sub h2)⟩
  have h1 : ∑ u ∈ matchedLeft C_unm, y u + ∑ v ∈ matchedRight C_unm, z v ≤ matchingCost c C_unm :=
    hCu.sum_matched_potential_le_cost hfeas
  have h2 : ∑ u ∈ matchedLeft C_mat, y u + ∑ v ∈ matchedRight C_mat, z v = matchingCost c C_mat :=
    (hCm.sum_matched_potential_eq_cost_iff hfeas).mpr fun e he => ht e (hCm_sub he)
  rw [hL, hR, h2] at h1
  linarith

end FeasibilityAndNetCost

section ExactSearch

variable {nS nT : ℕ}

/-- State of one Hungarian search on `reductionGraph nS nT` (`main.tex:529-541`), tracking:
* current dual potentials `(y, z)`,
* cumulative dual offset `Δ` and frozen vertex weights `(σR, σB)`,
* forest left set `R'` and non-forest right set `B'`,
* for each `u ∈ R'`, an alternating path `path u` of admissible non-matching edges from a free
  left root to `u` (empty when `u` is itself free). -/
structure ExactSearchState (nS nT : ℕ) where
  /-- Left dual potentials `y(u)`. -/
  y : LeftV nS nT → ℝ
  /-- Right dual potentials `z(v)`. -/
  z : RightV nS nT → ℝ
  /-- Cumulative dual adjustment offset `Δ` (`main.tex:533`). -/
  Δ : ℝ
  /-- Frozen left vertex weights `σ_u` (`main.tex:533`). -/
  σR : LeftV nS nT → ℝ
  /-- Frozen right vertex weights `σ_v` (`main.tex:533`). -/
  σB : RightV nS nT → ℝ
  /-- Left vertices currently in the alternating forest `ℱ`. -/
  R' : Finset (LeftV nS nT)
  /-- Right vertices NOT yet in the alternating forest `ℱ` (so `ℱ ∩ B = univ \ B'`). -/
  B' : Finset (RightV nS nT)
  /-- Alternating admissible path of non-matching edges from a free root to each `u ∈ R'`. -/
  path : LeftV nS nT → List (LeftV nS nT × RightV nS nT)

/-- Crossing edges `(u, v) ∈ E` with `u ∈ R'` and `v ∈ B'`. -/
def crossingEdges (nS nT : ℕ) (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT)) :
    Finset (LeftV nS nT × RightV nS nT) :=
  (R' ×ˢ B').filter fun e => reductionGraph nS nT e = true

theorem mem_crossingEdges {R' : Finset (LeftV nS nT)} {B' : Finset (RightV nS nT)}
    {e : LeftV nS nT × RightV nS nT} :
    e ∈ crossingEdges nS nT R' B' ↔
      e.1 ∈ R' ∧ e.2 ∈ B' ∧ reductionGraph nS nT e = true := by
  simp [crossingEdges, and_assoc]

/-- Alternating tree-path validity inside `(R', univ \ B')`: `p` is a chain of admissible edges
of `G` from a free root `r ∈ R'` to `u ∈ R'`, with all left endpoints in `R'` and all right
endpoints in `univ \ B'` (already in the forest). -/
def IsTreePath (c : LeftV nS nT × RightV nS nT → ℝ)
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (u : LeftV nS nT) (p : List (LeftV nS nT × RightV nS nT)) : Prop :=
  (∀ e ∈ p, reductionGraph nS nT e = true ∧ y e.1 + z e.2 = c e ∧ e.1 ∈ R' ∧ e.2 ∉ B') ∧
  (p.map Prod.fst).Nodup ∧
  (p.map Prod.snd).Nodup ∧
  p.IsChain (fun a b => (b.1, a.2) ∈ M) ∧
  (match p with
   | [] => u ∉ matchedLeft M
   | e₀ :: _ => e₀.1 ∉ matchedLeft M ∧ u ∉ p.map Prod.fst ∧
      ∃ el ∈ p.getLast?, (u, el.2) ∈ M)

/-- Full invariant maintained by every step of Hungarian search (`main.tex:529-541`). -/
structure ExactSearchInv (c : LeftV nS nT × RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) (st : ExactSearchState nS nT) : Prop where
  tight : IsTightMatching (reductionGraph nS nT) c st.y st.z M
  dual_R' : ∀ u ∈ st.R', st.y u = st.σR u + st.Δ
  dual_B_in : ∀ v, v ∉ st.B' → st.z v = st.σB v - st.Δ
  dual_B_out : ∀ v ∈ st.B', st.z v = st.σB v
  free_sub_R' : ∀ u, u ∉ matchedLeft M → u ∈ st.R'
  matched_R'_imp_B : ∀ u v, (u, v) ∈ M → u ∈ st.R' → v ∉ st.B'
  B_in_matched : ∀ v, v ∉ st.B' → ∃ u ∈ st.R', (u, v) ∈ M
  tree_paths : ∀ u ∈ st.R', IsTreePath c st.y st.z M st.R' st.B' u (st.path u)

/-- **Observation (`main.tex:537-539`)**: during Hungarian search, for every `u ∈ R'` the current
dual value satisfies `y(u) = σ_u + Δ`, for every `v ∈ ℱ ∩ B` (`v ∉ B'`) it satisfies
`z(v) = σ_v - Δ`, and for every `v ∈ B'` it remains `z(v) = σ_v`. -/
theorem exactSearch_dual_offset_inv {c : LeftV nS nT × RightV nS nT → ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : ExactSearchState nS nT}
    (hinv : ExactSearchInv c M st) :
    (∀ u ∈ st.R', st.y u = st.σR u + st.Δ) ∧
    (∀ v, v ∉ st.B' → st.z v = st.σB v - st.Δ) ∧
    (∀ v ∈ st.B', st.z v = st.σB v) :=
  ⟨hinv.dual_R', hinv.dual_B_in, hinv.dual_B_out⟩

/-- **Equation (`main.tex:541`)**: for every crossing edge `(u, v) ∈ E ∩ (R' × B')`, the current
reduced cost equals `(c(u, v) - σ_u - σ_v) - Δ`. -/
theorem exactSearch_slack_eq {c : LeftV nS nT × RightV nS nT → ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : ExactSearchState nS nT}
    (hinv : ExactSearchInv c M st)
    {u : LeftV nS nT} {v : RightV nS nT} (hu : u ∈ st.R') (hv : v ∈ st.B') :
    c (u, v) - st.y u - st.z v = (c (u, v) - st.σR u - st.σB v) - st.Δ := by
  rw [hinv.dual_R' u hu, hinv.dual_B_out v hv]
  ring

/-- **Equation (`main.tex:541`)** (minimum form): the minimum slack `δ` over crossing edges
equals the minimum adjusted weight `c(u, v) - σ_u - σ_v` minus `Δ`. -/
theorem exactSearch_delta_eq {c : LeftV nS nT × RightV nS nT → ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : ExactSearchState nS nT}
    (hinv : ExactSearchInv c M st)
    (hne : (crossingEdges nS nT st.R' st.B').Nonempty) :
    ((crossingEdges nS nT st.R' st.B').image
      (fun e => c e - st.y e.1 - st.z e.2)).min' (hne.image _) =
    ((crossingEdges nS nT st.R' st.B').image
      (fun e => c e - st.σR e.1 - st.σB e.2)).min' (hne.image _) - st.Δ := by
  classical
  apply le_antisymm
  · obtain ⟨e, hemem, heeq⟩ := Finset.mem_image.mp (Finset.min'_mem
      ((crossingEdges nS nT st.R' st.B').image (fun e => c e - st.σR e.1 - st.σB e.2))
      (hne.image _))
    have hmem := mem_crossingEdges.mp hemem
    have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem
      (fun e => c e - st.y e.1 - st.z e.2) hemem)
    have hslack := exactSearch_slack_eq hinv hmem.1 hmem.2.1
    linarith
  · rw [sub_le_iff_le_add]
    obtain ⟨e, hemem, heeq⟩ := Finset.mem_image.mp (Finset.min'_mem
      ((crossingEdges nS nT st.R' st.B').image (fun e => c e - st.y e.1 - st.z e.2))
      (hne.image _))
    have hmem := mem_crossingEdges.mp hemem
    have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem
      (fun e => c e - st.σR e.1 - st.σB e.2) hemem)
    have hslack := exactSearch_slack_eq hinv hmem.1 hmem.2.1
    linarith

/-- Whenever `M` is not yet perfect, `crossingEdges nS nT st.R' st.B'` is nonempty (by Hall /
pigeonhole against `copyPerfectMatching nS nT`). -/
theorem crossingEdges_nonempty_of_not_perfect {c : LeftV nS nT × RightV nS nT → ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : ExactSearchState nS nT}
    (hinv : ExactSearchInv c M st)
    (hcard : M.card < Fintype.card (LeftV nS nT)) :
    (crossingEdges nS nT st.R' st.B').Nonempty := by
  classical
  have hfree_ne : (Finset.univ \ matchedLeft M).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hle : Fintype.card (LeftV nS nT) ≤ (matchedLeft M).card := by
      simpa using Finset.card_le_card hemp
    rw [card_matchedLeft hinv.tight.1] at hle
    omega
  have hB_in_le : (Finset.univ \ st.B').card ≤ (st.R' ∩ matchedLeft M).card := by
    let f : RightV nS nT → LeftV nS nT := fun v =>
      if hv : v ∉ st.B' then (hinv.B_in_matched v hv).choose else hfree_ne.choose
    have hf_val : ∀ v (hv : v ∉ st.B'), f v = (hinv.B_in_matched v hv).choose := fun v hv => by
      simp [f, hv]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro v hv
      have hv' : v ∉ st.B' := (Finset.mem_sdiff.mp hv).2
      have hspec := (hinv.B_in_matched v hv').choose_spec
      rw [hf_val v hv']
      exact Finset.mem_inter.mpr ⟨hspec.1, mem_matchedLeft.mpr ⟨v, hspec.2⟩⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∉ st.B' := (Finset.mem_sdiff.mp hv₁).2
      have hv₂' : v₂ ∉ st.B' := (Finset.mem_sdiff.mp hv₂).2
      rw [hf_val v₁ hv₁', hf_val v₂ hv₂'] at heq
      have h1 := (hinv.B_in_matched v₁ hv₁').choose_spec.2
      have h2 := (hinv.B_in_matched v₂ hv₂').choose_spec.2
      rw [heq] at h1
      exact hinv.tight.1.2.1 _ v₁ v₂ h1 h2
  have hR'_gt : (Finset.univ \ st.B').card < st.R'.card := by
    have hdisj : Disjoint (Finset.univ \ matchedLeft M) (st.R' ∩ matchedLeft M) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_inter.mp hu2).2
    have hsub : (Finset.univ \ matchedLeft M) ∪ (st.R' ∩ matchedLeft M) ⊆ st.R' :=
      Finset.union_subset (fun u hu => hinv.free_sub_R' u (Finset.mem_sdiff.mp hu).2)
        Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hpos : 0 < (Finset.univ \ matchedLeft M).card := hfree_ne.card_pos
    omega
  let φ : LeftV nS nT → RightV nS nT
    | Sum.inl u => Sum.inr u
    | Sum.inr v => Sum.inl v
  have hφ_inj : Function.Injective φ := by
    rintro (u₁ | v₁) (u₂ | v₂) h <;> cases h <;> rfl
  have hφ_edge : ∀ u, reductionGraph nS nT (u, φ u) = true := by
    rintro (u | v) <;> simp [φ]
  by_contra hemp
  have hsub : st.R'.image φ ⊆ Finset.univ \ st.B' := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB => ?_⟩
    exact hemp ⟨(u, φ u), mem_crossingEdges.mpr ⟨hu, hB, hφ_edge u⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hφ_inj] at hle
  omega

/-- Initial state of a Hungarian search from `(M, y, z)` (`main.tex:529, 533`). -/
def exactSearchInit (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : ExactSearchState nS nT where
  y := y
  z := z
  Δ := 0
  σR := y
  σB := z
  R' := Finset.univ \ matchedLeft M
  B' := Finset.univ
  path := fun _ => []

@[simp] theorem exactSearchInit_y (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : (exactSearchInit y z M).y = y := by rfl
@[simp] theorem exactSearchInit_z (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : (exactSearchInit y z M).z = z := by rfl
@[simp] theorem exactSearchInit_Δ (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : (exactSearchInit y z M).Δ = 0 := by rfl
@[simp] theorem exactSearchInit_σR (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : (exactSearchInit y z M).σR = y := by rfl
@[simp] theorem exactSearchInit_σB (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) : (exactSearchInit y z M).σB = z := by rfl
@[simp] theorem exactSearchInit_R' (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    (exactSearchInit y z M).R' = Finset.univ \ matchedLeft M := by rfl
@[simp] theorem exactSearchInit_B' (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    (exactSearchInit y z M).B' = Finset.univ := by rfl

theorem exactSearchInit_inv {c : LeftV nS nT × RightV nS nT → ℝ}
    {y : LeftV nS nT → ℝ} {z : RightV nS nT → ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (htight : IsTightMatching (reductionGraph nS nT) c y z M) :
    ExactSearchInv c M (exactSearchInit y z M) where
  tight := htight
  dual_R' u _ := by simp [exactSearchInit]
  dual_B_in v hv := absurd (Finset.mem_univ v) hv
  dual_B_out v _ := rfl
  free_sub_R' u hu := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
  matched_R'_imp_B u v huv hu :=
    absurd (mem_matchedLeft.mpr ⟨v, huv⟩) (Finset.mem_sdiff.mp hu).2
  B_in_matched v hv := absurd (Finset.mem_univ v) hv
  tree_paths u hu := by
    refine ⟨by simp [exactSearchInit], by simp [exactSearchInit],
      by simp [exactSearchInit], by simp [exactSearchInit], ?_⟩
    exact (Finset.mem_sdiff.mp hu).2

/-- Dual adjustment step (`main.tex:531, 533`): raise `y u` by `δ` on `R'`, lower `z v` by `δ`
on `univ \ B'`, and increase `Δ` by `δ`. -/
def exactSearchDualAdjust (st : ExactSearchState nS nT) (δ : ℝ) : ExactSearchState nS nT where
  y u := if u ∈ st.R' then st.y u + δ else st.y u
  z v := if v ∉ st.B' then st.z v - δ else st.z v
  Δ := st.Δ + δ
  σR := st.σR
  σB := st.σB
  R' := st.R'
  B' := st.B'
  path := st.path

@[simp] theorem exactSearchDualAdjust_y (st : ExactSearchState nS nT) (δ : ℝ) (u : LeftV nS nT) :
    (exactSearchDualAdjust st δ).y u = if u ∈ st.R' then st.y u + δ else st.y u := by rfl
@[simp] theorem exactSearchDualAdjust_z (st : ExactSearchState nS nT) (δ : ℝ) (v : RightV nS nT) :
    (exactSearchDualAdjust st δ).z v = if v ∉ st.B' then st.z v - δ else st.z v := by rfl
@[simp] theorem exactSearchDualAdjust_Δ (st : ExactSearchState nS nT) (δ : ℝ) :
    (exactSearchDualAdjust st δ).Δ = st.Δ + δ := by rfl
@[simp] theorem exactSearchDualAdjust_σR (st : ExactSearchState nS nT) (δ : ℝ) :
    (exactSearchDualAdjust st δ).σR = st.σR := by rfl
@[simp] theorem exactSearchDualAdjust_σB (st : ExactSearchState nS nT) (δ : ℝ) :
    (exactSearchDualAdjust st δ).σB = st.σB := by rfl
@[simp] theorem exactSearchDualAdjust_R' (st : ExactSearchState nS nT) (δ : ℝ) :
    (exactSearchDualAdjust st δ).R' = st.R' := by rfl
@[simp] theorem exactSearchDualAdjust_B' (st : ExactSearchState nS nT) (δ : ℝ) :
    (exactSearchDualAdjust st δ).B' = st.B' := by rfl
@[simp] theorem exactSearchDualAdjust_path (st : ExactSearchState nS nT) (δ : ℝ) :
    (exactSearchDualAdjust st δ).path = st.path := by rfl

theorem exactSearchDualAdjust_inv {c : LeftV nS nT × RightV nS nT → ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : ExactSearchState nS nT}
    (hinv : ExactSearchInv c M st) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hδ_le : ∀ e ∈ crossingEdges nS nT st.R' st.B', δ ≤ c e - st.y e.1 - st.z e.2) :
    ExactSearchInv c M (exactSearchDualAdjust st δ) := by
  refine ⟨⟨hinv.tight.1, ?_, ?_⟩, ?_, ?_, ?_, hinv.free_sub_R', hinv.matched_R'_imp_B,
    hinv.B_in_matched, ?_⟩
  · intro u v hG
    by_cases hu : u ∈ st.R' <;> by_cases hv : v ∈ st.B'
    · simp only [exactSearchDualAdjust, hu, hv, not_true_eq_false, ↓reduceIte]
      have hcross := hδ_le (u, v) (mem_crossingEdges.mpr ⟨hu, hv, hG⟩)
      linarith
    · simp only [exactSearchDualAdjust, hu, hv, not_false_eq_true, ↓reduceIte]
      linarith [hinv.tight.2.1 u v hG]
    · simp only [exactSearchDualAdjust, hu, hv, not_true_eq_false, ↓reduceIte]
      exact hinv.tight.2.1 u v hG
    · simp only [exactSearchDualAdjust, hu, hv, not_false_eq_true, ↓reduceIte]
      linarith [hinv.tight.2.1 u v hG]
  · intro e he
    by_cases hu : e.1 ∈ st.R'
    · have hv : e.2 ∉ st.B' := hinv.matched_R'_imp_B e.1 e.2 he hu
      simp only [exactSearchDualAdjust, hu, hv, not_false_eq_true, ↓reduceIte]
      linarith [hinv.tight.2.2 e he]
    · have hv : e.2 ∈ st.B' := by
        by_contra hvn
        obtain ⟨u', hu'R, hu'M⟩ := hinv.B_in_matched e.2 hvn
        exact hu ((hinv.tight.1.2.2 u' e.1 e.2 hu'M he) ▸ hu'R)
      simp only [exactSearchDualAdjust, hu, hv, not_true_eq_false, ↓reduceIte]
      exact hinv.tight.2.2 e he
  · intro u hu
    change u ∈ st.R' at hu
    simp only [exactSearchDualAdjust, hu, ↓reduceIte]
    linarith [hinv.dual_R' u hu]
  · intro v hv
    change v ∉ st.B' at hv
    simp only [exactSearchDualAdjust, hv, not_false_eq_true, ↓reduceIte]
    linarith [hinv.dual_B_in v hv]
  · intro v hv
    change v ∈ st.B' at hv
    simp only [exactSearchDualAdjust, hv, not_true_eq_false, ↓reduceIte]
    exact hinv.dual_B_out v hv
  · intro u hu
    obtain ⟨hedges, hnodL, hnodR, hchain, hrest⟩ := hinv.tree_paths u hu
    refine ⟨fun e he => ?_, hnodL, hnodR, hchain, hrest⟩
    obtain ⟨hG, hadm, heR, heB⟩ := hedges e he
    refine ⟨hG, ?_, heR, heB⟩
    simp only [exactSearchDualAdjust, heR, heB, not_false_eq_true, ↓reduceIte]
    linarith

/-- Forest extension step (`main.tex:529, 533`): given an admissible crossing edge `(u, v)` where
`v ∈ B'` is matched to `u'`, add `u'` to `R'`, remove `v` from `B'`, freeze `σR u' = y u' - Δ`
and `σB v = z v + Δ`, and set `path u' = path u ++ [(u, v)]`. -/
def exactSearchExtend (st : ExactSearchState nS nT)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) : ExactSearchState nS nT where
  y := st.y
  z := st.z
  Δ := st.Δ
  σR x := if x = u' then st.y u' - st.Δ else st.σR x
  σB w := if w = v then st.z v + st.Δ else st.σB w
  R' := insert u' st.R'
  B' := st.B'.erase v
  path x := if x = u' then st.path u ++ [(u, v)] else st.path x

@[simp] theorem exactSearchExtend_y (st : ExactSearchState nS nT)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) :
    (exactSearchExtend st u v u').y = st.y := by rfl
@[simp] theorem exactSearchExtend_z (st : ExactSearchState nS nT)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) :
    (exactSearchExtend st u v u').z = st.z := by rfl
@[simp] theorem exactSearchExtend_Δ (st : ExactSearchState nS nT)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) :
    (exactSearchExtend st u v u').Δ = st.Δ := by rfl
@[simp] theorem exactSearchExtend_σR (st : ExactSearchState nS nT)
    (u : LeftV nS nT) (v : RightV nS nT) (u' x : LeftV nS nT) :
    (exactSearchExtend st u v u').σR x = if x = u' then st.y u' - st.Δ else st.σR x := by rfl
@[simp] theorem exactSearchExtend_σB (st : ExactSearchState nS nT)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) (w : RightV nS nT) :
    (exactSearchExtend st u v u').σB w = if w = v then st.z v + st.Δ else st.σB w := by rfl
@[simp] theorem exactSearchExtend_R' (st : ExactSearchState nS nT)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) :
    (exactSearchExtend st u v u').R' = insert u' st.R' := by rfl
@[simp] theorem exactSearchExtend_B' (st : ExactSearchState nS nT)
    (u : LeftV nS nT) (v : RightV nS nT) (u' : LeftV nS nT) :
    (exactSearchExtend st u v u').B' = st.B'.erase v := by rfl

private theorem isChain_append_singleton {α : Type*} {r : α → α → Prop}
    {l : List α} {x : α} (hl : l.IsChain r)
    (hlast : ∀ a ∈ l.getLast?, r a x) :
    (l ++ [x]).IsChain r := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      exact hlast a rfl
    | cons b t' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      rw [List.isChain_cons_cons] at hl
      refine ⟨hl.1, ?_⟩
      have hrec := ih hl.2 fun c hc => hlast c (by simpa only [List.getLast?_cons_cons] using hc)
      simpa only [List.cons_append] using hrec

theorem exactSearchExtend_inv {c : LeftV nS nT × RightV nS nT → ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : ExactSearchState nS nT}
    (hinv : ExactSearchInv c M st)
    {u u' : LeftV nS nT} {v : RightV nS nT}
    (hu : u ∈ st.R') (hv : v ∈ st.B')
    (hG : reductionGraph nS nT (u, v) = true) (hadm : st.y u + st.z v = c (u, v))
    (hmat : (u', v) ∈ M) :
    ExactSearchInv c M (exactSearchExtend st u v u') := by
  have hu'_not : u' ∉ st.R' := fun hu'R => hinv.matched_R'_imp_B u' v hmat hu'R hv
  refine ⟨hinv.tight, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [exactSearchExtend, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · simp
    · have hne : x ≠ u' := fun h => hu'_not (h ▸ hx)
      simp only [hne, ↓reduceIte]
      exact hinv.dual_R' x hx
  · intro w hw
    simp only [exactSearchExtend, Finset.mem_erase, not_and] at hw ⊢
    by_cases hwv : w = v
    · subst hwv; simp
    · simp only [hwv, ↓reduceIte]
      exact hinv.dual_B_in w (hw hwv)
  · intro w hw
    simp only [exactSearchExtend, Finset.mem_erase] at hw ⊢
    simp only [hw.1, ↓reduceIte]
    exact hinv.dual_B_out w hw.2
  · intro x hx
    exact Finset.mem_insert_of_mem (hinv.free_sub_R' x hx)
  · intro x w hxw hx
    simp only [exactSearchExtend, Finset.mem_insert, Finset.mem_erase, not_and] at hx ⊢
    rcases hx with hxu | hx
    · subst hxu
      intro hne
      exact absurd (hinv.tight.1.2.1 x w v hxw hmat) hne
    · intro _
      exact hinv.matched_R'_imp_B x w hxw hx
  · intro w hw
    simp only [exactSearchExtend, Finset.mem_erase, not_and] at hw ⊢
    by_cases hwv : w = v
    · subst hwv
      exact ⟨u', Finset.mem_insert_self _ _, hmat⟩
    · obtain ⟨x, hxR, hxw⟩ := hinv.B_in_matched w (hw hwv)
      exact ⟨x, Finset.mem_insert_of_mem hxR, hxw⟩
  · intro x hx
    simp only [exactSearchExtend, Finset.mem_insert] at hx ⊢
    rcases hx with hxu | hx
    · subst hxu
      simp only [↓reduceIte]
      obtain ⟨hedges, hnodL, hnodR, hchain, hrest⟩ := hinv.tree_paths u hu
      have hu_not_fst : u ∉ (st.path u).map Prod.fst := by
        cases hp : st.path u with
        | nil => simp
        | cons e₀ t =>
          rw [hp] at hrest
          exact hrest.2.1
      have hv_not_snd : v ∉ (st.path u).map Prod.snd := by
        intro hvmem
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hvmem
        exact (hedges e he).2.2.2 hv
      have hu'_not_fst : x ∉ (st.path u).map Prod.fst := by
        intro hu'mem
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu'mem
        exact hu'_not (hedges e he).2.2.1
      have hu'_ne_u : x ≠ u := fun h => hu'_not (h ▸ hu)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨hGe, hadme, heR, heB⟩ := hedges e he
          exact ⟨hGe, hadme, Finset.mem_insert_of_mem heR, fun h => heB (Finset.mem_erase.mp h).2⟩
        · rw [List.mem_singleton.mp he]
          exact ⟨hG, hadm, Finset.mem_insert_of_mem hu, fun h => (Finset.mem_erase.mp h).1 rfl⟩
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnodL, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq
        dsimp only at heq
        exact hu_not_fst (heq ▸ ha)
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnodR, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq
        dsimp only at heq
        exact hv_not_snd (heq ▸ ha)
      · refine isChain_append_singleton hchain fun a ha => ?_
        cases hp : st.path u with
        | nil => simp [hp] at ha
        | cons e₀ t =>
          rw [hp] at hrest ha
          obtain ⟨el, hel, hmat_el⟩ := hrest.2.2
          have : a = el := Option.some.inj (ha.symm.trans hel)
          exact this ▸ hmat_el
      · cases hp : st.path u with
        | nil =>
          rw [hp] at hrest
          refine ⟨hrest, ?_, (u, v), by simp, hmat⟩
          simpa using hu'_ne_u
        | cons e₀ t =>
          rw [hp] at hrest hu'_not_fst
          refine ⟨hrest.1, ?_, (u, v), ?_, hmat⟩
          · simp only [List.cons_append, List.map_cons, List.map_append,
              List.mem_cons, List.mem_append, not_or]
            have hmem : x ∉ e₀.1 :: t.map Prod.fst := by simpa using hu'_not_fst
            simp only [List.mem_cons, not_or] at hmem
            exact ⟨hmem.1, ⟨hmem.2, by simpa using hu'_ne_u⟩⟩
          · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            simp
    · have hne : x ≠ u' := fun h => hu'_not (h ▸ hx)
      simp only [hne, ↓reduceIte]
      obtain ⟨hedges, hnodL, hnodR, hchain, hrest⟩ := hinv.tree_paths x hx
      refine ⟨fun e he => ?_, hnodL, hnodR, hchain, hrest⟩
      obtain ⟨hGe, hadme, heR, heB⟩ := hedges e he
      exact ⟨hGe, hadme, Finset.mem_insert_of_mem heR, fun h => heB (Finset.mem_erase.mp h).2⟩

/-- When an admissible crossing edge `(u, v)` hits a **free** right vertex `v ∈ B'`, appending
`(u, v)` to `st.path u` produces a valid admissible augmenting path (`IsAugmentingPath`), and
augmenting `M` along it preserves `IsTightMatching` while strictly increasing `M.card`. -/
theorem exactSearchAugment_spec {c : LeftV nS nT × RightV nS nT → ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)} {st : ExactSearchState nS nT}
    (hinv : ExactSearchInv c M st)
    {u : LeftV nS nT} {v : RightV nS nT}
    (hu : u ∈ st.R') (hv : v ∈ st.B') (hv_free : v ∉ matchedRight M)
    (hG : reductionGraph nS nT (u, v) = true) (hadm : st.y u + st.z v = c (u, v)) :
    let p := st.path u ++ [(u, v)]
    IsAugmentingPath (reductionGraph nS nT) M p ∧
      IsTightMatching (reductionGraph nS nT) c st.y st.z (augment M p.toFinset) ∧
      M.card < (augment M p.toFinset).card := by
  intro p
  obtain ⟨hedges, hnodL, hnodR, hchain, hrest⟩ := hinv.tree_paths u hu
  have hu_not_fst : u ∉ (st.path u).map Prod.fst := by
    cases hp : st.path u with
    | nil => simp
    | cons e₀ t =>
      rw [hp] at hrest
      exact hrest.2.1
  have hv_not_snd : v ∉ (st.path u).map Prod.snd := by
    intro hvmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hvmem
    exact (hedges e he).2.2.2 hv
  have hp_aug : IsAugmentingPath (reductionGraph nS nT) M p := by
    refine ⟨by simp [p], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact (hedges e he).1
      · rw [List.mem_singleton.mp he]; exact hG
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hnodL, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton.mp hb] at heq
      dsimp only at heq
      exact hu_not_fst (heq ▸ ha)
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hnodR, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton.mp hb] at heq
      dsimp only at heq
      exact hv_not_snd (heq ▸ ha)
    · intro e he
      cases hp : st.path u with
      | nil =>
        rw [hp] at hrest
        simp only [p, hp, List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at he
        subst he
        exact hrest
      | cons e₀ t =>
        rw [hp] at hrest
        simp only [p, hp, List.cons_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at he
        subst he
        exact hrest.1
    · intro e he
      simp only [p, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at he
      subst he
      exact hv_free
    · refine isChain_append_singleton hchain fun a ha => ?_
      cases hp : st.path u with
      | nil => simp [hp] at ha
      | cons e₀ t =>
        rw [hp] at hrest ha
        obtain ⟨el, hel, hmat_el⟩ := hrest.2.2
        have : a = el := Option.some.inj (ha.symm.trans hel)
        exact this ▸ hmat_el
  refine ⟨hp_aug, ⟨hp_aug.isMatching_augment hinv.tight.1, hinv.tight.2.1, fun e he => ?_⟩,
    hp_aug.card_augment hinv.tight.1⟩
  rcases mem_augment.mp he with hp_mem | ⟨hM_mem, _⟩
  · rcases List.mem_append.mp (List.mem_toFinset.mp hp_mem) with h1 | h2
    · exact (hedges e h1).2.1
    · rw [List.mem_singleton.mp h2]; exact hadm
  · exact hinv.tight.2.2 e hM_mem

end ExactSearch

section ThreeComponentDS

variable {nS nT : ℕ}

/-- Active `E₀` crossing edges (`main.tex:547`, tracked by `𝒟₁`). -/
def e0Crossing (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT)) :
    Finset (LeftV nS nT × RightV nS nT) :=
  (crossingEdges nS nT R' B').filter fun e => e.1.isLeft && e.2.isLeft

/-- Active `E₁` crossing edges (`main.tex:547`, tracked by max-heaps `H₁ʳ, H₁ᵇ`). -/
def e1Crossing (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT)) :
    Finset (LeftV nS nT × RightV nS nT) :=
  (crossingEdges nS nT R' B').filter fun e => e.1.isRight && e.2.isRight

/-- Active `E₂ ∪ E₃` crossing edges (`main.tex:548`, tracked by min-heap `H₂₃`). -/
def e23Crossing (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT)) :
    Finset (LeftV nS nT × RightV nS nT) :=
  (crossingEdges nS nT R' B').filter fun e =>
    (e.1.isLeft && e.2.isRight) || (e.1.isRight && e.2.isLeft)

/-- Active `R₁ ∩ R'` vertices (stored in max-heap `H₁ʳ`, `main.tex:547`). -/
def r1Active (R' : Finset (LeftV nS nT)) : Finset (Fin nT) :=
  Finset.univ.filter fun v => Sum.inr v ∈ R'

/-- Active `B₁ ∩ B'` vertices (stored in max-heap `H₁ᵇ`, `main.tex:547`). -/
def b1Active (B' : Finset (RightV nS nT)) : Finset (Fin nS) :=
  Finset.univ.filter fun u => Sum.inr u ∈ B'

@[simp] theorem mem_e0Crossing (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (e : LeftV nS nT × RightV nS nT) :
    e ∈ e0Crossing R' B' ↔ e ∈ crossingEdges nS nT R' B' ∧ e.1.isLeft ∧ e.2.isLeft := by
  simp [e0Crossing]

@[simp] theorem mem_e1Crossing (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (e : LeftV nS nT × RightV nS nT) :
    e ∈ e1Crossing R' B' ↔ e ∈ crossingEdges nS nT R' B' ∧ e.1.isRight ∧ e.2.isRight := by
  simp [e1Crossing]

@[simp] theorem mem_e23Crossing (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (e : LeftV nS nT × RightV nS nT) :
    e ∈ e23Crossing R' B' ↔
      e ∈ crossingEdges nS nT R' B' ∧
        ((e.1.isLeft ∧ e.2.isRight) ∨ (e.1.isRight ∧ e.2.isLeft)) := by
  simp [e23Crossing]

@[simp] theorem mem_r1Active (R' : Finset (LeftV nS nT)) (v : Fin nT) :
    v ∈ r1Active R' ↔ Sum.inr v ∈ R' := by
  simp [r1Active]

@[simp] theorem mem_b1Active (B' : Finset (RightV nS nT)) (u : Fin nS) :
    u ∈ b1Active B' ↔ Sum.inr u ∈ B' := by
  simp [b1Active]

/-- Every crossing edge belongs to exactly one of `E₀`, `E₁`, or `E₂ ∪ E₃`. -/
theorem crossingEdges_eq_union (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT)) :
    crossingEdges nS nT R' B' =
      e0Crossing R' B' ∪ e1Crossing R' B' ∪ e23Crossing R' B' := by
  ext ⟨x, y⟩
  simp only [e0Crossing, e1Crossing, e23Crossing, Finset.mem_union, Finset.mem_filter]
  rcases x with u | v <;> rcases y with v' | u' <;> simp

/-- On `E₁` (where every edge has weight `0`), minimizing `c(u, v) - σR u - σB v` over
`e1Crossing R' B'` is equivalent to independently maximizing `σR u` over `r1Active R'` (`H₁ʳ`)
and `σB v` over `b1Active B'` (`H₁ᵇ`) (`main.tex:547, 552`). -/
theorem e1Crossing_min_eq_neg_max_add_max
    (hnS : 0 < nS) (hnT : 0 < nT) (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (σR : LeftV nS nT → ℝ) (σB : RightV nS nT → ℝ)
    (hR1 : (r1Active R').Nonempty) (hB1 : (b1Active B').Nonempty) :
    let hE1 : (e1Crossing R' B').Nonempty := by
      obtain ⟨v, hv⟩ := hR1
      obtain ⟨u, hu⟩ := hB1
      refine ⟨(Sum.inr v, Sum.inr u), Finset.mem_filter.mpr ⟨mem_crossingEdges.mpr ?_, by simp⟩⟩
      exact ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu).2, by simp⟩
    ((e1Crossing R' B').image
      (fun e => reductionCost hnS hnT s t e - σR e.1 - σB e.2)).min' (hE1.image _) =
    -(((r1Active R').image (fun v => σR (Sum.inr v))).max' (hR1.image _) +
      ((b1Active B').image (fun u => σB (Sum.inr u))).max' (hB1.image _)) := by
  intro hE1
  classical
  apply le_antisymm
  · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp
      (Finset.max'_mem ((r1Active R').image (fun v => σR (Sum.inr v))) (hR1.image _))
    obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp
      (Finset.max'_mem ((b1Active B').image (fun u => σB (Sum.inr u))) (hB1.image _))
    have hmem : (Sum.inr v, Sum.inr u) ∈ e1Crossing R' B' :=
      Finset.mem_filter.mpr ⟨mem_crossingEdges.mpr
        ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu).2, by simp⟩, by simp⟩
    have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem
      (fun e => reductionCost hnS hnT s t e - σR e.1 - σB e.2) hmem)
    simp only [reductionCost_inr_inr, zero_sub] at hle
    linarith
  · rw [Finset.le_min'_iff]
    intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    have hfilt := Finset.mem_filter.mp hab
    have hcross := mem_crossingEdges.mp hfilt.1
    rcases a with u₁ | v₁ <;> rcases b with v₂ | u₂
    · simp at hfilt
    · simp at hfilt
    · simp at hfilt
    · have hv1 : v₁ ∈ r1Active R' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross.1⟩
      have hu2 : u₂ ∈ b1Active B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross.2.1⟩
      have h1 : σR (Sum.inr v₁) ≤
          ((r1Active R').image (fun v => σR (Sum.inr v))).max' (hR1.image _) :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun v => σR (Sum.inr v)) hv1)
      have h2 : σB (Sum.inr u₂) ≤
          ((b1Active B').image (fun u => σB (Sum.inr u))).max' (hB1.image _) :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun u => σB (Sum.inr u)) hu2)
      simp only [reductionCost_inr_inr, zero_sub]
      linarith

/-- **3-Component Closest-Pair Decomposition (`𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)`, `main.tex:547-552`)**:
a crossing edge `e* ∈ crossingEdges nS nT R' B'` minimizes `c e - σR e.1 - σB e.2` globally
iff its adjusted weight is at most every candidate in `e0Crossing` (`𝒟₁`), at most
`-(max H₁ʳ + max H₁ᵇ)` on `E₁`, and at most every candidate in `e23Crossing` (`H₂₃`). -/
theorem exactDS_min_iff
    (hnS : 0 < nS) (hnT : 0 < nT) (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT))
    (σR : LeftV nS nT → ℝ) (σB : RightV nS nT → ℝ)
    (eStar : LeftV nS nT × RightV nS nT) :
    let w : LeftV nS nT × RightV nS nT → ℝ := fun e => reductionCost hnS hnT s t e - σR e.1 - σB e.2
    (∀ e ∈ crossingEdges nS nT R' B', w eStar ≤ w e) ↔
      (∀ e ∈ e0Crossing R' B', w eStar ≤ w e) ∧
      (∀ v ∈ r1Active R', ∀ u ∈ b1Active B', w eStar ≤ -(σR (Sum.inr v) + σB (Sum.inr u))) ∧
      (∀ e ∈ e23Crossing R' B', w eStar ≤ w e) := by
  intro w
  constructor
  · intro hmin
    refine ⟨fun e he => hmin e (Finset.mem_filter.mp he).1, fun v hv u hu => ?_,
      fun e he => hmin e (Finset.mem_filter.mp he).1⟩
    have hmem : (Sum.inr v, Sum.inr u) ∈ crossingEdges nS nT R' B' :=
      mem_crossingEdges.mpr ⟨(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hu).2, by simp⟩
    have h := hmin _ hmem
    simp only [w, reductionCost_inr_inr] at h
    linarith
  · rintro ⟨h0, h1, h23⟩ e he
    rw [crossingEdges_eq_union] at he
    rcases Finset.mem_union.mp he with he01 | he23
    · rcases Finset.mem_union.mp he01 with he0 | he1
      · exact h0 e he0
      · rcases e with ⟨a, b⟩
        have hfilt := Finset.mem_filter.mp he1
        have hcross := mem_crossingEdges.mp hfilt.1
        rcases a with u₁ | v₁ <;> rcases b with v₂ | u₂
        · simp at hfilt
        · simp at hfilt
        · simp at hfilt
        · have hv1 : v₁ ∈ r1Active R' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross.1⟩
          have hu2 : u₂ ∈ b1Active B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross.2.1⟩
          have h := h1 v₁ hv1 u₂ hu2
          simp only [w, reductionCost_inr_inr]
          linarith
    · exact h23 e he23

/-- Cardinality of `e23Crossing` is always at most `nS + nT` (`O(n)` entries in `H₂₃`,
`main.tex:548`). -/
theorem card_e23Crossing_le (R' : Finset (LeftV nS nT)) (B' : Finset (RightV nS nT)) :
    (e23Crossing R' B').card ≤ nS + nT := by
  have hsub : e23Crossing R' B' ⊆ copyPerfectMatching nS nT := by
    intro ⟨a, b⟩ he
    have hfilt := Finset.mem_filter.mp he
    have hcross := mem_crossingEdges.mp hfilt.1
    rcases a with u₁ | v₁ <;> rcases b with v₂ | u₂
    · simp at hfilt
    · have hu : u₁ = u₂ := (reductionGraph_inl_inr nS nT u₁ u₂).mp hcross.2.2
      subst hu
      exact mem_copyPerfectMatching.mpr (.inl ⟨u₁, rfl⟩)
    · have hv : v₁ = v₂ := (reductionGraph_inr_inl nS nT v₁ v₂).mp hcross.2.2
      subst hv
      exact mem_copyPerfectMatching.mpr (.inr ⟨v₁, rfl⟩)
    · simp at hfilt
  have hcard : (copyPerfectMatching nS nT).card ≤ nS + nT := by
    have h1 := (isPerfectMatching_copyPerfectMatching nS nT).1.card_le_card_left
    rwa [card_leftV] at h1
  exact (Finset.card_le_card hsub).trans hcard

end ThreeComponentDS

section ExactAlgorithm

variable {nS nT : ℕ}

/-- Output of a single Hungarian search: augmented matching, updated duals, and number of
closest-pair / extension steps performed. -/
structure ExactSearchResult (nS nT : ℕ) where
  /-- Augmented matching `M'`. -/
  M : Finset (LeftV nS nT × RightV nS nT)
  /-- Updated left duals `y'`. -/
  y : LeftV nS nT → ℝ
  /-- Updated right duals `z'`. -/
  z : RightV nS nT → ℝ
  /-- Number of closest-pair / forest-extension steps executed in this search. -/
  steps : ℕ

/-- Inner loop of one Hungarian search (`main.tex:529-534`) with fuel `k`. At each step:
1. Find the crossing edge `e* = (u, v)` minimizing `c(e) - σR e.1 - σB e.2` (equivalently
   minimizing slack `δ = c(e) - y e.1 - z e.2`).
2. Adjust duals by `δ` (`exactSearchDualAdjust`).
3. If `v` is free, augment `M` along `path u ++ [(u, v)]` and return.
4. Otherwise `v` is matched to some `u'`, extend the forest (`exactSearchExtend`) and continue. -/
noncomputable def exactSearchLoop (c : LeftV nS nT × RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    ℕ → ExactSearchState nS nT → ExactSearchResult nS nT
  | 0, st => ⟨M, st.y, st.z, 0⟩
  | k + 1, st =>
    if hne : (crossingEdges nS nT st.R' st.B').Nonempty then
      let eStar :=
        ((crossingEdges nS nT st.R' st.B').exists_min_image
          (fun e => c e - st.y e.1 - st.z e.2) hne).choose
      let δ := c eStar - st.y eStar.1 - st.z eStar.2
      let st₁ := exactSearchDualAdjust st δ
      if hv : eStar.2 ∈ matchedRight M then
        let u' := (mem_matchedRight.mp hv).choose
        let st₂ := exactSearchExtend st₁ eStar.1 eStar.2 u'
        let res := exactSearchLoop c M k st₂
        ⟨res.M, res.y, res.z, res.steps + 1⟩
      else
        let p := st₁.path eStar.1 ++ [eStar]
        ⟨augment M p.toFinset, st₁.y, st₁.z, 1⟩
    else
      ⟨M, st.y, st.z, 0⟩

private theorem exactSearchLoop_spec (c : LeftV nS nT × RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    ∀ (k : ℕ) (st : ExactSearchState nS nT),
      ExactSearchInv c M st →
      M.card < Fintype.card (LeftV nS nT) →
      st.B'.card ≤ k →
      let res := exactSearchLoop c M k st
      IsTightMatching (reductionGraph nS nT) c res.y res.z res.M ∧
      M.card < res.M.card ∧
      res.steps ≤ st.B'.card := by
  intro k
  induction k with
  | zero =>
    intro st hinv hcard hB
    have hne := crossingEdges_nonempty_of_not_perfect hinv hcard
    obtain ⟨e, he⟩ := hne
    have hBpos : 0 < st.B'.card := Finset.card_pos.mpr ⟨e.2, (mem_crossingEdges.mp he).2.1⟩
    omega
  | succ k ih =>
    intro st hinv hcard hB
    have hne := crossingEdges_nonempty_of_not_perfect hinv hcard
    simp only [exactSearchLoop, dite_eq_left, hne]
    set eStar := ((crossingEdges nS nT st.R' st.B').exists_min_image
      (fun e => c e - st.y e.1 - st.z e.2) hne).choose
    have heStar_spec := ((crossingEdges nS nT st.R' st.B').exists_min_image
      (fun e => c e - st.y e.1 - st.z e.2) hne).choose_spec
    have heStar_mem : eStar ∈ crossingEdges nS nT st.R' st.B' := heStar_spec.1
    have hcross := mem_crossingEdges.mp heStar_mem
    set δ := c eStar - st.y eStar.1 - st.z eStar.2
    have hδ_nonneg : 0 ≤ δ := by
      have hf := hinv.tight.2.1 eStar.1 eStar.2 hcross.2.2
      linarith
    have hδ_le : ∀ e ∈ crossingEdges nS nT st.R' st.B', δ ≤ c e - st.y e.1 - st.z e.2 :=
      heStar_spec.2
    set st₁ := exactSearchDualAdjust st δ
    have hinv₁ : ExactSearchInv c M st₁ := exactSearchDualAdjust_inv hinv hδ_nonneg hδ_le
    have hadm : st₁.y eStar.1 + st₁.z eStar.2 = c eStar := by
      simp only [st₁, exactSearchDualAdjust, hcross.1, hcross.2.1, not_true_eq_false, ↓reduceIte]
      linarith
    split_ifs with hv
    · set u' := (mem_matchedRight.mp hv).choose
      have hu'_mat : (u', eStar.2) ∈ M := (mem_matchedRight.mp hv).choose_spec
      set st₂ := exactSearchExtend st₁ eStar.1 eStar.2 u'
      have hinv₂ : ExactSearchInv c M st₂ :=
        exactSearchExtend_inv hinv₁ hcross.1 hcross.2.1 hcross.2.2 hadm hu'_mat
      have hB₂ : st₂.B'.card = st.B'.card - 1 := by
        simpa [st₂, st₁, exactSearchExtend, exactSearchDualAdjust] using
          Finset.card_erase_of_mem hcross.2.1
      have hBpos : 0 < st.B'.card := Finset.card_pos.mpr ⟨eStar.2, hcross.2.1⟩
      have hrec := ih st₂ hinv₂ hcard (by omega)
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      dsimp only
      omega
    · have haug := exactSearchAugment_spec hinv₁ hcross.1 hcross.2.1 hv hcross.2.2 hadm
      have hBpos : 0 < st.B'.card := Finset.card_pos.mpr ⟨eStar.2, hcross.2.1⟩
      exact ⟨haug.2.1, haug.2.2, hBpos⟩

/-- One complete Hungarian search (`main.tex:529-543`), taking at most `n = nS + nT` steps. -/
noncomputable def exactHungarianSearch (c : LeftV nS nT × RightV nS nT → ℝ)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (y : LeftV nS nT → ℝ) (z : RightV nS nT → ℝ) : ExactSearchResult nS nT :=
  exactSearchLoop c M (nS + nT) (exactSearchInit y z M)

theorem exactHungarianSearch_spec (c : LeftV nS nT × RightV nS nT → ℝ)
    {M : Finset (LeftV nS nT × RightV nS nT)} {y : LeftV nS nT → ℝ} {z : RightV nS nT → ℝ}
    (htight : IsTightMatching (reductionGraph nS nT) c y z M)
    (hcard : M.card < Fintype.card (LeftV nS nT)) :
    let res := exactHungarianSearch c M y z
    IsTightMatching (reductionGraph nS nT) c res.y res.z res.M ∧
    M.card < res.M.card ∧
    res.steps ≤ nS + nT := by
  have hB : (exactSearchInit y z M).B'.card = nS + nT := by
    simp only [exactSearchInit, Finset.card_univ]
    exact card_rightV nS nT
  have h := exactSearchLoop_spec c M (nS + nT) (exactSearchInit y z M)
    (exactSearchInit_inv htight) hcard hB.le
  simpa [exactHungarianSearch, hB, Nat.add_comm] using h

/-- Outer loop of the exact Hungarian algorithm: runs up to `k` searches until `M` is perfect. -/
noncomputable def exactHungarianLoop (c : LeftV nS nT × RightV nS nT → ℝ) :
    ℕ → ExactSearchResult nS nT → ExactSearchResult nS nT
  | 0, acc => acc
  | k + 1, acc =>
    if acc.M.card < Fintype.card (LeftV nS nT) then
      let r := exactHungarianSearch c acc.M acc.y acc.z
      exactHungarianLoop c k ⟨r.M, r.y, r.z, acc.steps + r.steps⟩
    else
      acc

private theorem exactHungarianLoop_spec (c : LeftV nS nT × RightV nS nT → ℝ) :
    ∀ (k : ℕ) (acc : ExactSearchResult nS nT),
      IsTightMatching (reductionGraph nS nT) c acc.y acc.z acc.M →
      Fintype.card (LeftV nS nT) - acc.M.card ≤ k →
      let res := exactHungarianLoop c k acc
      IsTightMatching (reductionGraph nS nT) c res.y res.z res.M ∧
      res.M.card = Fintype.card (LeftV nS nT) ∧
      res.steps ≤ acc.steps + k * (nS + nT) := by
  intro k
  induction k with
  | zero =>
    intro acc htight hrem
    have hle : acc.M.card ≤ Fintype.card (LeftV nS nT) := htight.1.card_le_card_left
    simp only [exactHungarianLoop, zero_mul, add_zero]
    exact ⟨htight, by omega, le_rfl⟩
  | succ k ih =>
    intro acc htight hrem
    simp only [exactHungarianLoop]
    split_ifs with hlt
    · have hs := exactHungarianSearch_spec c htight hlt
      set r := exactHungarianSearch c acc.M acc.y acc.z
      have hcard_inc : acc.M.card < r.M.card := hs.2.1
      have hrec := ih ⟨r.M, r.y, r.z, acc.steps + r.steps⟩ hs.1 (by dsimp only; omega)
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      calc (exactHungarianLoop c k ⟨r.M, r.y, r.z, acc.steps + r.steps⟩).steps
          ≤ acc.steps + r.steps + k * (nS + nT) := hrec.2.2
        _ ≤ acc.steps + (nS + nT) + k * (nS + nT) := by linarith [hs.2.2]
        _ = acc.steps + (k + 1) * (nS + nT) := by ring
    · have hle : acc.M.card ≤ Fintype.card (LeftV nS nT) := htight.1.card_le_card_left
      refine ⟨htight, by omega, Nat.le_add_right _ _⟩

/-- **Exact Hungarian Algorithm on `I`** (`main.tex:503-554`): starts from `M = ∅`, `y = 0`, `z = 0`
and executes at most `n = nS + nT` Hungarian searches. -/
noncomputable def exactHungarian (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) : ExactSearchResult nS nT :=
  exactHungarianLoop (reductionCost hnS hnT s t) (nS + nT) ⟨∅, fun _ => 0, fun _ => 0, 0⟩

/-- A matching of `reductionGraph nS nT` of cardinality `Fintype.card (LeftV nS nT)` is perfect. -/
theorem isPerfectMatching_of_card_eq {M : Finset (LeftV nS nT × RightV nS nT)}
    (hM : IsMatching (reductionGraph nS nT) M)
    (hcard : M.card = Fintype.card (LeftV nS nT)) :
    IsPerfectMatching (reductionGraph nS nT) M := by
  refine ⟨hM, ?_, ?_⟩
  · apply Finset.eq_univ_of_card
    rw [card_matchedLeft hM, hcard]
  · apply Finset.eq_univ_of_card
    rw [card_matchedRight hM, hcard, card_leftV, card_rightV]

/-- **Correctness & quadratic step bound of `exactHungarian`**: returns an exact minimum-cost
perfect matching of `I` in at most `(nS + nT)²` closest-pair steps. -/
theorem exactHungarian_correct (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    let res := exactHungarian hnS hnT s t
    IsMinCostPerfectMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) res.M ∧
    res.steps ≤ (nS + nT) ^ 2 := by
  have hinit : IsTightMatching (reductionGraph nS nT) (reductionCost hnS hnT s t)
      (fun _ => 0) (fun _ => 0) ∅ := by
    refine ⟨⟨by simp, by simp, by simp⟩, fun u v _ => ?_, by simp⟩
    simpa using reductionCost_nonneg hnS hnT s t (u, v)
  have hspec := exactHungarianLoop_spec (reductionCost hnS hnT s t) (nS + nT)
    ⟨∅, fun _ => 0, fun _ => 0, 0⟩ hinit (by simp)
  refine ⟨isMinCostPerfectMatching_of_tightMatching
    (isPerfectMatching_of_card_eq hspec.1.1 hspec.2.1) hspec.1, ?_⟩
  simpa [exactHungarian, sq] using hspec.2.2

/-- Exact many-to-many matching extracted from `exactHungarian` (indexed form). -/
noncomputable def exactManyToManyIdx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) : Finset (Fin nS × Fin nT) :=
  perfectToManyToManyIdx hnS hnT s t (exactHungarian hnS hnT s t).M

theorem exactManyToManyIdx_correct (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    IsMinCostManyToManyIdx s t (exactManyToManyIdx hnS hnT s t) :=
  isMinCostManyToManyIdx_of_minCostPerfect hnS hnT s t (exactHungarian_correct hnS hnT s t).1

/-- Exact many-to-many matching for finite planar point sets `S, T : Finset Point2D`. -/
noncomputable def exactManyToMany (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty) :
    Finset (Point2D × Point2D) :=
  idxToFinsetMatching S T
    (exactManyToManyIdx hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T))

/-- `exactManyToMany` produces an exact minimum-cost many-to-many matching on `S, T`. -/
theorem exactManyToMany_correct (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty) :
    IsMinCostManyToManyMatching S T (exactManyToMany S T hS hT) := by
  have hidx := exactManyToManyIdx_correct hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T)
  obtain ⟨hval, hmin⟩ := isMinCostManyToManyIdx_iff.mp hidx
  refine isMinCostManyToManyMatching_iff.mpr
    ⟨isManyToManyMatching_idxToFinsetMatching hval, fun M' hM' => ?_⟩
  rw [exactManyToMany, m2mCost_idxToFinsetMatching,
    ← m2mIdxCost_finsetToIdxMatching (isManyToManyMatching_iff.mp hM').1]
  exact hmin _ (isManyToManyIdx_finsetToIdxMatching hM')

/-- Operation-charge total for `exactHungarian`: across `n` searches, `n` builds of `𝒟₁`
(each charged `d1Build n`), `steps` dynamic closest-pair / heap steps (each charged
`d1Op n + 6 * heapOp n`), plus initial nearest-neighbor reduction `nnChargeTotal`. -/
def exactChargeTotal (prepCost queryCost d1Build d1Op heapOp : ℕ → ℕ)
    (nS nT steps : ℕ) : ℕ :=
  let n := nS + nT
  nnChargeTotal prepCost queryCost nS nT + n * d1Build n + steps * (d1Op n + 6 * heapOp n)

/-- **Theorem 1 (`thm:exact-perfect`, `main.tex:503-505`)**:
1. `exactHungarian` computes an exact minimum-cost bipartite perfect matching on `I` in at most
   `n²` closest-pair steps, and `exactManyToMany` computes an exact minimum-cost many-to-many
   matching on `(S, T)`.
2. Whenever `𝒟₁` preprocessing costs `O(n · (log n)^d)`, each `𝒟₁` update/query costs
   `O((log n)^d)` (`kaplan2020dynamic`), heap ops cost `O(log n)`, and nearest-neighbor
   preprocessing/queries cost `O(n log n)` / `O(log n)`, the total operation cost is
   `O(n² · (log n)^max(d, 1)) = O(n² · poly(log n))`. -/
theorem thm_exact_perfect (C d : ℕ) :
    (∀ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT) (s : Fin nS → Point2D) (t : Fin nT → Point2D),
      IsMinCostPerfectMatching (reductionGraph nS nT) (reductionCost hnS hnT s t)
        (exactHungarian hnS hnT s t).M ∧
      (exactHungarian hnS hnT s t).steps ≤ (nS + nT) ^ 2) ∧
    (∀ (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty),
      IsMinCostManyToManyMatching S T (exactManyToMany S T hS hT)) ∧
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => ((n : ℝ) ^ 2 * (Nat.log 2 n : ℝ) ^ max d 1)) ∧
      ∀ (prepCost queryCost d1Build d1Op heapOp : ℕ → ℕ),
        (∀ k, prepCost k ≤ C * k * (Nat.log 2 k + 1)) →
        (∀ k, queryCost k ≤ C * (Nat.log 2 k + 1)) →
        (∀ k, d1Build k ≤ C * k * (Nat.log 2 k + 1) ^ d) →
        (∀ k, d1Op k ≤ C * (Nat.log 2 k + 1) ^ d) →
        (∀ k, heapOp k ≤ C * (Nat.log 2 k + 1)) →
        ∀ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
          (s : Fin nS → Point2D) (t : Fin nT → Point2D),
          exactChargeTotal prepCost queryCost d1Build d1Op heapOp nS nT
            (exactHungarian hnS hnT s t).steps ≤ f (nS + nT) := by
  let p : ℕ := max d 1
  let f : ℕ → ℕ := fun n => (10 * C + 1) * n ^ 2 * (Nat.log 2 n + 1) ^ p
  refine ⟨fun hnS hnT s t => exactHungarian_correct hnS hnT s t,
    fun S T hS hT => exactManyToMany_correct S T hS hT, f, ?_, ?_, ?_⟩
  · intro a b hab
    have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab
    have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
    have hpow : (Nat.log 2 a + 1) ^ p ≤ (Nat.log 2 b + 1) ^ p :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) p
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hsq) hpow
  · refine Asymptotics.IsBigO.of_bound (((10 * C + 1) * 2 ^ p : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have h1 : (Nat.log 2 n + 1) ^ p ≤ (2 * Nat.log 2 n) ^ p :=
      Nat.pow_le_pow_left (by omega) p
    have hbound : f n ≤ ((10 * C + 1) * 2 ^ p) * (n ^ 2 * (Nat.log 2 n) ^ p) := by
      simp only [f]
      calc (10 * C + 1) * n ^ 2 * (Nat.log 2 n + 1) ^ p
          ≤ (10 * C + 1) * n ^ 2 * (2 * Nat.log 2 n) ^ p := Nat.mul_le_mul_left _ h1
        _ = ((10 * C + 1) * 2 ^ p) * (n ^ 2 * (Nat.log 2 n) ^ p) := by rw [mul_pow]; ring
    have hreal : (f n : ℝ) ≤
        (((10 * C + 1) * 2 ^ p : ℕ) : ℝ) * (((n ^ 2 * (Nat.log 2 n) ^ p : ℕ)) : ℝ) := by
      exact_mod_cast hbound
    rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa [Nat.cast_mul, Nat.cast_pow] using hreal
  · intro prepCost queryCost d1Build d1Op heapOp hprep hquery hd1B hd1O hheap
      nS nT hnS hnT s t
    set n := nS + nT
    have hn_pos : 1 ≤ n := by omega
    have hsteps : (exactHungarian hnS hnT s t).steps ≤ n ^ 2 :=
      (exactHungarian_correct hnS hnT s t).2
    have hpow_d : (Nat.log 2 n + 1) ^ d ≤ (Nat.log 2 n + 1) ^ p :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1)
    have hpow_1 : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ p := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos (Nat.log 2 n)) (le_max_right d 1)
    have hlogS : Nat.log 2 nS ≤ Nat.log 2 n := Nat.log_mono_right (Nat.le_add_right _ _)
    have hlogT : Nat.log 2 nT ≤ Nat.log 2 n := Nat.log_mono_right (Nat.le_add_left _ _)
    have hnn : nnChargeTotal prepCost queryCost nS nT ≤ (2 * C + 1) * n * (Nat.log 2 n + 1) := by
      have hpS := (hprep nS).trans (Nat.mul_le_mul_left (C * nS) (Nat.add_le_add_right hlogS 1))
      have hpT := (hprep nT).trans (Nat.mul_le_mul_left (C * nT) (Nat.add_le_add_right hlogT 1))
      have hqS := Nat.mul_le_mul_left nT
        ((hquery nS).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hlogS 1)))
      have hqT := Nat.mul_le_mul_left nS
        ((hquery nT).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hlogT 1)))
      rw [nnChargeTotal_eq]
      have hn_def : nS + nT = n := rfl
      have hlin : n ≤ n * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      nlinarith
    have hn_le_sq : n ≤ n ^ 2 := by nlinarith
    have hnn' : nnChargeTotal prepCost queryCost nS nT ≤
        (2 * C + 1) * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
      calc nnChargeTotal prepCost queryCost nS nT
          ≤ (2 * C + 1) * n * (Nat.log 2 n + 1) := hnn
        _ ≤ (2 * C + 1) * n ^ 2 * (Nat.log 2 n + 1) ^ p :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hn_le_sq) hpow_1
    have hbuild : n * d1Build n ≤ C * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
      calc n * d1Build n
          ≤ n * (C * n * (Nat.log 2 n + 1) ^ d) := Nat.mul_le_mul_left n (hd1B n)
        _ = C * n ^ 2 * (Nat.log 2 n + 1) ^ d := by ring
        _ ≤ C * n ^ 2 * (Nat.log 2 n + 1) ^ p := Nat.mul_le_mul_left _ hpow_d
    have hop : (exactHungarian hnS hnT s t).steps * (d1Op n + 6 * heapOp n) ≤
        7 * C * n ^ 2 * (Nat.log 2 n + 1) ^ p := by
      have h1 : d1Op n ≤ C * (Nat.log 2 n + 1) ^ p :=
        (hd1O n).trans (Nat.mul_le_mul_left C hpow_d)
      have h2 : 6 * heapOp n ≤ 6 * C * (Nat.log 2 n + 1) ^ p := by
        calc 6 * heapOp n ≤ 6 * (C * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left 6 (hheap n)
          _ = 6 * C * (Nat.log 2 n + 1) := by ring
          _ ≤ 6 * C * (Nat.log 2 n + 1) ^ p := Nat.mul_le_mul_left _ hpow_1
      have hsum : d1Op n + 6 * heapOp n ≤ 7 * C * (Nat.log 2 n + 1) ^ p := by linarith
      calc (exactHungarian hnS hnT s t).steps * (d1Op n + 6 * heapOp n)
          ≤ n ^ 2 * (7 * C * (Nat.log 2 n + 1) ^ p) := Nat.mul_le_mul hsteps hsum
        _ = 7 * C * n ^ 2 * (Nat.log 2 n + 1) ^ p := by ring
    change nnChargeTotal prepCost queryCost nS nT + n * d1Build n +
      (exactHungarian hnS hnT s t).steps * (d1Op n + 6 * heapOp n) ≤ f n
    simp only [f]
    linarith

end ExactAlgorithm

end Papers.arxiv_2109_07524
