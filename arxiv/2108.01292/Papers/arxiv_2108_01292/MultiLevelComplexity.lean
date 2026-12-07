module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behzad Chitsaz, Ahmad Khonsari, Masoumeh
   Moradian, Aresh Dadlani, Mohammad Sadegh Talebi, "Scaling Power Management in Cloud Data
   Centers: A Multi-Level Continuous-Time MDP Approach", arXiv:2108.01292 (v2),
   https://arxiv.org/abs/2108.01292, DOI: https://doi.org/10.1109/TSC.2024.3354202. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2108_01292.BasicCTMDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level CTMDP Value-Iteration Complexity and Fixed-Threshold Benchmark Policies

Multi-level state and action cardinalities, tabular Bellman sweep operations, asymptotic
per-iteration value-iteration complexity, complexity-reduction scaling factors, and fixed-threshold
bulk-setup and staggered-setup benchmark policies under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01292.card_mlActionSet_of_neg`,
  `Papers.arxiv_2108_01292.card_mlActionSetPaper_of_neg`,
  `Papers.arxiv_2108_01292.card_mlActionSetPaper_neg_one_ne_two`,
  `Papers.arxiv_2108_01292.card_mlActionSet_le_of_nonneg`: multi-level action counts and
  waiting-state comparison between `mlActionSet` and `mlActionSetPaper`.
- `Papers.arxiv_2108_01292.card_mlStateSpaceNeg`,
  `Papers.arxiv_2108_01292.card_mlStateSpaceNonneg`,
  `Papers.arxiv_2108_01292.card_mlStateSpace`,
  `Papers.arxiv_2108_01292.card_mlStateSpaceFloor`: ceiling- and floor-indexed state counts.
- `Papers.arxiv_2108_01292.mlBellmanSweepSet`, `Papers.arxiv_2108_01292.mlBellmanSweepOps`,
  `Papers.arxiv_2108_01292.mlBellmanSweepSetFloor`,
  `Papers.arxiv_2108_01292.mlBellmanSweepOpsFloor`,
  `Papers.arxiv_2108_01292.mlBellmanSweepOpsFloor_le_paper_poly`,
  `Papers.arxiv_2108_01292.mlBellmanSweepOps_le_eight_mul`,
  `Papers.arxiv_2108_01292.mlBellmanSweepOps_isBigO`,
  `Papers.arxiv_2108_01292.mlBellmanSweepOps_isBigO_atTop`,
  `Papers.arxiv_2108_01292.mlBellmanSweepOps_isBigO_pow_five`,
  `Papers.arxiv_2108_01292.degree_five_reduction_benchmarks`: Bellman sweep operations,
  $O(L^2 (Q / K_{\mathrm{I}} + L^2)(Q / K_{\mathrm{I}} + L))$ and $O(L^5)$ bounds, and degree-five
  reduction ratios ($32$, $3125$, $100000$).
- `Papers.arxiv_2108_01292.staticOnThreshold`, `Papers.arxiv_2108_01292.BulkCase1`,
  `Papers.arxiv_2108_01292.BulkCase2`, `Papers.arxiv_2108_01292.BulkCase3`,
  `Papers.arxiv_2108_01292.not_bulkCases_exhaustive_counterexample`,
  `Papers.arxiv_2108_01292.stagPaper_infeasible_counterexample`,
  `Papers.arxiv_2108_01292.bulkSetupPolicy`,
  `Papers.arxiv_2108_01292.staggeredThresholdPolicy`: static-on threshold
  $C_{\mathrm{s}} = \rho + \sqrt{\rho}$ and total action-feasible threshold policies.

## Source correspondence

Formalizes Section 4.2 action spaces (`ArXiv_TSC_submission.tex:466-474`), Section 5.4 and Lemma 3
(`ArXiv_TSC_submission.tex:765-785`, ``, ``), and
Section 6 fixed-threshold benchmark policies and dimensionality comparisons
(`ArXiv_TSC_submission.tex:367, 815-866`, ``, `\eqref{31}`) of `arXiv:2108.01292v2`.

## Formalization Notes

Documents and resolves three discrepancies in `README.md#formalization-notes`:
(1) `ArXiv_TSC_submission.tex:468` writes $\{-I, \ldots, 0\}$ instead of $\{-I^+, \ldots, 0\}$,
making `mlActionSetPaper` have size $1 \ne 2$ for $I < 0$ (`card_mlActionSetPaper_neg_one_ne_two`,
`card_mlActionSetPaper_busyEndpoint_ne_two`), whereas `mlActionSet` gives $2$ as used on line 779;
(2) `\eqref{31}` (`820-824`) omits waiting states with $b > C_{\mathrm{s}}, -k < i < 0,
b + i \le C_{\mathrm{s}}$ (`not_bulkCases_exhaustive_counterexample`), completed by
`bulkSetupPolicy`; (3) line 828 sets $\pi_{\mathrm{stag}}(b, i) = |i|$ for $b + i > C_{\mathrm{s}}$
and $i \ge 0$, violating $a \le C - b - i^+$ (`stagPaper_infeasible_counterexample`), repaired on
$i < 0$ by `staggeredThresholdPolicy`.
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2108_01292

/-! ### Multi-Level Action-Set Cardinalities and Waiting-State Discrepancy -/

/-- Action $0$ belongs to `mlActionSet C U KI S` at every multi-level state $S$. -/
theorem zero_mem_mlActionSet (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) (S : ℤ × ℤ) :
    (0 : ℝ) ∈ mlActionSet C U KI S := by
  rw [mem_mlActionSet_iff]; exact Or.inr ⟨0, by simp, le_rfl, Int.cast_zero⟩

/-- The multi-level action set `mlActionSet C U KI S` is nonempty at every state $S$. -/
theorem mlActionSet_nonempty (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) (S : ℤ × ℤ) :
    (mlActionSet C U KI S).Nonempty := by exact ⟨0, zero_mem_mlActionSet C U KI S⟩

/-- On waiting-level states $S = (B, I)$ with $I < 0$, `(mlActionSet C U KI S).card` equals $1$
when $(C - U_B) / K_{\mathrm{I}} = 0$ and $2$ otherwise. -/
theorem card_mlActionSet_of_neg (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) {S : ℤ × ℤ} (hI : S.2 < 0) :
    (mlActionSet C U KI S).card =
      if ((C : ℝ) - (U S.1.toNat : ℝ)) / KI = 0 then 1 else 2 := by
  rw [mlActionSet_def, max_eq_right hI.le]
  simp only [Int.cast_zero, zero_mul, sub_zero, neg_zero, Finset.Icc_self, Finset.image_singleton]
  split_ifs with h0
  · rw [h0]; simp
  · rw [Finset.card_insert_of_notMem (by simp [h0]), Finset.card_singleton]

/-- On waiting-level states $S = (B, I)$ with $I < 0$, `(mlActionSet C U KI S).card ≤ 2`. -/
theorem card_mlActionSet_le_two_of_neg (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) {S : ℤ × ℤ} (hI : S.2 < 0) :
    (mlActionSet C U KI S).card ≤ 2 := by
  rw [card_mlActionSet_of_neg C U KI hI]; split_ifs <;> omega

/-- On waiting-level states $S = (B, I)$ with $I < 0$, $U_B < C$, and $K_{\mathrm{I}} > 0$,
`mlActionSet C U KI S` contains exactly two distinct actions ($0$ and $(C - U_B) / K_{\mathrm{I}}$).
-/
theorem card_mlActionSet_eq_two_of_neg {C : ℕ} {U : ℕ → ℕ} {KI : ℝ} {S : ℤ × ℤ}
    (hI : S.2 < 0) (hU : U S.1.toNat < C) (hKI : 0 < KI) :
    (mlActionSet C U KI S).card = 2 := by
  rw [card_mlActionSet_of_neg C U KI hI]
  have hne := (div_pos (sub_pos.mpr (by exact_mod_cast hU : (U S.1.toNat : ℝ) < C)) hKI).ne'
  split_ifs with h0
  · exact absurd h0 hne
  · rfl

/-- When $S_2 < 0$, the unguarded range $\{-S_2, \ldots, 0\}$ is empty, so
`mlActionSetPaper C U KI S` is a singleton of cardinality $1$. -/
theorem card_mlActionSetPaper_of_neg (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) {S : ℤ × ℤ} (hI : S.2 < 0) :
    (mlActionSetPaper C U KI S).card = 1 := by
  rw [mlActionSetPaper_def, Finset.Icc_eq_empty (by omega : ¬ -S.2 ≤ 0), Finset.image_empty,
    Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]

/-- Concrete waiting-level discrepancy at $C = 100, Q = 100, L = 20, K_{\mathrm{I}} = 5$,
$U_B = 5 B$, and $S = (0, -1)$: `mlActionSet` has cardinality $2$, whereas `mlActionSetPaper` has
cardinality $1 \ne 2$. -/
theorem card_mlActionSetPaper_neg_one_ne_two :
    ((0 : ℤ), (-1 : ℤ)) ∈ mlStateSpaceNeg 100 20 5 ∧
      (mlActionSet 100 (fun B ↦ 5 * B) 5 (0, -1)).card = 2 ∧
      (mlActionSetPaper 100 (fun B ↦ 5 * B) 5 (0, -1)).card = 1 ∧
      (mlActionSetPaper 100 (fun B ↦ 5 * B) 5 (0, -1)).card ≠ 2 := by
  have hc1 := card_mlActionSetPaper_of_neg 100 (fun B ↦ 5 * B) 5 (S := (0, -1)) (by decide)
  exact ⟨by rw [mem_mlStateSpaceNeg_iff]; norm_num,
    card_mlActionSet_eq_two_of_neg (by decide) (by norm_num) (by norm_num), hc1, by omega⟩

/-- Canonical `busyEndpoint` witness at $C = 100, Q = 100, L = 20, K_{\mathrm{B}} = 5,
\underline{\beta} = 0$: `busyEndpoint 100 20 5 0` satisfies `IsValidBusyPartition 100 20`,
`iwLevelSizeReal 100 20 = 5`, and at $S = (0, -1) \in \mathcal{S}_-^{\mathrm{ml}}$, `mlActionSet`
has cardinality $2$ while `mlActionSetPaper` has cardinality $1$. -/
theorem card_mlActionSetPaper_busyEndpoint_ne_two :
    IsValidBusyPartition 100 20 (busyEndpoint 100 20 5 0) ∧
      iwLevelSizeReal 100 20 = 5 ∧
      ((0 : ℤ), (-1 : ℤ)) ∈ mlStateSpaceNeg 100 20 (iwLevelSizeReal 100 20) ∧
      (mlActionSet 100 (busyEndpoint 100 20 5 0) (iwLevelSizeReal 100 20) (0, -1)).card = 2 ∧
      (mlActionSetPaper 100 (busyEndpoint 100 20 5 0) (iwLevelSizeReal 100 20) (0, -1)).card =
        1 := by
  have hpart : IsValidBusyPartition 100 20 (busyEndpoint 100 20 5 0) := by
    rw [isValidBusyPartition_iff]
    refine ⟨by omega, busyEndpoint_zero 100 20 5 0, busyEndpoint_of_ge 5 0 (by omega) le_rfl,
      fun x hx y hy hxy ↦ ?_⟩
    rw [Set.mem_Iic] at hx hy; rw [busyEndpoint_def, busyEndpoint_def]; split_ifs <;> omega
  have hKI : iwLevelSizeReal 100 20 = 5 := by rw [iwLevelSizeReal_def]; norm_num
  rw [hKI]
  exact ⟨hpart, rfl, card_mlActionSetPaper_neg_one_ne_two.1,
    card_mlActionSet_eq_two_of_neg (by decide) (by simp [busyEndpoint_zero]) (by norm_num),
    card_mlActionSetPaper_of_neg 100 (busyEndpoint 100 20 5 0) 5 (by decide)⟩

/-- On idle-level states $S = (B, I)$ with $0 \le I$, `mlActionSetPaper` equals `mlActionSet`. -/
theorem mlActionSetPaper_eq_mlActionSet_of_nonneg (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) {S : ℤ × ℤ}
    (hI : 0 ≤ S.2) : mlActionSetPaper C U KI S = mlActionSet C U KI S := by
  rw [mlActionSetPaper_def, mlActionSet_def, max_eq_left hI]

private lemma card_image_Icc_neg_zero {I : ℤ} (hI : 0 ≤ I) :
    ((Finset.Icc (-I) 0).image (Int.cast : ℤ → ℝ)).card = I.toNat + 1 := by
  rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]; omega

/-- On idle-level states $S = (B, I)$ with $0 \le I$, `(mlActionSet C U KI S).card ≤ I + 2`. -/
theorem card_mlActionSet_le_of_nonneg (C : ℕ) (U : ℕ → ℕ) (KI : ℝ) {S : ℤ × ℤ} (hI : 0 ≤ S.2) :
    (mlActionSet C U KI S).card ≤ S.2.toNat + 2 := by
  rw [mlActionSet_def, max_eq_left hI]
  exact (Finset.card_insert_le _ _).trans_eq (by rw [card_image_Icc_neg_zero hI])

/-- On idle-level states $S = (B, I)$ with $0 \le I$, $K_{\mathrm{I}} > 0$, and
$C - U_B - I K_{\mathrm{I}} > 0$, `(mlActionSet C U KI S).card` equals $I + 2$. -/
theorem card_mlActionSet_eq_of_nonneg {C : ℕ} {U : ℕ → ℕ} {KI : ℝ} {S : ℤ × ℤ}
    (hI : 0 ≤ S.2) (hKI : 0 < KI) (hpos : 0 < (C : ℝ) - (U S.1.toNat : ℝ) - (S.2 : ℝ) * KI) :
    (mlActionSet C U KI S).card = S.2.toNat + 2 := by
  rw [mlActionSet_def, max_eq_left hI, Finset.card_insert_of_notMem, card_image_Icc_neg_zero hI]
  simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
  rintro k ⟨_, hk0⟩ heq
  linarith [div_pos hpos hKI, (by exact_mod_cast hk0 : (k : ℝ) ≤ 0)]

/-! ### Multi-Level State-Space Partition, Bellman Sweep Operations, and Complexity -/

/-- `mlStateSpaceNeg Q L KI` and `mlStateSpaceNonneg Q L KI` are disjoint. -/
theorem disjoint_mlStateSpaceNeg_nonneg (Q L : ℕ) (KI : ℝ) :
    Disjoint (mlStateSpaceNeg Q L KI) (mlStateSpaceNonneg Q L KI) := by
  rw [mlStateSpaceNeg_def, mlStateSpaceNonneg_def]
  exact Finset.disjoint_filter.mpr fun _ _ hlt hle ↦ not_le_of_gt hlt hle

/-- Partition of `mlStateSpace Q L KI` into `mlStateSpaceNeg` and `mlStateSpaceNonneg`. -/
theorem mlStateSpace_eq_neg_union_nonneg (Q L : ℕ) (KI : ℝ) :
    mlStateSpace Q L KI = mlStateSpaceNeg Q L KI ∪ mlStateSpaceNonneg Q L KI := by
  ext S; rw [Finset.mem_union, mlStateSpaceNeg_def, mlStateSpaceNonneg_def,
    Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun hS ↦ (lt_or_ge S.2 0).elim (fun h ↦ Or.inl ⟨hS, h⟩) (fun h ↦ Or.inr ⟨hS, h⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- Additive decomposition of `(mlStateSpace Q L KI).card` across waiting and idle levels. -/
theorem card_mlStateSpace_eq_add (Q L : ℕ) (KI : ℝ) :
    (mlStateSpace Q L KI).card =
      (mlStateSpaceNeg Q L KI).card + (mlStateSpaceNonneg Q L KI).card := by
  rw [mlStateSpace_eq_neg_union_nonneg,
    Finset.card_union_of_disjoint (disjoint_mlStateSpaceNeg_nonneg Q L KI)]

private lemma card_Ico_zero_mul_Icc_neg (L : ℕ) (m : ℤ) :
    (Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (-m) (-1)).card = L * m.toNat := by
  rw [Finset.card_product, Int.card_Ico, Int.card_Icc, show ((L : ℤ) - 0).toNat = L by omega,
    show (-1 + 1 - -m).toNat = m.toNat by congr 1; omega]

/-- Exact cardinality $L \cdot \max(\lceil Q / K_{\mathrm{I}} \rceil, 0)$ of `mlStateSpaceNeg`. -/
theorem card_mlStateSpaceNeg (Q L : ℕ) (KI : ℝ) :
    (mlStateSpaceNeg Q L KI).card = L * ⌈(Q : ℝ) / KI⌉.toNat := by
  rw [show mlStateSpaceNeg Q L KI =
      Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (-⌈(Q : ℝ) / KI⌉) (-1) by
    ext S; simp only [mem_mlStateSpaceNeg_iff, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]
    omega, card_Ico_zero_mul_Icc_neg]

/-- For $0 \le Q / K_{\mathrm{I}}$, `mlStateSpaceNonneg Q L KI` has exact cardinality $L^2$. -/
theorem card_mlStateSpaceNonneg {Q L : ℕ} {KI : ℝ} (hQ : 0 ≤ (Q : ℝ) / KI) :
    (mlStateSpaceNonneg Q L KI).card = L ^ 2 := by
  rw [show mlStateSpaceNonneg Q L KI = Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Ico (0 : ℤ) (L : ℤ) by
    ext S; simp only [mem_mlStateSpaceNonneg_iff hQ, Finset.mem_product, Finset.mem_Ico]; omega,
    Finset.card_product, Int.card_Ico, show ((L : ℤ) - 0).toNat = L by omega, sq]

/-- For $0 \le Q / K_{\mathrm{I}}$, `mlStateSpace Q L KI` has exact cardinality
$L (L + \lceil Q / K_{\mathrm{I}} \rceil)$. -/
theorem card_mlStateSpace {Q L : ℕ} {KI : ℝ} (hQ : 0 ≤ (Q : ℝ) / KI) :
    (mlStateSpace Q L KI).card = L * (L + ⌈(Q : ℝ) / KI⌉.toNat) := by
  rw [card_mlStateSpace_eq_add, card_mlStateSpaceNeg, card_mlStateSpaceNonneg hQ]; ring

/-- For $0 \le Q / K_{\mathrm{I}}$, `mlStateSpaceFloor Q L KI` has exact cardinality
$L (L + \lfloor Q / K_{\mathrm{I}} \rfloor)$. -/
theorem card_mlStateSpaceFloor {Q L : ℕ} {KI : ℝ} (hQ : 0 ≤ (Q : ℝ) / KI) :
    (mlStateSpaceFloor Q L KI).card = L * (L + ⌊(Q : ℝ) / KI⌋.toNat) := by
  have hfl : 0 ≤ ⌊(Q : ℝ) / KI⌋ := Int.floor_nonneg.mpr hQ
  rw [mlStateSpaceFloor_def, Finset.card_product, Int.card_Ico, Int.card_Icc,
    show ((L : ℤ) - 0).toNat = L by omega,
    show ((L : ℤ) - 1 + 1 - -⌊(Q : ℝ) / KI⌋).toNat = L + ⌊(Q : ℝ) / KI⌋.toNat by omega]

private def sweepTriples (𝒮 : Finset (ℤ × ℤ)) (𝒜 : (ℤ × ℤ) → Finset ℝ) :
    Finset ((ℤ × ℤ) × ℝ × (ℤ × ℤ)) :=
  𝒮.biUnion fun S ↦ (𝒜 S ×ˢ 𝒮).map ⟨fun p ↦ (S, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩

private lemma mem_sweepTriples_iff {𝒮 : Finset (ℤ × ℤ)} {𝒜 : (ℤ × ℤ) → Finset ℝ}
    {t : (ℤ × ℤ) × ℝ × (ℤ × ℤ)} :
    t ∈ sweepTriples 𝒮 𝒜 ↔ t.1 ∈ 𝒮 ∧ t.2.1 ∈ 𝒜 t.1 ∧ t.2.2 ∈ 𝒮 := by
  rcases t with ⟨S, A, S'⟩
  simp only [sweepTriples, Finset.mem_biUnion, Finset.mem_map, Finset.mem_product]
  constructor
  · rintro ⟨S₀, hS₀, ⟨A₀, S₀'⟩, ⟨hA₀, hS₀'⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
    rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; exact ⟨hS₀, hA₀, hS₀'⟩
  · rintro ⟨hS, hA, hS'⟩; exact ⟨S, hS, (A, S'), ⟨hA, hS'⟩, rfl⟩

private lemma card_sweepTriples (𝒮 : Finset (ℤ × ℤ)) (𝒜 : (ℤ × ℤ) → Finset ℝ) :
    (sweepTriples 𝒮 𝒜).card = 𝒮.card * ∑ S ∈ 𝒮, (𝒜 S).card := by
  rw [sweepTriples, Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_product]; rw [← Finset.sum_mul, mul_comm]
  · intro S₁ _ S₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map, Finset.mem_product]
    rintro _ ⟨⟨_, _⟩, -, rfl⟩ ⟨⟨_, _⟩, -, heq⟩; exact hne (Prod.mk.inj heq).1.symm

/-- Finite set of state-action-next-state triples $(S, A, S')$ traversed in one tabular Bellman
sweep on `mlStateSpace Q L KI`. -/
def mlBellmanSweepSet (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) : Finset ((ℤ × ℤ) × ℝ × (ℤ × ℤ)) :=
  (mlStateSpace Q L KI).biUnion fun S ↦
    (mlActionSet C U KI S ×ˢ mlStateSpace Q L KI).map
      ⟨fun p ↦ (S, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Explicit definition of `mlBellmanSweepSet`. -/
theorem mlBellmanSweepSet_def (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) :
    mlBellmanSweepSet C Q L U KI =
      (mlStateSpace Q L KI).biUnion fun S ↦
        (mlActionSet C U KI S ×ˢ mlStateSpace Q L KI).map
          ⟨fun p ↦ (S, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl

/-- Membership characterization of `mlBellmanSweepSet C Q L U KI`. -/
@[simp] theorem mem_mlBellmanSweepSet_iff {C Q L : ℕ} {U : ℕ → ℕ} {KI : ℝ}
    {t : (ℤ × ℤ) × ℝ × (ℤ × ℤ)} :
    t ∈ mlBellmanSweepSet C Q L U KI ↔
      t.1 ∈ mlStateSpace Q L KI ∧ t.2.1 ∈ mlActionSet C U KI t.1 ∧
        t.2.2 ∈ mlStateSpace Q L KI := by exact mem_sweepTriples_iff

/-- Elementary state-action-state operation count of one Bellman sweep on `mlStateSpace Q L KI`. -/
def mlBellmanSweepOps (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) : ℕ := (mlBellmanSweepSet C Q L U KI).card

/-- Explicit definition of `mlBellmanSweepOps`. -/
theorem mlBellmanSweepOps_def (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) :
    mlBellmanSweepOps C Q L U KI = (mlBellmanSweepSet C Q L U KI).card := by rfl

/-- Exact factorization $|\mathcal{S}^{\mathrm{ml}}| \sum_{S \in \mathcal{S}^{\mathrm{ml}}}
|\mathcal{A}_S^{\mathrm{ml}}|$ of `mlBellmanSweepOps`. -/
theorem mlBellmanSweepOps_eq (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) :
    mlBellmanSweepOps C Q L U KI =
      (mlStateSpace Q L KI).card * ∑ S ∈ mlStateSpace Q L KI, (mlActionSet C U KI S).card := by
  exact card_sweepTriples (mlStateSpace Q L KI) (mlActionSet C U KI)

/-- Finite set of state-action-next-state triples $(S, A, S')$ traversed in one tabular Bellman
sweep on `mlStateSpaceFloor Q L KI`. -/
def mlBellmanSweepSetFloor (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) : Finset ((ℤ × ℤ) × ℝ × (ℤ × ℤ)) :=
  (mlStateSpaceFloor Q L KI).biUnion fun S ↦
    (mlActionSet C U KI S ×ˢ mlStateSpaceFloor Q L KI).map
      ⟨fun p ↦ (S, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Explicit definition of `mlBellmanSweepSetFloor`. -/
theorem mlBellmanSweepSetFloor_def (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) :
    mlBellmanSweepSetFloor C Q L U KI =
      (mlStateSpaceFloor Q L KI).biUnion fun S ↦
        (mlActionSet C U KI S ×ˢ mlStateSpaceFloor Q L KI).map
          ⟨fun p ↦ (S, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl

/-- Membership characterization of `mlBellmanSweepSetFloor C Q L U KI`. -/
@[simp] theorem mem_mlBellmanSweepSetFloor_iff {C Q L : ℕ} {U : ℕ → ℕ} {KI : ℝ}
    {t : (ℤ × ℤ) × ℝ × (ℤ × ℤ)} :
    t ∈ mlBellmanSweepSetFloor C Q L U KI ↔
      t.1 ∈ mlStateSpaceFloor Q L KI ∧ t.2.1 ∈ mlActionSet C U KI t.1 ∧
        t.2.2 ∈ mlStateSpaceFloor Q L KI := by exact mem_sweepTriples_iff

/-- Elementary state-action-state operation count of one Bellman sweep on `mlStateSpaceFloor`. -/
def mlBellmanSweepOpsFloor (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) : ℕ :=
  (mlBellmanSweepSetFloor C Q L U KI).card

/-- Explicit definition of `mlBellmanSweepOpsFloor`. -/
theorem mlBellmanSweepOpsFloor_def (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) :
    mlBellmanSweepOpsFloor C Q L U KI = (mlBellmanSweepSetFloor C Q L U KI).card := by rfl

/-- Exact factorization of `mlBellmanSweepOpsFloor` over `mlStateSpaceFloor Q L KI`. -/
theorem mlBellmanSweepOpsFloor_eq (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) :
    mlBellmanSweepOpsFloor C Q L U KI =
      (mlStateSpaceFloor Q L KI).card *
        ∑ S ∈ mlStateSpaceFloor Q L KI, (mlActionSet C U KI S).card := by
  exact card_sweepTriples (mlStateSpaceFloor Q L KI) (mlActionSet C U KI)

/-- Total action count across waiting levels `mlStateSpaceNeg Q L KI` is at most
$2 L \cdot \max(\lceil Q / K_{\mathrm{I}} \rceil, 0)$. -/
theorem sum_card_mlActionSet_neg_le (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) :
    ∑ S ∈ mlStateSpaceNeg Q L KI, (mlActionSet C U KI S).card ≤ 2 * L * ⌈(Q : ℝ) / KI⌉.toNat := by
  calc ∑ S ∈ mlStateSpaceNeg Q L KI, (mlActionSet C U KI S).card
      ≤ ∑ _ ∈ mlStateSpaceNeg Q L KI, 2 := Finset.sum_le_sum fun S hS ↦
        card_mlActionSet_le_two_of_neg C U KI
          (by rw [mlStateSpaceNeg_def] at hS; exact (Finset.mem_filter.mp hS).2)
    _ = 2 * L * ⌈(Q : ℝ) / KI⌉.toNat := by
        rw [Finset.sum_const, card_mlStateSpaceNeg, smul_eq_mul]; ring

/-- Twice the total action count across idle levels `mlStateSpaceNonneg Q L KI` is at most
$L^2 (L + 3)$. -/
theorem two_mul_sum_card_mlActionSet_nonneg_le (C Q L : ℕ) (U : ℕ → ℕ) (KI : ℝ) :
    2 * ∑ S ∈ mlStateSpaceNonneg Q L KI, (mlActionSet C U KI S).card ≤ L ^ 2 * (L + 3) := by
  have hlin : 2 * ∑ I ∈ Finset.range L, (I + 2) = L * (L + 3) := by
    induction L with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hsub : mlStateSpaceNonneg Q L KI ⊆
      Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Ico (0 : ℤ) (L : ℤ) := fun S hS ↦ by
    rw [mlStateSpaceNonneg_def, Finset.mem_filter, mem_mlStateSpace_iff] at hS
    simp only [Finset.mem_product, Finset.mem_Ico]; omega
  have hIco : Finset.Ico (0 : ℤ) (L : ℤ) = (Finset.range L).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h0, hL⟩ ↦ ⟨x.toNat, by omega, by omega⟩, fun ⟨n, hn, h⟩ ↦ by omega⟩
  have hle1 : ∑ S ∈ mlStateSpaceNonneg Q L KI, (mlActionSet C U KI S).card ≤
      ∑ I ∈ Finset.range L, L * (I + 2) := by
    refine ((Finset.sum_le_sum_of_subset hsub).trans
      (Finset.sum_le_sum (g := fun S : ℤ × ℤ ↦ S.2.toNat + 2) fun S hS ↦
        card_mlActionSet_le_of_nonneg C U KI
          (Finset.mem_Ico.mp (Finset.mem_product.mp hS).2).1)).trans_eq ?_
    rw [Finset.sum_product, Finset.sum_comm, hIco, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Int.toNat_natCast, Finset.sum_const, Finset.card_map,
      Finset.card_range, smul_eq_mul]
  refine (Nat.mul_le_mul_left 2 hle1).trans_eq ?_
  rw [← Finset.mul_sum, show 2 * (L * ∑ I ∈ Finset.range L, (I + 2)) =
    L * (2 * ∑ I ∈ Finset.range L, (I + 2)) by ring, hlin]; ring

/-- Polynomial upper bound on `mlBellmanSweepOpsFloor` for $0 < K_{\mathrm{I}}$:
`mlBellmanSweepOpsFloor C Q L U KI` $\le L^2 (L + \lfloor Q / K_{\mathrm{I}} \rfloor)
(L^2 / 2 + 2 \lfloor Q / K_{\mathrm{I}} \rfloor + 3 L / 2)$. -/
theorem mlBellmanSweepOpsFloor_le_paper_poly (C Q L : ℕ) (U : ℕ → ℕ) {KI : ℝ} (hKI : 0 < KI) :
    (mlBellmanSweepOpsFloor C Q L U KI : ℝ) ≤
      (L : ℝ) ^ 2 * ((L : ℝ) + (⌊(Q : ℝ) / KI⌋ : ℝ)) *
        ((L : ℝ) ^ 2 / 2 + 2 * (⌊(Q : ℝ) / KI⌋ : ℝ) + 3 * (L : ℝ) / 2) := by
  have hQ : 0 ≤ (Q : ℝ) / KI := div_nonneg (Nat.cast_nonneg Q) hKI.le
  have hfl : 0 ≤ ⌊(Q : ℝ) / KI⌋ := Int.floor_nonneg.mpr hQ
  have hfl_cast : ((⌊(Q : ℝ) / KI⌋.toNat : ℕ) : ℝ) = (⌊(Q : ℝ) / KI⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl
  have hneg_le : ∑ S ∈ (mlStateSpaceFloor Q L KI).filter (fun S ↦ S.2 < 0),
      (mlActionSet C U KI S).card ≤ 2 * L * ⌊(Q : ℝ) / KI⌋.toNat := by
    refine (Finset.sum_le_sum fun S hS ↦
      card_mlActionSet_le_two_of_neg C U KI (Finset.mem_filter.mp hS).2).trans_eq ?_
    rw [Finset.sum_const, show (mlStateSpaceFloor Q L KI).filter (fun S ↦ S.2 < 0) =
        Finset.Ico (0 : ℤ) (L : ℤ) ×ˢ Finset.Icc (-⌊(Q : ℝ) / KI⌋) (-1) by
      ext S; simp only [Finset.mem_filter, mem_mlStateSpaceFloor_iff, Finset.mem_product,
        Finset.mem_Ico, Finset.mem_Icc]; omega, card_Ico_zero_mul_Icc_neg, smul_eq_mul]; ring
  have hpos_eq : (mlStateSpaceFloor Q L KI).filter (fun S ↦ ¬ S.2 < 0) =
      mlStateSpaceNonneg Q L KI := by
    ext S; simp only [Finset.mem_filter, mem_mlStateSpaceFloor_iff, mem_mlStateSpaceNonneg_iff hQ]
    omega
  have hneg_real : ((∑ S ∈ (mlStateSpaceFloor Q L KI).filter (fun S ↦ S.2 < 0),
      (mlActionSet C U KI S).card : ℕ) : ℝ) ≤ 2 * (L : ℝ) * (⌊(Q : ℝ) / KI⌋ : ℝ) :=
    (Nat.cast_le.mpr hneg_le).trans_eq (by push_cast; rw [hfl_cast])
  have hpos_real : (2 : ℝ) * ((∑ S ∈ mlStateSpaceNonneg Q L KI,
      (mlActionSet C U KI S).card : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 * ((L : ℝ) + 3) := by
    exact_mod_cast two_mul_sum_card_mlActionSet_nonneg_le C Q L U KI
  have hsum_real : ((∑ S ∈ mlStateSpaceFloor Q L KI, (mlActionSet C U KI S).card : ℕ) : ℝ) ≤
      (L : ℝ) * ((L : ℝ) ^ 2 / 2 + 2 * (⌊(Q : ℝ) / KI⌋ : ℝ) + 3 * (L : ℝ) / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (mlStateSpaceFloor Q L KI) (fun S ↦ S.2 < 0),
      hpos_eq, Nat.cast_add]; linarith
  have hfl0 : (0 : ℝ) ≤ (⌊(Q : ℝ) / KI⌋ : ℝ) := by exact_mod_cast hfl
  rw [mlBellmanSweepOpsFloor_eq, Nat.cast_mul, card_mlStateSpaceFloor hQ, Nat.cast_mul,
    Nat.cast_add, hfl_cast]
  exact (mul_le_mul_of_nonneg_left hsum_real (by positivity)).trans_eq (by ring)

/-- Ceiling-indexed polynomial upper bound on `mlBellmanSweepOps` for $0 < K_{\mathrm{I}}$:
`mlBellmanSweepOps C Q L U KI` $\le L^2 (L + \lceil Q / K_{\mathrm{I}} \rceil)
(L^2 / 2 + 2 \lceil Q / K_{\mathrm{I}} \rceil + 3 L / 2)$. -/
theorem mlBellmanSweepOps_le_ceil_poly (C Q L : ℕ) (U : ℕ → ℕ) {KI : ℝ} (hKI : 0 < KI) :
    (mlBellmanSweepOps C Q L U KI : ℝ) ≤
      (L : ℝ) ^ 2 * ((L : ℝ) + (⌈(Q : ℝ) / KI⌉ : ℝ)) *
        ((L : ℝ) ^ 2 / 2 + 2 * (⌈(Q : ℝ) / KI⌉ : ℝ) + 3 * (L : ℝ) / 2) := by
  have hQ : 0 ≤ (Q : ℝ) / KI := div_nonneg (Nat.cast_nonneg Q) hKI.le
  have hcl : 0 ≤ ⌈(Q : ℝ) / KI⌉ := Int.ceil_nonneg hQ
  have hcl_cast : ((⌈(Q : ℝ) / KI⌉.toNat : ℕ) : ℝ) = (⌈(Q : ℝ) / KI⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hcl
  have hneg_real : ((∑ S ∈ mlStateSpaceNeg Q L KI,
      (mlActionSet C U KI S).card : ℕ) : ℝ) ≤ 2 * (L : ℝ) * (⌈(Q : ℝ) / KI⌉ : ℝ) :=
    (Nat.cast_le.mpr (sum_card_mlActionSet_neg_le C Q L U KI)).trans_eq
      (by push_cast; rw [hcl_cast])
  have hpos_real : (2 : ℝ) * ((∑ S ∈ mlStateSpaceNonneg Q L KI,
      (mlActionSet C U KI S).card : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 * ((L : ℝ) + 3) := by
    exact_mod_cast two_mul_sum_card_mlActionSet_nonneg_le C Q L U KI
  have hsum_real : ((∑ S ∈ mlStateSpace Q L KI, (mlActionSet C U KI S).card : ℕ) : ℝ) ≤
      (L : ℝ) * ((L : ℝ) ^ 2 / 2 + 2 * (⌈(Q : ℝ) / KI⌉ : ℝ) + 3 * (L : ℝ) / 2) := by
    rw [mlStateSpace_eq_neg_union_nonneg,
      Finset.sum_union (disjoint_mlStateSpaceNeg_nonneg Q L KI), Nat.cast_add]; linarith
  have hcl0 : (0 : ℝ) ≤ (⌈(Q : ℝ) / KI⌉ : ℝ) := by exact_mod_cast hcl
  rw [mlBellmanSweepOps_eq, Nat.cast_mul, card_mlStateSpace hQ, Nat.cast_mul, Nat.cast_add,
    hcl_cast]
  exact (mul_le_mul_of_nonneg_left hsum_real (by positivity)).trans_eq (by ring)

/-- Universal dominant-term bound on `mlBellmanSweepOps` for $1 \le L$ and $0 < K_{\mathrm{I}}$:
`mlBellmanSweepOps C Q L U KI` $\le 8 L^2 (Q / K_{\mathrm{I}} + L^2)(Q / K_{\mathrm{I}} + L)$. -/
theorem mlBellmanSweepOps_le_eight_mul (C Q : ℕ) {L : ℕ} (U : ℕ → ℕ) {KI : ℝ}
    (hL : 1 ≤ L) (hKI : 0 < KI) :
    (mlBellmanSweepOps C Q L U KI : ℝ) ≤
      8 * ((L : ℝ) ^ 2 * ((Q : ℝ) / KI + (L : ℝ) ^ 2) * ((Q : ℝ) / KI + (L : ℝ))) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hQ0 : 0 ≤ (Q : ℝ) / KI := div_nonneg (Nat.cast_nonneg Q) hKI.le
  have hcl0 : (0 : ℝ) ≤ (⌈(Q : ℝ) / KI⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg hQ0
  have hcl_le : (⌈(Q : ℝ) / KI⌉ : ℝ) ≤ (Q : ℝ) / KI + 1 := (Int.ceil_lt_add_one _).le
  have hprod : ((L : ℝ) + (⌈(Q : ℝ) / KI⌉ : ℝ)) *
      ((L : ℝ) ^ 2 / 2 + 2 * (⌈(Q : ℝ) / KI⌉ : ℝ) + 3 * (L : ℝ) / 2) ≤
      (2 * ((Q : ℝ) / KI + (L : ℝ))) * (4 * ((Q : ℝ) / KI + (L : ℝ) ^ 2)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  exact (mlBellmanSweepOps_le_ceil_poly C Q L U hKI).trans
    ((mul_le_mul_of_nonneg_left hprod (show 0 ≤ (L : ℝ) ^ 2 by positivity)).trans_eq'
      (by ring) |>.trans_eq (by ring))

/-- Universal dominant-term bound on `mlBellmanSweepOpsFloor` for $1 \le L$ and
$0 < K_{\mathrm{I}}$:
`mlBellmanSweepOpsFloor C Q L U KI` $\le 4 L^2 (Q / K_{\mathrm{I}} + L^2)(Q / K_{\mathrm{I}} + L)$.
-/
theorem mlBellmanSweepOpsFloor_le_four_mul (C Q : ℕ) {L : ℕ} (U : ℕ → ℕ) {KI : ℝ}
    (hL : 1 ≤ L) (hKI : 0 < KI) :
    (mlBellmanSweepOpsFloor C Q L U KI : ℝ) ≤
      4 * ((L : ℝ) ^ 2 * ((Q : ℝ) / KI + (L : ℝ) ^ 2) * ((Q : ℝ) / KI + (L : ℝ))) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hQ0 : 0 ≤ (Q : ℝ) / KI := div_nonneg (Nat.cast_nonneg Q) hKI.le
  have hfl0 : (0 : ℝ) ≤ (⌊(Q : ℝ) / KI⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hQ0
  have hfl_le : (⌊(Q : ℝ) / KI⌋ : ℝ) ≤ (Q : ℝ) / KI := Int.floor_le _
  have hprod : ((L : ℝ) + (⌊(Q : ℝ) / KI⌋ : ℝ)) *
      ((L : ℝ) ^ 2 / 2 + 2 * (⌊(Q : ℝ) / KI⌋ : ℝ) + 3 * (L : ℝ) / 2) ≤
      ((Q : ℝ) / KI + (L : ℝ)) * (4 * ((Q : ℝ) / KI + (L : ℝ) ^ 2)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  exact (mlBellmanSweepOpsFloor_le_paper_poly C Q L U hKI).trans
    ((mul_le_mul_of_nonneg_left hprod (show 0 ≤ (L : ℝ) ^ 2 by positivity)).trans_eq'
      (by ring) |>.trans_eq (by ring))

/-- Asymptotic per-step value-iteration complexity along an arbitrary filter `l`: whenever
$1 \le L(x)$ and $0 < K_{\mathrm{I}}(x)$ eventually along `l`, `mlBellmanSweepOps` is
$O(L^2 (Q / K_{\mathrm{I}} + L^2)(Q / K_{\mathrm{I}} + L))$. -/
theorem mlBellmanSweepOps_isBigO {ι : Type*} {l : Filter ι}
    (C Q L : ι → ℕ) (U : ι → ℕ → ℕ) (KI : ι → ℝ) (hl : ∀ᶠ x in l, 1 ≤ L x ∧ 0 < KI x) :
    (fun x ↦ (mlBellmanSweepOps (C x) (Q x) (L x) (U x) (KI x) : ℝ)) =O[l]
      (fun x ↦ (L x : ℝ) ^ 2 * ((Q x : ℝ) / KI x + (L x : ℝ) ^ 2) *
        ((Q x : ℝ) / KI x + (L x : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 8 (hl.mono fun x ⟨hL, hKI⟩ ↦ ?_)
  have hQ0 : 0 ≤ (Q x : ℝ) / KI x := div_nonneg (Nat.cast_nonneg _) hKI.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact mlBellmanSweepOps_le_eight_mul (C x) (Q x) (U x) hL hKI

/-- Asymptotic per-step value-iteration complexity of `mlBellmanSweepOpsFloor` along an arbitrary
filter `l`: whenever $1 \le L(x)$ and $0 < K_{\mathrm{I}}(x)$ eventually along `l`,
`mlBellmanSweepOpsFloor` is $O(L^2 (Q / K_{\mathrm{I}} + L^2)(Q / K_{\mathrm{I}} + L))$. -/
theorem mlBellmanSweepOpsFloor_isBigO {ι : Type*} {l : Filter ι}
    (C Q L : ι → ℕ) (U : ι → ℕ → ℕ) (KI : ι → ℝ) (hl : ∀ᶠ x in l, 1 ≤ L x ∧ 0 < KI x) :
    (fun x ↦ (mlBellmanSweepOpsFloor (C x) (Q x) (L x) (U x) (KI x) : ℝ)) =O[l]
      (fun x ↦ (L x : ℝ) ^ 2 * ((Q x : ℝ) / KI x + (L x : ℝ) ^ 2) *
        ((Q x : ℝ) / KI x + (L x : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 4 (hl.mono fun x ⟨hL, hKI⟩ ↦ ?_)
  have hQ0 : 0 ≤ (Q x : ℝ) / KI x := div_nonneg (Nat.cast_nonneg _) hKI.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact mlBellmanSweepOpsFloor_le_four_mul (C x) (Q x) (U x) hL hKI

private lemma eventually_iwLevelSizeReal_pos :
    ∀ᶠ p : ℕ × ℕ × ℕ in Filter.atTop, 1 ≤ p.2.2 ∧ 0 < iwLevelSizeReal p.1 p.2.2 := by
  refine Filter.eventually_atTop.mpr ⟨(1, 0, 1), fun p hp ↦ ⟨hp.2.2, ?_⟩⟩
  rw [iwLevelSizeReal_def]
  exact div_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1)
    (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp.2.2)

/-- Unconditional `Filter.atTop` complexity bound on $(C, Q, L) \in \mathbb{N} \times \mathbb{N}
\times \mathbb{N}$ under $K_{\mathrm{I}} = C / L$: `mlBellmanSweepOps` is
$O(L^2 (Q / K_{\mathrm{I}} + L^2)(Q / K_{\mathrm{I}} + L))$. -/
theorem mlBellmanSweepOps_isBigO_atTop (U : ℕ × ℕ × ℕ → ℕ → ℕ) :
    (fun p : ℕ × ℕ × ℕ ↦
      (mlBellmanSweepOps p.1 p.2.1 p.2.2 (U p) (iwLevelSizeReal p.1 p.2.2) : ℝ)) =O[Filter.atTop]
    (fun p : ℕ × ℕ × ℕ ↦ (p.2.2 : ℝ) ^ 2 *
      ((p.2.1 : ℝ) / iwLevelSizeReal p.1 p.2.2 + (p.2.2 : ℝ) ^ 2) *
      ((p.2.1 : ℝ) / iwLevelSizeReal p.1 p.2.2 + (p.2.2 : ℝ))) := by
  exact mlBellmanSweepOps_isBigO (ι := ℕ × ℕ × ℕ) (l := Filter.atTop) (fun p ↦ p.1)
    (fun p ↦ p.2.1) (fun p ↦ p.2.2) U (fun p ↦ iwLevelSizeReal p.1 p.2.2)
    eventually_iwLevelSizeReal_pos

/-- Unconditional `Filter.atTop` complexity bound for `mlBellmanSweepOpsFloor` on
$(C, Q, L) \in \mathbb{N} \times \mathbb{N} \times \mathbb{N}$ under $K_{\mathrm{I}} = C / L$. -/
theorem mlBellmanSweepOpsFloor_isBigO_atTop (U : ℕ × ℕ × ℕ → ℕ → ℕ) :
    (fun p : ℕ × ℕ × ℕ ↦
      (mlBellmanSweepOpsFloor p.1 p.2.1 p.2.2 (U p) (iwLevelSizeReal p.1 p.2.2) : ℝ))
      =O[Filter.atTop]
    (fun p : ℕ × ℕ × ℕ ↦ (p.2.2 : ℝ) ^ 2 *
      ((p.2.1 : ℝ) / iwLevelSizeReal p.1 p.2.2 + (p.2.2 : ℝ) ^ 2) *
      ((p.2.1 : ℝ) / iwLevelSizeReal p.1 p.2.2 + (p.2.2 : ℝ))) := by
  exact mlBellmanSweepOpsFloor_isBigO (ι := ℕ × ℕ × ℕ) (l := Filter.atTop) (fun p ↦ p.1)
    (fun p ↦ p.2.1) (fun p ↦ p.2.2) U (fun p ↦ iwLevelSizeReal p.1 p.2.2)
    eventually_iwLevelSizeReal_pos

/-- Moderate-queue $O(L^5)$ specialization under $K_{\mathrm{I}} = C(L) / L$: whenever
$1 \le C(L)$ eventually and $Q(L) = O(C(L))$ as $L \to \infty$, `mlBellmanSweepOps` is $O(L^5)$. -/
theorem mlBellmanSweepOps_isBigO_pow_five {C Q : ℕ → ℕ} (U : ℕ → ℕ → ℕ)
    (hC : ∀ᶠ L in Filter.atTop, 1 ≤ C L)
    (hQ : (fun L : ℕ ↦ (Q L : ℝ)) =O[Filter.atTop] (fun L : ℕ ↦ (C L : ℝ))) :
    (fun L ↦ (mlBellmanSweepOps (C L) (Q L) L (U L) (iwLevelSizeReal (C L) L) : ℝ))
      =O[Filter.atTop] (fun L : ℕ ↦ (L : ℝ) ^ 5) := by
  obtain ⟨M, hM_pos, hM⟩ := Asymptotics.isBigO_iff'.mp hQ
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp hM
  refine Asymptotics.IsBigO.of_bound (8 * (M + 1) ^ 2)
    (Filter.eventually_atTop.mpr ⟨max (max L₁ L₂) 1, fun L hL ↦ ?_⟩)
  have hL_ge1 : 1 ≤ L := (le_max_right _ 1).trans hL
  have hCL_ge1 : 1 ≤ C L := hL₁ L (((le_max_left L₁ L₂).trans (le_max_left _ 1)).trans hL)
  have hQL_le : (Q L : ℝ) ≤ M * (C L : ℝ) := by
    have h := hL₂ L (((le_max_right L₁ L₂).trans (le_max_left _ 1)).trans hL)
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  have hC_pos : (0 : ℝ) < (C L : ℝ) :=
    by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hCL_ge1
  have hL_pos : (0 : ℝ) < (L : ℝ) :=
    by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hL_ge1
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
  have hLsq : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hKI_pos : 0 < iwLevelSizeReal (C L) L := by
    rw [iwLevelSizeReal_def]; exact div_pos hC_pos hL_pos
  have hratio : (Q L : ℝ) / iwLevelSizeReal (C L) L ≤ M * (L : ℝ) := by
    rw [iwLevelSizeReal_def, div_div_eq_mul_div, div_le_iff₀ hC_pos]
    linarith [mul_le_mul_of_nonneg_right hQL_le hL_pos.le]
  have hQ0 : 0 ≤ (Q L : ℝ) / iwLevelSizeReal (C L) L := div_nonneg (Nat.cast_nonneg _) hKI_pos.le
  have hprod : ((Q L : ℝ) / iwLevelSizeReal (C L) L + (L : ℝ) ^ 2) *
      ((Q L : ℝ) / iwLevelSizeReal (C L) L + (L : ℝ)) ≤
      ((M + 1) * (L : ℝ) ^ 2) * ((M + 1) * (L : ℝ)) :=
    mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (mlBellmanSweepOps_le_eight_mul (C L) (Q L) (U L) hL_ge1 hKI_pos).trans
    ((mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8 * (L : ℝ) ^ 2 by positivity)).trans_eq'
      (by ring) |>.trans_eq (by ring))

/-- Scaling sandwich for $P(c, q) = c^2 (q + c^2)(q + c)$ under $C = k L, Q = k Q'$ ($k \ge 1$):
$k^4 P(L, Q') \le P(k L, k Q') \le k^5 P(L, Q')$, and $(k L)^5 = k^5 L^5$. -/
theorem complexity_poly_scaling_bounds {k : ℕ} (hk : 1 ≤ k) (L Q' : ℕ) :
    (k : ℝ) ^ 4 * ((L : ℝ) ^ 2 * ((Q' : ℝ) + (L : ℝ) ^ 2) * ((Q' : ℝ) + (L : ℝ))) ≤
      ((k * L : ℕ) : ℝ) ^ 2 * (((k * Q' : ℕ) : ℝ) + ((k * L : ℕ) : ℝ) ^ 2) *
        (((k * Q' : ℕ) : ℝ) + ((k * L : ℕ) : ℝ)) ∧
    ((k * L : ℕ) : ℝ) ^ 2 * (((k * Q' : ℕ) : ℝ) + ((k * L : ℕ) : ℝ) ^ 2) *
        (((k * Q' : ℕ) : ℝ) + ((k * L : ℕ) : ℝ)) ≤
      (k : ℝ) ^ 5 * ((L : ℝ) ^ 2 * ((Q' : ℝ) + (L : ℝ) ^ 2) * ((Q' : ℝ) + (L : ℝ))) ∧
    ((k * L : ℕ) : ℝ) ^ 5 = (k : ℝ) ^ 5 * (L : ℝ) ^ 5 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hQ0 : (0 : ℝ) ≤ (Q' : ℝ) := Nat.cast_nonneg Q'
  push_cast; refine ⟨?_, ?_, by ring⟩
  · exact (mul_le_mul_of_nonneg_left (by nlinarith : (Q' : ℝ) + (L : ℝ) ^ 2 ≤
        (Q' : ℝ) + (k : ℝ) * (L : ℝ) ^ 2)
      (show 0 ≤ (k : ℝ) ^ 4 * (L : ℝ) ^ 2 * ((Q' : ℝ) + (L : ℝ)) by positivity)).trans_eq'
      (by ring) |>.trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (by nlinarith : (Q' : ℝ) + (k : ℝ) * (L : ℝ) ^ 2 ≤
        (k : ℝ) * ((Q' : ℝ) + (L : ℝ) ^ 2))
      (show 0 ≤ (k : ℝ) ^ 4 * (L : ℝ) ^ 2 * ((Q' : ℝ) + (L : ℝ)) by positivity)).trans_eq'
      (by ring) |>.trans_eq (by ring)

/-- Exact degree-five complexity-reduction ratios $(C / L)^5$ at $C = 100$ for
$L \in \{50, 20, 10\}$ (level widths $K_{\mathrm{I}} \in \{2, 5, 10\}$): $32$, $3125$, and
$100000$. -/
theorem degree_five_reduction_benchmarks :
    100 ^ 5 / 50 ^ 5 = 32 ∧ 100 ^ 5 / 20 ^ 5 = 3125 ∧ 100 ^ 5 / 10 ^ 5 = 100000 := by omega

/-! ### Fixed-Threshold Benchmark Policies (`bulkSetupPolicy` and `staggeredThresholdPolicy`) -/

/-- Square-root-staffed static-on server threshold $C_{\mathrm{s}}(\rho) = \rho + \sqrt{\rho}$. -/
def staticOnThreshold (rho : ℝ) : ℝ := rho + Real.sqrt rho
/-- Explicit definition of `staticOnThreshold`. -/
theorem staticOnThreshold_def (rho : ℝ) : staticOnThreshold rho = rho + Real.sqrt rho := by rfl
/-- Evaluation of `staticOnThreshold` at offered load $\rho$. -/
@[simp] theorem staticOnThreshold_apply (rho : ℝ) :
    staticOnThreshold rho = rho + Real.sqrt rho := by rfl

/-- For every nonnegative offered load $\rho \ge 0$, `staticOnThreshold rho` is nonnegative. -/
theorem staticOnThreshold_nonneg {rho : ℝ} (hrho : 0 ≤ rho) : 0 ≤ staticOnThreshold rho := by
  rw [staticOnThreshold_def]; exact add_nonneg hrho (Real.sqrt_nonneg rho)

/-- First guard predicate $b + \max(i, 0) \le C_{\mathrm{s}}$ on $s = (b, i)$. -/
def BulkCase1 (Cs : ℤ) (s : ℤ × ℤ) : Prop := s.1 + max s.2 0 ≤ Cs
/-- Explicit definition of `BulkCase1`. -/
theorem bulkCase1_def (Cs : ℤ) (s : ℤ × ℤ) : BulkCase1 Cs s = (s.1 + max s.2 0 ≤ Cs) := by rfl
/-- Characterization of `BulkCase1 Cs s`. -/
@[simp] theorem bulkCase1_iff {Cs : ℤ} {s : ℤ × ℤ} : BulkCase1 Cs s ↔ s.1 + max s.2 0 ≤ Cs := by rfl

/-- Second guard predicate $C_{\mathrm{s}} < b + i \land -k < i$ on $s = (b, i)$. -/
def BulkCase2 (Cs k : ℤ) (s : ℤ × ℤ) : Prop := Cs < s.1 + s.2 ∧ -k < s.2
/-- Explicit definition of `BulkCase2`. -/
theorem bulkCase2_def (Cs k : ℤ) (s : ℤ × ℤ) :
    BulkCase2 Cs k s = (Cs < s.1 + s.2 ∧ -k < s.2) := by rfl
/-- Characterization of `BulkCase2 Cs k s`. -/
@[simp] theorem bulkCase2_iff {Cs k : ℤ} {s : ℤ × ℤ} :
    BulkCase2 Cs k s ↔ Cs < s.1 + s.2 ∧ -k < s.2 := by rfl

/-- Third guard predicate $C_{\mathrm{s}} < b \land i \le -k$ on $s = (b, i)$. -/
def BulkCase3 (Cs k : ℤ) (s : ℤ × ℤ) : Prop := Cs < s.1 ∧ s.2 ≤ -k
/-- Explicit definition of `BulkCase3`. -/
theorem bulkCase3_def (Cs k : ℤ) (s : ℤ × ℤ) : BulkCase3 Cs k s = (Cs < s.1 ∧ s.2 ≤ -k) := by rfl
/-- Characterization of `BulkCase3 Cs k s`. -/
@[simp] theorem bulkCase3_iff {Cs k : ℤ} {s : ℤ × ℤ} :
    BulkCase3 Cs k s ↔ Cs < s.1 ∧ s.2 ≤ -k := by rfl

/-- Non-exhaustiveness witness for `BulkCase1`, `BulkCase2`, and `BulkCase3`: at $C = 100, Q = 100,
C_{\mathrm{s}} = 35, k = 2$, the valid state $s = (36, -1) \in \mathcal{S}$ satisfies none of the
three guards. -/
theorem not_bulkCases_exhaustive_counterexample :
    ((36 : ℤ), (-1 : ℤ)) ∈ basicStateSpace 100 100 ∧
      ¬ BulkCase1 35 (36, -1) ∧ ¬ BulkCase2 35 2 (36, -1) ∧ ¬ BulkCase3 35 2 (36, -1) := by
  rw [mem_basicStateSpace_iff, bulkCase1_iff, bulkCase2_iff, bulkCase3_iff]; omega

/-- Action-infeasibility witness for setting $a = |i|$ when $b + i > C_{\mathrm{s}}$ and $i \ge 0$:
at $C = 100, Q = 100, C_{\mathrm{s}} = 35$, the valid state $s = (90, 10) \in \mathcal{S}$
satisfies $35 < b + i$ and $0 \le i$, yet $|i| = 10 \notin \mathcal{A}_s^{\mathrm{full}} =
\{-10, \ldots, 0\}$. -/
theorem stagPaper_infeasible_counterexample :
    ((90 : ℤ), (10 : ℤ)) ∈ basicStateSpace 100 100 ∧
      (35 : ℤ) < (90 : ℤ) + (10 : ℤ) ∧ (0 : ℤ) ≤ (10 : ℤ) ∧
      |(10 : ℤ)| ∉ basicFullActionSet 100 (90, 10) := by
  rw [mem_basicStateSpace_iff, mem_basicFullActionSet_iff]; norm_num

/-- Exhaustiveness of `BulkCase1`, `BulkCase2`, and `BulkCase3` at threshold $k = 1$: every pair
$s = (b, i) \in \mathbb{Z} \times \mathbb{Z}$ satisfies at least one of the three guards. -/
theorem bulkCases_exhaustive_one (Cs : ℤ) (s : ℤ × ℤ) :
    BulkCase1 Cs s ∨ BulkCase2 Cs 1 s ∨ BulkCase3 Cs 1 s := by
  rw [bulkCase1_iff, bulkCase2_iff, bulkCase3_iff]; omega

/-- Total bulk-setup threshold policy on $s = (b, i)$: powers on all $C - b$ `off` servers whenever
$C_{\mathrm{s}} < b$ and $i \le -k$, and otherwise returns $\max(C_{\mathrm{s}} - b, 0) -
\max(i, 0)$. Matches all three branches of the fixed-threshold bulk-setup specification at $k = 1$
and stays action-feasible for every $k \in \mathbb{N}$. -/
def bulkSetupPolicy (C Cs k : ℕ) (s : ℤ × ℤ) : ℤ :=
  if (Cs : ℤ) < s.1 ∧ s.2 ≤ -(k : ℤ) then (C : ℤ) - s.1
  else max ((Cs : ℤ) - s.1) 0 - max s.2 0

/-- Explicit definition of `bulkSetupPolicy`. -/
theorem bulkSetupPolicy_def (C Cs k : ℕ) (s : ℤ × ℤ) :
    bulkSetupPolicy C Cs k s =
      if (Cs : ℤ) < s.1 ∧ s.2 ≤ -(k : ℤ) then (C : ℤ) - s.1
      else max ((Cs : ℤ) - s.1) 0 - max s.2 0 := by rfl

/-- Under `BulkCase1` ($b + \max(i, 0) \le C_{\mathrm{s}}$), `bulkSetupPolicy C Cs k (b, i)` equals
$C_{\mathrm{s}} - b - \max(i, 0)$ for every $k \in \mathbb{N}$. -/
theorem bulkSetupPolicy_of_case1 (C Cs k : ℕ) {s : ℤ × ℤ} (h1 : BulkCase1 (Cs : ℤ) s) :
    bulkSetupPolicy C Cs k s = (Cs : ℤ) - s.1 - max s.2 0 := by
  rw [bulkCase1_iff] at h1; rw [bulkSetupPolicy_def]; split_ifs <;> omega

/-- Under `BulkCase2` at $k = 1$ ($C_{\mathrm{s}} < b + i \land -1 < i$),
`bulkSetupPolicy C Cs 1 (b, i)` equals $\max(C_{\mathrm{s}} - b, 0) - i$. -/
theorem bulkSetupPolicy_of_case2_one (C Cs : ℕ) {s : ℤ × ℤ} (h2 : BulkCase2 (Cs : ℤ) 1 s) :
    bulkSetupPolicy C Cs 1 s = max ((Cs : ℤ) - s.1) 0 - s.2 := by
  rw [bulkCase2_iff] at h2; rw [bulkSetupPolicy_def]; split_ifs <;> omega

/-- When $0 \le i$ and $1 \le k$, `bulkSetupPolicy C Cs k (b, i)` equals
$\max(C_{\mathrm{s}} - b, 0) - i$. -/
theorem bulkSetupPolicy_of_nonneg_iw (C Cs : ℕ) {k : ℕ} (hk : 1 ≤ k) {s : ℤ × ℤ} (hi : 0 ≤ s.2) :
    bulkSetupPolicy C Cs k s = max ((Cs : ℤ) - s.1) 0 - s.2 := by
  rw [bulkSetupPolicy_def]; split_ifs <;> omega

/-- Under `BulkCase3` ($C_{\mathrm{s}} < b \land i \le -k$), `bulkSetupPolicy C Cs k (b, i)` powers
on all $C - b$ `off` servers. -/
theorem bulkSetupPolicy_of_case3 (C Cs k : ℕ) {s : ℤ × ℤ} (h3 : BulkCase3 (Cs : ℤ) (k : ℤ) s) :
    bulkSetupPolicy C Cs k s = (C : ℤ) - s.1 := by
  rw [bulkCase3_iff] at h3; rw [bulkSetupPolicy_def]; simp [h3]

/-- Action feasibility of `bulkSetupPolicy`: for all $C_{\mathrm{s}} \le C$, $k \in \mathbb{N}$, and
$s \in \mathcal{S}$, `bulkSetupPolicy C Cs k s` belongs to `basicFullActionSet C s`. -/
theorem bulkSetupPolicy_mem_basicFullActionSet {C Q Cs : ℕ} (k : ℕ) (hCs : Cs ≤ C) {s : ℤ × ℤ}
    (hs : s ∈ basicStateSpace C Q) :
    bulkSetupPolicy C Cs k s ∈ basicFullActionSet C s := by
  rw [mem_basicStateSpace_iff] at hs
  rw [mem_basicFullActionSet_iff, bulkSetupPolicy_def]; split_ifs <;> omega

/-- At $C_{\mathrm{s}} = C$, `bulkSetupPolicy C C k s` belongs to `basicActionSet C s` for every
$s \in \mathcal{S}$. -/
theorem bulkSetupPolicy_mem_basicActionSet {C Q : ℕ} (k : ℕ) {s : ℤ × ℤ}
    (hs : s ∈ basicStateSpace C Q) :
    bulkSetupPolicy C C k s ∈ basicActionSet C s := by
  rw [mem_basicStateSpace_iff] at hs
  rw [mem_basicActionSet_iff, bulkSetupPolicy_def]; split_ifs <;> omega

/-- Total staggered-setup threshold policy on $s = (b, i)$: places
$\max(C_{\mathrm{s}} - b, \min(|i|, C - b))$ servers into `setup` when $i < 0$ (matching one setup
server per waiting job while maintaining at least $C_{\mathrm{s}}$ powered-on servers), and returns
$\max(C_{\mathrm{s}} - b, 0) - i$ when $i \ge 0$. -/
def staggeredThresholdPolicy (C Cs : ℕ) (s : ℤ × ℤ) : ℤ :=
  if s.2 < 0 then max ((Cs : ℤ) - s.1) (min (-s.2) ((C : ℤ) - s.1))
  else max ((Cs : ℤ) - s.1) 0 - s.2

/-- Explicit definition of `staggeredThresholdPolicy`. -/
theorem staggeredThresholdPolicy_def (C Cs : ℕ) (s : ℤ × ℤ) :
    staggeredThresholdPolicy C Cs s =
      if s.2 < 0 then max ((Cs : ℤ) - s.1) (min (-s.2) ((C : ℤ) - s.1))
      else max ((Cs : ℤ) - s.1) 0 - s.2 := by rfl

/-- On waiting states $s = (b, i)$ with $i < 0$, $C_{\mathrm{s}} \le b$, and $|i| \le C - b$,
`staggeredThresholdPolicy` places exactly $|i|$ servers in `setup`. -/
theorem staggeredThresholdPolicy_of_neg {C Cs : ℕ} {s : ℤ × ℤ}
    (hi : s.2 < 0) (hCs : (Cs : ℤ) ≤ s.1) (hcap : -s.2 ≤ (C : ℤ) - s.1) :
    staggeredThresholdPolicy C Cs s = |s.2| := by
  rw [staggeredThresholdPolicy_def, abs_of_neg hi]; split_ifs; omega

/-- For every $C, C_{\mathrm{s}} \in \mathbb{N}$ and $s = (b, i) \in \mathbb{Z} \times \mathbb{Z}$,
`staggeredThresholdPolicy C Cs s` keeps at least $C_{\mathrm{s}}$ servers powered on:
$C_{\mathrm{s}} \le b + i^+ + \pi_{\mathrm{stag}}(b, i)$. -/
theorem staggeredThresholdPolicy_maintains_staticOn (C Cs : ℕ) (s : ℤ × ℤ) :
    (Cs : ℤ) ≤ s.1 + max s.2 0 + staggeredThresholdPolicy C Cs s := by
  rw [staggeredThresholdPolicy_def]; split_ifs <;> omega

/-- Action feasibility of `staggeredThresholdPolicy`: for all $C_{\mathrm{s}} \le C$ and
$s \in \mathcal{S}$, `staggeredThresholdPolicy C Cs s` belongs to `basicFullActionSet C s`. -/
theorem staggeredThresholdPolicy_mem_basicFullActionSet {C Q Cs : ℕ} (hCs : Cs ≤ C) {s : ℤ × ℤ}
    (hs : s ∈ basicStateSpace C Q) :
    staggeredThresholdPolicy C Cs s ∈ basicFullActionSet C s := by
  rw [mem_basicStateSpace_iff] at hs
  rw [mem_basicFullActionSet_iff, staggeredThresholdPolicy_def]; split_ifs <;> omega

/-- Whenever $s \in \mathcal{S}$ satisfies $b + \max(-i, 0) \le C$ and $C_{\mathrm{s}} \le C$,
`staggeredThresholdPolicy C Cs s` belongs to `staggeredActionSet C s`. -/
theorem staggeredThresholdPolicy_mem_staggeredActionSet {C Q Cs : ℕ} (hCs : Cs ≤ C) {s : ℤ × ℤ}
    (hs : s ∈ basicStateSpace C Q) (hcap : s.1 + max (-s.2) 0 ≤ (C : ℤ)) :
    staggeredThresholdPolicy C Cs s ∈ staggeredActionSet C s := by
  rw [mem_basicStateSpace_iff] at hs
  rw [mem_staggeredActionSet_iff, staggeredThresholdPolicy_def]; split_ifs <;> omega

end Papers.arxiv_2108_01292
