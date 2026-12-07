module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09149.Staircase

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Combinatorial Decomposition of Staircase Intervals and Recursion for $\widetilde{B}(k, m)$

This module formalizes the combinatorial decomposition of shifted staircase intervals $I_{k, m}$ in
Young's lattice and the resulting quadratic recursion for the weighted Catalan sum
$\widetilde{B}(k, m)$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».fallingFactorial`, `Papers.«arxiv-2107.09149».tildeB`:
  integer falling factorial $(p)_q$, weighted staircase-interval sum $\widetilde{B}(k, m)$, base
  evaluations (`tildeB_zero_left`, `tildeB_one_left`), positivity (`tildeB_pos`), and the bridge
  `growthConst_eq_mul_tildeB` to `growthConst k`.
- `Papers.«arxiv-2107.09149».barLowerDiagram`, `Papers.«arxiv-2107.09149».barUpperDiagram`,
  `Papers.«arxiv-2107.09149».clippedBarUpperDiagram`: box-addition interval decomposition
  $[\mu, \lambda] = [\bar\mu, \lambda] \sqcup [\mu, \bar\lambda]$ in both meet-clipped
  (`icc_eq_union_barLowerDiagram_clippedBarUpperDiagram`) and literal
  (`icc_eq_union_barLowerDiagram_barUpperDiagram`,
  `icc_eq_union_barLowerDiagram_barUpperDiagram_iff`) forms.
- `Papers.«arxiv-2107.09149».alphaDiagram`, `Papers.«arxiv-2107.09149».betaDiagram`,
  `Papers.«arxiv-2107.09149».staircaseInterval_eq_biUnion_alpha_beta`: boundary partitions
  $\alpha_{k, m}(r), \beta_{k, m}(r) \in \Lambda(k)$, the disjoint union
  $I_{k, m} = \bigsqcup_{1 \le r \le k} [\alpha_{k, m}(r), \beta_{k, m}(r)]$, and the worked
  $I_{5, 1}$ example (`staircaseInterval_five_one_decomp`, `card_pieces_five_one`).
- `Papers.«arxiv-2107.09149».concatStaircase`,
  `Papers.«arxiv-2107.09149».staircaseProdEquivAlphaBeta`,
  `Papers.«arxiv-2107.09149».tildeB_recursion`: row-concatenation equivalence
  $I_{k - r, r + m} \times I_{r - 1, m} \simeq [\alpha_{k, m}(r), \beta_{k, m}(r)]$ and the
  quadratic recursion for $\widetilde{B}(k, m)$.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 4 (pp. 10–11, lines 699–717, 940, 961): `fallingFactorial`, `tildeB`,
  `tildeB_zero_left`, `tildeB_one_left`, `growthConst_eq_mul_tildeB`.
- Section 4 (p. 11, lines 719–738, `\label{L:sum2}`): `barLowerDiagram`, `barUpperDiagram`,
  `clippedBarUpperDiagram`, `icc_eq_union_barLowerDiagram_barUpperDiagram`,
  `icc_eq_union_barLowerDiagram_clippedBarUpperDiagram`,
  `counterexample_icc_barUpperDiagram_literal`.
- Section 4 (pp. 11–13, lines 740–901, `\label{Eq:Ikm_decomp}`): `alphaDiagram`, `betaDiagram`,
  `icc_alphaDiagram_betaDiagram_one_step`, `pairwiseDisjoint_icc_alphaDiagram_betaDiagram`,
  `staircaseInterval_eq_biUnion_alpha_beta`, `staircaseInterval_five_one_decomp`,
  `card_pieces_five_one`.
- Section 4 (pp. 13–14, lines 903–956, `\label{L:I2alpha_beta}`, `\label{P:tildeBkm}`):
  `concatStaircase`, `staircaseProdEquivAlphaBeta`, `descFactorial_add_factorization`,
  `tildeB_mul_tildeB_div`, `tildeB_recursion`.

## Formalization notes

- In `arXiv:2107.09149v1`, Section 4, Lemma 4.5 (`\label{L:sum2}`, lines 719–734), $\bar\lambda$ is
  defined with $\bar\lambda_i = \mu_r$ for $r \le i \le k$ without clipping against $\lambda_i$
  (compare $\max(\mu_i, \lambda_r)$ in Lemma 3.2) or assuming $\mu_r \le \lambda_k$. When
  $\lambda_k < \mu_r$ — e.g. $k = 3$, $r = 2$, $\mu = (3, 2, 1) \in \Lambda(3)$, and
  $\lambda = (3, 3, 1) \in \Lambda(3)$ (`counterexample_icc_barUpperDiagram_literal`) — we have
  $\bar\lambda = (3, 2, 2) \notin [\mu, \lambda]$, hence
  $[\mu, \bar\lambda] \nsubseteq [\mu, \lambda]$.
  Replacing $\mu_r$ by $\min(\lambda_i, \mu_r)$ (`clippedBarUpperDiagram`), or requiring
  $\mu_r \le \lambda_k$ (`icc_eq_union_barLowerDiagram_barUpperDiagram_iff`), restores the split;
  on line 759, $\lambda = \beta_{k, m}(1) = (m + k)^k$ is rectangular so $\mu_r < \lambda_k$ holds.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2107_09149

/-! ### 1. Falling Factorials and the Combinatorial Sum $\widetilde{B}(k, m)$ -/

/-- Integer falling factorial $(p)_q = \prod_{j=0}^{q-1} (p - j)$ for `p : ℤ` and `q : ℕ`. -/
def fallingFactorial (p : ℤ) (q : ℕ) : ℤ := ∏ j ∈ Finset.range q, (p - j)
/-- Unfolding lemma for `fallingFactorial`. -/
theorem fallingFactorial_def (p : ℤ) (q : ℕ) :
    fallingFactorial p q = ∏ j ∈ Finset.range q, (p - j) := rfl
/-- Empty falling factorial $(p)_0 = 1$. -/
@[simp, grind =] theorem fallingFactorial_zero (p : ℤ) : fallingFactorial p 0 = 1 := by
  simp [fallingFactorial_def]
/-- Length-one falling factorial $(p)_1 = p$. -/
@[simp, grind =] theorem fallingFactorial_one (p : ℤ) : fallingFactorial p 1 = p := by
  simp [fallingFactorial_def]
/-- Step relation $(p)_{q + 1} = (p)_q (p - q)$. -/
theorem fallingFactorial_succ (p : ℤ) (q : ℕ) :
    fallingFactorial p (q + 1) = fallingFactorial p q * (p - q) := by
  rw [fallingFactorial_def, Finset.prod_range_succ, ← fallingFactorial_def]

/-- On nonnegative integer first arguments, `fallingFactorial (n : ℤ) q` agrees with
`(n.descFactorial q : ℤ)` for all `n q : ℕ`. -/
@[simp, grind =] theorem fallingFactorial_natCast (n q : ℕ) :
    fallingFactorial (n : ℤ) q = (n.descFactorial q : ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [fallingFactorial_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    rcases le_or_gt q n with hqn | hnq
    · rw [Nat.cast_sub hqn, mul_comm]
    · rw [Nat.descFactorial_of_lt hnq]; simp

/-- Falling-factorial factorization $(m + k)_k = (m + r)(m + k)_{k - r}(m + r - 1)_{r - 1}$. -/
theorem descFactorial_add_factorization {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    (m + k).descFactorial k =
      (m + r) * (m + k).descFactorial (k - r) * (m + r - 1).descFactorial (r - 1) := by
  simp_rw [Nat.descFactorial_eq_prod_range]
  rw [show Finset.range k = Finset.range (k - r + 1 + (r - 1)) from
      congrArg Finset.range (by omega),
    Finset.prod_range_add _ (k - r + 1) (r - 1), Finset.prod_range_succ,
    show m + k - (k - r) = m + r by omega,
    show (∏ x ∈ Finset.range (r - 1), (m + k - (k - r + 1 + x))) =
      ∏ x ∈ Finset.range (r - 1), (m + r - 1 - x) from Finset.prod_congr rfl fun _ _ ↦ by omega]
  ring

/-- Integer `fallingFactorial` form of $(m + k)_k = (m + r)(m + k)_{k - r}(m + r - 1)_{r - 1}$. -/
theorem fallingFactorial_add_factorization {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    fallingFactorial (m + k : ℤ) k = (m + r : ℤ) * fallingFactorial (m + k : ℤ) (k - r) *
      fallingFactorial (m + r - 1 : ℤ) (r - 1) := by
  rw [show (m + k : ℤ) = ((m + k : ℕ) : ℤ) by push_cast; rfl,
    show (m + r - 1 : ℤ) = ((m + r - 1 : ℕ) : ℤ) by omega,
    fallingFactorial_natCast, fallingFactorial_natCast, fallingFactorial_natCast,
    descFactorial_add_factorization hr1 hrk m]
  push_cast; ring

/-- Weighted sum $\widetilde{B}(k, m) = \frac{1}{(m + k)_k} \sum_{\lambda \in I_{k, m}}
\prod_{i=1}^k \lambda_i^{-1}$ over the shifted staircase interval `staircaseInterval k m`. -/
noncomputable def tildeB (k m : ℕ) : ℚ :=
  (((m + k).descFactorial k : ℚ))⁻¹ *
    ∑ lam ∈ staircaseInterval k m, ∏ i : Fin k, (lam.rowLen i : ℚ)⁻¹
/-- Unfolding lemma for `tildeB`. -/
theorem tildeB_def (k m : ℕ) :
    tildeB k m = (((m + k).descFactorial k : ℚ))⁻¹ *
      ∑ lam ∈ staircaseInterval k m, ∏ i : Fin k, (lam.rowLen i : ℚ)⁻¹ := rfl

/-- Expression of `tildeB k m` with `fallingFactorial (m + k : ℤ) k` in the denominator. -/
theorem tildeB_eq_fallingFactorial (k m : ℕ) :
    tildeB k m = (fallingFactorial (m + k : ℤ) k : ℚ)⁻¹ *
      ∑ lam ∈ staircaseInterval k m, ∏ i : Fin k, (lam.rowLen i : ℚ)⁻¹ := by
  rw [tildeB_def, show (m + k : ℤ) = ((m + k : ℕ) : ℤ) by push_cast; rfl,
    fallingFactorial_natCast, Int.cast_natCast]

/-- Base value $\widetilde{B}(0, m) = 1$. -/
@[simp, grind =] theorem tildeB_zero_left (m : ℕ) : tildeB 0 m = 1 := by simp [tildeB_def]

/-- For `k = 1`, `staircaseDiagram 1 m` coincides with `rectDiagram 1 (m + 1)`. -/
@[grind =] theorem staircaseDiagram_one_left (m : ℕ) :
    staircaseDiagram 1 m = rectDiagram 1 (m + 1) :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_staircaseDiagram, rowLen_rectDiagram]; split_ifs <;> omega

/-- For `k = 1`, the staircase interval $I_{1, m}$ is the singleton $\{(m + 1)\}$. -/
@[grind =] theorem staircaseInterval_one_left (m : ℕ) :
    staircaseInterval 1 m = {rectDiagram 1 (m + 1)} := by
  rw [staircaseInterval_def, staircaseDiagram_one_left, Finset.Icc_self]

/-- Base evaluation $\widetilde{B}(1, m) = \frac{1}{(m + 1)^2}$. -/
@[simp, grind =] theorem tildeB_one_left (m : ℕ) : tildeB 1 m = 1 / ((m + 1 : ℚ) ^ 2) := by
  rw [tildeB_def, staircaseInterval_one_left, Finset.sum_singleton, Fin.prod_univ_one,
    Fin.val_zero, rowLen_rectDiagram, ite_eq_left Nat.zero_lt_one, Nat.descFactorial_one]
  push_cast; have hm : (m + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp [hm]

/-- Every value $\widetilde{B}(k, m)$ is strictly positive. -/
theorem tildeB_pos (k m : ℕ) : 0 < tildeB k m := by
  rw [tildeB_def]
  have hdesc : 0 < ((m + k).descFactorial k : ℚ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_left k m))
  have hne : (staircaseInterval k m).Nonempty :=
    ⟨staircaseDiagram k m, staircaseInterval_def k m ▸
      Finset.mem_Icc.mpr ⟨le_rfl, staircaseDiagram_le_rectDiagram k m⟩⟩
  refine mul_pos (inv_pos.mpr hdesc) (Finset.sum_pos (fun lam hlam ↦ ?_) hne)
  exact Finset.prod_pos fun i _ ↦
    inv_pos.mpr (Nat.cast_pos.mpr (rowLen_pos_of_mem_staircaseInterval hlam i))

/-- At `m = 0`, $\widetilde{B}(k, 0) = \frac{1}{k!} \sum_{\lambda \in I_k}
\prod_{i=1}^k \lambda_i^{-1}$. -/
theorem tildeB_zero_right (k : ℕ) :
    tildeB k 0 = (k.factorial : ℚ)⁻¹ *
      ∑ lam ∈ baseStaircaseInterval k, ∏ i : Fin k, (lam.rowLen i : ℚ)⁻¹ := by
  rw [tildeB_def, zero_add, Nat.descFactorial_self, baseStaircaseInterval_def]

/-- Exact relation $G_k = \frac{k! (k - 1)!}{(2k - 1)!} \widetilde{B}(k, 0)$ between
`growthConst k` and `tildeB k 0`. -/
theorem growthConst_eq_mul_tildeB (k : ℕ) :
    growthConst k = ((k.factorial : ℚ) * ((k - 1).factorial : ℚ) / ((2 * k - 1).factorial : ℚ)) *
      tildeB k 0 := by
  rw [growthConst_def, tildeB_zero_right]
  have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

/-! ### 2. Box-Addition Interval Decomposition -/

/-- Partition $\bar\mu$ obtained from `μ` by adding one cell to 1-based row `r` (`0`-based row
`r - 1`) whenever `2 ≤ r` and `μ.rowLen (r - 1) < μ.rowLen (r - 2)`. -/
def barLowerDiagram (μ : YoungDiagram) (r : ℕ) : YoungDiagram :=
  if h : 2 ≤ r ∧ μ.rowLen (r - 1) < μ.rowLen (r - 2) then
    mkDiagram (n := max (μ.colLen 0) r)
      (fun i ↦ if i.1 = r - 1 then μ.rowLen (r - 1) + 1 else μ.rowLen i.1)
      (by
        intro i j hij; have hij_val : i.1 ≤ j.1 := hij; obtain ⟨hr, hprev⟩ := h
        split_ifs with hj hi hi
        · omega
        · have := μ.rowLen_anti i.1 (r - 2) (by omega); omega
        · have := μ.rowLen_anti (r - 1) j.1 (by omega); omega
        · exact μ.rowLen_anti i.1 j.1 hij_val)
  else μ
/-- Row lengths of `barLowerDiagram μ r` when `2 ≤ r` and `μ.rowLen (r - 1) < μ.rowLen (r - 2)`. -/
@[simp] theorem rowLen_barLowerDiagram {μ : YoungDiagram} {r : ℕ}
    (hr : 2 ≤ r) (hprev : μ.rowLen (r - 1) < μ.rowLen (r - 2)) (i : ℕ) :
    (barLowerDiagram μ r).rowLen i = if i = r - 1 then μ.rowLen i + 1 else μ.rowLen i := by
  rw [barLowerDiagram, dite_eq_left ⟨hr, hprev⟩]
  by_cases hi : i < max (μ.colLen 0) r
  · rw [rowLen_mkDiagram hi]; dsimp only; split_ifs with heq <;> simp_all
  · have hge : max (μ.colLen 0) r ≤ i := Nat.not_lt.mp hi
    rw [rowLen_mkDiagram_ge hge, ite_eq_right (by omega)]
    exact (YoungDiagram.rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans hge)).symm

/-- Adding a cell to row `r - 1` produces a diagram `μ ≤ barLowerDiagram μ r`. -/
theorem le_barLowerDiagram (μ : YoungDiagram) (r : ℕ) : μ ≤ barLowerDiagram μ r := by
  by_cases h : 2 ≤ r ∧ μ.rowLen (r - 1) < μ.rowLen (r - 2)
  · refine YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_
    rw [rowLen_barLowerDiagram h.1 h.2]; split_ifs <;> omega
  · rw [barLowerDiagram, dite_eq_right h]

/-- If `μ ≤ lam` and `μ.rowLen (r - 1) < lam.rowLen (r - 1)`, then `barLowerDiagram μ r ≤ lam`. -/
theorem barLowerDiagram_le_of_lt {μ lam : YoungDiagram} {r : ℕ}
    (hle : μ ≤ lam) (hr : 2 ≤ r) (hprev : μ.rowLen (r - 1) < μ.rowLen (r - 2))
    (hlt : μ.rowLen (r - 1) < lam.rowLen (r - 1)) : barLowerDiagram μ r ≤ lam := by
  rw [YoungDiagram.le_iff_forall_rowLen_le] at hle ⊢
  intro i; rw [rowLen_barLowerDiagram hr hprev]; split_ifs with hi
  · subst hi; omega
  · exact hle i

/-- If `μ ∈ PartitionsOfLen k` and `r ≤ k`, then `barLowerDiagram μ r ∈ PartitionsOfLen k`. -/
theorem barLowerDiagram_mem_partitionsOfLen {k r : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ PartitionsOfLen k) (hrk : r ≤ k) : barLowerDiagram μ r ∈ PartitionsOfLen k := by
  by_cases h : 2 ≤ r ∧ μ.rowLen (r - 1) < μ.rowLen (r - 2)
  · obtain ⟨hpos, hzero⟩ := mem_partitionsOfLen_iff_rowLen.mp hμ
    refine mem_partitionsOfLen_iff_rowLen.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [rowLen_barLowerDiagram h.1 h.2]; have := hpos i hi; split_ifs <;> omega
    · rw [rowLen_barLowerDiagram h.1 h.2, ite_eq_right (by omega)]; exact hzero i hi
  · rw [barLowerDiagram, dite_eq_right h]; exact hμ

/-- Partition $\bar\lambda$ keeping `lam.rowLen i` for `i + 1 < r` and setting `μ.rowLen (r - 1)`
for `r ≤ i + 1` and `i < k` (when `μ.rowLen (r - 1) ≤ lam.rowLen (r - 1)`). -/
def barUpperDiagram (μ lam : YoungDiagram) (k r : ℕ) : YoungDiagram :=
  if h : μ.rowLen (r - 1) ≤ lam.rowLen (r - 1) then
    mkDiagram (n := k) (fun i ↦ if i.1 + 1 < r then lam.rowLen i.1 else μ.rowLen (r - 1))
      (by
        intro i j hij; have hij_val : i.1 ≤ j.1 := hij; split_ifs with hj hi hi
        · exact lam.rowLen_anti i.1 j.1 hij_val
        · omega
        · exact h.trans (lam.rowLen_anti i.1 (r - 1) (by omega))
        · exact le_rfl)
  else lam
/-- Row lengths of `barUpperDiagram μ lam k r` when `μ.rowLen (r - 1) ≤ lam.rowLen (r - 1)`. -/
@[simp] theorem rowLen_barUpperDiagram {μ lam : YoungDiagram} (k r : ℕ)
    (h : μ.rowLen (r - 1) ≤ lam.rowLen (r - 1)) (i : ℕ) :
    (barUpperDiagram μ lam k r).rowLen i =
      if i < k then (if i + 1 < r then lam.rowLen i else μ.rowLen (r - 1)) else 0 := by
  rw [barUpperDiagram, dite_eq_left h]
  by_cases hik : i < k
  · rw [ite_eq_left hik, rowLen_mkDiagram hik]
  · rw [ite_eq_right hik, rowLen_mkDiagram_ge (Nat.not_lt.mp hik)]

/-- When `μ.rowLen (r - 1) ≤ lam.rowLen (r - 1)` and `1 ≤ μ.rowLen (r - 1)`,
`barUpperDiagram μ lam k r` has length `k`. -/
theorem barUpperDiagram_mem_partitionsOfLen {μ lam : YoungDiagram} (k r : ℕ)
    (h : μ.rowLen (r - 1) ≤ lam.rowLen (r - 1)) (hpos : 1 ≤ μ.rowLen (r - 1)) :
    barUpperDiagram μ lam k r ∈ PartitionsOfLen k :=
  mem_partitionsOfLen_iff_rowLen.mpr
    ⟨fun i hi ↦ by
      rw [rowLen_barUpperDiagram k r h, ite_eq_left hi]; split_ifs with hir
      · exact hpos.trans (h.trans (lam.rowLen_anti i (r - 1) (by omega)))
      · exact hpos,
     fun i hi ↦ by rw [rowLen_barUpperDiagram k r h, ite_eq_right (Nat.not_lt.mpr hi)]⟩

/-- Whenever `lam ∈ PartitionsOfLen k`, `μ ≤ lam`, and `1 ≤ r`, `μ ≤ barUpperDiagram μ lam k r`. -/
theorem le_barUpperDiagram {μ lam : YoungDiagram} {k r : ℕ}
    (hlam : lam ∈ PartitionsOfLen k) (hle : μ ≤ lam) (hr : 1 ≤ r) :
    μ ≤ barUpperDiagram μ lam k r := by
  have hle_row := YoungDiagram.le_iff_forall_rowLen_le.mp hle
  refine YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_
  rw [rowLen_barUpperDiagram k r (hle_row (r - 1))]
  by_cases hik : i < k
  · rw [ite_eq_left hik]; split_ifs with hir
    · exact hle_row i
    · exact μ.rowLen_anti (r - 1) i (by omega)
  · rw [ite_eq_right hik]
    exact (hle_row i).trans ((mem_partitionsOfLen_iff_rowLen.mp hlam).2 i (Nat.not_lt.mp hik)).le

/-- Exact criterion for `barUpperDiagram μ lam k r ≤ lam` when `1 ≤ r ≤ k` and `μ ≤ lam`. -/
theorem barUpperDiagram_le_iff {μ lam : YoungDiagram} {k r : ℕ}
    (hle : μ ≤ lam) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    barUpperDiagram μ lam k r ≤ lam ↔ μ.rowLen (r - 1) ≤ lam.rowLen (k - 1) := by
  have hle_r := YoungDiagram.rowLen_le_of_le hle (r - 1)
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  refine ⟨fun h ↦ ?_, fun hlast i ↦ ?_⟩
  · have hk1 := h (k - 1)
    rwa [rowLen_barUpperDiagram k r hle_r, ite_eq_left (by omega), ite_eq_right (by omega)] at hk1
  · rw [rowLen_barUpperDiagram k r hle_r]
    by_cases hik : i < k
    · rw [ite_eq_left hik]; split_ifs with hir
      · exact le_rfl
      · exact hlast.trans (lam.rowLen_anti i (k - 1) (by omega))
    · rw [ite_eq_right hik]; exact Nat.zero_le _

/-- Meet-clipped upper partition $\bar\lambda^{\min}$ setting row `i` to `lam.rowLen i` for
`i + 1 < r` and `min (lam.rowLen i) (μ.rowLen (r - 1))` for `r ≤ i + 1` and `i < k`. -/
def clippedBarUpperDiagram (μ lam : YoungDiagram) (k r : ℕ) : YoungDiagram :=
  mkDiagram (n := k)
    (fun i ↦ if i.1 + 1 < r then lam.rowLen i.1 else min (lam.rowLen i.1) (μ.rowLen (r - 1)))
    (by
      intro i j hij; have hlam_ij := lam.rowLen_anti i.1 j.1 hij; split_ifs with hj hi hi
      · exact hlam_ij
      · have hij_val : i.1 ≤ j.1 := hij; omega
      · exact (min_le_left _ _).trans hlam_ij
      · exact min_le_min_right _ hlam_ij)
/-- Row lengths of `clippedBarUpperDiagram μ lam k r`. -/
@[simp] theorem rowLen_clippedBarUpperDiagram (μ lam : YoungDiagram) (k r i : ℕ) :
    (clippedBarUpperDiagram μ lam k r).rowLen i =
      if i < k then (if i + 1 < r then lam.rowLen i else min (lam.rowLen i) (μ.rowLen (r - 1)))
      else 0 := by
  rw [clippedBarUpperDiagram]
  by_cases hik : i < k
  · rw [ite_eq_left hik, rowLen_mkDiagram hik]
  · rw [ite_eq_right hik, rowLen_mkDiagram_ge (Nat.not_lt.mp hik)]

/-- When `μ.rowLen (r - 1) ≤ lam.rowLen (k - 1)`, `clippedBarUpperDiagram` coincides with
`barUpperDiagram`. -/
theorem clippedBarUpperDiagram_eq_barUpperDiagram {μ lam : YoungDiagram} {k r : ℕ}
    (hle : μ ≤ lam) (hlast : μ.rowLen (r - 1) ≤ lam.rowLen (k - 1)) :
    clippedBarUpperDiagram μ lam k r = barUpperDiagram μ lam k r :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_clippedBarUpperDiagram,
      rowLen_barUpperDiagram k r (YoungDiagram.rowLen_le_of_le hle (r - 1))]
    by_cases hik : i < k
    · rw [ite_eq_left hik, ite_eq_left hik]; split_ifs with hir
      · rfl
      · exact min_eq_right (hlast.trans (lam.rowLen_anti i (k - 1) (by omega)))
    · rw [ite_eq_right hik, ite_eq_right hik]

/-- Disjointness of `[barLowerDiagram μ r, lam]` and `[μ, clippedBarUpperDiagram μ lam k r]`. -/
theorem disjoint_icc_barLowerDiagram_clippedBarUpperDiagram {μ lam : YoungDiagram} {k r : ℕ}
    (hr : 2 ≤ r) (hprev : μ.rowLen (r - 1) < μ.rowLen (r - 2)) :
    Disjoint (Finset.Icc (barLowerDiagram μ r) lam)
      (Finset.Icc μ (clippedBarUpperDiagram μ lam k r)) := by
  rw [Finset.disjoint_left]; intro ν h1 h2
  have hlo := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp h1).1 (r - 1)
  have hhi := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp h2).2 (r - 1)
  rw [rowLen_barLowerDiagram hr hprev, ite_eq_left rfl] at hlo
  rw [rowLen_clippedBarUpperDiagram] at hhi
  by_cases hrk : r - 1 < k
  · rw [ite_eq_left hrk, ite_eq_right (by omega)] at hhi
    have := min_le_right (lam.rowLen (r - 1)) (μ.rowLen (r - 1)); omega
  · rw [ite_eq_right hrk] at hhi; omega

/-- Disjointness of `[barLowerDiagram μ r, lam]` and `[μ, barUpperDiagram μ lam k r]`. -/
theorem disjoint_icc_barLowerDiagram_barUpperDiagram {μ lam : YoungDiagram} {k r : ℕ}
    (hr : 2 ≤ r) (hprev : μ.rowLen (r - 1) < μ.rowLen (r - 2))
    (hle_r : μ.rowLen (r - 1) ≤ lam.rowLen (r - 1)) :
    Disjoint (Finset.Icc (barLowerDiagram μ r) lam)
      (Finset.Icc μ (barUpperDiagram μ lam k r)) := by
  rw [Finset.disjoint_left]; intro ν h1 h2
  have hlo := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp h1).1 (r - 1)
  have hhi := YoungDiagram.rowLen_le_of_le (Finset.mem_Icc.mp h2).2 (r - 1)
  rw [rowLen_barLowerDiagram hr hprev, ite_eq_left rfl] at hlo
  rw [rowLen_barUpperDiagram k r hle_r] at hhi; split_ifs at hhi <;> omega

/-- **Unconditional box-addition interval split**: for `lam ∈ PartitionsOfLen k`, `2 ≤ r`, and
`μ.rowLen (r - 1) < μ.rowLen (r - 2)`, `[μ, lam]` decomposes into
`[barLowerDiagram μ r, lam] ∪ [μ, clippedBarUpperDiagram μ lam k r]`. -/
theorem icc_eq_union_barLowerDiagram_clippedBarUpperDiagram {μ lam : YoungDiagram} {k r : ℕ}
    (hlam : lam ∈ PartitionsOfLen k) (hr : 2 ≤ r)
    (hprev : μ.rowLen (r - 1) < μ.rowLen (r - 2)) :
    Finset.Icc μ lam =
      Finset.Icc (barLowerDiagram μ r) lam ∪ Finset.Icc μ (clippedBarUpperDiagram μ lam k r) := by
  have hclip_le : clippedBarUpperDiagram μ lam k r ≤ lam :=
    YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
      rw [rowLen_clippedBarUpperDiagram]
      by_cases hik : i < k
      · rw [ite_eq_left hik]; split_ifs with hir
        · exact le_rfl
        · exact min_le_left _ _
      · rw [ite_eq_right hik]; exact Nat.zero_le _
  have hlow_le : μ ≤ barLowerDiagram μ r := le_barLowerDiagram μ r
  ext ν; simp only [Finset.mem_Icc, Finset.mem_union]
  refine ⟨fun ⟨hμν, hνlam⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hgt : μ.rowLen (r - 1) < ν.rowLen (r - 1)
    · left; refine ⟨YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_, hνlam⟩
      rw [rowLen_barLowerDiagram hr hprev]; split_ifs with hi
      · subst hi; omega
      · exact YoungDiagram.rowLen_le_of_le hμν i
    · right
      have heq : ν.rowLen (r - 1) = μ.rowLen (r - 1) :=
        le_antisymm (Nat.not_lt.mp hgt) (YoungDiagram.rowLen_le_of_le hμν (r - 1))
      refine ⟨hμν, YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ ?_⟩
      rw [rowLen_clippedBarUpperDiagram]
      by_cases hik : i < k
      · rw [ite_eq_left hik]; split_ifs with hir
        · exact YoungDiagram.rowLen_le_of_le hνlam i
        · exact le_min (YoungDiagram.rowLen_le_of_le hνlam i)
            (heq ▸ ν.rowLen_anti (r - 1) i (by omega))
      · rw [ite_eq_right hik]
        exact (YoungDiagram.rowLen_le_of_le hνlam i).trans
          ((mem_partitionsOfLen_iff_rowLen.mp hlam).2 i (Nat.not_lt.mp hik)).le
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hlow_le.trans h1, h2⟩
    · exact ⟨h1, h2.trans hclip_le⟩

/-- **Box-addition interval split (literal upper bound)**: for `lam ∈ PartitionsOfLen k`,
`μ ≤ lam`, `2 ≤ r`, `μ.rowLen (r - 1) < μ.rowLen (r - 2)`, and
`μ.rowLen (r - 1) ≤ lam.rowLen (k - 1)`, `[μ, lam]` splits into
`[barLowerDiagram μ r, lam] ∪ [μ, barUpperDiagram μ lam k r]`. -/
theorem icc_eq_union_barLowerDiagram_barUpperDiagram {μ lam : YoungDiagram} {k r : ℕ}
    (hlam : lam ∈ PartitionsOfLen k) (hle : μ ≤ lam) (hr : 2 ≤ r)
    (hprev : μ.rowLen (r - 1) < μ.rowLen (r - 2))
    (hlast : μ.rowLen (r - 1) ≤ lam.rowLen (k - 1)) :
    Finset.Icc μ lam =
      Finset.Icc (barLowerDiagram μ r) lam ∪ Finset.Icc μ (barUpperDiagram μ lam k r) := by
  rw [← clippedBarUpperDiagram_eq_barUpperDiagram hle hlast]
  exact icc_eq_union_barLowerDiagram_clippedBarUpperDiagram hlam hr hprev

/-- Exact necessary and sufficient condition for the literal `barUpperDiagram` split to hold. -/
theorem icc_eq_union_barLowerDiagram_barUpperDiagram_iff {μ lam : YoungDiagram} {k r : ℕ}
    (hlam : lam ∈ PartitionsOfLen k) (hle : μ ≤ lam) (hr : 2 ≤ r)
    (hprev : μ.rowLen (r - 1) < μ.rowLen (r - 2))
    (hlt : μ.rowLen (r - 1) < lam.rowLen (r - 1)) :
    Finset.Icc μ lam =
        Finset.Icc (barLowerDiagram μ r) lam ∪ Finset.Icc μ (barUpperDiagram μ lam k r) ↔
      μ.rowLen (r - 1) ≤ lam.rowLen (k - 1) := by
  have hrk : r ≤ k := by
    by_contra hgt; have := (mem_partitionsOfLen_iff_rowLen.mp hlam).2 (r - 1) (by omega); omega
  refine ⟨fun heq ↦ ?_, icc_eq_union_barLowerDiagram_barUpperDiagram hlam hle hr hprev⟩
  have hmem : barUpperDiagram μ lam k r ∈
      Finset.Icc (barLowerDiagram μ r) lam ∪ Finset.Icc μ (barUpperDiagram μ lam k r) :=
    Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨le_barUpperDiagram hlam hle (by omega), le_rfl⟩)
  rw [← heq, Finset.mem_Icc] at hmem
  exact (barUpperDiagram_le_iff hle (by omega) hrk).mp hmem.2

/-! ### 3. Partitions $\alpha_{k, m}(r)$, $\beta_{k, m}(r)$ & Staircase Interval Decomposition -/

/-- Lower boundary partition $\alpha_{k, m}(r) \in \Lambda(k)$ in the staircase decomposition. -/
def alphaDiagram (k m r : ℕ) : YoungDiagram :=
  mkDiagram (n := k)
    (fun i ↦ if i.1 = 0 then m + k else if i.1 + r ≤ k then m + k + 1 - i.1 else m + k - i.1)
    (by intro i j hij; have hij_val : i.1 ≤ j.1 := hij; have := j.isLt; split_ifs <;> omega)
/-- Row lengths of `alphaDiagram k m r`. -/
@[simp, grind =] theorem rowLen_alphaDiagram (k m r i : ℕ) :
    (alphaDiagram k m r).rowLen i =
      if i < k then (if i = 0 then m + k else if i + r ≤ k then m + k + 1 - i else m + k - i)
      else 0 := by
  rw [alphaDiagram]
  by_cases hik : i < k
  · rw [ite_eq_left hik, rowLen_mkDiagram hik]
  · rw [ite_eq_right hik, rowLen_mkDiagram_ge (Nat.not_lt.mp hik)]

/-- Upper boundary partition $\beta_{k, m}(r) \in \Lambda(k)$ in the staircase decomposition. -/
def betaDiagram (k m r : ℕ) : YoungDiagram :=
  mkDiagram (n := k) (fun i ↦ if i.1 + r ≤ k then m + k else m + r - 1)
    (by intro i j hij; have hij_val : i.1 ≤ j.1 := hij; split_ifs <;> omega)
/-- Row lengths of `betaDiagram k m r`. -/
@[simp, grind =] theorem rowLen_betaDiagram (k m r i : ℕ) :
    (betaDiagram k m r).rowLen i =
      if i < k then (if i + r ≤ k then m + k else m + r - 1) else 0 := by
  rw [betaDiagram]
  by_cases hik : i < k
  · rw [ite_eq_left hik, rowLen_mkDiagram hik]
  · rw [ite_eq_right hik, rowLen_mkDiagram_ge (Nat.not_lt.mp hik)]

/-- Every `alphaDiagram k m r` belongs to `PartitionsOfLen k`. -/
theorem alphaDiagram_mem_partitionsOfLen (k m r : ℕ) : alphaDiagram k m r ∈ PartitionsOfLen k :=
  mem_partitionsOfLen_iff_rowLen.mpr
    ⟨fun i hi ↦ by rw [rowLen_alphaDiagram, ite_eq_left hi]; split_ifs <;> omega,
     fun i hi ↦ by rw [rowLen_alphaDiagram, ite_eq_right (Nat.not_lt.mpr hi)]⟩

/-- For `1 ≤ r ≤ k`, `betaDiagram k m r` belongs to `PartitionsOfLen k`. -/
theorem betaDiagram_mem_partitionsOfLen {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    betaDiagram k m r ∈ PartitionsOfLen k :=
  mem_partitionsOfLen_iff_rowLen.mpr
    ⟨fun i hi ↦ by rw [rowLen_betaDiagram, ite_eq_left hi]; split_ifs <;> omega,
     fun i hi ↦ by rw [rowLen_betaDiagram, ite_eq_right (Nat.not_lt.mpr hi)]⟩

/-- Concrete counterexample ($k = 3$, $r = 2$, $\mu = (3, 2, 1)$, $\lambda = (3, 3, 1)$) showing
that without clipping or $\mu_r \le \lambda_k$, the literal `barUpperDiagram` formula gives
$[\mu, \lambda] \ne [\bar\mu, \lambda] \cup [\mu, \bar\lambda]$. -/
theorem counterexample_icc_barUpperDiagram_literal :
    ∃ (k r : ℕ) (μ lam : YoungDiagram),
      lam ∈ PartitionsOfLen k ∧ μ ∈ PartitionsOfLen k ∧ μ ≤ lam ∧ 2 ≤ r ∧ r ≤ k ∧
        μ.rowLen (r - 1) < μ.rowLen (r - 2) ∧ μ.rowLen (r - 1) < lam.rowLen (r - 1) ∧
        Finset.Icc μ lam ≠
          Finset.Icc (barLowerDiagram μ r) lam ∪ Finset.Icc μ (barUpperDiagram μ lam k r) := by
  have hlam : betaDiagram 3 0 2 ∈ PartitionsOfLen 3 :=
    betaDiagram_mem_partitionsOfLen (by decide) (by decide) 0
  have hle : staircaseDiagram 3 0 ≤ betaDiagram 3 0 2 :=
    YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
      rw [rowLen_staircaseDiagram, rowLen_betaDiagram]; split_ifs <;> omega
  have hp : (staircaseDiagram 3 0).rowLen (2 - 1) < (staircaseDiagram 3 0).rowLen (2 - 2) := by simp
  have hlt : (staircaseDiagram 3 0).rowLen (2 - 1) < (betaDiagram 3 0 2).rowLen (2 - 1) := by simp
  refine ⟨3, 2, staircaseDiagram 3 0, betaDiagram 3 0 2, hlam, colLen_zero_staircaseDiagram 3 0,
    hle, le_rfl, by decide, hp, hlt, ?_⟩
  rw [ne_eq, icc_eq_union_barLowerDiagram_barUpperDiagram_iff hlam hle le_rfl hp hlt]; simp

/-- At `r = k`, $\alpha_{k, m}(k)$ equals `staircaseDiagram k m`. -/
@[grind =] theorem alphaDiagram_self (k m : ℕ) : alphaDiagram k m k = staircaseDiagram k m :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_alphaDiagram, rowLen_staircaseDiagram]; split_ifs <;> omega

/-- At `r = 1`, $\beta_{k, m}(1)$ equals `rectDiagram k (m + k)`. -/
@[grind =] theorem betaDiagram_one (k m : ℕ) : betaDiagram k m 1 = rectDiagram k (m + k) :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_betaDiagram, rowLen_rectDiagram]; split_ifs <;> omega

/-- Representation $I_{k, m} = [\alpha_{k, m}(k), \beta_{k, m}(1)]$. -/
theorem staircaseInterval_eq_icc_alpha_beta (k m : ℕ) :
    staircaseInterval k m = Finset.Icc (alphaDiagram k m k) (betaDiagram k m 1) := by
  rw [alphaDiagram_self, betaDiagram_one, staircaseInterval_def]

/-- For `r ≤ k`, $\alpha_{k, m}(r) \le \beta_{k, m}(r)$. -/
theorem alphaDiagram_le_betaDiagram {k r : ℕ} (hrk : r ≤ k) (m : ℕ) :
    alphaDiagram k m r ≤ betaDiagram k m r :=
  YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
    rw [rowLen_alphaDiagram, rowLen_betaDiagram]; split_ifs <;> omega

/-- For `r ≤ k`, $\alpha_{k, m}(r) \le \beta_{k, m}(1)$. -/
theorem alphaDiagram_le_betaDiagram_one {k r : ℕ} (hrk : r ≤ k) (m : ℕ) :
    alphaDiagram k m r ≤ betaDiagram k m 1 :=
  YoungDiagram.le_iff_forall_rowLen_le.mpr fun i ↦ by
    rw [rowLen_alphaDiagram, rowLen_betaDiagram]; split_ifs <;> omega

private theorem rowLen_alphaDiagram_step {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    (alphaDiagram k m r).rowLen (k - r + 1) = m + r - 1 := by
  rw [rowLen_alphaDiagram, ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]; omega

private theorem alphaDiagram_rowLen_step_lt_prev {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    (alphaDiagram k m r).rowLen (k - r + 2 - 1) < (alphaDiagram k m r).rowLen (k - r + 2 - 2) := by
  rw [show k - r + 2 - 1 = k - r + 1 by omega, show k - r + 2 - 2 = k - r by omega,
    rowLen_alphaDiagram_step hr2 hrk m, rowLen_alphaDiagram, ite_eq_left (by omega)]
  split_ifs <;> omega

private theorem alphaDiagram_rowLen_step_lt_beta_one {k r : ℕ}
    (hr2 : 2 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    (alphaDiagram k m r).rowLen (k - r + 2 - 1) < (betaDiagram k m 1).rowLen (k - r + 2 - 1) := by
  rw [show k - r + 2 - 1 = k - r + 1 by omega, rowLen_alphaDiagram_step hr2 hrk m,
    rowLen_betaDiagram, ite_eq_left (by omega), ite_eq_left (by omega)]; omega

/-- Adding one box at 1-based row `k - r + 2` sends `alphaDiagram k m r` to
`alphaDiagram k m (r - 1)`. -/
theorem barLowerDiagram_alphaDiagram {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    barLowerDiagram (alphaDiagram k m r) (k - r + 2) = alphaDiagram k m (r - 1) :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_barLowerDiagram (by omega) (alphaDiagram_rowLen_step_lt_prev hr2 hrk m),
      show k - r + 2 - 1 = k - r + 1 by omega, rowLen_alphaDiagram k m r i,
      rowLen_alphaDiagram k m (r - 1) i]
    by_cases hik : i < k
    · rw [ite_eq_left hik, ite_eq_left hik]; split_ifs <;> omega
    · rw [ite_eq_right hik, ite_eq_right hik, ite_eq_right (by omega)]

/-- Applying `barUpperDiagram` to `alphaDiagram k m r` and `betaDiagram k m 1` at 1-based row
`k - r + 2` gives `betaDiagram k m r`. -/
theorem barUpperDiagram_alphaDiagram_betaDiagram_one {k r : ℕ}
    (hr2 : 2 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    barUpperDiagram (alphaDiagram k m r) (betaDiagram k m 1) k (k - r + 2) = betaDiagram k m r :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_barUpperDiagram k (k - r + 2) (alphaDiagram_rowLen_step_lt_beta_one hr2 hrk m).le i,
      rowLen_betaDiagram k m r i]
    by_cases hik : i < k
    · rw [ite_eq_left hik, ite_eq_left hik]
      by_cases hir : i + 1 < k - r + 2
      · rw [ite_eq_left hir, betaDiagram_one, rowLen_rectDiagram, ite_eq_left hik,
          ite_eq_left (by omega)]
      · rw [ite_eq_right hir, show k - r + 2 - 1 = k - r + 1 by omega,
          rowLen_alphaDiagram_step hr2 hrk m, ite_eq_right (by omega)]
    · rw [ite_eq_right hik, ite_eq_right hik]

/-- Disjointness of $[\alpha_{k, m}(r - 1), \beta_{k, m}(1)]$ and
$[\alpha_{k, m}(r), \beta_{k, m}(r)]$ for `2 ≤ r ≤ k`. -/
theorem disjoint_icc_alphaDiagram_step {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    Disjoint (Finset.Icc (alphaDiagram k m (r - 1)) (betaDiagram k m 1))
      (Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)) := by
  rw [← barLowerDiagram_alphaDiagram hr2 hrk m,
    ← barUpperDiagram_alphaDiagram_betaDiagram_one hr2 hrk m]
  exact disjoint_icc_barLowerDiagram_barUpperDiagram (by omega)
    (alphaDiagram_rowLen_step_lt_prev hr2 hrk m)
    (alphaDiagram_rowLen_step_lt_beta_one hr2 hrk m).le

/-- One-step decomposition $[\alpha_{k, m}(r), \beta_{k, m}(1)] =
[\alpha_{k, m}(r - 1), \beta_{k, m}(1)] \sqcup [\alpha_{k, m}(r), \beta_{k, m}(r)]$. -/
theorem icc_alphaDiagram_betaDiagram_one_step {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    Finset.Icc (alphaDiagram k m r) (betaDiagram k m 1) =
      Finset.Icc (alphaDiagram k m (r - 1)) (betaDiagram k m 1) ∪
        Finset.Icc (alphaDiagram k m r) (betaDiagram k m r) := by
  rw [← barLowerDiagram_alphaDiagram hr2 hrk m,
    ← barUpperDiagram_alphaDiagram_betaDiagram_one hr2 hrk m]
  refine icc_eq_union_barLowerDiagram_barUpperDiagram
    (betaDiagram_mem_partitionsOfLen le_rfl (by omega) m)
    (alphaDiagram_le_betaDiagram_one hrk m) (by omega)
    (alphaDiagram_rowLen_step_lt_prev hr2 hrk m) ?_
  rw [show k - r + 2 - 1 = k - r + 1 by omega, rowLen_alphaDiagram_step hr2 hrk m,
    betaDiagram_one, rowLen_rectDiagram, ite_eq_left (by omega)]; omega

private theorem icc_alphaDiagram_betaDiagram_one_eq_biUnion {k s : ℕ}
    (hs1 : 1 ≤ s) (hsk : s ≤ k) (m : ℕ) :
    Finset.Icc (alphaDiagram k m s) (betaDiagram k m 1) =
      (Finset.Icc 1 s).biUnion fun r ↦ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs1
  induction d with
  | zero => simp
  | succ d ih =>
    have hassoc : 1 + (d + 1) = 1 + d + 1 := by omega
    have hins : Finset.Icc 1 (1 + d + 1) = insert (1 + d + 1) (Finset.Icc 1 (1 + d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hassoc, icc_alphaDiagram_betaDiagram_one_step (by omega) (hassoc ▸ hsk) m,
      show 1 + d + 1 - 1 = 1 + d by omega, ih (by omega) (by omega), hins,
      Finset.biUnion_insert, Finset.union_comm]

/-- Pairwise disjointness of $[\alpha_{k, m}(r), \beta_{k, m}(r)]$ for `r ∈ Finset.Icc 1 k`. -/
theorem pairwiseDisjoint_icc_alphaDiagram_betaDiagram (k m : ℕ) :
    (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint
      fun r ↦ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r) := by
  have hwlog : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ k →
      Disjoint (Finset.Icc (alphaDiagram k m a) (betaDiagram k m a))
        (Finset.Icc (alphaDiagram k m b) (betaDiagram k m b)) := by
    intro a b ha1 hab hbk
    have hsub : Finset.Icc (alphaDiagram k m a) (betaDiagram k m a) ⊆
        Finset.Icc (alphaDiagram k m (b - 1)) (betaDiagram k m 1) := by
      rw [icc_alphaDiagram_betaDiagram_one_eq_biUnion (by omega) (by omega) m]
      exact Finset.subset_biUnion_of_mem (fun r ↦ Finset.Icc (alphaDiagram k m r) _)
        (Finset.mem_Icc.mpr ⟨ha1, by omega⟩)
    exact Disjoint.mono_left hsub (disjoint_icc_alphaDiagram_step (by omega) hbk m)
  intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hwlog ha.1 hlt hb.2
  · exact (hwlog hb.1 hgt ha.2).symm

/-- **Staircase interval decomposition**: for `1 ≤ k`,
$I_{k, m} = \bigsqcup_{1 \le r \le k} [\alpha_{k, m}(r), \beta_{k, m}(r)]$. -/
theorem staircaseInterval_eq_biUnion_alpha_beta {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    staircaseInterval k m =
      (Finset.Icc 1 k).biUnion fun r ↦ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r) := by
  rw [staircaseInterval_eq_icc_alpha_beta, icc_alphaDiagram_betaDiagram_one_eq_biUnion hk le_rfl m]

/-! ### 4. Stacking Bijection, Concrete $I_{5, 1}$ Example, and $\widetilde{B}(k, m)$ Recursion -/

/-- Row-concatenation Young diagram $(k + m, \lambda_1, \dots, \lambda_{k-r}, \lambda'_1, \dots,
\lambda'_{r-1})$ associated to `lam ∈ staircaseInterval (k - r) (r + m)` and
`lam' ∈ staircaseInterval (r - 1) m`. -/
def concatStaircase {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ)
    (lam : {lam : YoungDiagram // lam ∈ staircaseInterval (k - r) (r + m)})
    (lam' : {lam' : YoungDiagram // lam' ∈ staircaseInterval (r - 1) m}) : YoungDiagram :=
  mkDiagram (n := k)
    (fun i ↦ if i.1 = 0 then m + k else if i.1 + r ≤ k then lam.1.rowLen (i.1 - 1)
      else lam'.1.rowLen (i.1 - (k - r + 1)))
    (by
      intro i j hij; have hij_val : i.1 ≤ j.1 := hij
      have h1 := (mem_staircaseInterval_iff.mp lam.2).1
      have h2 := (mem_staircaseInterval_iff.mp lam'.2).1
      by_cases hi0 : i.1 = 0
      · rw [ite_eq_left hi0]; split_ifs with hj0 hjr
        · exact le_rfl
        · have := (h1 (j.1 - 1) (by omega)).2; omega
        · have := (h2 (j.1 - (k - r + 1)) (by omega)).2; omega
      · rw [ite_eq_right hi0, ite_eq_right (by omega : j.1 ≠ 0)]
        by_cases hir : i.1 + r ≤ k
        · rw [ite_eq_left hir]; split_ifs with hjr
          · exact lam.1.rowLen_anti _ _ (by omega)
          · have := (h1 (i.1 - 1) (by omega)).1; have := (h2 (j.1 - (k - r + 1)) (by omega)).2
            omega
        · rw [ite_eq_right hir, ite_eq_right (by omega : ¬ j.1 + r ≤ k)]
          exact lam'.1.rowLen_anti _ _ (by omega))

/-- Row-length formula for `concatStaircase`. -/
@[simp, grind =] theorem rowLen_concatStaircase {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ)
    (lam : {lam : YoungDiagram // lam ∈ staircaseInterval (k - r) (r + m)})
    (lam' : {lam' : YoungDiagram // lam' ∈ staircaseInterval (r - 1) m}) (i : ℕ) :
    (concatStaircase hr1 hrk m lam lam').rowLen i =
      if i < k then (if i = 0 then m + k else if i + r ≤ k then lam.1.rowLen (i - 1)
        else lam'.1.rowLen (i - (k - r + 1))) else 0 := by
  rw [concatStaircase]
  by_cases hik : i < k
  · rw [ite_eq_left hik, rowLen_mkDiagram hik]
  · rw [ite_eq_right hik, rowLen_mkDiagram_ge (Nat.not_lt.mp hik)]

/-- Membership of `concatStaircase` in `Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)`. -/
theorem concatStaircase_mem_icc {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ)
    (lam : {lam : YoungDiagram // lam ∈ staircaseInterval (k - r) (r + m)})
    (lam' : {lam' : YoungDiagram // lam' ∈ staircaseInterval (r - 1) m}) :
    concatStaircase hr1 hrk m lam lam' ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r) := by
  have h1 := (mem_staircaseInterval_iff.mp lam.2).1
  have h2 := (mem_staircaseInterval_iff.mp lam'.2).1
  rw [Finset.mem_Icc, YoungDiagram.le_iff_forall_rowLen_le, YoungDiagram.le_iff_forall_rowLen_le]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [rowLen_alphaDiagram, rowLen_concatStaircase]
    by_cases hik : i < k
    · rw [ite_eq_left hik, ite_eq_left hik]; split_ifs with hi0 hir
      · exact le_rfl
      · have := (h1 (i - 1) (by omega)).1; omega
      · have := (h2 (i - (k - r + 1)) (by omega)).1; omega
    · rw [ite_eq_right hik, ite_eq_right hik]
  · rw [rowLen_concatStaircase, rowLen_betaDiagram]
    by_cases hik : i < k
    · rw [ite_eq_left hik, ite_eq_left hik]; split_ifs with hi0 hir hir
      · exact le_rfl
      · omega
      · have := (h1 (i - 1) (by omega)).2; omega
      · have := (h2 (i - (k - r + 1)) (by omega)).2; omega
    · rw [ite_eq_right hik, ite_eq_right hik]

/-- Upper `(k - r)`-row slice $(\nu_2, \dots, \nu_{k - r + 1})$ extracted from `ν`. -/
def splitTopDiagram (k r : ℕ) (ν : YoungDiagram) : YoungDiagram :=
  mkDiagram (n := k - r) (fun j ↦ ν.rowLen (j.1 + 1))
    fun _ _ hab ↦ ν.rowLen_anti _ _ (Nat.add_le_add_right hab 1)

/-- Row lengths of `splitTopDiagram k r ν`. -/
@[simp, grind =] theorem rowLen_splitTopDiagram (k r : ℕ) (ν : YoungDiagram) (j : ℕ) :
    (splitTopDiagram k r ν).rowLen j = if j < k - r then ν.rowLen (j + 1) else 0 := by
  rw [splitTopDiagram]
  by_cases hj : j < k - r
  · rw [ite_eq_left hj, rowLen_mkDiagram hj]
  · rw [ite_eq_right hj, rowLen_mkDiagram_ge (Nat.not_lt.mp hj)]

/-- Lower `(r - 1)`-row slice $(\nu_{k - r + 2}, \dots, \nu_k)$ extracted from `ν`. -/
def splitBotDiagram (k r : ℕ) (ν : YoungDiagram) : YoungDiagram :=
  mkDiagram (n := r - 1) (fun j ↦ ν.rowLen (k - r + 1 + j.1))
    fun _ _ hab ↦ ν.rowLen_anti _ _ (Nat.add_le_add_left hab _)

/-- Row lengths of `splitBotDiagram k r ν`. -/
@[simp, grind =] theorem rowLen_splitBotDiagram (k r : ℕ) (ν : YoungDiagram) (j : ℕ) :
    (splitBotDiagram k r ν).rowLen j = if j < r - 1 then ν.rowLen (k - r + 1 + j) else 0 := by
  rw [splitBotDiagram]
  by_cases hj : j < r - 1
  · rw [ite_eq_left hj, rowLen_mkDiagram hj]
  · rw [ite_eq_right hj, rowLen_mkDiagram_ge (Nat.not_lt.mp hj)]

/-- Membership of `splitTopDiagram k r ν` in `staircaseInterval (k - r) (r + m)`. -/
theorem splitTopDiagram_mem {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ)
    {ν : YoungDiagram} (hν : ν ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)) :
    splitTopDiagram k r ν ∈ staircaseInterval (k - r) (r + m) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hν
  refine mem_staircaseInterval_iff.mpr
    ⟨fun j hj ↦ ?_, fun j hj ↦ by rw [rowLen_splitTopDiagram, ite_eq_right (by omega)]⟩
  rw [rowLen_splitTopDiagram, ite_eq_left hj]
  have h1 := YoungDiagram.rowLen_le_of_le hlo (j + 1)
  have h2 := YoungDiagram.rowLen_le_of_le hhi (j + 1)
  rw [rowLen_alphaDiagram, ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)] at h1
  rw [rowLen_betaDiagram, ite_eq_left (by omega), ite_eq_left (by omega)] at h2; omega

/-- Membership of `splitBotDiagram k r ν` in `staircaseInterval (r - 1) m`. -/
theorem splitBotDiagram_mem {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ)
    {ν : YoungDiagram} (hν : ν ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)) :
    splitBotDiagram k r ν ∈ staircaseInterval (r - 1) m := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hν
  refine mem_staircaseInterval_iff.mpr
    ⟨fun j hj ↦ ?_, fun j hj ↦ by rw [rowLen_splitBotDiagram, ite_eq_right (by omega)]⟩
  rw [rowLen_splitBotDiagram, ite_eq_left hj]
  have h1 := YoungDiagram.rowLen_le_of_le hlo (k - r + 1 + j)
  have h2 := YoungDiagram.rowLen_le_of_le hhi (k - r + 1 + j)
  rw [rowLen_alphaDiagram, ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)] at h1
  rw [rowLen_betaDiagram, ite_eq_left (by omega), ite_eq_right (by omega)] at h2; omega

/-- **Row-concatenation bijection**: for `1 ≤ r ≤ k` and `m : ℕ`, concatenating a top row of length
`m + k` with `lam ∈ staircaseInterval (k - r) (r + m)` and `lam' ∈ staircaseInterval (r - 1) m`
gives an equivalence with `Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)`. -/
noncomputable def staircaseProdEquivAlphaBeta {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    {lam : YoungDiagram // lam ∈ staircaseInterval (k - r) (r + m)} ×
        {lam' : YoungDiagram // lam' ∈ staircaseInterval (r - 1) m} ≃
      {ν : YoungDiagram // ν ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)} where
  toFun p := ⟨concatStaircase hr1 hrk m p.1 p.2, concatStaircase_mem_icc hr1 hrk m p.1 p.2⟩
  invFun ν := ⟨⟨splitTopDiagram k r ν.1, splitTopDiagram_mem hr1 hrk m ν.2⟩,
    ⟨splitBotDiagram k r ν.1, splitBotDiagram_mem hr1 hrk m ν.2⟩⟩
  left_inv := fun ⟨lam, lam'⟩ ↦ Prod.ext
    (Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun j ↦ by
      rw [rowLen_splitTopDiagram]
      by_cases hj : j < k - r
      · rw [ite_eq_left hj, rowLen_concatStaircase, ite_eq_left (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
      · rw [ite_eq_right hj, (mem_staircaseInterval_iff.mp lam.2).2 j (Nat.not_lt.mp hj)])
    (Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun j ↦ by
      rw [rowLen_splitBotDiagram]
      by_cases hj : j < r - 1
      · rw [ite_eq_left hj, rowLen_concatStaircase, ite_eq_left (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
      · rw [ite_eq_right hj, (mem_staircaseInterval_iff.mp lam'.2).2 j (Nat.not_lt.mp hj)])
  right_inv ν := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ν.2
    by_cases hik : i < k
    · rw [rowLen_concatStaircase, ite_eq_left hik]; split_ifs with hi0 hir
      · subst hi0; have h1 := YoungDiagram.rowLen_le_of_le hlo 0
        have h2 := YoungDiagram.rowLen_le_of_le hhi 0
        rw [rowLen_alphaDiagram, ite_eq_left hik, ite_eq_left rfl] at h1
        rw [rowLen_betaDiagram, ite_eq_left hik, ite_eq_left (by omega)] at h2; omega
      · rw [rowLen_splitTopDiagram, ite_eq_left (by omega)]; congr 1; omega
      · rw [rowLen_splitBotDiagram, ite_eq_left (by omega)]; congr 1; omega
    · rw [rowLen_concatStaircase, ite_eq_right hik]
      have h2 := YoungDiagram.rowLen_le_of_le hhi i
      rw [rowLen_betaDiagram, ite_eq_right hik] at h2; exact (Nat.eq_zero_of_le_zero h2).symm

/-- Underlying diagram of `staircaseProdEquivAlphaBeta hr1 hrk m (lam, lam')`. -/
@[simp] theorem coe_staircaseProdEquivAlphaBeta_apply {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ)
    (lam : {lam : YoungDiagram // lam ∈ staircaseInterval (k - r) (r + m)})
    (lam' : {lam' : YoungDiagram // lam' ∈ staircaseInterval (r - 1) m}) :
    (staircaseProdEquivAlphaBeta hr1 hrk m (lam, lam')).1 = concatStaircase hr1 hrk m lam lam' :=
  rfl

/-- First projection of `(staircaseProdEquivAlphaBeta hr1 hrk m).symm ν`. -/
@[simp] theorem coe_staircaseProdEquivAlphaBeta_symm_fst {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (m : ℕ) (ν : {ν : YoungDiagram // ν ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)}) :
    ((staircaseProdEquivAlphaBeta hr1 hrk m).symm ν).1.1 = splitTopDiagram k r ν.1 := rfl

/-- Second projection of `(staircaseProdEquivAlphaBeta hr1 hrk m).symm ν`. -/
@[simp] theorem coe_staircaseProdEquivAlphaBeta_symm_snd {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (m : ℕ) (ν : {ν : YoungDiagram // ν ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)}) :
    ((staircaseProdEquivAlphaBeta hr1 hrk m).symm ν).2.1 = splitBotDiagram k r ν.1 := rfl

/-- Cardinality of $[\alpha_{k, m}(r), \beta_{k, m}(r)]$ equals
`catalan (k - r) * catalan (r - 1)`. -/
@[grind =] theorem card_icc_alphaDiagram_betaDiagram {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (m : ℕ) : (Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)).card =
      catalan (k - r) * catalan (r - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (staircaseProdEquivAlphaBeta hr1 hrk m),
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_staircaseInterval,
    card_staircaseInterval]

/-- Worked decomposition example for $I_{5, 1}$ into five disjoint intervals. -/
theorem staircaseInterval_five_one_decomp :
    staircaseInterval 5 1 =
      (Finset.Icc 1 5).biUnion fun r ↦ Finset.Icc (alphaDiagram 5 1 r) (betaDiagram 5 1 r) :=
  staircaseInterval_eq_biUnion_alpha_beta (by decide) 1

/-- Piece cardinalities `(14, 5, 4, 5, 14)` and total cardinality `42` in $I_{5, 1}$. -/
theorem card_pieces_five_one :
    (Finset.Icc (alphaDiagram 5 1 1) (betaDiagram 5 1 1)).card = 14 ∧
    (Finset.Icc (alphaDiagram 5 1 2) (betaDiagram 5 1 2)).card = 5 ∧
    (Finset.Icc (alphaDiagram 5 1 3) (betaDiagram 5 1 3)).card = 4 ∧
    (Finset.Icc (alphaDiagram 5 1 4) (betaDiagram 5 1 4)).card = 5 ∧
    (Finset.Icc (alphaDiagram 5 1 5) (betaDiagram 5 1 5)).card = 14 ∧
    (staircaseInterval 5 1).card = 42 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [card_icc_alphaDiagram_betaDiagram (by decide) (by decide) 1]
       norm_num [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose])
    | (rw [card_staircaseInterval]
       norm_num [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, Nat.choose])

/-- Factorization of $\prod_{i=1}^k \nu_i^{-1}$ on `concatStaircase hr1 hrk m lam lam'`. -/
theorem prod_rowLen_inv_concatStaircase {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ)
    (lam : {lam : YoungDiagram // lam ∈ staircaseInterval (k - r) (r + m)})
    (lam' : {lam' : YoungDiagram // lam' ∈ staircaseInterval (r - 1) m}) :
    (∏ i : Fin k, ((concatStaircase hr1 hrk m lam lam').rowLen i : ℚ)⁻¹) =
      (m + k : ℚ)⁻¹ * (∏ j : Fin (k - r), (lam.1.rowLen j : ℚ)⁻¹) *
        (∏ j : Fin (r - 1), (lam'.1.rowLen j : ℚ)⁻¹) := by
  rw [Fin.prod_univ_eq_prod_range
      (fun i ↦ ((concatStaircase hr1 hrk m lam lam').rowLen i : ℚ)⁻¹) k,
    Fin.prod_univ_eq_prod_range (fun j ↦ (lam.1.rowLen j : ℚ)⁻¹) (k - r),
    Fin.prod_univ_eq_prod_range (fun j ↦ (lam'.1.rowLen j : ℚ)⁻¹) (r - 1),
    show Finset.range k = Finset.range (1 + (k - r) + (r - 1)) from
      congrArg Finset.range (by omega),
    Finset.prod_range_add _ (1 + (k - r)) (r - 1), Finset.prod_range_add _ 1 (k - r),
    Finset.prod_range_one]
  have h0 : ((concatStaircase hr1 hrk m lam lam').rowLen 0 : ℚ)⁻¹ = (m + k : ℚ)⁻¹ := by
    rw [rowLen_concatStaircase, ite_eq_left (by omega), ite_eq_left rfl]; push_cast; rfl
  have htop : (∏ x ∈ Finset.range (k - r),
        ((concatStaircase hr1 hrk m lam lam').rowLen (1 + x) : ℚ)⁻¹) =
      ∏ x ∈ Finset.range (k - r), (lam.1.rowLen x : ℚ)⁻¹ :=
    Finset.prod_congr rfl fun x hx ↦ by
      have := Finset.mem_range.mp hx
      rw [rowLen_concatStaircase, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), show 1 + x - 1 = x by omega]
  have hbot : (∏ x ∈ Finset.range (r - 1),
        ((concatStaircase hr1 hrk m lam lam').rowLen (1 + (k - r) + x) : ℚ)⁻¹) =
      ∏ x ∈ Finset.range (r - 1), (lam'.1.rowLen x : ℚ)⁻¹ :=
    Finset.prod_congr rfl fun x hx ↦ by
      have := Finset.mem_range.mp hx
      rw [rowLen_concatStaircase, ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), show 1 + (k - r) + x - (k - r + 1) = x by omega]
  rw [h0, htop, hbot]

/-- Sum of row-reciprocal products over $[\alpha_{k, m}(r), \beta_{k, m}(r)]$ factored into
sums over $I_{k - r, r + m}$ and $I_{r - 1, m}$. -/
theorem sum_icc_alphaDiagram_betaDiagram_rowLen_inv {k r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    (∑ ν ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r), ∏ i : Fin k, (ν.rowLen i : ℚ)⁻¹) =
      (m + k : ℚ)⁻¹ * (∑ lam ∈ staircaseInterval (k - r) (r + m),
        ∏ j : Fin (k - r), (lam.rowLen j : ℚ)⁻¹) *
      (∑ lam' ∈ staircaseInterval (r - 1) m, ∏ j : Fin (r - 1), (lam'.rowLen j : ℚ)⁻¹) := by
  rw [← Finset.sum_coe_sort (Finset.Icc (alphaDiagram k m r) (betaDiagram k m r)),
    ← Fintype.sum_equiv (staircaseProdEquivAlphaBeta hr1 hrk m)
      (fun p ↦ (m + k : ℚ)⁻¹ * (∏ j : Fin (k - r), (p.1.1.rowLen j : ℚ)⁻¹) *
        (∏ j : Fin (r - 1), (p.2.1.rowLen j : ℚ)⁻¹))
      (fun ν ↦ ∏ i : Fin k, (ν.1.rowLen i : ℚ)⁻¹)
      (fun p ↦ (prod_rowLen_inv_concatStaircase hr1 hrk m p.1 p.2).symm),
    Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort (staircaseInterval (k - r) (r + m))
      (fun lam ↦ ∏ j : Fin (k - r), (lam.rowLen j : ℚ)⁻¹),
    Finset.sum_coe_sort (staircaseInterval (r - 1) m)
      (fun lam' ↦ ∏ j : Fin (r - 1), (lam'.rowLen j : ℚ)⁻¹)]

/-- Summand identity for the `tildeB` recursion at index `1 ≤ r ≤ k`. -/
theorem tildeB_mul_tildeB_div {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (m : ℕ) :
    tildeB (k - r) (r + m) * tildeB (r - 1) m / ((m + k : ℚ) * (m + r : ℚ)) =
      (((m + k).descFactorial k : ℚ))⁻¹ *
        ∑ ν ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r),
          ∏ i : Fin k, (ν.rowLen i : ℚ)⁻¹ := by
  rw [sum_icc_alphaDiagram_betaDiagram_rowLen_inv hr1 hrk m, tildeB_def, tildeB_def,
    show r + m + (k - r) = m + k by omega, show m + (r - 1) = m + r - 1 by omega,
    descFactorial_add_factorization hr1 hrk m]
  push_cast
  have hmk : (m + k : ℚ) ≠ 0 := by exact_mod_cast (by omega : m + k ≠ 0)
  have hmr : (m + r : ℚ) ≠ 0 := by exact_mod_cast (by omega : m + r ≠ 0)
  have hd1 : (((m + k).descFactorial (k - r) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hd2 : (((m + r - 1).descFactorial (r - 1) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  field_simp [hmk, hmr, hd1, hd2]

/-- **Quadratic recursion for $\widetilde{B}(k, m)$**: for `1 ≤ k` and `m : ℕ`,
$\widetilde{B}(k, m) =
\sum_{r=1}^k \frac{\widetilde{B}(k - r, r + m)\widetilde{B}(r - 1, m)}{(m + k)(m + r)}$. -/
theorem tildeB_recursion {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    tildeB k m = ∑ r ∈ Finset.Icc 1 k,
      tildeB (k - r) (r + m) * tildeB (r - 1) m / ((m + k : ℚ) * (m + r : ℚ)) := by
  have hcongr : (∑ r ∈ Finset.Icc 1 k,
      tildeB (k - r) (r + m) * tildeB (r - 1) m / ((m + k : ℚ) * (m + r : ℚ))) =
    ∑ r ∈ Finset.Icc 1 k, (((m + k).descFactorial k : ℚ))⁻¹ *
      ∑ ν ∈ Finset.Icc (alphaDiagram k m r) (betaDiagram k m r), ∏ i : Fin k, (ν.rowLen i : ℚ)⁻¹ :=
    Finset.sum_congr rfl fun r hr ↦
      tildeB_mul_tildeB_div (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 m
  rw [hcongr, ← Finset.mul_sum,
    ← Finset.sum_biUnion (pairwiseDisjoint_icc_alphaDiagram_betaDiagram k m),
    ← staircaseInterval_eq_biUnion_alpha_beta hk m, ← tildeB_def]

end Papers.arxiv_2107_09149
