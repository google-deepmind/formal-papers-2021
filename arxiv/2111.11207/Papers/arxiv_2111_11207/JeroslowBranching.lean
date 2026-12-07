module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria-Florina Balcan, Siddharth Prasad,
   Tuomas Sandholm, Ellen Vitercik, "Improved Sample Complexity Bounds for Branch-and-Cut",
   arXiv:2111.11207 (v2), https://arxiv.org/abs/2111.11207. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jeroslow's Binary Integer Program and Multivariable Branching

Formalization under standard Lean axioms of Balcan, Prasad, Sandholm, and Vitercik,
"Improved Sample Complexity Bounds for Branch-and-Cut" (`arXiv:2111.11207v2`), Section 4.1.1
(Theorem 4.1):

## Main declarations

- `jeroslowLPFeasible`, `jeroslowIPFeasible`, `jeroslowObj`, `jeroslowIP_infeasible_of_odd`,
  `jeroslowLP_optimum`, `jeroslow_multivariable_branch_three_nodes`.
- `SingleVarBBTree`, `SingleVarBBTree.nodeCount`, `jeroslowNodeLPFeasible`,
  `jeroslowNodeFathomable`, `IsValidJeroslowSingleVarTree`, `jeroslow_node_lpFeasible_iff`,
  `jeroslow_singleVar_nodeCount_eq`, `exists_valid_jeroslowSingleVarTree`,
  `jeroslow_theorem41_counterexample`.
- `MultivarBBTree`, `IsValidJeroslowMultivarTree`, `jeroslow_theorem41_repaired`.

## Source correspondence

- `arxiv.tex`, Section 4.1.1, Theorem 4.1 (lines 200–213):
  Jeroslow's binary IP counterexample and multivariable branching separation.

## Formalization Notes

- **Section 4.1.1, Theorem 4.1 (`arxiv.tex` lines 205–211, `arXiv:2111.11207v2`)**: The statement of
  Theorem 4.1 asserts that for any $n$, single-variable branch-and-bound builds a tree of size
  $2^{(n - 1) / 2}$ on $\max \{ \sum_{i=1}^n x_i : 2 \sum_{i=1}^n x_i = n,\ x \in \{0, 1\}^n \}$.
  First, the theorem statement omits the parity hypothesis that $n$ is odd (used in its proof: for
  even $n = 2k \ge 2$, any binary vector with $k$ ones is feasible and optimal, so the root fathoms
  in $1$ node). Second, even for odd $n = 2k + 1$, every valid single-variable branch-and-bound
  tree has exact size $2\binom{n + 1}{(n + 1) / 2} - 1 = 2\binom{2k + 2}{k + 1} - 1 \ge
  2^{(n + 1) / 2} - 1 > 2^{(n - 1) / 2}$ (e.g., $3 \ne 1$ at $n = 1$ and $11 \ne 2$ at $n = 3$).
-/

public section

namespace Papers.arxiv_2111_11207

/-! ### Part 1: Jeroslow's Binary IP and Multivariable Branching -/

section Jeroslow

/-- LP relaxation feasibility for Jeroslow's $n$-variable binary IP:
$0 \le x_i \le 1$ for all $i$ and $2 \sum_{i=1}^n x_i = n$. -/
@[expose] def jeroslowLPFeasible (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ 2 * (∑ i, x i) = n

/-- Binary IP feasibility for Jeroslow's $n$-variable binary IP:
$x_i \in \{0, 1\}$ for all $i$ and $2 \sum_{i=1}^n x_i = n$. -/
@[expose] def jeroslowIPFeasible (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧ 2 * (∑ i, x i) = n

/-- Linear objective function $\sum_{i=1}^n x_i$ for Jeroslow's binary IP. -/
@[expose] def jeroslowObj {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i

/-- Every LP-feasible vector for Jeroslow's IP has objective value $n / 2$. -/
lemma jeroslowLPFeasible.obj_eq {n : ℕ} {x : Fin n → ℝ}
    (hx : jeroslowLPFeasible n x) : jeroslowObj x = (n : ℝ) / 2 := by
  have hsum : 2 * (∑ i, x i) = n := hx.2; rw [jeroslowObj]; linarith

private lemma sum_eq_nat_of_zero_one {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i = 0 ∨ x i = 1) : ∃ m : ℕ, ∑ i, x i = (m : ℝ) := by
  refine Finset.sum_induction x (fun s ↦ ∃ m : ℕ, s = (m : ℝ))
    (fun _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, by push_cast; rw [h₁, h₂]⟩)
    ⟨0, Nat.cast_zero.symm⟩ fun i _ ↦ ?_
  rcases hx i with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [h1]⟩

/-- For every odd dimension $n = 2k + 1$, Jeroslow's binary IP is infeasible. -/
theorem jeroslowIP_infeasible_of_odd (k : ℕ) : ¬ ∃ x, jeroslowIPFeasible (2 * k + 1) x := by
  rintro ⟨x, hx_bin, hx_sum⟩
  obtain ⟨m, hm⟩ := sum_eq_nat_of_zero_one x hx_bin
  rw [hm] at hx_sum
  have hnat : 2 * m = 2 * k + 1 := by exact_mod_cast hx_sum
  omega

/-- For every $n$, $x^* = (1/2, \dots, 1/2)$ is LP-feasible and achieves the global LP maximum
value $n / 2$. -/
theorem jeroslowLP_optimum (n : ℕ) :
    let xStar : Fin n → ℝ := fun _ ↦ (1 / 2 : ℝ)
    jeroslowLPFeasible n xStar ∧ jeroslowObj xStar = (n : ℝ) / 2 ∧
      ∀ x, jeroslowLPFeasible n x → jeroslowObj x ≤ jeroslowObj xStar := by
  intro xStar
  have hfeas : jeroslowLPFeasible n xStar := by
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [xStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨hfeas, hfeas.obj_eq, fun x hx ↦ by rw [hx.obj_eq, hfeas.obj_eq]⟩

/-- For every odd $n = 2k + 1$, branching on `Finset.univ` at $x^* = (1/2, \dots, 1/2)$ produces
two child LP subproblems with $\sum_i x_i \le k$ and $\sum_i x_i \ge k + 1$, both of which are
LP-infeasible over $\mathbb{R}$. -/
theorem jeroslow_multivariable_branch_three_nodes (k : ℕ) :
    let n := 2 * k + 1
    (⌊(n : ℝ) / 2⌋ : ℝ) = (k : ℝ) ∧
      (⌈(n : ℝ) / 2⌉ : ℝ) = (k : ℝ) + 1 ∧
      (¬ ∃ x, jeroslowLPFeasible n x ∧ ∑ i ∈ Finset.univ, x i ≤ ⌊(n : ℝ) / 2⌋) ∧
      (¬ ∃ x, jeroslowLPFeasible n x ∧ (⌈(n : ℝ) / 2⌉ : ℝ) ≤ ∑ i ∈ Finset.univ, x i) := by
  intro n
  have hfl : (⌊(n : ℝ) / 2⌋ : ℝ) = (k : ℝ) := by
    have : ⌊(n : ℝ) / 2⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]; dsimp [n]; push_cast; constructor <;> linarith
    rw [this]; rfl
  have hcl : (⌈(n : ℝ) / 2⌉ : ℝ) = (k : ℝ) + 1 := by
    have : ⌈(n : ℝ) / 2⌉ = (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]; dsimp [n]; push_cast; constructor <;> linarith
    rw [this]; push_cast; rfl
  refine ⟨hfl, hcl, ?_, ?_⟩
  · rintro ⟨x, hx, hle⟩
    have h2 := hx.2; dsimp [n] at h2 ⊢; push_cast at h2; rw [hfl] at hle; linarith
  · rintro ⟨x, hx, hge⟩
    have h2 := hx.2; dsimp [n] at h2 ⊢; push_cast at h2; rw [hcl] at hge; linarith

/-- Binary search tree with single-variable branching on `Fin n`. -/
inductive SingleVarBBTree (n : ℕ) : Type
  | fathom : SingleVarBBTree n
  | branch (var : Fin n) (left right : SingleVarBBTree n) : SingleVarBBTree n

/-- Total number of nodes in a single-variable branch-and-bound tree. -/
@[expose, simp]
def SingleVarBBTree.nodeCount {n : ℕ} : SingleVarBBTree n → ℕ
  | .fathom => 1
  | .branch _ l r => 1 + l.nodeCount + r.nodeCount

/-- Node LP relaxation feasibility for Jeroslow's binary IP with variables in `fixed0` fixed to
`0` and variables in `fixed1` fixed to `1`. -/
def jeroslowNodeLPFeasible (n : ℕ) (fixed0 fixed1 : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  jeroslowLPFeasible n x ∧ (∀ i ∈ fixed0, x i = 0) ∧ (∀ i ∈ fixed1, x i = 1)

lemma jeroslowNodeLPFeasible_iff (n : ℕ) (fixed0 fixed1 : Finset (Fin n)) (x : Fin n → ℝ) :
    jeroslowNodeLPFeasible n fixed0 fixed1 x ↔
      jeroslowLPFeasible n x ∧ (∀ i ∈ fixed0, x i = 0) ∧ (∀ i ∈ fixed1, x i = 1) :=
  Iff.rfl

/-- Fathoming condition at a node `(fixed0, fixed1)` of Jeroslow's binary IP: either the node LP
relaxation is infeasible, or it admits an integral optimal solution. -/
def jeroslowNodeFathomable (n : ℕ) (fixed0 fixed1 : Finset (Fin n)) : Prop :=
  (¬ ∃ x, jeroslowNodeLPFeasible n fixed0 fixed1 x) ∨
    (∃ x, jeroslowNodeLPFeasible n fixed0 fixed1 x ∧ (∀ i, x i = 0 ∨ x i = 1) ∧
      ∀ y, jeroslowNodeLPFeasible n fixed0 fixed1 y → jeroslowObj y ≤ jeroslowObj x)

lemma jeroslowNodeFathomable_iff (n : ℕ) (fixed0 fixed1 : Finset (Fin n)) :
    jeroslowNodeFathomable n fixed0 fixed1 ↔
      (¬ ∃ x, jeroslowNodeLPFeasible n fixed0 fixed1 x) ∨
        (∃ x, jeroslowNodeLPFeasible n fixed0 fixed1 x ∧ (∀ i, x i = 0 ∨ x i = 1) ∧
          ∀ y, jeroslowNodeLPFeasible n fixed0 fixed1 y → jeroslowObj y ≤ jeroslowObj x) :=
  Iff.rfl

/-- Validity predicate for a single-variable branch-and-bound tree `T` starting from fixed-variable
sets `fixed0` and `fixed1`. -/
def IsValidJeroslowSingleVarTree (n : ℕ) :
    Finset (Fin n) → Finset (Fin n) → SingleVarBBTree n → Prop
  | fixed0, fixed1, .fathom => Disjoint fixed0 fixed1 ∧ jeroslowNodeFathomable n fixed0 fixed1
  | fixed0, fixed1, .branch var l r =>
      Disjoint fixed0 fixed1 ∧ ¬ jeroslowNodeFathomable n fixed0 fixed1 ∧
        var ∉ fixed0 ∪ fixed1 ∧
        IsValidJeroslowSingleVarTree n (insert var fixed0) fixed1 l ∧
        IsValidJeroslowSingleVarTree n fixed0 (insert var fixed1) r

lemma isValidJeroslowSingleVarTree_fathom (n : ℕ) (fixed0 fixed1 : Finset (Fin n)) :
    IsValidJeroslowSingleVarTree n fixed0 fixed1 .fathom ↔
      Disjoint fixed0 fixed1 ∧ jeroslowNodeFathomable n fixed0 fixed1 := Iff.rfl

lemma isValidJeroslowSingleVarTree_branch (n : ℕ) (fixed0 fixed1 : Finset (Fin n))
    (var : Fin n) (l r : SingleVarBBTree n) :
    IsValidJeroslowSingleVarTree n fixed0 fixed1 (.branch var l r) ↔
      Disjoint fixed0 fixed1 ∧ ¬ jeroslowNodeFathomable n fixed0 fixed1 ∧
        var ∉ fixed0 ∪ fixed1 ∧
        IsValidJeroslowSingleVarTree n (insert var fixed0) fixed1 l ∧
        IsValidJeroslowSingleVarTree n fixed0 (insert var fixed1) r := Iff.rfl

private lemma card_fixed1_le_of_jeroslowNodeLPFeasible (k : ℕ)
    (fixed0 fixed1 : Finset (Fin (2 * k + 1))) {x : Fin (2 * k + 1) → ℝ}
    (hx : jeroslowNodeLPFeasible (2 * k + 1) fixed0 fixed1 x) : fixed1.card ≤ k := by
  have hsum1 : ∑ i ∈ fixed1, x i = (fixed1.card : ℝ) := by
    calc ∑ i ∈ fixed1, x i = ∑ _i ∈ fixed1, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ hx.2.2 i hi
      _ = (fixed1.card : ℝ) := by simp
  have hle : (fixed1.card : ℝ) ≤ ∑ i, x i :=
    hsum1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ fixed1)
      fun i _ _ ↦ (hx.1.1 i).1
  have hnat : 2 * fixed1.card ≤ 2 * k + 1 := by
    exact_mod_cast (by linarith [hx.1.2] : 2 * (fixed1.card : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ))
  omega

/-- Characterization of node LP feasibility for Jeroslow's binary IP in odd dimension $2k + 1$:
a node with disjoint fixed sets `(fixed0, fixed1)` is LP-feasible if and only if
`|fixed0| ≤ k` and `|fixed1| ≤ k`, and whenever feasible it admits no integral solution. -/
theorem jeroslow_node_lpFeasible_iff (k : ℕ)
    (fixed0 fixed1 : Finset (Fin (2 * k + 1))) (hdisj : Disjoint fixed0 fixed1) :
    ((∃ x, jeroslowNodeLPFeasible (2 * k + 1) fixed0 fixed1 x) ↔
      fixed0.card ≤ k ∧ fixed1.card ≤ k) ∧
    (∀ x, jeroslowNodeLPFeasible (2 * k + 1) fixed0 fixed1 x → ¬ ∀ i, x i = 0 ∨ x i = 1) := by
  refine ⟨⟨?_, ?_⟩, fun x hx hbin ↦ jeroslowIP_infeasible_of_odd k ⟨x, hbin, hx.1.2⟩⟩
  · rintro ⟨x, hx⟩
    have h1 := card_fixed1_le_of_jeroslowNodeLPFeasible k fixed0 fixed1 hx
    let y : Fin (2 * k + 1) → ℝ := fun i ↦ 1 - x i
    have hy : jeroslowNodeLPFeasible (2 * k + 1) fixed1 fixed0 y := by
      refine ⟨⟨fun i ↦ ⟨by linarith [(hx.1.1 i).2], by linarith [(hx.1.1 i).1]⟩, ?_⟩,
        fun i hi ↦ by simp [y, hx.2.2 i hi], fun i hi ↦ by simp [y, hx.2.1 i hi]⟩
      have h2 := hx.1.2
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast at h2 ⊢; linarith
    exact ⟨card_fixed1_le_of_jeroslowNodeLPFeasible k fixed1 fixed0 hy, h1⟩
  · rintro ⟨h0, h1⟩
    classical
    let F : Finset (Fin (2 * k + 1)) := Finset.univ \ (fixed0 ∪ fixed1)
    have hcard_F : F.card = 2 * k + 1 - (fixed0.card + fixed1.card) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj]
    have hF_pos : 0 < F.card := by omega
    have hF_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_pos.ne'
    let v : ℝ := ((k : ℝ) + 1 / 2 - (fixed1.card : ℝ)) / (F.card : ℝ)
    have hv_nonneg : 0 ≤ v := div_nonneg
      (by have : (fixed1.card : ℝ) ≤ k := Nat.cast_le.mpr h1; linarith) (Nat.cast_nonneg _)
    have hv_le_one : v ≤ 1 := by
      have hk0 : (fixed0.card : ℝ) ≤ k := Nat.cast_le.mpr h0
      have hle : fixed0.card + fixed1.card ≤ 2 * k + 1 := by omega
      have hF_real : (F.card : ℝ) = 2 * (k : ℝ) + 1 - (fixed0.card : ℝ) - (fixed1.card : ℝ) := by
        rw [hcard_F]; push_cast [hle]; ring
      exact (div_le_one (Nat.cast_pos.mpr hF_pos)).mpr (by linarith)
    let x : Fin (2 * k + 1) → ℝ := fun i ↦
      if i ∈ fixed1 then 1 else if i ∈ fixed0 then 0 else v
    refine ⟨x, ⟨fun i ↦ ?_, ?_⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hi1 : i ∈ fixed1 <;> by_cases hi0 : i ∈ fixed0 <;>
        simp [x, hi1, hi0, hv_nonneg, hv_le_one]
    · have hpart1 : Disjoint fixed1 (fixed0 ∪ F) := Finset.disjoint_left.mpr fun i hi1 hi ↦ by
        rcases Finset.mem_union.mp hi with hi0 | hiF
        · exact Finset.disjoint_left.mp hdisj hi0 hi1
        · exact (Finset.mem_sdiff.mp hiF).2 (Finset.mem_union_right fixed0 hi1)
      have hpart2 : Disjoint fixed0 F := Finset.disjoint_left.mpr fun i hi0 hiF ↦
        (Finset.mem_sdiff.mp hiF).2 (Finset.mem_union_left fixed1 hi0)
      have huniv : Finset.univ = fixed1 ∪ (fixed0 ∪ F) := by
        ext i; simp only [F, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, not_or, true_iff]
        tauto
      have hsum1 : ∑ i ∈ fixed1, x i = (fixed1.card : ℝ) := by
        calc ∑ i ∈ fixed1, x i = ∑ _i ∈ fixed1, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [x, hi]
          _ = (fixed1.card : ℝ) := by simp
      have hsum0 : ∑ i ∈ fixed0, x i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp [x, Finset.disjoint_left.mp hdisj hi, hi]
      have hsumF : ∑ i ∈ F, x i = (k : ℝ) + 1 / 2 - (fixed1.card : ℝ) := by
        have hconst : ∑ i ∈ F, x i = (F.card : ℝ) * v := by
          calc ∑ i ∈ F, x i = ∑ _i ∈ F, v := Finset.sum_congr rfl fun i hi ↦ by
                have hi' : i ∉ fixed0 ∧ i ∉ fixed1 := by simpa [F] using hi
                simp [x, hi'.2, hi'.1]
            _ = (F.card : ℝ) * v := by simp
        rw [hconst]; dsimp [v]; field_simp [hF_ne]
      rw [huniv, Finset.sum_union hpart1, Finset.sum_union hpart2, hsum1, hsum0, hsumF]
      push_cast; ring
    · simp [x, Finset.disjoint_left.mp hdisj hi, hi]
    · simp [x, hi]

private lemma jeroslow_singleVar_subtree_nodeCount_eq (k : ℕ) :
    ∀ (T : SingleVarBBTree (2 * k + 1)) (fixed0 fixed1 : Finset (Fin (2 * k + 1))),
      IsValidJeroslowSingleVarTree (2 * k + 1) fixed0 fixed1 T →
      fixed0.card ≤ k + 1 → fixed1.card ≤ k + 1 →
      T.nodeCount =
        2 * Nat.choose (2 * k + 2 - fixed0.card - fixed1.card) (k + 1 - fixed0.card) - 1
  | .fathom, fixed0, fixed1, ⟨hdisj, hfath⟩, h0, h1 => by
      have hnot_both : ¬ (fixed0.card ≤ k ∧ fixed1.card ≤ k) := by
        rintro ⟨hk0, hk1⟩
        obtain ⟨x, hx⟩ := (jeroslow_node_lpFeasible_iff k fixed0 fixed1 hdisj).1.mpr ⟨hk0, hk1⟩
        rcases hfath with hinfeas | ⟨y, hy, hybin, _⟩
        · exact hinfeas ⟨x, hx⟩
        · exact (jeroslow_node_lpFeasible_iff k fixed0 fixed1 hdisj).2 y hy hybin
      have hchoose_one :
          Nat.choose (2 * k + 2 - fixed0.card - fixed1.card) (k + 1 - fixed0.card) = 1 := by
        rcases lt_or_ge k fixed0.card with hk0 | hk0
        · have heq : k + 1 - fixed0.card = 0 := by omega
          rw [heq, Nat.choose_zero_right]
        · have heq : 2 * k + 2 - fixed0.card - fixed1.card = k + 1 - fixed0.card := by omega
          rw [heq, Nat.choose_self]
      simp [hchoose_one]
  | .branch var l r, fixed0, fixed1, ⟨hdisj, hnfath, hvar, hl, hr⟩, h0, h1 => by
      have hfeas : ∃ x, jeroslowNodeLPFeasible (2 * k + 1) fixed0 fixed1 x := by
        by_contra hinfeas; exact hnfath (Or.inl hinfeas)
      obtain ⟨hk0, hk1⟩ := (jeroslow_node_lpFeasible_iff k fixed0 fixed1 hdisj).1.mp hfeas
      have hvar0 : var ∉ fixed0 := fun h ↦ hvar (Finset.mem_union_left fixed1 h)
      have hvar1 : var ∉ fixed1 := fun h ↦ hvar (Finset.mem_union_right fixed0 h)
      have hcard0 := Finset.card_insert_of_notMem hvar0
      have hcard1 := Finset.card_insert_of_notMem hvar1
      have ihl := jeroslow_singleVar_subtree_nodeCount_eq k l (insert var fixed0) fixed1 hl
        (by omega) (by omega)
      have ihr := jeroslow_singleVar_subtree_nodeCount_eq k r fixed0 (insert var fixed1) hr
        (by omega) (by omega)
      let p := k - fixed0.card
      let q := k - fixed1.card
      have hp : k + 1 - fixed0.card = p + 1 := by omega
      have hp0 : k + 1 - (insert var fixed0).card = p := by omega
      have htot : 2 * k + 2 - fixed0.card - fixed1.card = p + q + 2 := by omega
      have htotL : 2 * k + 2 - (insert var fixed0).card - fixed1.card = p + q + 1 := by omega
      have htotR : 2 * k + 2 - fixed0.card - (insert var fixed1).card = p + q + 1 := by omega
      rw [htotL, hp0] at ihl; rw [htotR, hp] at ihr
      have hcL : 1 ≤ Nat.choose (p + q + 1) p := Nat.choose_pos (by omega)
      have hcR : 1 ≤ Nat.choose (p + q + 1) (p + 1) := Nat.choose_pos (by omega)
      have hpascal : Nat.choose (p + q + 2) (p + 1) =
          Nat.choose (p + q + 1) p + Nat.choose (p + q + 1) (p + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ (p + q + 1) p
      simp only [SingleVarBBTree.nodeCount]; rw [ihl, ihr, htot, hp, hpascal]; omega

private lemma two_pow_le_central_choose : ∀ m : ℕ, 2 ^ m ≤ Nat.choose (2 * m) m
  | 0 => by simp
  | m + 1 => by
      have ih := two_pow_le_central_choose m
      have hpascal : Nat.choose (2 * m + 2) (m + 1) =
          Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ (2 * m + 1) m
      have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have hsub : 2 * m + 1 - (m + 1) = m := by omega
        simpa [hsub] using (Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)).symm
      have hmono : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_le_choose m (Nat.le_succ (2 * m))
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hmul2 : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [hmul2, hpascal, hsymm]; omega

/-- Exact node count of every valid single-variable branch-and-bound tree on Jeroslow's binary IP
in odd dimension $n = 2k + 1$: every valid tree has exact size $2\binom{2k+2}{k+1} - 1$, which
satisfies $2^{k+1} - 1 \le \mathrm{nodeCount}(T)$ and $2^k < \mathrm{nodeCount}(T)$. -/
theorem jeroslow_singleVar_nodeCount_eq (k : ℕ) (T : SingleVarBBTree (2 * k + 1))
    (hT : IsValidJeroslowSingleVarTree (2 * k + 1) ∅ ∅ T) :
    T.nodeCount = 2 * Nat.choose (2 * k + 2) (k + 1) - 1 ∧
      2 ^ (k + 1) - 1 ≤ T.nodeCount ∧ 2 ^ k < T.nodeCount := by
  have heq : T.nodeCount = 2 * Nat.choose (2 * k + 2) (k + 1) - 1 := by
    simpa using jeroslow_singleVar_subtree_nodeCount_eq k T ∅ ∅ hT (Nat.zero_le _) (Nat.zero_le _)
  have hcentral : 2 ^ (k + 1) ≤ Nat.choose (2 * k + 2) (k + 1) := by
    simpa [Nat.mul_add] using two_pow_le_central_choose (k + 1)
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  refine ⟨heq, by omega, by omega⟩

private lemma jeroslowNodeFathomable_of_union_eq_univ (n : ℕ)
    (fixed0 fixed1 : Finset (Fin n)) (huniv : fixed0 ∪ fixed1 = Finset.univ) :
    jeroslowNodeFathomable n fixed0 fixed1 := by
  by_cases hfeas : ∃ x, jeroslowNodeLPFeasible n fixed0 fixed1 x
  · obtain ⟨x, hx⟩ := hfeas
    refine Or.inr ⟨x, hx, fun i ↦ ?_, fun y hy ↦ by rw [hy.1.obj_eq, hx.1.obj_eq]⟩
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ i) with hi0 | hi1
    · exact Or.inl (hx.2.1 i hi0)
    · exact Or.inr (hx.2.2 i hi1)
  · exact Or.inl hfeas

private lemma exists_valid_jeroslowSingleVarSubtree (n : ℕ) :
    ∀ (m : ℕ) (fixed0 fixed1 : Finset (Fin n)),
      Disjoint fixed0 fixed1 → n - (fixed0.card + fixed1.card) ≤ m →
      ∃ T : SingleVarBBTree n, IsValidJeroslowSingleVarTree n fixed0 fixed1 T
  | 0, fixed0, fixed1, hdisj, hm => by
      have huniv : fixed0 ∪ fixed1 = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle := Finset.card_le_univ (fixed0 ∪ fixed1)
        rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle ⊢; omega
      exact ⟨.fathom, hdisj, jeroslowNodeFathomable_of_union_eq_univ n fixed0 fixed1 huniv⟩
  | m + 1, fixed0, fixed1, hdisj, hm => by
      classical
      by_cases hfath : jeroslowNodeFathomable n fixed0 fixed1
      · exact ⟨.fathom, hdisj, hfath⟩
      · have hne_univ : fixed0 ∪ fixed1 ≠ Finset.univ :=
          fun huniv ↦ hfath (jeroslowNodeFathomable_of_union_eq_univ n fixed0 fixed1 huniv)
        have hrem_ne : (Finset.univ \ (fixed0 ∪ fixed1)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hempty; apply hne_univ
          rw [Finset.eq_univ_iff_forall]; intro i; by_contra hi
          have : i ∈ Finset.univ \ (fixed0 ∪ fixed1) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          rw [hempty] at this; exact Finset.notMem_empty i this
        obtain ⟨var, hvar_mem⟩ := hrem_ne
        have hvar : var ∉ fixed0 ∪ fixed1 := (Finset.mem_sdiff.mp hvar_mem).2
        have hvar0 : var ∉ fixed0 := fun h ↦ hvar (Finset.mem_union_left fixed1 h)
        have hvar1 : var ∉ fixed1 := fun h ↦ hvar (Finset.mem_union_right fixed0 h)
        obtain ⟨l, hl⟩ := exists_valid_jeroslowSingleVarSubtree n m (insert var fixed0) fixed1
          (Finset.disjoint_insert_left.mpr ⟨hvar1, hdisj⟩)
          (by rw [Finset.card_insert_of_notMem hvar0]; omega)
        obtain ⟨r, hr⟩ := exists_valid_jeroslowSingleVarSubtree n m fixed0 (insert var fixed1)
          (Finset.disjoint_insert_right.mpr ⟨hvar0, hdisj⟩)
          (by rw [Finset.card_insert_of_notMem hvar1]; omega)
        exact ⟨.branch var l r, hdisj, hfath, hvar, hl, hr⟩

/-- Existence of a valid single-variable branch-and-bound tree on Jeroslow's binary IP for every
dimension $n$. -/
theorem exists_valid_jeroslowSingleVarTree (n : ℕ) :
    ∃ T : SingleVarBBTree n, IsValidJeroslowSingleVarTree n ∅ ∅ T :=
  exists_valid_jeroslowSingleVarSubtree n n ∅ ∅ (Finset.disjoint_empty_left ∅) (by simp)

/-- Disproof of the literal tree-size formula $2^{(n - 1) / 2}$ in Theorem 4.1 of
`arXiv:2111.11207v2`: at $n = 1$ every valid single-variable tree has $3 \ne 1$ nodes, and at
$n = 3$ every valid single-variable tree has $11 \ne 2$ nodes. -/
theorem jeroslow_theorem41_counterexample :
    (¬ ∀ n : ℕ, ∃ T : SingleVarBBTree n,
      IsValidJeroslowSingleVarTree n ∅ ∅ T ∧ T.nodeCount = 2 ^ ((n - 1) / 2)) ∧
    (∀ T : SingleVarBBTree 1, IsValidJeroslowSingleVarTree 1 ∅ ∅ T →
      T.nodeCount = 3 ∧ T.nodeCount ≠ 2 ^ ((1 - 1) / 2)) ∧
    (∀ T : SingleVarBBTree 3, IsValidJeroslowSingleVarTree 3 ∅ ∅ T →
      T.nodeCount = 11 ∧ T.nodeCount ≠ 2 ^ ((3 - 1) / 2)) := by
  have h1 : ∀ T : SingleVarBBTree 1, IsValidJeroslowSingleVarTree 1 ∅ ∅ T →
      T.nodeCount = 3 ∧ T.nodeCount ≠ 2 ^ ((1 - 1) / 2) := fun T hT ↦ by
    have hcnt := (jeroslow_singleVar_nodeCount_eq 0 T hT).1
    have hval : 2 * Nat.choose 2 1 - 1 = 3 := by decide
    have hpow : 2 ^ ((1 - 1) / 2) = 1 := by decide
    rw [hcnt, hval, hpow]; exact ⟨rfl, by decide⟩
  have h3 : ∀ T : SingleVarBBTree 3, IsValidJeroslowSingleVarTree 3 ∅ ∅ T →
      T.nodeCount = 11 ∧ T.nodeCount ≠ 2 ^ ((3 - 1) / 2) := fun T hT ↦ by
    have hcnt := (jeroslow_singleVar_nodeCount_eq 1 T hT).1
    have hval : 2 * Nat.choose 4 2 - 1 = 11 := by decide
    have hpow : 2 ^ ((3 - 1) / 2) = 2 := by decide
    rw [hcnt, hval, hpow]; exact ⟨rfl, by decide⟩
  refine ⟨fun hall ↦ ?_, h1, h3⟩
  obtain ⟨T, hT, heq⟩ := hall 3; exact (h3 T hT).2 heq

/-- Binary search tree with multivariable branching on subsets `S : Finset (Fin n)`. -/
inductive MultivarBBTree (n : ℕ) : Type
  | fathom : MultivarBBTree n
  | branch (S : Finset (Fin n)) (left right : MultivarBBTree n) : MultivarBBTree n

/-- Total number of nodes in a multivariable branch-and-bound tree. -/
@[expose, simp]
def MultivarBBTree.nodeCount {n : ℕ} : MultivarBBTree n → ℕ
  | .fathom => 1
  | .branch _ l r => 1 + l.nodeCount + r.nodeCount

/-- Satisfaction of accumulated multivariable branching constraints. -/
def satisfiesMultivarCuts {n : ℕ} (cuts : List (Finset (Fin n) × ℝ × Bool))
    (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ cuts, if c.2.2 then ∑ i ∈ c.1, x i ≤ c.2.1 else c.2.1 ≤ ∑ i ∈ c.1, x i

/-- Node LP relaxation feasibility under accumulated multivariable branching cuts. -/
def jeroslowMultivarNodeLPFeasible (n : ℕ)
    (cuts : List (Finset (Fin n) × ℝ × Bool)) (x : Fin n → ℝ) : Prop :=
  jeroslowLPFeasible n x ∧ satisfiesMultivarCuts cuts x

/-- Fathoming condition for a multivariable branch-and-bound node on Jeroslow's binary IP. -/
def jeroslowMultivarNodeFathomable (n : ℕ)
    (cuts : List (Finset (Fin n) × ℝ × Bool)) : Prop :=
  (¬ ∃ x, jeroslowMultivarNodeLPFeasible n cuts x) ∨
    (∃ x, jeroslowMultivarNodeLPFeasible n cuts x ∧ (∀ i, x i = 0 ∨ x i = 1) ∧
      ∀ y, jeroslowMultivarNodeLPFeasible n cuts y → jeroslowObj y ≤ jeroslowObj x)

/-- Validity predicate for multivariable branch-and-bound trees on Jeroslow's binary IP. -/
def IsValidJeroslowMultivarTree (n : ℕ) :
    List (Finset (Fin n) × ℝ × Bool) → MultivarBBTree n → Prop
  | cuts, .fathom => jeroslowMultivarNodeFathomable n cuts
  | cuts, .branch S l r =>
      ¬ jeroslowMultivarNodeFathomable n cuts ∧
        ∃ xLP, jeroslowMultivarNodeLPFeasible n cuts xLP ∧
          (∀ y, jeroslowMultivarNodeLPFeasible n cuts y → jeroslowObj y ≤ jeroslowObj xLP) ∧
          (¬ ∃ z : ℤ, ∑ i ∈ S, xLP i = (z : ℝ)) ∧
          IsValidJeroslowMultivarTree n ((S, (⌊∑ i ∈ S, xLP i⌋ : ℝ), true) :: cuts) l ∧
          IsValidJeroslowMultivarTree n ((S, (⌈∑ i ∈ S, xLP i⌉ : ℝ), false) :: cuts) r

/-- Repaired Theorem 4.1 for Jeroslow's binary IP in every odd dimension $n = 2k + 1$. -/
theorem jeroslow_theorem41_repaired {n : ℕ} (hn : Odd n) :
    (¬ ∃ x, jeroslowIPFeasible n x) ∧
    (∃ xStar, jeroslowLPFeasible n xStar ∧ jeroslowObj xStar = (n : ℝ) / 2 ∧
      ∀ x, jeroslowLPFeasible n x → jeroslowObj x ≤ jeroslowObj xStar) ∧
    ((∃ T, IsValidJeroslowSingleVarTree n ∅ ∅ T) ∧
      ∀ T, IsValidJeroslowSingleVarTree n ∅ ∅ T →
        T.nodeCount = 2 * Nat.choose (n + 1) ((n + 1) / 2) - 1 ∧
        2 ^ ((n + 1) / 2) - 1 ≤ T.nodeCount ∧ 2 ^ ((n - 1) / 2) < T.nodeCount) ∧
    (∃ T : MultivarBBTree n, IsValidJeroslowMultivarTree n [] T ∧ T.nodeCount = 3 ∧
      (¬ ∃ x, jeroslowLPFeasible n x ∧ ∑ i ∈ Finset.univ, x i ≤ ⌊(n : ℝ) / 2⌋) ∧
      (¬ ∃ x, jeroslowLPFeasible n x ∧ (⌈(n : ℝ) / 2⌉ : ℝ) ≤ ∑ i ∈ Finset.univ, x i)) := by
  obtain ⟨k, rfl⟩ := hn
  let xStar : Fin (2 * k + 1) → ℝ := fun _ ↦ (1 / 2 : ℝ)
  obtain ⟨hxStar_feas, hxStar_obj, hxStar_opt⟩ := jeroslowLP_optimum (2 * k + 1)
  have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hdiv2 : (2 * k + 1 - 1) / 2 = k := by omega
  have hsingle : (∃ T, IsValidJeroslowSingleVarTree (2 * k + 1) ∅ ∅ T) ∧
      ∀ T, IsValidJeroslowSingleVarTree (2 * k + 1) ∅ ∅ T →
        T.nodeCount = 2 * Nat.choose (2 * k + 1 + 1) ((2 * k + 1 + 1) / 2) - 1 ∧
        2 ^ ((2 * k + 1 + 1) / 2) - 1 ≤ T.nodeCount ∧
        2 ^ ((2 * k + 1 - 1) / 2) < T.nodeCount := by
    refine ⟨exists_valid_jeroslowSingleVarTree (2 * k + 1), fun T hT ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := jeroslow_singleVar_nodeCount_eq k T hT
    rw [hdiv1, hdiv2]; exact ⟨by simpa [Nat.add_assoc] using h1, h2, h3⟩
  obtain ⟨_, _, hleft_inf, hright_inf⟩ := jeroslow_multivariable_branch_three_nodes k
  have hroot_nfath : ¬ jeroslowMultivarNodeFathomable (2 * k + 1) [] := by
    rintro (hinfeas | ⟨x, hx, hxbin, _⟩)
    · exact hinfeas ⟨xStar, hxStar_feas, fun _ hc ↦ by simp at hc⟩
    · exact jeroslowIP_infeasible_of_odd k ⟨x, hxbin, hx.1.2⟩
  have hsum_xStar : ∑ i ∈ Finset.univ, xStar i = ((2 * k + 1 : ℕ) : ℝ) / 2 := hxStar_obj
  have hnot_int : ¬ ∃ z : ℤ, ∑ i ∈ Finset.univ, xStar i = (z : ℝ) := by
    rintro ⟨z, hz⟩; rw [hsum_xStar] at hz; push_cast at hz
    have h2 : 2 * (k : ℝ) + 1 = 2 * (z : ℝ) := by linarith
    have hzinj : (2 * k + 1 : ℤ) = 2 * z := by exact_mod_cast h2
    omega
  have hchildL : IsValidJeroslowMultivarTree (2 * k + 1)
      [(Finset.univ, (⌊∑ i ∈ Finset.univ, xStar i⌋ : ℝ), true)] .fathom :=
    Or.inl fun ⟨x, hxLP, hcuts⟩ ↦ hleft_inf ⟨x, hxLP, by
      have hle := hcuts (Finset.univ, (⌊∑ i ∈ Finset.univ, xStar i⌋ : ℝ), true) (by simp)
      rwa [hsum_xStar] at hle⟩
  have hchildR : IsValidJeroslowMultivarTree (2 * k + 1)
      [(Finset.univ, (⌈∑ i ∈ Finset.univ, xStar i⌉ : ℝ), false)] .fathom :=
    Or.inl fun ⟨x, hxLP, hcuts⟩ ↦ hright_inf ⟨x, hxLP, by
      have hge := hcuts (Finset.univ, (⌈∑ i ∈ Finset.univ, xStar i⌉ : ℝ), false) (by simp)
      rwa [hsum_xStar] at hge⟩
  refine ⟨jeroslowIP_infeasible_of_odd k, ⟨xStar, hxStar_feas, hxStar_obj, hxStar_opt⟩,
    hsingle, ⟨.branch Finset.univ .fathom .fathom, ⟨hroot_nfath, xStar,
      ⟨hxStar_feas, fun _ hc ↦ by simp at hc⟩, fun y hy ↦ hxStar_opt y hy.1,
      hnot_int, hchildL, hchildR⟩, by simp, hleft_inf, hright_inf⟩⟩

end Jeroslow

end Papers.arxiv_2111_11207
