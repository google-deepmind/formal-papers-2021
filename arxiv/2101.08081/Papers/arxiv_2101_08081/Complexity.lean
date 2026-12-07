module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Trifonov, "Recursive Trellis
   Processing of Large Polarization Kernels", arXiv:2101.08081 (v2),
   https://arxiv.org/abs/2101.08081. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2101_08081.Defs

/-!
# Complexity Model and Optimal Sectionalization

This module formalizes Section III-B.4 ("Optimal sectionalization") and the binary sectionalization
framework of Section II-B of Peter Trifonov, *Recursive Trellis Processing of Large Polarization
Kernels* (`arXiv:2101.08081v2`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.08081».finalLLRCost`, `Papers.«arxiv-2101.08081».standardMergeAddCount`,
  `Papers.«arxiv-2101.08081».standardMergeCompCount`, `Papers.«arxiv-2101.08081».standardMergeCost`,
  `Papers.«arxiv-2101.08081».localMergeCost`, `Papers.«arxiv-2101.08081».sectionComplexity`,
  `Papers.«arxiv-2101.08081».totalKernelComplexity`:
  atomic operation counts for final LLR extraction, composite branch table merging, subsection
  recursion, and full-kernel complexity across all decoding phases.
- `Papers.«arxiv-2101.08081».standardMergeAddCount_trick4_half`,
  `Papers.«arxiv-2101.08081».specialTrellis1_cost_lt_standardMergeCost`,
  `Papers.«arxiv-2101.08081».localMergeCost_reuse_le`,
  `Papers.«arxiv-2101.08081».sectionComplexity_reuse_le`:
  operation-count reduction theorems for special trellises and forest/subsection reuse.
- `Papers.«arxiv-2101.08081».SectionalizationTree`,
  `Papers.«arxiv-2101.08081».SectionalizationTree.nonempty`,
  `Papers.«arxiv-2101.08081».SectionalizationTree.finite`,
  `Papers.«arxiv-2101.08081».SectionalizationTree.phaseCost`,
  `Papers.«arxiv-2101.08081».SectionalizationTree.jointKernelComplexity`,
  `Papers.«arxiv-2101.08081».exists_optimal_sectionalization`:
  binary sectionalization trees of $[x, y)$, finiteness and nonemptiness of the sectionalization
  space, per-phase and joint kernel complexity, and existence of a jointly optimal sectionalization.
- `Papers.«arxiv-2101.08081».optSectionCost`,
  `Papers.«arxiv-2101.08081».optSectionCost_eq_leaf_of_len_one`,
  `Papers.«arxiv-2101.08081».optSectionCost_eq_min_of_len_two`,
  `Papers.«arxiv-2101.08081».optSectionCost_eq_min_split`,
  `Papers.«arxiv-2101.08081».jointKernelComplexity_no_reuse_eq_sum_add_phaseCost`:
  dynamic-programming Bellman characterization of the minimum section complexity without subsection
  reuse and exact reduction of multi-phase joint optimization without reuse.

## Source correspondence

- Section II-B (`rkp.tex` lines 115, 153): `SectionalizationTree`, `SectionalizationTree.nonempty`
- Section III-B.3 (`rkp.tex` lines 357–359): `specialTrellis1_cost_lt_standardMergeCost`,
  `standardMergeAddCount_trick4_half`
- Section III-B.4 (`rkp.tex` lines 365–378): `finalLLRCost`, `standardMergeAddCount`,
  `standardMergeCompCount`, `standardMergeCost`, `localMergeCost`, `sectionComplexity`,
  `totalKernelComplexity`, `SectionalizationTree.phaseCost`,
  `SectionalizationTree.jointKernelComplexity`, `exists_optimal_sectionalization`,
  `optSectionCost`, `optSectionCost_eq_min_split`

## Formalization notes

Note that `rkp.tex` line 366 writes $\mathbf{C} = \delta_i + \sum_{i=0}^{l-1} c_{i,0,l}$ with $i$
free in $\delta_i$; since $\delta_i$ depends on phase $i$, `totalKernelComplexity` formalizes the
intended per-phase sum $\sum_{i=0}^{l-1} (\delta_i + c_{i,0,l})$.
-/

public section

namespace Papers.arxiv_2101_08081

open BigOperators Finset

/-! ### Atomic complexity expressions -/

/-- Final LLR extraction cost $\delta_i$: $0$ if special trellis 1 or 2 arises at $[0, l)$, and
$1$ subtraction otherwise. -/
def finalLLRCost (isSpecialTrellis1Or2 : Bool) : ℕ :=
  if isSpecialTrellis1Or2 then 0 else 1

/-- Unfolding lemma for `finalLLRCost`. -/
theorem finalLLRCost_def (isSpecialTrellis1Or2 : Bool) :
    finalLLRCost isSpecialTrellis1Or2 = if isSpecialTrellis1Or2 then 0 else 1 := by rfl

@[simp]
theorem finalLLRCost_true : finalLLRCost true = 0 := by rfl

@[simp]
theorem finalLLRCost_false : finalLLRCost false = 1 := by rfl

/-- Final LLR extraction costs at most $1$ operation. -/
theorem finalLLRCost_le_one (isSpecialTrellis1Or2 : Bool) :
    finalLLRCost isSpecialTrellis1Or2 ≤ 1 := by
  cases isSpecialTrellis1Or2 <;> simp

/-- Number of additions $2^{k' + k'' - f}$ required by a standard composite branch table merge. -/
def standardMergeAddCount (k' k'' f : ℕ) : ℕ :=
  2 ^ (k' + k'' - f)

/-- Unfolding lemma for `standardMergeAddCount`. -/
theorem standardMergeAddCount_def (k' k'' f : ℕ) :
    standardMergeAddCount k' k'' f = 2 ^ (k' + k'' - f) := by rfl

/-- Number of comparisons $2^{k'} (2^{k'' - f} - 1)$ required by a standard composite branch table
merge. -/
def standardMergeCompCount (k' k'' f : ℕ) : ℕ :=
  2 ^ k' * (2 ^ (k'' - f) - 1)

/-- Unfolding lemma for `standardMergeCompCount`. -/
theorem standardMergeCompCount_def (k' k'' f : ℕ) :
    standardMergeCompCount k' k'' f = 2 ^ k' * (2 ^ (k'' - f) - 1) := by rfl

/-- Total operation count (additions plus comparisons) of a standard composite branch table
merge. -/
def standardMergeCost (k' k'' f : ℕ) : ℕ :=
  standardMergeAddCount k' k'' f + standardMergeCompCount k' k'' f

/-- Unfolding lemma for `standardMergeCost`. -/
theorem standardMergeCost_def (k' k'' f : ℕ) :
    standardMergeCost k' k'' f =
      standardMergeAddCount k' k'' f + standardMergeCompCount k' k'' f := by rfl

/-- Local merge complexity $m_{i,x,y}$: $0$ if maximization-forest reuse applies, the special
trellis cost $M_j$ if a special trellis applies, and `standardMergeCost k' k'' f` otherwise. -/
def localMergeCost (canReuseForest : Bool) (specialTrellisCost : Option ℕ)
    (k' k'' f : ℕ) : ℕ :=
  if canReuseForest then
    0
  else
    match specialTrellisCost with
    | some m => m
    | none => standardMergeCost k' k'' f

/-- Unfolding lemma for `localMergeCost`. -/
theorem localMergeCost_def (canReuseForest : Bool) (specialTrellisCost : Option ℕ)
    (k' k'' f : ℕ) :
    localMergeCost canReuseForest specialTrellisCost k' k'' f =
      if canReuseForest then
        0
      else
        match specialTrellisCost with
        | some m => m
        | none => standardMergeCost k' k'' f := by rfl

@[simp]
theorem localMergeCost_reuse (specialTrellisCost : Option ℕ) (k' k'' f : ℕ) :
    localMergeCost true specialTrellisCost k' k'' f = 0 := by rfl

@[simp]
theorem localMergeCost_special (m k' k'' f : ℕ) :
    localMergeCost false (some m) k' k'' f = m := by rfl

@[simp]
theorem localMergeCost_standard (k' k'' f : ℕ) :
    localMergeCost false none k' k'' f = standardMergeCost k' k'' f := by rfl

/-- Recursive section complexity $c_{i,x,y}$: equals $m_{i,x,y}$ when subsection composite branch
tables can be reused, and $m_{i,x,y} + c_{i,x,z} + c_{i,z,y}$ otherwise. -/
def sectionComplexity (canReuseSubsections : Bool) (m_ixy c_ixz c_izy : ℕ) : ℕ :=
  if canReuseSubsections then m_ixy else m_ixy + c_ixz + c_izy

/-- Unfolding lemma for `sectionComplexity`. -/
theorem sectionComplexity_def (canReuseSubsections : Bool) (m_ixy c_ixz c_izy : ℕ) :
    sectionComplexity canReuseSubsections m_ixy c_ixz c_izy =
      if canReuseSubsections then m_ixy else m_ixy + c_ixz + c_izy := by rfl

@[simp]
theorem sectionComplexity_reuse (m_ixy c_ixz c_izy : ℕ) :
    sectionComplexity true m_ixy c_ixz c_izy = m_ixy := by rfl

@[simp]
theorem sectionComplexity_no_reuse (m_ixy c_ixz c_izy : ℕ) :
    sectionComplexity false m_ixy c_ixz c_izy = m_ixy + c_ixz + c_izy := by rfl

/-- Total kernel processing complexity $\sum_{i=0}^{l-1} (\delta_i + c_{i,0,l})$ summed over all
decoding phases of an $l \times l$ polarization kernel. -/
def totalKernelComplexity {l : ℕ} (δ c_0_l : Fin l → ℕ) : ℕ :=
  ∑ i : Fin l, (δ i + c_0_l i)

/-- Unfolding lemma for `totalKernelComplexity`. -/
theorem totalKernelComplexity_def {l : ℕ} (δ c_0_l : Fin l → ℕ) :
    totalKernelComplexity δ c_0_l = ∑ i : Fin l, (δ i + c_0_l i) := by rfl

/-- Total kernel complexity splits into the sum of final LLR costs plus the sum of top-section
CBT construction costs. -/
theorem totalKernelComplexity_eq_sum_add_sum {l : ℕ} (δ c_0_l : Fin l → ℕ) :
    totalKernelComplexity δ c_0_l = (∑ i : Fin l, δ i) + ∑ i : Fin l, c_0_l i := by
  rw [totalKernelComplexity_def, Finset.sum_add_distrib]

/-! ### Operation-count reduction theorems -/

/-- Applying the fourth simplification trick ($f = 1$, when $k'' \ge 1$) halves the standard merge
addition count and at least halves the total standard merge operation count. -/
theorem standardMergeAddCount_trick4_half (k' k'' : ℕ) (hk'' : 1 ≤ k'') :
    2 * standardMergeAddCount k' k'' 1 = standardMergeAddCount k' k'' 0 ∧
      2 * standardMergeCost k' k'' 1 ≤ standardMergeCost k' k'' 0 := by
  have hadd : 2 * standardMergeAddCount k' k'' 1 = standardMergeAddCount k' k'' 0 := by
    rw [standardMergeAddCount_def, standardMergeAddCount_def, Nat.sub_zero]
    have hpow : k' + k'' = (k' + k'' - 1) + 1 := by omega
    conv_rhs => rw [hpow, pow_succ, mul_comm]
  have hcomp : 2 * standardMergeCompCount k' k'' 1 ≤ standardMergeCompCount k' k'' 0 := by
    rw [standardMergeCompCount_def, standardMergeCompCount_def, Nat.sub_zero]
    have hpow : k'' = (k'' - 1) + 1 := by omega
    have hpos : 1 ≤ 2 ^ (k'' - 1) := Nat.one_le_pow _ _ (by decide)
    have hineq : 2 * (2 ^ (k'' - 1) - 1) ≤ 2 ^ k'' - 1 := by
      have h2 : 2 ^ k'' = 2 * 2 ^ (k'' - 1) := by
        conv_lhs => rw [hpow, pow_succ, mul_comm]
      omega
    calc
      2 * (2 ^ k' * (2 ^ (k'' - 1) - 1)) = 2 ^ k' * (2 * (2 ^ (k'' - 1) - 1)) := by ring
      _ ≤ 2 ^ k' * (2 ^ k'' - 1) := Nat.mul_le_mul_left _ hineq
  refine ⟨hadd, ?_⟩
  rw [standardMergeCost_def, standardMergeCost_def, mul_add]
  exact Nat.add_le_add (le_of_eq hadd) hcomp

/-- Special trellis 1 ($k' = k'' = 1, f = 0$) requires $1$ comparison instead of $4$ additions and
$2$ comparisons ($6$ total operations) in a standard merge. -/
theorem specialTrellis1_cost_lt_standardMergeCost :
    standardMergeAddCount 1 1 0 = 4 ∧
      standardMergeCompCount 1 1 0 = 2 ∧
      standardMergeCost 1 1 0 = 6 ∧
      localMergeCost false (some 1) 1 1 0 < standardMergeCost 1 1 0 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [localMergeCost_special]
  decide

/-- Forest reuse never increases local merge complexity. -/
theorem localMergeCost_reuse_le (specialTrellisCost : Option ℕ) (k' k'' f : ℕ) :
    localMergeCost true specialTrellisCost k' k'' f ≤
      localMergeCost false specialTrellisCost k' k'' f := by
  rw [localMergeCost_reuse]
  exact Nat.zero_le _

/-- Subsection reuse never increases recursive section complexity. -/
theorem sectionComplexity_reuse_le (m cL cR : ℕ) :
    sectionComplexity true m cL cR ≤ sectionComplexity false m cL cR := by
  rw [sectionComplexity_reuse, sectionComplexity_no_reuse]
  omega

/-! ### Binary sectionalization trees and optimal sectionalization -/

/-- A binary sectionalization tree of the half-open section $[x, y)$: either an atomic base section
of length $y - x \le 2$, or a binary split at an interior index $z$ with $x < z < y$. -/
inductive SectionalizationTree : ℕ → ℕ → Type where
  | leaf {x y : ℕ} (hxy : x < y) (hlen : y - x ≤ 2) : SectionalizationTree x y
  | node {x z y : ℕ} (hxz : x < z) (hzy : z < y)
      (left : SectionalizationTree x z) (right : SectionalizationTree z y) :
      SectionalizationTree x y

namespace SectionalizationTree

/-- Every sectionalization tree of $[x, y)$ witnesses $x < y$. -/
theorem lt_endpoints {x y : ℕ} (T : SectionalizationTree x y) : x < y := by
  cases T with
  | leaf hxy _ => exact hxy
  | node hxz hzy _ _ => exact Nat.lt_trans hxz hzy

private theorem nonempty_aux :
    ∀ n : ℕ, ∀ x y : ℕ, x < y → y - x = n → Nonempty (SectionalizationTree x y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hxy hlen
    by_cases hle : n ≤ 2
    · exact ⟨.leaf hxy (by omega)⟩
    · obtain ⟨left⟩ := ih 1 (by omega) x (x + 1) (by omega) (by omega)
      obtain ⟨right⟩ := ih (n - 1) (by omega) (x + 1) y (by omega) (by omega)
      exact ⟨.node (by omega) (by omega) left right⟩

/-- Every nonempty interval $[x, y)$ with $x < y$ admits at least one binary sectionalization
tree. -/
theorem nonempty {x y : ℕ} (hxy : x < y) : Nonempty (SectionalizationTree x y) :=
  nonempty_aux (y - x) x y hxy rfl

private def encode {x y : ℕ} :
    SectionalizationTree x y →
      Option (Σ z : {z : ℕ // x < z ∧ z < y},
        SectionalizationTree x z.1 × SectionalizationTree z.1 y)
  | .leaf _ _ => none
  | .node hxz hzy left right => some ⟨⟨_, hxz, hzy⟩, left, right⟩

private theorem encode_injective {x y : ℕ} : Function.Injective (@encode x y) := by
  intro t₁ t₂ h
  cases t₁ with
  | leaf _ _ =>
    cases t₂ with
    | leaf _ _ => rfl
    | node _ _ _ _ => simp [encode] at h
  | node hxz₁ hzy₁ l₁ r₁ =>
    cases t₂ with
    | leaf _ _ => simp [encode] at h
    | node hxz₂ hzy₂ l₂ r₂ =>
      simp only [encode, Option.some.injEq] at h
      have hz : (⟨_, hxz₁, hzy₁⟩ : {z : ℕ // x < z ∧ z < y}) = ⟨_, hxz₂, hzy₂⟩ :=
        congrArg Sigma.fst h
      have hzeq : _ = _ := congrArg Subtype.val hz
      subst hzeq
      rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2) with ⟨rfl, rfl⟩
      rfl

private theorem finite_aux :
    ∀ n : ℕ, ∀ x y : ℕ, y - x = n → Finite (SectionalizationTree x y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hlen
    have hsplitFin : Finite {z : ℕ // x < z ∧ z < y} :=
      Finite.of_injective (fun z : {z : ℕ // x < z ∧ z < y} ↦ (⟨z.1, z.2.2⟩ : Fin y))
        fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hbranchFin :
        ∀ z : {z : ℕ // x < z ∧ z < y},
          Finite (SectionalizationTree x z.1 × SectionalizationTree z.1 y) := by
      intro z
      have _ := ih (z.1 - x) (by omega) x z.1 rfl
      have _ := ih (y - z.1) (by omega) z.1 y rfl
      exact inferInstance
    exact Finite.of_injective (@encode x y) encode_injective

/-- For any endpoints $x, y \in \mathbb{N}$, there are only finitely many binary sectionalization
trees of $[x, y)$. -/
theorem finite (x y : ℕ) : Finite (SectionalizationTree x y) :=
  finite_aux (y - x) x y rfl

/-- Recursive single-phase CBT construction cost $c_{i,x,y}$ along a binary sectionalization tree
$T$, combining leaf costs, local merge costs $m(x, z, y)$, and subsection-reuse flags via
`sectionComplexity`. -/
def phaseCost {x y : ℕ}
    (leafCost : ℕ → ℕ → ℕ)
    (mergeCost : ℕ → ℕ → ℕ → ℕ)
    (reuseSubsections : ℕ → ℕ → ℕ → Bool) :
    SectionalizationTree x y → ℕ
  | .leaf _ _ => leafCost x y
  | .node (z := z) _ _ left right =>
    sectionComplexity (reuseSubsections x z y) (mergeCost x z y)
      (left.phaseCost leafCost mergeCost reuseSubsections)
      (right.phaseCost leafCost mergeCost reuseSubsections)

@[simp]
theorem phaseCost_leaf {x y : ℕ} (hxy : x < y) (hlen : y - x ≤ 2)
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ)
    (reuseSubsections : ℕ → ℕ → ℕ → Bool) :
    (SectionalizationTree.leaf hxy hlen).phaseCost leafCost mergeCost reuseSubsections =
      leafCost x y := by rfl

@[simp]
theorem phaseCost_node {x z y : ℕ} (hxz : x < z) (hzy : z < y)
    (left : SectionalizationTree x z) (right : SectionalizationTree z y)
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ)
    (reuseSubsections : ℕ → ℕ → ℕ → Bool) :
    (SectionalizationTree.node hxz hzy left right).phaseCost
        leafCost mergeCost reuseSubsections =
      sectionComplexity (reuseSubsections x z y) (mergeCost x z y)
        (left.phaseCost leafCost mergeCost reuseSubsections)
        (right.phaseCost leafCost mergeCost reuseSubsections) := by rfl

/-- Enabling subsection reuse never increases the single-phase cost of a sectionalization tree. -/
theorem phaseCost_reuse_le_no_reuse {x y : ℕ}
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ)
    (reuseSubsections : ℕ → ℕ → ℕ → Bool) (T : SectionalizationTree x y) :
    T.phaseCost leafCost mergeCost reuseSubsections ≤
      T.phaseCost leafCost mergeCost (fun _ _ _ ↦ false) := by
  induction T with
  | leaf _ _ => exact le_rfl
  | node _ _ _ _ ihL ihR =>
    simp only [phaseCost_node, sectionComplexity_no_reuse]
    cases reuseSubsections _ _ _
    · simp only [sectionComplexity_no_reuse]
      omega
    · simp only [sectionComplexity_reuse]
      omega

/-- Joint kernel processing complexity across all phases $i \in \{0, \dots, l - 1\}$ using a shared
binary sectionalization tree $T$ of $[0, l)$. -/
def jointKernelComplexity {l : ℕ}
    (δ : Fin l → ℕ)
    (leafCost : Fin l → ℕ → ℕ → ℕ)
    (mergeCost : Fin l → ℕ → ℕ → ℕ → ℕ)
    (reuseSubsections : Fin l → ℕ → ℕ → ℕ → Bool)
    (T : SectionalizationTree 0 l) : ℕ :=
  totalKernelComplexity δ fun i ↦
    T.phaseCost (leafCost i) (mergeCost i) (reuseSubsections i)

/-- Unfolding lemma for `jointKernelComplexity`. -/
theorem jointKernelComplexity_def {l : ℕ}
    (δ : Fin l → ℕ)
    (leafCost : Fin l → ℕ → ℕ → ℕ)
    (mergeCost : Fin l → ℕ → ℕ → ℕ → ℕ)
    (reuseSubsections : Fin l → ℕ → ℕ → ℕ → Bool)
    (T : SectionalizationTree 0 l) :
    T.jointKernelComplexity δ leafCost mergeCost reuseSubsections =
      totalKernelComplexity δ fun i ↦
        T.phaseCost (leafCost i) (mergeCost i) (reuseSubsections i) := by rfl

/-- Expanding `jointKernelComplexity` as an explicit sum over all phases. -/
theorem jointKernelComplexity_eq_sum {l : ℕ}
    (δ : Fin l → ℕ)
    (leafCost : Fin l → ℕ → ℕ → ℕ)
    (mergeCost : Fin l → ℕ → ℕ → ℕ → ℕ)
    (reuseSubsections : Fin l → ℕ → ℕ → ℕ → Bool)
    (T : SectionalizationTree 0 l) :
    T.jointKernelComplexity δ leafCost mergeCost reuseSubsections =
      ∑ i : Fin l,
        (δ i + T.phaseCost (leafCost i) (mergeCost i) (reuseSubsections i)) := by
  rfl

end SectionalizationTree

/-- For any positive kernel size $l > 0$ and any per-phase cost model, there exists a binary
sectionalization tree $T^\ast$ of $[0, l)$ minimizing `jointKernelComplexity` over all binary
sectionalization trees of $[0, l)$. -/
theorem exists_optimal_sectionalization {l : ℕ} (hl : 0 < l)
    (δ : Fin l → ℕ)
    (leafCost : Fin l → ℕ → ℕ → ℕ)
    (mergeCost : Fin l → ℕ → ℕ → ℕ → ℕ)
    (reuseSubsections : Fin l → ℕ → ℕ → ℕ → Bool) :
    ∃ T_opt : SectionalizationTree 0 l,
      ∀ T : SectionalizationTree 0 l,
        T_opt.jointKernelComplexity δ leafCost mergeCost reuseSubsections ≤
          T.jointKernelComplexity δ leafCost mergeCost reuseSubsections := by
  have : Nonempty (SectionalizationTree 0 l) := SectionalizationTree.nonempty hl
  have : Finite (SectionalizationTree 0 l) := SectionalizationTree.finite 0 l
  exact Finite.exists_min fun T : SectionalizationTree 0 l ↦
    T.jointKernelComplexity δ leafCost mergeCost reuseSubsections

/-! ### Dynamic-programming characterization without subsection reuse -/

/-- Minimum single-phase complexity over all binary sectionalization trees of $[x, y)$ when
subsection reuse is absent. -/
noncomputable def optSectionCost
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ) (x y : ℕ) : ℕ :=
  sInf (Set.range fun T : SectionalizationTree x y ↦
    T.phaseCost leafCost mergeCost (fun _ _ _ ↦ false))

/-- Unfolding lemma for `optSectionCost`. -/
theorem optSectionCost_def
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ) (x y : ℕ) :
    optSectionCost leafCost mergeCost x y =
      sInf (Set.range fun T : SectionalizationTree x y ↦
        T.phaseCost leafCost mergeCost (fun _ _ _ ↦ false)) := by rfl

/-- `optSectionCost` lower-bounds the no-reuse phase cost of every sectionalization tree of
$[x, y)$. -/
theorem optSectionCost_le
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ)
    {x y : ℕ} (T : SectionalizationTree x y) :
    optSectionCost leafCost mergeCost x y ≤
      T.phaseCost leafCost mergeCost (fun _ _ _ ↦ false) :=
  Nat.sInf_le ⟨T, rfl⟩

/-- Every nonempty section $[x, y)$ ($x < y$) has a sectionalization tree achieving
`optSectionCost`. -/
theorem exists_eq_optSectionCost
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ)
    {x y : ℕ} (hxy : x < y) :
    ∃ T : SectionalizationTree x y,
      T.phaseCost leafCost mergeCost (fun _ _ _ ↦ false) =
        optSectionCost leafCost mergeCost x y := by
  obtain ⟨T₀⟩ := SectionalizationTree.nonempty hxy
  have hne :
      (Set.range fun T : SectionalizationTree x y ↦
        T.phaseCost leafCost mergeCost (fun _ _ _ ↦ false)).Nonempty :=
    ⟨_, T₀, rfl⟩
  exact Nat.sInf_mem hne

/-- `optSectionCost` is bounded above by splitting $[x, y)$ at any interior index $z$ and solving
both subsections optimally. -/
theorem optSectionCost_le_split
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ)
    {x z y : ℕ} (hxz : x < z) (hzy : z < y) :
    optSectionCost leafCost mergeCost x y ≤
      mergeCost x z y + optSectionCost leafCost mergeCost x z +
        optSectionCost leafCost mergeCost z y := by
  obtain ⟨TL, hTL⟩ := exists_eq_optSectionCost leafCost mergeCost hxz
  obtain ⟨TR, hTR⟩ := exists_eq_optSectionCost leafCost mergeCost hzy
  have h := optSectionCost_le leafCost mergeCost (SectionalizationTree.node hxz hzy TL TR)
  simpa [hTL, hTR] using h

/-- Base case of length $1$: for $[x, x + 1)$, the unique sectionalization is the leaf. -/
theorem optSectionCost_eq_leaf_of_len_one
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ) (x : ℕ) :
    optSectionCost leafCost mergeCost x (x + 1) = leafCost x (x + 1) := by
  apply le_antisymm
  · exact optSectionCost_le leafCost mergeCost
      (SectionalizationTree.leaf (Nat.lt_succ_self x) (by omega))
  · obtain ⟨T, hT⟩ := exists_eq_optSectionCost leafCost mergeCost (Nat.lt_succ_self x)
    rw [← hT]
    cases T with
    | leaf _ _ => exact le_rfl
    | node hxz hzy _ _ => omega

/-- Base case of length $2$: for $[x, x + 2)$, the minimum cost is the smaller of the direct leaf
and splitting at $x + 1$. -/
theorem optSectionCost_eq_min_of_len_two
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ) (x : ℕ) :
    optSectionCost leafCost mergeCost x (x + 2) =
      min (leafCost x (x + 2))
        (mergeCost x (x + 1) (x + 2) +
          optSectionCost leafCost mergeCost x (x + 1) +
          optSectionCost leafCost mergeCost (x + 1) (x + 2)) := by
  have hlt : x < x + 2 := by omega
  apply le_antisymm
  · refine le_min ?_ ?_
    · have hleaf := optSectionCost_le leafCost mergeCost
        (SectionalizationTree.leaf hlt (by omega))
      simpa using hleaf
    · exact optSectionCost_le_split leafCost mergeCost (Nat.lt_succ_self x)
        (Nat.lt_succ_self (x + 1))
  · obtain ⟨T, hT⟩ := exists_eq_optSectionCost leafCost mergeCost hlt
    rw [← hT]
    cases T with
    | leaf _ _ => exact min_le_left _ _
    | @node _ z _ hxz hzy left right =>
      have hz : z = x + 1 := by omega
      subst hz
      have hL := optSectionCost_le leafCost mergeCost left
      have hR := optSectionCost_le leafCost mergeCost right
      refine le_trans (min_le_right _ _) ?_
      simp only [SectionalizationTree.phaseCost_node, sectionComplexity_no_reuse]
      omega

/-- Bellman dynamic-programming recurrence for sections of length $y - x > 2$: without subsection
reuse, `optSectionCost` equals the minimum over all interior split points $z \in (x, y)$ of
$m(x, z, y) + \mathrm{opt}(x, z) + \mathrm{opt}(z, y)$. -/
theorem optSectionCost_eq_min_split
    (leafCost : ℕ → ℕ → ℕ) (mergeCost : ℕ → ℕ → ℕ → ℕ)
    {x y : ℕ} (hgt : 2 < y - x) :
    optSectionCost leafCost mergeCost x y =
      ((Finset.Ioo x y).image fun z ↦
        mergeCost x z y + optSectionCost leafCost mergeCost x z +
          optSectionCost leafCost mergeCost z y).min'
        (Finset.Nonempty.image ⟨x + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩ _) := by
  have hlt : x < y := by omega
  apply le_antisymm
  · rw [Finset.le_min'_iff]
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
    exact optSectionCost_le_split leafCost mergeCost
      (Finset.mem_Ioo.mp hz).1 (Finset.mem_Ioo.mp hz).2
  · obtain ⟨T, hT⟩ := exists_eq_optSectionCost leafCost mergeCost hlt
    rw [← hT]
    cases T with
    | leaf _ hlen => omega
    | @node _ z _ hxz hzy left right =>
      have hmin :
          ((Finset.Ioo x y).image fun w ↦
            mergeCost x w y + optSectionCost leafCost mergeCost x w +
              optSectionCost leafCost mergeCost w y).min' _ ≤
            mergeCost x z y + optSectionCost leafCost mergeCost x z +
              optSectionCost leafCost mergeCost z y :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨hxz, hzy⟩))
      have hL := optSectionCost_le leafCost mergeCost left
      have hR := optSectionCost_le leafCost mergeCost right
      simp only [SectionalizationTree.phaseCost_node, sectionComplexity_no_reuse]
      omega

private theorem sum_phaseCost_no_reuse {l x y : ℕ}
    (leafCost : Fin l → ℕ → ℕ → ℕ)
    (mergeCost : Fin l → ℕ → ℕ → ℕ → ℕ)
    (T : SectionalizationTree x y) :
    (∑ i : Fin l, T.phaseCost (leafCost i) (mergeCost i) (fun _ _ _ ↦ false)) =
      T.phaseCost
        (fun a b ↦ ∑ i : Fin l, leafCost i a b)
        (fun a c b ↦ ∑ i : Fin l, mergeCost i a c b)
        (fun _ _ _ ↦ false) := by
  induction T with
  | leaf _ _ => simp
  | node _ _ _ _ ihL ihR =>
    simp only [SectionalizationTree.phaseCost_node, sectionComplexity_no_reuse,
      Finset.sum_add_distrib, ihL, ihR]

/-- Without subsection reuse, the joint multi-phase kernel complexity splits into the constant
sum of final LLR costs plus a single-phase sectionalization cost with phase-summed leaf and merge
costs. -/
theorem jointKernelComplexity_no_reuse_eq_sum_add_phaseCost {l : ℕ}
    (δ : Fin l → ℕ)
    (leafCost : Fin l → ℕ → ℕ → ℕ)
    (mergeCost : Fin l → ℕ → ℕ → ℕ → ℕ)
    (T : SectionalizationTree 0 l) :
    T.jointKernelComplexity δ leafCost mergeCost (fun _ _ _ _ ↦ false) =
      (∑ i : Fin l, δ i) +
        T.phaseCost
          (fun a b ↦ ∑ i : Fin l, leafCost i a b)
          (fun a c b ↦ ∑ i : Fin l, mergeCost i a c b)
          (fun _ _ _ ↦ false) := by
  rw [SectionalizationTree.jointKernelComplexity_def, totalKernelComplexity_eq_sum_add_sum,
    sum_phaseCost_no_reuse]

end Papers.arxiv_2101_08081

end
