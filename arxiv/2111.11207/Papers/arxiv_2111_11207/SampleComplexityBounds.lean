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

public import PaperLib.Probability.EmpiricalProcess.PiecewisePseudoDim
public import Papers.arxiv_2111_11207.TreeSearch

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2111_11207.ChainingBounds
import Papers.arxiv_2111_11207.FullTreePartition

/-!
# Pseudo-Dimension and Sample Complexity Guarantees for Tree Search

Formalization of Section 2.2, Section 3 Theorems 3.4 and 3.5, and Appendix B Theorem B.2 of
Balcan, Prasad, Sandholm, and Vitercik,
*Improved Sample Complexity Bounds for Branch-and-Cut* (`arXiv:2111.11207v2`), under standard
Lean axioms.

## Main declarations

- `treeSizeCost`, `treeCostParam`, `treeCostClass`, `multiTreeCostParam`, `multiTreeCostClass`,
  `treeCostClass_eq_multiTreeCostClass`: tree-constant cost functions (including search-tree node
  count) and the parameterized cost classes $\{\mathrm{cost}_{\mu, \lambda} : \mu, \lambda \in
  [0, 1]\}$ and $\{\mathrm{cost}_{\vec{\mu}, \lambda} : (\vec{\mu}, \lambda) \in [0, 1]^{d + 1}\}$.
- `IsUniformSampleComplexity`, `sampleComplexity`, `uniformSampleBound`,
  `measureReal_empiricalSupDiscrepancy_rate_le`,
  `measureReal_empiricalSupDiscrepancy_le_rate_ge`,
  `measureReal_empiricalSupDiscrepancy_chaining_rate_le`,
  `measureReal_empiricalSupDiscrepancy_le_chaining_rate_ge`,
  `isUniformSampleComplexity_uniformSampleBound`, `sampleComplexity_le_uniformSampleBound`:
  distribution-free uniform sample complexity $N_{\mathcal{F}}(\varepsilon, \delta) =
  O((H^2 / \varepsilon^2)(\mathrm{Pdim}(\mathcal{F}) + \log(1/\delta)))$ and finite-sample
  generalization error $\varepsilon_{\mathcal{F}}(N, \delta) =
  O(H \sqrt{(\mathrm{Pdim}(\mathcal{F}) + \log(1/\delta)) / N})$ via Haussler/Pollard $L^2$
  covering and Dudley chaining.
- `runMultiTreeSearch_zero`, `runMultiTreeSearch_indep_of_le_one`,
  `hasPseudoDimLe_multiTreeCostClass_zero_of_depth_zero`,
  `hasPseudoDimLe_multiTreeCostClass_zero_of_le_one`: parameter-invariance edge cases ($\Delta = 0$
  and $k \le 1 \wedge b \le 1$) where the search tree is constant and the pseudo-dimension is $0$.
- `isBoxPiecewiseConstant_treeCostClass`, `hasPseudoDimLe_treeCostClass_box`,
  `hasPseudoDimLe_treeCostClass`, `pseudoDim_treeCostClass_le` (**Theorem 3.4**):
  $\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) =
  O(\Delta^2 \log k + \Delta \log b)$ with explicit constant $144$.
- `two_pow_le_of_pseudoShatters_multiTreeCostClass`, `isBoxPiecewiseConstant_multiTreeCostClass`,
  `hasPseudoDimLe_multiTreeCostClass_box`, `hasPseudoDimLe_multiTreeCostClass`,
  `pseudoDim_multiTreeCostClass_le_linear_d` (**Theorem B.2**), and
  `pseudoDim_multiTreeCostClass_le_const_d` (**Theorem 3.5**): multi-action pseudo-dimension
  bounds $O(d \Delta^2 \log k + d \Delta \log b)$ and $O(\Delta^2 \log k + \Delta \log b)$ for
  $d \le d_0$.
- `isUniformSampleComplexity_treeCostClass`, `isUniformSampleComplexity_multiTreeCostClass`,
  `isUniformSampleComplexity_treeCostClass_of_countable`,
  `isUniformSampleComplexity_multiTreeCostClass_of_countable`,
  `isUniformSampleComplexity_treeSizeCost`, `isUniformSampleComplexity_multiTreeSizeCost`:
  end-to-end sample complexity guarantees, including assumption-free discrete-domain bounds for
  `treeSizeCost`.
- `exists_nontrivial_sampleComplexity_witness`: concrete non-degenerate witness on `treeSizeCost`
  at $\Delta = 2, k = 2, b = 2$ achieving $1 \le \mathrm{Pdim}(\mathcal{F}) < \infty$ alongside
  finite uniform sample complexity.

## Source correspondence

- `arxiv.tex`, Section 2.2 (lines 114–121):
  `treeSizeCost`, `treeCostParam`, `treeCostClass`, `multiTreeCostParam`, `multiTreeCostClass`,
  `IsUniformSampleComplexity`, `sampleComplexity`.
- `arxiv.tex`, Section 3, Theorem 3.4 (lines 166–175):
  `uniformSampleBound`, `isUniformSampleComplexity_uniformSampleBound`,
  `isBoxPiecewiseConstant_treeCostClass`, `hasPseudoDimLe_treeCostClass`,
  `pseudoDim_treeCostClass_le`.
- `arxiv.tex`, Section 3.1, Theorem 3.5 (lines 179–186) and Appendix B, Theorem B.2
  (lines 420–426): `two_pow_le_of_pseudoShatters_multiTreeCostClass`,
  `isBoxPiecewiseConstant_multiTreeCostClass`, `hasPseudoDimLe_multiTreeCostClass`,
  `pseudoDim_multiTreeCostClass_le_linear_d`, `pseudoDim_multiTreeCostClass_le_const_d`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2111_11207

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Tree-Constant Cost Classes and Distribution-Free Sample Complexity (Section 2.2) -/

section CostClassesAndSampleComplexity

/-- Tree-size cost function assigning to any partial search tree `T` its node count `|T.nodes|`. -/
noncomputable def treeSizeCost {Q : Type*} (T : PartialTree Q) : ℝ :=
  (T.nodes.card : ℝ)

lemma treeSizeCost_def {Q : Type*} (T : PartialTree Q) :
    treeSizeCost T = (T.nodes.card : ℝ) := by rfl

@[simp, grind =] theorem treeSizeCost_apply {Q : Type*} (T : PartialTree Q) :
    treeSizeCost T = (T.nodes.card : ℝ) := by rfl

theorem treeSizeCost_nonneg {Q : Type*} (T : PartialTree Q) : 0 ≤ treeSizeCost T :=
  Nat.cast_nonneg T.nodes.card

theorem one_le_treeSizeCost {Q : Type*} (T : PartialTree Q) : 1 ≤ treeSizeCost T := by
  rw [treeSizeCost_apply]
  exact_mod_cast Finset.one_le_card.mpr ⟨TreePath.rootOnly T.root, T.root_mem⟩

/-- Parameterized single-action tree-constant cost $\mathrm{cost}_{\mu, \lambda}(Q)$ of the tree
built by Algorithm 1 (`runTreeSearch`) on input `root` with node parameter `lam` and action
parameter `mu`. -/
noncomputable def treeCostParam {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (lam mu : ℝ) (Δ : ℕ) (root : Q) : ℝ :=
  cost (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ)

lemma treeCostParam_def {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (lam mu : ℝ) (Δ : ℕ) (root : Q) :
    treeCostParam engine cost n₁ n₂ a₁ a₂ lam mu Δ root =
      cost (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) := by rfl

@[simp, grind =] theorem treeCostParam_apply {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (lam mu : ℝ) (Δ : ℕ) (root : Q) :
    treeCostParam engine cost n₁ n₂ a₁ a₂ lam mu Δ root =
      cost (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) := by rfl

/-- Single-action parameterized tree-constant function class
$\mathcal{F} = \{\mathrm{cost}_{\mu, \lambda} : (\mu, \lambda) \in [0, 1]^2\}$, where coordinate
`0` is `mu` and coordinate `1` is `lam`. -/
noncomputable def treeCostClass {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) (Δ : ℕ) : Set (Q → ℝ) :=
  (fun p : Fin 2 → ℝ ↦ treeCostParam engine cost n₁ n₂ a₁ a₂ (p 1) (p 0) Δ) ''
    Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)

lemma treeCostClass_def {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) (Δ : ℕ) :
    treeCostClass engine cost n₁ n₂ a₁ a₂ Δ =
      (fun p : Fin 2 → ℝ ↦ treeCostParam engine cost n₁ n₂ a₁ a₂ (p 1) (p 0) Δ) ''
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by rfl

theorem mem_treeCostClass_iff {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {engine : TreeSearchEngine Q A} {cost : PartialTree Q → ℝ}
    {n₁ n₂ : PartialTree Q → TreePath Q → ℝ}
    {a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ} {Δ : ℕ} {f : Q → ℝ} :
    f ∈ treeCostClass engine cost n₁ n₂ a₁ a₂ Δ ↔
      ∃ mu ∈ Set.Icc (0 : ℝ) 1, ∃ lam ∈ Set.Icc (0 : ℝ) 1,
        f = fun root ↦ cost (runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) := by
  rw [treeCostClass_def, Set.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p 0, hp 0 trivial, p 1, hp 1 trivial, by ext root; simp⟩
  · rintro ⟨mu, hmu, lam, hlam, rfl⟩
    refine ⟨fun r ↦ if r = 0 then mu else lam, fun r _ ↦ ?_, by ext root; simp⟩
    fin_cases r <;> [exact hmu; exact hlam]

theorem treeCostParam_mem_treeCostClass {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) (Δ : ℕ)
    {lam mu : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hmu : mu ∈ Set.Icc (0 : ℝ) 1) :
    treeCostParam engine cost n₁ n₂ a₁ a₂ lam mu Δ ∈
      treeCostClass engine cost n₁ n₂ a₁ a₂ Δ :=
  mem_treeCostClass_iff.mpr ⟨mu, hmu, lam, hlam, by ext root; simp⟩

/-- Parameterized multi-action tree-constant cost $\mathrm{cost}_{\vec{\mu}, \lambda}(Q)$ of the
tree built by Algorithm 2 (`runMultiTreeSearch`) on input `root`. -/
noncomputable def multiTreeCostParam {Q A : Type*} [LinearOrder Q] [LinearOrder A] {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (lam : ℝ) (mu : Fin d → ℝ) (Δ : ℕ) (root : Q) : ℝ :=
  cost (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ)

lemma multiTreeCostParam_def {Q A : Type*} [LinearOrder Q] [LinearOrder A] {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (lam : ℝ) (mu : Fin d → ℝ) (Δ : ℕ) (root : Q) :
    multiTreeCostParam engine cost n₁ n₂ a₁ a₂ lam mu Δ root =
      cost (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) := by rfl

@[simp, grind =] theorem multiTreeCostParam_apply {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (lam : ℝ) (mu : Fin d → ℝ) (Δ : ℕ) (root : Q) :
    multiTreeCostParam engine cost n₁ n₂ a₁ a₂ lam mu Δ root =
      cost (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) := by rfl

/-- Multi-action parameterized tree-constant function class
$\mathcal{F} = \{\mathrm{cost}_{\vec{\mu}, \lambda} : (\vec{\mu}, \lambda) \in [0, 1]^{d + 1}\}$,
where `θ i.castSucc = mu i` for `i : Fin d` and `θ (Fin.last d) = lam`. -/
noncomputable def multiTreeCostClass {Q A : Type*} [LinearOrder Q] [LinearOrder A] {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ) (Δ : ℕ) : Set (Q → ℝ) :=
  (fun θ : Fin (d + 1) → ℝ ↦
    multiTreeCostParam engine cost n₁ n₂ a₁ a₂ (θ (Fin.last d)) (fun i ↦ θ i.castSucc) Δ) ''
    Set.pi Set.univ (fun _ : Fin (d + 1) ↦ Set.Icc (0 : ℝ) 1)

lemma multiTreeCostClass_def {Q A : Type*} [LinearOrder Q] [LinearOrder A] {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ) (Δ : ℕ) :
    multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ =
      (fun θ : Fin (d + 1) → ℝ ↦
        multiTreeCostParam engine cost n₁ n₂ a₁ a₂ (θ (Fin.last d)) (fun i ↦ θ i.castSucc) Δ) ''
        Set.pi Set.univ (fun _ : Fin (d + 1) ↦ Set.Icc (0 : ℝ) 1) := by rfl

theorem mem_multiTreeCostClass_iff {Q A : Type*} [LinearOrder Q] [LinearOrder A] {d : ℕ}
    {engine : MultiActionSearchEngine Q A d} {cost : PartialTree Q → ℝ}
    {n₁ n₂ : PartialTree Q → TreePath Q → ℝ}
    {a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ} {Δ : ℕ} {f : Q → ℝ} :
    f ∈ multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ ↔
      ∃ (mu : Fin d → ℝ) (lam : ℝ),
        (∀ i, mu i ∈ Set.Icc (0 : ℝ) 1) ∧ lam ∈ Set.Icc (0 : ℝ) 1 ∧
        f = fun root ↦ cost (runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root Δ) := by
  rw [multiTreeCostClass_def, Set.mem_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨fun i ↦ θ i.castSucc, θ (Fin.last d), fun i ↦ hθ i.castSucc trivial,
      hθ (Fin.last d) trivial, by ext root; simp⟩
  · rintro ⟨mu, lam, hmu, hlam, rfl⟩
    refine ⟨Fin.lastCases lam mu, fun r _ ↦ ?_, by ext root; simp⟩
    induction r using Fin.lastCases with
    | last => simpa using hlam
    | cast i => simpa using hmu i

/-- Single-action `treeCostClass` coincides with `d = 1` `multiTreeCostClass` via
`toMultiAction`. -/
theorem treeCostClass_eq_multiTreeCostClass {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) (Δ : ℕ) :
    treeCostClass engine cost n₁ n₂ a₁ a₂ Δ =
      multiTreeCostClass (toMultiAction engine) cost n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) Δ := by
  ext f
  rw [mem_treeCostClass_iff, mem_multiTreeCostClass_iff]
  constructor
  · rintro ⟨mu, hmu, lam, hlam, rfl⟩
    exact ⟨fun _ ↦ mu, lam, fun _ ↦ hmu, hlam,
      funext fun root ↦ congr_arg cost (runTreeSearch_eq_runMultiTreeSearch _ _ _ _ _ _ _ _ _)⟩
  · rintro ⟨mu, lam, hmu, hlam, rfl⟩
    have hmu_eq : mu = fun _ : Fin 1 ↦ mu 0 := funext fun i ↦ by fin_cases i; rfl
    refine ⟨mu 0, hmu 0, lam, hlam, funext fun root ↦ congr_arg cost ?_⟩
    rw [hmu_eq, ← runTreeSearch_eq_runMultiTreeSearch]

/-- Distribution-free uniform sample complexity predicate (`arxiv.tex` Section 2.2, line 118):
`N₀` samples suffice for `(ε, δ)`-uniform convergence of empirical means over `ℱ` across every
probability distribution `P` on `Q`. -/
def IsUniformSampleComplexity {Q : Type*} [MeasurableSpace Q] (ℱ : Set (Q → ℝ))
    (ε δ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ (P : Measure Q) [IsProbabilityMeasure P] (N : ℕ), N₀ ≤ N →
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
      { x : Fin N → Q | empiricalSupDiscrepancy P ℱ x ≤ ε }

lemma isUniformSampleComplexity_def {Q : Type*} [MeasurableSpace Q] (ℱ : Set (Q → ℝ))
    (ε δ : ℝ) (N₀ : ℕ) :
    IsUniformSampleComplexity ℱ ε δ N₀ =
      (∀ (P : Measure Q) [IsProbabilityMeasure P] (N : ℕ), N₀ ≤ N →
        1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
          { x : Fin N → Q | empiricalSupDiscrepancy P ℱ x ≤ ε }) := by rfl

theorem isUniformSampleComplexity_iff {Q : Type*} [MeasurableSpace Q] {ℱ : Set (Q → ℝ)}
    {ε δ : ℝ} {N₀ : ℕ} :
    IsUniformSampleComplexity ℱ ε δ N₀ ↔
      ∀ (P : Measure Q) [IsProbabilityMeasure P] (N : ℕ), N₀ ≤ N →
        1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real
          { x : Fin N → Q | empiricalSupDiscrepancy P ℱ x ≤ ε } := by rfl

theorem IsUniformSampleComplexity.mono_samples {Q : Type*} [MeasurableSpace Q] {ℱ : Set (Q → ℝ)}
    {ε δ : ℝ} {N₀ N₁ : ℕ} (h : IsUniformSampleComplexity ℱ ε δ N₀) (hle : N₀ ≤ N₁) :
    IsUniformSampleComplexity ℱ ε δ N₁ :=
  fun P _ N hN ↦ h P N (hle.trans hN)

/-- Minimum uniform sample complexity $N_{\mathcal{F}}(\varepsilon, \delta) \in \mathbb{N}$
(`arxiv.tex` line 118): the least `N₀` satisfying `IsUniformSampleComplexity ℱ ε δ N₀`. -/
noncomputable def sampleComplexity {Q : Type*} [MeasurableSpace Q] (ℱ : Set (Q → ℝ))
    (ε δ : ℝ) : ℕ :=
  sInf { N₀ : ℕ | IsUniformSampleComplexity ℱ ε δ N₀ }

lemma sampleComplexity_def {Q : Type*} [MeasurableSpace Q] (ℱ : Set (Q → ℝ)) (ε δ : ℝ) :
    sampleComplexity ℱ ε δ = sInf { N₀ : ℕ | IsUniformSampleComplexity ℱ ε δ N₀ } := by rfl

theorem sampleComplexity_le_of_isUniformSampleComplexity {Q : Type*} [MeasurableSpace Q]
    {ℱ : Set (Q → ℝ)} {ε δ : ℝ} {N₀ : ℕ} (h : IsUniformSampleComplexity ℱ ε δ N₀) :
    sampleComplexity ℱ ε δ ≤ N₀ := by
  rw [sampleComplexity_def]; exact Nat.sInf_le h

theorem isUniformSampleComplexity_sampleComplexity {Q : Type*} [MeasurableSpace Q]
    {ℱ : Set (Q → ℝ)} {ε δ : ℝ} (hex : ∃ N₀, IsUniformSampleComplexity ℱ ε δ N₀) :
    IsUniformSampleComplexity ℱ ε δ (sampleComplexity ℱ ε δ) := by
  rw [sampleComplexity_def]
  obtain ⟨N₀, hN₀⟩ := hex
  exact Nat.sInf_mem (s := { N | IsUniformSampleComplexity ℱ ε δ N }) ⟨N₀, hN₀⟩

/-- Tail probability bound for uniform generalization error $\varepsilon_{\mathcal{F}}(N, \delta)$
(`arxiv.tex` lines 118 & 166) from Pollard pseudo-dimension. -/
theorem measureReal_empiricalSupDiscrepancy_rate_le {Q : Type*} [MeasurableSpace Q]
    (P : Measure Q) [IsProbabilityMeasure P] {ℱ : Set (Q → ℝ)} {d_p N : ℕ}
    (hpdim : HasPseudoDimLe ℱ d_p) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ q : Q, |f q| ≤ H) (hd : 1 ≤ d_p) (hdN : d_p ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ P).real { x : Fin N → Q |
      12 * H * √(((d_p : ℝ) * Real.log (2 * Real.exp 1 * (N : ℝ) / (d_p : ℝ)) +
        Real.log (1 / δ)) / (N : ℝ)) ≤ empiricalSupDiscrepancy P ℱ x } ≤ δ :=
  hpdim.measureReal_empiricalSupDiscrepancy_rate_le P hsep hmeas hH hbdd hd hdN hδ0 hδ1

private lemma one_sub_le_measureReal_of_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) {r δ : ℝ}
    (h : μ.real {ω | r ≤ g ω} ≤ δ) :
    1 - δ ≤ μ.real {ω | g ω ≤ r} := by
  have hcompl : μ.real ({ω | r ≤ g ω}ᶜ) = 1 - μ.real {ω | r ≤ g ω} := by
    rw [measureReal_compl (measurableSet_le measurable_const hg), probReal_univ]
  have hsub : ({ω | r ≤ g ω}ᶜ : Set Ω) ⊆ {ω | g ω ≤ r} := fun ω hω ↦ by
    change g ω ≤ r
    exact le_of_lt (not_le.mp hω)
  linarith [measureReal_mono (μ := μ) hsub]

/-- High-probability finite-sample generalization bound $\varepsilon_{\mathcal{F}}(N, \delta)$
(`arxiv.tex` lines 118 & 166): for any measurable pointwise-separable class `ℱ` bounded by
`|f q| ≤ H` with `HasPseudoDimLe ℱ d_p` (`1 ≤ d_p`, `d_p ≤ N`), with probability at least `1 - δ`,
`empiricalSupDiscrepancy P ℱ x ≤ 12 * H * √((d_p * log (2 * e * N / d_p) + log (1 / δ)) / N)`. -/
theorem measureReal_empiricalSupDiscrepancy_le_rate_ge {Q : Type*} [MeasurableSpace Q]
    (P : Measure Q) [IsProbabilityMeasure P] {ℱ : Set (Q → ℝ)} {d_p N : ℕ}
    (hpdim : HasPseudoDimLe ℱ d_p) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {H δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ ℱ, ∀ q : Q, |f q| ≤ H) (hd : 1 ≤ d_p) (hdN : d_p ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ P).real { x : Fin N → Q |
      empiricalSupDiscrepancy P ℱ x ≤
        12 * H * √(((d_p : ℝ) * Real.log (2 * Real.exp 1 * (N : ℝ) / (d_p : ℝ)) +
          Real.log (1 / δ)) / (N : ℝ)) } :=
  one_sub_le_measureReal_of_ge_le
    (measurable_empiricalSupDiscrepancy_of_pointwiseDense P hsep hmeas hbdd)
    (measureReal_empiricalSupDiscrepancy_rate_le P hpdim hsep hmeas hH hbdd hd hdN hδ0 hδ1)

/-- Closed-form polynomial sample-size bound
$\max\bigl(1, \lceil 103684 (H / \varepsilon)^2 (\max(d_p, 1) + \log(1 / \delta)) \rceil\bigr)
= O((H^2 / \varepsilon^2)(\mathrm{Pdim}(\mathcal{F}) + \log(1 / \delta)))$
achieving $(\varepsilon, \delta)$-uniform sample complexity for any class of pseudo-dimension at
most $d_p$ with range $[-H, H]$ (`arxiv.tex` lines 118 & 166). -/
noncomputable def uniformSampleBound (H ε δ : ℝ) (d_p : ℕ) : ℕ :=
  max 1 (Nat.ceil (103684 * (H / ε) ^ 2 * (((max d_p 1 : ℕ) : ℝ) + Real.log (1 / δ))))

lemma uniformSampleBound_def (H ε δ : ℝ) (d_p : ℕ) :
    uniformSampleBound H ε δ d_p =
      max 1 (Nat.ceil (103684 * (H / ε) ^ 2 *
        (((max d_p 1 : ℕ) : ℝ) + Real.log (1 / δ)))) := by rfl

/-- **Uniform sample complexity bound from pseudo-dimension** (`arxiv.tex` lines 118 & 166):
for any measurable pointwise-separable class `ℱ` bounded by `|f q| ≤ H` (`0 < H`) with
`HasPseudoDimLe ℱ d_p`, `uniformSampleBound H ε δ d_p` satisfies
`IsUniformSampleComplexity ℱ ε δ (uniformSampleBound H ε δ d_p)`. -/
theorem isUniformSampleComplexity_uniformSampleBound {Q : Type*} [MeasurableSpace Q]
    {ℱ : Set (Q → ℝ)} {d_p : ℕ} (hpdim : HasPseudoDimLe ℱ d_p)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {H ε δ : ℝ} (hH : 0 < H) (hbdd : ∀ f ∈ ℱ, ∀ q : Q, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity ℱ ε δ (uniformSampleBound H ε δ d_p) := by
  intro P _ N hN
  let d' : ℕ := max d_p 1
  have hd'1 : 1 ≤ d' := le_max_right d_p 1
  have hpdim' : HasPseudoDimLe ℱ d' := hpdim.mono_dim (le_max_left d_p 1)
  have h1N : 1 ≤ N := (le_max_left 1 _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr h1N
  have hN_ceil : 103684 * (H / ε) ^ 2 * ((d' : ℝ) + Real.log (1 / δ)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hbr_nn : 0 ≤ (d' : ℝ) + Real.log (1 / δ) := by positivity
  have hnum_le : (322 * H) ^ 2 * ((d' : ℝ) + Real.log (1 / δ)) ≤ ε ^ 2 * (N : ℝ) := by
    have h1 : (322 * H) ^ 2 * ((d' : ℝ) + Real.log (1 / δ)) =
        ε ^ 2 * (103684 * (H / ε) ^ 2 * ((d' : ℝ) + Real.log (1 / δ))) := by
      field_simp [hε.ne']
      norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_left hN_ceil (sq_nonneg ε)
  have hrate_le : 322 * H * √(((d' : ℝ) + Real.log (1 / δ)) / (N : ℝ)) ≤ ε := by
    refine (sq_le_sq₀ (by positivity) hε.le).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg hbr_nn hN_pos.le), ← mul_div_assoc,
      div_le_iff₀ hN_pos]
    exact hnum_le
  have hge := measureReal_empiricalSupDiscrepancy_le_chaining_rate_ge P hpdim' hsep hmeas hH hbdd
    hd'1 h1N hδ0 hδ1
  exact hge.trans (measureReal_mono fun x hx ↦ hx.trans hrate_le)

/-- Upper bound on the minimum sample complexity $N_{\mathcal{F}}(\varepsilon, \delta)$ via
`uniformSampleBound`. -/
theorem sampleComplexity_le_uniformSampleBound {Q : Type*} [MeasurableSpace Q]
    {ℱ : Set (Q → ℝ)} {d_p : ℕ} (hpdim : HasPseudoDimLe ℱ d_p)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {H ε δ : ℝ} (hH : 0 < H) (hbdd : ∀ f ∈ ℱ, ∀ q : Q, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    sampleComplexity ℱ ε δ ≤ uniformSampleBound H ε δ d_p :=
  sampleComplexity_le_of_isUniformSampleComplexity
    (isUniformSampleComplexity_uniformSampleBound hpdim hsep hmeas hH hbdd hε hδ0 hδ1)

end CostClassesAndSampleComplexity

/-! ### 2. Parameter-Invariance Edge Cases (`Δ = 0` and `k ≤ 1 ∧ b ≤ 1`) -/

section EdgeCases

/-- At depth limit `Δ = 0`, `runMultiTreeSearch` immediately fathoms the root at step 1, returning
`(PartialTree.singleton root).fathomNode (TreePath.rootOnly root)` independently of all scores and
parameters. -/
@[simp] theorem runMultiTreeSearch_zero {Q A : Type*} [LinearOrder Q] [LinearOrder A] {d : ℕ}
    (engine : MultiActionSearchEngine Q A d)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (lam : ℝ) (mu : Fin d → ℝ) (root : Q) :
    runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam mu root 0 =
      (PartialTree.singleton root).fathomNode (TreePath.rootOnly root) := by
  let T₀ := PartialTree.singleton root
  have hU : T₀.unfathomedLeaves.Nonempty := ⟨TreePath.rootOnly root, by simp [T₀]⟩
  have hu_eq : selectLinearMax (n₁ T₀) (n₂ T₀) T₀.unfathomedLeaves hU lam =
      TreePath.rootOnly root :=
    Finset.mem_singleton.mp
      (PartialTree.unfathomedLeaves_singleton root ▸ selectLinearMax_mem _ _ _ hU lam)
  have hstep1 : multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu 0 T₀ =
      T₀.fathomNode (TreePath.rootOnly root) := by
    rw [multiTreeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU)]
    dsimp only; rw [hu_eq]
    simp
  have hemp : ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu 0)^[1] T₀).unfathomedLeaves = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [Function.iterate_one, hstep1, PartialTree.mem_unfathomedLeaves_fathomNode_iff] at hv
    simp [T₀] at hv
  rw [runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
    engine n₁ n₂ a₁ a₂ lam mu root 0 1 hemp, Function.iterate_one, hstep1]

@[simp] theorem runTreeSearch_zero {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (lam mu : ℝ) (root : Q) :
    runTreeSearch engine n₁ n₂ a₁ a₂ lam mu root 0 =
      (PartialTree.singleton root).fathomNode (TreePath.rootOnly root) := by
  rw [runTreeSearch_eq_runMultiTreeSearch engine, runMultiTreeSearch_zero]

private lemma card_unfathomedLeaves_iterate_le_one {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (lam : ℝ) (mu : Fin d → ℝ) (root : Q) (Δ : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ 1) (m : ℕ) :
    ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m]
      (PartialTree.singleton root)).unfathomedLeaves.card ≤ 1 := by
  let _ := Classical.decEq (TreePath Q)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set T := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam mu Δ)^[m] (PartialTree.singleton root)
    rcases multiTreeSearchStep_cases engine n₁ n₂ a₁ a₂ lam mu Δ T with
      ⟨_, h⟩ | ⟨u, _, h⟩ | ⟨u, hu, hA, _, _, _, hcs_ne, h⟩
    · rw [h]; exact ih
    · rw [h]
      exact (Finset.card_le_card fun v hv ↦
        (PartialTree.mem_unfathomedLeaves_fathomNode_iff.mp hv).1).trans ih
    · rw [h]
      set a : Fin d → A := fun i ↦
        selectLinearMax (a₁ i T u) (a₂ i T u) (engine.actions i T u) (hA i) (mu i)
      set cs := engine.children T u a
      have hsub : (T.expandNode u cs).unfathomedLeaves ⊆ (cs.map u.snoc).toFinset := by
        intro v hv
        rw [PartialTree.mem_unfathomedLeaves_iff, PartialTree.mem_leaves_iff,
          PartialTree.isLeaf_iff_forall_not_snoc_mem, PartialTree.fathomed_expandNode] at hv
        rcases PartialTree.mem_nodes_expandNode_iff.mp hv.1.1 with hvT | ⟨_, c, hc, rfl⟩
        · have hv_leaf : v ∈ T.leaves := PartialTree.mem_leaves_iff.mpr
            (PartialTree.isLeaf_iff_forall_not_snoc_mem.mpr
              ⟨hvT, fun q hmem ↦ hv.1.2 q (T.nodes_subset_expandNode u cs hmem)⟩)
          have hvu : v = u := Finset.card_le_one.mp ih v
            (PartialTree.mem_unfathomedLeaves_iff.mpr ⟨hv_leaf, hv.2⟩) u hu
          subst hvu
          obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil cs hcs_ne
          exact False.elim (hv.1.2 c₀ (PartialTree.mem_nodes_expandNode_iff.mpr
            (Or.inr ⟨T.unfathomedLeaves_subset_nodes hu, c₀, hc₀, rfl⟩)))
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact (Finset.card_le_card hsub).trans
        ((List.toFinset_card_le _).trans ((List.length_map _).le.trans (hk T u a hu)))

/-- When every node expansion produces at most `1` child (`k ≤ 1`) and every action set has at most
`1` candidate (`b ≤ 1`), `runMultiTreeSearch` is completely independent of `(lam, mu)` because
every `selectLinearMax` acts on a singleton. -/
theorem runMultiTreeSearch_indep_of_le_one {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (engine : MultiActionSearchEngine Q A d)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (lam₁ lam₂ : ℝ) (mu₁ mu₂ : Fin d → ℝ) (root : Q) (Δ : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ 1)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ 1) :
    runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₁ mu₁ root Δ =
      runMultiTreeSearch engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ := by
  have hiter : ∀ m : ℕ,
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam₁ mu₁ Δ)^[m] (PartialTree.singleton root) =
      (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam₂ mu₂ Δ)^[m] (PartialTree.singleton root) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      set Tm := (multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam₂ mu₂ Δ)^[m]
        (PartialTree.singleton root)
      have hcard_u : Tm.unfathomedLeaves.card ≤ 1 :=
        card_unfathomedLeaves_iterate_le_one engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ hk m
      rw [multiTreeSearchStep_def, multiTreeSearchStep_def]
      by_cases hU : Tm.unfathomedLeaves.Nonempty
      · rw [dite_eq_left_of_eq_true (h := eq_true hU),
          dite_eq_left_of_eq_true (h := eq_true hU)]
        have hu_eq : selectLinearMax (n₁ Tm) (n₂ Tm) Tm.unfathomedLeaves hU lam₁ =
            selectLinearMax (n₁ Tm) (n₂ Tm) Tm.unfathomedLeaves hU lam₂ :=
          Finset.card_le_one.mp hcard_u _ (selectLinearMax_mem _ _ _ hU lam₁) _
            (selectLinearMax_mem _ _ _ hU lam₂)
        dsimp only; rw [hu_eq]
        set u := selectLinearMax (n₁ Tm) (n₂ Tm) Tm.unfathomedLeaves hU lam₂
        have hu_mem : u ∈ Tm.unfathomedLeaves := selectLinearMax_mem _ _ _ hU lam₂
        by_cases h1 : (u.depth = Δ || engine.fathom Tm u none) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true h1),
            ite_eq_left_of_eq_true (h := eq_true h1)]
        · rw [ite_eq_right_of_eq_false (h := eq_false h1),
            ite_eq_right_of_eq_false (h := eq_false h1)]
          by_cases hA : ∀ i : Fin d, (engine.actions i Tm u).Nonempty
          · rw [dite_eq_left_of_eq_true (h := eq_true hA),
              dite_eq_left_of_eq_true (h := eq_true hA)]
            have ha_eq : (fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
                (engine.actions i Tm u) (hA i) (mu₁ i)) =
                (fun i ↦ selectLinearMax (a₁ i Tm u) (a₂ i Tm u)
                (engine.actions i Tm u) (hA i) (mu₂ i)) := funext fun i ↦
              Finset.card_le_one.mp (hb i Tm u hu_mem) _
                (selectLinearMax_mem _ _ _ (hA i) (mu₁ i)) _
                (selectLinearMax_mem _ _ _ (hA i) (mu₂ i))
            rw [ha_eq]
          · rw [dite_eq_right_of_eq_false (h := eq_false hA),
              dite_eq_right_of_eq_false (h := eq_false hA)]
      · rw [dite_eq_right_of_eq_false (h := eq_false hU),
          dite_eq_right_of_eq_false (h := eq_false hU)]
  obtain ⟨m, hm⟩ := exists_unfathomedLeaves_eq_empty_multi engine n₁ n₂ a₁ a₂ lam₁ mu₁ root Δ
  have hm2 : ((multiTreeSearchStep engine n₁ n₂ a₁ a₂ lam₂ mu₂ Δ)^[m]
      (PartialTree.singleton root)).unfathomedLeaves = ∅ := hiter m ▸ hm
  rw [runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
      engine n₁ n₂ a₁ a₂ lam₁ mu₁ root Δ m hm,
    runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
      engine n₁ n₂ a₁ a₂ lam₂ mu₂ root Δ m hm2, hiter m]

/-- At depth limit `Δ = 0`, `multiTreeCostClass` is a singleton and therefore has pseudo-dimension
at most `0`. -/
theorem hasPseudoDimLe_multiTreeCostClass_zero_of_depth_zero {Q A : Type*}
    [LinearOrder Q] [LinearOrder A] {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ) :
    HasPseudoDimLe (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ 0) 0 := by
  refine HasPseudoDimLe.mono_left (𝒢 := {(fun root : Q ↦
      cost ((PartialTree.singleton root).fathomNode (TreePath.rootOnly root)))})
    (fun f hf ↦ ?_) (hasPseudoDimLe_singleton _ 0)
  obtain ⟨mu, lam, _, _, rfl⟩ := mem_multiTreeCostClass_iff.mp hf
  simp

/-- When `k ≤ 1` and `b ≤ 1`, `multiTreeCostClass` is a singleton and therefore has
pseudo-dimension at most `0`. -/
theorem hasPseudoDimLe_multiTreeCostClass_zero_of_le_one {Q A : Type*}
    [LinearOrder Q] [LinearOrder A] {d : ℕ}
    (engine : MultiActionSearchEngine Q A d) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ) (Δ : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ 1)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ 1) :
    HasPseudoDimLe (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ) 0 := by
  refine HasPseudoDimLe.mono_left
    (𝒢 := {multiTreeCostParam engine cost n₁ n₂ a₁ a₂ 0 (fun _ ↦ 0) Δ})
    (fun f hf ↦ ?_) (hasPseudoDimLe_singleton _ 0)
  obtain ⟨mu, lam, _, _, rfl⟩ := mem_multiTreeCostClass_iff.mp hf
  ext root
  rw [multiTreeCostParam_apply]
  exact congr_arg cost
    (runMultiTreeSearch_indep_of_le_one engine n₁ n₂ a₁ a₂ lam 0 mu (fun _ ↦ 0) root Δ hk hb)

theorem hasPseudoDimLe_treeCostClass_zero_of_depth_zero {Q A : Type*}
    [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) :
    HasPseudoDimLe (treeCostClass engine cost n₁ n₂ a₁ a₂ 0) 0 := by
  rw [treeCostClass_eq_multiTreeCostClass]
  exact hasPseudoDimLe_multiTreeCostClass_zero_of_depth_zero (toMultiAction engine) cost
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂)

theorem hasPseudoDimLe_treeCostClass_zero_of_le_one {Q A : Type*}
    [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ) (Δ : ℕ)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ 1)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ 1) :
    HasPseudoDimLe (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ) 0 := by
  rw [treeCostClass_eq_multiTreeCostClass]
  exact hasPseudoDimLe_multiTreeCostClass_zero_of_le_one (toMultiAction engine) cost
    n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂) Δ
    (fun T u a hu ↦ hk T u (a 0) hu) (fun _ T u hu ↦ hb T u hu)

end EdgeCases

/-! ### 3. Pseudo-Dimension Bounds: Theorems 3.4, 3.5, and B.2 -/

section MainPseudoDimBounds

private lemma one_half_lt_log_two' : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp4 : Real.exp 1 < (4 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp4
  have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

private lemma log_72_le : Real.log (72 : ℝ) ≤ 7 * Real.log 2 := by
  have hle : (72 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
  exact (Real.log_le_log (by norm_num) hle).trans_eq (by rw [Real.log_pow]; norm_num)

/-- **Multi-action box piecewise-constant structure**: for `1 ≤ d`, `1 ≤ k`, `1 ≤ b`,
`multiTreeCostClass` admits a coordinate-box decomposition on `[0, 1]^{d + 1}` with at most
`k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ)` boxes per input instance. -/
theorem isBoxPiecewiseConstant_multiTreeCostClass {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (hd : 1 ≤ d)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    IsBoxPiecewiseConstant
      (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ)
      (Set.pi Set.univ (fun _ : Fin (d + 1) ↦ Set.Icc (0 : ℝ) 1))
      (fun θ : Fin (d + 1) → ℝ ↦
        multiTreeCostParam engine cost n₁ n₂ a₁ a₂ (θ (Fin.last d)) (fun i ↦ θ i.castSucc) Δ)
      (k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ)) := by
  refine ⟨multiTreeCostClass_def _ _ _ _ _ _ _, fun root ↦ ?_⟩
  let Tmax := k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ)
  obtain ⟨Tx, Rx, hTx_le, hRx_conv, hRx_ne, _, hRx_eq, hRx_const⟩ :=
    exists_multiAction_box_partition hd engine heng n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      root Δ k b hk1 hb1 hk hb
  let Rpad : Fin Tmax → Fin (d + 1) → Set ℝ := fun t r ↦
    if ht : t.val < Tx then Rx ⟨t.val, ht⟩ r else ∅
  let c : Fin Tmax → ℝ := fun t ↦
    if ht : t.val < Tx then
      let θ₀ : Fin (d + 1) → ℝ := fun r ↦ (hRx_ne ⟨t.val, ht⟩ r).some
      multiTreeCostParam engine cost n₁ n₂ a₁ a₂
        (θ₀ (Fin.last d)) (fun i ↦ θ₀ i.castSucc) Δ root
    else 0
  refine ⟨Rpad, c, fun t r ↦ ?_, fun θ hθ ↦ ?_, fun t θ ⟨_, hθ_pi⟩ ↦ ?_⟩
  · dsimp only [Rpad]; split_ifs with ht
    · exact hRx_conv ⟨t.val, ht⟩ r
    · exact convex_empty
  · obtain ⟨t₀, ht₀⟩ := Set.mem_iUnion.mp (hRx_eq.symm ▸ hθ)
    refine Set.mem_iUnion.mpr ⟨⟨t₀.val, lt_of_lt_of_le t₀.isLt hTx_le⟩, fun r _ ↦ ?_⟩
    simpa [Rpad, t₀.isLt] using ht₀ r trivial
  · dsimp only [Rpad, c] at hθ_pi ⊢
    split_ifs with ht
    · let θ₀ : Fin (d + 1) → ℝ := fun r ↦ (hRx_ne ⟨t.val, ht⟩ r).some
      have hθ_Rx : θ ∈ Set.pi Set.univ (Rx ⟨t.val, ht⟩) := fun r _ ↦ by
        simpa [ht] using hθ_pi r trivial
      have hθ₀_Rx : θ₀ ∈ Set.pi Set.univ (Rx ⟨t.val, ht⟩) :=
        fun r _ ↦ (hRx_ne ⟨t.val, ht⟩ r).some_mem
      rw [multiTreeCostParam_apply, multiTreeCostParam_apply]
      exact congr_arg cost (hRx_const ⟨t.val, ht⟩ θ hθ_Rx θ₀ hθ₀_Rx)
    · have hemp := hθ_pi 0 trivial
      simp [ht] at hemp

/-- **Single-action rectangle piecewise-constant structure**: for `1 ≤ k`, `1 ≤ b`,
`treeCostClass` admits a 2D coordinate-box decomposition on `[0, 1]^2` with at most
`k ^ (Δ * (9 + Δ)) * b ^ Δ` rectangles per input instance (from Lemma 3.3). -/
theorem isBoxPiecewiseConstant_treeCostClass {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b) :
    IsBoxPiecewiseConstant
      (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ)
      (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1))
      (fun p : Fin 2 → ℝ ↦ treeCostParam engine cost n₁ n₂ a₁ a₂ (p 1) (p 0) Δ)
      (k ^ (Δ * (9 + Δ)) * b ^ Δ) := by
  have hm := isBoxPiecewiseConstant_multiTreeCostClass (d := 1) le_rfl (toMultiAction engine)
    (isPathWiseMultiEngine_toMultiAction_iff.mpr heng) cost n₁ n₂ hn₁ hn₂
    (fun _ ↦ a₁) (fun _ ↦ a₂) (fun _ ↦ ha₁) (fun _ ↦ ha₂) Δ k b hk1 hb1
    (fun T u a hu ↦ hk T u (a 0) hu) (fun _ T u hu ↦ hb T u hu)
  have hΦ : (fun θ : Fin 2 → ℝ ↦
      multiTreeCostParam (toMultiAction engine) cost n₁ n₂ (fun _ ↦ a₁) (fun _ ↦ a₂)
        (θ (Fin.last 1)) (fun i ↦ θ i.castSucc) Δ) =
      (fun p : Fin 2 → ℝ ↦ treeCostParam engine cost n₁ n₂ a₁ a₂ (p 1) (p 0) Δ) := by
    ext p root
    have h0 : (fun i : Fin 1 ↦ p i.castSucc) = fun _ ↦ p 0 :=
      funext fun i ↦ by fin_cases i; rfl
    simp [multiTreeCostParam_apply, treeCostParam_apply, runTreeSearch_eq_runMultiTreeSearch, h0]
  rw [← treeCostClass_eq_multiTreeCostClass, hΦ] at hm
  simpa using hm

/-- Raw box-partition pseudo-dimension bound for `treeCostClass` via
`HasPseudoDimLe.of_boxPiecewiseConstant` (`p = 2`). -/
theorem hasPseudoDimLe_treeCostClass_box {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b) :
    HasPseudoDimLe (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor (8 * Real.log (72 * ((k ^ (Δ * (9 + Δ)) * b ^ Δ : ℕ) : ℝ)))) := by
  have hT_pos : 1 ≤ k ^ (Δ * (9 + Δ)) * b ^ Δ :=
    Nat.mul_pos (Nat.one_le_pow _ k hk1) (Nat.one_le_pow _ b hb1)
  have hpd := HasPseudoDimLe.of_boxPiecewiseConstant (by decide : 1 ≤ 2) hT_pos
    (isBoxPiecewiseConstant_treeCostClass engine heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      Δ k b hk1 hb1 hk hb)
  convert hpd using 2
  norm_num

/-- `pseudoDim` form of `hasPseudoDimLe_treeCostClass_box`. -/
theorem pseudoDim_treeCostClass_le_box {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b) :
    pseudoDim (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor (8 * Real.log (72 * ((k ^ (Δ * (9 + Δ)) * b ^ Δ : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_treeCostClass_box engine heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      Δ k b hk1 hb1 hk hb)

/-- **Theorem 3.4 — `HasPseudoDimLe` form**: for any path-wise
single-action engine, path-wise action and node scores, tree-constant `cost`, branching bound
`k ≥ 1`, action-set bound `b ≥ 1`, and depth limit `Δ`,
`HasPseudoDimLe (treeCostClass ...) ⌊144 * (Δ^2 * log k + Δ * log b)⌋₊`. -/
theorem hasPseudoDimLe_treeCostClass {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b) :
    HasPseudoDimLe (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ)))) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · exact (hasPseudoDimLe_treeCostClass_zero_of_depth_zero engine cost n₁ n₂ a₁ a₂).mono_dim
      (Nat.zero_le _)
  · by_cases hkb : k ≤ 1 ∧ b ≤ 1
    · exact (hasPseudoDimLe_treeCostClass_zero_of_le_one engine cost n₁ n₂ a₁ a₂ Δ
        (fun T u a hu ↦ (hk T u a hu).trans hkb.1)
        (fun T u hu ↦ (hb T u hu).trans hkb.2)).mono_dim (Nat.zero_le _)
    · have h2 : 2 ≤ k ∨ 2 ≤ b := by omega
      refine (hasPseudoDimLe_treeCostClass_box engine heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
        Δ k b hk1 hb1 hk hb).mono_dim (Nat.floor_mono ?_)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
      have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb1)
      have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      have hΔ_sq1 : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
      have hlog_split : Real.log (72 * ((k ^ (Δ * (9 + Δ)) * b ^ Δ : ℕ) : ℝ)) =
          Real.log 72 + ((Δ : ℝ) * (9 + (Δ : ℝ))) * Real.log (k : ℝ) +
            (Δ : ℝ) * Real.log (b : ℝ) := by
        push_cast
        rw [← mul_assoc, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      have hlog2_le : Real.log 2 ≤
          (Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ) := by
        rcases h2 with hk2 | hb2
        · have hlk : Real.log 2 ≤ Real.log (k : ℝ) :=
            Real.log_le_log zero_lt_two (by exact_mod_cast hk2)
          have h1 : Real.log (k : ℝ) ≤ (Δ : ℝ) ^ 2 * Real.log (k : ℝ) :=
            le_mul_of_one_le_left hlogk_nn hΔ_sq1
          linarith [mul_nonneg (Nat.cast_nonneg Δ) hlogb_nn]
        · have hlb : Real.log 2 ≤ Real.log (b : ℝ) :=
            Real.log_le_log zero_lt_two (by exact_mod_cast hb2)
          have h1 : Real.log (b : ℝ) ≤ (Δ : ℝ) * Real.log (b : ℝ) :=
            le_mul_of_one_le_left hlogb_nn hΔ1
          linarith [mul_nonneg (sq_nonneg (Δ : ℝ)) hlogk_nn]
      have h8_72 : 8 * Real.log 72 ≤
          56 * ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ)) := by
        linarith [log_72_le]
      have h8_k : 8 * ((Δ : ℝ) * (9 + (Δ : ℝ))) * Real.log (k : ℝ) ≤
          80 * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hlogk_nn
      rw [hlog_split]
      nlinarith

/-- **Theorem 3.4 — `pseudoDim` form**:
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) \le
\lfloor 144 (\Delta^2 \log k + \Delta \log b) \rfloor$. -/
theorem pseudoDim_treeCostClass_le {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b) :
    pseudoDim (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) +
        (Δ : ℝ) * Real.log (b : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_treeCostClass engine heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb)

/-- **Multi-instance shattering growth bound** from `exists_multiInstance_multiAction_partition`:
if `multiTreeCostClass` pseudo-shatters `N ≥ 1` instances, then
`2 ^ N ≤ N ^ (d * Δ + 1) * k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ)`. -/
theorem two_pow_le_of_pseudoShatters_multiTreeCostClass {Q A : Type*}
    [LinearOrder Q] [LinearOrder A] {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b)
    {x : Fin N → Q} {y : Fin N → ℝ}
    (hshat : PseudoShatters (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ) x y) :
    2 ^ N ≤ N ^ (d * Δ + 1) * k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) := by
  classical
  obtain ⟨T, R, hT_le, _, _, _, hR_eq, hR_const⟩ :=
    exists_multiInstance_multiAction_partition hd hN engine heng n₁ n₂ hn₁ hn₂
      a₁ a₂ ha₁ ha₂ x Δ k b hk1 hb1 hk hb
  have hcell_ex : ∀ γ : Fin N → Bool, ∃ t : Fin T, ∃ θ ∈ Set.pi Set.univ (R t),
      ∀ i : Fin N,
        (y i < cost (runMultiTreeSearch engine n₁ n₂ a₁ a₂
          (θ (Fin.last d)) (fun j ↦ θ j.castSucc) (x i) Δ)) ↔ γ i = true := by
    intro γ
    obtain ⟨f, hf, hiff⟩ := hshat γ
    rw [multiTreeCostClass_def] at hf
    obtain ⟨θ, hθ_Icc, rfl⟩ := hf
    simp only [multiTreeCostParam_apply] at hiff
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hR_eq.symm ▸ hθ_Icc)
    exact ⟨t, θ, ht, hiff⟩
  choose cellOf θOf hθOf hiffOf using hcell_ex
  have hinj : Function.Injective cellOf := by
    intro γ₁ γ₂ heq
    funext i
    have hval : cost (runMultiTreeSearch engine n₁ n₂ a₁ a₂
        (θOf γ₁ (Fin.last d)) (fun j ↦ θOf γ₁ j.castSucc) (x i) Δ) =
        cost (runMultiTreeSearch engine n₁ n₂ a₁ a₂
        (θOf γ₂ (Fin.last d)) (fun j ↦ θOf γ₂ j.castSucc) (x i) Δ) :=
      congr_arg cost (hR_const (cellOf γ₂) (θOf γ₁) (heq ▸ hθOf γ₁) (θOf γ₂) (hθOf γ₂) i)
    by_cases hlt : y i < cost (runMultiTreeSearch engine n₁ n₂ a₁ a₂
        (θOf γ₁ (Fin.last d)) (fun j ↦ θOf γ₁ j.castSucc) (x i) Δ)
    · exact ((hiffOf γ₁ i).mp hlt).trans ((hiffOf γ₂ i).mp (hval ▸ hlt)).symm
    · have h1 : γ₁ i = false := by
        cases h : γ₁ i
        · rfl
        · exact False.elim (hlt ((hiffOf γ₁ i).mpr h))
      have h2 : γ₂ i = false := by
        cases h : γ₂ i
        · rfl
        · exact False.elim (hlt (hval ▸ (hiffOf γ₂ i).mpr h))
      exact h1.trans h2.symm
  have hcard : 2 ^ N ≤ T := by simpa using Fintype.card_le_of_injective cellOf hinj
  exact hcard.trans hT_le

/-- Raw box-partition pseudo-dimension bound for `multiTreeCostClass` via
`HasPseudoDimLe.of_boxPiecewiseConstant` (`p = d + 1`). -/
theorem hasPseudoDimLe_multiTreeCostClass_box {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (hd : 1 ≤ d)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    HasPseudoDimLe (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor (4 * ((d + 1 : ℕ) : ℝ) * Real.log (36 * ((d + 1 : ℕ) : ℝ) *
        ((k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) : ℕ) : ℝ)))) := by
  have hT_pos : 1 ≤ k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) :=
    Nat.mul_pos (Nat.one_le_pow _ k hk1) (Nat.one_le_pow _ b hb1)
  exact HasPseudoDimLe.of_boxPiecewiseConstant (by omega : 1 ≤ d + 1) hT_pos
    (isBoxPiecewiseConstant_multiTreeCostClass hd engine heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      Δ k b hk1 hb1 hk hb)

/-- `pseudoDim` form of `hasPseudoDimLe_multiTreeCostClass_box`. -/
theorem pseudoDim_multiTreeCostClass_le_box {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d : ℕ} (hd : 1 ≤ d)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    pseudoDim (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor (4 * ((d + 1 : ℕ) : ℝ) * Real.log (36 * ((d + 1 : ℕ) : ℝ) *
        ((k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_multiTreeCostClass_box hd engine heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      Δ k b hk1 hb1 hk hb)

/-- **Appendix B, Theorem B.2 — `HasPseudoDimLe` form**:
for `1 ≤ d`, `d ≤ d₀` (`d = O(1)`), `1 ≤ k`, `1 ≤ b`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\vec{\mu}, \lambda}\}) \le
\lfloor 80 (d_0 + 1) (d \Delta^2 \log k + d \Delta \log b) \rfloor$. -/
theorem hasPseudoDimLe_multiTreeCostClass {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d d₀ : ℕ} (hd : 1 ≤ d) (hdd₀ : d ≤ d₀)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    HasPseudoDimLe (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((80 * (d₀ + 1 : ℕ) : ℝ) *
        ((d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) +
          (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ)))) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · exact (hasPseudoDimLe_multiTreeCostClass_zero_of_depth_zero engine cost n₁ n₂ a₁ a₂).mono_dim
      (Nat.zero_le _)
  · by_cases hkb : k ≤ 1 ∧ b ≤ 1
    · exact (hasPseudoDimLe_multiTreeCostClass_zero_of_le_one engine cost n₁ n₂ a₁ a₂ Δ
        (fun T u a hu ↦ (hk T u a hu).trans hkb.1)
        (fun i T u hu ↦ (hb i T u hu).trans hkb.2)).mono_dim (Nat.zero_le _)
    · have h2 : 2 ≤ k ∨ 2 ≤ b := by omega
      refine (hasPseudoDimLe_multiTreeCostClass_box hd engine heng cost n₁ n₂ hn₁ hn₂
        a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb).mono_dim (Nat.floor_mono ?_)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ ((d₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hdd₀
      have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      have hΔ_sq1 : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
      have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
      have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb1)
      have hlog2_pos : 0 < Real.log 2 := by linarith [one_half_lt_log_two']
      have hlog_split : Real.log (36 * ((d + 1 : ℕ) : ℝ) *
            ((k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) : ℕ) : ℝ)) =
          Real.log (36 * ((d + 1 : ℕ) : ℝ)) +
            ((d : ℝ) * (Δ : ℝ) * (9 + (Δ : ℝ))) * Real.log (k : ℝ) +
            ((d : ℝ) * (Δ : ℝ)) * Real.log (b : ℝ) := by
        push_cast
        rw [← mul_assoc, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      have hlog36d : Real.log (36 * ((d + 1 : ℕ) : ℝ)) ≤ 9 * (d : ℝ) * Real.log 2 := by
        have hle72 : 36 * ((d + 1 : ℕ) : ℝ) ≤ 72 * (d : ℝ) := by push_cast; linarith
        have h1 : Real.log (36 * ((d + 1 : ℕ) : ℝ)) ≤ Real.log (72 * (d : ℝ)) :=
          Real.log_le_log (by positivity) hle72
        have h2 : Real.log (72 * (d : ℝ)) = Real.log 72 + Real.log (d : ℝ) :=
          Real.log_mul (by norm_num) hd_pos.ne'
        have hlogd : Real.log (d : ℝ) ≤ 2 * (d : ℝ) * Real.log 2 := by
          have hl := Real.log_le_sub_one_of_pos hd_pos
          have h2l : 1 ≤ 2 * Real.log 2 := by linarith [one_half_lt_log_two']
          nlinarith
        have h72d : Real.log 72 ≤ 7 * (d : ℝ) * Real.log 2 := by
          have h7 := log_72_le
          have hd_mul := le_mul_of_one_le_left hlog2_pos.le hd1
          linarith
        linarith
      let mainSum : ℝ :=
        (d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ)
      have hd_log2_le : (d : ℝ) * Real.log 2 ≤ mainSum := by
        rcases h2 with hk2 | hb2
        · have hlk : Real.log 2 ≤ Real.log (k : ℝ) :=
            Real.log_le_log zero_lt_two (by exact_mod_cast hk2)
          have h1 : (d : ℝ) * Real.log 2 ≤ (d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) := by
            calc (d : ℝ) * Real.log 2 ≤ (d : ℝ) * Real.log (k : ℝ) :=
                  mul_le_mul_of_nonneg_left hlk hd_pos.le
              _ ≤ (d : ℝ) * ((Δ : ℝ) ^ 2 * Real.log (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlogk_nn hΔ_sq1) hd_pos.le
              _ = (d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) := by ring
          have hnn : 0 ≤ (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ) := by positivity
          dsimp only [mainSum]; linarith
        · have hlb : Real.log 2 ≤ Real.log (b : ℝ) :=
            Real.log_le_log zero_lt_two (by exact_mod_cast hb2)
          have h1 : (d : ℝ) * Real.log 2 ≤ (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ) := by
            calc (d : ℝ) * Real.log 2 ≤ (d : ℝ) * Real.log (b : ℝ) :=
                  mul_le_mul_of_nonneg_left hlb hd_pos.le
              _ ≤ (d : ℝ) * ((Δ : ℝ) * Real.log (b : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlogb_nn hΔ1) hd_pos.le
              _ = (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ) := by ring
          have hnn : 0 ≤ (d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) := by positivity
          dsimp only [mainSum]; linarith
      have hterm1 : Real.log (36 * ((d + 1 : ℕ) : ℝ)) ≤ 9 * mainSum := by linarith
      have hterm2 : ((d : ℝ) * (Δ : ℝ) * (9 + (Δ : ℝ))) * Real.log (k : ℝ) ≤
          10 * ((d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ)) := by
        have h9 : (d : ℝ) * (Δ : ℝ) * (9 + (Δ : ℝ)) ≤ 10 * ((d : ℝ) * (Δ : ℝ) ^ 2) :=
          (mul_le_mul_of_nonneg_left (by linarith : 9 + (Δ : ℝ) ≤ 10 * (Δ : ℝ))
            (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_right h9 hlogk_nn).trans_eq (by ring)
      have hinner : Real.log (36 * ((d + 1 : ℕ) : ℝ) *
          ((k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) : ℕ) : ℝ)) ≤ 20 * mainSum := by
        rw [hlog_split]
        have hk_nn : 0 ≤ (d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) := by positivity
        have hb_nn : 0 ≤ (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ) := by positivity
        dsimp only [mainSum] at hterm1 ⊢
        linarith
      calc 4 * ((d + 1 : ℕ) : ℝ) * Real.log (36 * ((d + 1 : ℕ) : ℝ) *
              ((k ^ (d * Δ * (9 + Δ)) * b ^ (d * Δ) : ℕ) : ℝ))
          ≤ 4 * ((d + 1 : ℕ) : ℝ) * (20 * mainSum) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ ≤ 4 * ((d₀ + 1 : ℕ) : ℝ) * (20 * mainSum) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (80 * (d₀ + 1 : ℕ) : ℝ) * mainSum := by push_cast; ring

/-- **Appendix B, Theorem B.2 — `pseudoDim` form**:
for `1 ≤ d`, `d ≤ d₀`, `1 ≤ k`, `1 ≤ b`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\vec{\mu}, \lambda}\}) = O(d \Delta^2 \log k + d \Delta \log b)$. -/
theorem pseudoDim_multiTreeCostClass_le_linear_d {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d d₀ : ℕ} (hd : 1 ≤ d) (hdd₀ : d ≤ d₀)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    pseudoDim (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((80 * (d₀ + 1 : ℕ) : ℝ) *
        ((d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) +
          (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_multiTreeCostClass hd hdd₀ engine heng cost n₁ n₂ hn₁ hn₂
      a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb)

/-- **Theorem 3.5 — `HasPseudoDimLe` form**:
for `1 ≤ d`, `d ≤ d₀` (`d = O(1)`), `1 ≤ k`, `1 ≤ b`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\vec{\mu}, \lambda}\}) = O(\Delta^2 \log k + \Delta \log b)$. -/
theorem hasPseudoDimLe_multiTreeCostClass_const_d {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d d₀ : ℕ} (hd : 1 ≤ d) (hdd₀ : d ≤ d₀)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    HasPseudoDimLe (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((80 * (d₀ + 1 : ℕ) * d₀ : ℝ) *
        ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ)))) := by
  refine (hasPseudoDimLe_multiTreeCostClass hd hdd₀ engine heng cost n₁ n₂ hn₁ hn₂
    a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb).mono_dim (Nat.floor_mono ?_)
  have hd_le : (d : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hdd₀
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb1)
  have hbase_nn : 0 ≤ (Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ) := by positivity
  calc (80 * (d₀ + 1 : ℕ) : ℝ) *
        ((d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ))
      = (80 * (d₀ + 1 : ℕ) : ℝ) * (d : ℝ) *
          ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ)) := by ring
    _ ≤ (80 * (d₀ + 1 : ℕ) : ℝ) * (d₀ : ℝ) *
          ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd_le (by positivity)) hbase_nn
    _ = (80 * (d₀ + 1 : ℕ) * d₀ : ℝ) *
          ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ)) := by ring

/-- **Theorem 3.5 — `pseudoDim` form**:
for `1 ≤ d`, `d ≤ d₀` (`d = O(1)`), `1 ≤ k`, `1 ≤ b`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\vec{\mu}, \lambda}\}) = O(\Delta^2 \log k + \Delta \log b)$. -/
theorem pseudoDim_multiTreeCostClass_le_const_d {Q A : Type*} [LinearOrder Q] [LinearOrder A]
    {d d₀ : ℕ} (hd : 1 ≤ d) (hdd₀ : d ≤ d₀)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ) (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b) :
    pseudoDim (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((80 * (d₀ + 1 : ℕ) * d₀ : ℝ) *
        ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_multiTreeCostClass_const_d hd hdd₀ engine heng cost n₁ n₂ hn₁ hn₂
      a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb)

end MainPseudoDimBounds

/-! ### 4. End-to-End Sample Complexity Corollaries and Tree-Size Guarantees -/

section SampleComplexityCorollaries

/-- End-to-end uniform sample complexity bound for `treeCostClass` (combining Theorem 3.4 with
`isUniformSampleComplexity_uniformSampleBound`). -/
theorem isUniformSampleComplexity_treeCostClass {Q A : Type*} [LinearOrder Q] [MeasurableSpace Q]
    [LinearOrder A] (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (cost : PartialTree Q → ℝ) (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b)
    (hsep : HasCountablePointwiseDense (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ treeCostClass engine cost n₁ n₂ a₁ a₂ Δ, Measurable f) {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ treeCostClass engine cost n₁ n₂ a₁ a₂ Δ, ∀ q : Q, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_treeCostClass engine heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb)
    hsep hmeas hH hbdd hε hδ0 hδ1

/-- End-to-end uniform sample complexity bound for `multiTreeCostClass` (combining Theorem B.2
with `isUniformSampleComplexity_uniformSampleBound`). -/
theorem isUniformSampleComplexity_multiTreeCostClass {Q A : Type*} [LinearOrder Q]
    [MeasurableSpace Q] [LinearOrder A] {d d₀ : ℕ} (hd : 1 ≤ d) (hdd₀ : d ≤ d₀)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ) (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b)
    (hsep : HasCountablePointwiseDense (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ, Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ, ∀ q : Q, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((80 * (d₀ + 1 : ℕ) : ℝ) *
          ((d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_multiTreeCostClass hd hdd₀ engine heng cost n₁ n₂ hn₁ hn₂
      a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb)
    hsep hmeas hH hbdd hε hδ0 hδ1

/-- Discrete-domain specialization of `isUniformSampleComplexity_treeCostClass` on countable
measurable spaces `[Countable Q] [MeasurableSingletonClass Q]` (such as rational or integer-valued
IP instance spaces), discharging pointwise separability and measurability automatically. -/
theorem isUniformSampleComplexity_treeCostClass_of_countable {Q A : Type*} [LinearOrder Q]
    [MeasurableSpace Q] [Countable Q] [MeasurableSingletonClass Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (cost : PartialTree Q → ℝ) (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b) {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ treeCostClass engine cost n₁ n₂ a₁ a₂ Δ, ∀ q : Q, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity (treeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ))))) :=
  isUniformSampleComplexity_treeCostClass engine heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
    Δ k b hk1 hb1 hk hb (hasCountablePointwiseDense_of_countable_domain _)
    (fun f _ ↦ measurable_of_countable f) hH hbdd hε hδ0 hδ1

/-- Discrete-domain specialization of `isUniformSampleComplexity_multiTreeCostClass` on countable
measurable spaces `[Countable Q] [MeasurableSingletonClass Q]`. -/
theorem isUniformSampleComplexity_multiTreeCostClass_of_countable {Q A : Type*} [LinearOrder Q]
    [MeasurableSpace Q] [Countable Q] [MeasurableSingletonClass Q] [LinearOrder A]
    {d d₀ : ℕ} (hd : 1 ≤ d) (hdd₀ : d ≤ d₀)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (cost : PartialTree Q → ℝ) (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ, ∀ q : Q, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity (multiTreeCostClass engine cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((80 * (d₀ + 1 : ℕ) : ℝ) *
          ((d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ))))) :=
  isUniformSampleComplexity_multiTreeCostClass hd hdd₀ engine heng cost n₁ n₂ hn₁ hn₂
    a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb (hasCountablePointwiseDense_of_countable_domain _)
    (fun f _ ↦ measurable_of_countable f) hH hbdd hε hδ0 hδ1

private lemma sum_pow_range_pos (Δ k : ℕ) :
    (0 : ℝ) < ((∑ j ∈ Finset.range (Δ + 1), k ^ j : ℕ) : ℝ) := by
  have h1 : 1 ≤ ∑ j ∈ Finset.range (Δ + 1), k ^ j := by
    simpa using Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k ^ j))
      (Finset.mem_range.mpr (Nat.succ_pos Δ))
  exact_mod_cast h1

/-- Assumption-free uniform sample complexity bound for single-action `treeSizeCost` on countable
discrete instance spaces, bounding tree size automatically by $\sum_{j=0}^{\Delta} k^j$. -/
theorem isUniformSampleComplexity_treeSizeCost {Q A : Type*} [LinearOrder Q]
    [MeasurableSpace Q] [Countable Q] [MeasurableSingletonClass Q] [LinearOrder A]
    (engine : TreeSearchEngine Q A) (heng : IsPathWiseEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ) (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ T u, u ∈ T.unfathomedLeaves → (engine.actions T u).card ≤ b)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity (treeCostClass engine treeSizeCost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound ((∑ j ∈ Finset.range (Δ + 1), k ^ j : ℕ) : ℝ) ε δ
        (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (Δ : ℝ) * Real.log (b : ℝ))))) := by
  refine isUniformSampleComplexity_treeCostClass_of_countable engine heng treeSizeCost
    n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb (sum_pow_range_pos Δ k)
    (fun f hf q ↦ ?_) hε hδ0 hδ1
  obtain ⟨mu, _, lam, _, rfl⟩ := mem_treeCostClass_iff.mp hf
  dsimp only; rw [treeSizeCost_apply, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast card_nodes_runTreeSearch_le engine n₁ n₂ a₁ a₂ lam mu q Δ k hk

/-- Assumption-free uniform sample complexity bound for multi-action `treeSizeCost` on countable
discrete instance spaces, bounding tree size automatically by $\sum_{j=0}^{\Delta} k^j$. -/
theorem isUniformSampleComplexity_multiTreeSizeCost {Q A : Type*} [LinearOrder Q]
    [MeasurableSpace Q] [Countable Q] [MeasurableSingletonClass Q] [LinearOrder A]
    {d d₀ : ℕ} (hd : 1 ≤ d) (hdd₀ : d ≤ d₀)
    (engine : MultiActionSearchEngine Q A d) (heng : IsPathWiseMultiEngine engine)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ) (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin d → PartialTree Q → TreePath Q → A → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (Δ k b : ℕ) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b)
    (hk : ∀ T u a, u ∈ T.unfathomedLeaves → (engine.children T u a).length ≤ k)
    (hb : ∀ i T u, u ∈ T.unfathomedLeaves → (engine.actions i T u).card ≤ b)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity (multiTreeCostClass engine treeSizeCost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound ((∑ j ∈ Finset.range (Δ + 1), k ^ j : ℕ) : ℝ) ε δ
        (Nat.floor ((80 * (d₀ + 1 : ℕ) : ℝ) *
          ((d : ℝ) * (Δ : ℝ) ^ 2 * Real.log (k : ℝ) + (d : ℝ) * (Δ : ℝ) * Real.log (b : ℝ))))) := by
  refine isUniformSampleComplexity_multiTreeCostClass_of_countable hd hdd₀ engine heng
    treeSizeCost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ k b hk1 hb1 hk hb (sum_pow_range_pos Δ k)
    (fun f hf q ↦ ?_) hε hδ0 hδ1
  obtain ⟨mu, lam, _, _, rfl⟩ := mem_multiTreeCostClass_iff.mp hf
  dsimp only; rw [treeSizeCost_apply, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast card_nodes_runMultiTreeSearch_le engine n₁ n₂ a₁ a₂ lam mu q Δ k hk

end SampleComplexityCorollaries

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-degenerate witness on `TreeSearchEngine ℕ ℕ` and `treeSizeCost` at depth `Δ = 2`,
branching `k = 2`, and `b = 2` actions, achieving `PseudoShatters` at `m = 1`
(`1 ≤ pseudoDim ≤ ⌊144 * (2^2 * log 2 + 2 * log 2)⌋₊`) and finite uniform sample complexity. -/
theorem exists_nontrivial_sampleComplexity_witness :
    ∃ (engine : TreeSearchEngine ℕ ℕ) (n₁ n₂ : PartialTree ℕ → TreePath ℕ → ℝ)
      (a₁ a₂ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ),
      IsPathWiseEngine engine ∧ IsPathWiseLeafFn n₁ ∧ IsPathWiseLeafFn n₂ ∧
      IsPathWiseActionFn a₁ ∧ IsPathWiseActionFn a₂ ∧
      (∀ T u, (engine.actions T u).card ≤ 2) ∧ (∀ T u a, (engine.children T u a).length ≤ 2) ∧
      PseudoShatters (treeCostClass engine treeSizeCost n₁ n₂ a₁ a₂ 2) ![0] ![3 / 2] ∧
      (1 : ℕ∞) ≤ pseudoDim (treeCostClass engine treeSizeCost n₁ n₂ a₁ a₂ 2) ∧
      pseudoDim (treeCostClass engine treeSizeCost n₁ n₂ a₁ a₂ 2) ≤
        (Nat.floor (144 * ((2 : ℝ) ^ 2 * Real.log (2 : ℝ) + (2 : ℝ) * Real.log (2 : ℝ))) : ℕ∞) ∧
      ∃ N₀ : ℕ, IsUniformSampleComplexity
        (treeCostClass engine treeSizeCost n₁ n₂ a₁ a₂ 2) (1 / 10) (1 / 10) N₀ := by
  let engine : TreeSearchEngine ℕ ℕ :=
    { actions := fun _ _ ↦ {0, 1}
      children := fun _ _ act ↦ if act = 0 then [] else [1, 2]
      fathom := fun _ _ _ ↦ false }
  let n₁ : PartialTree ℕ → TreePath ℕ → ℝ := fun _ _ ↦ 0
  let n₂ : PartialTree ℕ → TreePath ℕ → ℝ := fun _ _ ↦ 0
  let a₁ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ := fun _ _ act ↦ if act = 0 then 0 else 1
  let a₂ : PartialTree ℕ → TreePath ℕ → ℕ → ℝ := fun _ _ act ↦ if act = 0 then 1 else 0
  have heng : IsPathWiseEngine engine := ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  have hn₁ : IsPathWiseLeafFn n₁ := fun _ _ _ ↦ rfl
  have hn₂ : IsPathWiseLeafFn n₂ := fun _ _ _ ↦ rfl
  have ha₁ : IsPathWiseActionFn a₁ := fun _ _ _ _ ↦ rfl
  have ha₂ : IsPathWiseActionFn a₂ := fun _ _ _ _ ↦ rfl
  have hb : ∀ T u, (engine.actions T u).card ≤ 2 := fun _ _ ↦ Finset.card_le_two
  have hk : ∀ T u a, (engine.children T u a).length ≤ 2 := fun _ _ act ↦ by
    dsimp only [engine]; split_ifs <;> simp
  let T₀ := PartialTree.singleton 0
  have hU₀ : T₀.unfathomedLeaves.Nonempty := ⟨TreePath.rootOnly 0, by simp [T₀]⟩
  have hu₀ : ∀ lam : ℝ, selectLinearMax (n₁ T₀) (n₂ T₀) T₀.unfathomedLeaves hU₀ lam =
      TreePath.rootOnly 0 := fun lam ↦ Finset.mem_singleton.mp
    (PartialTree.unfathomedLeaves_singleton 0 ▸ selectLinearMax_mem _ _ _ hU₀ lam)
  have hA₀ : (engine.actions T₀ (TreePath.rootOnly 0)).Nonempty := ⟨0, by simp [engine]⟩
  have hcost0 : treeCostParam engine treeSizeCost n₁ n₂ a₁ a₂ 0 0 2 0 = 1 := by
    have hact0 : selectLinearMax (a₁ T₀ (TreePath.rootOnly 0)) (a₂ T₀ (TreePath.rootOnly 0))
        (engine.actions T₀ (TreePath.rootOnly 0)) hA₀ 0 = 0 := by
      refine (selectLinearMax_eq_iff _ _ _ hA₀ 0 (by simp [engine])).mpr ⟨fun x hx ↦ ?_,
        fun x hx _ ↦ ?_⟩ <;> dsimp only [engine] at hx <;> fin_cases hx <;> norm_num [a₁, a₂]
    have hstep : treeSearchStep engine n₁ n₂ a₁ a₂ 0 0 2 T₀ =
        T₀.fathomNode (TreePath.rootOnly 0) := by
      rw [treeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU₀)]
      dsimp only; rw [hu₀ 0]
      have h1 : (decide ((TreePath.rootOnly 0).depth = 2) ||
          engine.fathom T₀ (TreePath.rootOnly 0) none) = false := rfl
      rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h1)),
        dite_eq_left_of_eq_true (h := eq_true hA₀), hact0]; rfl
    have hemp : ((treeSearchStep engine n₁ n₂ a₁ a₂ 0 0 2)^[1] T₀).unfathomedLeaves = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      rw [Function.iterate_one, hstep, PartialTree.mem_unfathomedLeaves_fathomNode_iff] at hv
      simp [T₀] at hv
    have hrun := runTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
      engine n₁ n₂ a₁ a₂ 0 0 0 2 1 hemp
    rw [Function.iterate_one, hstep] at hrun
    simp [treeCostParam_apply, hrun, T₀]
  have hcost1 : (2 : ℝ) ≤ treeCostParam engine treeSizeCost n₁ n₂ a₁ a₂ 0 1 2 0 := by
    have hact1 : selectLinearMax (a₁ T₀ (TreePath.rootOnly 0)) (a₂ T₀ (TreePath.rootOnly 0))
        (engine.actions T₀ (TreePath.rootOnly 0)) hA₀ 1 = 1 := by
      refine (selectLinearMax_eq_iff _ _ _ hA₀ 1 (by simp [engine])).mpr ⟨fun x hx ↦ ?_,
        fun x hx hle ↦ ?_⟩ <;> dsimp only [engine] at hx <;> fin_cases hx <;> norm_num [a₁, a₂] at *
    have hstep : treeSearchStep engine n₁ n₂ a₁ a₂ 0 1 2 T₀ =
        T₀.expandNode (TreePath.rootOnly 0) [1, 2] := by
      rw [treeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU₀)]
      dsimp only; rw [hu₀ 0]
      have h1 : (decide ((TreePath.rootOnly 0).depth = 2) ||
          engine.fathom T₀ (TreePath.rootOnly 0) none) = false := rfl
      rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h1)),
        dite_eq_left_of_eq_true (h := eq_true hA₀), hact1]; rfl
    have hsub : ({⟨0, []⟩, ⟨0, [1]⟩} : Finset (TreePath ℕ)) ⊆
        (runTreeSearch engine n₁ n₂ a₁ a₂ 0 1 0 2).nodes := by
      refine Finset.Subset.trans ?_
        (iterate_nodes_subset_runTreeSearch engine n₁ n₂ a₁ a₂ 0 1 0 2 1)
      rw [Function.iterate_one, hstep]; intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;>
        simp [T₀, PartialTree.mem_nodes_expandNode_iff, TreePath.rootOnly_def, TreePath.snoc_def]
    have hcard : 2 ≤ (runTreeSearch engine n₁ n₂ a₁ a₂ 0 1 0 2).nodes.card := by
      have hc2 : ({⟨0, []⟩, ⟨0, [1]⟩} : Finset (TreePath ℕ)).card = 2 :=
        Finset.card_pair (by simp [TreePath.ext_iff])
      exact hc2.symm.trans_le (Finset.card_le_card hsub)
    rw [treeCostParam_apply, treeSizeCost_apply]; exact_mod_cast hcard
  have hshat : PseudoShatters (treeCostClass engine treeSizeCost n₁ n₂ a₁ a₂ 2) ![0] ![3 / 2] := by
    intro γ
    cases hγ : γ 0
    · refine ⟨treeCostParam engine treeSizeCost n₁ n₂ a₁ a₂ 0 0 2,
        treeCostParam_mem_treeCostClass _ _ _ _ _ _ _
          ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, fun i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [Matrix.cons_val_zero, Matrix.cons_val_zero, hcost0, hγ]
      norm_num
    · refine ⟨treeCostParam engine treeSizeCost n₁ n₂ a₁ a₂ 0 1 2,
        treeCostParam_mem_treeCostClass _ _ _ _ _ _ _
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩, fun i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      rw [Matrix.cons_val_zero, Matrix.cons_val_zero, hγ]
      simp only [iff_true]
      linarith
  refine ⟨engine, n₁, n₂, a₁, a₂, heng, hn₁, hn₂, ha₁, ha₂, hb, hk, hshat,
    le_pseudoDim_of_pseudoShatters hshat,
    pseudoDim_treeCostClass_le engine heng treeSizeCost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      2 2 2 (by decide) (by decide) (fun T u a _ ↦ hk T u a) (fun T u _ ↦ hb T u),
    ⟨_, isUniformSampleComplexity_treeSizeCost (Q := ℕ) engine heng n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      2 2 2 (by decide) (by decide) (fun T u a _ ↦ hk T u a) (fun T u _ ↦ hb T u)
      (by norm_num) (by norm_num) (by norm_num)⟩⟩

end Witness

end Papers.arxiv_2111_11207
