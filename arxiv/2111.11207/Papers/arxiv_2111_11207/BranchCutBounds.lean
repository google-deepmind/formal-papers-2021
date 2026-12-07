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

public import Papers.arxiv_2111_11207.CuttingPlanes
public import Papers.arxiv_2111_11207.SampleComplexityBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudo-Dimension and Sample Complexity Bounds for Branch-and-Cut

Formalization under standard Lean axioms of all Section 4 pseudo-dimension and distribution-free
sample-complexity guarantees (lines 194–226 and 346–353) of Balcan, Prasad, Sandholm, and
Vitercik, *Improved Sample Complexity Bounds for Branch-and-Cut* (`arXiv:2111.11207v2`), unifying
the general tree-search learning guarantees of `SampleComplexityBounds.lean` with the integer
programming branching and cutting-plane engines of `BranchCut.lean` and `CuttingPlanes.lean`:

- **Measurable IP instance carriers (`Section 4.0`)**: `IPConstraint.instCountable`,
  `IPConstraint.instMeasurableSpace`, `BCNode.instMeasurableSpace` (Borel objective `×` discrete
  constraint list), `BCNode.measurable_obj`, `BCNode.measurable_of_constraints`, and
  `BoundedBCNode`.
- **Section 4.1.1 — Multivariable branching (`Pdim = O(n^2)`, line 201)**:
  `hasPseudoDimLe_multivarBranchEngine_depth`, `pseudoDim_multivarBranchEngine_depth_le`,
  `hasPseudoDimLe_multivarBranchEngine`, `pseudoDim_multivarBranchEngine_le`, and
  `isUniformSampleComplexity_multivarBranchEngine`.
- **Section 4.1.2 — General bounded disjunctions (`Pdim = O(n^2 log C)`) and GMI tableau
  disjunctions (`Pdim = O(n^2 + n log m)`, line 219)**:
  `hasPseudoDimLe_disjunctionBranchEngine_exact`, `pseudoDim_disjunctionBranchEngine_exact_le`,
  `hasPseudoDimLe_disjunctionBranchEngine`, `pseudoDim_disjunctionBranchEngine_le`,
  `isUniformSampleComplexity_disjunctionBranchEngine`,
  `hasPseudoDimLe_gmiBranchEngine_depth`, `pseudoDim_gmiBranchEngine_depth_le`,
  `hasPseudoDimLe_gmiBranchEngine`, `pseudoDim_gmiBranchEngine_le`, and
  `isUniformSampleComplexity_gmiBranchEngine`.
- **Section 4.2 — Tableau CG cut waves (`Pdim = O(n^2 + n w log(m + n w))`) and continuum CG cut
  waves (`arxiv.tex` lines 221–226)**:
  `hasPseudoDimLe_tableauCGCutEngine_depth`, `pseudoDim_tableauCGCutEngine_depth_le`,
  `hasPseudoDimLe_tableauCGCutEngine`, `pseudoDim_tableauCGCutEngine_le`,
  `isUniformSampleComplexity_tableauCGCutEngine`, `boundedArbCGCutEngine`,
  `boundedArbCGCutEngine_actions_eq`, `boundedArbCGCutEngine_spec`,
  `hasPseudoDimLe_boundedArbCGCutEngine`, `pseudoDim_boundedArbCGCutEngine_le`,
  `isUniformSampleComplexity_boundedArbCGCutEngine`,
  `hasPseudoDimLe_arbCGCutEngine_rootDomain_depth_one`,
  `pseudoDim_arbCGCutEngine_rootDomain_depth_one_le`, `rootBranchedArbCGCutEngine`,
  `rootBranchedArbCGCutEngine_spec`, `hasPseudoDimLe_rootBranchedArbCGCutEngine`,
  `pseudoDim_rootBranchedArbCGCutEngine_le`, and
  `isUniformSampleComplexity_rootBranchedArbCGCutEngine`.
  (Uncapped inherited continuum CG bounds continue in `InheritedCGCutBounds.lean`; Section 4.3
  simultaneous node, branching, and cutting-plane bounds — Theorem 4.2 — and the joint
  branch-and-cut witness continue in `SimultaneousBounds.lean`.)

## Source correspondence

- `arxiv.tex`, Section 4.1.1 (line 201):
  `hasPseudoDimLe_multivarBranchEngine`, `pseudoDim_multivarBranchEngine_le`,
  `isUniformSampleComplexity_multivarBranchEngine`.
- Section 4.1.2 (line 219): `hasPseudoDimLe_disjunctionBranchEngine`,
  `pseudoDim_disjunctionBranchEngine_le`, `hasPseudoDimLe_gmiBranchEngine`,
  `pseudoDim_gmiBranchEngine_le`.
- Section 4.2 (lines 221–226): `hasPseudoDimLe_tableauCGCutEngine`,
  `pseudoDim_tableauCGCutEngine_le`, `boundedArbCGCutEngine`,
  `hasPseudoDimLe_boundedArbCGCutEngine`, `pseudoDim_boundedArbCGCutEngine_le`,
  `rootBranchedArbCGCutEngine`, `hasPseudoDimLe_rootBranchedArbCGCutEngine`,
  `pseudoDim_rootBranchedArbCGCutEngine_le`,
  `isUniformSampleComplexity_rootBranchedArbCGCutEngine` (and `InheritedCGCutBounds.lean` for
  `inheritedArbCGCutEngine`).

## Formalization Notes

- **Section 4.2 continuum CG cut waves (`arxiv.tex`, lines 225–226)**: When `w`-round continuum
  Chvátal–Gomory cut waves are inherited across depth-`Δ` branch-and-cut trees, the constraint
  norms `‖A‖_{1,1}` and `‖b‖_1` can double `w` times per depth
  (`exists_inherited_cgWave_norm_growth` gives `≥ 2 ^ (w * Δ) * (α - 1) + 1` on `q₀ : α x₀ ≤ 0`),
  so root-only `α, β` bounds do not remain invariant down the tree. We therefore provide all four
  complementary formalizations:
  1. `boundedArbCGCutEngine`: inherited cuts under an explicit per-node `(K, α, β)` cap,
     giving $O(n^2 w^3 m \log(\alpha + \beta + n))$;
  2. `hasPseudoDimLe_arbCGCutEngine_rootDomain_depth_one`: uncapped inherited cuts at depth `Δ = 1`;
  3. `rootBranchedArbCGCutEngine`: uncapped root-bounded IPs with *local-only* cuts (applying
     `wave` to `fathomFn` and `branchVar`, then forming children from `u.curr.addConstraint` so
     children do not inherit `wave`), recovering $O(n^2 w^3 m \log(\alpha + \beta + n))$;
  4. `inheritedArbCGCutEngine` (in `InheritedCGCutBounds.lean`): uncapped root-bounded IPs with
     *inherited* cuts (`u.curr.addConstraints wave` passed to children), giving the sharp
     $O(n^3 w^4 m + n^2 w^3 m \log(\alpha + \beta + n))$ bound.
-/

public section

namespace Papers.arxiv_2111_11207

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 0. Measurable Integer-Programming Instance Carriers and Domain Pullbacks -/

namespace IPConstraint

instance instCountable {n : ℕ} : Countable (IPConstraint n) :=
  toList_injective.countable

/-- Discrete measurable space on the countable integer constraint type `IPConstraint n`. -/
instance instMeasurableSpace {n : ℕ} : MeasurableSpace (IPConstraint n) := ⊤

instance instDiscreteMeasurableSpace {n : ℕ} : DiscreteMeasurableSpace (IPConstraint n) :=
  ⟨fun _ ↦ trivial⟩

end IPConstraint

namespace BCNode

/-- Canonical Borel-×-discrete product measurable space on `BCNode n` induced by
`q ↦ (q.obj, q.constraints)`, equipping `Fin n → ℝ` with its product Borel `σ`-algebra and the
countable constraint list `List (IPConstraint n)` with the discrete `σ`-algebra `⊤`. -/
instance instMeasurableSpace {n : ℕ} : MeasurableSpace (BCNode n) :=
  let mList : MeasurableSpace (List (IPConstraint n)) := ⊤
  MeasurableSpace.comap (fun q : BCNode n ↦ (q.obj, q.constraints))
    (@Prod.instMeasurableSpace (Fin n → ℝ) (List (IPConstraint n)) inferInstance mList)

theorem measurable_obj {n : ℕ} : Measurable (BCNode.obj (n := n)) := by
  let mList : MeasurableSpace (List (IPConstraint n)) := ⊤
  let mProd : MeasurableSpace ((Fin n → ℝ) × List (IPConstraint n)) :=
    @Prod.instMeasurableSpace (Fin n → ℝ) (List (IPConstraint n)) inferInstance mList
  have hfst : @Measurable _ _ mProd inferInstance Prod.fst :=
    @measurable_fst (Fin n → ℝ) (List (IPConstraint n)) inferInstance mList
  exact hfst.comp (Measurable.of_comap_le le_rfl)

theorem measurable_of_constraints {n : ℕ} {β : Type*} [MeasurableSpace β]
    (g : List (IPConstraint n) → β) :
    Measurable (fun q : BCNode n ↦ g q.constraints) := by
  let mList : MeasurableSpace (List (IPConstraint n)) := ⊤
  let mProd : MeasurableSpace ((Fin n → ℝ) × List (IPConstraint n)) :=
    @Prod.instMeasurableSpace (Fin n → ℝ) (List (IPConstraint n)) inferInstance mList
  have hsnd : @Measurable _ _ mProd mList Prod.snd :=
    @measurable_snd (Fin n → ℝ) (List (IPConstraint n)) inferInstance mList
  have hg : @Measurable _ _ mList _ g := fun _ _ ↦ trivial
  exact (hg.comp hsnd).comp (Measurable.of_comap_le le_rfl)

end BCNode

/-- Domain of `n`-variable integer programs with at most `m` constraints, `‖A‖_{1,1} ≤ α`, and
`‖b‖_1 ≤ β` (`arxiv.tex`, Section 4.2, line 226). -/
abbrev BoundedBCNode (n m α β : ℕ) : Type :=
  { q : BCNode n // q.constraints.length ≤ m ∧ q.matrixL1Norm ≤ α ∧ q.rhsL1Norm ≤ β }

private lemma hasPseudoDimLe_image_comp_right {α α' : Type*} {ℱ : Set (α → ℝ)} {d : ℕ}
    (g : α' → α) (h : HasPseudoDimLe ℱ d) :
    HasPseudoDimLe ((fun f : α → ℝ ↦ f ∘ g) '' ℱ) d := by
  rw [hasPseudoDimLe_iff] at h ⊢
  intro x y hshat
  refine h (g ∘ x) y fun γ ↦ ?_
  obtain ⟨_, ⟨f, hf, rfl⟩, hiff⟩ := hshat γ
  exact ⟨f, hf, hiff⟩

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have hle : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa [Real.log_exp] using Real.log_le_log zero_lt_two hle

private lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have hexp4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp4
  have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma pos_and_pos_of_pos_le_mul {Δ c n : ℕ} (hΔ : 0 < Δ) (hcn : Δ ≤ c * n) :
    1 ≤ c ∧ 1 ≤ n := by
  have hpos : 0 < c * n := lt_of_lt_of_le hΔ hcn
  exact ⟨Nat.pos_of_ne_zero fun hc ↦ by simp [hc] at hpos,
    Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at hpos⟩

/-! ### 1. Section 4.1.1: Multivariable Branching (`Pdim = O(n^2)`) -/

/-- Exact depth-`Δ` `HasPseudoDimLe` bound for multivariable branching (`actions ⊆ 2^[n]`,
`k = 2`, `b = 2 ^ n`). -/
theorem hasPseudoDimLe_multivarBranchEngine_depth (n Δ : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (MultivarBranch n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → MultivarBranch n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass (multivarBranchEngine n fathomFn) cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor (144 * Real.log 2 * ((Δ : ℝ) ^ 2 + (Δ : ℝ) * (n : ℝ)))) := by
  obtain ⟨heng, hb, hk⟩ := multivarBranchEngine_spec n fathomFn
  have hb1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  refine (hasPseudoDimLe_treeCostClass (multivarBranchEngine n fathomFn) heng cost
    n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ 2 (2 ^ n) (by decide) hb1
    (fun T u a _ ↦ hk T u a) (fun T u _ ↦ hb T u)).mono_dim ?_
  refine le_of_eq (congr_arg Nat.floor ?_)
  push_cast
  rw [Real.log_pow]
  ring

/-- `pseudoDim` form of `hasPseudoDimLe_multivarBranchEngine_depth`. -/
theorem pseudoDim_multivarBranchEngine_depth_le (n Δ : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (MultivarBranch n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → MultivarBranch n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim (treeCostClass (multivarBranchEngine n fathomFn) cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor (144 * Real.log 2 * ((Δ : ℝ) ^ 2 + (Δ : ℝ) * (n : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_multivarBranchEngine_depth n Δ fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- **Section 4.1.1 multivariable branching bound (`HasPseudoDimLe` form, `arxiv.tex` line 201)**:
under `Δ ≤ c * n` (`Δ = O(n)`), multivariable branching over `2^[n]` satisfies
`HasPseudoDimLe ... ⌊(144 * (c^2 + c) * log 2) * n^2⌋₊ = O(n^2)`. -/
theorem hasPseudoDimLe_multivarBranchEngine (n c Δ : ℕ) (hΔ : Δ ≤ c * n)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (MultivarBranch n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → MultivarBranch n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass (multivarBranchEngine n fathomFn) cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((144 * ((c : ℝ) ^ 2 + (c : ℝ)) * Real.log 2) * ((n : ℝ) ^ 2))) := by
  refine (hasPseudoDimLe_multivarBranchEngine_depth n Δ fathomFn cost
    n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂).mono_dim (Nat.floor_mono ?_)
  have hΔ_real : (Δ : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hΔ
  have hsq : (Δ : ℝ) ^ 2 ≤ ((c : ℝ) * (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_real 2
  have hmul : (Δ : ℝ) * (n : ℝ) ≤ ((c : ℝ) * (n : ℝ)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hΔ_real (Nat.cast_nonneg n)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc 144 * Real.log 2 * ((Δ : ℝ) ^ 2 + (Δ : ℝ) * (n : ℝ))
      ≤ 144 * Real.log 2 * (((c : ℝ) * (n : ℝ)) ^ 2 + ((c : ℝ) * (n : ℝ)) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (144 * ((c : ℝ) ^ 2 + (c : ℝ)) * Real.log 2) * ((n : ℝ) ^ 2) := by ring

/-- **Section 4.1.1 multivariable branching bound (`pseudoDim` form, `arxiv.tex` line 201)**:
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) \le
\lfloor (144 (c^2 + c) \log 2) n^2 \rfloor = O(n^2)$. -/
theorem pseudoDim_multivarBranchEngine_le (n c Δ : ℕ) (hΔ : Δ ≤ c * n)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (MultivarBranch n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → MultivarBranch n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim (treeCostClass (multivarBranchEngine n fathomFn) cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((144 * ((c : ℝ) ^ 2 + (c : ℝ)) * Real.log 2) * ((n : ℝ) ^ 2)) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_multivarBranchEngine n c Δ hΔ fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Uniform sample complexity guarantee for multivariable branching (`arxiv.tex` line 201). -/
theorem isUniformSampleComplexity_multivarBranchEngine {n c Δ : ℕ} [MeasurableSpace (BCNode n)]
    (hΔ : Δ ≤ c * n)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (MultivarBranch n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → MultivarBranch n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (hsep : HasCountablePointwiseDense
      (treeCostClass (multivarBranchEngine n fathomFn) cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ treeCostClass (multivarBranchEngine n fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ treeCostClass (multivarBranchEngine n fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      ∀ q : BCNode n, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      (treeCostClass (multivarBranchEngine n fathomFn) cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((144 * ((c : ℝ) ^ 2 + (c : ℝ)) * Real.log 2) * ((n : ℝ) ^ 2)))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_multivarBranchEngine n c Δ hΔ fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

/-! ### 2. Section 4.1.2: General Bounded Disjunctions and GMI Tableau Disjunctions -/

/-- Un-simplified exact `HasPseudoDimLe` bound for general disjunction branching on
`{-C, ..., C}^{n + 1}` valid for all `n, C, Δ : ℕ`. -/
theorem hasPseudoDimLe_disjunctionBranchEngine_exact (n C Δ : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass (disjunctionBranchEngine n C fathomFn) cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log 2 +
        (Δ : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((2 * C + 1 : ℕ) : ℝ)))) := by
  obtain ⟨heng, hb, hk⟩ := disjunctionBranchEngine_spec n C fathomFn
  have hb1 : 1 ≤ (2 * C + 1) ^ (n + 1) := Nat.one_le_pow (n + 1) (2 * C + 1) (by omega)
  refine (hasPseudoDimLe_treeCostClass (disjunctionBranchEngine n C fathomFn) heng cost
    n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ 2 ((2 * C + 1) ^ (n + 1)) (by decide) hb1
    (fun T u a _ ↦ hk T u a) (fun T u _ ↦ hb T u)).mono_dim ?_
  refine le_of_eq (congr_arg Nat.floor ?_)
  rw [Nat.cast_pow, Real.log_pow]
  norm_num; ring

/-- `pseudoDim` form of `hasPseudoDimLe_disjunctionBranchEngine_exact` for all `n, C, Δ : ℕ`. -/
theorem pseudoDim_disjunctionBranchEngine_exact_le (n C Δ : ℕ)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim (treeCostClass (disjunctionBranchEngine n C fathomFn) cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log 2 +
        (Δ : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((2 * C + 1 : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_disjunctionBranchEngine_exact n C Δ fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- **Section 4.1.2 bounded disjunction bound (`HasPseudoDimLe` form, `arxiv.tex` line 219)**:
for `2 ≤ C` and `Δ ≤ c * n`, branching on `{-C, ..., C}^{n + 1}` satisfies
`HasPseudoDimLe ... ⌊144 * (c^2 + 6 * c) * (n^2 * log C)⌋₊ = O(n^2 log C)`. -/
theorem hasPseudoDimLe_disjunctionBranchEngine (n C c Δ : ℕ) (hC : 2 ≤ C) (hΔ : Δ ≤ c * n)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass (disjunctionBranchEngine n C fathomFn) cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((144 * ((c : ℝ) ^ 2 + 6 * (c : ℝ))) *
        ((n : ℝ) ^ 2 * Real.log (C : ℝ)))) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
  · exact (hasPseudoDimLe_treeCostClass_zero_of_depth_zero _ cost n₁ n₂ a₁ a₂).mono_dim
      (Nat.zero_le _)
  · obtain ⟨_, hn1⟩ := pos_and_pos_of_pos_le_mul hΔ_pos hΔ
    refine (hasPseudoDimLe_disjunctionBranchEngine_exact n C Δ fathomFn cost
      n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂).mono_dim (Nat.floor_mono ?_)
    have hC_real : (2 : ℝ) ≤ C := by exact_mod_cast hC
    have hn_real : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hΔ_real : (Δ : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hΔ
    have hlog2_le_C : Real.log 2 ≤ Real.log (C : ℝ) := Real.log_le_log zero_lt_two hC_real
    have hlogC_nn : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by linarith)
    have h2C1_le : ((2 * C + 1 : ℕ) : ℝ) ≤ (C : ℝ) ^ 3 := by
      push_cast
      have hident : (C : ℝ) ^ 3 - (2 * (C : ℝ) + 1) =
          ((C : ℝ) - 2) * ((C : ℝ) ^ 2 + 2 * (C : ℝ) + 2) + 3 := by ring
      have hpos_quad : 0 ≤ (C : ℝ) ^ 2 + 2 * (C : ℝ) + 2 := by positivity
      nlinarith
    have hlog_2C1 : Real.log ((2 * C + 1 : ℕ) : ℝ) ≤ 3 * Real.log (C : ℝ) := by
      have hpos : (0 : ℝ) < ((2 * C + 1 : ℕ) : ℝ) := by positivity
      exact (Real.log_le_log hpos h2C1_le).trans_eq (by rw [Real.log_pow]; norm_num)
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have ht1 : (Δ : ℝ) ^ 2 * Real.log 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (C : ℝ) := by
      have hsq : (Δ : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
        calc (Δ : ℝ) ^ 2 ≤ ((c : ℝ) * (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_real 2
          _ = (c : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      exact mul_le_mul hsq hlog2_le_C (Real.log_nonneg (by norm_num)) (by positivity)
    have ht2 : (Δ : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((2 * C + 1 : ℕ) : ℝ) ≤
        6 * (c : ℝ) * (n : ℝ) ^ 2 * Real.log (C : ℝ) := by
      have hprod1 : (Δ : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 2 * (c : ℝ) * (n : ℝ) ^ 2 := by nlinarith
      have hlog_nn : 0 ≤ Real.log ((2 * C + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * C + 1 by omega))
      calc (Δ : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((2 * C + 1 : ℕ) : ℝ)
          ≤ (2 * (c : ℝ) * (n : ℝ) ^ 2) * (3 * Real.log (C : ℝ)) :=
            mul_le_mul hprod1 hlog_2C1 hlog_nn (by positivity)
        _ = 6 * (c : ℝ) * (n : ℝ) ^ 2 * Real.log (C : ℝ) := by ring
    linarith

/-- **Section 4.1.2 bounded disjunction bound (`pseudoDim` form, `arxiv.tex` line 219)**:
for `2 ≤ C` and `Δ ≤ c * n`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) \le
\lfloor 144 (c^2 + 6 c) n^2 \log C \rfloor = O(n^2 \log C)$. -/
theorem pseudoDim_disjunctionBranchEngine_le (n C c Δ : ℕ) (hC : 2 ≤ C) (hΔ : Δ ≤ c * n)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim (treeCostClass (disjunctionBranchEngine n C fathomFn) cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((144 * ((c : ℝ) ^ 2 + 6 * (c : ℝ))) *
        ((n : ℝ) ^ 2 * Real.log (C : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_disjunctionBranchEngine n C c Δ hC hΔ fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Uniform sample complexity guarantee for general bounded disjunctions (`arxiv.tex` line 219). -/
theorem isUniformSampleComplexity_disjunctionBranchEngine {n C c Δ : ℕ}
    [MeasurableSpace (BCNode n)] (hC : 2 ≤ C) (hΔ : Δ ≤ c * n)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (hsep : HasCountablePointwiseDense
      (treeCostClass (disjunctionBranchEngine n C fathomFn) cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ treeCostClass (disjunctionBranchEngine n C fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ treeCostClass (disjunctionBranchEngine n C fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      ∀ q : BCNode n, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      (treeCostClass (disjunctionBranchEngine n C fathomFn) cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((144 * ((c : ℝ) ^ 2 + 6 * (c : ℝ))) * ((n : ℝ) ^ 2 * Real.log (C : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_disjunctionBranchEngine n C c Δ hC hΔ fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

/-- Exact depth-`Δ` `HasPseudoDimLe` bound for GMI simplex-tableau disjunctions (`1 ≤ m`). -/
theorem hasPseudoDimLe_gmiBranchEngine_depth {m n Δ : ℕ} (hm : 1 ≤ m)
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass (gmiBranchEngine m n tableauRows fathomFn) cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) + (Δ : ℝ) * Real.log (m : ℝ)))) := by
  obtain ⟨heng, hb, hk⟩ := gmiBranchEngine_spec m n tableauRows fathomFn
  exact hasPseudoDimLe_treeCostClass (gmiBranchEngine m n tableauRows fathomFn) heng cost
    n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ 2 m (by decide) hm
    (fun T u a _ ↦ hk T u a) (fun T u _ ↦ hb T u)

/-- `pseudoDim` form of `hasPseudoDimLe_gmiBranchEngine_depth`. -/
theorem pseudoDim_gmiBranchEngine_depth_le {m n Δ : ℕ} (hm : 1 ≤ m)
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim (treeCostClass (gmiBranchEngine m n tableauRows fathomFn) cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) +
        (Δ : ℝ) * Real.log (m : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_gmiBranchEngine_depth hm tableauRows fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- **Section 4.1.2 GMI tableau disjunction bound (`HasPseudoDimLe` form, `arxiv.tex` line 219)**:
for `1 ≤ m` and `Δ ≤ c * n`, branching on GMI simplex-tableau disjunctions satisfies
`HasPseudoDimLe ... ⌊144 * (c^2 + c) * (n^2 + n * log m)⌋₊ = O(n^2 + n log m)`. -/
theorem hasPseudoDimLe_gmiBranchEngine {m n c Δ : ℕ} (hm : 1 ≤ m) (hΔ : Δ ≤ c * n)
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass (gmiBranchEngine m n tableauRows fathomFn) cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((144 * ((c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) * Real.log (m : ℝ)))) := by
  refine (hasPseudoDimLe_gmiBranchEngine_depth hm tableauRows fathomFn cost
    n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂).mono_dim (Nat.floor_mono ?_)
  have hΔ_real : (Δ : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hΔ
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have ht1 : (Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) ≤ ((c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ) ^ 2 := by
    have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hsq : (Δ : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_real 2).trans_eq (by ring)
    have h2 : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by simpa using log_two_le_one
    calc (Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ)
        ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * 1 :=
          mul_le_mul hsq h2 (Real.log_nonneg (by norm_num)) (by positivity)
      _ ≤ ((c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ) ^ 2 := by nlinarith
  have ht2 : (Δ : ℝ) * Real.log (m : ℝ) ≤
      ((c : ℝ) ^ 2 + (c : ℝ)) * ((n : ℝ) * Real.log (m : ℝ)) := by
    have hc_le : (c : ℝ) * (n : ℝ) ≤ ((c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ) := by nlinarith
    calc (Δ : ℝ) * Real.log (m : ℝ)
        ≤ ((c : ℝ) * (n : ℝ)) * Real.log (m : ℝ) := mul_le_mul_of_nonneg_right hΔ_real hlogm_nn
      _ ≤ (((c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ)) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le hlogm_nn
      _ = ((c : ℝ) ^ 2 + (c : ℝ)) * ((n : ℝ) * Real.log (m : ℝ)) := by ring
  linarith

/-- **Section 4.1.2 GMI tableau disjunction bound (`pseudoDim` form, `arxiv.tex` line 219)**:
for `1 ≤ m` and `Δ ≤ c * n`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) \le
\lfloor 144 (c^2 + c) (n^2 + n \log m) \rfloor = O(n^2 + n \log m)$. -/
theorem pseudoDim_gmiBranchEngine_le {m n c Δ : ℕ} (hm : 1 ≤ m) (hΔ : Δ ≤ c * n)
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim (treeCostClass (gmiBranchEngine m n tableauRows fathomFn) cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((144 * ((c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) * Real.log (m : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_gmiBranchEngine hm hΔ tableauRows fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Uniform sample complexity guarantee for GMI tableau disjunctions (`arxiv.tex` line 219). -/
theorem isUniformSampleComplexity_gmiBranchEngine {m n c Δ : ℕ} [MeasurableSpace (BCNode n)]
    (hm : 1 ≤ m) (hΔ : Δ ≤ c * n)
    (tableauRows : BCNode n → Fin m → Option ((Fin n → ℝ) × ℝ))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (IPDisjunction n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → IPDisjunction n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (hsep : HasCountablePointwiseDense
      (treeCostClass (gmiBranchEngine m n tableauRows fathomFn) cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ treeCostClass (gmiBranchEngine m n tableauRows fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ treeCostClass (gmiBranchEngine m n tableauRows fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      ∀ q : BCNode n, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      (treeCostClass (gmiBranchEngine m n tableauRows fathomFn) cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((144 * ((c : ℝ) ^ 2 + (c : ℝ))) *
          ((n : ℝ) ^ 2 + (n : ℝ) * Real.log (m : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_gmiBranchEngine hm hΔ tableauRows fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

/-! ### 3. Section 4.2: Tableau and Continuum Chvátal–Gomory Cutting-Plane Waves -/

/-- Exact depth-`Δ` `HasPseudoDimLe` bound for simplex-tableau CG cut waves of length `w` when
each node's tableau cut pool has size at most `m + Δ * (w + 1)` (`1 ≤ m`). -/
theorem hasPseudoDimLe_tableauCGCutEngine_depth {n m w Δ : ℕ} (hm : 1 ≤ m)
    (tableauCuts : BCNode n → Finset (IPConstraint n))
    (hcard : ∀ q, (tableauCuts q).card ≤ m + Δ * (w + 1))
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn)
        cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log 2 +
        (Δ : ℝ) * (w : ℝ) * Real.log ((m + Δ * (w + 1) : ℕ) : ℝ)))) := by
  obtain ⟨heng, hb, hk⟩ := tableauCGCutEngine_spec w tableauCuts hcard branchFn hbranch fathomFn
  have hb1 : 1 ≤ (m + Δ * (w + 1)) ^ w := Nat.one_le_pow w _ (by omega)
  refine (hasPseudoDimLe_treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn) heng
    cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ 2 ((m + Δ * (w + 1)) ^ w) (by decide) hb1
    (fun T u a _ ↦ hk T u a) (fun T u _ ↦ hb T u)).mono_dim ?_
  refine le_of_eq (congr_arg Nat.floor ?_)
  rw [Nat.cast_pow, Real.log_pow]
  norm_num; ring

/-- `pseudoDim` form of `hasPseudoDimLe_tableauCGCutEngine_depth`. -/
theorem pseudoDim_tableauCGCutEngine_depth_le {n m w Δ : ℕ} (hm : 1 ≤ m)
    (tableauCuts : BCNode n → Finset (IPConstraint n))
    (hcard : ∀ q, (tableauCuts q).card ≤ m + Δ * (w + 1))
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim (treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor (144 * ((Δ : ℝ) ^ 2 * Real.log 2 +
        (Δ : ℝ) * (w : ℝ) * Real.log ((m + Δ * (w + 1) : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_tableauCGCutEngine_depth hm tableauCuts hcard branchFn hbranch fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- **Section 4.2 tableau CG cut-wave bound (`HasPseudoDimLe` form, `arxiv.tex` line 223)**:
for `1 ≤ m`, `1 ≤ w`, and `Δ ≤ c * n`, tuning `w`-cut simplex-tableau Chvátal–Gomory waves
satisfies `HasPseudoDimLe ... ⌊144 * (4 * c^2 + c) * (n^2 + n * w * log (m + n * w))⌋₊ =
O(n^2 + n w log(m + n w))`. -/
theorem hasPseudoDimLe_tableauCGCutEngine {n m w c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (hΔ : Δ ≤ c * n)
    (tableauCuts : BCNode n → Finset (IPConstraint n))
    (hcard : ∀ q, (tableauCuts q).card ≤ m + Δ * (w + 1))
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn)
        cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((144 * (4 * (c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) * (w : ℝ) * Real.log ((m + n * w : ℕ) : ℝ)))) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
  · exact (hasPseudoDimLe_treeCostClass_zero_of_depth_zero _ cost n₁ n₂ a₁ a₂).mono_dim
      (Nat.zero_le _)
  · obtain ⟨hc1, hn1⟩ := pos_and_pos_of_pos_le_mul hΔ_pos hΔ
    refine (hasPseudoDimLe_tableauCGCutEngine_depth hm tableauCuts hcard branchFn hbranch fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂).mono_dim (Nat.floor_mono ?_)
    have hmnw2 : 2 ≤ m + n * w := by nlinarith
    have hM_le : m + Δ * (w + 1) ≤ (2 * c) * (m + n * w) := by
      have hw1 : w + 1 ≤ 2 * w := by omega
      have hΔw : Δ * (w + 1) ≤ (c * n) * (2 * w) := Nat.mul_le_mul hΔ hw1
      have hm_le : m ≤ 2 * c * m := le_mul_of_one_le_left (Nat.zero_le m) (by omega)
      nlinarith
    have hlog2_le : Real.log 2 ≤ Real.log ((m + n * w : ℕ) : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hmnw2)
    have hlog2c : Real.log ((2 * c : ℕ) : ℝ) ≤ 4 * (c : ℝ) * Real.log ((m + n * w : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((2 * c : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * c by omega)
      have hsub := Real.log_le_sub_one_of_pos hpos
      have h2l2 := one_le_two_mul_log_two
      have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      push_cast at hsub hlog2_le ⊢
      nlinarith
    have hlogM : Real.log ((m + Δ * (w + 1) : ℕ) : ℝ) ≤
        (4 * (c : ℝ) + 1) * Real.log ((m + n * w : ℕ) : ℝ) := by
      have hposM : (0 : ℝ) < ((m + Δ * (w + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m + Δ * (w + 1) by omega)
      have h1 := Real.log_le_log hposM (by exact_mod_cast hM_le :
        ((m + Δ * (w + 1) : ℕ) : ℝ) ≤ (((2 * c) * (m + n * w) : ℕ) : ℝ))
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (show 2 * c ≠ 0 by omega))
        (by exact_mod_cast (show m + n * w ≠ 0 by omega))] at h1
      linarith
    have hΔ_real : (Δ : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hΔ
    have ht1 : (Δ : ℝ) ^ 2 * Real.log 2 ≤ (4 * (c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ) ^ 2 := by
      have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      have hsq : (Δ : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_real 2).trans_eq (by ring)
      calc (Δ : ℝ) ^ 2 * Real.log 2
          ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * 1 :=
            mul_le_mul hsq log_two_le_one (Real.log_nonneg (by norm_num)) (by positivity)
        _ ≤ (4 * (c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ) ^ 2 := by nlinarith
    have ht2 : (Δ : ℝ) * (w : ℝ) * Real.log ((m + Δ * (w + 1) : ℕ) : ℝ) ≤
        (4 * (c : ℝ) ^ 2 + (c : ℝ)) *
          ((n : ℝ) * (w : ℝ) * Real.log ((m + n * w : ℕ) : ℝ)) := by
      have hdw : (Δ : ℝ) * (w : ℝ) ≤ (c : ℝ) * (n : ℝ) * (w : ℝ) :=
        mul_le_mul_of_nonneg_right hΔ_real (Nat.cast_nonneg w)
      have hlogM_nn : 0 ≤ Real.log ((m + Δ * (w + 1) : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + Δ * (w + 1) by omega))
      calc (Δ : ℝ) * (w : ℝ) * Real.log ((m + Δ * (w + 1) : ℕ) : ℝ)
          ≤ ((c : ℝ) * (n : ℝ) * (w : ℝ)) *
              ((4 * (c : ℝ) + 1) * Real.log ((m + n * w : ℕ) : ℝ)) :=
            mul_le_mul hdw hlogM hlogM_nn (by positivity)
        _ = (4 * (c : ℝ) ^ 2 + (c : ℝ)) *
              ((n : ℝ) * (w : ℝ) * Real.log ((m + n * w : ℕ) : ℝ)) := by ring
    linarith

/-- **Section 4.2 tableau CG cut-wave bound (`pseudoDim` form, `arxiv.tex` line 223)**:
for `1 ≤ m`, `1 ≤ w`, and `Δ ≤ c * n`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) \le
\lfloor 144 (4 c^2 + c) (n^2 + n w \log(m + n w)) \rfloor = O(n^2 + n w \log(m + n w))$. -/
theorem pseudoDim_tableauCGCutEngine_le {n m w c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (hΔ : Δ ≤ c * n)
    (tableauCuts : BCNode n → Finset (IPConstraint n))
    (hcard : ∀ q, (tableauCuts q).card ≤ m + Δ * (w + 1))
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim (treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((144 * (4 * (c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) * (w : ℝ) * Real.log ((m + n * w : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_tableauCGCutEngine hm hw hΔ tableauCuts hcard branchFn hbranch fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Uniform sample complexity guarantee for simplex-tableau CG cut waves (`arxiv.tex` line 223). -/
theorem isUniformSampleComplexity_tableauCGCutEngine {n m w c Δ : ℕ}
    [MeasurableSpace (BCNode n)] (hm : 1 ≤ m) (hw : 1 ≤ w) (hΔ : Δ ≤ c * n)
    (tableauCuts : BCNode n → Finset (IPConstraint n))
    (hcard : ∀ q, (tableauCuts q).card ≤ m + Δ * (w + 1))
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (hsep : HasCountablePointwiseDense
      (treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn) cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn)
      cost n₁ n₂ a₁ a₂ Δ, Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn)
      cost n₁ n₂ a₁ a₂ Δ, ∀ q : BCNode n, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      (treeCostClass (tableauCGCutEngine w tableauCuts branchFn fathomFn) cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((144 * (4 * (c : ℝ) ^ 2 + (c : ℝ))) *
          ((n : ℝ) ^ 2 + (n : ℝ) * (w : ℝ) * Real.log ((m + n * w : ℕ) : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_tableauCGCutEngine hm hw hΔ tableauCuts hcard branchFn hbranch fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

/-- Continuum `w`-round Chvátal–Gomory cut-wave B&C engine gated on the bounded-IP domain
`constraints.length ≤ K ∧ matrixL1Norm ≤ α ∧ rhsL1Norm ≤ β` (`arxiv.tex`, lines 225–226). -/
noncomputable def boundedArbCGCutEngine (n w K α β : ℕ)
    (branchFn : BCNode n → List (BCNode n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool) :
    TreeSearchEngine (BCNode n) (CGCutWave n) where
  actions _ u :=
    if u.curr.constraints.length ≤ K ∧ u.curr.matrixL1Norm ≤ α ∧ u.curr.rhsL1Norm ≤ β then
      (finite_realizableCGWaves w u.curr).toFinset
    else ∅
  children _ u wave := branchFn (u.curr.addConstraints wave)
  fathom := fathomFn

lemma boundedArbCGCutEngine_def (n w K α β : ℕ)
    (branchFn : BCNode n → List (BCNode n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool) :
    boundedArbCGCutEngine n w K α β branchFn fathomFn =
      ⟨fun _ u ↦
        if u.curr.constraints.length ≤ K ∧ u.curr.matrixL1Norm ≤ α ∧ u.curr.rhsL1Norm ≤ β then
          (finite_realizableCGWaves w u.curr).toFinset
        else ∅,
       fun _ u wave ↦ branchFn (u.curr.addConstraints wave), fathomFn⟩ := by
  show boundedArbCGCutEngine n w K α β branchFn fathomFn = _; rw [boundedArbCGCutEngine]

/-- On every node satisfying `constraints.length ≤ K`, `matrixL1Norm ≤ α`, and `rhsL1Norm ≤ β`,
`boundedArbCGCutEngine` has the exact same action set as uncapped `arbCGCutEngine`. -/
theorem boundedArbCGCutEngine_actions_eq {n w K α β : ℕ}
    (branchFn : BCNode n → List (BCNode n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (T : PartialTree (BCNode n)) (u : TreePath (BCNode n))
    (hK : u.curr.constraints.length ≤ K) (hA : u.curr.matrixL1Norm ≤ α)
    (hB : u.curr.rhsL1Norm ≤ β) :
    (boundedArbCGCutEngine n w K α β branchFn fathomFn).actions T u =
      (arbCGCutEngine w branchFn fathomFn).actions T u := by
  calc (boundedArbCGCutEngine n w K α β branchFn fathomFn).actions T u
      = if u.curr.constraints.length ≤ K ∧ u.curr.matrixL1Norm ≤ α ∧ u.curr.rhsL1Norm ≤ β then
          (finite_realizableCGWaves w u.curr).toFinset
        else ∅ := by rw [boundedArbCGCutEngine_def]
    _ = (arbCGCutEngine w branchFn fathomFn).actions T u := by
      simp [arbCGCutEngine_def, hK, hA, hB]

/-- `boundedArbCGCutEngine` is path-wise, satisfies the uniform Buck-arrangement domain bound
`(4 * 2 ^ w * α + 4 * 2 ^ w * β + 4 * n + 5) ^ (w * (K + w))`, and produces `≤ 2` children. -/
theorem boundedArbCGCutEngine_spec (n w K α β : ℕ)
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool) :
    let E := boundedArbCGCutEngine n w K α β branchFn fathomFn
    IsPathWiseEngine E ∧
      (∀ T u, (E.actions T u).card ≤
        (4 * 2 ^ w * α + 4 * 2 ^ w * β + 4 * n + 5) ^ (w * (K + w))) ∧
      (∀ T u wave, (E.children T u wave).length ≤ 2) := by
  intro E
  refine ⟨⟨fun _ _ _ ↦ by dsimp only [E]; rw [boundedArbCGCutEngine_def],
      fun _ _ _ _ ↦ by dsimp only [E]; rw [boundedArbCGCutEngine_def]⟩,
    fun _ u ↦ ?_, fun _ u wave ↦ ?_⟩
  · dsimp only [E]; rw [boundedArbCGCutEngine_def]; dsimp only
    split_ifs with h
    · exact card_realizableCGWaves_domain_le w h.2.1 h.2.2 h.1
    · simp
  · dsimp only [E]; rw [boundedArbCGCutEngine_def]
    exact hbranch (u.curr.addConstraints wave)

theorem hasPseudoDimLe_of_cgActionBound {n m w α β c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (E : TreeSearchEngine (BCNode n) (CGCutWave n)) (heng : IsPathWiseEngine E)
    (hb : ∀ T u, (E.actions T u).card ≤
      (4 * 2 ^ w * α + 4 * 2 ^ w * β + 4 * n + 5) ^ (w * ((m + Δ * (w + 1)) + w)))
    (hk : ∀ T u wave, (E.children T u wave).length ≤ 2)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe (treeCostClass E cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((3024 * (c : ℝ) ^ 2) *
        ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ)))) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
  · exact (hasPseudoDimLe_treeCostClass_zero_of_depth_zero _ cost n₁ n₂ a₁ a₂).mono_dim
      (Nat.zero_le _)
  · obtain ⟨hc1, hn1⟩ := pos_and_pos_of_pos_le_mul hΔ_pos hΔ
    let K := m + Δ * (w + 1)
    let Base := 4 * 2 ^ w * α + 4 * 2 ^ w * β + 4 * n + 5
    let b := Base ^ (w * (K + w))
    have hb1 : 1 ≤ b := Nat.one_le_pow _ Base (by dsimp only [Base]; omega)
    refine (hasPseudoDimLe_treeCostClass _ heng cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
      Δ 2 b (by decide) hb1 (fun T u a _ ↦ hk T u a) (fun T u _ ↦ hb T u)).mono_dim
      (Nat.floor_mono ?_)
    let S : ℕ := α + β + n
    have h2w : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hBase_le : Base ≤ S ^ (5 * w) := by
      have h1 : Base ≤ 2 ^ w * (4 * S + 5) := by
        dsimp only [Base, S]; nlinarith
      have h2 : 4 * S + 5 ≤ 2 ^ 3 * S := by dsimp only [S] at habn ⊢; omega
      have h3 : 2 ^ w * (4 * S + 5) ≤ 2 ^ (w + 3) * S := by
        calc 2 ^ w * (4 * S + 5) ≤ 2 ^ w * (2 ^ 3 * S) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ (w + 3) * S := by rw [pow_add]; ring
      have h4 : 2 ^ (w + 3) * S ≤ S ^ (w + 4) := by
        calc 2 ^ (w + 3) * S ≤ S ^ (w + 3) * S :=
              Nat.mul_le_mul_right S (Nat.pow_le_pow_left habn (w + 3))
          _ = S ^ (w + 4) := (pow_succ S (w + 3)).symm
      have h5 : S ^ (w + 4) ≤ S ^ (5 * w) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact h1.trans (h3.trans (h4.trans h5))
    have hexp_le : w * (K + w) ≤ 4 * c * n * m * w ^ 2 := by
      have hw1 : w + 1 ≤ 2 * w := by omega
      have hΔw : Δ * (w + 1) ≤ 2 * c * n * w := by
        calc Δ * (w + 1) ≤ (c * n) * (2 * w) := Nat.mul_le_mul hΔ hw1
          _ = 2 * c * n * w := by ring
      have hm_le : m ≤ c * n * m * w := by
        have hcnw : 1 ≤ c * n * w := Nat.mul_pos (Nat.mul_pos hc1 hn1) hw
        nlinarith
      have hw_le : w ≤ c * n * m * w := by
        have hcnm : 1 ≤ c * n * m := Nat.mul_pos (Nat.mul_pos hc1 hn1) hm
        nlinarith
      have h2cnw_le : 2 * c * n * w ≤ 2 * c * n * m * w := by nlinarith
      have hKw : K + w ≤ 4 * c * n * m * w := by dsimp only [K]; linarith
      calc w * (K + w) ≤ w * (4 * c * n * m * w) := Nat.mul_le_mul_left w hKw
        _ = 4 * c * n * m * w ^ 2 := by ring
    have hb_le : b ≤ S ^ (20 * c * n * m * w ^ 3) := by
      calc b = Base ^ (w * (K + w)) := rfl
        _ ≤ (S ^ (5 * w)) ^ (w * (K + w)) := Nat.pow_le_pow_left hBase_le _
        _ ≤ (S ^ (5 * w)) ^ (4 * c * n * m * w ^ 2) :=
            Nat.pow_le_pow_right (Nat.one_le_pow _ S (by omega)) hexp_le
        _ = S ^ (20 * c * n * m * w ^ 3) := by rw [← pow_mul]; ring_nf
    have hlog_b : Real.log (b : ℝ) ≤
        20 * (c : ℝ) * (n : ℝ) * (m : ℝ) * (w : ℝ) ^ 3 * Real.log (S : ℝ) := by
      have hpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
      have hle_r : (b : ℝ) ≤ ((S ^ (20 * c * n * m * w ^ 3) : ℕ) : ℝ) := by exact_mod_cast hb_le
      refine (Real.log_le_log hpos hle_r).trans_eq ?_
      rw [Nat.cast_pow, Real.log_pow]
      push_cast; ring
    have hΔ_real : (Δ : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hΔ
    have hlogS_nn : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S))
    have ht2 : (Δ : ℝ) * Real.log (b : ℝ) ≤
        20 * (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log (S : ℝ) := by
      have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb1)
      calc (Δ : ℝ) * Real.log (b : ℝ)
          ≤ ((c : ℝ) * (n : ℝ)) *
              (20 * (c : ℝ) * (n : ℝ) * (m : ℝ) * (w : ℝ) ^ 3 * Real.log (S : ℝ)) :=
            mul_le_mul hΔ_real hlog_b hlogb_nn (by positivity)
        _ = 20 * (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log (S : ℝ) := by ring
    have ht1 : (Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) ≤
        (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log (S : ℝ) := by
      have hsq : (Δ : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_real 2).trans_eq (by ring)
      have hwm1 : (1 : ℝ) ≤ (w : ℝ) ^ 3 * (m : ℝ) := by
        have hw_r : (1 : ℝ) ≤ w := by exact_mod_cast hw
        have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have hw3 : (1 : ℝ) ≤ (w : ℝ) ^ 3 := one_le_pow₀ hw_r
        nlinarith
      have hsq' : (Δ : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) := by
        have hcn_nn : 0 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
        calc (Δ : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * 1 := by linarith
          _ ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((w : ℝ) ^ 3 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hwm1 hcn_nn
          _ = (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) := by ring
      have hlog2_S : Real.log ((2 : ℕ) : ℝ) ≤ Real.log (S : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast habn)
      exact mul_le_mul hsq' hlog2_S (Real.log_nonneg (by norm_num)) (by positivity)
    dsimp only [S] at ht1 ht2 ⊢
    linarith

/-- **Section 4.2 continuum CG cut-wave bound (`HasPseudoDimLe` form, `arxiv.tex` lines 225–226)**:
for `K = m + Δ * (w + 1)` with `1 ≤ m`, `1 ≤ w`, `2 ≤ α + β + n`, and `Δ ≤ c * n`, tuning
arbitrary continuum `w`-round Chvátal–Gomory waves satisfies
`HasPseudoDimLe ... ⌊3024 * c^2 * (n^2 * w^3 * m * log(α + β + n))⌋₊ =
O(n^2 w^3 m log(α + β + n))`. -/
theorem hasPseudoDimLe_boundedArbCGCutEngine {n m w α β c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe
      (treeCostClass (boundedArbCGCutEngine n w (m + Δ * (w + 1)) α β branchFn fathomFn)
        cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((3024 * (c : ℝ) ^ 2) *
        ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ)))) := by
  obtain ⟨heng, hb, hk⟩ := boundedArbCGCutEngine_spec n w (m + Δ * (w + 1)) α β branchFn
    hbranch fathomFn
  exact hasPseudoDimLe_of_cgActionBound hm hw habn hΔ _ heng hb hk cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂

/-- **Section 4.2 continuum CG cut-wave bound (`pseudoDim` form, `arxiv.tex` lines 225–226)**:
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) \le
\lfloor 3024 c^2 n^2 w^3 m \log(\alpha + \beta + n) \rfloor =
O(n^2 w^3 m \log(\alpha + \beta + n))$. -/
theorem pseudoDim_boundedArbCGCutEngine_le {n m w α β c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim
      (treeCostClass (boundedArbCGCutEngine n w (m + Δ * (w + 1)) α β branchFn fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((3024 * (c : ℝ) ^ 2) *
        ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_boundedArbCGCutEngine hm hw habn hΔ branchFn hbranch fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Uniform sample complexity guarantee for continuum CG cut waves (`arxiv.tex` line 226). -/
theorem isUniformSampleComplexity_boundedArbCGCutEngine {n m w α β c Δ : ℕ}
    [MeasurableSpace (BCNode n)]
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (hsep : HasCountablePointwiseDense
      (treeCostClass (boundedArbCGCutEngine n w (m + Δ * (w + 1)) α β branchFn fathomFn)
        cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ treeCostClass (boundedArbCGCutEngine n w (m + Δ * (w + 1)) α β branchFn fathomFn)
      cost n₁ n₂ a₁ a₂ Δ, Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ treeCostClass (boundedArbCGCutEngine n w (m + Δ * (w + 1)) α β branchFn fathomFn)
      cost n₁ n₂ a₁ a₂ Δ, ∀ q : BCNode n, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      (treeCostClass (boundedArbCGCutEngine n w (m + Δ * (w + 1)) α β branchFn fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((3024 * (c : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_boundedArbCGCutEngine hm hw habn hΔ branchFn hbranch fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

lemma runTreeSearch_eq_of_actions_eq_on_iterates {Q A : Type*} [LinearOrder Q]
    [LinearOrder A] (E₁ E₂ : TreeSearchEngine Q A)
    (hch : E₁.children = E₂.children) (hfath : E₁.fathom = E₂.fathom)
    (n₁ n₂ : PartialTree Q → TreePath Q → ℝ)
    (a₁ a₂ : PartialTree Q → TreePath Q → A → ℝ)
    (lam mu : ℝ) (root : Q) (Δ : ℕ)
    (hact : ∀ t u,
      let T := (treeSearchStep E₂ n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton root)
      u ∈ T.unfathomedLeaves → u.depth ≠ Δ → E₁.actions T u = E₂.actions T u) :
    runTreeSearch E₁ n₁ n₂ a₁ a₂ lam mu root Δ =
      runTreeSearch E₂ n₁ n₂ a₁ a₂ lam mu root Δ := by
  have hiter : ∀ t : ℕ,
      (treeSearchStep E₁ n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton root) =
      (treeSearchStep E₂ n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton root) := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      set T := (treeSearchStep E₂ n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton root)
      rw [treeSearchStep_def, treeSearchStep_def]
      by_cases hU : T.unfathomedLeaves.Nonempty
      · rw [dite_eq_left_of_eq_true (h := eq_true hU), dite_eq_left_of_eq_true (h := eq_true hU)]
        dsimp only
        set u := selectLinearMax (n₁ T) (n₂ T) T.unfathomedLeaves hU lam
        have hu_mem : u ∈ T.unfathomedLeaves := selectLinearMax_mem _ _ _ hU lam
        rw [hfath]
        by_cases h1 : (decide (u.depth = Δ) || E₂.fathom T u none) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true h1), ite_eq_left_of_eq_true (h := eq_true h1)]
        · rw [ite_eq_right_of_eq_false (h := eq_false h1),
            ite_eq_right_of_eq_false (h := eq_false h1)]
          have hdep : u.depth ≠ Δ := fun hd ↦ h1 (by simp [hd])
          rw [hact t u hu_mem hdep, hch]
      · rw [dite_eq_right_of_eq_false (h := eq_false hU),
          dite_eq_right_of_eq_false (h := eq_false hU)]
  obtain ⟨t, ht⟩ := exists_iterate_eq_runTreeSearch E₂ n₁ n₂ a₁ a₂ lam mu root Δ
  have hemp2 : ((treeSearchStep E₂ n₁ n₂ a₁ a₂ lam mu Δ)^[t]
      (PartialTree.singleton root)).unfathomedLeaves = ∅ :=
    ht.symm ▸ unfathomedLeaves_runTreeSearch_eq_empty E₂ n₁ n₂ a₁ a₂ lam mu root Δ
  have hemp1 : ((treeSearchStep E₁ n₁ n₂ a₁ a₂ lam mu Δ)^[t]
      (PartialTree.singleton root)).unfathomedLeaves = ∅ := hiter t ▸ hemp2
  rw [runTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty E₁ n₁ n₂ a₁ a₂ lam mu root Δ t hemp1,
    ← ht, hiter t]

/-- Root-domain `HasPseudoDimLe` bound at depth `Δ = 1` for completely uncapped `arbCGCutEngine`
on `BoundedBCNode n m α β` (`1 ≤ n`, `1 ≤ m`, `1 ≤ w`, `2 ≤ α + β + n`). -/
theorem hasPseudoDimLe_arbCGCutEngine_rootDomain_depth_one {n m w α β : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n)
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (arbCGCutEngine w branchFn fathomFn) cost n₁ n₂ a₁ a₂ 1 :
        Set (BoundedBCNode n m α β → ℝ))
      (Nat.floor (3024 *
        ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ)))) := by
  let Ecap := boundedArbCGCutEngine n w (m + 1 * (w + 1)) α β branchFn fathomFn
  have heq_class :
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (arbCGCutEngine w branchFn fathomFn) cost n₁ n₂ a₁ a₂ 1 :
        Set (BoundedBCNode n m α β → ℝ)) =
      (fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) '' treeCostClass Ecap cost n₁ n₂ a₁ a₂ 1 := by
    have hrun : ∀ (q : BoundedBCNode n m α β) (lam mu : ℝ),
        runTreeSearch (arbCGCutEngine w branchFn fathomFn) n₁ n₂ a₁ a₂ lam mu q.1 1 =
        runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 1 := by
      intro q lam mu
      refine runTreeSearch_eq_of_actions_eq_on_iterates
        (arbCGCutEngine w branchFn fathomFn) Ecap
        (by dsimp only [Ecap]; rw [arbCGCutEngine_def, boundedArbCGCutEngine_def])
        (by dsimp only [Ecap]; rw [arbCGCutEngine_def, boundedArbCGCutEngine_def])
        n₁ n₂ a₁ a₂ lam mu q.1 1 fun t u hu hdep ↦ ?_
      set T := (treeSearchStep Ecap n₁ n₂ a₁ a₂ lam mu 1)^[t] (PartialTree.singleton q.1)
      have hu_nodes : u ∈ (runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 1).nodes :=
        iterate_nodes_subset_runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 1 t
          (T.unfathomedLeaves_subset_nodes hu)
      have hle1 : u.depth ≤ 1 := depth_le_of_mem_runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 1
        u hu_nodes
      have hd0 : u.depth = 0 := by omega
      have hroot : u.root = q.1 := eq_root_of_mem_runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 1
        hu_nodes
      have hu_eq : u = TreePath.rootOnly q.1 :=
        TreePath.ext hroot (List.length_eq_zero_iff.mp hd0)
      subst hu_eq
      exact (boundedArbCGCutEngine_actions_eq branchFn fathomFn T (TreePath.rootOnly q.1)
        (by simpa only [TreePath.curr_rootOnly] using q.2.1.trans (Nat.le_add_right _ _))
        (by simpa only [TreePath.curr_rootOnly] using q.2.2.1)
        (by simpa only [TreePath.curr_rootOnly] using q.2.2.2)).symm
    ext g; simp only [Set.mem_image, mem_treeCostClass_iff]
    constructor <;> rintro ⟨_, ⟨mu, hmu, lam, hlam, rfl⟩, rfl⟩ <;>
      refine ⟨_, ⟨mu, hmu, lam, hlam, rfl⟩, funext fun q ↦ congr_arg cost ?_⟩
    · exact (hrun q lam mu).symm
    · exact hrun q lam mu
  rw [heq_class]
  have h1 := hasPseudoDimLe_boundedArbCGCutEngine (c := 1) hm hw habn (by omega : 1 ≤ 1 * n)
    branchFn hbranch fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
  dsimp only [Ecap]
  simpa only [Nat.cast_one, one_pow, mul_one] using
    hasPseudoDimLe_image_comp_right (Subtype.val : BoundedBCNode n m α β → BCNode n) h1

/-- `pseudoDim` form of `hasPseudoDimLe_arbCGCutEngine_rootDomain_depth_one`. -/
theorem pseudoDim_arbCGCutEngine_rootDomain_depth_one_le {n m w α β : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n)
    (branchFn : BCNode n → List (BCNode n)) (hbranch : ∀ q, (branchFn q).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (arbCGCutEngine w branchFn fathomFn) cost n₁ n₂ a₁ a₂ 1 :
        Set (BoundedBCNode n m α β → ℝ)) ≤
      (Nat.floor (3024 *
        ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_arbCGCutEngine_rootDomain_depth_one hn hm hw habn branchFn hbranch fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Binary-branching continuum CG cut-wave B&C engine with **zero node-norm cap** and
**local-only cuts**: at each node `u`, it selects any `w`-round continuum CG cut wave
`wave ∈ realizableCGWaves w u.curr`, evaluates `fathomFn` and `branchVar (u.curr.addConstraints
wave)`, and forms children `u.curr.addConstraint (x_j ≤ 0)` and `u.curr.addConstraint (x_j ≥ 1)`
without inheriting `wave` into child subproblems (avoiding the $2^{w\Delta}$ norm growth of
`exists_inherited_cgWave_norm_growth`; see `inheritedArbCGCutEngine` for inherited cuts). -/
noncomputable def rootBranchedArbCGCutEngine {n : ℕ} (w : ℕ)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool) :
    TreeSearchEngine (BCNode n) (CGCutWave n) where
  actions _ u := (finite_realizableCGWaves w u.curr).toFinset
  children _ u wave :=
    match branchVar (u.curr.addConstraints wave) with
    | none => []
    | some j =>
        [u.curr.addConstraint ⟨Pi.single j 1, 0⟩,
         u.curr.addConstraint ⟨Pi.single j (-1), -1⟩]
  fathom := fathomFn

lemma rootBranchedArbCGCutEngine_def {n : ℕ} (w : ℕ)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool) :
    rootBranchedArbCGCutEngine w branchVar fathomFn =
      ⟨fun _ u ↦ (finite_realizableCGWaves w u.curr).toFinset,
       fun _ u wave ↦ match branchVar (u.curr.addConstraints wave) with
         | none => []
         | some j =>
             [u.curr.addConstraint ⟨Pi.single j 1, 0⟩,
              u.curr.addConstraint ⟨Pi.single j (-1), -1⟩],
       fathomFn⟩ := by
  show rootBranchedArbCGCutEngine w branchVar fathomFn = _
  rw [rootBranchedArbCGCutEngine]; rfl

/-- `rootBranchedArbCGCutEngine` is path-wise and produces at most `2` children per node. -/
theorem rootBranchedArbCGCutEngine_spec {n : ℕ} (w : ℕ)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool) :
    IsPathWiseEngine (rootBranchedArbCGCutEngine w branchVar fathomFn) ∧
      (∀ T u wave, ((rootBranchedArbCGCutEngine w branchVar fathomFn).children T u wave).length ≤
        2) := by
  refine ⟨⟨fun _ _ _ ↦ by rw [rootBranchedArbCGCutEngine_def],
      fun _ _ _ _ ↦ by rw [rootBranchedArbCGCutEngine_def]⟩, fun _ u wave ↦ ?_⟩
  rw [rootBranchedArbCGCutEngine_def]
  dsimp only
  cases branchVar (u.curr.addConstraints wave) <;> simp

private lemma sum_natAbs_pi_single_int {n : ℕ} (j : Fin n) (z : ℤ) :
    (∑ k : Fin n, ((Pi.single j z : Fin n → ℤ) k).natAbs) = z.natAbs := by
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k hk; simp [hk]

private lemma rootBranched_child_bounds {n w : ℕ}
    {branchVar : BCNode n → Option (Fin n)}
    {fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool}
    {T : PartialTree (BCNode n)} {u : TreePath (BCNode n)} {wave : CGCutWave n} {q' : BCNode n}
    (hq' : q' ∈ (rootBranchedArbCGCutEngine w branchVar fathomFn).children T u wave) :
    q'.constraints.length = u.curr.constraints.length + 1 ∧
      q'.matrixL1Norm = u.curr.matrixL1Norm + 1 ∧
      q'.rhsL1Norm ≤ u.curr.rhsL1Norm + 1 := by
  rw [rootBranchedArbCGCutEngine_def] at hq'
  dsimp only at hq'
  cases hbv : branchVar (u.curr.addConstraints wave) with
  | none => simp [hbv] at hq'
  | some j =>
    rw [hbv] at hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · refine ⟨BCNode.addConstraint_constraints_length u.curr _, ?_, ?_⟩
      · rw [BCNode.matrixL1Norm_addConstraint, sum_natAbs_pi_single_int]; rfl
      · rw [BCNode.rhsL1Norm_addConstraint]; dsimp only; omega
    · refine ⟨BCNode.addConstraint_constraints_length u.curr _, ?_, ?_⟩
      · rw [BCNode.matrixL1Norm_addConstraint, sum_natAbs_pi_single_int]; rfl
      · rw [BCNode.rhsL1Norm_addConstraint]; dsimp only; omega

/-- **Uncapped root-domain local-only continuum CG cut-wave bound (`HasPseudoDimLe` form,
`arxiv.tex` lines 225–226)**: on `BoundedBCNode n m α β`, for `1 ≤ m`, `1 ≤ w`, `2 ≤ α + β + n`,
and `Δ ≤ c * n`, `rootBranchedArbCGCutEngine` (zero node-norm cap, local-only cuts) satisfies
`HasPseudoDimLe ... ⌊3024 * c^2 * (4 * c + 1) * (n^2 * w^3 * m * log(α + β + n))⌋₊ =
O(n^2 w^3 m log(α + β + n))` solely from the root IP bounds `(m, α, β)`. -/
theorem hasPseudoDimLe_rootBranchedArbCGCutEngine {n m w α β c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    HasPseudoDimLe
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (rootBranchedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
        Set (BoundedBCNode n m α β → ℝ))
      (Nat.floor ((3024 * (c : ℝ) ^ 2 * (4 * (c : ℝ) + 1)) *
        ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ)))) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
  · refine (hasPseudoDimLe_image_comp_right (Subtype.val : BoundedBCNode n m α β → BCNode n)
      (hasPseudoDimLe_treeCostClass_zero_of_depth_zero _ cost n₁ n₂ a₁ a₂)).mono_dim
      (Nat.zero_le _)
  · obtain ⟨hc1, _⟩ := pos_and_pos_of_pos_le_mul hΔ_pos hΔ
    let E := rootBranchedArbCGCutEngine w branchVar fathomFn
    let K := m + Δ * (w + 1)
    let α' := α + c * n
    let β' := β + c * n
    let Ecap : TreeSearchEngine (BCNode n) (CGCutWave n) :=
      { actions := fun _ u ↦
          if u.curr.constraints.length ≤ K ∧ u.curr.matrixL1Norm ≤ α' ∧ u.curr.rhsL1Norm ≤ β' then
            (finite_realizableCGWaves w u.curr).toFinset
          else ∅
        children := E.children
        fathom := fathomFn }
    have hinv : ∀ (q : BCNode n) (lam mu : ℝ) (t : ℕ) (u : TreePath (BCNode n)),
        u ∈ ((treeSearchStep Ecap n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton q)).nodes →
        u.curr.constraints.length ≤ q.constraints.length + u.depth ∧
          u.curr.matrixL1Norm ≤ q.matrixL1Norm + u.depth ∧
          u.curr.rhsL1Norm ≤ q.rhsL1Norm + u.depth := by
      intro q lam mu t
      induction t with
      | zero =>
        intro u hu
        simp only [Function.iterate_zero, id_eq, PartialTree.singleton_nodes,
          Finset.mem_singleton] at hu
        subst hu
        simp
      | succ t ih =>
        intro v hv
        rw [Function.iterate_succ_apply'] at hv
        set T := (treeSearchStep Ecap n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton q)
        rcases treeSearchStep_cases Ecap n₁ n₂ a₁ a₂ lam mu Δ T with
          ⟨_, h⟩ | ⟨u₀, _, h⟩ | ⟨u₀, _, hA, _, _, _, _, h⟩
        · rw [h] at hv; exact ih v hv
        · rw [h, PartialTree.nodes_fathomNode] at hv; exact ih v hv
        · rw [h, PartialTree.mem_nodes_expandNode_iff] at hv
          rcases hv with hvT | ⟨hu₀, q', hq', rfl⟩
          · exact ih v hvT
          · obtain ⟨hc_u, ha_u, hb_u⟩ := ih u₀ hu₀
            dsimp only [Ecap, E] at hq'
            obtain ⟨hc_q, ha_q, hb_q⟩ := rootBranched_child_bounds hq'
            simp only [TreePath.curr_snoc, TreePath.depth_snoc]
            exact ⟨by omega, by omega, by omega⟩
    have heq_class :
        ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
          treeCostClass E cost n₁ n₂ a₁ a₂ Δ : Set (BoundedBCNode n m α β → ℝ)) =
        (fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) '' treeCostClass Ecap cost n₁ n₂ a₁ a₂ Δ := by
      have hrun : ∀ (q : BoundedBCNode n m α β) (lam mu : ℝ),
          runTreeSearch E n₁ n₂ a₁ a₂ lam mu q.1 Δ =
          runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 Δ := by
        intro q lam mu
        refine runTreeSearch_eq_of_actions_eq_on_iterates E Ecap rfl
          (by dsimp only [E]; rw [rootBranchedArbCGCutEngine_def]) n₁ n₂ a₁ a₂ lam mu q.1 Δ
          fun t u hu _ ↦ ?_
        set T := (treeSearchStep Ecap n₁ n₂ a₁ a₂ lam mu Δ)^[t] (PartialTree.singleton q.1)
        have hu_T : u ∈ T.nodes := T.unfathomedLeaves_subset_nodes hu
        have hu_run : u ∈ (runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 Δ).nodes :=
          iterate_nodes_subset_runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 Δ t hu_T
        have hdep_le : u.depth ≤ Δ :=
          depth_le_of_mem_runTreeSearch Ecap n₁ n₂ a₁ a₂ lam mu q.1 Δ u hu_run
        obtain ⟨hc_u, ha_u, hb_u⟩ := hinv q.1 lam mu t u hu_T
        have hΔ_K : Δ ≤ Δ * (w + 1) := Nat.le_mul_of_pos_right Δ (by omega)
        have hK_le : u.curr.constraints.length ≤ K := by dsimp only [K]; linarith [q.2.1]
        have hA_le : u.curr.matrixL1Norm ≤ α' := by dsimp only [α']; linarith [q.2.2.1]
        have hB_le : u.curr.rhsL1Norm ≤ β' := by dsimp only [β']; linarith [q.2.2.2]
        dsimp only [E, Ecap]
        rw [rootBranchedArbCGCutEngine_def]
        simp [hK_le, hA_le, hB_le]
      ext g; simp only [Set.mem_image, mem_treeCostClass_iff]
      constructor <;> rintro ⟨_, ⟨mu, hmu, lam, hlam, rfl⟩, rfl⟩ <;>
        refine ⟨_, ⟨mu, hmu, lam, hlam, rfl⟩, funext fun q ↦ congr_arg cost ?_⟩
      · exact (hrun q lam mu).symm
      · exact hrun q lam mu
    rw [heq_class]
    obtain ⟨hengE, hkE⟩ := rootBranchedArbCGCutEngine_spec w branchVar fathomFn
    have hengCap : IsPathWiseEngine Ecap := ⟨fun _ _ _ ↦ rfl, hengE.2⟩
    have hbCap : ∀ T u, (Ecap.actions T u).card ≤
        (4 * 2 ^ w * α' + 4 * 2 ^ w * β' + 4 * n + 5) ^ (w * (K + w)) := fun _ u ↦ by
      dsimp only [Ecap]
      split_ifs with h
      · exact card_realizableCGWaves_domain_le w h.2.1 h.2.2 h.1
      · simp
    have habn' : 2 ≤ α' + β' + n := by dsimp only [α', β']; omega
    have hcap := hasPseudoDimLe_of_cgActionBound hm hw habn' hΔ Ecap hengCap hbCap hkE
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂
    refine (hasPseudoDimLe_image_comp_right (Subtype.val : BoundedBCNode n m α β → BCNode n)
      hcap).mono_dim (Nat.floor_mono ?_)
    let S : ℕ := α + β + n
    let S' : ℕ := α' + β' + n
    have hS'_le : S' ≤ S ^ (4 * c + 1) := by
      have hnS : n ≤ S := by dsimp only [S]; omega
      have h1 : S' ≤ (2 * c + 1) * S := by dsimp only [S', S, α', β']; nlinarith
      have h2 : 2 * c + 1 ≤ 4 * c := by omega
      have h3 : 4 * c ≤ 2 ^ (4 * c) := (Nat.lt_two_pow_self (n := 4 * c)).le
      have h4 : 2 ^ (4 * c) ≤ S ^ (4 * c) := Nat.pow_le_pow_left habn (4 * c)
      calc S' ≤ (2 * c + 1) * S := h1
        _ ≤ S ^ (4 * c) * S := Nat.mul_le_mul_right S (h2.trans (h3.trans h4))
        _ = S ^ (4 * c + 1) := (pow_succ S (4 * c)).symm
    have hlogS' : Real.log (S' : ℝ) ≤ (4 * (c : ℝ) + 1) * Real.log (S : ℝ) := by
      have hpos : (0 : ℝ) < (S' : ℝ) := by exact_mod_cast (show 0 < S' by omega)
      refine (Real.log_le_log hpos
        (by exact_mod_cast hS'_le : (S' : ℝ) ≤ ((S ^ (4 * c + 1) : ℕ) : ℝ))).trans_eq ?_
      rw [Nat.cast_pow, Real.log_pow]
      push_cast; ring
    have hcoeff_nn : 0 ≤ (3024 * (c : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ)) := by
      positivity
    calc (3024 * (c : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log (S' : ℝ))
        = ((3024 * (c : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ))) *
            Real.log (S' : ℝ) := by
          ring
      _ ≤ ((3024 * (c : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ))) *
            ((4 * (c : ℝ) + 1) * Real.log (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogS' hcoeff_nn
      _ = (3024 * (c : ℝ) ^ 2 * (4 * (c : ℝ) + 1)) *
            ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log (S : ℝ)) := by ring

/-- **Uncapped root-domain local-only continuum CG cut-wave bound (`pseudoDim` form,
`arxiv.tex` lines 225–226)**: on `BoundedBCNode n m α β`,
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu, \lambda}\}) \le
\lfloor 3024 c^2 (4 c + 1) n^2 w^3 m \log(\alpha + \beta + n) \rfloor =
O(n^2 w^3 m \log(\alpha + \beta + n))$. -/
theorem pseudoDim_rootBranchedArbCGCutEngine_le {n m w α β c Δ : ℕ}
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂) :
    pseudoDim
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (rootBranchedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
        Set (BoundedBCNode n m α β → ℝ)) ≤
      (Nat.floor ((3024 * (c : ℝ) ^ 2 * (4 * (c : ℝ) + 1)) *
        ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_rootBranchedArbCGCutEngine hm hw habn hΔ branchVar fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Uniform sample complexity guarantee on `BoundedBCNode n m α β` for uncapped local-only
`rootBranchedArbCGCutEngine` (`arxiv.tex` line 226). -/
theorem isUniformSampleComplexity_rootBranchedArbCGCutEngine {n m w α β c Δ : ℕ}
    [MeasurableSpace (BoundedBCNode n m α β)]
    (hm : 1 ≤ m) (hw : 1 ≤ w) (habn : 2 ≤ α + β + n) (hΔ : Δ ≤ c * n)
    (branchVar : BCNode n → Option (Fin n))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) → Option (CGCutWave n) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : PartialTree (BCNode n) → TreePath (BCNode n) → CGCutWave n → ℝ)
    (ha₁ : IsPathWiseActionFn a₁) (ha₂ : IsPathWiseActionFn a₂)
    (hsep : HasCountablePointwiseDense
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (rootBranchedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
        Set (BoundedBCNode n m α β → ℝ)))
    (hmeas : ∀ f ∈ ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
      treeCostClass (rootBranchedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
      Set (BoundedBCNode n m α β → ℝ)), Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
      treeCostClass (rootBranchedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
      Set (BoundedBCNode n m α β → ℝ)), ∀ q : BoundedBCNode n m α β, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      ((fun f : BCNode n → ℝ ↦ f ∘ Subtype.val) ''
        treeCostClass (rootBranchedArbCGCutEngine w branchVar fathomFn) cost n₁ n₂ a₁ a₂ Δ :
        Set (BoundedBCNode n m α β → ℝ)) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((3024 * (c : ℝ) ^ 2 * (4 * (c : ℝ) + 1)) *
          ((n : ℝ) ^ 2 * (w : ℝ) ^ 3 * (m : ℝ) * Real.log ((α + β + n : ℕ) : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_rootBranchedArbCGCutEngine hm hw habn hΔ branchVar fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

end Papers.arxiv_2111_11207
