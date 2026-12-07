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

public import Papers.arxiv_2111_11207.BranchCutBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Branching, Cutting-Plane, and Node-Selection Bounds for Branch-and-Cut

Formalization under standard Lean axioms of Section 4.3, Theorem 4.2 (lines 346–353) of Balcan,
Prasad, Sandholm, and Vitercik, *Improved Sample Complexity Bounds for Branch-and-Cut*
(`arXiv:2111.11207v2`), establishing pseudo-dimension and distribution-free uniform sample
complexity bounds when branching, cutting-plane selection, and node selection are tuned
simultaneously via `d = 2` multi-action tree search (`bcMultiEngine` and
`bcWaveDisjunctionMultiEngine`), together with a non-degenerate 2-variable integer-programming
witness:

- **Section 4.3 — Theorem 4.2 (`Pdim = O(n^2 + n log(b₁ + b₂))`)**:
  `hasPseudoDimLe_bcMultiEngine_depth`, `pseudoDim_bcMultiEngine_depth_le`,
  `hasPseudoDimLe_bcMultiEngine`, `pseudoDim_bcMultiEngine_le`,
  `hasPseudoDimLe_bcWaveDisjunctionMultiEngine`, `pseudoDim_bcWaveDisjunctionMultiEngine_le`,
  `isUniformSampleComplexity_bcMultiEngine`,
  `isUniformSampleComplexity_bcWaveDisjunctionMultiEngine`,
  `hasPseudoDimLe_bcBoundedDisjTableauCGMultiEngine`, and
  `pseudoDim_bcBoundedDisjTableauCGMultiEngine_le`.
- **Post-cut LP-relaxation fathoming and intended-domain B&C witness**:
  `bcPostCutNode`, `bcPostCutFathom`, `bcPostCutFathom_eq_true_iff`, and
  `exists_nontrivial_branchAndCutBounds_witness`.

## Source correspondence

- `arxiv.tex`, Section 4.0 (line 192): `bcPostCutNode`,
  `bcPostCutFathom`, `bcPostCutFathom_eq_true_iff`.
- `arxiv.tex`, Section 4.3, Theorem 4.2 (lines 346–352):
  `hasPseudoDimLe_bcMultiEngine_depth`, `pseudoDim_bcMultiEngine_depth_le`,
  `hasPseudoDimLe_bcMultiEngine`, `pseudoDim_bcMultiEngine_le`,
  `hasPseudoDimLe_bcWaveDisjunctionMultiEngine`, `pseudoDim_bcWaveDisjunctionMultiEngine_le`,
  `isUniformSampleComplexity_bcMultiEngine`,
  `isUniformSampleComplexity_bcWaveDisjunctionMultiEngine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_11207

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Matrix ProbabilityTheory

/-! ### 1. Section 4.3: Simultaneous Branching, Cutting Planes, and Node Selection (Theorem 4.2) -/

private lemma log_two_le_one_aux : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
  have hle : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa [Real.log_exp] using Real.log_le_log zero_lt_two hle

/-- Exact depth-`Δ` `HasPseudoDimLe` bound for simultaneous `d = 2` branch-and-cut tuning
(`bcMultiEngine`, `1 ≤ b₁ + b₂`), derived from Theorem B.2 (`hasPseudoDimLe_multiTreeCostClass`
at `d = 2`, `d₀ = 2`, `k = 2`, `b = b₁ + b₂`). -/
theorem hasPseudoDimLe_bcMultiEngine_depth {n b₁ b₂ Δ : ℕ} {B C : Type*}
    [LinearOrder B] [LinearOrder C] (hb : 1 ≤ b₁ + b₂)
    (branchActions : TreePath (BCNode n) → Finset B)
    (hbranch_card : ∀ u, (branchActions u).card ≤ b₁)
    (cutActions : TreePath (BCNode n) → Finset C)
    (hcut_card : ∀ u, (cutActions u).card ≤ b₂)
    (applyCut : BCNode n → C → BCNode n)
    (applyBranch : BCNode n → B → List (BCNode n))
    (hchildren : ∀ q b, (applyBranch q b).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction B C) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) → BCCombinedAction B C → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i)) :
    HasPseudoDimLe
      (multiTreeCostClass (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn)
        cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor (480 * ((Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) +
        (Δ : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ)))) := by
  obtain ⟨heng, _, _, hunif, _, hch⟩ :=
    bcMultiEngine_spec branchActions hbranch_card cutActions hcut_card
      applyCut applyBranch hchildren fathomFn
  refine (hasPseudoDimLe_multiTreeCostClass (d₀ := 2) (by decide) le_rfl
    (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn) heng cost
    n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂ Δ 2 (b₁ + b₂) (by decide) hb
    (fun T u a _ ↦ hch T u a) (fun i T u _ ↦ hunif i T u)).mono_dim ?_
  refine le_of_eq (congr_arg Nat.floor ?_)
  norm_num
  ring

/-- `pseudoDim` form of `hasPseudoDimLe_bcMultiEngine_depth`. -/
theorem pseudoDim_bcMultiEngine_depth_le {n b₁ b₂ Δ : ℕ} {B C : Type*}
    [LinearOrder B] [LinearOrder C] (hb : 1 ≤ b₁ + b₂)
    (branchActions : TreePath (BCNode n) → Finset B)
    (hbranch_card : ∀ u, (branchActions u).card ≤ b₁)
    (cutActions : TreePath (BCNode n) → Finset C)
    (hcut_card : ∀ u, (cutActions u).card ≤ b₂)
    (applyCut : BCNode n → C → BCNode n)
    (applyBranch : BCNode n → B → List (BCNode n))
    (hchildren : ∀ q b, (applyBranch q b).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction B C) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) → BCCombinedAction B C → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i)) :
    pseudoDim
      (multiTreeCostClass (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor (480 * ((Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) +
        (Δ : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_bcMultiEngine_depth hb branchActions hbranch_card cutActions hcut_card
      applyCut applyBranch hchildren fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- **Theorem 4.2 (`arxiv.tex`, Section 4.3, lines 348–352) — `HasPseudoDimLe` form**:
when branching (`|actions₁| ≤ b₁`), cutting-plane selection (`|actions₂| ≤ b₂`), and node selection
are tuned simultaneously with `1 ≤ b₁ + b₂` and `Δ ≤ c * n` (`Δ = O(n)`), the parameterized
cost class `{cost_{μ₁, μ₂, λ}}` satisfies
`HasPseudoDimLe ... ⌊480 * (c^2 + c) * (n^2 + n * log(b₁ + b₂))⌋₊ = O(n^2 + n log(b₁ + b₂))`. -/
theorem hasPseudoDimLe_bcMultiEngine {n b₁ b₂ c Δ : ℕ} {B C : Type*}
    [LinearOrder B] [LinearOrder C] (hb : 1 ≤ b₁ + b₂) (hΔ : Δ ≤ c * n)
    (branchActions : TreePath (BCNode n) → Finset B)
    (hbranch_card : ∀ u, (branchActions u).card ≤ b₁)
    (cutActions : TreePath (BCNode n) → Finset C)
    (hcut_card : ∀ u, (cutActions u).card ≤ b₂)
    (applyCut : BCNode n → C → BCNode n)
    (applyBranch : BCNode n → B → List (BCNode n))
    (hchildren : ∀ q b, (applyBranch q b).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction B C) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) → BCCombinedAction B C → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i)) :
    HasPseudoDimLe
      (multiTreeCostClass (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn)
        cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((480 * ((c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ)))) := by
  refine (hasPseudoDimLe_bcMultiEngine_depth hb branchActions hbranch_card cutActions hcut_card
    applyCut applyBranch hchildren fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂).mono_dim
    (Nat.floor_mono ?_)
  have hc_nn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hΔ_real : (Δ : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hΔ
  have hlogb_nn : 0 ≤ Real.log ((b₁ + b₂ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hb)
  have ht1 : (Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) ≤ ((c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ) ^ 2 := by
    have hsq : (Δ : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_real 2).trans_eq (by ring)
    calc (Δ : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ)
        ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 * 1 :=
          mul_le_mul hsq log_two_le_one_aux (Real.log_nonneg (by norm_num)) (by positivity)
      _ ≤ ((c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ) ^ 2 := by nlinarith
  have ht2 : (Δ : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ) ≤
      ((c : ℝ) ^ 2 + (c : ℝ)) * ((n : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ)) := by
    have hc_le : (c : ℝ) * (n : ℝ) ≤ ((c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ) := by nlinarith
    calc (Δ : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ)
        ≤ ((c : ℝ) * (n : ℝ)) * Real.log ((b₁ + b₂ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hΔ_real hlogb_nn
      _ ≤ (((c : ℝ) ^ 2 + (c : ℝ)) * (n : ℝ)) * Real.log ((b₁ + b₂ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le hlogb_nn
      _ = ((c : ℝ) ^ 2 + (c : ℝ)) * ((n : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ)) := by ring
  linarith

/-- **Theorem 4.2 (`arxiv.tex`, Section 4.3, lines 348–352) — `pseudoDim` form**:
for `1 ≤ b₁ + b₂` and `Δ ≤ c * n` (`Δ = O(n)`),
$\mathrm{Pdim}(\{\mathrm{cost}_{\mu_1, \mu_2, \lambda}\}) \le
\lfloor 480 (c^2 + c) (n^2 + n \log(b_1 + b_2)) \rfloor = O(n^2 + n \log(b_1 + b_2))$. -/
theorem pseudoDim_bcMultiEngine_le {n b₁ b₂ c Δ : ℕ} {B C : Type*}
    [LinearOrder B] [LinearOrder C] (hb : 1 ≤ b₁ + b₂) (hΔ : Δ ≤ c * n)
    (branchActions : TreePath (BCNode n) → Finset B)
    (hbranch_card : ∀ u, (branchActions u).card ≤ b₁)
    (cutActions : TreePath (BCNode n) → Finset C)
    (hcut_card : ∀ u, (cutActions u).card ≤ b₂)
    (applyCut : BCNode n → C → BCNode n)
    (applyBranch : BCNode n → B → List (BCNode n))
    (hchildren : ∀ q b, (applyBranch q b).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction B C) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) → BCCombinedAction B C → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i)) :
    pseudoDim
      (multiTreeCostClass (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((480 * ((c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_bcMultiEngine hb hΔ branchActions hbranch_card cutActions hcut_card
      applyCut applyBranch hchildren fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- Concrete Theorem 4.2 `HasPseudoDimLe` instantiation on `bcWaveDisjunctionMultiEngine`
(simultaneous integer split disjunctions `IPDisjunction n` and cutting-plane waves
`CGCutWave n`). -/
theorem hasPseudoDimLe_bcWaveDisjunctionMultiEngine {n b₁ b₂ c Δ : ℕ}
    (hb : 1 ≤ b₁ + b₂) (hΔ : Δ ≤ c * n)
    (disjunctions : TreePath (BCNode n) → Finset (IPDisjunction n))
    (hdisj : ∀ u, (disjunctions u).card ≤ b₁)
    (cutWaves : TreePath (BCNode n) → Finset (CGCutWave n))
    (hwaves : ∀ u, (cutWaves u).card ≤ b₂)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction (IPDisjunction n) (CGCutWave n)) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) →
      BCCombinedAction (IPDisjunction n) (CGCutWave n) → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i)) :
    HasPseudoDimLe
      (multiTreeCostClass (bcWaveDisjunctionMultiEngine disjunctions cutWaves fathomFn)
        cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((480 * ((c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ)))) := by
  rw [bcWaveDisjunctionMultiEngine_def]
  have hEq :
      bcMultiEngine disjunctions cutWaves BCNode.addConstraints
        (fun q d ↦ [q.addConstraint d.leftConstraint, q.addConstraint d.rightConstraint])
        fathomFn =
      @bcMultiEngine n (IPDisjunction n) (CGCutWave n) LinearOrder.toDecidableEq
        LinearOrder.toDecidableEq disjunctions cutWaves BCNode.addConstraints
        (fun q d ↦ [q.addConstraint d.leftConstraint, q.addConstraint d.rightConstraint])
        fathomFn := by
    congr; exact Subsingleton.elim _ _
  rw [hEq]
  exact hasPseudoDimLe_bcMultiEngine hb hΔ disjunctions hdisj cutWaves hwaves BCNode.addConstraints
    (fun q d ↦ [q.addConstraint d.leftConstraint, q.addConstraint d.rightConstraint])
    (fun _ _ ↦ by simp) fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂

/-- `pseudoDim` form of `hasPseudoDimLe_bcWaveDisjunctionMultiEngine`. -/
theorem pseudoDim_bcWaveDisjunctionMultiEngine_le {n b₁ b₂ c Δ : ℕ}
    (hb : 1 ≤ b₁ + b₂) (hΔ : Δ ≤ c * n)
    (disjunctions : TreePath (BCNode n) → Finset (IPDisjunction n))
    (hdisj : ∀ u, (disjunctions u).card ≤ b₁)
    (cutWaves : TreePath (BCNode n) → Finset (CGCutWave n))
    (hwaves : ∀ u, (cutWaves u).card ≤ b₂)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction (IPDisjunction n) (CGCutWave n)) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) →
      BCCombinedAction (IPDisjunction n) (CGCutWave n) → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i)) :
    pseudoDim
      (multiTreeCostClass (bcWaveDisjunctionMultiEngine disjunctions cutWaves fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((480 * ((c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_bcWaveDisjunctionMultiEngine hb hΔ disjunctions hdisj cutWaves hwaves
      fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-- End-to-end uniform sample complexity bound for simultaneous branch-and-cut (`bcMultiEngine`,
Section 4.3, Theorem 4.2). -/
theorem isUniformSampleComplexity_bcMultiEngine {n b₁ b₂ c Δ : ℕ} {B C : Type*}
    [MeasurableSpace (BCNode n)] [LinearOrder B] [LinearOrder C]
    (hb : 1 ≤ b₁ + b₂) (hΔ : Δ ≤ c * n)
    (branchActions : TreePath (BCNode n) → Finset B)
    (hbranch_card : ∀ u, (branchActions u).card ≤ b₁)
    (cutActions : TreePath (BCNode n) → Finset C)
    (hcut_card : ∀ u, (cutActions u).card ≤ b₂)
    (applyCut : BCNode n → C → BCNode n)
    (applyBranch : BCNode n → B → List (BCNode n))
    (hchildren : ∀ q b, (applyBranch q b).length ≤ 2)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction B C) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) → BCCombinedAction B C → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (hsep : HasCountablePointwiseDense
      (multiTreeCostClass (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn)
        cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ multiTreeCostClass
      (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ multiTreeCostClass
      (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      ∀ q : BCNode n, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      (multiTreeCostClass (bcMultiEngine branchActions cutActions applyCut applyBranch fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((480 * ((c : ℝ) ^ 2 + (c : ℝ))) *
          ((n : ℝ) ^ 2 + (n : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_bcMultiEngine hb hΔ branchActions hbranch_card cutActions hcut_card
      applyCut applyBranch hchildren fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

/-- Uniform sample complexity specialization for `bcWaveDisjunctionMultiEngine`. -/
theorem isUniformSampleComplexity_bcWaveDisjunctionMultiEngine {n b₁ b₂ c Δ : ℕ}
    [MeasurableSpace (BCNode n)] (hb : 1 ≤ b₁ + b₂) (hΔ : Δ ≤ c * n)
    (disjunctions : TreePath (BCNode n) → Finset (IPDisjunction n))
    (hdisj : ∀ u, (disjunctions u).card ≤ b₁)
    (cutWaves : TreePath (BCNode n) → Finset (CGCutWave n))
    (hwaves : ∀ u, (cutWaves u).card ≤ b₂)
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction (IPDisjunction n) (CGCutWave n)) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) →
      BCCombinedAction (IPDisjunction n) (CGCutWave n) → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i))
    (hsep : HasCountablePointwiseDense
      (multiTreeCostClass (bcWaveDisjunctionMultiEngine disjunctions cutWaves fathomFn)
        cost n₁ n₂ a₁ a₂ Δ))
    (hmeas : ∀ f ∈ multiTreeCostClass
      (bcWaveDisjunctionMultiEngine disjunctions cutWaves fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      Measurable f)
    {H ε δ : ℝ} (hH : 0 < H)
    (hbdd : ∀ f ∈ multiTreeCostClass
      (bcWaveDisjunctionMultiEngine disjunctions cutWaves fathomFn) cost n₁ n₂ a₁ a₂ Δ,
      ∀ q : BCNode n, |f q| ≤ H)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsUniformSampleComplexity
      (multiTreeCostClass (bcWaveDisjunctionMultiEngine disjunctions cutWaves fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ε δ
      (uniformSampleBound H ε δ
        (Nat.floor ((480 * ((c : ℝ) ^ 2 + (c : ℝ))) *
          ((n : ℝ) ^ 2 + (n : ℝ) * Real.log ((b₁ + b₂ : ℕ) : ℝ))))) :=
  isUniformSampleComplexity_uniformSampleBound
    (hasPseudoDimLe_bcWaveDisjunctionMultiEngine hb hΔ disjunctions hdisj cutWaves hwaves
      fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)
    hsep hmeas hH hbdd hε hδ0 hδ1

/-- Simultaneous instantiation of Theorem 4.2 combining bounded split disjunctions
`boundedDisjunctions n C₀` (`b₁ = (2 * C₀ + 1) ^ (n + 1)`) and simplex-tableau CG cut waves
`tableauCGWaves w tableauCuts` (`b₂ = (m + Δ * (w + 1)) ^ w`). -/
theorem hasPseudoDimLe_bcBoundedDisjTableauCGMultiEngine {n m w C₀ c Δ : ℕ}
    (hΔ : Δ ≤ c * n)
    (tableauCuts : BCNode n → Finset (IPConstraint n))
    (hcard : ∀ q, (tableauCuts q).card ≤ m + Δ * (w + 1))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction (IPDisjunction n) (CGCutWave n)) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) →
      BCCombinedAction (IPDisjunction n) (CGCutWave n) → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i)) :
    HasPseudoDimLe
      (multiTreeCostClass
        (bcWaveDisjunctionMultiEngine (fun _ ↦ boundedDisjunctions n C₀)
          (fun u ↦ tableauCGWaves w tableauCuts u.curr) fathomFn)
        cost n₁ n₂ a₁ a₂ Δ)
      (Nat.floor ((480 * ((c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) *
          Real.log (((2 * C₀ + 1) ^ (n + 1) + (m + Δ * (w + 1)) ^ w : ℕ) : ℝ)))) := by
  have hb1 : 1 ≤ (2 * C₀ + 1) ^ (n + 1) := Nat.one_le_pow (n + 1) (2 * C₀ + 1) (by omega)
  exact hasPseudoDimLe_bcWaveDisjunctionMultiEngine (by omega) hΔ
    (fun _ ↦ boundedDisjunctions n C₀) (fun _ ↦ card_boundedDisjunctions_le n C₀)
    (fun u ↦ tableauCGWaves w tableauCuts u.curr) (fun u ↦ card_tableauCGWaves_le (hcard u.curr))
    fathomFn cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂

/-- `pseudoDim` form of `hasPseudoDimLe_bcBoundedDisjTableauCGMultiEngine`. -/
theorem pseudoDim_bcBoundedDisjTableauCGMultiEngine_le {n m w C₀ c Δ : ℕ}
    (hΔ : Δ ≤ c * n)
    (tableauCuts : BCNode n → Finset (IPConstraint n))
    (hcard : ∀ q, (tableauCuts q).card ≤ m + Δ * (w + 1))
    (fathomFn : PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction (IPDisjunction n) (CGCutWave n)) → Bool)
    (cost : PartialTree (BCNode n) → ℝ)
    (n₁ n₂ : PartialTree (BCNode n) → TreePath (BCNode n) → ℝ)
    (hn₁ : IsPathWiseLeafFn n₁) (hn₂ : IsPathWiseLeafFn n₂)
    (a₁ a₂ : Fin 2 → PartialTree (BCNode n) → TreePath (BCNode n) →
      BCCombinedAction (IPDisjunction n) (CGCutWave n) → ℝ)
    (ha₁ : ∀ i, IsPathWiseActionFn (a₁ i)) (ha₂ : ∀ i, IsPathWiseActionFn (a₂ i)) :
    pseudoDim
      (multiTreeCostClass
        (bcWaveDisjunctionMultiEngine (fun _ ↦ boundedDisjunctions n C₀)
          (fun u ↦ tableauCGWaves w tableauCuts u.curr) fathomFn)
        cost n₁ n₂ a₁ a₂ Δ) ≤
      (Nat.floor ((480 * ((c : ℝ) ^ 2 + (c : ℝ))) *
        ((n : ℝ) ^ 2 + (n : ℝ) *
          Real.log (((2 * C₀ + 1) ^ (n + 1) + (m + Δ * (w + 1)) ^ w : ℕ) : ℝ))) : ℕ∞) :=
  pseudoDim_le_iff_hasPseudoDimLe.mpr
    (hasPseudoDimLe_bcBoundedDisjTableauCGMultiEngine hΔ tableauCuts hcard fathomFn
      cost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂)

/-! ### 2. Post-Cut LP-Relaxation Fathoming and Intended-Domain 2D B&C Witness -/

/-- Subproblem IP at node `u` after applying the cutting-plane wave component (if any) of a
combined action `oa : Option (Fin 2 → BCCombinedAction B (CGCutWave n))` (`arxiv.tex` line 192). -/
def bcPostCutNode {n : ℕ} {B : Type*} (u : TreePath (BCNode n))
    (oa : Option (Fin 2 → BCCombinedAction B (CGCutWave n))) : BCNode n :=
  match oa with
  | none => u.curr
  | some a =>
      match ofLex (a 1) with
      | Sum.inr wave => u.curr.addConstraints wave
      | Sum.inl _ => u.curr

lemma bcPostCutNode_def {n : ℕ} {B : Type*} (u : TreePath (BCNode n))
    (oa : Option (Fin 2 → BCCombinedAction B (CGCutWave n))) :
    bcPostCutNode u oa =
      match oa with
      | none => u.curr
      | some a =>
          match ofLex (a 1) with
          | Sum.inr wave => u.curr.addConstraints wave
          | Sum.inl _ => u.curr := by
  cases u; unfold bcPostCutNode; rfl

@[simp, grind =] theorem bcPostCutNode_none {n : ℕ} {B : Type*} (u : TreePath (BCNode n)) :
    bcPostCutNode (B := B) u none = u.curr := by
  rw [bcPostCutNode_def]

theorem bcPostCutNode_some_inr {n : ℕ} {B : Type*} (u : TreePath (BCNode n))
    (a : Fin 2 → BCCombinedAction B (CGCutWave n)) (wave : CGCutWave n)
    (ha : ofLex (a 1) = Sum.inr wave) :
    bcPostCutNode u (some a) = u.curr.addConstraints wave := by
  rw [bcPostCutNode_def u (some a)]; dsimp only; rw [ha]

/-- Post-action LP-relaxation fathoming rule (`arxiv.tex` Section 4.0, line 192): fathoms node `u`
after applying action `oa` iff the post-cut LP relaxation `(bcPostCutNode u oa).polyhedron` is
infeasible, admits an integral LP optimal solution, or is bounded above on its LP relaxation by an
integral LP-relaxation optimum already found at a fathomed node `v ∈ T.fathomed`. -/
noncomputable def bcPostCutFathom {n : ℕ} {B : Type*} :
    PartialTree (BCNode n) → TreePath (BCNode n) →
      Option (Fin 2 → BCCombinedAction B (CGCutWave n)) → Bool :=
  let _ := Classical.propDecidable
  fun T u oa ↦
    let q := bcPostCutNode u oa
    decide (¬ q.polyhedron.Nonempty ∨
      (∃ x ∈ q.polyhedron, IsMaxOn (fun y ↦ q.obj ⬝ᵥ y) q.polyhedron x ∧
        x ∈ intPoints (Fin n)) ∨
      (∃ v ∈ T.fathomed, ∃ z ∈ v.curr.polyhedron,
        IsMaxOn (fun y ↦ v.curr.obj ⬝ᵥ y) v.curr.polyhedron z ∧ z ∈ intPoints (Fin n) ∧
        ∀ y ∈ q.polyhedron, q.obj ⬝ᵥ y ≤ v.curr.obj ⬝ᵥ z))

lemma bcPostCutFathom_def {n : ℕ} {B : Type*} (T : PartialTree (BCNode n))
    (u : TreePath (BCNode n)) (oa : Option (Fin 2 → BCCombinedAction B (CGCutWave n))) :
    bcPostCutFathom T u oa =
      let _ := Classical.propDecidable
      let q := bcPostCutNode u oa
      decide (¬ q.polyhedron.Nonempty ∨
        (∃ x ∈ q.polyhedron, IsMaxOn (fun y ↦ q.obj ⬝ᵥ y) q.polyhedron x ∧
          x ∈ intPoints (Fin n)) ∨
        (∃ v ∈ T.fathomed, ∃ z ∈ v.curr.polyhedron,
          IsMaxOn (fun y ↦ v.curr.obj ⬝ᵥ y) v.curr.polyhedron z ∧ z ∈ intPoints (Fin n) ∧
          ∀ y ∈ q.polyhedron, q.obj ⬝ᵥ y ≤ v.curr.obj ⬝ᵥ z)) := by
  rw [bcPostCutFathom]

@[grind =] theorem bcPostCutFathom_eq_true_iff {n : ℕ} {B : Type*}
    (T : PartialTree (BCNode n)) (u : TreePath (BCNode n))
    (oa : Option (Fin 2 → BCCombinedAction B (CGCutWave n))) :
    bcPostCutFathom T u oa = true ↔
      let q := bcPostCutNode u oa
      ¬ q.polyhedron.Nonempty ∨
        (∃ x ∈ q.polyhedron, IsMaxOn (fun y ↦ q.obj ⬝ᵥ y) q.polyhedron x ∧
          x ∈ intPoints (Fin n)) ∨
        (∃ v ∈ T.fathomed, ∃ z ∈ v.curr.polyhedron,
          IsMaxOn (fun y ↦ v.curr.obj ⬝ᵥ y) v.curr.polyhedron z ∧ z ∈ intPoints (Fin n) ∧
          ∀ y ∈ q.polyhedron, q.obj ⬝ᵥ y ≤ v.curr.obj ⬝ᵥ z) := by
  let _ := Classical.propDecidable
  rw [bcPostCutFathom_def]
  dsimp only
  exact decide_eq_true_iff

/-- **Non-degenerate intended-domain witness for Section 4.3 (`Theorem 4.2`)**:
on `BCNode 2` with the concrete 2-variable integer program
`q₀ = max { x₀ + x₁ : 2 x₀ + 2 x₁ ≤ 1, x ≥ 0 }`, `bcWaveDisjunctionMultiEngine` equipped with
`bcPostCutFathom` and `treeSizeCost` at depth `Δ = 2` (`c = 1`, `n = 2`, `b₁ = 2`, `b₂ = 2`):
1. `q₀` has fractional LP solution `(1 / 2, 0)` and integer feasible set `{0}`;
2. Selecting the Chvátal–Gomory cut `x₀ + x₁ ≤ 0` (`mu = ![0, 1]`) tightens the root LP relaxation
   to `{0}` and fathoms immediately (`treeSizeCost = 1`);
3. Selecting the empty wave `[]` (`mu = ![0, 0]`) leaves the root LP relaxation strictly fractional
   so `bcPostCutFathom` returns `false` and branching expands the root (`3 ≤ treeSizeCost`);
4. Consequently `multiTreeCostClass` pseudo-shatters `![q₀]` at threshold `![2]`, establishing
   `1 ≤ pseudoDim ≤ ⌊480 * (1^2 + 1) * (2^2 + 2 * log 4)⌋₊`. -/
theorem exists_nontrivial_branchAndCutBounds_witness :
    ∃ (q₀ : BCNode 2)
      (disjunctions : TreePath (BCNode 2) → Finset (IPDisjunction 2))
      (cutWaves : TreePath (BCNode 2) → Finset (CGCutWave 2))
      (n₁ n₂ : PartialTree (BCNode 2) → TreePath (BCNode 2) → ℝ)
      (a₁ a₂ : Fin 2 → PartialTree (BCNode 2) → TreePath (BCNode 2) →
        BCCombinedAction (IPDisjunction 2) (CGCutWave 2) → ℝ),
      let E := bcWaveDisjunctionMultiEngine disjunctions cutWaves bcPostCutFathom
      let ℱ := multiTreeCostClass E treeSizeCost n₁ n₂ a₁ a₂ 2
      (![1 / 2, 0] : Fin 2 → ℝ) ∈ q₀.polyhedron ∧
      q₀.feasibleIntPoints = {0} ∧
      (∀ u, (disjunctions u).card ≤ 2) ∧
      (∀ u, (cutWaves u).card ≤ 2) ∧
      IsPathWiseMultiEngine E ∧
      IsPathWiseLeafFn n₁ ∧ IsPathWiseLeafFn n₂ ∧
      (∀ i, IsPathWiseActionFn (a₁ i)) ∧ (∀ i, IsPathWiseActionFn (a₂ i)) ∧
      multiTreeCostParam E treeSizeCost n₁ n₂ a₁ a₂ 0 ![0, 1] 2 q₀ = 1 ∧
      (3 : ℝ) ≤ multiTreeCostParam E treeSizeCost n₁ n₂ a₁ a₂ 0 ![0, 0] 2 q₀ ∧
      PseudoShatters ℱ ![q₀] ![2] ∧
      (1 : ℕ∞) ≤ pseudoDim ℱ ∧
      pseudoDim ℱ ≤
        (Nat.floor ((480 * ((1 : ℝ) ^ 2 + (1 : ℝ))) *
          ((2 : ℝ) ^ 2 + (2 : ℝ) * Real.log ((2 + 2 : ℕ) : ℝ))) : ℕ∞) := by
  let c₀ : IPConstraint 2 := ⟨![2, 2], 1⟩
  let cgCut : IPConstraint 2 := ⟨![1, 1], 0⟩
  let d₀ : IPDisjunction 2 := ⟨![1, 0], 0⟩
  let d₁ : IPDisjunction 2 := ⟨![0, 1], 0⟩
  let q₀ : BCNode 2 := ⟨![1, 1], [c₀]⟩
  let disjunctions : TreePath (BCNode 2) → Finset (IPDisjunction 2) := fun _ ↦ {d₀, d₁}
  let cutWaves : TreePath (BCNode 2) → Finset (CGCutWave 2) := fun _ ↦ {[], [cgCut]}
  let E := bcWaveDisjunctionMultiEngine disjunctions cutWaves bcPostCutFathom
  let n₁ : PartialTree (BCNode 2) → TreePath (BCNode 2) → ℝ := fun _ _ ↦ 0
  let n₂ : PartialTree (BCNode 2) → TreePath (BCNode 2) → ℝ := fun _ _ ↦ 0
  let a₁ : Fin 2 → PartialTree (BCNode 2) → TreePath (BCNode 2) →
      BCCombinedAction (IPDisjunction 2) (CGCutWave 2) → ℝ := fun i _ _ act ↦
    if i = 0 then
      match ofLex act with
      | Sum.inl d => if d = d₀ then 1 else 0
      | Sum.inr _ => 0
    else
      match ofLex act with
      | Sum.inr w => if w = [] then 0 else 1
      | Sum.inl _ => 0
  let a₂ : Fin 2 → PartialTree (BCNode 2) → TreePath (BCNode 2) →
      BCCombinedAction (IPDisjunction 2) (CGCutWave 2) → ℝ := fun i _ _ act ↦
    if i = 0 then
      match ofLex act with
      | Sum.inl d => if d = d₀ then 1 else 0
      | Sum.inr _ => 0
    else
      match ofLex act with
      | Sum.inr w => if w = [] then 1 else 0
      | Sum.inl _ => 0
  have hdisj_card : ∀ u, (disjunctions u).card ≤ 2 := fun _ ↦ Finset.card_le_two
  have hwaves_card : ∀ u, (cutWaves u).card ≤ 2 := fun _ ↦ Finset.card_le_two
  obtain ⟨heng, _, _⟩ := bcWaveDisjunctionMultiEngine_spec disjunctions hdisj_card
    cutWaves hwaves_card bcPostCutFathom
  have hn₁ : IsPathWiseLeafFn n₁ := fun _ _ _ ↦ rfl
  have hn₂ : IsPathWiseLeafFn n₂ := fun _ _ _ ↦ rfl
  have ha₁ : ∀ i, IsPathWiseActionFn (a₁ i) := fun _ _ _ _ _ ↦ rfl
  have ha₂ : ∀ i, IsPathWiseActionFn (a₂ i) := fun _ _ _ _ _ ↦ rfl
  let xFrac : Fin 2 → ℝ := ![1 / 2, 0]
  have hxFrac_mem : xFrac ∈ q₀.polyhedron := by
    rw [BCNode.mem_polyhedron_iff, BCNode.mem_halfspace_iff]
    refine ⟨fun c hc ↦ ?_, fun j ↦ ?_⟩
    · simp only [q₀, List.mem_singleton] at hc
      subst hc
      simp [c₀, xFrac, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [xFrac]
  have h0_mem : (0 : Fin 2 → ℝ) ∈ q₀.polyhedron := by
    rw [BCNode.mem_polyhedron_iff, BCNode.mem_halfspace_iff]
    refine ⟨fun c hc ↦ ?_, fun _ ↦ le_rfl⟩
    simp only [q₀, List.mem_singleton] at hc
    subst hc
    simp [c₀, dotProduct]
  have h0_int : (0 : Fin 2 → ℝ) ∈ intPoints (Fin 2) :=
    mem_intPoints_iff.mpr fun _ ↦ ⟨0, by simp⟩
  have hint_eq : q₀.feasibleIntPoints = {0} := by
    ext x
    rw [BCNode.mem_feasibleIntPoints_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxP, hxI⟩
      rw [BCNode.mem_polyhedron_iff, BCNode.mem_halfspace_iff] at hxP
      obtain ⟨hxH, hx0⟩ := hxP
      have hc₀' : 2 * x 0 + 2 * x 1 ≤ 1 := by
        simpa [c₀, dotProduct, Fin.sum_univ_two] using hxH c₀ (by simp [q₀])
      rw [mem_intPoints_iff] at hxI
      obtain ⟨z₀, hz₀⟩ := hxI 0
      obtain ⟨z₁, hz₁⟩ := hxI 1
      have hz0_nn : 0 ≤ z₀ := by
        have h0 : ((0 : ℤ) : ℝ) ≤ (z₀ : ℝ) := by simpa [hz₀] using hx0 0
        exact Int.cast_le.mp h0
      have hz1_nn : 0 ≤ z₁ := by
        have h1 : ((0 : ℤ) : ℝ) ≤ (z₁ : ℝ) := by simpa [hz₁] using hx0 1
        exact Int.cast_le.mp h1
      have hz_sum : 2 * z₀ + 2 * z₁ ≤ 1 := by
        have hreal : ((2 * z₀ + 2 * z₁ : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by
          push_cast; linarith [hc₀', hz₀, hz₁]
        exact Int.cast_le.mp hreal
      have hz0_eq : z₀ = 0 := by omega
      have hz1_eq : z₁ = 0 := by omega
      ext j; fin_cases j
      · simpa [hz0_eq] using hz₀.symm
      · simpa [hz1_eq] using hz₁.symm
    · rintro rfl
      exact ⟨h0_mem, h0_int⟩
  have hobj_xFrac : q₀.obj ⬝ᵥ xFrac = 1 / 2 := by
    norm_num [q₀, xFrac, dotProduct, Fin.sum_univ_two]
  have hobj_zero : q₀.obj ⬝ᵥ (0 : Fin 2 → ℝ) = 0 := by simp [dotProduct]
  let T₀ := PartialTree.singleton q₀
  let rootU := TreePath.rootOnly q₀
  have hU₀ : T₀.unfathomedLeaves.Nonempty := ⟨rootU, by simp [T₀, rootU]⟩
  have hu₀ : selectLinearMax (n₁ T₀) (n₂ T₀) T₀.unfathomedLeaves hU₀ 0 = rootU :=
    Finset.mem_singleton.mp
      (PartialTree.unfathomedLeaves_singleton q₀ ▸ selectLinearMax_mem _ _ _ hU₀ 0)
  have hfath_q₀_false :
      bcPostCutFathom (B := IPDisjunction 2) T₀ rootU none = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [bcPostCutFathom_eq_true_iff] at htrue
    dsimp only at htrue
    rw [bcPostCutNode_none, TreePath.curr_rootOnly] at htrue
    rcases htrue with hne | ⟨x, hxP, hmax, hxI⟩ | ⟨v, hv, _⟩
    · exact hne ⟨xFrac, hxFrac_mem⟩
    · have hx0 : x = 0 := by
        have hmem : x ∈ q₀.feasibleIntPoints := BCNode.mem_feasibleIntPoints_iff.mpr ⟨hxP, hxI⟩
        rwa [hint_eq, Set.mem_singleton_iff] at hmem
      subst hx0
      have hle : q₀.obj ⬝ᵥ xFrac ≤ q₀.obj ⬝ᵥ (0 : Fin 2 → ℝ) := hmax hxFrac_mem
      linarith [hobj_xFrac, hobj_zero]
    · simp [T₀] at hv
  have hA_all : ∀ i : Fin 2, (E.actions i T₀ rootU).Nonempty := by
    intro i; fin_cases i
    · refine ⟨toLex (Sum.inl d₀), ?_⟩
      dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]
      simp [disjunctions]
    · refine ⟨toLex (Sum.inr []), ?_⟩
      dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]
      change toLex (Sum.inr []) ∈ (cutWaves rootU).image fun c ↦ toLex (Sum.inr c)
      simp [cutWaves]
  have hact0_eq : ∀ m : ℝ,
      selectLinearMax (a₁ 0 T₀ rootU) (a₂ 0 T₀ rootU) (E.actions 0 T₀ rootU) (hA_all 0) m =
        toLex (Sum.inl d₀) := by
    intro m
    have hd_ne : d₁ ≠ d₀ := fun h ↦ by
      have h0 := congrFun (congrArg IPConstraint.normal h) 0
      norm_num [d₀, d₁] at h0
    have hmem0 : toLex (Sum.inl d₀) ∈ E.actions 0 T₀ rootU := by
      dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]
      simp [disjunctions]
    refine (selectLinearMax_eq_iff _ _ _ (hA_all 0) m hmem0).mpr ⟨fun act hact ↦ ?_,
      fun act hact htie ↦ ?_⟩
    · dsimp only [E] at hact
      rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def] at hact
      simp only [Fin.cases_zero, Finset.mem_image, disjunctions, Finset.mem_insert,
        Finset.mem_singleton] at hact
      rcases hact with ⟨d, rfl | rfl, rfl⟩
      · exact le_rfl
      · simp [a₁, a₂, hd_ne]
    · dsimp only [E] at hact
      rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def] at hact
      simp only [Fin.cases_zero, Finset.mem_image, disjunctions, Finset.mem_insert,
        Finset.mem_singleton] at hact
      rcases hact with ⟨d, rfl | rfl, rfl⟩
      · exact le_rfl
      · simp [a₁, a₂, hd_ne] at htie
  have hcg_ne : ([cgCut] : CGCutWave 2) ≠ [] := List.cons_ne_nil _ _
  have hact1_one :
      selectLinearMax (a₁ 1 T₀ rootU) (a₂ 1 T₀ rootU) (E.actions 1 T₀ rootU) (hA_all 1) 1 =
        toLex (Sum.inr [cgCut]) := by
    have hmem1 : toLex (Sum.inr [cgCut]) ∈ E.actions 1 T₀ rootU := by
      dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]
      change toLex (Sum.inr [cgCut]) ∈ (cutWaves rootU).image fun c ↦ toLex (Sum.inr c)
      simp [cutWaves]
    refine (selectLinearMax_eq_iff _ _ _ (hA_all 1) 1 hmem1).mpr ⟨fun act hact ↦ ?_,
      fun act hact htie ↦ ?_⟩
    · dsimp only [E] at hact; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def] at hact
      change act ∈ (cutWaves rootU).image fun c ↦ toLex (Sum.inr c) at hact
      simp only [Finset.mem_image, cutWaves, Finset.mem_insert, Finset.mem_singleton] at hact
      rcases hact with ⟨w, rfl | rfl, rfl⟩ <;> simp [a₁, a₂, hcg_ne]
    · dsimp only [E] at hact; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def] at hact
      change act ∈ (cutWaves rootU).image fun c ↦ toLex (Sum.inr c) at hact
      simp only [Finset.mem_image, cutWaves, Finset.mem_insert, Finset.mem_singleton] at hact
      rcases hact with ⟨w, rfl | rfl, rfl⟩
      · simp [a₁, a₂, hcg_ne] at htie
      · exact le_rfl
  have hact1_zero :
      selectLinearMax (a₁ 1 T₀ rootU) (a₂ 1 T₀ rootU) (E.actions 1 T₀ rootU) (hA_all 1) 0 =
        toLex (Sum.inr []) := by
    have hmem0 : toLex (Sum.inr []) ∈ E.actions 1 T₀ rootU := by
      dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]
      change toLex (Sum.inr []) ∈ (cutWaves rootU).image fun c ↦ toLex (Sum.inr c)
      simp [cutWaves]
    refine (selectLinearMax_eq_iff _ _ _ (hA_all 1) 0 hmem0).mpr ⟨fun act hact ↦ ?_,
      fun act hact htie ↦ ?_⟩
    · dsimp only [E] at hact; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def] at hact
      change act ∈ (cutWaves rootU).image fun c ↦ toLex (Sum.inr c) at hact
      simp only [Finset.mem_image, cutWaves, Finset.mem_insert, Finset.mem_singleton] at hact
      rcases hact with ⟨w, rfl | rfl, rfl⟩ <;> simp [a₁, a₂, hcg_ne]
    · dsimp only [E] at hact; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def] at hact
      change act ∈ (cutWaves rootU).image fun c ↦ toLex (Sum.inr c) at hact
      simp only [Finset.mem_image, cutWaves, Finset.mem_insert, Finset.mem_singleton] at hact
      rcases hact with ⟨w, rfl | rfl, rfl⟩
      · exact le_rfl
      · simp [a₁, a₂, hcg_ne] at htie
  have hcost_cut : multiTreeCostParam E treeSizeCost n₁ n₂ a₁ a₂ 0 ![0, 1] 2 q₀ = 1 := by
    let sel1 : Fin 2 → BCCombinedAction (IPDisjunction 2) (CGCutWave 2) := fun i ↦
      selectLinearMax (a₁ i T₀ rootU) (a₂ i T₀ rootU) (E.actions i T₀ rootU) (hA_all i)
        ((![0, 1] : Fin 2 → ℝ) i)
    have hsel1_cut : ofLex (sel1 1) = Sum.inr [cgCut] := by
      dsimp only [sel1]
      change ofLex (selectLinearMax (a₁ 1 T₀ rootU) (a₂ 1 T₀ rootU) (E.actions 1 T₀ rootU)
        (hA_all 1) 1) = Sum.inr [cgCut]
      rw [hact1_one]; rfl
    have hfath_cut_true : E.fathom T₀ rootU (some sel1) = true := by
      dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]; dsimp only
      rw [bcPostCutFathom_eq_true_iff]
      dsimp only
      rw [bcPostCutNode_some_inr rootU sel1 [cgCut] hsel1_cut, TreePath.curr_rootOnly]
      refine Or.inr (Or.inl ⟨0, ?_, ?_, h0_int⟩)
      · rw [BCNode.addConstraints_cons, BCNode.addConstraints_nil, BCNode.polyhedron_addConstraint]
        refine ⟨h0_mem, ?_⟩
        rw [IPConstraint.mem_halfspace_iff]; simp [cgCut, dotProduct]
      · intro y hy
        rw [BCNode.addConstraints_cons, BCNode.addConstraints_nil,
          BCNode.polyhedron_addConstraint] at hy
        obtain ⟨hy0, hy_cg⟩ := hy
        have hy_nn := (BCNode.mem_polyhedron_iff.mp hy0).2
        rw [IPConstraint.mem_halfspace_iff] at hy_cg
        have hsum_le : y 0 + y 1 ≤ 0 := by
          simpa [cgCut, dotProduct, Fin.sum_univ_two] using hy_cg
        simp only [BCNode.addConstraints_obj, q₀, dotProduct, Fin.sum_univ_two]
        norm_num
        linarith [hy_nn 0, hy_nn 1]
    have hstep : multiTreeSearchStep E n₁ n₂ a₁ a₂ 0 ![0, 1] 2 T₀ = T₀.fathomNode rootU := by
      rw [multiTreeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU₀)]
      dsimp only; rw [hu₀]
      have h1 : (decide (rootU.depth = 2) || E.fathom T₀ rootU none) = false := by
        dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]; dsimp only
        simp [rootU, hfath_q₀_false]
      have hf2 : (E.fathom T₀ rootU (some sel1) || (E.children T₀ rootU sel1).isEmpty) = true := by
        rw [hfath_cut_true, Bool.true_or]
      dsimp only [sel1] at hf2
      rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h1)),
        dite_eq_left_of_eq_true (h := eq_true hA_all),
        ite_eq_left_of_eq_true (h := eq_true hf2)]
    have hemp : ((multiTreeSearchStep E n₁ n₂ a₁ a₂ 0 ![0, 1] 2)^[1] T₀).unfathomedLeaves = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      rw [Function.iterate_one, hstep, PartialTree.mem_unfathomedLeaves_fathomNode_iff] at hv
      simp [T₀, rootU] at hv
    have hrun := runMultiTreeSearch_eq_iterate_of_unfathomedLeaves_eq_empty
      E n₁ n₂ a₁ a₂ 0 ![0, 1] q₀ 2 1 hemp
    rw [Function.iterate_one, hstep] at hrun
    simp [multiTreeCostParam_apply, hrun, T₀]
  have hcost_nocut : (3 : ℝ) ≤ multiTreeCostParam E treeSizeCost n₁ n₂ a₁ a₂ 0 ![0, 0] 2 q₀ := by
    let sel0 : Fin 2 → BCCombinedAction (IPDisjunction 2) (CGCutWave 2) := fun i ↦
      selectLinearMax (a₁ i T₀ rootU) (a₂ i T₀ rootU) (E.actions i T₀ rootU) (hA_all i)
        ((![0, 0] : Fin 2 → ℝ) i)
    have hsel0_br : ofLex (sel0 0) = Sum.inl d₀ := by
      dsimp only [sel0]
      change ofLex (selectLinearMax (a₁ 0 T₀ rootU) (a₂ 0 T₀ rootU) (E.actions 0 T₀ rootU)
        (hA_all 0) 0) = Sum.inl d₀
      rw [hact0_eq 0]; rfl
    have hsel0_cut : ofLex (sel0 1) = Sum.inr [] := by
      dsimp only [sel0]
      change ofLex (selectLinearMax (a₁ 1 T₀ rootU) (a₂ 1 T₀ rootU) (E.actions 1 T₀ rootU)
        (hA_all 1) 0) = Sum.inr []
      rw [hact1_zero]; rfl
    have hfath_nocut_false : E.fathom T₀ rootU (some sel0) = false := by
      dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]; dsimp only
      rw [bcPostCutFathom_def, bcPostCutNode_some_inr rootU sel0 [] hsel0_cut,
        BCNode.addConstraints_nil]
      simpa [bcPostCutFathom_def, bcPostCutNode_none] using hfath_q₀_false
    have hch_eq : E.children T₀ rootU sel0 =
        [q₀.addConstraint d₀.leftConstraint, q₀.addConstraint d₀.rightConstraint] := by
      dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]; dsimp only
      rw [hsel0_br, hsel0_cut, TreePath.curr_rootOnly]
      dsimp only
      rw [BCNode.addConstraints_nil]
    have hstep : multiTreeSearchStep E n₁ n₂ a₁ a₂ 0 ![0, 0] 2 T₀ =
        T₀.expandNode rootU
          [q₀.addConstraint d₀.leftConstraint, q₀.addConstraint d₀.rightConstraint] := by
      rw [multiTreeSearchStep_def, dite_eq_left_of_eq_true (h := eq_true hU₀)]
      dsimp only; rw [hu₀]
      have h1 : (decide (rootU.depth = 2) || E.fathom T₀ rootU none) = false := by
        dsimp only [E]; rw [bcWaveDisjunctionMultiEngine_def, bcMultiEngine_def]; dsimp only
        simp [rootU, hfath_q₀_false]
      have hf2 : (E.fathom T₀ rootU (some sel0) || (E.children T₀ rootU sel0).isEmpty) = false := by
        rw [hfath_nocut_false, hch_eq]; rfl
      dsimp only [sel0] at hf2
      rw [ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp h1)),
        dite_eq_left_of_eq_true (h := eq_true hA_all),
        ite_eq_right_of_eq_false (h := eq_false (Bool.eq_false_iff.mp hf2))]
      change T₀.expandNode rootU (E.children T₀ rootU sel0) =
        T₀.expandNode rootU
          [q₀.addConstraint d₀.leftConstraint, q₀.addConstraint d₀.rightConstraint]
      rw [hch_eq]
    let qL := q₀.addConstraint d₀.leftConstraint
    let qR := q₀.addConstraint d₀.rightConstraint
    have hqLR_ne : qL ≠ qR := fun h ↦ by
      have hlen : q₀.constraints ++ [d₀.leftConstraint] =
          q₀.constraints ++ [d₀.rightConstraint] := by
        simpa only [qL, qR, BCNode.addConstraint_constraints] using congrArg BCNode.constraints h
      have hd_eq : d₀.leftConstraint = d₀.rightConstraint :=
        List.singleton_inj.mp (List.append_cancel_left hlen)
      have hrhs := congrArg IPConstraint.rhs hd_eq
      rw [IPDisjunction.leftConstraint_def, IPDisjunction.rightConstraint_def] at hrhs
      norm_num [d₀] at hrhs
    let S3 : Finset (TreePath (BCNode 2)) := {rootU, rootU.snoc qL, rootU.snoc qR}
    have hsub : S3 ⊆ (runMultiTreeSearch E n₁ n₂ a₁ a₂ 0 ![0, 0] q₀ 2).nodes := by
      refine Finset.Subset.trans ?_
        (iterate_nodes_subset_runMultiTreeSearch E n₁ n₂ a₁ a₂ 0 ![0, 0] q₀ 2 1)
      rw [Function.iterate_one, hstep]
      intro v hv
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        simp [T₀, rootU, qL, qR, PartialTree.mem_nodes_expandNode_iff]
    have hr_not : rootU ∉ ({rootU.snoc qL, rootU.snoc qR} : Finset (TreePath (BCNode 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h <;>
        exact absurd (congrArg TreePath.depth h) (by simp [rootU])
    have hsnoc_ne : rootU.snoc qL ≠ rootU.snoc qR := fun h ↦
      hqLR_ne (TreePath.snoc_inj_iff.mp h).2
    have hcard3 : S3.card = 3 := by
      dsimp only [S3]
      rw [Finset.card_insert_of_notMem hr_not, Finset.card_pair hsnoc_ne]
    have hle_card : 3 ≤ (runMultiTreeSearch E n₁ n₂ a₁ a₂ 0 ![0, 0] q₀ 2).nodes.card :=
      hcard3 ▸ Finset.card_le_card hsub
    rw [multiTreeCostParam_apply, treeSizeCost_apply]
    exact_mod_cast hle_card
  have hshat : PseudoShatters (multiTreeCostClass E treeSizeCost n₁ n₂ a₁ a₂ 2) ![q₀] ![2] := by
    intro γ
    cases hγ : γ 0
    · refine ⟨multiTreeCostParam E treeSizeCost n₁ n₂ a₁ a₂ 0 ![0, 1] 2, ?_, fun i ↦ ?_⟩
      · rw [mem_multiTreeCostClass_iff]
        refine ⟨![0, 1], 0, fun j ↦ ?_, ⟨le_rfl, zero_le_one⟩,
          funext fun root ↦ multiTreeCostParam_apply _ _ _ _ _ _ _ _ _ _⟩
        fin_cases j <;> norm_num
      · have hi : i = 0 := Subsingleton.elim i 0; subst hi
        rw [Matrix.cons_val_zero, Matrix.cons_val_zero, hcost_cut, hγ]
        norm_num
    · refine ⟨multiTreeCostParam E treeSizeCost n₁ n₂ a₁ a₂ 0 ![0, 0] 2, ?_, fun i ↦ ?_⟩
      · rw [mem_multiTreeCostClass_iff]
        refine ⟨![0, 0], 0, fun j ↦ ?_, ⟨le_rfl, zero_le_one⟩,
          funext fun root ↦ multiTreeCostParam_apply _ _ _ _ _ _ _ _ _ _⟩
        fin_cases j <;> norm_num
      · have hi : i = 0 := Subsingleton.elim i 0; subst hi
        rw [Matrix.cons_val_zero, Matrix.cons_val_zero, hγ]
        simp only [iff_true]
        linarith
  refine ⟨q₀, disjunctions, cutWaves, n₁, n₂, a₁, a₂, hxFrac_mem, hint_eq,
    hdisj_card, hwaves_card, heng, hn₁, hn₂, ha₁, ha₂, hcost_cut, hcost_nocut, hshat,
    le_pseudoDim_of_pseudoShatters hshat, ?_⟩
  simpa using
    pseudoDim_bcWaveDisjunctionMultiEngine_le (Δ := 2) (c := 1) (by decide) (by decide)
      disjunctions hdisj_card cutWaves hwaves_card bcPostCutFathom
      treeSizeCost n₁ n₂ hn₁ hn₂ a₁ a₂ ha₁ ha₂

end Papers.arxiv_2111_11207
