module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore P. Papalexopoulos, Christian
   Tjandraatmadja, Ross Anderson, Juan Pablo Vielma, and David Belanger, "Constrained Discrete
   Black-Box Optimization using Mixed-Integer Programming", arXiv:2110.09569 (v3),
   https://arxiv.org/abs/2110.09569. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.InputConvexNetwork.Basic

/-!
# ReLU Mixed-Integer Linear Formulations and Tight Big-$M$ Bounds

Formalization of the single-neuron and multi-layer ReLU mixed-integer linear programming (MILP)
formulations, interval-arithmetic and linear-programming (LP) Big-$M$ bound propagation, and
negative-bound branch elimination from Section 3.3 and Appendix A of Papalexopoulos, Tjandraatmadja,
Anderson, Vielma, and Belanger, *"Constrained Discrete Black-Box Optimization using Mixed-Integer
Programming"* (`arXiv:2110.09569v3`, `ms.tex`).

## Main declarations

- **Single-ReLU asymmetric and symmetric Big-$M$ formulations**:
  `Papers.arxiv_2110_09569.IsReluBigMScalar`, `Papers.arxiv_2110_09569.IsReluBigM`,
  `Papers.arxiv_2110_09569.isReluBigMScalar_iff_isReluBigMNeuron`,
  `Papers.arxiv_2110_09569.IsReluBigMScalar.eq_relu`,
  `Papers.arxiv_2110_09569.IsReluBigMScalar.eq_zero_of_alpha_eq_zero`,
  `Papers.arxiv_2110_09569.IsReluBigMScalar.eq_self_of_alpha_eq_one`,
  `Papers.arxiv_2110_09569.exists_isReluBigMScalar_of_bounds`,
  `Papers.arxiv_2110_09569.exists_isReluBigMScalar_iff`,
  `Papers.arxiv_2110_09569.exists_isReluBigM_of_bounds`,
  `Papers.arxiv_2110_09569.exists_isReluBigM_iff`,
  `Papers.arxiv_2110_09569.exists_isReluBigM_symm_iff`,
  `Papers.arxiv_2110_09569.existsUnique_isReluBigMScalar_of_ne_zero`,
  `Papers.arxiv_2110_09569.existsUnique_isReluBigM_of_ne_zero`,
  `Papers.arxiv_2110_09569.isReluBigMScalar_zero_ambiguous`.
- **Negative Big-$M$ branch elimination and Appendix A feasibility witnesses**:
  `Papers.arxiv_2110_09569.relu_eq_zero_of_nonpos_bound`,
  `Papers.arxiv_2110_09569.not_isReluBigM_one_of_neg`,
  `Papers.arxiv_2110_09569.relu_eq_affine_of_neg_nonpos_bound`,
  `Papers.arxiv_2110_09569.not_isReluBigM_zero_of_neg`,
  `Papers.arxiv_2110_09569.isReluBigM_zero_of_nonpos_bounds`,
  `Papers.arxiv_2110_09569.isReluBigM_affine_of_neg_nonpos_bounds`,
  `Papers.arxiv_2110_09569.not_both_neg_of_valid_bounds`,
  `Papers.arxiv_2110_09569.reluBigM_feasible_neg_M0_witness`,
  `Papers.arxiv_2110_09569.reluBigM_feasible_neg_M1_witness`.
- **Interval-arithmetic bounds, LP-relaxation tightening, and MLP bound propagation**:
  `Papers.arxiv_2110_09569.intervalUpper`, `Papers.arxiv_2110_09569.intervalNegUpper`,
  `Papers.arxiv_2110_09569.dotProduct_add_le_intervalUpper`,
  `Papers.arxiv_2110_09569.neg_dotProduct_add_le_intervalNegUpper`,
  `Papers.arxiv_2110_09569.exists_box_mem_dotProduct_add_eq_intervalUpper`,
  `Papers.arxiv_2110_09569.exists_box_mem_neg_dotProduct_add_eq_intervalNegUpper`,
  `Papers.arxiv_2110_09569.lpUpper_valid_and_le_intervalUpper`,
  `Papers.arxiv_2110_09569.lpNegUpper_valid_and_le_intervalNegUpper`,
  `Papers.arxiv_2110_09569.lpUpper_strict_simplex_witness`,
  `Papers.arxiv_2110_09569.propPostBounds`, `Papers.arxiv_2110_09569.propPreBounds`,
  `Papers.arxiv_2110_09569.propOutBounds`, `Papers.arxiv_2110_09569.evalPrefix_mem_propBounds`.
- **Multi-layer ReLU MLP Big-$M$ formulation on `TauCeti.Neuromanifold.MLPSpec`**:
  `Papers.arxiv_2110_09569.IsMlpBigM`,
  `Papers.arxiv_2110_09569.isMlpBigM_iff_isMlpBigMFeasible`,
  `Papers.arxiv_2110_09569.eq_realize_of_isMlpBigM`,
  `Papers.arxiv_2110_09569.exists_isMlpBigM_of_bounds`,
  `Papers.arxiv_2110_09569.exists_isMlpBigM_iff`,
  `Papers.arxiv_2110_09569.exists_isMlpBigM_of_box`,
  `Papers.arxiv_2110_09569.exists_isMlpBigM_iff_of_box`,
  `Papers.arxiv_2110_09569.exists_isMlpBigM_propBounds_fin2`.

## Source correspondence

Anchored to `ms.tex` (`arXiv:2110.09569v3`):

- `\label{eq:relu_0}`, `\label{eq:relu_1}` (Section 3.3 `\label{sec:algo_opt}`):
  `IsReluBigM`, `exists_isReluBigM_symm_iff`, `IsMlpBigM`, `eq_realize_of_isMlpBigM`,
  `exists_isMlpBigM_iff`.
- `\label{sec:relu_formulation}`, `\label{eq:relu_0_m0}`, `\label{eq:relu_1_m1}` (Appendix A):
  `IsReluBigMScalar`, `isReluBigMScalar_iff_isReluBigMNeuron`, `IsReluBigMScalar.eq_relu`,
  `exists_isReluBigMScalar_of_bounds`, `exists_isReluBigMScalar_iff`,
  `existsUnique_isReluBigMScalar_of_ne_zero`, `isReluBigMScalar_zero_ambiguous`,
  `relu_eq_zero_of_nonpos_bound`, `not_isReluBigM_one_of_neg`,
  `relu_eq_affine_of_neg_nonpos_bound`, `not_isReluBigM_zero_of_neg`,
  `isReluBigM_zero_of_nonpos_bounds`, `isReluBigM_affine_of_neg_nonpos_bounds`,
  `not_both_neg_of_valid_bounds`, `reluBigM_feasible_neg_M0_witness`,
  `reluBigM_feasible_neg_M1_witness`, `intervalUpper`, `intervalNegUpper`,
  `dotProduct_add_le_intervalUpper`, `neg_dotProduct_add_le_intervalNegUpper`,
  `exists_box_mem_dotProduct_add_eq_intervalUpper`,
  `exists_box_mem_neg_dotProduct_add_eq_intervalNegUpper`,
  `lpUpper_valid_and_le_intervalUpper`, `lpNegUpper_valid_and_le_intervalNegUpper`,
  `propPostBounds`, `propPreBounds`, `propOutBounds`, `evalPrefix_mem_propBounds`,
  `isMlpBigM_iff_isMlpBigMFeasible`, `exists_isMlpBigM_of_bounds`,
  `exists_isMlpBigM_of_box`, `exists_isMlpBigM_iff_of_box`.

## Formalization notes

Statement discrepancy note (`ms.tex:480`, `arXiv:2110.09569v3`, Appendix A):
the prose remarks that when $M_0 < 0$ or $M_1 < 0$, replacing the
Big-$M$ constraints by $y = 0$ or $y = w^\top x + b$ "must be done because the formulation assumes
nonnegative $M_0$ and $M_1$ for feasibility." In fact, on any nonempty domain, valid upper bounds
satisfy $0 \le M_0 + M_1$ (`not_both_neg_of_valid_bounds`), so at most one of $M_0, M_1$ can be
negative; whenever one bound is negative and the other bound remains valid, the asymmetric MILP
system itself stays feasible—the negative bound simply forces infeasibility of the opposite binary
branch (`not_isReluBigM_one_of_neg`, `not_isReluBigM_zero_of_neg`,
`reluBigM_feasible_neg_M0_witness`, `reluBigM_feasible_neg_M1_witness`).
-/

@[expose] public section

open Matrix Optimization

namespace Papers.arxiv_2110_09569

/-! ### 1. Single-ReLU Asymmetric and Symmetric Big-$M$ Formulations -/

section SingleRelu

/-- Asymmetric scalar Big-$M$ MILP formulation of `y = max(0, a)`:
`0 ≤ y ≤ M₀ * α`, `a ≤ y ≤ a + M₁ * (1 - α)`, and `α ∈ {0, 1}`. -/
def IsReluBigMScalar (M₀ M₁ a y α : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ M₀ * α ∧ a ≤ y ∧ y ≤ a + M₁ * (1 - α) ∧ Optimization.IsBinary α

theorem isReluBigMScalar_def (M₀ M₁ a y α : ℝ) :
    IsReluBigMScalar M₀ M₁ a y α =
      (0 ≤ y ∧ y ≤ M₀ * α ∧ a ≤ y ∧ y ≤ a + M₁ * (1 - α) ∧ Optimization.IsBinary α) :=
  rfl

@[simp, grind =]
theorem isReluBigMScalar_iff (M₀ M₁ a y α : ℝ) :
    IsReluBigMScalar M₀ M₁ a y α ↔
      0 ≤ y ∧ y ≤ M₀ * α ∧ a ≤ y ∧ y ≤ a + M₁ * (1 - α) ∧ Optimization.IsBinary α :=
  Iff.rfl

/-- Single-ReLU neuron asymmetric Big-$M$ MILP formulation for affine pre-activation
`w ⬝ᵥ x + b`, scalar output `y`, binary indicator `α`, and Big-$M$ constants `M₀, M₁`. -/
def IsReluBigM (M₀ M₁ : ℝ) {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (x : Fin d → ℝ)
    (y α : ℝ) : Prop :=
  IsReluBigMScalar M₀ M₁ (w ⬝ᵥ x + b) y α

theorem isReluBigM_def (M₀ M₁ : ℝ) {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (x : Fin d → ℝ)
    (y α : ℝ) :
    IsReluBigM M₀ M₁ w b x y α = IsReluBigMScalar M₀ M₁ (w ⬝ᵥ x + b) y α :=
  rfl

@[simp, grind =]
theorem isReluBigM_iff (M₀ M₁ : ℝ) {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (x : Fin d → ℝ)
    (y α : ℝ) :
    IsReluBigM M₀ M₁ w b x y α ↔ IsReluBigMScalar M₀ M₁ (w ⬝ᵥ x + b) y α :=
  Iff.rfl

/-- Exact equivalence between the slack-free asymmetric scalar ReLU Big-$M$ formulation
`IsReluBigMScalar` and `Optimization.IsReluBigMNeuron` with slack `s = y - a` and bounds
`L = -M₁`, `U = M₀`. -/
theorem isReluBigMScalar_iff_isReluBigMNeuron (M₀ M₁ a y α : ℝ) :
    IsReluBigMScalar M₀ M₁ a y α ↔ Optimization.IsReluBigMNeuron (-M₁) M₀ a y (y - a) α := by
  simp only [isReluBigMScalar_iff, Optimization.isReluBigMNeuron_iff,
    Optimization.isBinary_iff]
  constructor
  · rintro ⟨hy0, hyM0, hay, hyM1, hα⟩
    exact ⟨by ring, hy0, hyM0, sub_nonneg.mpr hay, by linarith, hα⟩
  · rintro ⟨_, hy0, hyM0, hya, hyM1, hα⟩
    exact ⟨hy0, hyM0, sub_nonneg.mp hya, by linarith, hα⟩

/-- Unconditional soundness of the asymmetric scalar Big-$M$ formulation: every feasible tuple
satisfies `y = Real.relu a`, regardless of the signs or values of `M₀` and `M₁`. -/
theorem IsReluBigMScalar.eq_relu {M₀ M₁ a y α : ℝ} (h : IsReluBigMScalar M₀ M₁ a y α) :
    y = Real.relu a :=
  ((isReluBigMScalar_iff_isReluBigMNeuron M₀ M₁ a y α).mp h).eq_relu

/-- In the inactive branch `α = 0`, any feasible `IsReluBigMScalar` tuple satisfies `y = 0` and
`a ≤ 0`, unconditionally in `M₀` and `M₁`. -/
theorem IsReluBigMScalar.eq_zero_of_alpha_eq_zero {M₀ M₁ a y α : ℝ}
    (h : IsReluBigMScalar M₀ M₁ a y α) (hα : α = 0) :
    y = 0 ∧ a ≤ 0 := by
  rcases h with ⟨hy0, hyM0, hay, _, _⟩
  rw [hα, mul_zero] at hyM0
  have hy : y = 0 := le_antisymm hyM0 hy0
  exact ⟨hy, hy ▸ hay⟩

/-- In the active branch `α = 1`, any feasible `IsReluBigMScalar` tuple satisfies `y = a` and
`0 ≤ a`, unconditionally in `M₀` and `M₁`. -/
theorem IsReluBigMScalar.eq_self_of_alpha_eq_one {M₀ M₁ a y α : ℝ}
    (h : IsReluBigMScalar M₀ M₁ a y α) (hα : α = 1) :
    y = a ∧ 0 ≤ a := by
  rcases h with ⟨hy0, _, hay, hyM1, _⟩
  rw [hα, sub_self, mul_zero, add_zero] at hyM1
  have hy : y = a := le_antisymm hyM1 hay
  exact ⟨hy, hy ▸ hy0⟩

/-- Unconditional soundness of `IsReluBigM`: every feasible tuple satisfies
`y = Real.relu (w ⬝ᵥ x + b)`. -/
theorem IsReluBigM.eq_relu {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ} {x : Fin d → ℝ}
    {y α : ℝ} (h : IsReluBigM M₀ M₁ w b x y α) :
    y = Real.relu (w ⬝ᵥ x + b) :=
  IsReluBigMScalar.eq_relu h

/-- In the inactive branch `α = 0`, any feasible `IsReluBigM` tuple satisfies `y = 0` and
`w ⬝ᵥ x + b ≤ 0`. -/
theorem IsReluBigM.eq_zero_of_alpha_eq_zero {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ}
    {x : Fin d → ℝ} {y α : ℝ} (h : IsReluBigM M₀ M₁ w b x y α) (hα : α = 0) :
    y = 0 ∧ w ⬝ᵥ x + b ≤ 0 :=
  IsReluBigMScalar.eq_zero_of_alpha_eq_zero h hα

/-- In the active branch `α = 1`, any feasible `IsReluBigM` tuple satisfies `y = w ⬝ᵥ x + b` and
`0 ≤ w ⬝ᵥ x + b`. -/
theorem IsReluBigM.eq_affine_of_alpha_eq_one {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ}
    {x : Fin d → ℝ} {y α : ℝ} (h : IsReluBigM M₀ M₁ w b x y α) (hα : α = 1) :
    y = w ⬝ᵥ x + b ∧ 0 ≤ w ⬝ᵥ x + b :=
  IsReluBigMScalar.eq_self_of_alpha_eq_one h hα

/-- Completeness of the asymmetric scalar Big-$M$ formulation under `a ≤ M₀` and `-a ≤ M₁`. -/
theorem exists_isReluBigMScalar_of_bounds {M₀ M₁ a : ℝ} (ha0 : a ≤ M₀) (ha1 : -a ≤ M₁) :
    ∃ α, IsReluBigMScalar M₀ M₁ a (Real.relu a) α := by
  obtain ⟨α, hneur⟩ := Optimization.exists_isReluBigMNeuron_of_bounds (neg_le.mp ha1) ha0
  have hsub : Real.relu a - a = Real.relu (-a) := by linarith [Real.relu_sub_relu_neg a]
  exact ⟨α, (isReluBigMScalar_iff_isReluBigMNeuron M₀ M₁ a (Real.relu a) α).mpr (hsub ▸ hneur)⟩

/-- Exactness of the asymmetric scalar Big-$M$ formulation whenever `a ≤ M₀` and `-a ≤ M₁`:
there exists a binary indicator `α` making `(y, α)` feasible if and only if `y = Real.relu a`. -/
theorem exists_isReluBigMScalar_iff {M₀ M₁ a y : ℝ} (ha0 : a ≤ M₀) (ha1 : -a ≤ M₁) :
    (∃ α, IsReluBigMScalar M₀ M₁ a y α) ↔ y = Real.relu a :=
  ⟨fun ⟨_, h⟩ ↦ h.eq_relu, fun hy ↦ hy ▸ exists_isReluBigMScalar_of_bounds ha0 ha1⟩

/-- Completeness of the single-neuron asymmetric Big-$M$ formulation under valid pre-activation
bounds `w ⬝ᵥ x + b ≤ M₀` and `-(w ⬝ᵥ x + b) ≤ M₁`. -/
theorem exists_isReluBigM_of_bounds {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ} {x : Fin d → ℝ}
    (ha0 : w ⬝ᵥ x + b ≤ M₀) (ha1 : -(w ⬝ᵥ x + b) ≤ M₁) :
    ∃ α, IsReluBigM M₀ M₁ w b x (Real.relu (w ⬝ᵥ x + b)) α :=
  exists_isReluBigMScalar_of_bounds ha0 ha1

/-- Exactness of the single-neuron asymmetric Big-$M$ formulation under valid pre-activation bounds
`w ⬝ᵥ x + b ≤ M₀` and `-(w ⬝ᵥ x + b) ≤ M₁`. -/
theorem exists_isReluBigM_iff {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ} {x : Fin d → ℝ}
    {y : ℝ} (ha0 : w ⬝ᵥ x + b ≤ M₀) (ha1 : -(w ⬝ᵥ x + b) ≤ M₁) :
    (∃ α, IsReluBigM M₀ M₁ w b x y α) ↔ y = Real.relu (w ⬝ᵥ x + b) :=
  exists_isReluBigMScalar_iff ha0 ha1

/-- Exactness of the symmetric single-$M$ ReLU formulation (`M₀ = M₁ = M`) whenever
`|w ⬝ᵥ x + b| ≤ M`. -/
theorem exists_isReluBigM_symm_iff {M : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ} {x : Fin d → ℝ}
    {y : ℝ} (hM : |w ⬝ᵥ x + b| ≤ M) :
    (∃ α, IsReluBigM M M w b x y α) ↔ y = Real.relu (w ⬝ᵥ x + b) :=
  exists_isReluBigM_iff (abs_le.mp hM).2 (neg_le.mpr (abs_le.mp hM).1)

/-- Uniqueness of the binary indicator away from the kink `a = 0`: whenever `a ≠ 0`, `a ≤ M₀`,
and `-a ≤ M₁`, there is a unique `α` satisfying `IsReluBigMScalar M₀ M₁ a (Real.relu a) α`. -/
theorem existsUnique_isReluBigMScalar_of_ne_zero {M₀ M₁ a : ℝ} (ha : a ≠ 0)
    (ha0 : a ≤ M₀) (ha1 : -a ≤ M₁) :
    ∃! α, IsReluBigMScalar M₀ M₁ a (Real.relu a) α := by
  obtain ⟨α₀, hα₀⟩ := exists_isReluBigMScalar_of_bounds ha0 ha1
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  rcases hα.2.2.2.2 with rfl | rfl <;> rcases hα₀.2.2.2.2 with rfl | rfl
  · rfl
  · exfalso; exact ha (le_antisymm (hα.eq_zero_of_alpha_eq_zero rfl).2
      (hα₀.eq_self_of_alpha_eq_one rfl).2)
  · exfalso; exact ha (le_antisymm (hα₀.eq_zero_of_alpha_eq_zero rfl).2
      (hα.eq_self_of_alpha_eq_one rfl).2)
  · rfl

/-- Uniqueness of the binary indicator for `IsReluBigM` away from `w ⬝ᵥ x + b = 0`. -/
theorem existsUnique_isReluBigM_of_ne_zero {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ}
    {x : Fin d → ℝ} (ha : w ⬝ᵥ x + b ≠ 0) (ha0 : w ⬝ᵥ x + b ≤ M₀)
    (ha1 : -(w ⬝ᵥ x + b) ≤ M₁) :
    ∃! α, IsReluBigM M₀ M₁ w b x (Real.relu (w ⬝ᵥ x + b)) α :=
  existsUnique_isReluBigMScalar_of_ne_zero ha ha0 ha1

/-- Boundary ambiguity at the kink `a = 0`: whenever `0 ≤ M₀` and `0 ≤ M₁`, both binary
indicators `α = 0` and `α = 1` are feasible with `y = 0`. -/
theorem isReluBigMScalar_zero_ambiguous {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) :
    IsReluBigMScalar M₀ M₁ 0 0 0 ∧ IsReluBigMScalar M₀ M₁ 0 0 1 := by
  simp [isReluBigMScalar_iff, Optimization.isBinary_iff, hM₀, hM₁]

end SingleRelu

/-! ### 2. Negative `M₀` / `M₁` Simplification and Appendix A Feasibility Witnesses -/

section NegativeBounds

/-- When `M₀ ≤ 0` is a valid upper bound on `w ⬝ᵥ x + b` over `Ω'`, the ReLU neuron is identically
inactive (`0`) on `Ω'`. -/
theorem relu_eq_zero_of_nonpos_bound {d : ℕ} {Ω' : Set (Fin d → ℝ)} {w : Fin d → ℝ}
    {b M₀ : ℝ} (hU : ∀ x ∈ Ω', w ⬝ᵥ x + b ≤ M₀) (hM₀ : M₀ ≤ 0)
    {x : Fin d → ℝ} (hx : x ∈ Ω') :
    Real.relu (w ⬝ᵥ x + b) = 0 :=
  Real.relu_of_nonpos ((hU x hx).trans hM₀)

/-- If `M₀ < 0`, the active branch `α = 1` is infeasible for `IsReluBigM M₀ M₁` regardless of
`w`, `b`, `x`, `y`, and `M₁`. -/
theorem not_isReluBigM_one_of_neg {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ}
    {x : Fin d → ℝ} {y : ℝ} (hM₀ : M₀ < 0) :
    ¬ IsReluBigM M₀ M₁ w b x y 1 := by
  intro h
  rcases h with ⟨hy0, hyM0, _, _, _⟩
  rw [mul_one] at hyM0
  linarith

/-- When `M₁ ≤ 0` is a valid upper bound on `-(w ⬝ᵥ x + b)` over `Ω'`, the ReLU neuron is
identically active (`w ⬝ᵥ x + b`) on `Ω'`. -/
theorem relu_eq_affine_of_neg_nonpos_bound {d : ℕ} {Ω' : Set (Fin d → ℝ)} {w : Fin d → ℝ}
    {b M₁ : ℝ} (hL : ∀ x ∈ Ω', -(w ⬝ᵥ x + b) ≤ M₁) (hM₁ : M₁ ≤ 0)
    {x : Fin d → ℝ} (hx : x ∈ Ω') :
    Real.relu (w ⬝ᵥ x + b) = w ⬝ᵥ x + b :=
  Real.relu_of_nonneg (neg_nonpos.mp ((hL x hx).trans hM₁))

/-- If `M₁ < 0`, the inactive branch `α = 0` is infeasible for `IsReluBigM M₀ M₁` regardless of
`w`, `b`, `x`, `y`, and `M₀`. -/
theorem not_isReluBigM_zero_of_neg {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ}
    {x : Fin d → ℝ} {y : ℝ} (hM₁ : M₁ < 0) :
    ¬ IsReluBigM M₀ M₁ w b x y 0 := by
  intro h
  rcases h with ⟨hy0, hyM0, hay, hyM1, _⟩
  rw [mul_zero] at hyM0
  rw [sub_zero, mul_one] at hyM1
  linarith

/-- Whenever `w ⬝ᵥ x + b ≤ M₀`, `-(w ⬝ᵥ x + b) ≤ M₁`, and `M₀ ≤ 0`, the inactive assignment
`y = 0, α = 0` remains feasible for `IsReluBigM M₀ M₁` even when `M₀ < 0`. -/
theorem isReluBigM_zero_of_nonpos_bounds {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ}
    {x : Fin d → ℝ} (ha0 : w ⬝ᵥ x + b ≤ M₀) (ha1 : -(w ⬝ᵥ x + b) ≤ M₁) (hM₀ : M₀ ≤ 0) :
    IsReluBigM M₀ M₁ w b x 0 0 := by
  simp only [isReluBigM_iff, isReluBigMScalar_iff]
  refine ⟨le_rfl, by simp, ha0.trans hM₀, ?_, Optimization.isBinary_zero⟩
  linarith

/-- Whenever `w ⬝ᵥ x + b ≤ M₀`, `-(w ⬝ᵥ x + b) ≤ M₁`, and `M₁ ≤ 0`, the active assignment
`y = w ⬝ᵥ x + b, α = 1` remains feasible for `IsReluBigM M₀ M₁` even when `M₁ < 0`. -/
theorem isReluBigM_affine_of_neg_nonpos_bounds {M₀ M₁ : ℝ} {d : ℕ} {w : Fin d → ℝ} {b : ℝ}
    {x : Fin d → ℝ} (ha0 : w ⬝ᵥ x + b ≤ M₀) (ha1 : -(w ⬝ᵥ x + b) ≤ M₁) (hM₁ : M₁ ≤ 0) :
    IsReluBigM M₀ M₁ w b x (w ⬝ᵥ x + b) 1 := by
  simp only [isReluBigM_iff, isReluBigMScalar_iff]
  refine ⟨?_, ?_, le_rfl, by simp, Optimization.isBinary_one⟩
  · linarith
  · simpa using ha0

/-- On any nonempty domain `Ω'`, valid bounds `M₀` on `w ⬝ᵥ x + b` and `M₁` on `-(w ⬝ᵥ x + b)`
satisfy `0 ≤ M₀ + M₁` and hence cannot both be negative. -/
theorem not_both_neg_of_valid_bounds {d : ℕ} {Ω' : Set (Fin d → ℝ)} {w : Fin d → ℝ}
    {b M₀ M₁ : ℝ} (hne : Ω'.Nonempty) (hU : ∀ x ∈ Ω', w ⬝ᵥ x + b ≤ M₀)
    (hL : ∀ x ∈ Ω', -(w ⬝ᵥ x + b) ≤ M₁) :
    ¬ (M₀ < 0 ∧ M₁ < 0) := by
  obtain ⟨x, hx⟩ := hne
  have hxU := hU x hx
  have hxL := hL x hx
  rintro ⟨hM₀, hM₁⟩
  linarith

/-- Feasible negative-bound witness (`M₀ < 0`): with `d = 1`, `w = ![1]`, `b = -2`,
`x = ![1]`, `M₀ = -1 < 0`, and `M₁ = 1`, both pre-activation bounds hold and
`IsReluBigM M₀ M₁ w b x 0 0` is feasible. -/
theorem reluBigM_feasible_neg_M0_witness :
    (-1 : ℝ) < 0 ∧
      ((![1] : Fin 1 → ℝ) ⬝ᵥ ![1] + (-2) ≤ -1) ∧
      (-((![1] : Fin 1 → ℝ) ⬝ᵥ ![1] + (-2)) ≤ 1) ∧
      IsReluBigM (-1) 1 (![1] : Fin 1 → ℝ) (-2) ![1] 0 0 := by
  have hdot : (![1] : Fin 1 → ℝ) ⬝ᵥ ![1] = 1 := by simp [dotProduct]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [hdot]; norm_num
  · rw [hdot]; norm_num
  · simp only [isReluBigM_iff, isReluBigMScalar_iff, Optimization.isBinary_iff, hdot]
    norm_num

/-- Feasible negative-bound witness (`M₁ < 0`): with `d = 1`, `w = ![1]`, `b = -2`,
`x = ![3]`, `M₀ = 1`, and `M₁ = -1 < 0`, both pre-activation bounds hold and
`IsReluBigM M₀ M₁ w b x 1 1` is feasible. -/
theorem reluBigM_feasible_neg_M1_witness :
    (-1 : ℝ) < 0 ∧
      ((![1] : Fin 1 → ℝ) ⬝ᵥ ![3] + (-2) ≤ 1) ∧
      (-((![1] : Fin 1 → ℝ) ⬝ᵥ ![3] + (-2)) ≤ -1) ∧
      IsReluBigM 1 (-1) (![1] : Fin 1 → ℝ) (-2) ![3] 1 1 := by
  have hdot : (![1] : Fin 1 → ℝ) ⬝ᵥ ![3] = 3 := by simp [dotProduct]
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [hdot]; norm_num
  · rw [hdot]; norm_num
  · simp only [isReluBigM_iff, isReluBigMScalar_iff, Optimization.isBinary_iff, hdot]
    norm_num

end NegativeBounds

/-! ### 3. Interval Arithmetic, LP-Relaxation Tightening, and MLP Bound Propagation -/

section IntervalAndLpBounds

/-- Interval-arithmetic upper bound on `w ⬝ᵥ x + b` over the box `[L, U]`:
`∑ i, (if 0 < w i then w i * U i else w i * L i) + b`. -/
noncomputable def intervalUpper {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (L U : Fin d → ℝ) : ℝ :=
  (∑ i, if 0 < w i then w i * U i else w i * L i) + b

theorem intervalUpper_def {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (L U : Fin d → ℝ) :
    intervalUpper w b L U = (∑ i, if 0 < w i then w i * U i else w i * L i) + b :=
  rfl

@[simp, grind =]
theorem intervalUpper_zero (w : Fin 0 → ℝ) (b : ℝ) (L U : Fin 0 → ℝ) :
    intervalUpper w b L U = b := by
  simp [intervalUpper_def]

/-- Interval-arithmetic upper bound on `-(w ⬝ᵥ x + b)` over the box `[L, U]`:
`-(∑ i, (if 0 < w i then w i * L i else w i * U i) + b)`. -/
noncomputable def intervalNegUpper {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (L U : Fin d → ℝ) : ℝ :=
  -((∑ i, if 0 < w i then w i * L i else w i * U i) + b)

theorem intervalNegUpper_def {d : ℕ} (w : Fin d → ℝ) (b : ℝ) (L U : Fin d → ℝ) :
    intervalNegUpper w b L U = -((∑ i, if 0 < w i then w i * L i else w i * U i) + b) :=
  rfl

@[simp, grind =]
theorem intervalNegUpper_zero (w : Fin 0 → ℝ) (b : ℝ) (L U : Fin 0 → ℝ) :
    intervalNegUpper w b L U = -b := by
  simp [intervalNegUpper_def]

/-- Interval-arithmetic identity `intervalNegUpper w b L U = intervalUpper (-w) (-b) L U`. -/
theorem intervalNegUpper_eq_intervalUpper_neg {d : ℕ} (w : Fin d → ℝ) (b : ℝ)
    (L U : Fin d → ℝ) :
    intervalNegUpper w b L U = intervalUpper (-w) (-b) L U := by
  rw [intervalNegUpper_def, intervalUpper_def, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Pi.neg_apply]
  split_ifs with h1 h2
  · exfalso; linarith
  · ring
  · ring
  · have hw0 : w i = 0 := by linarith
    simp [hw0]

/-- Soundness of `intervalUpper` over any box `[L, U]`. -/
theorem dotProduct_add_le_intervalUpper {d : ℕ} (w : Fin d → ℝ) (b : ℝ) {L U x : Fin d → ℝ}
    (hx : ∀ i, L i ≤ x i ∧ x i ≤ U i) :
    w ⬝ᵥ x + b ≤ intervalUpper w b L U := by
  rw [intervalUpper_def]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  split_ifs with hw
  · exact mul_le_mul_of_nonneg_left (hx i).2 hw.le
  · exact mul_le_mul_of_nonpos_left (hx i).1 (not_lt.mp hw)

/-- Soundness of `intervalNegUpper` over any box `[L, U]`. -/
theorem neg_dotProduct_add_le_intervalNegUpper {d : ℕ} (w : Fin d → ℝ) (b : ℝ)
    {L U x : Fin d → ℝ} (hx : ∀ i, L i ≤ x i ∧ x i ≤ U i) :
    -(w ⬝ᵥ x + b) ≤ intervalNegUpper w b L U := by
  rw [intervalNegUpper_eq_intervalUpper_neg]
  have h := dotProduct_add_le_intervalUpper (-w) (-b) hx
  rw [neg_dotProduct] at h
  linarith

/-- Exactness of `intervalUpper`: whenever `∀ i, L i ≤ U i`, `intervalUpper w b L U` is
attained at a corner of `[L, U]`. -/
theorem exists_box_mem_dotProduct_add_eq_intervalUpper {d : ℕ} (w : Fin d → ℝ) (b : ℝ)
    {L U : Fin d → ℝ} (hLU : ∀ i, L i ≤ U i) :
    ∃ x : Fin d → ℝ, (∀ i, L i ≤ x i ∧ x i ≤ U i) ∧
      w ⬝ᵥ x + b = intervalUpper w b L U := by
  refine ⟨fun i ↦ if 0 < w i then U i else L i, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨hLU i, le_rfl⟩
    · exact ⟨le_rfl, hLU i⟩
  · rw [intervalUpper_def, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl

/-- Exactness of `intervalNegUpper`: whenever `∀ i, L i ≤ U i`, `intervalNegUpper w b L U` is
attained at a corner of `[L, U]`. -/
theorem exists_box_mem_neg_dotProduct_add_eq_intervalNegUpper {d : ℕ} (w : Fin d → ℝ) (b : ℝ)
    {L U : Fin d → ℝ} (hLU : ∀ i, L i ≤ U i) :
    ∃ x : Fin d → ℝ, (∀ i, L i ≤ x i ∧ x i ≤ U i) ∧
      -(w ⬝ᵥ x + b) = intervalNegUpper w b L U := by
  obtain ⟨x, hx, heq⟩ := exists_box_mem_dotProduct_add_eq_intervalUpper (-w) (-b) hLU
  refine ⟨x, hx, ?_⟩
  rw [intervalNegUpper_eq_intervalUpper_neg]
  rw [neg_dotProduct] at heq
  linarith

/-- LP-relaxation tightening for `M₀`: if `Ω' ⊆ Ω_LP` and `Ω_LP ⊆ {x | ∀ i, L i ≤ x i ∧ x i ≤ U i}`
with `Ω_LP` nonempty, then the LP-relaxation supremum `M₀_LP = sSup ((fun x ↦ w ⬝ᵥ x + b) '' Ω_LP)`
is a valid upper bound on `Ω'` and is at least as tight as `intervalUpper w b L U`. -/
theorem lpUpper_valid_and_le_intervalUpper {d : ℕ} {Ω' Ω_LP : Set (Fin d → ℝ)}
    (w : Fin d → ℝ) (b : ℝ) {L U : Fin d → ℝ}
    (hsub : Ω' ⊆ Ω_LP) (hbox : Ω_LP ⊆ {x | ∀ i, L i ≤ x i ∧ x i ≤ U i})
    (hne : Ω_LP.Nonempty) :
    (∀ x ∈ Ω', w ⬝ᵥ x + b ≤ sSup ((fun x ↦ w ⬝ᵥ x + b) '' Ω_LP)) ∧
      sSup ((fun x ↦ w ⬝ᵥ x + b) '' Ω_LP) ≤ intervalUpper w b L U := by
  have hbdd : BddAbove ((fun x ↦ w ⬝ᵥ x + b) '' Ω_LP) :=
    ⟨intervalUpper w b L U, by
      rintro y ⟨x, hx, rfl⟩
      exact dotProduct_add_le_intervalUpper w b (hbox hx)⟩
  refine ⟨fun x hx ↦ le_csSup hbdd ⟨x, hsub hx, rfl⟩, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact csSup_le ⟨w ⬝ᵥ x₀ + b, x₀, hx₀, rfl⟩ (by
    rintro y ⟨x, hx, rfl⟩
    exact dotProduct_add_le_intervalUpper w b (hbox hx))

/-- LP-relaxation tightening for `M₁`: if `Ω' ⊆ Ω_LP` and
`Ω_LP ⊆ {x | ∀ i, L i ≤ x i ∧ x i ≤ U i}` with `Ω_LP` nonempty, then the LP-relaxation supremum
`M₁_LP = sSup ((fun x ↦ -(w ⬝ᵥ x + b)) '' Ω_LP)` is a valid upper bound on `-(w ⬝ᵥ x + b)` over
`Ω'` and is at least as tight as `intervalNegUpper w b L U`. -/
theorem lpNegUpper_valid_and_le_intervalNegUpper {d : ℕ} {Ω' Ω_LP : Set (Fin d → ℝ)}
    (w : Fin d → ℝ) (b : ℝ) {L U : Fin d → ℝ}
    (hsub : Ω' ⊆ Ω_LP) (hbox : Ω_LP ⊆ {x | ∀ i, L i ≤ x i ∧ x i ≤ U i})
    (hne : Ω_LP.Nonempty) :
    (∀ x ∈ Ω', -(w ⬝ᵥ x + b) ≤ sSup ((fun x ↦ -(w ⬝ᵥ x + b)) '' Ω_LP)) ∧
      sSup ((fun x ↦ -(w ⬝ᵥ x + b)) '' Ω_LP) ≤ intervalNegUpper w b L U := by
  have hbdd : BddAbove ((fun x ↦ -(w ⬝ᵥ x + b)) '' Ω_LP) :=
    ⟨intervalNegUpper w b L U, by
      rintro y ⟨x, hx, rfl⟩
      exact neg_dotProduct_add_le_intervalNegUpper w b (hbox hx)⟩
  refine ⟨fun x hx ↦ le_csSup hbdd ⟨x, hsub hx, rfl⟩, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact csSup_le ⟨-(w ⬝ᵥ x₀ + b), x₀, hx₀, rfl⟩ (by
    rintro y ⟨x, hx, rfl⟩
    exact neg_dotProduct_add_le_intervalNegUpper w b (hbox hx))

/-- Concrete strict-tightening witness over a one-hot simplex constraint in `Fin 2`:
on `Ω_LP = {x | 0 ≤ x 0 ≤ 1 ∧ 0 ≤ x 1 ≤ 1 ∧ x 0 + x 1 = 1}`, the LP bound on `x 0 + x 1` is `1`,
strictly tighter than the box interval bound `2`. -/
theorem lpUpper_strict_simplex_witness :
    let Ω_LP : Set (Fin 2 → ℝ) :=
      {x | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) ∧ x 0 + x 1 = 1}
    let w : Fin 2 → ℝ := ![1, 1]
    let L : Fin 2 → ℝ := ![0, 0]
    let U : Fin 2 → ℝ := ![1, 1]
    sSup ((fun x ↦ w ⬝ᵥ x + 0) '' Ω_LP) = 1 ∧ intervalUpper w 0 L U = 2 := by
  dsimp only
  have heval : ∀ x : Fin 2 → ℝ, (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x + 0 = x 0 + x 1 := fun x ↦ by
    simp [dotProduct, Fin.sum_univ_two]
  have hinter : intervalUpper (![1, 1] : Fin 2 → ℝ) 0 ![0, 0] ![1, 1] = 2 := by
    rw [intervalUpper_def, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, hinter⟩
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hx₀ : x₀ ∈ {x : Fin 2 → ℝ | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) ∧ x 0 + x 1 = 1} := by
    norm_num [x₀]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨(![1, 1] : Fin 2 → ℝ) ⬝ᵥ x₀ + 0, x₀, hx₀, rfl⟩ ?_
    rintro y ⟨x, ⟨_, _, hsum⟩, rfl⟩
    dsimp only
    rw [heval, hsum]
  · refine le_csSup ⟨1, ?_⟩ ⟨x₀, hx₀, by dsimp only; rw [heval]; norm_num [x₀]⟩
    rintro y ⟨x, ⟨_, _, hsum⟩, rfl⟩
    dsimp only
    rw [heval, hsum]

/-- Recursively propagated post-activation interval bounds `(L_i, U_i)` at layer
`i : Fin (k + 1)` of `A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)` with parameters `θ`, starting
from the input box `[L₀, U₀]`. -/
noncomputable def propPostBounds {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) :
    (i : Fin (k + 1)) → (Fin (A.width i.castSucc) → ℝ) × (Fin (A.width i.castSucc) → ℝ) :=
  Fin.induction (L₀, U₀) fun l prev ↦
    (fun j ↦ Real.relu (-intervalNegUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j)
        prev.1 prev.2),
      fun j ↦ Real.relu (intervalUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j)
        prev.1 prev.2))

@[simp, grind =]
theorem propPostBounds_zero {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) :
    propPostBounds A θ L₀ U₀ 0 = (L₀, U₀) :=
  Fin.induction_zero ..

@[simp, grind =]
theorem propPostBounds_succ {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) (l : Fin k) :
    propPostBounds A θ L₀ U₀ l.succ =
      (fun j ↦ Real.relu (-intervalNegUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j)
          (propPostBounds A θ L₀ U₀ l.castSucc).1
          (propPostBounds A θ L₀ U₀ l.castSucc).2),
        fun j ↦ Real.relu (intervalUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j)
          (propPostBounds A θ L₀ U₀ l.castSucc).1
          (propPostBounds A θ L₀ U₀ l.castSucc).2)) :=
  Fin.induction_succ ..

/-- Interval-propagated hidden pre-activation bounds `(lPre, uPre)` at hidden layer `l : Fin k`
of `A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)` starting from input box `[L₀, U₀]`. Here
`uPre j` gives the propagated Big-$M$ bound `M₀` and `-lPre j` gives `M₁`. -/
noncomputable def propPreBounds {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) (l : Fin k) :
    (Fin (A.width l.castSucc.succ) → ℝ) × (Fin (A.width l.castSucc.succ) → ℝ) :=
  let prev := propPostBounds A θ L₀ U₀ l.castSucc
  (fun j ↦ -intervalNegUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j) prev.1 prev.2,
    fun j ↦ intervalUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j) prev.1 prev.2)

theorem propPreBounds_def {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) (l : Fin k) :
    propPreBounds A θ L₀ U₀ l =
      (fun j ↦ -intervalNegUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j)
          (propPostBounds A θ L₀ U₀ l.castSucc).1
          (propPostBounds A θ L₀ U₀ l.castSucc).2,
        fun j ↦ intervalUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j)
          (propPostBounds A θ L₀ U₀ l.castSucc).1
          (propPostBounds A θ L₀ U₀ l.castSucc).2) :=
  rfl

@[simp, grind =]
theorem propPreBounds_fst {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) (l : Fin k)
    (j : Fin (A.width l.castSucc.succ)) :
    (propPreBounds A θ L₀ U₀ l).1 j =
      -intervalNegUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j)
        (propPostBounds A θ L₀ U₀ l.castSucc).1
        (propPostBounds A θ L₀ U₀ l.castSucc).2 :=
  rfl

@[simp, grind =]
theorem propPreBounds_snd {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) (l : Fin k)
    (j : Fin (A.width l.castSucc.succ)) :
    (propPreBounds A θ L₀ U₀ l).2 j =
      intervalUpper ((θ l.castSucc).1 j) ((θ l.castSucc).2 j)
        (propPostBounds A θ L₀ U₀ l.castSucc).1
        (propPostBounds A θ L₀ U₀ l.castSucc).2 :=
  rfl

/-- Interval-propagated affine output bounds `(lOut, uOut)` for
`A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)` starting from input box `[L₀, U₀]`. -/
noncomputable def propOutBounds {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) :
    (Fin (A.width (Fin.last (k + 1))) → ℝ) × (Fin (A.width (Fin.last (k + 1))) → ℝ) :=
  let lastPost := propPostBounds A θ L₀ U₀ (Fin.last k)
  (fun j ↦ -intervalNegUpper ((θ (Fin.last k)).1 j) ((θ (Fin.last k)).2 j)
      lastPost.1 lastPost.2,
    fun j ↦ intervalUpper ((θ (Fin.last k)).1 j) ((θ (Fin.last k)).2 j)
      lastPost.1 lastPost.2)

theorem propOutBounds_def {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ) :
    propOutBounds A θ L₀ U₀ =
      (fun j ↦ -intervalNegUpper ((θ (Fin.last k)).1 j) ((θ (Fin.last k)).2 j)
          (propPostBounds A θ L₀ U₀ (Fin.last k)).1
          (propPostBounds A θ L₀ U₀ (Fin.last k)).2,
        fun j ↦ intervalUpper ((θ (Fin.last k)).1 j) ((θ (Fin.last k)).2 j)
          (propPostBounds A θ L₀ U₀ (Fin.last k)).1
          (propPostBounds A θ L₀ U₀ (Fin.last k)).2) :=
  rfl

@[simp, grind =]
theorem propOutBounds_fst {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ)
    (j : Fin (A.width (Fin.last (k + 1)))) :
    (propOutBounds A θ L₀ U₀).1 j =
      -intervalNegUpper ((θ (Fin.last k)).1 j) ((θ (Fin.last k)).2 j)
        (propPostBounds A θ L₀ U₀ (Fin.last k)).1
        (propPostBounds A θ L₀ U₀ (Fin.last k)).2 :=
  rfl

@[simp, grind =]
theorem propOutBounds_snd {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters) (L₀ U₀ : Fin (A.width 0) → ℝ)
    (j : Fin (A.width (Fin.last (k + 1)))) :
    (propOutBounds A θ L₀ U₀).2 j =
      intervalUpper ((θ (Fin.last k)).1 j) ((θ (Fin.last k)).2 j)
        (propPostBounds A θ L₀ U₀ (Fin.last k)).1
        (propPostBounds A θ L₀ U₀ (Fin.last k)).2 :=
  rfl

/-- Soundness of recursive interval bound propagation along a ReLU `MLPSpec`: for every input `x`
in the box `[L₀, U₀]`, every hidden post-activation `A.evalPrefix θ x i.castSucc`, every hidden
pre-activation, and the network output `A.realize θ x` lie within `propPostBounds`,
`propPreBounds`, and `propOutBounds` respectively. -/
theorem evalPrefix_mem_propBounds {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) (θ : A.Parameters)
    {L₀ U₀ x : Fin (A.width 0) → ℝ} (hx : ∀ j, L₀ j ≤ x j ∧ x j ≤ U₀ j) :
    (∀ (i : Fin (k + 1)) (j : Fin (A.width i.castSucc)),
      (propPostBounds A θ L₀ U₀ i).1 j ≤ A.evalPrefix θ x i.castSucc j ∧
      A.evalPrefix θ x i.castSucc j ≤ (propPostBounds A θ L₀ U₀ i).2 j) ∧
    (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
      (propPreBounds A θ L₀ U₀ l).1 j ≤
        ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) j ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) j ≤
        (propPreBounds A θ L₀ U₀ l).2 j) ∧
    (∀ j,
      (propOutBounds A θ L₀ U₀).1 j ≤ A.realize θ x j ∧
      A.realize θ x j ≤ (propOutBounds A θ L₀ U₀).2 j) := by
  have hpost : ∀ (i : Fin (k + 1)) (j : Fin (A.width i.castSucc)),
      (propPostBounds A θ L₀ U₀ i).1 j ≤ A.evalPrefix θ x i.castSucc j ∧
      A.evalPrefix θ x i.castSucc j ≤ (propPostBounds A θ L₀ U₀ i).2 j := by
    intro i
    induction i using Fin.induction with
    | zero =>
      intro j
      simpa using hx j
    | succ l ih =>
      intro j
      have ha1 := neg_dotProduct_add_le_intervalNegUpper
        ((θ l.castSucc).1 j) ((θ l.castSucc).2 j) (ih)
      have ha2 := dotProduct_add_le_intervalUpper
        ((θ l.castSucc).1 j) ((θ l.castSucc).2 j) (ih)
      have hact_eq : A.evalPrefix θ x l.succ.castSucc j =
          Real.relu (((θ l.castSucc).1 j) ⬝ᵥ A.evalPrefix θ x l.castSucc.castSucc +
            (θ l.castSucc).2 j) := by
        change A.evalPrefix θ x l.castSucc.succ j = _
        rw [A.evalPrefix_succ, A.layerActivation_castSucc, hact l]
        rfl
      rw [propPostBounds_succ, hact_eq]
      exact ⟨Real.relu_mono (neg_le.mp ha1), Real.relu_mono ha2⟩
  refine ⟨hpost, fun l j ↦ ?_, fun j ↦ ?_⟩
  · have ha1 := neg_dotProduct_add_le_intervalNegUpper
      ((θ l.castSucc).1 j) ((θ l.castSucc).2 j) (hpost l.castSucc)
    have ha2 := dotProduct_add_le_intervalUpper
      ((θ l.castSucc).1 j) ((θ l.castSucc).2 j) (hpost l.castSucc)
    refine ⟨?_, ?_⟩
    · simp only [propPreBounds_fst, Pi.add_apply, Matrix.mulVec]
      linarith
    · simp only [propPreBounds_snd, Pi.add_apply, Matrix.mulVec]
      exact ha2
  · have ho1 := neg_dotProduct_add_le_intervalNegUpper
      ((θ (Fin.last k)).1 j) ((θ (Fin.last k)).2 j) (hpost (Fin.last k))
    have ho2 := dotProduct_add_le_intervalUpper
      ((θ (Fin.last k)).1 j) ((θ (Fin.last k)).2 j) (hpost (Fin.last k))
    rw [A.realize_succ]
    refine ⟨?_, ?_⟩
    · simp only [propOutBounds_fst, Pi.add_apply, Matrix.mulVec]
      linarith
    · simp only [propOutBounds_snd, Pi.add_apply, Matrix.mulVec]
      exact ho2

end IntervalAndLpBounds

/-! ### 4. Multi-Layer ReLU MLP Big-$M$ Formulation on `MLPSpec` -/

section MlpBigM

/-- Multi-layer slack-free asymmetric Big-$M$ MILP formulation for a depth-`(k + 1)` ReLU MLP
`A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)` with affine parameters `θ`, Big-$M$ upper bounds
`M₀` and `M₁`, input `x`, hidden activations `h`, binary indicators `α`, and output `y`. -/
def IsMlpBigM {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (θ : A.Parameters)
    (M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (α : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) : Prop :=
  h 0 = x ∧
  (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
    IsReluBigMScalar (M₀ l j) (M₁ l j)
      (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
      (h l.succ j) (α l j)) ∧
  y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2

theorem isMlpBigM_def {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (θ : A.Parameters)
    (M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (α : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsMlpBigM A θ M₀ M₁ x h α y =
      (h 0 = x ∧
        (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
          IsReluBigMScalar (M₀ l j) (M₁ l j)
            (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
            (h l.succ j) (α l j)) ∧
        y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2) :=
  rfl

@[simp, grind =]
theorem isMlpBigM_iff {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (θ : A.Parameters)
    (M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (α : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsMlpBigM A θ M₀ M₁ x h α y ↔
      h 0 = x ∧
      (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
        IsReluBigMScalar (M₀ l j) (M₁ l j)
          (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
          (h l.succ j) (α l j)) ∧
      y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2 :=
  Iff.rfl

/-- Exact bridge between the slack-free `IsMlpBigM` formulation and `Optimization.IsMlpBigMFeasible`
with lower bounds `-(M₁ l j)`, upper bounds `M₀ l j`, trivial output bounds `(y, y)`, and canonical
slacks `h l.succ j - ((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j`. -/
theorem isMlpBigM_iff_isMlpBigMFeasible {k : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)) (θ : A.Parameters)
    (M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (α : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsMlpBigM A θ M₀ M₁ x h α y ↔
      Optimization.IsMlpBigMFeasible A θ (fun l j ↦ -(M₁ l j)) M₀ y y x h
        (fun l j ↦ h l.succ j - ((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
        α y := by
  simp only [isMlpBigM_iff, Optimization.isMlpBigMFeasible_iff,
    isReluBigMScalar_iff_isReluBigMNeuron]
  constructor
  · rintro ⟨hx0, hneurons, hy⟩
    exact ⟨hx0, hneurons, hy, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  · rintro ⟨hx0, hneurons, hy, _⟩
    exact ⟨hx0, hneurons, hy⟩

/-- Any `Optimization.IsMlpBigMFeasible` tuple with bounds `-(M₁ l j)` and `M₀ l j` projects to
`IsMlpBigM` regardless of the output bounds or slack variables. -/
theorem isMlpBigM_of_isMlpBigMFeasible {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)} {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {lOut uOut : Fin (A.width (Fin.last (k + 1))) → ℝ}
    {x : Fin (A.width 0) → ℝ}
    {h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {s α : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {y : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hfeas : Optimization.IsMlpBigMFeasible A θ (fun l j ↦ -(M₁ l j)) M₀ lOut uOut
      x h s α y) :
    IsMlpBigM A θ M₀ M₁ x h α y := by
  refine ⟨hfeas.1, fun l j ↦ ?_, hfeas.2.2.1⟩
  have hn := hfeas.2.1 l j
  have hs : s l j = h l.succ j - ((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j := by
    have heq := (Optimization.isReluBigMNeuron_iff _ _ _ _ _ _).mp hn |>.1
    linarith
  exact (isReluBigMScalar_iff_isReluBigMNeuron _ _ _ _ _).mpr (hs ▸ hn)

/-- Soundness of `IsMlpBigM`: every feasible tuple for a ReLU `MLPSpec` yields the exact
network realization `y = A.realize θ x`, unconditionally in `M₀` and `M₁`. -/
theorem eq_realize_of_isMlpBigM {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {x : Fin (A.width 0) → ℝ}
    {h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {α : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {y : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hfeas : IsMlpBigM A θ M₀ M₁ x h α y) :
    y = A.realize θ x :=
  Optimization.eq_realize_of_isMlpBigMFeasible hact
    ((isMlpBigM_iff_isMlpBigMFeasible A θ M₀ M₁ x h α y).mp hfeas)

/-- Completeness of `IsMlpBigM`: whenever `M₀` and `M₁` bound the forward pre-activations
and their negations along `A.evalPrefix θ x`, there exist hidden activations `h` and binary
indicators `α` witnessing `IsMlpBigM` at `y = A.realize θ x`. -/
theorem exists_isMlpBigM_of_bounds {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {x : Fin (A.width 0) → ℝ}
    (hpre : ∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) j ≤ M₀ l j ∧
      -(((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) j) ≤ M₁ l j) :
    ∃ h α, IsMlpBigM A θ M₀ M₁ x h α (A.realize θ x) := by
  obtain ⟨h, s, α, hfeas⟩ := Optimization.exists_isMlpBigMFeasible_of_bounds hact
    (lBound := fun l j ↦ -(M₁ l j)) (uBound := M₀)
    (lOut := A.realize θ x) (uOut := A.realize θ x)
    (fun l j ↦ ⟨neg_le.mp (hpre l j).2, (hpre l j).1⟩)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  exact ⟨h, α, isMlpBigM_of_isMlpBigMFeasible hfeas⟩

/-- Exact equivalence of `IsMlpBigM` feasibility and `y = A.realize θ x` under valid
pre-activation bounds `M₀` and `M₁`. -/
theorem exists_isMlpBigM_iff {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {M₀ M₁ : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {x : Fin (A.width 0) → ℝ} {y : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hpre : ∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) j ≤ M₀ l j ∧
      -(((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) j) ≤ M₁ l j) :
    (∃ h α, IsMlpBigM A θ M₀ M₁ x h α y) ↔ y = A.realize θ x :=
  ⟨fun ⟨_, _, hfeas⟩ ↦ eq_realize_of_isMlpBigM hact hfeas,
    fun hy ↦ hy ▸ exists_isMlpBigM_of_bounds hact hpre⟩

/-- Box-propagated completeness: for every `x` in an input box `[L₀, U₀]`, the interval bounds
`propPreBounds` supply valid Big-$M$ constants making `IsMlpBigM` feasible at `A.realize θ x`. -/
theorem exists_isMlpBigM_of_box {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {L₀ U₀ x : Fin (A.width 0) → ℝ} (hx : ∀ j, L₀ j ≤ x j ∧ x j ≤ U₀ j) :
    ∃ h α, IsMlpBigM A θ
      (fun l j ↦ (propPreBounds A θ L₀ U₀ l).2 j)
      (fun l j ↦ -(propPreBounds A θ L₀ U₀ l).1 j)
      x h α (A.realize θ x) := by
  have hbounds := (evalPrefix_mem_propBounds hact θ hx).2.1
  exact exists_isMlpBigM_of_bounds hact fun l j ↦
    ⟨(hbounds l j).2, neg_le_neg (hbounds l j).1⟩

/-- Box-propagated exactness: for every `x` in `[L₀, U₀]`, the MILP constraints `IsMlpBigM`
with interval-propagated Big-$M$ constants characterize `y = A.realize θ x`. -/
theorem exists_isMlpBigM_iff_of_box {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {L₀ U₀ x : Fin (A.width 0) → ℝ} (hx : ∀ j, L₀ j ≤ x j ∧ x j ≤ U₀ j)
    {y : Fin (A.width (Fin.last (k + 1))) → ℝ} :
    (∃ h α, IsMlpBigM A θ
      (fun l j ↦ (propPreBounds A θ L₀ U₀ l).2 j)
      (fun l j ↦ -(propPreBounds A θ L₀ U₀ l).1 j)
      x h α y) ↔ y = A.realize θ x := by
  have hbounds := (evalPrefix_mem_propBounds hact θ hx).2.1
  exact exists_isMlpBigM_iff hact fun l j ↦
    ⟨(hbounds l j).2, neg_le_neg (hbounds l j).1⟩

/-- Non-vacuity witness on a nontrivial 2-layer `Fin 2` ReLU MLP over `[0, 1] × [-1, 1]`,
instantiating `IsMlpBigM` with interval-propagated `propPreBounds` and nonzero realization. -/
theorem exists_isMlpBigM_propBounds_fin2 :
    ∃ (A : TauCeti.Neuromanifold.MLPSpec ℝ 2) (θ : A.Parameters)
      (L₀ U₀ x : Fin (A.width 0) → ℝ)
      (h : (i : Fin 2) → Fin (A.width i.castSucc) → ℝ)
      (α : (l : Fin 1) → Fin (A.width l.castSucc.succ) → ℝ),
      (∀ l : Fin 1, A.activation l = Real.relu) ∧
      (∀ j, L₀ j ≤ x j ∧ x j ≤ U₀ j) ∧
      IsMlpBigM A θ
        (fun l j ↦ (propPreBounds A θ L₀ U₀ l).2 j)
        (fun l j ↦ -(propPreBounds A θ L₀ U₀ l).1 j)
        x h α (A.realize θ x) ∧
      A.realize θ x ≠ 0 := by
  let A : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
    { width := fun _ ↦ 2
      activation := fun _ ↦ Real.relu }
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let θ : A.Parameters := fun _ ↦ (I2, 0)
  let L₀ : Fin (A.width 0) → ℝ := ![0, -1]
  let U₀ : Fin (A.width 0) → ℝ := ![1, 1]
  let x : Fin (A.width 0) → ℝ := ![1, -1]
  have hact : ∀ l : Fin 1, A.activation l = Real.relu := fun _ ↦ rfl
  have hx : ∀ j : Fin (A.width 0), L₀ j ≤ x j ∧ x j ≤ U₀ j := fun j ↦ by
    fin_cases j <;> norm_num [L₀, U₀, x]
  obtain ⟨h, α, hfeas⟩ := exists_isMlpBigM_of_box hact hx
  refine ⟨A, θ, L₀, U₀, x, h, α, hact, hx, hfeas, ?_⟩
  intro h0
  have h00 : A.realize θ x 0 = 0 := congrFun h0 0
  rw [A.realize_succ, show (Fin.last 1).castSucc = (0 : Fin 1).castSucc.succ from rfl,
    A.evalPrefix_succ, A.layerActivation_castSucc, hact 0,
    show (0 : Fin 1).castSucc.castSucc = (0 : Fin 3) from rfl, A.evalPrefix_zero] at h00
  simp only [θ, I2, x, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, Fin.isValue] at h00
  norm_num [Real.relu_def] at h00

end MlpBigM

end Papers.arxiv_2110_09569
