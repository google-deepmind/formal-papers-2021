module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian A. Nugroho, Suyash C. Vishnoi,
   Ahmad F. Taha, Christian G. Claudel, and Taposh Banerjee, "Where Should Traffic Sensors Be
   Placed on Highways?", arXiv:2110.00912 (v1), https://arxiv.org/abs/2110.00912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2110_00912.ActmModel

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compact Nonlinear State-Space Representation of the ACTM Highway Model

Formalization of the compact nonlinear discrete-time state-space representation
$$x[k + 1] = A x[k] + G f(x[k], u[k]) + B_{\mathrm{u}} u[k]$$
for stretched highways with on-ramps and off-ramps under standard Lean axioms, together with the
full seven-category matrix and nonlinearity parameterizations and compiling counterexamples
documenting literal typographical slips in the source appendix.

## Main declarations

- **Block-structured nonlinearity carrier**:
  `actmNonlinBlockLen`, `ActmNonlinIdx`, `ActmNonlinVec`, `card_actmNonlinIdx`,
  `sum_fin_actmNonlinBlockLen`.
- **Linear state and boundary-input matrices**:
  `actmLinearMatrix`, `actmLinearMatrix_mulVec_noRamp_zero`,
  `actmLinearMatrix_mulVec_noRamp_last`, `actmLinearMatrix_mulVec_noRamp_interior`,
  `actmLinearMatrix_mulVec_onRamp`, `actmLinearMatrix_mulVec_offRamp`,
  `actmLinearMatrix_mulVec_onRampCell`, `actmLinearMatrix_mulVec_offRampCell`,
  `actmInputMatrix`, `actmInputMatrix_mulVec_noRamp_zero`, `actmInputMatrix_mulVec_noRamp_last`,
  `actmInputMatrix_mulVec_noRamp_interior`, `actmInputMatrix_mulVec_onRamp`,
  `actmInputMatrix_mulVec_offRamp`, `actmInputMatrix_mulVec_onRampCell`,
  `actmInputMatrix_mulVec_offRampCell`.
- **Stacked absolute-value nonlinearity map and block-diagonal distribution matrix**:
  `actmNonlinBlockNat`, `actmNonlinBlock`, `actmNonlinMap`, `actmNonlinDistRowNat`,
  `actmNonlinDistRow`, `actmNonlinDistMatrix`, `actmNonlinDistMatrix_mulVec_apply`,
  `norm_actmNonlinDistMatrix_mulVec_sq_le`.
- **Exact state-space equivalence**:
  `actmNextState_eq_stateSpace`.
- **Source appendix errata witnesses**:
  `exists_highwayA_apdxA_input_double_count_counterexample`,
  `exists_highwayA_apdxA_offRamp_dist_typo_counterexample`.

## Source correspondence

In `arXiv:2110.00912v4`:
- Section `\ref{sec:nonlinearmodel}`, Proposition 1 (`\eqref{eq:state_space_gen}`):
  `actmNextState_eq_stateSpace`.
- Appendix `\ref{apdx:state_space_parameters}`:
  `actmNonlinBlockLen`, `ActmNonlinIdx`, `ActmNonlinVec`, `card_actmNonlinIdx`,
  `actmLinearMatrix`, `actmInputMatrix`, `actmNonlinBlock`, `actmNonlinMap`,
  `actmNonlinDistRow`, `actmNonlinDistMatrix`.

## Formalization Notes

In `arXiv:2110.00912v4`, Appendix `\ref{apdx:state_space_parameters}` contains three routine
algebraic/typographical discrepancies relative to `\eqref{eq:non_linear_state_evolution}` and
`\eqref{eq:state_space_gen}`:
1. In $f_{7,1}$ (`i = 1`), the printed term $2 f_{\mathrm{in}}$ duplicates the linear boundary
   inflow $\frac{T}{2 l} f_{\mathrm{in}}$ already contributed by $(B_{\mathrm{u}} u)_1$, while the
   displayed piecewise definition of $B_{\mathrm{u}}$ writes the product entries
   $\frac{T}{2 l} f_{\mathrm{in}}$, $-\frac{T}{2 l} f_{\mathrm{out}}$, $\frac{T}{2 l} \hat{f}_k$,
   and $-\frac{T}{2 l} \check{f}_k$ of $B_{\mathrm{u}} u$ in place of the constant matrix entries
   $\pm \frac{T}{2 l}$ of $B_{\mathrm{u}} \in \mathbb{R}^{n \times m_{\mathrm{in}}}$. Verified by
   `exists_highwayA_apdxA_input_double_count_counterexample`.
2. In row $G_i$ for an off-ramp cell $i = N + N_I + \bar{i}$, the seventh entry inside the factor
   $\frac{T v_f}{4}$ is printed as the inverted fraction $\frac{T}{4 v_f}$ rather than
   $\frac{4}{T v_f}$ (needed so that $G_{i,7} = 1$ multiplies the constant offset $f_{7,i}$).
   Verified by `exists_highwayA_apdxA_offRamp_dist_typo_counterexample`.
3. In $f_{3,N}$ and $f_{3,i}$ (off-ramp cell), $\check{\sigma}$ denotes the unclamped affine
   expression $w_c(\rho_m - \check{\rho})$ from Section `\ref{sec:nonlinearmodel}`, matching
   $f_{3,i}$ on interior ramp-free segments and $f_{5,i}$ on off-ramp mainline segments.
-/

@[expose] public section

namespace Papers.arxiv_2110_00912

open Matrix

/-! ### 1. Block Lengths and Stacked Nonlinearity Carrier -/

/-- Block dimension of the local nonlinearity subvector $f_i$ attached to state coordinate `idx`. -/
def actmNonlinBlockLen (m : ℕ) : ActmStateIdx m → ℕ
  | Sum.inl i =>
    if i.val = 0 then 7
    else if i.val = 3 * m then 7
    else if i.val % 3 = 1 then 9
    else if i.val % 3 = 2 then 8
    else 9
  | Sum.inr (Sum.inl _) => 5
  | Sum.inr (Sum.inr _) => 7

@[simp]
theorem actmNonlinBlockLen_noRamp_zero (m : ℕ) :
    actmNonlinBlockLen m (Sum.inl (noRampMainlineIdx 0)) = 7 := rfl

@[simp]
theorem actmNonlinBlockLen_noRamp_last (m : ℕ) :
    actmNonlinBlockLen m (Sum.inl (noRampMainlineIdx (Fin.last m))) = 7 := by
  simp only [actmNonlinBlockLen, val_noRampMainlineIdx, Fin.val_last, ↓reduceIte, ite_self]

@[simp]
theorem actmNonlinBlockLen_noRamp_interior {m : ℕ} {q : Fin (m + 1)}
    (hq0 : 0 < q.val) (hqm : q.val < m) :
    actmNonlinBlockLen m (Sum.inl (noRampMainlineIdx q)) = 9 := by
  have h1 : 3 * q.val ≠ 0 := by omega
  have h2 : 3 * q.val ≠ 3 * m := by omega
  have h3 : (3 * q.val) % 3 ≠ 1 := by omega
  have h4 : (3 * q.val) % 3 ≠ 2 := by omega
  simp only [actmNonlinBlockLen, val_noRampMainlineIdx, h1, h2, h3, h4, ↓reduceIte]

theorem actmNonlinBlockLen_noRamp_castSucc_of_pos {m : ℕ} {q : Fin m} (hq : 0 < q.val) :
    actmNonlinBlockLen m (Sum.inl (noRampMainlineIdx q.castSucc)) = 9 :=
  actmNonlinBlockLen_noRamp_interior hq q.isLt

@[simp]
theorem actmNonlinBlockLen_onRamp {m : ℕ} (q : Fin m) :
    actmNonlinBlockLen m (Sum.inl (onRampMainlineIdx q)) = 9 := by
  have h1 : 3 * q.val + 1 ≠ 0 := by omega
  have h2 : 3 * q.val + 1 ≠ 3 * m := by omega
  have h3 : (3 * q.val + 1) % 3 = 1 := by omega
  simp only [actmNonlinBlockLen, val_onRampMainlineIdx, h1, h2, h3, ↓reduceIte]

@[simp]
theorem actmNonlinBlockLen_offRamp {m : ℕ} (q : Fin m) :
    actmNonlinBlockLen m (Sum.inl (offRampMainlineIdx q)) = 8 := by
  have h1 : 3 * q.val + 2 ≠ 0 := by omega
  have h2 : 3 * q.val + 2 ≠ 3 * m := by omega
  have h4 : (3 * q.val + 2) % 3 = 2 := by omega
  simp only [actmNonlinBlockLen, val_offRampMainlineIdx, h1, h2, h4, ↓reduceIte]
  decide

@[simp]
theorem actmNonlinBlockLen_onRampCell {m : ℕ} (q : Fin m) :
    actmNonlinBlockLen m (Sum.inr (Sum.inl q)) = 5 := rfl

@[simp]
theorem actmNonlinBlockLen_offRampCell {m : ℕ} (q : Fin m) :
    actmNonlinBlockLen m (Sum.inr (Sum.inr q)) = 7 := rfl

/-- Dependent sigma index type of the stacked ACTM nonlinearity vector
$f(x, u) \in \mathbb{R}^g$. -/
abbrev ActmNonlinIdx (m : ℕ) := Σ idx : ActmStateIdx m, Fin (actmNonlinBlockLen m idx)

/-- Euclidean space $\mathbb{R}^g$ carrying the stacked ACTM nonlinearity vector $f(x, u)$. -/
abbrev ActmNonlinVec (m : ℕ) := EuclideanSpace ℝ (ActmNonlinIdx m)

/-- Reindexing of a block sum over `Fin (actmNonlinBlockLen m idx)` to `Finset.range n`. -/
theorem sum_fin_actmNonlinBlockLen {m n : ℕ} {idx : ActmStateIdx m}
    (h : actmNonlinBlockLen m idx = n) (g : ℕ → ℝ) :
    (∑ r : Fin (actmNonlinBlockLen m idx), g r.val) = ∑ k ∈ Finset.range n, g k := by
  subst h
  exact Fin.sum_univ_eq_sum_range g _

private noncomputable def mainlineDecompEquiv (m : ℕ) :
    (Fin (m + 1) ⊕ Fin m ⊕ Fin m) ≃ ActmMainlineIdx m := by
  refine Equiv.ofBijective (fun s ↦ match s with
    | Sum.inl q => noRampMainlineIdx q
    | Sum.inr (Sum.inl q) => onRampMainlineIdx q
    | Sum.inr (Sum.inr q) => offRampMainlineIdx q) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩
  rintro (q₁ | q₁ | q₁) (q₂ | q₂ | q₂) h
  · exact congrArg Sum.inl (noRampMainlineIdx_injective h)
  · exact absurd h (noRampMainlineIdx_ne_onRampMainlineIdx q₁ q₂)
  · exact absurd h (noRampMainlineIdx_ne_offRampMainlineIdx q₁ q₂)
  · exact absurd h (onRampMainlineIdx_ne_noRampMainlineIdx q₁ q₂)
  · exact congrArg (Sum.inr ∘ Sum.inl) (onRampMainlineIdx_injective h)
  · exact absurd h (onRampMainlineIdx_ne_offRampMainlineIdx q₁ q₂)
  · exact absurd h (offRampMainlineIdx_ne_noRampMainlineIdx q₁ q₂)
  · exact absurd h (offRampMainlineIdx_ne_onRampMainlineIdx q₁ q₂)
  · exact congrArg (Sum.inr ∘ Sum.inr) (offRampMainlineIdx_injective h)

/-- Total stacked nonlinearity dimension `g = 38 * m + 5` for any stretched highway with `1 ≤ m`. -/
theorem card_actmNonlinIdx {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card (ActmNonlinIdx m) = 38 * m + 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Fintype.card_sigma]
  simp only [Fintype.sum_sum_type, actmNonlinBlockLen_onRampCell, actmNonlinBlockLen_offRampCell,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Equiv.sum_comp (mainlineDecompEquiv (k + 1))]
  simp only [mainlineDecompEquiv, Equiv.ofBijective_apply, Fintype.sum_sum_type,
    actmNonlinBlockLen_onRamp, actmNonlinBlockLen_offRamp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_castSucc, actmNonlinBlockLen_noRamp_last, Fin.sum_univ_succ,
    Fin.castSucc_zero, actmNonlinBlockLen_noRamp_zero]
  have hint : ∑ i : Fin k,
      actmNonlinBlockLen (k + 1) (Sum.inl (noRampMainlineIdx i.succ.castSucc)) = 9 * k := by
    have hterm : ∀ i : Fin k,
        actmNonlinBlockLen (k + 1) (Sum.inl (noRampMainlineIdx i.succ.castSucc)) = 9 := fun i ↦
      actmNonlinBlockLen_noRamp_interior (by simp) (by simp)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [hint]; omega

/-! ### 2. Linear State Matrix `A` and Boundary-Input Matrix `B_u` -/

/-- Linear state-transition matrix $A \in \mathbb{R}^{n \times n}$ of the compact ACTM state-space
representation across all seven mainline and ramp row types. -/
noncomputable def actmLinearMatrix {m : ℕ} (H : ActmHighway m) :
    Matrix (ActmStateIdx m) (ActmStateIdx m) ℝ := fun row col ↦
  let T := H.timeStep
  let l := H.segLen
  match row with
  | Sum.inl i =>
    if i.val = 0 then
      if col = Sum.inl i then 1 - (T / (4 * l)) * (H.vf + H.wc)
      else if hm : 0 < m then
        let q0 : Fin m := ⟨0, hm⟩
        if col = Sum.inl (onRampMainlineIdx q0) then (T / (4 * l)) * (H.wc - H.xi q0 / 2)
        else if col = Sum.inr (Sum.inl q0) then (T / (4 * l)) * H.vf
        else 0
      else 0
    else if hiN : i.val = 3 * m then
      if col = Sum.inl i then 1 - (T / (4 * l)) * (H.vf + H.wc)
      else if hm : 0 < m then
        let qm1 : Fin m := ⟨m - 1, by omega⟩
        if col = Sum.inl (offRampMainlineIdx qm1) then (T * H.barBeta qm1 / (8 * l)) * H.vf
        else if col = Sum.inr (Sum.inr qm1) then -(T * H.barBeta qm1 / (4 * l * H.beta qm1)) * H.wc
        else 0
      else 0
    else if h1 : i.val % 3 = 1 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      if col = Sum.inl (noRampMainlineIdx q.castSucc) then (T / (4 * l)) * H.vf
      else if col = Sum.inl i then 1 - (T / (4 * l)) * (H.vf + H.wc + H.xi q / 2)
      else if col = Sum.inl (offRampMainlineIdx q) then (T / (4 * l)) * H.wc
      else if col = Sum.inr (Sum.inl q) then (T / (4 * l)) * H.vf
      else 0
    else if h2 : i.val % 3 = 2 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      if col = Sum.inl (onRampMainlineIdx q) then (T / (4 * l)) * H.vf
      else if col = Sum.inl i then 1 - (T / (4 * l)) * (H.vf / 2 + H.wc)
      else if col = Sum.inl (noRampMainlineIdx q.succ) then (T / (4 * l * H.barBeta q)) * H.wc
      else if col = Sum.inr (Sum.inr q) then (T / (4 * l * H.beta q)) * H.wc
      else 0
    else
      let qm1 : Fin m := ⟨i.val / 3 - 1, by omega⟩
      let q0 : Fin m := ⟨i.val / 3, by omega⟩
      if col = Sum.inl (offRampMainlineIdx qm1) then (T * H.barBeta qm1 / (8 * l)) * H.vf
      else if col = Sum.inl i then 1 - (T / (4 * l)) * (H.vf + H.wc)
      else if col = Sum.inl (onRampMainlineIdx q0) then (T / (4 * l)) * (H.wc - H.xi q0 / 2)
      else if col = Sum.inr (Sum.inl q0) then (T / (4 * l)) * H.vf
      else if col = Sum.inr (Sum.inr qm1) then -(T * H.barBeta qm1 / (4 * l * H.beta qm1)) * H.wc
      else 0
  | Sum.inr (Sum.inl q) =>
    if col = Sum.inr (Sum.inl q) then 1 - (T / (2 * l)) * (H.vf + H.wc / 2)
    else if col = Sum.inl (onRampMainlineIdx q) then (T * H.xi q) / (4 * l)
    else 0
  | Sum.inr (Sum.inr q) =>
    if col = Sum.inr (Sum.inr q) then 1 - (T / (4 * l)) * (H.vf + H.wc)
    else if col = Sum.inl (offRampMainlineIdx q) then (T * H.beta q / (8 * l)) * H.vf
    else if col = Sum.inl (noRampMainlineIdx q.succ) then
      -(T * H.beta q / (4 * l * H.barBeta q)) * H.wc
    else 0

private lemma sum_two_cols {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    {c₁ c₂ : ι} (h12 : c₁ ≠ c₂) (a₁ a₂ : ℝ) :
    (∑ col, (if col = c₁ then a₁ else if col = c₂ then a₂ else 0) * v col) =
      a₁ * v c₁ + a₂ * v c₂ := by
  have hsplit : ∀ col, (if col = c₁ then a₁ else if col = c₂ then a₂ else 0) * v col =
      (if c₁ = col then a₁ * v col else 0) + (if c₂ = col then a₂ * v col else 0) := by
    intro col; split_ifs <;> subst_vars <;> simp_all
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_three_cols {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    {c₁ c₂ c₃ : ι} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) (a₁ a₂ a₃ : ℝ) :
    (∑ col, (if col = c₁ then a₁ else if col = c₂ then a₂ else if col = c₃ then a₃ else 0) *
        v col) = a₁ * v c₁ + a₂ * v c₂ + a₃ * v c₃ := by
  have hsplit : ∀ col,
      (if col = c₁ then a₁ else if col = c₂ then a₂ else if col = c₃ then a₃ else 0) * v col =
        (if c₁ = col then a₁ * v col else 0) + (if c₂ = col then a₂ * v col else 0) +
        (if c₃ = col then a₃ * v col else 0) := by
    intro col; split_ifs <;> subst_vars <;> simp_all
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_four_cols {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    {c₁ c₂ c₃ c₄ : ι} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄)
    (h23 : c₂ ≠ c₃) (h24 : c₂ ≠ c₄) (h34 : c₃ ≠ c₄) (a₁ a₂ a₃ a₄ : ℝ) :
    (∑ col, (if col = c₁ then a₁ else if col = c₂ then a₂ else if col = c₃ then a₃
        else if col = c₄ then a₄ else 0) * v col) =
      a₁ * v c₁ + a₂ * v c₂ + a₃ * v c₃ + a₄ * v c₄ := by
  have hsplit : ∀ col,
      (if col = c₁ then a₁ else if col = c₂ then a₂ else if col = c₃ then a₃
        else if col = c₄ then a₄ else 0) * v col =
        (if c₁ = col then a₁ * v col else 0) + (if c₂ = col then a₂ * v col else 0) +
        (if c₃ = col then a₃ * v col else 0) + (if c₄ = col then a₄ * v col else 0) := by
    intro col; split_ifs <;> subst_vars <;> simp_all
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_five_cols {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    {c₁ c₂ c₃ c₄ c₅ : ι} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h14 : c₁ ≠ c₄) (h15 : c₁ ≠ c₅)
    (h23 : c₂ ≠ c₃) (h24 : c₂ ≠ c₄) (h25 : c₂ ≠ c₅) (h34 : c₃ ≠ c₄) (h35 : c₃ ≠ c₅)
    (h45 : c₄ ≠ c₅) (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (∑ col, (if col = c₁ then a₁ else if col = c₂ then a₂ else if col = c₃ then a₃
        else if col = c₄ then a₄ else if col = c₅ then a₅ else 0) * v col) =
      a₁ * v c₁ + a₂ * v c₂ + a₃ * v c₃ + a₄ * v c₄ + a₅ * v c₅ := by
  have hsplit : ∀ col,
      (if col = c₁ then a₁ else if col = c₂ then a₂ else if col = c₃ then a₃
        else if col = c₄ then a₄ else if col = c₅ then a₅ else 0) * v col =
        (if c₁ = col then a₁ * v col else 0) + (if c₂ = col then a₂ * v col else 0) +
        (if c₃ = col then a₃ * v col else 0) + (if c₄ = col then a₄ * v col else 0) +
        (if c₅ = col then a₅ * v col else 0) := by
    intro col; split_ifs <;> subst_vars <;> simp_all
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem actmLinearMatrix_mulVec_noRamp_zero {m : ℕ} (H : ActmHighway m) (hm : 1 ≤ m)
    (v : ActmStateIdx m → ℝ) :
    (actmLinearMatrix H *ᵥ v) (Sum.inl (noRampMainlineIdx 0)) =
      (1 - (H.timeStep / (4 * H.segLen)) * (H.vf + H.wc)) * v (Sum.inl (noRampMainlineIdx 0)) +
        ((H.timeStep / (4 * H.segLen)) * (H.wc - H.xi ⟨0, hm⟩ / 2)) *
          v (Sum.inl (onRampMainlineIdx ⟨0, hm⟩)) +
        ((H.timeStep / (4 * H.segLen)) * H.vf) * v (Sum.inr (Sum.inl ⟨0, hm⟩)) := by
  have hm0 : 0 < m := hm
  simp only [Matrix.mulVec, dotProduct, actmLinearMatrix, val_noRampMainlineIdx, Fin.val_zero,
    Nat.mul_zero, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hm0)]
  exact sum_three_cols v (by simp) (by simp) (by simp) _ _ _

theorem actmLinearMatrix_mulVec_noRamp_last {m : ℕ} (H : ActmHighway m) (hm : 1 ≤ m)
    (v : ActmStateIdx m → ℝ) :
    (actmLinearMatrix H *ᵥ v) (Sum.inl (noRampMainlineIdx (Fin.last m))) =
      (1 - (H.timeStep / (4 * H.segLen)) * (H.vf + H.wc)) *
          v (Sum.inl (noRampMainlineIdx (Fin.last m))) +
        (H.timeStep * H.barBeta ⟨m - 1, by omega⟩ / (8 * H.segLen) * H.vf) *
          v (Sum.inl (offRampMainlineIdx ⟨m - 1, by omega⟩)) +
        (-(H.timeStep * H.barBeta ⟨m - 1, by omega⟩ /
            (4 * H.segLen * H.beta ⟨m - 1, by omega⟩)) * H.wc) *
          v (Sum.inr (Sum.inr ⟨m - 1, by omega⟩)) := by
  have hne : (noRampMainlineIdx (Fin.last m)).val ≠ 0 := by
    rw [val_noRampMainlineIdx, Fin.val_last]; omega
  have heq : (noRampMainlineIdx (Fin.last m)).val = 3 * m := by
    rw [val_noRampMainlineIdx, Fin.val_last]
  have hm0 : 0 < m := hm
  simp only [Matrix.mulVec, dotProduct, actmLinearMatrix, hne, ↓reduceIte,
    dite_eq_left_of_eq_true (eq_true heq), dite_eq_left_of_eq_true (eq_true hm0)]
  exact sum_three_cols v (by simp) (by simp) (by simp) _ _ _

private lemma noRampMainlineIdx_interior_props {m : ℕ} {q : Fin (m + 1)}
    (hq0 : 0 < q.val) (hqm : q.val < m) :
    (noRampMainlineIdx q).val ≠ 0 ∧ (noRampMainlineIdx q).val ≠ 3 * m ∧
      (noRampMainlineIdx q).val % 3 ≠ 1 ∧ (noRampMainlineIdx q).val % 3 ≠ 2 ∧
      (noRampMainlineIdx q).val / 3 = q.val :=
  ⟨by rw [val_noRampMainlineIdx]; omega, by rw [val_noRampMainlineIdx]; omega,
    by rw [noRampMainlineIdx_mod_three]; decide, by rw [noRampMainlineIdx_mod_three]; decide,
    by rw [val_noRampMainlineIdx]; omega⟩

private lemma onRampMainlineIdx_props {m : ℕ} (q : Fin m) :
    (onRampMainlineIdx q).val ≠ 0 ∧ (onRampMainlineIdx q).val ≠ 3 * m ∧
      (onRampMainlineIdx q).val % 3 = 1 ∧ (onRampMainlineIdx q).val / 3 = q.val :=
  ⟨by rw [val_onRampMainlineIdx]; omega, by rw [val_onRampMainlineIdx]; omega,
    onRampMainlineIdx_mod_three q, by rw [val_onRampMainlineIdx]; omega⟩

private lemma offRampMainlineIdx_props {m : ℕ} (q : Fin m) :
    (offRampMainlineIdx q).val ≠ 0 ∧ (offRampMainlineIdx q).val ≠ 3 * m ∧
      (offRampMainlineIdx q).val % 3 ≠ 1 ∧ (offRampMainlineIdx q).val % 3 = 2 ∧
      (offRampMainlineIdx q).val / 3 = q.val :=
  ⟨by rw [val_offRampMainlineIdx]; omega, by rw [val_offRampMainlineIdx]; omega,
    by rw [offRampMainlineIdx_mod_three]; decide, offRampMainlineIdx_mod_three q,
    by rw [val_offRampMainlineIdx]; omega⟩

theorem actmLinearMatrix_mulVec_noRamp_interior {m : ℕ} (H : ActmHighway m)
    (v : ActmStateIdx m → ℝ) {q : Fin (m + 1)} (hq0 : 0 < q.val) (hqm : q.val < m) :
    (actmLinearMatrix H *ᵥ v) (Sum.inl (noRampMainlineIdx q)) =
      (H.timeStep * H.barBeta ⟨q.val - 1, by omega⟩ / (8 * H.segLen) * H.vf) *
          v (Sum.inl (offRampMainlineIdx ⟨q.val - 1, by omega⟩)) +
        (1 - (H.timeStep / (4 * H.segLen)) * (H.vf + H.wc)) *
          v (Sum.inl (noRampMainlineIdx q)) +
        ((H.timeStep / (4 * H.segLen)) * (H.wc - H.xi ⟨q.val, hqm⟩ / 2)) *
          v (Sum.inl (onRampMainlineIdx ⟨q.val, hqm⟩)) +
        ((H.timeStep / (4 * H.segLen)) * H.vf) * v (Sum.inr (Sum.inl ⟨q.val, hqm⟩)) +
        (-(H.timeStep * H.barBeta ⟨q.val - 1, by omega⟩ /
            (4 * H.segLen * H.beta ⟨q.val - 1, by omega⟩)) * H.wc) *
          v (Sum.inr (Sum.inr ⟨q.val - 1, by omega⟩)) := by
  obtain ⟨h0, hN, h1, h2, hdiv⟩ := noRampMainlineIdx_interior_props hq0 hqm
  simp only [Matrix.mulVec, dotProduct, actmLinearMatrix, h0, ↓reduceIte,
    dite_eq_right_of_eq_false (eq_false hN), dite_eq_right_of_eq_false (eq_false h1),
    dite_eq_right_of_eq_false (eq_false h2), hdiv]
  refine sum_five_cols v (by simp) ?_ (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) _ _ _ _ _
  intro h
  have hv := congrArg (fun s : ActmStateIdx m ↦ match s with | Sum.inl j => j.val | _ => 0) h
  simp only [val_offRampMainlineIdx, val_onRampMainlineIdx] at hv; omega

@[simp]
theorem actmLinearMatrix_mulVec_onRamp {m : ℕ} (H : ActmHighway m) (v : ActmStateIdx m → ℝ)
    (q : Fin m) :
    (actmLinearMatrix H *ᵥ v) (Sum.inl (onRampMainlineIdx q)) =
      ((H.timeStep / (4 * H.segLen)) * H.vf) * v (Sum.inl (noRampMainlineIdx q.castSucc)) +
        (1 - (H.timeStep / (4 * H.segLen)) * (H.vf + H.wc + H.xi q / 2)) *
          v (Sum.inl (onRampMainlineIdx q)) +
        ((H.timeStep / (4 * H.segLen)) * H.wc) * v (Sum.inl (offRampMainlineIdx q)) +
        ((H.timeStep / (4 * H.segLen)) * H.vf) * v (Sum.inr (Sum.inl q)) := by
  obtain ⟨h0, hN, h1, hdiv⟩ := onRampMainlineIdx_props q
  simp only [Matrix.mulVec, dotProduct, actmLinearMatrix, h0, ↓reduceIte,
    dite_eq_right_of_eq_false (eq_false hN), dite_eq_left_of_eq_true (eq_true h1), hdiv]
  exact sum_four_cols v (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) _ _ _ _

@[simp]
theorem actmLinearMatrix_mulVec_offRamp {m : ℕ} (H : ActmHighway m) (v : ActmStateIdx m → ℝ)
    (q : Fin m) :
    (actmLinearMatrix H *ᵥ v) (Sum.inl (offRampMainlineIdx q)) =
      ((H.timeStep / (4 * H.segLen)) * H.vf) * v (Sum.inl (onRampMainlineIdx q)) +
        (1 - (H.timeStep / (4 * H.segLen)) * (H.vf / 2 + H.wc)) *
          v (Sum.inl (offRampMainlineIdx q)) +
        ((H.timeStep / (4 * H.segLen * H.barBeta q)) * H.wc) *
          v (Sum.inl (noRampMainlineIdx q.succ)) +
        ((H.timeStep / (4 * H.segLen * H.beta q)) * H.wc) * v (Sum.inr (Sum.inr q)) := by
  obtain ⟨h0, hN, h1, h2, hdiv⟩ := offRampMainlineIdx_props q
  simp only [Matrix.mulVec, dotProduct, actmLinearMatrix, h0, ↓reduceIte,
    dite_eq_right_of_eq_false (eq_false hN), dite_eq_right_of_eq_false (eq_false h1),
    dite_eq_left_of_eq_true (eq_true h2), hdiv]
  exact sum_four_cols v (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) _ _ _ _

@[simp]
theorem actmLinearMatrix_mulVec_onRampCell {m : ℕ} (H : ActmHighway m) (v : ActmStateIdx m → ℝ)
    (q : Fin m) :
    (actmLinearMatrix H *ᵥ v) (Sum.inr (Sum.inl q)) =
      (1 - (H.timeStep / (2 * H.segLen)) * (H.vf + H.wc / 2)) * v (Sum.inr (Sum.inl q)) +
        ((H.timeStep * H.xi q) / (4 * H.segLen)) * v (Sum.inl (onRampMainlineIdx q)) := by
  simp only [Matrix.mulVec, dotProduct, actmLinearMatrix]
  exact sum_two_cols v (by simp) _ _

@[simp]
theorem actmLinearMatrix_mulVec_offRampCell {m : ℕ} (H : ActmHighway m) (v : ActmStateIdx m → ℝ)
    (q : Fin m) :
    (actmLinearMatrix H *ᵥ v) (Sum.inr (Sum.inr q)) =
      (1 - (H.timeStep / (4 * H.segLen)) * (H.vf + H.wc)) * v (Sum.inr (Sum.inr q)) +
        ((H.timeStep * H.beta q / (8 * H.segLen)) * H.vf) * v (Sum.inl (offRampMainlineIdx q)) +
        (-(H.timeStep * H.beta q / (4 * H.segLen * H.barBeta q)) * H.wc) *
          v (Sum.inl (noRampMainlineIdx q.succ)) := by
  simp only [Matrix.mulVec, dotProduct, actmLinearMatrix]
  exact sum_three_cols v (by simp) (by simp) (by simp) _ _ _

/-- Constant external boundary-input matrix
$B_{\mathrm{u}} \in \mathbb{R}^{n \times m_{\mathrm{in}}}$ mapping boundary demands and supplies
$u[k]$ into the ACTM state evolution. -/
noncomputable def actmInputMatrix {m : ℕ} (H : ActmHighway m) :
    Matrix (ActmStateIdx m) (ActmInputIdx m) ℝ := fun row col ↦
  match row, col with
  | Sum.inl i, Sum.inl 0 => if i.val = 0 then H.timeStep / (2 * H.segLen) else 0
  | Sum.inl i, Sum.inl 1 => if i.val = 3 * m then -(H.timeStep / (2 * H.segLen)) else 0
  | Sum.inr (Sum.inl q), Sum.inr (Sum.inl q') =>
    if q = q' then H.timeStep / (2 * H.segLen) else 0
  | Sum.inr (Sum.inr q), Sum.inr (Sum.inr q') =>
    if q = q' then -(H.timeStep / (2 * H.segLen)) else 0
  | _, _ => 0

theorem actmInputMatrix_mulVec_noRamp_zero {m : ℕ} (H : ActmHighway m) (hm : 1 ≤ m)
    (u : ActmInputIdx m → ℝ) :
    (actmInputMatrix H *ᵥ u) (Sum.inl (noRampMainlineIdx 0)) =
      (H.timeStep / (2 * H.segLen)) * u (Sum.inl 0) := by
  have hne : (0 : ℕ) ≠ 3 * m := by omega
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, actmInputMatrix,
    val_noRampMainlineIdx, Fin.val_zero, Nat.mul_zero, ↓reduceIte, hne, zero_mul, add_zero,
    Finset.sum_const_zero]

theorem actmInputMatrix_mulVec_noRamp_last {m : ℕ} (H : ActmHighway m) (hm : 1 ≤ m)
    (u : ActmInputIdx m → ℝ) :
    (actmInputMatrix H *ᵥ u) (Sum.inl (noRampMainlineIdx (Fin.last m))) =
      -(H.timeStep / (2 * H.segLen)) * u (Sum.inl 1) := by
  have hne : 3 * m ≠ 0 := by omega
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, actmInputMatrix,
    val_noRampMainlineIdx, Fin.val_last, ↓reduceIte, hne, zero_mul, zero_add, add_zero,
    Finset.sum_const_zero]

theorem actmInputMatrix_mulVec_noRamp_interior {m : ℕ} (H : ActmHighway m)
    (u : ActmInputIdx m → ℝ) {q : Fin (m + 1)} (hq0 : 0 < q.val) (hqm : q.val < m) :
    (actmInputMatrix H *ᵥ u) (Sum.inl (noRampMainlineIdx q)) = 0 := by
  have h0 : 3 * q.val ≠ 0 := by omega
  have hN : 3 * q.val ≠ 3 * m := by omega
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, actmInputMatrix,
    val_noRampMainlineIdx, h0, hN, ↓reduceIte, zero_mul, add_zero, Finset.sum_const_zero]

@[simp]
theorem actmInputMatrix_mulVec_onRamp {m : ℕ} (H : ActmHighway m) (u : ActmInputIdx m → ℝ)
    (q : Fin m) :
    (actmInputMatrix H *ᵥ u) (Sum.inl (onRampMainlineIdx q)) = 0 := by
  have h0 : 3 * q.val + 1 ≠ 0 := by omega
  have hN : 3 * q.val + 1 ≠ 3 * m := by omega
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, actmInputMatrix,
    val_onRampMainlineIdx, h0, hN, ↓reduceIte, zero_mul, add_zero, Finset.sum_const_zero]

@[simp]
theorem actmInputMatrix_mulVec_offRamp {m : ℕ} (H : ActmHighway m) (u : ActmInputIdx m → ℝ)
    (q : Fin m) :
    (actmInputMatrix H *ᵥ u) (Sum.inl (offRampMainlineIdx q)) = 0 := by
  have h0 : 3 * q.val + 2 ≠ 0 := by omega
  have hN : 3 * q.val + 2 ≠ 3 * m := by omega
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, actmInputMatrix,
    val_offRampMainlineIdx, h0, hN, ↓reduceIte, zero_mul, add_zero, Finset.sum_const_zero]

@[simp]
theorem actmInputMatrix_mulVec_onRampCell {m : ℕ} (H : ActmHighway m) (u : ActmInputIdx m → ℝ)
    (q : Fin m) :
    (actmInputMatrix H *ᵥ u) (Sum.inr (Sum.inl q)) =
      (H.timeStep / (2 * H.segLen)) * u (Sum.inr (Sum.inl q)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, actmInputMatrix, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

@[simp]
theorem actmInputMatrix_mulVec_offRampCell {m : ℕ} (H : ActmHighway m) (u : ActmInputIdx m → ℝ)
    (q : Fin m) :
    (actmInputMatrix H *ᵥ u) (Sum.inr (Sum.inr q)) =
      -(H.timeStep / (2 * H.segLen)) * u (Sum.inr (Sum.inr q)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, actmInputMatrix, zero_mul,
    Finset.sum_const_zero, zero_add, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### 3. Nonlinearity Blocks `f(x, u)` and Distribution Matrix `G` -/

/-- Natural-indexed local nonlinearity coordinate $f_{k+1, \mathrm{idx}}(x, u)$ across all seven
ACTM mainline and ramp row types. -/
noncomputable def actmNonlinBlockNat {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (idx : ActmStateIdx m) (k : ℕ) : ℝ :=
  let T := H.timeStep
  let l := H.segLen
  match idx with
  | Sum.inl i =>
    if i.val = 0 then
      if hm : 0 < m then
        let q0 : Fin m := ⟨0, hm⟩
        let ip1 := onRampMainlineIdx q0
        let ρ1 := x (Sum.inl i)
        let ρ2 := x (Sum.inl ip1)
        let ρHat := x (Sum.inr (Sum.inl q0))
        let ξ := H.xi q0
        match k with
        | 0 => (1 / (H.wc * l)) * |u (Sum.inl 0) - actmSegSupply H x i|
        | 1 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x i - actmSegSupply H x ip1|
        | 2 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρ1) - H.vf * H.rhoc|
        | 3 => (1 / (H.vf * l)) * |H.vf * ρ1 - H.vf * H.rhoc|
        | 4 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρ2) - H.vf * H.rhoc|
        | 5 => (1 / (H.vf * H.wc * l)) *
            |H.vf * ρHat - (ξ / H.wc) * min (H.wc * (H.rhom - ρ2)) (H.vf * H.rhoc)|
        | 6 => (T / (4 * l)) * ((ξ / (2 * H.wc) - 1) * H.vf * H.rhoc + (ξ / 2) * H.rhom)
        | _ => 0
      else 0
    else if hiN : i.val = 3 * m then
      if hm : 0 < m then
        let qm1 : Fin m := ⟨m - 1, by omega⟩
        let im1 := offRampMainlineIdx qm1
        let ρPrev := x (Sum.inl im1)
        let ρN := x (Sum.inl i)
        let ρCheck := x (Sum.inr (Sum.inr qm1))
        let β := H.beta qm1
        let βBar := H.barBeta qm1
        match k with
        | 0 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x im1 - actmSegSupply H x i|
        | 1 => (1 / (H.vf * l)) * |actmSegDemand H x i - u (Sum.inl 1)|
        | 2 => (1 / (H.vf * H.wc * l)) *
            |βBar * min (H.vf * ρPrev) (H.vf * H.rhoc) -
              (βBar / β) * (H.wc * (H.rhom - ρCheck))|
        | 3 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρN) - H.vf * H.rhoc|
        | 4 => (1 / (H.vf * l)) * |H.vf * ρN - H.vf * H.rhoc|
        | 5 => (1 / (H.vf * l)) * |H.vf * ρPrev - H.vf * H.rhoc|
        | 6 => (T / (4 * l)) * ((βBar / 2) * H.vf * H.rhoc + (βBar / β + 1) * H.wc * H.rhom)
        | _ => 0
      else 0
    else if h1 : i.val % 3 = 1 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      let im1 := noRampMainlineIdx q.castSucc
      let ip1 := offRampMainlineIdx q
      let ρPrev := x (Sum.inl im1)
      let ρCurr := x (Sum.inl i)
      let ρNext := x (Sum.inl ip1)
      let ρHat := x (Sum.inr (Sum.inl q))
      let ξ := H.xi q
      match k with
      | 0 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x im1 - actmSegSupply H x i|
      | 1 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x i - actmSegSupply H x ip1|
      | 2 => (1 / (H.vf * l)) * |H.vf * ρPrev - H.vf * H.rhoc|
      | 3 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρCurr) - H.vf * H.rhoc|
      | 4 => (1 / (H.vf * l)) * |H.vf * ρCurr - H.vf * H.rhoc|
      | 5 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρNext) - H.vf * H.rhoc|
      | 6 => (1 / (H.vf * H.wc * l)) *
          |H.vf * ρHat - (ξ / H.wc) * min (H.wc * (H.rhom - ρCurr)) (H.vf * H.rhoc)|
      | 7 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρCurr) - H.vf * H.rhoc|
      | 8 => (T * ξ / (8 * l)) * (H.rhom + H.vf * H.rhoc / H.wc)
      | _ => 0
    else if h2 : i.val % 3 = 2 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      let im1 := onRampMainlineIdx q
      let ip1 := noRampMainlineIdx q.succ
      let ρPrev := x (Sum.inl im1)
      let ρCurr := x (Sum.inl i)
      let ρNext := x (Sum.inl ip1)
      let ρCheck := x (Sum.inr (Sum.inr q))
      let β := H.beta q
      let βBar := H.barBeta q
      match k with
      | 0 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x im1 - actmSegSupply H x i|
      | 1 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x i - actmSegSupply H x ip1|
      | 2 => (1 / (H.vf * l)) * |H.vf * ρPrev - H.vf * H.rhoc|
      | 3 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρCurr) - H.vf * H.rhoc|
      | 4 => (1 / (H.vf * H.wc * l)) *
          |min (H.vf * ρCurr) (H.vf * H.rhoc) - (1 / β) * (H.wc * (H.rhom - ρCheck))|
      | 5 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρNext) - H.vf * H.rhoc|
      | 6 => (1 / (H.vf * l)) * |H.vf * ρCurr - H.vf * H.rhoc|
      | 7 => (T / (4 * l)) *
          ((3 / 2 - 1 / βBar) * H.vf * H.rhoc + (1 - 1 / β - 1 / βBar) * H.wc * H.rhom)
      | _ => 0
    else
      let qm1 : Fin m := ⟨i.val / 3 - 1, by omega⟩
      let q0 : Fin m := ⟨i.val / 3, by omega⟩
      let im1 := offRampMainlineIdx qm1
      let ip1 := onRampMainlineIdx q0
      let ρPrev := x (Sum.inl im1)
      let ρCurr := x (Sum.inl i)
      let ρNext := x (Sum.inl ip1)
      let ρHat := x (Sum.inr (Sum.inl q0))
      let ρCheck := x (Sum.inr (Sum.inr qm1))
      let β := H.beta qm1
      let βBar := H.barBeta qm1
      let ξ := H.xi q0
      match k with
      | 0 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x im1 - actmSegSupply H x i|
      | 1 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x i - actmSegSupply H x ip1|
      | 2 => (1 / (H.vf * H.wc * l)) *
          |βBar * min (H.vf * ρPrev) (H.vf * H.rhoc) -
            (βBar / β) * (H.wc * (H.rhom - ρCheck))|
      | 3 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρCurr) - H.vf * H.rhoc|
      | 4 => (1 / (H.vf * l)) * |H.vf * ρCurr - H.vf * H.rhoc|
      | 5 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρNext) - H.vf * H.rhoc|
      | 6 => (1 / (H.vf * H.wc * l)) *
          |H.vf * ρHat - (ξ / H.wc) * min (H.wc * (H.rhom - ρNext)) (H.vf * H.rhoc)|
      | 7 => (1 / (H.vf * l)) * |H.vf * ρPrev - H.vf * H.rhoc|
      | 8 => (T / (4 * l)) *
          ((βBar / 2 + ξ / (2 * H.wc) - 1) * H.vf * H.rhoc +
            (βBar / β + ξ / (2 * H.wc)) * H.wc * H.rhom)
      | _ => 0
  | Sum.inr (Sum.inl q) =>
    let j := onRampMainlineIdx q
    let ρj := x (Sum.inl j)
    let ρHat := x (Sum.inr (Sum.inl q))
    let fHat := u (Sum.inr (Sum.inl q))
    let ξ := H.xi q
    match k with
    | 0 => (1 / (H.wc * l)) * |mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc ρHat - fHat|
    | 1 => (1 / (H.vf * H.wc * l)) *
        |H.vf * ρHat - (ξ / H.wc) * min (H.wc * (H.rhom - ρj)) (H.vf * H.rhoc)|
    | 2 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρHat) - H.vf * H.rhoc|
    | 3 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρj) - H.vf * H.rhoc|
    | 4 => (T / (2 * l)) *
        ((1 / 2 - ξ / (2 * H.wc)) * H.vf * H.rhoc + (1 / 2 - ξ / (2 * H.wc)) * H.wc * H.rhom)
    | _ => 0
  | Sum.inr (Sum.inr q) =>
    let j := offRampMainlineIdx q
    let jp1 := noRampMainlineIdx q.succ
    let ρj := x (Sum.inl j)
    let ρjp1 := x (Sum.inl jp1)
    let ρCheck := x (Sum.inr (Sum.inr q))
    let fCheck := u (Sum.inr (Sum.inr q))
    let β := H.beta q
    let βBar := H.barBeta q
    match k with
    | 0 => (1 / (H.vf * H.wc * l)) * |actmSegDemand H x j - actmSegSupply H x jp1|
    | 1 => (1 / (H.vf * l)) * |mainlineDemandNoRamp H.vf H.rhoc ρCheck - fCheck|
    | 2 => (1 / (H.vf * H.wc * l)) *
        |min (H.vf * ρj) (H.vf * H.rhoc) - (1 / β) * (H.wc * (H.rhom - ρCheck))|
    | 3 => (1 / (H.wc * l)) * |H.wc * (H.rhom - ρjp1) - H.vf * H.rhoc|
    | 4 => (1 / (H.vf * l)) * |H.vf * ρCheck - H.vf * H.rhoc|
    | 5 => (1 / (H.vf * l)) * |H.vf * ρj - H.vf * H.rhoc|
    | 6 => (T / (2 * l)) *
        ((β / 4 + β / (2 * βBar) - 1 / 2) * H.vf * H.rhoc +
          (1 / 2 + β / (2 * βBar)) * H.wc * H.rhom)
    | _ => 0

/-- Local nonlinearity subvector $f_i(x, u) \in \mathbb{R}^{g_i}$ attached to state coordinate
`idx`. -/
noncomputable def actmNonlinBlock {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (idx : ActmStateIdx m) (r : Fin (actmNonlinBlockLen m idx)) : ℝ :=
  actmNonlinBlockNat H x u idx r.val

@[simp]
theorem actmNonlinBlock_apply {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (idx : ActmStateIdx m) (r : Fin (actmNonlinBlockLen m idx)) :
    actmNonlinBlock H x u idx r = actmNonlinBlockNat H x u idx r.val := rfl

/-- Stacked Euclidean nonlinearity map $f : \mathbb{R}^n \times \mathbb{R}^{m_{\mathrm{in}}} \to
\mathbb{R}^g$ of the compact ACTM state-space representation. -/
noncomputable def actmNonlinMap {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) : ActmNonlinVec m :=
  WithLp.toLp 2 fun p ↦ actmNonlinBlock H x u p.1 p.2

theorem actmNonlinMap_def {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m) :
    actmNonlinMap H x u = WithLp.toLp 2 fun p ↦ actmNonlinBlock H x u p.1 p.2 := rfl

@[simp]
theorem actmNonlinMap_apply {m : ℕ} (H : ActmHighway m) (x : ActmState m) (u : ActmInput m)
    (p : ActmNonlinIdx m) :
    actmNonlinMap H x u p = actmNonlinBlockNat H x u p.1 p.2.val := rfl

theorem actmNonlinBlockNat_noRamp_zero {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (hm : 1 ≤ m) (k : ℕ) :
    actmNonlinBlockNat H x u (Sum.inl (noRampMainlineIdx 0)) k =
      let q0 : Fin m := ⟨0, hm⟩
      let ip1 := onRampMainlineIdx q0
      let ρ1 := x (Sum.inl (noRampMainlineIdx 0))
      let ρ2 := x (Sum.inl ip1)
      let ρHat := x (Sum.inr (Sum.inl q0))
      let ξ := H.xi q0
      match k with
      | 0 => (1 / (H.wc * H.segLen)) * |u (Sum.inl 0) - actmSegSupply H x (noRampMainlineIdx 0)|
      | 1 => (1 / (H.vf * H.wc * H.segLen)) *
          |actmSegDemand H x (noRampMainlineIdx 0) - actmSegSupply H x ip1|
      | 2 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρ1) - H.vf * H.rhoc|
      | 3 => (1 / (H.vf * H.segLen)) * |H.vf * ρ1 - H.vf * H.rhoc|
      | 4 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρ2) - H.vf * H.rhoc|
      | 5 => (1 / (H.vf * H.wc * H.segLen)) *
          |H.vf * ρHat - (ξ / H.wc) * min (H.wc * (H.rhom - ρ2)) (H.vf * H.rhoc)|
      | 6 => (H.timeStep / (4 * H.segLen)) *
          ((ξ / (2 * H.wc) - 1) * H.vf * H.rhoc + (ξ / 2) * H.rhom)
      | _ => 0 := by
  have hm0 : 0 < m := hm
  simp only [actmNonlinBlockNat, val_noRampMainlineIdx, Fin.val_zero, Nat.mul_zero, ↓reduceIte,
    dite_eq_left_of_eq_true (eq_true hm0)]

theorem actmNonlinBlockNat_noRamp_last {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (hm : 1 ≤ m) (k : ℕ) :
    actmNonlinBlockNat H x u (Sum.inl (noRampMainlineIdx (Fin.last m))) k =
      let qm1 : Fin m := ⟨m - 1, by omega⟩
      let im1 := offRampMainlineIdx qm1
      let iN := noRampMainlineIdx (Fin.last m)
      let ρPrev := x (Sum.inl im1)
      let ρN := x (Sum.inl iN)
      let ρCheck := x (Sum.inr (Sum.inr qm1))
      let β := H.beta qm1
      let βBar := H.barBeta qm1
      match k with
      | 0 => (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x im1 - actmSegSupply H x iN|
      | 1 => (1 / (H.vf * H.segLen)) * |actmSegDemand H x iN - u (Sum.inl 1)|
      | 2 => (1 / (H.vf * H.wc * H.segLen)) *
          |βBar * min (H.vf * ρPrev) (H.vf * H.rhoc) -
            (βBar / β) * (H.wc * (H.rhom - ρCheck))|
      | 3 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρN) - H.vf * H.rhoc|
      | 4 => (1 / (H.vf * H.segLen)) * |H.vf * ρN - H.vf * H.rhoc|
      | 5 => (1 / (H.vf * H.segLen)) * |H.vf * ρPrev - H.vf * H.rhoc|
      | 6 => (H.timeStep / (4 * H.segLen)) *
          ((βBar / 2) * H.vf * H.rhoc + (βBar / β + 1) * H.wc * H.rhom)
      | _ => 0 := by
  have h0 : (noRampMainlineIdx (Fin.last m)).val ≠ 0 := by
    rw [val_noRampMainlineIdx, Fin.val_last]; omega
  have hN : (noRampMainlineIdx (Fin.last m)).val = 3 * m := by
    rw [val_noRampMainlineIdx, Fin.val_last]
  have hm0 : 0 < m := hm
  simp only [actmNonlinBlockNat, h0, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hN),
    dite_eq_left_of_eq_true (eq_true hm0)]

theorem actmNonlinBlockNat_noRamp_interior {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) {q : Fin (m + 1)} (hq0 : 0 < q.val) (hqm : q.val < m) (k : ℕ) :
    actmNonlinBlockNat H x u (Sum.inl (noRampMainlineIdx q)) k =
      let qm1 : Fin m := ⟨q.val - 1, by omega⟩
      let q0 : Fin m := ⟨q.val, hqm⟩
      let im1 := offRampMainlineIdx qm1
      let i := noRampMainlineIdx q
      let ip1 := onRampMainlineIdx q0
      let ρPrev := x (Sum.inl im1)
      let ρCurr := x (Sum.inl i)
      let ρNext := x (Sum.inl ip1)
      let ρHat := x (Sum.inr (Sum.inl q0))
      let ρCheck := x (Sum.inr (Sum.inr qm1))
      let β := H.beta qm1
      let βBar := H.barBeta qm1
      let ξ := H.xi q0
      match k with
      | 0 => (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x im1 - actmSegSupply H x i|
      | 1 => (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x i - actmSegSupply H x ip1|
      | 2 => (1 / (H.vf * H.wc * H.segLen)) *
          |βBar * min (H.vf * ρPrev) (H.vf * H.rhoc) -
            (βBar / β) * (H.wc * (H.rhom - ρCheck))|
      | 3 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρCurr) - H.vf * H.rhoc|
      | 4 => (1 / (H.vf * H.segLen)) * |H.vf * ρCurr - H.vf * H.rhoc|
      | 5 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρNext) - H.vf * H.rhoc|
      | 6 => (1 / (H.vf * H.wc * H.segLen)) *
          |H.vf * ρHat - (ξ / H.wc) * min (H.wc * (H.rhom - ρNext)) (H.vf * H.rhoc)|
      | 7 => (1 / (H.vf * H.segLen)) * |H.vf * ρPrev - H.vf * H.rhoc|
      | 8 => (H.timeStep / (4 * H.segLen)) *
          ((βBar / 2 + ξ / (2 * H.wc) - 1) * H.vf * H.rhoc +
            (βBar / β + ξ / (2 * H.wc)) * H.wc * H.rhom)
      | _ => 0 := by
  obtain ⟨h0, hN, h1, h2, hdiv⟩ := noRampMainlineIdx_interior_props hq0 hqm
  simp only [actmNonlinBlockNat, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), hdiv]

@[simp]
theorem actmNonlinBlockNat_onRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (q : Fin m) (k : ℕ) :
    actmNonlinBlockNat H x u (Sum.inl (onRampMainlineIdx q)) k =
      let im1 := noRampMainlineIdx q.castSucc
      let i := onRampMainlineIdx q
      let ip1 := offRampMainlineIdx q
      let ρPrev := x (Sum.inl im1)
      let ρCurr := x (Sum.inl i)
      let ρNext := x (Sum.inl ip1)
      let ρHat := x (Sum.inr (Sum.inl q))
      let ξ := H.xi q
      match k with
      | 0 => (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x im1 - actmSegSupply H x i|
      | 1 => (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x i - actmSegSupply H x ip1|
      | 2 => (1 / (H.vf * H.segLen)) * |H.vf * ρPrev - H.vf * H.rhoc|
      | 3 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρCurr) - H.vf * H.rhoc|
      | 4 => (1 / (H.vf * H.segLen)) * |H.vf * ρCurr - H.vf * H.rhoc|
      | 5 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρNext) - H.vf * H.rhoc|
      | 6 => (1 / (H.vf * H.wc * H.segLen)) *
          |H.vf * ρHat - (ξ / H.wc) * min (H.wc * (H.rhom - ρCurr)) (H.vf * H.rhoc)|
      | 7 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρCurr) - H.vf * H.rhoc|
      | 8 => (H.timeStep * ξ / (8 * H.segLen)) * (H.rhom + H.vf * H.rhoc / H.wc)
      | _ => 0 := by
  obtain ⟨h0, hN, h1, hdiv⟩ := onRampMainlineIdx_props q
  simp only [actmNonlinBlockNat, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_left_of_eq_true (eq_true h1), hdiv]

@[simp]
theorem actmNonlinBlockNat_offRamp {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (q : Fin m) (k : ℕ) :
    actmNonlinBlockNat H x u (Sum.inl (offRampMainlineIdx q)) k =
      let im1 := onRampMainlineIdx q
      let i := offRampMainlineIdx q
      let ip1 := noRampMainlineIdx q.succ
      let ρPrev := x (Sum.inl im1)
      let ρCurr := x (Sum.inl i)
      let ρNext := x (Sum.inl ip1)
      let ρCheck := x (Sum.inr (Sum.inr q))
      let β := H.beta q
      let βBar := H.barBeta q
      match k with
      | 0 => (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x im1 - actmSegSupply H x i|
      | 1 => (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x i - actmSegSupply H x ip1|
      | 2 => (1 / (H.vf * H.segLen)) * |H.vf * ρPrev - H.vf * H.rhoc|
      | 3 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρCurr) - H.vf * H.rhoc|
      | 4 => (1 / (H.vf * H.wc * H.segLen)) *
          |min (H.vf * ρCurr) (H.vf * H.rhoc) - (1 / β) * (H.wc * (H.rhom - ρCheck))|
      | 5 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρNext) - H.vf * H.rhoc|
      | 6 => (1 / (H.vf * H.segLen)) * |H.vf * ρCurr - H.vf * H.rhoc|
      | 7 => (H.timeStep / (4 * H.segLen)) *
          ((3 / 2 - 1 / βBar) * H.vf * H.rhoc + (1 - 1 / β - 1 / βBar) * H.wc * H.rhom)
      | _ => 0 := by
  obtain ⟨h0, hN, h1, h2, hdiv⟩ := offRampMainlineIdx_props q
  simp only [actmNonlinBlockNat, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2), hdiv]

@[simp]
theorem actmNonlinBlockNat_onRampCell {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (q : Fin m) (k : ℕ) :
    actmNonlinBlockNat H x u (Sum.inr (Sum.inl q)) k =
      let j := onRampMainlineIdx q
      let ρj := x (Sum.inl j)
      let ρHat := x (Sum.inr (Sum.inl q))
      let fHat := u (Sum.inr (Sum.inl q))
      let ξ := H.xi q
      match k with
      | 0 => (1 / (H.wc * H.segLen)) *
          |mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc ρHat - fHat|
      | 1 => (1 / (H.vf * H.wc * H.segLen)) *
          |H.vf * ρHat - (ξ / H.wc) * min (H.wc * (H.rhom - ρj)) (H.vf * H.rhoc)|
      | 2 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρHat) - H.vf * H.rhoc|
      | 3 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρj) - H.vf * H.rhoc|
      | 4 => (H.timeStep / (2 * H.segLen)) *
          ((1 / 2 - ξ / (2 * H.wc)) * H.vf * H.rhoc +
            (1 / 2 - ξ / (2 * H.wc)) * H.wc * H.rhom)
      | _ => 0 := rfl

@[simp]
theorem actmNonlinBlockNat_offRampCell {m : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) (q : Fin m) (k : ℕ) :
    actmNonlinBlockNat H x u (Sum.inr (Sum.inr q)) k =
      let j := offRampMainlineIdx q
      let jp1 := noRampMainlineIdx q.succ
      let ρj := x (Sum.inl j)
      let ρjp1 := x (Sum.inl jp1)
      let ρCheck := x (Sum.inr (Sum.inr q))
      let fCheck := u (Sum.inr (Sum.inr q))
      let β := H.beta q
      let βBar := H.barBeta q
      match k with
      | 0 => (1 / (H.vf * H.wc * H.segLen)) * |actmSegDemand H x j - actmSegSupply H x jp1|
      | 1 => (1 / (H.vf * H.segLen)) * |mainlineDemandNoRamp H.vf H.rhoc ρCheck - fCheck|
      | 2 => (1 / (H.vf * H.wc * H.segLen)) *
          |min (H.vf * ρj) (H.vf * H.rhoc) - (1 / β) * (H.wc * (H.rhom - ρCheck))|
      | 3 => (1 / (H.wc * H.segLen)) * |H.wc * (H.rhom - ρjp1) - H.vf * H.rhoc|
      | 4 => (1 / (H.vf * H.segLen)) * |H.vf * ρCheck - H.vf * H.rhoc|
      | 5 => (1 / (H.vf * H.segLen)) * |H.vf * ρj - H.vf * H.rhoc|
      | 6 => (H.timeStep / (2 * H.segLen)) *
          ((β / 4 + β / (2 * βBar) - 1 / 2) * H.vf * H.rhoc +
            (1 / 2 + β / (2 * βBar)) * H.wc * H.rhom)
      | _ => 0 := rfl

/-- Natural-indexed entry $G_{\mathrm{idx}, k+1}$ of the local row vector $G_i$ in the
block-diagonal nonlinearity distribution matrix $G \in \mathbb{R}^{n \times g}$. -/
noncomputable def actmNonlinDistRowNat {m : ℕ} (H : ActmHighway m) (idx : ActmStateIdx m)
    (k : ℕ) : ℝ :=
  let T := H.timeStep
  match idx with
  | Sum.inl i =>
    if i.val = 0 then
      if hm : 0 < m then
        let q0 : Fin m := ⟨0, hm⟩
        (T * H.vf * H.wc / 4) * match k with
          | 0 => -(2 / H.vf)
          | 1 => 2
          | 2 => -(1 / H.vf)
          | 3 => 1 / H.wc
          | 4 => 1 / H.vf - H.xi q0 / (2 * H.vf * H.wc)
          | 5 => -1
          | 6 => 4 / (T * H.vf * H.wc)
          | _ => 0
      else 0
    else if hiN : i.val = 3 * m then
      if hm : 0 < m then
        let qm1 : Fin m := ⟨m - 1, by omega⟩
        (T * H.vf * H.wc / 4) * match k with
          | 0 => -2
          | 1 => 2 / H.wc
          | 2 => -1
          | 3 => -(1 / H.vf)
          | 4 => 1 / H.wc
          | 5 => -(H.barBeta qm1 / (2 * H.wc))
          | 6 => 4 / (T * H.vf * H.wc)
          | _ => 0
      else 0
    else if h1 : i.val % 3 = 1 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      (T * H.vf * H.wc / 4) * match k with
        | 0 => -2
        | 1 => 2
        | 2 => -(1 / H.wc)
        | 3 => -(1 / H.vf)
        | 4 => 1 / H.wc
        | 5 => 1 / H.vf
        | 6 => -1
        | 7 => -(H.xi q / (2 * H.vf * H.wc))
        | 8 => 4 / (T * H.vf * H.wc)
        | _ => 0
    else if h2 : i.val % 3 = 2 then
      let q : Fin m := ⟨i.val / 3, by omega⟩
      (T * H.vf * H.wc / 4) * match k with
        | 0 => -2
        | 1 => 2 / H.barBeta q
        | 2 => -(1 / H.wc)
        | 3 => -(1 / H.vf)
        | 4 => 1
        | 5 => 1 / (H.vf * H.barBeta q)
        | 6 => 1 / (2 * H.wc)
        | 7 => 4 / (T * H.vf * H.wc)
        | _ => 0
    else
      let qm1 : Fin m := ⟨i.val / 3 - 1, by omega⟩
      let q0 : Fin m := ⟨i.val / 3, by omega⟩
      (T * H.vf * H.wc / 4) * match k with
        | 0 => -2
        | 1 => 2
        | 2 => -1
        | 3 => -(1 / H.vf)
        | 4 => 1 / H.wc
        | 5 => 1 / H.vf - H.xi q0 / (2 * H.vf * H.wc)
        | 6 => -1
        | 7 => -(H.barBeta qm1 / (2 * H.wc))
        | 8 => 4 / (T * H.vf * H.wc)
        | _ => 0
  | Sum.inr (Sum.inl q) =>
    (T * H.wc / 4) * match k with
      | 0 => -2
      | 1 => 2 * H.vf
      | 2 => -1
      | 3 => H.xi q / H.wc
      | 4 => 4 / (T * H.wc)
      | _ => 0
  | Sum.inr (Sum.inr q) =>
    (T * H.vf / 4) * match k with
      | 0 => -(2 * H.wc * H.beta q / H.barBeta q)
      | 1 => 2
      | 2 => -(H.wc * H.beta q)
      | 3 => -(H.wc * H.beta q / (H.vf * H.barBeta q))
      | 4 => 1
      | 5 => -(H.beta q / 2)
      | 6 => 4 / (T * H.vf)
      | _ => 0

/-- Local distribution row vector $G_i \in \mathbb{R}^{1 \times g_i}$ attached to state coordinate
`idx`. -/
noncomputable def actmNonlinDistRow {m : ℕ} (H : ActmHighway m) (idx : ActmStateIdx m)
    (r : Fin (actmNonlinBlockLen m idx)) : ℝ :=
  actmNonlinDistRowNat H idx r.val

@[simp]
theorem actmNonlinDistRow_apply {m : ℕ} (H : ActmHighway m) (idx : ActmStateIdx m)
    (r : Fin (actmNonlinBlockLen m idx)) :
    actmNonlinDistRow H idx r = actmNonlinDistRowNat H idx r.val := rfl

theorem actmNonlinDistRowNat_noRamp_zero {m : ℕ} (H : ActmHighway m) (hm : 1 ≤ m) (k : ℕ) :
    actmNonlinDistRowNat H (Sum.inl (noRampMainlineIdx 0)) k =
      (H.timeStep * H.vf * H.wc / 4) * match k with
        | 0 => -(2 / H.vf)
        | 1 => 2
        | 2 => -(1 / H.vf)
        | 3 => 1 / H.wc
        | 4 => 1 / H.vf - H.xi ⟨0, hm⟩ / (2 * H.vf * H.wc)
        | 5 => -1
        | 6 => 4 / (H.timeStep * H.vf * H.wc)
        | _ => 0 := by
  have hm0 : 0 < m := hm
  simp only [actmNonlinDistRowNat, val_noRampMainlineIdx, Fin.val_zero, Nat.mul_zero, ↓reduceIte,
    dite_eq_left_of_eq_true (eq_true hm0)]

theorem actmNonlinDistRowNat_noRamp_last {m : ℕ} (H : ActmHighway m) (hm : 1 ≤ m) (k : ℕ) :
    actmNonlinDistRowNat H (Sum.inl (noRampMainlineIdx (Fin.last m))) k =
      (H.timeStep * H.vf * H.wc / 4) * match k with
        | 0 => -2
        | 1 => 2 / H.wc
        | 2 => -1
        | 3 => -(1 / H.vf)
        | 4 => 1 / H.wc
        | 5 => -(H.barBeta ⟨m - 1, by omega⟩ / (2 * H.wc))
        | 6 => 4 / (H.timeStep * H.vf * H.wc)
        | _ => 0 := by
  have h0 : (noRampMainlineIdx (Fin.last m)).val ≠ 0 := by
    rw [val_noRampMainlineIdx, Fin.val_last]; omega
  have hN : (noRampMainlineIdx (Fin.last m)).val = 3 * m := by
    rw [val_noRampMainlineIdx, Fin.val_last]
  have hm0 : 0 < m := hm
  simp only [actmNonlinDistRowNat, h0, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hN),
    dite_eq_left_of_eq_true (eq_true hm0)]

theorem actmNonlinDistRowNat_noRamp_interior {m : ℕ} (H : ActmHighway m)
    {q : Fin (m + 1)} (hq0 : 0 < q.val) (hqm : q.val < m) (k : ℕ) :
    actmNonlinDistRowNat H (Sum.inl (noRampMainlineIdx q)) k =
      (H.timeStep * H.vf * H.wc / 4) * match k with
        | 0 => -2
        | 1 => 2
        | 2 => -1
        | 3 => -(1 / H.vf)
        | 4 => 1 / H.wc
        | 5 => 1 / H.vf - H.xi ⟨q.val, hqm⟩ / (2 * H.vf * H.wc)
        | 6 => -1
        | 7 => -(H.barBeta ⟨q.val - 1, by omega⟩ / (2 * H.wc))
        | 8 => 4 / (H.timeStep * H.vf * H.wc)
        | _ => 0 := by
  obtain ⟨h0, hN, h1, h2, hdiv⟩ := noRampMainlineIdx_interior_props hq0 hqm
  simp only [actmNonlinDistRowNat, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), hdiv]

@[simp]
theorem actmNonlinDistRowNat_onRamp {m : ℕ} (H : ActmHighway m) (q : Fin m) (k : ℕ) :
    actmNonlinDistRowNat H (Sum.inl (onRampMainlineIdx q)) k =
      (H.timeStep * H.vf * H.wc / 4) * match k with
        | 0 => -2
        | 1 => 2
        | 2 => -(1 / H.wc)
        | 3 => -(1 / H.vf)
        | 4 => 1 / H.wc
        | 5 => 1 / H.vf
        | 6 => -1
        | 7 => -(H.xi q / (2 * H.vf * H.wc))
        | 8 => 4 / (H.timeStep * H.vf * H.wc)
        | _ => 0 := by
  obtain ⟨h0, hN, h1, hdiv⟩ := onRampMainlineIdx_props q
  simp only [actmNonlinDistRowNat, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_left_of_eq_true (eq_true h1), hdiv]

@[simp]
theorem actmNonlinDistRowNat_offRamp {m : ℕ} (H : ActmHighway m) (q : Fin m) (k : ℕ) :
    actmNonlinDistRowNat H (Sum.inl (offRampMainlineIdx q)) k =
      (H.timeStep * H.vf * H.wc / 4) * match k with
        | 0 => -2
        | 1 => 2 / H.barBeta q
        | 2 => -(1 / H.wc)
        | 3 => -(1 / H.vf)
        | 4 => 1
        | 5 => 1 / (H.vf * H.barBeta q)
        | 6 => 1 / (2 * H.wc)
        | 7 => 4 / (H.timeStep * H.vf * H.wc)
        | _ => 0 := by
  obtain ⟨h0, hN, h1, h2, hdiv⟩ := offRampMainlineIdx_props q
  simp only [actmNonlinDistRowNat, h0, ↓reduceIte, dite_eq_right_of_eq_false (eq_false hN),
    dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2), hdiv]

@[simp]
theorem actmNonlinDistRowNat_onRampCell {m : ℕ} (H : ActmHighway m) (q : Fin m) (k : ℕ) :
    actmNonlinDistRowNat H (Sum.inr (Sum.inl q)) k =
      (H.timeStep * H.wc / 4) * match k with
        | 0 => -2
        | 1 => 2 * H.vf
        | 2 => -1
        | 3 => H.xi q / H.wc
        | 4 => 4 / (H.timeStep * H.wc)
        | _ => 0 := rfl

@[simp]
theorem actmNonlinDistRowNat_offRampCell {m : ℕ} (H : ActmHighway m) (q : Fin m) (k : ℕ) :
    actmNonlinDistRowNat H (Sum.inr (Sum.inr q)) k =
      (H.timeStep * H.vf / 4) * match k with
        | 0 => -(2 * H.wc * H.beta q / H.barBeta q)
        | 1 => 2
        | 2 => -(H.wc * H.beta q)
        | 3 => -(H.wc * H.beta q / (H.vf * H.barBeta q))
        | 4 => 1
        | 5 => -(H.beta q / 2)
        | 6 => 4 / (H.timeStep * H.vf)
        | _ => 0 := rfl

/-- Block-diagonal nonlinearity distribution matrix $G \in \mathbb{R}^{n \times g}$ placing each
row vector $G_i$ on the `idx`-th diagonal block. -/
noncomputable def actmNonlinDistMatrix {m : ℕ} (H : ActmHighway m) :
    Matrix (ActmStateIdx m) (ActmNonlinIdx m) ℝ := fun idx p ↦
  if h : p.1 = idx then actmNonlinDistRow H idx (h ▸ p.2) else 0

theorem actmNonlinDistMatrix_def {m : ℕ} (H : ActmHighway m) :
    actmNonlinDistMatrix H =
      fun idx p ↦ if h : p.1 = idx then actmNonlinDistRow H idx (h ▸ p.2) else 0 := rfl

/-- Block-diagonal matrix-vector product formula for `actmNonlinDistMatrix`. -/
@[simp]
theorem actmNonlinDistMatrix_mulVec_apply {m : ℕ} (H : ActmHighway m)
    (v : ActmNonlinIdx m → ℝ) (idx : ActmStateIdx m) :
    (actmNonlinDistMatrix H *ᵥ v) idx =
      ∑ r : Fin (actmNonlinBlockLen m idx), actmNonlinDistRow H idx r * v ⟨idx, r⟩ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single idx]
  · simp [actmNonlinDistMatrix]
  · intro j hj
    simp only [actmNonlinDistMatrix, dite_eq_right_of_eq_false (eq_false hj), zero_mul,
      Finset.sum_const_zero]

/-- Squared Euclidean norm bound on `actmNonlinDistMatrix H *ᵥ v` in terms of a uniform upper
bound `M` on the squared Euclidean row norms of `actmNonlinDistRow H idx`. -/
theorem norm_actmNonlinDistMatrix_mulVec_sq_le {m : ℕ} (H : ActmHighway m)
    (v : ActmNonlinVec m) {M : ℝ}
    (hM : ∀ idx, ∑ r : Fin (actmNonlinBlockLen m idx), (actmNonlinDistRow H idx r) ^ 2 ≤ M) :
    ‖(WithLp.toLp 2 (actmNonlinDistMatrix H *ᵥ v.ofLp) : ActmState m)‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [actmNonlinDistMatrix_mulVec_apply]
  calc
    ∑ idx : ActmStateIdx m,
        (∑ r : Fin (actmNonlinBlockLen m idx), actmNonlinDistRow H idx r * v.ofLp ⟨idx, r⟩) ^ 2
      ≤ ∑ idx : ActmStateIdx m,
          (∑ r : Fin (actmNonlinBlockLen m idx), (actmNonlinDistRow H idx r) ^ 2) *
            (∑ r : Fin (actmNonlinBlockLen m idx), (v.ofLp ⟨idx, r⟩) ^ 2) := by
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ ∑ idx : ActmStateIdx m,
          M * (∑ r : Fin (actmNonlinBlockLen m idx), (v.ofLp ⟨idx, r⟩) ^ 2) := by
      refine Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_right (hM idx) ?_
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    _ = M * ∑ p : ActmNonlinIdx m, (v.ofLp p) ^ 2 := by
      rw [← Finset.mul_sum, Fintype.sum_sigma]

/-! ### 4. Compact State-Space Equivalence (Proposition 1) -/

private lemma sum_actmNonlinDist_mul_block {m n : ℕ} (H : ActmHighway m) (x : ActmState m)
    (u : ActmInput m) {idx : ActmStateIdx m} (h : actmNonlinBlockLen m idx = n) :
    (∑ r : Fin (actmNonlinBlockLen m idx),
        actmNonlinDistRowNat H idx r.val * actmNonlinBlockNat H x u idx r.val) =
      ∑ k ∈ Finset.range n, actmNonlinDistRowNat H idx k * actmNonlinBlockNat H x u idx k :=
  sum_fin_actmNonlinBlockLen h
    (fun k ↦ actmNonlinDistRowNat H idx k * actmNonlinBlockNat H x u idx k)

private lemma mainlineDemandOffRamp_eq_min_mul {vf wc rhoc rhom β ρ ρCheck : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) (hpeak : 0 ≤ vf * rhoc) :
    mainlineDemandOffRamp vf wc rhoc rhom β ρ ρCheck =
      min ((1 - β) * min (vf * ρ) (vf * rhoc)) (((1 - β) / β) * (wc * (rhom - ρCheck))) := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr (le_of_lt hβ.2)
  rw [mainlineDemandOffRamp_eq_unclamped hβ hpeak, ← min_assoc, mul_min_of_nonneg _ _ h1β]
  simp only [mul_assoc]

private lemma mainlineDemandOffRamp_eq_barBeta_mul_min {vf wc rhoc rhom β ρ ρCheck : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) (hpeak : 0 ≤ vf * rhoc) :
    mainlineDemandOffRamp vf wc rhoc rhom β ρ ρCheck =
      (1 - β) * min (min (vf * ρ) (vf * rhoc)) ((1 / β) * (wc * (rhom - ρCheck))) := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr (le_of_lt hβ.2)
  have hdiv : ((1 - β) / β) * (wc * (rhom - ρCheck)) =
      (1 - β) * ((1 / β) * (wc * (rhom - ρCheck))) := by ring
  rw [mainlineDemandOffRamp_eq_min_mul hβ hpeak, hdiv, ← mul_min_of_nonneg _ _ h1β]

/-- Exact equivalence between the five-category nonlinear ACTM density evolution `actmNextState`
and the compact state-space form $A x + G f(x, u) + B_{\mathrm{u}} u$ on any well-posed stretched
highway `H`. -/
theorem actmNextState_eq_stateSpace {m : ℕ} {H : ActmHighway m} (hH : H.IsWellPosed)
    (x : ActmState m) (u : ActmInput m) :
    actmNextState H x u =
      WithLp.toLp 2 (actmLinearMatrix H *ᵥ x.ofLp +
        actmNonlinDistMatrix H *ᵥ (actmNonlinMap H x u).ofLp +
        actmInputMatrix H *ᵥ u.ofLp) := by
  ext idx
  have hvf := hH.vf_ne_zero
  have hwc := hH.wc_ne_zero
  have hl := hH.segLen_ne_zero
  have hT := hH.timeStep_ne_zero
  have hpeak : 0 ≤ H.vf * H.rhoc := le_of_lt hH.peak_pos
  simp only [Pi.add_apply, actmNonlinDistMatrix_mulVec_apply,
    actmNonlinDistRow_apply, actmNonlinMap_apply]
  rcases idx with i | (q | q)
  · rcases eq_noRamp_or_onRamp_or_offRamp i with ⟨q, hq, _⟩ | ⟨q, hq, _⟩ | ⟨q, hq, _⟩
    · subst hq
      by_cases hq0 : q.val = 0
      · have hq_eq : q = 0 := Fin.ext hq0
        subst hq_eq
        have hm := hH.hm
        let q0 : Fin m := ⟨0, hm⟩
        have hdn : actmDownstreamSupply H x u (noRampMainlineIdx 0) =
            actmSegSupply H x (onRampMainlineIdx q0) := by
          have hcast : q0.castSucc = 0 := Fin.ext rfl
          rw [← hcast, actmDownstreamSupply_noRamp_castSucc]
        rw [actmNextState_noRamp, actmLinearMatrix_mulVec_noRamp_zero H hm,
          actmInputMatrix_mulVec_noRamp_zero H hm,
          sum_actmNonlinDist_mul_block H x u (actmNonlinBlockLen_noRamp_zero m)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          actmNonlinDistRowNat_noRamp_zero H hm, actmNonlinBlockNat_noRamp_zero H x u hm,
          actmUpstreamDemand_noRamp_zero, hdn]
        rw [min_eq_half_add_sub_abs (u (Sum.inl 0)),
          min_eq_half_add_sub_abs (actmSegDemand H x (noRampMainlineIdx 0))]
        simp only [actmSegSupply_noRamp, actmSegDemand_noRamp, actmSegSupply_onRamp,
          mainlineSupplyNoRamp_def, mainlineDemandNoRamp_def, mainlineSupplyOnRamp_def]
        rw [onRampMergeFlow_eq_min_supply (hH.xi_nonneg q0) hH.wc_pos]
        rw [min_eq_half_add_sub_abs (H.vf * x (Sum.inr (Sum.inl q0)))]
        rw [min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (noRampMainlineIdx 0)))),
          min_eq_half_add_sub_abs (H.vf * x (Sum.inl (noRampMainlineIdx 0))),
          min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q0))))]
        field_simp [hvf, hwc, hl, hT]; ring
      · by_cases hqm : q.val = m
        · have hq_eq : q = Fin.last m := Fin.ext hqm
          subst hq_eq
          have hm := hH.hm
          let qm1 : Fin m := ⟨m - 1, by omega⟩
          have hup : actmUpstreamDemand H x u (noRampMainlineIdx (Fin.last m)) =
              actmSegDemand H x (offRampMainlineIdx qm1) := by
            have hsucc : qm1.succ = Fin.last m := Fin.ext (by simp [qm1]; omega)
            rw [← hsucc, actmUpstreamDemand_noRamp_succ]
          have hβ := hH.beta_ne_zero qm1
          rw [actmNextState_noRamp, actmLinearMatrix_mulVec_noRamp_last H hm,
            actmInputMatrix_mulVec_noRamp_last H hm,
            sum_actmNonlinDist_mul_block H x u (actmNonlinBlockLen_noRamp_last m)]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            actmNonlinDistRowNat_noRamp_last H hm, actmNonlinBlockNat_noRamp_last H x u hm,
            actmDownstreamSupply_noRamp_last, hup]
          rw [min_eq_half_add_sub_abs (actmSegDemand H x (offRampMainlineIdx qm1)),
            min_eq_half_add_sub_abs (actmSegDemand H x (noRampMainlineIdx (Fin.last m)))]
          simp only [actmSegDemand_offRamp, actmSegSupply_noRamp, actmSegDemand_noRamp,
            mainlineSupplyNoRamp_def, mainlineDemandNoRamp_def]
          rw [mainlineDemandOffRamp_eq_min_mul (hH.beta_mem qm1) hpeak]
          rw [min_eq_half_add_sub_abs ((1 - H.beta qm1) * _)]
          rw [min_eq_half_add_sub_abs (H.vf * x (Sum.inl (offRampMainlineIdx qm1))),
            min_eq_half_add_sub_abs
              (H.wc * (H.rhom - x (Sum.inl (noRampMainlineIdx (Fin.last m))))),
            min_eq_half_add_sub_abs (H.vf * x (Sum.inl (noRampMainlineIdx (Fin.last m))))]
          dsimp [qm1] at *
          field_simp [hvf, hwc, hl, hT, hβ]; ring
        · have hq_pos : 0 < q.val := Nat.pos_of_ne_zero hq0
          have hq_lt : q.val < m := by omega
          let qm1 : Fin m := ⟨q.val - 1, by omega⟩
          let q0 : Fin m := ⟨q.val, hq_lt⟩
          have hup : actmUpstreamDemand H x u (noRampMainlineIdx q) =
              actmSegDemand H x (offRampMainlineIdx qm1) := by
            have hsucc : qm1.succ = q := Fin.ext (by simp [qm1]; omega)
            rw [← hsucc, actmUpstreamDemand_noRamp_succ]
          have hdn : actmDownstreamSupply H x u (noRampMainlineIdx q) =
              actmSegSupply H x (onRampMainlineIdx q0) := by
            have hcast : q0.castSucc = q := Fin.ext rfl
            rw [← hcast, actmDownstreamSupply_noRamp_castSucc]
          have hβ := hH.beta_ne_zero qm1
          rw [actmNextState_noRamp, actmLinearMatrix_mulVec_noRamp_interior H x.ofLp hq_pos hq_lt,
            actmInputMatrix_mulVec_noRamp_interior H u.ofLp hq_pos hq_lt,
            sum_actmNonlinDist_mul_block H x u (actmNonlinBlockLen_noRamp_interior hq_pos hq_lt)]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
            actmNonlinDistRowNat_noRamp_interior H hq_pos hq_lt,
            actmNonlinBlockNat_noRamp_interior H x u hq_pos hq_lt, hup, hdn]
          rw [min_eq_half_add_sub_abs (actmSegDemand H x (offRampMainlineIdx qm1)),
            min_eq_half_add_sub_abs (actmSegDemand H x (noRampMainlineIdx q))]
          simp only [actmSegDemand_offRamp, actmSegSupply_noRamp, actmSegDemand_noRamp,
            actmSegSupply_onRamp, mainlineSupplyNoRamp_def, mainlineDemandNoRamp_def,
            mainlineSupplyOnRamp_def]
          rw [mainlineDemandOffRamp_eq_min_mul (hH.beta_mem qm1) hpeak,
            onRampMergeFlow_eq_min_supply (hH.xi_nonneg q0) hH.wc_pos]
          rw [min_eq_half_add_sub_abs ((1 - H.beta qm1) * _),
            min_eq_half_add_sub_abs (H.vf * x (Sum.inr (Sum.inl q0)))]
          rw [min_eq_half_add_sub_abs (H.vf * x (Sum.inl (offRampMainlineIdx qm1))),
            min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (noRampMainlineIdx q)))),
            min_eq_half_add_sub_abs (H.vf * x (Sum.inl (noRampMainlineIdx q))),
            min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q0))))]
          dsimp [qm1, q0] at *
          field_simp [hvf, hwc, hl, hT, hβ]; ring
    · subst hq
      rw [actmNextState_onRamp, actmLinearMatrix_mulVec_onRamp, actmInputMatrix_mulVec_onRamp,
        sum_actmNonlinDist_mul_block H x u (actmNonlinBlockLen_onRamp q)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        actmNonlinDistRowNat_onRamp, actmNonlinBlockNat_onRamp, actmUpstreamDemand_onRamp,
        actmDownstreamSupply_onRamp]
      rw [min_eq_half_add_sub_abs (actmSegDemand H x (noRampMainlineIdx q.castSucc)),
        min_eq_half_add_sub_abs (actmSegDemand H x (onRampMainlineIdx q))]
      simp only [actmSegDemand_noRamp, actmSegSupply_onRamp, actmSegDemand_onRamp,
        actmSegSupply_offRamp, mainlineDemandNoRamp_def, mainlineSupplyOnRamp_def,
        mainlineSupplyNoRamp_def]
      rw [onRampMergeFlow_eq_min_supply (hH.xi_nonneg q) hH.wc_pos]
      rw [min_eq_half_add_sub_abs (H.vf * x (Sum.inr (Sum.inl q)))]
      rw [min_eq_half_add_sub_abs (H.vf * x (Sum.inl (noRampMainlineIdx q.castSucc))),
        min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q)))),
        min_eq_half_add_sub_abs (H.vf * x (Sum.inl (onRampMainlineIdx q))),
        min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (offRampMainlineIdx q))))]
      field_simp [hvf, hwc, hl, hT]; ring
    · subst hq
      have hβ := hH.beta_ne_zero q
      have hβBar := hH.barBeta_ne_zero q
      rw [actmNextState_offRamp, actmLinearMatrix_mulVec_offRamp, actmInputMatrix_mulVec_offRamp,
        sum_actmNonlinDist_mul_block H x u (actmNonlinBlockLen_offRamp q)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        actmNonlinDistRowNat_offRamp, actmNonlinBlockNat_offRamp, actmUpstreamDemand_offRamp,
        actmDownstreamSupply_offRamp]
      rw [min_eq_half_add_sub_abs (actmSegDemand H x (onRampMainlineIdx q)),
        min_eq_half_add_sub_abs (actmSegDemand H x (offRampMainlineIdx q))]
      simp only [actmSegDemand_onRamp, actmSegSupply_offRamp, actmSegDemand_offRamp,
        actmSegSupply_noRamp, mainlineDemandNoRamp_def, mainlineSupplyNoRamp_def]
      rw [mainlineDemandOffRamp_eq_barBeta_mul_min (hH.beta_mem q) hpeak]
      rw [min_eq_half_add_sub_abs (min (H.vf * x (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc))]
      rw [min_eq_half_add_sub_abs (H.vf * x (Sum.inl (onRampMainlineIdx q))),
        min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (offRampMainlineIdx q)))),
        min_eq_half_add_sub_abs (H.vf * x (Sum.inl (offRampMainlineIdx q))),
        min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (noRampMainlineIdx q.succ))))]
      change _ = _
      simp only [ActmHighway.barBeta_apply] at hβBar ⊢
      field_simp [hvf, hwc, hl, hT, hβ, hβBar]; ring
  · rw [actmNextState_onRampCell, actmLinearMatrix_mulVec_onRampCell,
      actmInputMatrix_mulVec_onRampCell,
      sum_actmNonlinDist_mul_block H x u (actmNonlinBlockLen_onRampCell q)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      actmNonlinDistRowNat_onRampCell, actmNonlinBlockNat_onRampCell, onRampInflow_def]
    rw [min_eq_half_add_sub_abs
        (mainlineSupplyNoRamp H.wc H.vf H.rhom H.rhoc (x (Sum.inr (Sum.inl q)))),
      onRampMergeFlow_eq_min_supply (hH.xi_nonneg q) hH.wc_pos,
      min_eq_half_add_sub_abs (H.vf * x (Sum.inr (Sum.inl q)))]
    simp only [mainlineSupplyNoRamp_def]
    rw [min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inr (Sum.inl q)))),
      min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (onRampMainlineIdx q))))]
    field_simp [hvf, hwc, hl, hT]; ring
  · have hβ := hH.beta_ne_zero q
    have hβBar := hH.barBeta_ne_zero q
    rw [actmNextState_offRampCell, actmLinearMatrix_mulVec_offRampCell,
      actmInputMatrix_mulVec_offRampCell,
      sum_actmNonlinDist_mul_block H x u (actmNonlinBlockLen_offRampCell q)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      actmNonlinDistRowNat_offRampCell, actmNonlinBlockNat_offRampCell,
      actmDownstreamSupply_offRamp, offRampOutflow_def]
    rw [min_eq_half_add_sub_abs (actmSegDemand H x (offRampMainlineIdx q)),
      min_eq_half_add_sub_abs (mainlineDemandNoRamp H.vf H.rhoc (x (Sum.inr (Sum.inr q))))]
    simp only [actmSegDemand_offRamp, actmSegSupply_noRamp, mainlineSupplyNoRamp_def,
      mainlineDemandNoRamp_def]
    rw [mainlineDemandOffRamp_eq_barBeta_mul_min (hH.beta_mem q) hpeak]
    rw [min_eq_half_add_sub_abs (min (H.vf * x (Sum.inl (offRampMainlineIdx q))) (H.vf * H.rhoc))]
    rw [min_eq_half_add_sub_abs (H.vf * x (Sum.inl (offRampMainlineIdx q))),
      min_eq_half_add_sub_abs (H.wc * (H.rhom - x (Sum.inl (noRampMainlineIdx q.succ)))),
      min_eq_half_add_sub_abs (H.vf * x (Sum.inr (Sum.inr q)))]
    simp only [ActmHighway.barBeta_apply] at hβBar ⊢
    field_simp [hvf, hwc, hl, hT, hβ, hβBar]; ring

/-! ### 5. Compiling Counterexamples for Source Appendix Typographical Slips -/

/-- Counterexample on `highwayA` showing that in the first mainline segment row (`i = 0`), neither
retaining the duplicated `2 * f_{in}` term in $f_{7,1}$ alongside $B_{1,1} = T / (2 l)$ nor using
the literal input-dependent entry $B_{1,1} = (T / (2 l)) f_{\mathrm{in}}$ reproduces
`actmNextState highwayA x u (Sum.inl (noRampMainlineIdx 0))` on the physical operating region. -/
theorem exists_highwayA_apdxA_input_double_count_counterexample :
    ∃ x ∈ actmStateRegion highwayA, ∃ u ∈ actmInputRegion highwayA,
      let idx0 : ActmStateIdx 4 := Sum.inl (noRampMainlineIdx 0)
      let fLit7 := (highwayA.timeStep / (4 * highwayA.segLen)) *
        (2 * u (Sum.inl 0) +
          (highwayA.xi 0 / (2 * highwayA.wc) - 1) * highwayA.vf * highwayA.rhoc +
          (highwayA.xi 0 / 2) * highwayA.rhom)
      let nonlinSumLit :=
        (∑ k ∈ Finset.range 6,
            actmNonlinDistRowNat highwayA idx0 k * actmNonlinBlockNat highwayA x u idx0 k) +
          actmNonlinDistRowNat highwayA idx0 6 * fLit7
      ((actmLinearMatrix highwayA *ᵥ x.ofLp) idx0 + nonlinSumLit +
          (actmInputMatrix highwayA *ᵥ u.ofLp) idx0 ≠
        actmNextState highwayA x u idx0) ∧
      ((actmLinearMatrix highwayA *ᵥ x.ofLp) idx0 +
          (actmNonlinDistMatrix highwayA *ᵥ (actmNonlinMap highwayA x u).ofLp) idx0 +
          ((highwayA.timeStep / (2 * highwayA.segLen)) * u (Sum.inl 0)) * u (Sum.inl 0) ≠
        actmNextState highwayA x u idx0) := by
  let x : ActmState 4 := 0
  let u : ActmInput 4 := WithLp.toLp 2 fun j ↦ if j = Sum.inl 0 then (1 / 2 : ℝ) else 0
  refine ⟨x, zero_mem_actmStateRegion (le_of_lt isWellPosed_highwayA.rhom_pos), u, ?_, ?_⟩
  · intro j
    simp only [u, highwayA_vf, highwayA_rhoc]
    split_ifs <;> constructor <;> norm_num
  · dsimp only
    have htrue := congrArg (fun z : ActmState 4 ↦ z (Sum.inl (noRampMainlineIdx 0)))
      (actmNextState_eq_stateSpace isWellPosed_highwayA x u)
    simp only [Pi.add_apply, actmNonlinDistMatrix_mulVec_apply,
      actmNonlinDistRow_apply, actmNonlinMap_apply] at htrue
    rw [sum_actmNonlinDist_mul_block highwayA x u (actmNonlinBlockLen_noRamp_zero 4),
      Finset.sum_range_succ] at htrue
    have hu0 : u (Sum.inl 0) = 1 / 2 := by simp [u]
    have hG6 : actmNonlinDistRowNat highwayA (Sum.inl (noRampMainlineIdx 0)) 6 = 1 := by
      rw [actmNonlinDistRowNat_noRamp_zero highwayA (by decide)]; norm_num
    have hf6 : actmNonlinBlockNat highwayA x u (Sum.inl (noRampMainlineIdx 0)) 6 =
        (highwayA.timeStep / (4 * highwayA.segLen)) *
          ((highwayA.xi 0 / (2 * highwayA.wc) - 1) * highwayA.vf * highwayA.rhoc +
            (highwayA.xi 0 / 2) * highwayA.rhom) := by
      rw [actmNonlinBlockNat_noRamp_zero highwayA x u (by decide)]; rfl
    have hBu : (actmInputMatrix highwayA *ᵥ u.ofLp) (Sum.inl (noRampMainlineIdx 0)) =
        (highwayA.timeStep / (2 * highwayA.segLen)) * u (Sum.inl 0) :=
      actmInputMatrix_mulVec_noRamp_zero highwayA (by decide) u.ofLp
    have hGmul : (actmNonlinDistMatrix highwayA *ᵥ (actmNonlinMap highwayA x u).ofLp)
          (Sum.inl (noRampMainlineIdx 0)) =
        (∑ k ∈ Finset.range 6, actmNonlinDistRowNat highwayA (Sum.inl (noRampMainlineIdx 0)) k *
            actmNonlinBlockNat highwayA x u (Sum.inl (noRampMainlineIdx 0)) k) +
          actmNonlinDistRowNat highwayA (Sum.inl (noRampMainlineIdx 0)) 6 *
            actmNonlinBlockNat highwayA x u (Sum.inl (noRampMainlineIdx 0)) 6 := by
      simp only [actmNonlinDistMatrix_mulVec_apply, actmNonlinDistRow_apply, actmNonlinMap_apply]
      rw [sum_actmNonlinDist_mul_block highwayA x u (actmNonlinBlockLen_noRamp_zero 4),
        Finset.sum_range_succ]
    rw [htrue, hGmul, hG6, hf6, hBu, hu0]
    simp only [highwayA_timeStep, highwayA_segLen]
    constructor <;> linarith

/-- Counterexample on `highwayA` showing that if the seventh entry inside `(T * vf / 4)` of row
$G_i$ on the first off-ramp cell `Sum.inr (Sum.inr 0)` uses the literal inverted fraction
`T / (4 * vf)` instead of `4 / (T * vf)`, the compact state-space formula fails to match
`actmNextState highwayA x u (Sum.inr (Sum.inr 0))` at `(x, u) = (0, 0)`. -/
theorem exists_highwayA_apdxA_offRamp_dist_typo_counterexample :
    ∃ x ∈ actmStateRegion highwayA, ∃ u ∈ actmInputRegion highwayA,
      let idxOff : ActmStateIdx 4 := Sum.inr (Sum.inr 0)
      let gLit6 := (highwayA.timeStep * highwayA.vf / 4) * (highwayA.timeStep / (4 * highwayA.vf))
      let nonlinSumLit :=
        (∑ k ∈ Finset.range 6,
            actmNonlinDistRowNat highwayA idxOff k * actmNonlinBlockNat highwayA x u idxOff k) +
          gLit6 * actmNonlinBlockNat highwayA x u idxOff 6
      (actmLinearMatrix highwayA *ᵥ x.ofLp) idxOff + nonlinSumLit +
          (actmInputMatrix highwayA *ᵥ u.ofLp) idxOff ≠
        actmNextState highwayA x u idxOff := by
  refine ⟨0, zero_mem_actmStateRegion (le_of_lt isWellPosed_highwayA.rhom_pos),
    0, zero_mem_actmInputRegion (le_of_lt isWellPosed_highwayA.peak_pos), ?_⟩
  dsimp only
  have htrue := congrArg (fun z : ActmState 4 ↦ z (Sum.inr (Sum.inr 0)))
    (actmNextState_eq_stateSpace isWellPosed_highwayA 0 0)
  simp only [Pi.add_apply, actmNonlinDistMatrix_mulVec_apply,
    actmNonlinDistRow_apply, actmNonlinMap_apply] at htrue
  rw [sum_actmNonlinDist_mul_block highwayA 0 0 (actmNonlinBlockLen_offRampCell 0),
    Finset.sum_range_succ] at htrue
  have hG6 : actmNonlinDistRowNat highwayA (Sum.inr (Sum.inr 0)) 6 = 1 := by
    rw [actmNonlinDistRowNat_offRampCell]; norm_num
  have hf6 : 0 < actmNonlinBlockNat highwayA 0 0 (Sum.inr (Sum.inr 0)) 6 := by
    rw [actmNonlinBlockNat_offRampCell]
    simp only [ActmHighway.barBeta_apply, highwayA_timeStep, highwayA_segLen, highwayA_beta,
      highwayA_vf, highwayA_rhoc, highwayA_wc, highwayA_rhom]
    norm_num
  have hgLit : (highwayA.timeStep * highwayA.vf / 4) * (highwayA.timeStep / (4 * highwayA.vf)) =
      1 / 16 := by
    simp only [highwayA_timeStep, highwayA_vf]; norm_num
  rw [htrue, hG6, hgLit]
  linarith

end Papers.arxiv_2110_00912
