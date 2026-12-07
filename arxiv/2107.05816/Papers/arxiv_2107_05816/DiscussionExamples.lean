module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Hongying Liu, Yong Xia,
"On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization
with at Most Two Constraints", arXiv:2107.05816 (v2), https://arxiv.org/abs/2107.05816.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05816.Defs

import Papers.arxiv_2107_05816.SingleConstraint
import Papers.arxiv_2107_05816.LICQAndNecessary
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Example 5.4: Four Strict Local Non-Global Minimizers and Global Minimizer

Formalization of Example `\ref{ex_5.4}` in Section 5 of
`HCDT_20200429.tex` (`arXiv:2107.05816v2`):

1. Existence and pairwise distinctness of all four strict local non-global minimizers
   `±x^I(t₁*)` (`t₁* ∈ (-0.07, -0.06)`) and `±x^{II}(t₂*)` (`t₂* ∈ (-0.342, -0.338)`), together
   with exhaustiveness (no other local non-global minimizer exists) and global minimality of
   `±x^{II}(t₃*)` (`t₃* ∈ (0.360, 0.362)`), on the equality intersection
   `qq2EqFeasibleSet ex54A₁ ex54A₂` (`ex54_equality_globalMin`,
   `ex54_equality_four_strictLocalNonGlobalMin`) and on the shifted `(QQ2)` instance
   `ex54A₀' = ex54A₀ - (1 / 2) • ex54A₂` satisfying `(C1)`–`(C2)` (`ex54_perturbed_qq2_globalMin`,
   `ex54_perturbed_qq2_four_strictLocalNonGlobalMin`).
2. Verified source discrepancies: `ex54_decimal_typo_infeasible` (`9 / 10 - 3 * (-0.6640) ^ 2 <
0`) and
   `ex54_qq2_not_localNonGlobalMin_branchI` (no branch-I `(QQ2)` local non-global minimizer under
   `ex54A₀`).

(Observation 5.6 and Example `\ref{ex:3}` live in `Papers.arxiv_2107_05816.DiscussionExample57`.)

## Main declarations

- `Papers.arxiv_2107_05816.ex54A₀`, `Papers.arxiv_2107_05816.ex54A₁`,
  `Papers.arxiv_2107_05816.ex54A₂`, `Papers.arxiv_2107_05816.ex54A₀'`,
  `Papers.arxiv_2107_05816.ex54XI`, `Papers.arxiv_2107_05816.ex54XII`,
  `Papers.arxiv_2107_05816.ex54_decimal_typo_infeasible`,
  `Papers.arxiv_2107_05816.ex54_qq2_not_localNonGlobalMin_branchI`,
  `Papers.arxiv_2107_05816.ex54_equality_globalMin`,
  `Papers.arxiv_2107_05816.ex54_perturbed_qq2_globalMin`,
  `Papers.arxiv_2107_05816.ex54_equality_four_strictLocalNonGlobalMin`,
  `Papers.arxiv_2107_05816.ex54_perturbed_qq2_four_strictLocalNonGlobalMin`

## Source correspondence & errata

Formalizes Example `\ref{ex_5.4}` in Section 5 (`arXiv:2107.05816v2`). Errata: at
`HCDT_20200429.tex:1278`, `t₁ = -0.6640` is a decimal typo for `t₁* ≈ -0.06640`
(`ex54_decimal_typo_infeasible`), and under the `(QQ2)` inequality constraint the upper-branch
root has `β₁ < 0` (`ex54_qq2_not_localNonGlobalMin_branchI`), repaired on the equality set and
under `A₀' = A₀ - (1 / 2) • A₂`.
-/

public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2107_05816

/-! ### 1. Four Strict Local Non-Global Minimizers (`\label{ex_5.4}`, Example 5.4) -/

section Example5_4

noncomputable section

/-- Objective matrix `A₀` for `q₀(x) = x₁ x₂ + 3 x₂ x₃` in `\eqref{eq:ex4}`. -/
@[expose] def ex54A₀ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3 / 2 else 0

/-- First constraint matrix `A₁ = I` for `x₁² + x₂² + x₃² = 1` in `\eqref{eq:ex4}`. -/
@[expose] def ex54A₁ : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Second constraint matrix `A₂ = diag(-20, 0, 10)` for `-20 x₁² + 10 x₃² = 1` in
`\eqref{eq:ex4}`. -/
@[expose] def ex54A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-20, 0, 10]

/-- Shifted objective matrix `ex54A₀' = ex54A₀ - (1 / 2) • ex54A₂`, preserving values on
`qq2EqFeasibleSet ex54A₁ ex54A₂` up to `-1 / 2` and shifting `β` by `+1 / 2`. -/
@[expose] def ex54A₀' : Matrix (Fin 3) (Fin 3) ℝ := ex54A₀ - (1 / 2 : ℝ) • ex54A₂

/-- Upper branch `x^I(t) = (t, √(0.9 - 3 t²), √(0.1 + 2 t²))` of `\eqref{eq:ex4}`. -/
@[expose] def ex54XI (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, Real.sqrt (9 / 10 - 3 * t ^ 2), Real.sqrt (1 / 10 + 2 * t ^ 2)]

/-- Lower branch `x^{II}(t) = (t, -√(0.9 - 3 t²), √(0.1 + 2 t²))` of `\eqref{eq:ex4}`. -/
@[expose] def ex54XII (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, -Real.sqrt (9 / 10 - 3 * t ^ 2), Real.sqrt (1 / 10 + 2 * t ^ 2)]

end

private lemma ex54A₀_isSymm : ex54A₀.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex54A₀]

private lemma ex54A₁_isSymm : ex54A₁.IsSymm := isSymm_one
private lemma ex54A₂_isSymm : ex54A₂.IsSymm := isSymm_diagonal _
private lemma ex54A₀'_isSymm : ex54A₀'.IsSymm :=
  ex54A₀_isSymm.sub (ex54A₂_isSymm.smul (1 / 2))

private lemma ex54_hasPencilPosDef : HasPencilPosDef ex54A₁ ex54A₂ := by
  refine ⟨1, 0, PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (by simp [ex54A₁])) fun x hx ↦ ?_⟩
  simp only [one_smul, zero_smul, add_zero, ex54A₁, one_mulVec, star_trivial, dotProduct,
    Fin.sum_univ_three]
  have hex : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> tauto)
  rcases hex with h | h | h <;> nlinarith [mul_self_pos.mpr h, mul_self_nonneg (x 0),
    mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

private lemma ex54_hasSlaterQQ2 : HasSlaterQQ2 ex54A₁ ex54A₂ := by
  refine ⟨!₂[0, 1, 0], ?_, ?_⟩ <;>
    simp [ex54A₁, ex54A₂, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]

private lemma quadForm_ex54A₀ (x : EuclideanSpace ℝ (Fin 3)) :
    quadForm ex54A₀ x = x 0 * x 1 + 3 * x 1 * x 2 := by
  simp [ex54A₀, quadForm_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma quadForm_ex54A₁ (x : EuclideanSpace ℝ (Fin 3)) :
    quadForm ex54A₁ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [ex54A₁, quadForm_apply, dotProduct, Fin.sum_univ_three]; ring

private lemma quadForm_ex54A₂ (x : EuclideanSpace ℝ (Fin 3)) :
    quadForm ex54A₂ x = -20 * x 0 ^ 2 + 10 * x 2 ^ 2 := by
  simp [ex54A₂, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]; ring

private lemma quadForm_ex54A₀'_eq (x : EuclideanSpace ℝ (Fin 3)) :
    quadForm ex54A₀' x = quadForm ex54A₀ x - (1 / 2) * quadForm ex54A₂ x := by
  rw [ex54A₀', quadForm_sub_matrix, quadForm_smul_matrix]

private lemma ex54_eq_coords {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ qq2EqFeasibleSet ex54A₁ ex54A₂) :
    x 2 ^ 2 = 1 / 10 + 2 * x 0 ^ 2 ∧ x 1 ^ 2 = 9 / 10 - 3 * x 0 ^ 2 := by
  rw [mem_qq2EqFeasibleSet_iff, quadForm_ex54A₁, quadForm_ex54A₂] at hx
  exact ⟨by linarith, by linarith⟩

/-- **Decimal-point typo in Example 5.4 (`HCDT_20200429.tex:1278`)**:
`0.9 - 3 * (-0.6640)² = -0.422688 < 0`, so `t₁ = -0.6640` is outside the real domain
`t² ≤ 3 / 10` of `x^I(t)` (the intended root is `t₁* ∈ (-0.07, -0.06)`, `t₁* ≈ -0.06640`). -/
theorem ex54_decimal_typo_infeasible : 9 / 10 - 3 * (-0.6640 : ℝ) ^ 2 < 0 := by norm_num

/-- **Unshifted `(QQ2)` impossibility on branch I (`x₂ > 0, x₃ > 0`)**:
on `qq2FeasibleSet ex54A₁ ex54A₂` (inequality `-20 x₁² + 10 x₃² ≤ 1`), no point with `x₂ > 0`
and `x₃ > 0` can be a local non-global minimizer of `quadForm ex54A₀`, because KKT stationarity
and `x₃² = 0.1 + 2 x₁²` force `β < 0`, violating `β > 0`. -/
theorem ex54_qq2_not_localNonGlobalMin_branchI (x : EuclideanSpace ℝ (Fin 3))
    (hx2 : 0 < x 1) (hx3 : 0 < x 2) :
    ¬ IsLocalNonGlobalMinOn (quadForm ex54A₀) (qq2FeasibleSet ex54A₁ ex54A₂) x := by
  intro hng
  obtain ⟨α, β, hβ_pos, hgrad, hq2⟩ :=
    exists_kkt_strictComplementarity_of_isLocalNonGlobalMinOn_qq2 (by decide) ex54A₀_isSymm
      ex54A₁_isSymm ex54A₂_isSymm ex54_hasPencilPosDef ex54_hasSlaterQQ2 hng
  have hcoords := ex54_eq_coords ((mem_qq2EqFeasibleSet_iff _ _ _).mpr ⟨hng.1.1, hq2⟩)
  have hr0 : (α - 20 * β) * x 0 + (1 / 2) * x 1 = 0 := by
    have h0 := congr_fun hgrad 0
    simp [ex54A₀, ex54A₁, ex54A₂, mulVec, dotProduct, Fin.sum_univ_three] at h0; linarith
  have hr1 : (1 / 2) * x 0 + α * x 1 + (3 / 2) * x 2 = 0 := by
    have h1 := congr_fun hgrad 1
    simp [ex54A₀, ex54A₁, ex54A₂, mulVec, dotProduct, Fin.sum_univ_three] at h1; linarith
  have hr2 : (3 / 2) * x 1 + (α + 10 * β) * x 2 = 0 := by
    have h2 := congr_fun hgrad 2
    simp [ex54A₀, ex54A₁, ex54A₂, mulVec, dotProduct, Fin.sum_univ_three] at h2; linarith
  by_cases hx0 : x 0 ≤ 0
  · have hα_pos : 0 < α := by
      by_contra hα_le; push Not at hα_le
      have hterm : 0 ≤ (α - 20 * β) * x 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) hx0
      linarith
    have hlt : 3 * x 2 < -x 0 := by nlinarith
    have hsq : (3 * x 2) ^ 2 < (-x 0) ^ 2 := by nlinarith
    nlinarith [hcoords.1, sq_nonneg (x 0)]
  · push Not at hx0
    have h1 : 2 * (-α * x 1) * x 0 < x 1 ^ 2 := by
      have hlt : -α * x 0 < (1 / 2) * x 1 := by nlinarith [mul_pos hβ_pos hx0]
      nlinarith
    have h2 : 3 * x 1 ^ 2 < 2 * (-α * x 1) * x 2 := by
      have hgt : (3 / 2) * x 1 < -α * x 2 := by nlinarith [mul_pos hβ_pos hx3]
      nlinarith
    have hmul : -α * x 1 = (1 / 2) * x 0 + (3 / 2) * x 2 := by linarith
    have h3 : 3 * x 0 * x 2 < 9 / 10 - 4 * x 0 ^ 2 := by rw [hmul] at h1; linarith [hcoords.2]
    have h4 : 24 / 10 - 15 * x 0 ^ 2 < x 0 * x 2 := by
      rw [hmul] at h2; linarith [hcoords.1, hcoords.2]
    have hsq : (3 * x 0 * x 2) ^ 2 < (9 / 10 - 4 * x 0 ^ 2) ^ 2 := by
      have hp : 0 < 3 * x 0 * x 2 := by positivity
      nlinarith
    have hx0_lt : x 0 ^ 2 < 1 / 10 := by
      have hpoly : (3 * x 0 * x 2) ^ 2 = 9 * x 0 ^ 2 * x 2 ^ 2 := by ring
      rw [hcoords.1] at hpoly; nlinarith [sq_nonneg (x 0 ^ 2)]
    linarith

private lemma isStrictLocalMinOn_qq2Eq_of_ssoc {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hx : x ∈ qq2EqFeasibleSet A₁ A₂) {α β : ℝ}
    (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0)
    (hssoc : ∀ v : EuclideanSpace ℝ n, v ≠ 0 →
      v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
      0 < v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) :
    IsStrictLocalMinOn (quadForm A₀) (qq2EqFeasibleSet A₁ A₂) x := by
  let P : NonlinearProgram (EuclideanSpace ℝ n) (Fin 2) Empty :=
    ⟨quadForm A₀, ![fun y ↦ quadForm A₁ y - 1, fun y ↦ quadForm A₂ y - 1], isEmptyElim⟩
  let μ : Fin 2 → ℝ := ![-α, -β]; let lam : Empty → ℝ := isEmptyElim
  have hP_set : P.feasibleSet = qq2EqFeasibleSet A₁ A₂ := by
    ext y; simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
      mem_qq2EqFeasibleSet_iff, P]
    exact ⟨fun ⟨h, _⟩ ↦ ⟨sub_eq_zero.mp (h 0), sub_eq_zero.mp (h 1)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Fin.forall_fin_two.mpr ⟨sub_eq_zero.mpr h1, sub_eq_zero.mpr h2⟩,
        isEmptyElim⟩⟩
  have hkkt : P.IsKKTPoint x μ lam := by
    refine ⟨(P.mem_feasibleSet_iff).mp (hP_set ▸ hx), isEmptyElim, isEmptyElim, ?_⟩
    rw [Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    simp only [P, μ, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul,
      (hasFDerivAt_quadForm hA₀ x).fderiv,
      ((hasFDerivAt_quadForm hA₁ x).sub_const (1 : ℝ)).fderiv,
      ((hasFDerivAt_quadForm hA₂ x).sub_const (1 : ℝ)).fderiv]
    ext v; have hv := congr_arg (fun u : n → ℝ ↦ v.ofLp ⬝ᵥ u) hgrad
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_zero] at hv
    simp only [sub_apply, add_apply, neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      zero_apply]
    linarith
  have hssosc : P.HasSSOSC x μ lam := fun v hv hvne ↦ by
    have hmem := (P.mem_activeKernel_iff).1 hv
    have hv_dot : ∀ {M : Matrix n n ℝ} (hM : M.IsSymm),
        fderiv ℝ (fun y ↦ quadForm M y - 1) x v = 0 → v.ofLp ⬝ᵥ M *ᵥ x.ofLp = 0 :=
      fun hM h0 ↦ by
        rw [((hasFDerivAt_quadForm hM x).sub_const (1 : ℝ)).fderiv] at h0
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial] at h0; linarith
    have hv1 := hv_dot hA₁ (hmem.1 0); have hv2 := hv_dot hA₂ (hmem.1 1)
    have hL_eq : (fun y ↦ P.lagrangian y μ lam) =
        fun y ↦ quadForm (A₀ + α • A₁ + β • A₂) y - (α + β) := by
      ext y; simp only [NonlinearProgram.lagrangian_apply, P, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, quadForm_add_matrix, quadForm_smul_matrix, μ]; ring
    have hsymm : (A₀ + α • A₁ + β • A₂).IsSymm := (hA₀.add (hA₁.smul α)).add (hA₂.smul β)
    have hfd_eq : (fun y ↦ fderiv ℝ (fun z ↦ P.lagrangian z μ lam) y) =
        fderiv ℝ (quadForm (A₀ + α • A₁ + β • A₂)) := by
      ext y w; rw [hL_eq, ((hasFDerivAt_quadForm hsymm y).sub_const (α + β)).fderiv,
        (hasFDerivAt_quadForm hsymm y).fderiv]
    rw [P.lagrangianSecondDeriv_apply, hfd_eq, fderiv_fderiv_quadForm_apply hsymm]
    exact mul_pos two_pos (hssoc v hvne hv1 hv2)
  simpa only [P, hP_set] using P.isStrictLocalMinOn_of_ssosc (contDiff_quadForm 2 A₀).contDiffAt
    (fun k ↦ by fin_cases k <;> exact ((contDiff_quadForm 2 _).sub contDiff_const).contDiffAt)
    isEmptyElim hkkt (fun j ↦ isEmptyElim j) hssosc

private noncomputable def ex54GI (t : ℝ) : ℝ :=
  (9 - 60 * t ^ 2) * Real.sqrt (1 / 10 + 2 * t ^ 2) + 45 * t - 360 * t ^ 3

private lemma ex54GI_continuous : Continuous ex54GI :=
  ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).mul
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt).add
      (continuous_const.mul continuous_id) |>.sub (continuous_const.mul (continuous_pow 3))

private lemma ex54_exists_root {a b : ℝ} (hab : a < b) (ha : ex54GI a ≠ 0)
    (hsign : ex54GI a * ex54GI b < 0) : ∃ t ∈ Ioo a b, ex54GI t = 0 := by
  have hmem : (0 : ℝ) ∈ uIcc (ex54GI a) (ex54GI b) := by
    rw [mem_uIcc]; rcases mul_neg_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2.le, h1.le⟩
    · exact Or.inl ⟨h1.le, h2.le⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_uIcc ex54GI_continuous.continuousOn hmem
  rw [uIcc_of_le hab.le] at ht_icc
  refine ⟨t, ⟨lt_of_le_of_ne ht_icc.1 ?_, lt_of_le_of_ne ht_icc.2 ?_⟩, ht_eq⟩
  · exact fun h ↦ ha (h ▸ ht_eq)
  · exact fun h ↦ lt_irrefl (0 : ℝ) (by rwa [← h, ht_eq, mul_zero] at hsign)

private lemma ex54_root_t1 : ∃ t₁ ∈ Ioo (-0.07 : ℝ) (-0.06), ex54GI t₁ = 0 := by
  have ha : ex54GI (-0.07) < 0 := by
    have : Real.sqrt (1 / 10 + 2 * (-0.07 : ℝ) ^ 2) < 0.332 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [ex54GI]; nlinarith
  have hb : 0 < ex54GI (-0.06) := by
    have : (0.327 : ℝ) < Real.sqrt (1 / 10 + 2 * (-0.06 : ℝ) ^ 2) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [ex54GI]; nlinarith
  exact ex54_exists_root (by norm_num) ha.ne (mul_neg_of_neg_of_pos ha hb)

private lemma ex54_root_t2 : ∃ t₂ ∈ Ioo (-0.342 : ℝ) (-0.338), ex54GI t₂ = 0 := by
  have ha : 0 < ex54GI (-0.342) := by
    have : (0.577 : ℝ) < Real.sqrt (1 / 10 + 2 * (-0.342 : ℝ) ^ 2) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [ex54GI]; nlinarith
  have hb : ex54GI (-0.338) < 0 := by
    have : Real.sqrt (1 / 10 + 2 * (-0.338 : ℝ) ^ 2) < 0.574 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [ex54GI]; nlinarith
  exact ex54_exists_root (by norm_num) ha.ne' (mul_neg_of_pos_of_neg ha hb)

private lemma ex54_root_t3 : ∃ t₃ ∈ Ioo (0.360 : ℝ) (0.362), ex54GI t₃ = 0 := by
  have ha : 0 < ex54GI 0.360 := by
    have : (0.599 : ℝ) < Real.sqrt (1 / 10 + 2 * (0.360 : ℝ) ^ 2) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [ex54GI]; nlinarith
  have hb : ex54GI 0.362 < 0 := by
    have : Real.sqrt (1 / 10 + 2 * (0.362 : ℝ) ^ 2) < 0.602 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [ex54GI]; nlinarith
  exact ex54_exists_root (by norm_num) ha.ne' (mul_neg_of_pos_of_neg ha hb)

private lemma ex54_branch_kkt_and_tangent {t s : ℝ} (hs : s ^ 2 = 1)
    (ht : 3 * t ^ 2 < 9 / 10) (hroot : ex54GI t = 0) :
    let y := Real.sqrt (9 / 10 - 3 * t ^ 2); let z := Real.sqrt (1 / 10 + 2 * t ^ 2)
    let x : EuclideanSpace ℝ (Fin 3) := !₂[t, s * y, z]
    let α := -s * (t + 3 * z) / (2 * y)
    let β := s * (t + 3 * z) * (1 - 2 * y ^ 2) / (2 * y)
    let w : EuclideanSpace ℝ (Fin 3) := !₂[s * y * z, -3 * t * z, 2 * t * (s * y)]
    0 < y ∧ 0 < z ∧ y ^ 2 = 9 / 10 - 3 * t ^ 2 ∧ z ^ 2 = 1 / 10 + 2 * t ^ 2 ∧
      x ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ ∧
      (ex54A₀ + α • ex54A₁ + β • ex54A₂) *ᵥ x.ofLp = 0 ∧
      (ex54A₀' + α • ex54A₁ + (β + 1 / 2) • ex54A₂) *ᵥ x.ofLp = 0 ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), v.ofLp ⬝ᵥ ex54A₁ *ᵥ x.ofLp = 0 →
        v.ofLp ⬝ᵥ ex54A₂ *ᵥ x.ofLp = 0 → v = (v 0 / (s * y * z)) • w) ∧
      w.ofLp ⬝ᵥ (ex54A₀ + α • ex54A₁ + β • ex54A₂) *ᵥ w.ofLp =
        -3 * t * s * y * z * (z + 6 * t) +
          α * (y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2) + β * (-2 * y ^ 2) := by
  intro y z x α β w
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hy2 : y ^ 2 = 9 / 10 - 3 * t ^ 2 := Real.sq_sqrt (by linarith)
  have hz2 : z ^ 2 = 1 / 10 + 2 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hx_feas : x ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ := by
    rw [mem_qq2EqFeasibleSet_iff, quadForm_ex54A₁, quadForm_ex54A₂]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsy : (s * y) ^ 2 = y ^ 2 := by rw [mul_pow, hs, one_mul]
    rw [hsy, hy2, hz2]; constructor <;> ring
  have hgrad : (ex54A₀ + α • ex54A₁ + β • ex54A₂) *ᵥ x.ofLp = 0 := by
    have hgi : (9 - 60 * t ^ 2) * z + 45 * t - 360 * t ^ 3 = 0 := hroot
    have hmv : ∀ i : Fin 3, ((ex54A₀ + α • ex54A₁ + β • ex54A₂) *ᵥ x.ofLp) i =
        (ex54A₀ *ᵥ x.ofLp) i + α * x i + β * (ex54A₂ *ᵥ x.ofLp) i := fun i ↦ by
      simp only [add_mulVec, smul_mulVec, ex54A₁, one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
    have hA0 : (ex54A₀ *ᵥ x.ofLp) 0 = (1 / 2) * (s * y) ∧
        (ex54A₀ *ᵥ x.ofLp) 1 = (1 / 2) * t + (3 / 2) * z ∧
        (ex54A₀ *ᵥ x.ofLp) 2 = (3 / 2) * (s * y) := by
      simp [ex54A₀, mulVec, dotProduct, x, Fin.sum_univ_three]
    have hA2 : (ex54A₂ *ᵥ x.ofLp) 0 = -20 * t ∧ (ex54A₂ *ᵥ x.ofLp) 1 = 0 ∧
        (ex54A₂ *ᵥ x.ofLp) 2 = 10 * z := by simp [ex54A₂, mulVec_diagonal, x]
    ext i; fin_cases i <;> dsimp
    · rw [hmv 0, hA0.1, hA2.1]; dsimp [x]
      rw [show (1 / 2) * (s * y) + α * t + β * (-20 * t) =
          (s * y ^ 2 - s * (t + 3 * z) * t - 20 * t * (s * (t + 3 * z) * (1 - 2 * y ^ 2))) /
            (2 * y) by dsimp [α, β]; field_simp [hy_pos.ne']; ring,
        hy2, show s * (9 / 10 - 3 * t ^ 2) - s * (t + 3 * z) * t -
            20 * t * (s * (t + 3 * z) * (1 - 2 * (9 / 10 - 3 * t ^ 2))) =
          s * (9 - 60 * t ^ 2) * (1 / 10 + 2 * t ^ 2) + s * z * (45 * t - 360 * t ^ 3) by ring,
        ← hz2, show s * (9 - 60 * t ^ 2) * z ^ 2 + s * z * (45 * t - 360 * t ^ 3) =
          s * z * ((9 - 60 * t ^ 2) * z + 45 * t - 360 * t ^ 3) by ring,
        hgi, mul_zero, zero_div]
    · rw [hmv 1, hA0.2.1, hA2.2.1]; dsimp [x]
      rw [show (1 / 2) * t + (3 / 2) * z + α * (s * y) + β * 0 =
          ((t + 3 * z) * (1 - s ^ 2)) / 2 by dsimp [α]; field_simp [hy_pos.ne']; ring,
        hs, sub_self, mul_zero, zero_div]
    · rw [hmv 2, hA0.2.2, hA2.2.2]; dsimp [x]
      rw [show (3 / 2) * (s * y) + α * z + β * (10 * z) =
          (3 * s * y ^ 2 - s * (t + 3 * z) * z +
            10 * z * (s * (t + 3 * z) * (1 - 2 * y ^ 2))) / (2 * y) by
          dsimp [α, β]; field_simp [hy_pos.ne']; ring,
        hy2, show 3 * s * (9 / 10 - 3 * t ^ 2) - s * (t + 3 * z) * z +
            10 * z * (s * (t + 3 * z) * (1 - 2 * (9 / 10 - 3 * t ^ 2))) =
          3 * s * (9 - 60 * t ^ 2) * (1 / 10 + 2 * t ^ 2) - s * t * (45 * t - 360 * t ^ 3) -
            (3 * s * z ^ 2 + s * t * z) * (9 - 60 * t ^ 2) by ring,
        ← hz2, show 3 * s * (9 - 60 * t ^ 2) * z ^ 2 - s * t * (45 * t - 360 * t ^ 3) -
            (3 * s * z ^ 2 + s * t * z) * (9 - 60 * t ^ 2) =
          -s * t * ((9 - 60 * t ^ 2) * z + 45 * t - 360 * t ^ 3) by ring,
        hgi, mul_zero, zero_div]
  have hgrad' : (ex54A₀' + α • ex54A₁ + (β + 1 / 2) • ex54A₂) *ᵥ x.ofLp = 0 := by
    rwa [show ex54A₀' + α • ex54A₁ + (β + 1 / 2) • ex54A₂ =
      ex54A₀ + α • ex54A₁ + β • ex54A₂ by ext i j; simp [ex54A₀']; ring]
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  have hsyz_ne : s * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hs_ne hy_pos.ne') hz_pos.ne'
  have htan : ∀ v : EuclideanSpace ℝ (Fin 3), v.ofLp ⬝ᵥ ex54A₁ *ᵥ x.ofLp = 0 →
      v.ofLp ⬝ᵥ ex54A₂ *ᵥ x.ofLp = 0 → v = (v 0 / (s * y * z)) • w := fun v hv1 hv2 ↦ by
    simp only [ex54A₁, ex54A₂, one_mulVec, mulVec_diagonal, dotProduct, Fin.sum_univ_three, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv1 hv2
    have hv2' : z * v 2 = 2 * t * v 0 := by linarith
    ext i; fin_cases i <;> dsimp [w]
    · exact (div_mul_cancel₀ _ hsyz_ne).symm
    · rw [div_mul_eq_mul_div, eq_div_iff hsyz_ne]; linear_combination z * hv1 - z * hv2'
    · rw [div_mul_eq_mul_div, eq_div_iff hsyz_ne]; linear_combination (s * y) * hv2'
  have hquad_w : w.ofLp ⬝ᵥ (ex54A₀ + α • ex54A₁ + β • ex54A₂) *ᵥ w.ofLp =
      -3 * t * s * y * z * (z + 6 * t) +
        α * (y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2) + β * (-2 * y ^ 2) := by
    rw [← quadForm_apply, quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix,
      quadForm_smul_matrix, quadForm_ex54A₀, quadForm_ex54A₁, quadForm_ex54A₂]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcoeff : -20 * (s * y * z) ^ 2 + 10 * (2 * t * (s * y)) ^ 2 = -2 * y ^ 2 := by
      rw [show -20 * (s * y * z) ^ 2 + 10 * (2 * t * (s * y)) ^ 2 =
        s ^ 2 * y ^ 2 * (-20 * z ^ 2 + 40 * t ^ 2) by ring, hs, hz2]; ring
    have h1 : (s * y * z) ^ 2 + (-3 * t * z) ^ 2 + (2 * t * (s * y)) ^ 2 =
        y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2 := by
      rw [show (s * y * z) ^ 2 + (-3 * t * z) ^ 2 + (2 * t * (s * y)) ^ 2 =
        s ^ 2 * (y ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2) + 9 * t ^ 2 * z ^ 2 by ring, hs, one_mul]
      ring
    rw [hcoeff, h1]; ring
  exact ⟨hy_pos, hz_pos, hy2, hz2, hx_feas, hgrad, hgrad', htan, hquad_w⟩

private lemma ex54_branch_localMin {t s : ℝ} (hs : s ^ 2 = 1) (ht : 3 * t ^ 2 < 9 / 10)
    (hroot : ex54GI t = 0)
    (hcond : let y := Real.sqrt (9 / 10 - 3 * t ^ 2); let z := Real.sqrt (1 / 10 + 2 * t ^ 2)
      let α := -s * (t + 3 * z) / (2 * y); let β := s * (t + 3 * z) * (1 - 2 * y ^ 2) / (2 * y)
      0 < β + 1 / 2 ∧
        0 < -3 * t * s * y * z * (z + 6 * t) +
          α * (y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2) + β * (-2 * y ^ 2)) :
    let x : EuclideanSpace ℝ (Fin 3) :=
      !₂[t, s * Real.sqrt (9 / 10 - 3 * t ^ 2), Real.sqrt (1 / 10 + 2 * t ^ 2)]
    x ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ ∧
      IsStrictLocalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x ∧
      IsStrictLocalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) x := by
  obtain ⟨hy_pos, hz_pos, _, _, hx_feas, hgrad, hgrad', htan, hquad_w⟩ :=
    ex54_branch_kkt_and_tangent hs ht hroot
  dsimp only at hcond
  set y := Real.sqrt (9 / 10 - 3 * t ^ 2); set z := Real.sqrt (1 / 10 + 2 * t ^ 2)
  set α := -s * (t + 3 * z) / (2 * y); set β := s * (t + 3 * z) * (1 - 2 * y ^ 2) / (2 * y)
  let w : EuclideanSpace ℝ (Fin 3) := !₂[s * y * z, -3 * t * z, 2 * t * (s * y)]
  have hw_pos : 0 < w.ofLp ⬝ᵥ (ex54A₀ + α • ex54A₁ + β • ex54A₂) *ᵥ w.ofLp :=
    hquad_w ▸ hcond.2
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  have hsyz_ne : s * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hs_ne hy_pos.ne') hz_pos.ne'
  have hssoc : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      v.ofLp ⬝ᵥ ex54A₁ *ᵥ (!₂[t, s * y, z] : EuclideanSpace ℝ (Fin 3)).ofLp = 0 →
      v.ofLp ⬝ᵥ ex54A₂ *ᵥ (!₂[t, s * y, z] : EuclideanSpace ℝ (Fin 3)).ofLp = 0 →
      0 < v.ofLp ⬝ᵥ (ex54A₀ + α • ex54A₁ + β • ex54A₂) *ᵥ v.ofLp := fun v hv_ne hv1 hv2 ↦ by
    have hv_eq := htan v hv1 hv2
    have hc_ne : v 0 / (s * y * z) ≠ 0 :=
      div_ne_zero (fun h0 ↦ hv_ne (by rw [hv_eq, h0, zero_div, zero_smul])) hsyz_ne
    rw [hv_eq, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    convert mul_pos (sq_pos_of_ne_zero hc_ne) hw_pos using 1; ring
  have hx_qq2 : (!₂[t, s * y, z] : EuclideanSpace ℝ (Fin 3)) ∈ qq2FeasibleSet ex54A₁ ex54A₂ :=
    ⟨((mem_qq2EqFeasibleSet_iff _ _ _).mp hx_feas).1,
      (((mem_qq2EqFeasibleSet_iff _ _ _).mp hx_feas).2).le⟩
  have hmat : ex54A₀' + α • ex54A₁ + (β + 1 / 2) • ex54A₂ =
      ex54A₀ + α • ex54A₁ + β • ex54A₂ := by ext i j; simp [ex54A₀']; ring
  refine ⟨hx_feas, isStrictLocalMinOn_qq2Eq_of_ssoc ex54A₀_isSymm ex54A₁_isSymm ex54A₂_isSymm
    hx_feas hgrad hssoc, isStrictLocalMinOn_qq2_of_ssoc ex54A₀'_isSymm ex54A₁_isSymm ex54A₂_isSymm
      hx_qq2 ((mem_qq2EqFeasibleSet_iff _ _ _).mp hx_feas).2 hcond.1 hgrad'
      fun v hv_ne hv1 hv2 ↦ by rw [hmat]; exact hssoc v hv_ne hv1 hv2⟩

private lemma ex54_root1_algebra {t y z α β : ℝ}
    (ht_lo : -0.07 < t) (ht_hi : t < -0.06) (hy_lo : 0.94 < y) (hy_hi : y < 0.95)
    (hz_lo : 0.327 < z) (hz_hi : z < 0.332) (hα_def : α = -(1 : ℝ) * (t + 3 * z) / (2 * y))
    (hβ_def : β = (1 : ℝ) * (t + 3 * z) * (1 - 2 * y ^ 2) / (2 * y)) :
    0 < β + 1 / 2 ∧
      0 < -3 * t * 1 * y * z * (z + 6 * t) +
        α * (y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2) + β * (-2 * y ^ 2) ∧
      (-0.1 : ℝ) < t * (1 * y) + 3 * (1 * y) * z := by
  have hy2_lo : 0.8836 < y ^ 2 := by nlinarith only [hy_lo]
  have hy2_hi : y ^ 2 < 0.9025 := by nlinarith only [hy_lo, hy_hi]
  have hz2_hi : z ^ 2 < 0.1103 := by nlinarith only [hz_lo, hz_hi]
  have ht2_hi : t ^ 2 < 0.0049 := by nlinarith only [ht_lo, ht_hi]
  have htz_lo : 0.911 < t + 3 * z := by linarith only [ht_lo, hz_lo]
  have htz_hi : t + 3 * z < 0.936 := by linarith only [ht_hi, hz_hi]
  have hα_lo : (-0.50 : ℝ) < α := by
    rw [hα_def, lt_div_iff₀ (by linarith only [hy_lo])]; nlinarith only [hy_lo, htz_hi]
  have hβ_lo : (-0.41 : ℝ) < β := by
    rw [hβ_def, lt_div_iff₀ (by linarith only [hy_lo])]
    have h12y : 1 - 2 * y ^ 2 < 0 := by linarith only [hy2_lo]
    have h1 : 0.936 * (1 - 2 * y ^ 2) < 1 * (t + 3 * z) * (1 - 2 * y ^ 2) := by
      nlinarith only [htz_hi, h12y]
    linarith only [h1, hy_lo, hy2_hi]
  have hβ_hi : β < -0.36 := by
    rw [hβ_def, div_lt_iff₀ (by linarith only [hy_lo])]
    have h12y : 1 - 2 * y ^ 2 < -0.7672 := by linarith only [hy2_lo]
    have h1 : 1 * (t + 3 * z) * (1 - 2 * y ^ 2) < 0.911 * (-0.7672) := by
      nlinarith only [htz_lo, h12y]
    linarith only [h1, hy_hi]
  have ht1 : -0.007 < -3 * t * 1 * y * z * (z + 6 * t) := by
    have hty : 3 * (-t) * y < 0.21 * 0.95 := by nlinarith only [ht_lo, ht_hi, hy_lo, hy_hi]
    have hty_pos : 0 < 3 * (-t) * y :=
      mul_pos (by linarith only [ht_hi]) (by linarith only [hy_lo])
    have htyz : 3 * (-t) * y * z < 0.21 * 0.95 * 0.332 := by
      nlinarith only [hty, hty_pos, hz_lo, hz_hi]
    have htyz_pos : 0 < 3 * (-t) * y * z := mul_pos hty_pos (by linarith only [hz_lo])
    have hz6_pos : 0 < -(z + 6 * t) := by linarith only [hz_hi, ht_hi]
    have hz6_hi : -(z + 6 * t) < 0.093 := by linarith only [hz_lo, ht_lo]
    have hprod : 3 * (-t) * y * z * (-(z + 6 * t)) < (0.21 * 0.95 * 0.332) * 0.093 := by
      nlinarith only [htyz, htyz_pos, hz6_pos, hz6_hi]
    linarith only [hprod]
  have ht2 : -0.062 < α * (y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2) := by
    have h1 : y ^ 2 * z ^ 2 < 0.9025 * 0.1103 := by
      nlinarith only [hy2_hi, hz2_hi, sq_nonneg y, sq_nonneg z]
    have h2 : 9 * t ^ 2 * z ^ 2 < 9 * 0.0049 * 0.1103 := by
      nlinarith only [ht2_hi, hz2_hi, sq_nonneg t, sq_nonneg z]
    have h3 : 4 * t ^ 2 * y ^ 2 < 4 * 0.0049 * 0.9025 := by
      nlinarith only [ht2_hi, hy2_hi, sq_nonneg t, sq_nonneg y]
    have hsum : y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2 < 0.123 := by
      linarith only [h1, h2, h3]
    have hpos : 0 ≤ y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2 := by positivity
    nlinarith only [hα_lo, hsum, hpos]
  have ht3 : 0.636 < β * (-2 * y ^ 2) := by nlinarith only [hβ_hi, hy2_lo]
  have hval : (-0.1 : ℝ) < t * (1 * y) + 3 * (1 * y) * z := by
    have h1 : -0.07 * 0.95 < t * y := by nlinarith only [ht_lo, hy_lo, hy_hi]
    have h2 : 3 * 0.94 * 0.327 < 3 * y * z := by nlinarith only [hy_lo, hz_lo]
    linarith only [h1, h2]
  exact ⟨by linarith only [hβ_lo], by linarith only [ht1, ht2, ht3], hval⟩

private lemma ex54_root1_bounds {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (-0.07 : ℝ) (-0.06))
    (hroot₁ : ex54GI t₁ = 0) :
    ex54XI t₁ ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ ∧
      IsStrictLocalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) (ex54XI t₁) ∧
      IsStrictLocalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) (ex54XI t₁) ∧
      (-0.1 : ℝ) < quadForm ex54A₀ (ex54XI t₁) := by
  have hy_lo : (0.94 : ℝ) < Real.sqrt (9 / 10 - 3 * t₁ ^ 2) :=
    Real.lt_sqrt (by norm_num) |>.mpr (by nlinarith [ht₁.1, ht₁.2])
  have hy_hi : Real.sqrt (9 / 10 - 3 * t₁ ^ 2) < 0.95 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith [ht₁.1, ht₁.2])
  have hz_lo : (0.327 : ℝ) < Real.sqrt (1 / 10 + 2 * t₁ ^ 2) :=
    Real.lt_sqrt (by norm_num) |>.mpr (by nlinarith [ht₁.1, ht₁.2])
  have hz_hi : Real.sqrt (1 / 10 + 2 * t₁ ^ 2) < 0.332 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith [ht₁.1, ht₁.2])
  obtain ⟨hb, hpos, hval⟩ :=
    ex54_root1_algebra ht₁.1 ht₁.2 hy_lo hy_hi hz_lo hz_hi rfl rfl
  obtain ⟨hfeas, hloc1, hloc2⟩ :=
    ex54_branch_localMin (s := 1) (by norm_num) (by nlinarith [ht₁.1, ht₁.2]) hroot₁ ⟨hb, hpos⟩
  have hx_eq : !₂[t₁, (1 : ℝ) * Real.sqrt (9 / 10 - 3 * t₁ ^ 2),
      Real.sqrt (1 / 10 + 2 * t₁ ^ 2)] = ex54XI t₁ := by ext i; fin_cases i <;> simp [ex54XI]
  rw [hx_eq] at hfeas hloc1 hloc2
  exact ⟨hfeas, hloc1, hloc2, by rw [quadForm_ex54A₀]; simpa [ex54XI] using hval⟩

private lemma ex54_root2_algebra {t y z α β : ℝ}
    (ht_lo : -0.35 < t) (ht_hi : t < -0.33) (hy_lo : 0.729 < y) (hy_hi : y < 0.758)
    (hz_lo : 0.563 < z) (hz_hi : z < 0.588) (hα_def : α = -(-1 : ℝ) * (t + 3 * z) / (2 * y))
    (hβ_def : β = (-1 : ℝ) * (t + 3 * z) * (1 - 2 * y ^ 2) / (2 * y)) :
    0 < β + 1 / 2 ∧
      0 < -3 * t * (-1) * y * z * (z + 6 * t) +
        α * (y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2) + β * (-2 * y ^ 2) ∧
      (-1.1 : ℝ) < t * (-1 * y) + 3 * (-1 * y) * z := by
  have hy2_lo : 0.5314 < y ^ 2 := by nlinarith only [hy_lo]
  have hy2_hi : y ^ 2 < 0.5746 := by nlinarith only [hy_lo, hy_hi]
  have htz_lo : 1.339 < t + 3 * z := by linarith only [ht_lo, hz_lo]
  have htz_hi : t + 3 * z < 1.434 := by linarith only [ht_hi, hz_hi]
  have hα_pos : 0 < α := by
    rw [hα_def]; exact div_pos (by linarith only [htz_lo]) (by linarith only [hy_lo])
  have hβ_pos : 0 < β := by
    rw [hβ_def]
    exact div_pos (mul_pos_of_neg_of_neg (by linarith only [htz_lo]) (by linarith only [hy2_lo]))
      (by linarith only [hy_lo])
  have hβ_hi : β < 0.15 := by
    rw [hβ_def, div_lt_iff₀ (by linarith only [hy_lo])]
    have hpos : 0 < 2 * y ^ 2 - 1 := by linarith only [hy2_lo]
    have hnum : (t + 3 * z) * (2 * y ^ 2 - 1) < 1.434 * (2 * 0.5746 - 1) := by
      nlinarith only [htz_lo, htz_hi, hy2_hi, hpos]
    linarith only [hnum, hy_lo]
  have ht1 : 0.56 < -3 * t * (-1) * y * z * (z + 6 * t) := by
    have hb : 0.99 * 0.729 < (3 * (-t)) * y := by nlinarith only [ht_hi, hy_lo]
    have hc : 0.99 * 0.729 * 0.563 < (3 * (-t)) * y * z := by nlinarith only [hb, hz_lo]
    have hd : 1.392 < -(z + 6 * t) := by linarith only [hz_hi, ht_hi]
    have hp : 0 < (3 * (-t)) * y * z := by linarith only [hc]
    have he : 0.56 < (3 * (-t)) * y * z * (-(z + 6 * t)) := by nlinarith only [hc, hd, hp]
    linarith only [he]
  have ht2 : 0 ≤ α * (y ^ 2 * z ^ 2 + 9 * t ^ 2 * z ^ 2 + 4 * t ^ 2 * y ^ 2) :=
    mul_nonneg hα_pos.le (by positivity)
  have ht3 : -0.18 < β * (-2 * y ^ 2) := by nlinarith only [hβ_pos, hβ_hi, hy2_hi]
  have hval : (-1.1 : ℝ) < t * (-1 * y) + 3 * (-1 * y) * z := by
    have h1 : 0.33 * 0.729 < (-t) * y := by nlinarith only [ht_hi, hy_lo]
    have h2 : 3 * y * z < 3 * 0.758 * 0.588 := by nlinarith only [hy_lo, hy_hi, hz_lo, hz_hi]
    linarith only [h1, h2]
  exact ⟨by linarith only [hβ_pos], by linarith only [ht1, ht2, ht3], hval⟩

private lemma ex54_root2_bounds {t₂ : ℝ} (ht₂ : t₂ ∈ Ioo (-0.35 : ℝ) (-0.33))
    (hroot₂ : ex54GI t₂ = 0) :
    ex54XII t₂ ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ ∧
      IsStrictLocalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) (ex54XII t₂) ∧
      IsStrictLocalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) (ex54XII t₂) ∧
      (-1.1 : ℝ) < quadForm ex54A₀ (ex54XII t₂) := by
  have hy_lo : (0.729 : ℝ) < Real.sqrt (9 / 10 - 3 * t₂ ^ 2) :=
    Real.lt_sqrt (by norm_num) |>.mpr (by nlinarith [ht₂.1, ht₂.2])
  have hy_hi : Real.sqrt (9 / 10 - 3 * t₂ ^ 2) < 0.758 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith [ht₂.1, ht₂.2])
  have hz_lo : (0.563 : ℝ) < Real.sqrt (1 / 10 + 2 * t₂ ^ 2) :=
    Real.lt_sqrt (by norm_num) |>.mpr (by nlinarith [ht₂.1, ht₂.2])
  have hz_hi : Real.sqrt (1 / 10 + 2 * t₂ ^ 2) < 0.588 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith [ht₂.1, ht₂.2])
  obtain ⟨hb, hpos, hval⟩ :=
    ex54_root2_algebra ht₂.1 ht₂.2 hy_lo hy_hi hz_lo hz_hi rfl rfl
  obtain ⟨hfeas, hloc1, hloc2⟩ :=
    ex54_branch_localMin (s := -1) (by norm_num) (by nlinarith [ht₂.1, ht₂.2]) hroot₂ ⟨hb, hpos⟩
  have hx_eq : !₂[t₂, (-1 : ℝ) * Real.sqrt (9 / 10 - 3 * t₂ ^ 2),
      Real.sqrt (1 / 10 + 2 * t₂ ^ 2)] = ex54XII t₂ := by ext i; fin_cases i <;> simp [ex54XII]
  rw [hx_eq] at hfeas hloc1 hloc2
  exact ⟨hfeas, hloc1, hloc2, by rw [quadForm_ex54A₀]; simpa [ex54XII] using hval⟩

private lemma isLocalNonGlobalMinOn_quadForm_neg {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) {S : Set (EuclideanSpace ℝ n)} (hS : ∀ y, -y ∈ S ↔ y ∈ S)
    {x : EuclideanSpace ℝ n} (hx : IsLocalNonGlobalMinOn (quadForm A) S x) :
    IsLocalNonGlobalMinOn (quadForm A) S (-x) := by
  have hquad_neg : ∀ y : EuclideanSpace ℝ n, quadForm A (-y) = quadForm A y := fun y ↦ by
    simp [quadForm_apply, mulVec_neg, dotProduct_neg]
  obtain ⟨hx_mem, hev, xGlob, hxGlob_mem, hxGlob_lt⟩ := hx
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨(hS x).mpr hx_mem, eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨r, hr_pos, fun y hy hy_mem ↦ ?_⟩), xGlob, hxGlob_mem, by rwa [hquad_neg]⟩
  have hdist : dist (-y) x < r := by
    rw [dist_eq_norm] at hy ⊢; rwa [show -y - x = -(y - -x) by abel, norm_neg]
  rw [hquad_neg x, ← hquad_neg y]
  exact hball hdist ((hS y).mpr hy_mem)

private lemma isStrictLocalNonGlobalMinOn_quadForm_neg {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) {S : Set (EuclideanSpace ℝ n)} (hS : ∀ y, -y ∈ S ↔ y ∈ S)
    {x : EuclideanSpace ℝ n} (hx : IsStrictLocalNonGlobalMinOn (quadForm A) S x) :
    IsStrictLocalNonGlobalMinOn (quadForm A) S (-x) := by
  have hquad_neg : ∀ y : EuclideanSpace ℝ n, quadForm A (-y) = quadForm A y := fun y ↦ by
    simp [quadForm_apply, mulVec_neg, dotProduct_neg]
  obtain ⟨⟨hx_mem, hev⟩, xGlob, hxGlob_mem, hxGlob_lt⟩ := hx
  obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨⟨(hS x).mpr hx_mem, Metric.eventually_nhds_iff.mpr
    ⟨r, hr_pos, fun y hy hy_mem hy_ne ↦ ?_⟩⟩, xGlob, hxGlob_mem, by rwa [hquad_neg]⟩
  have hdist : dist (-y) x < r := by
    rw [dist_eq_norm] at hy ⊢; rwa [show -y - x = -(y - -x) by abel, norm_neg]
  rw [hquad_neg x, ← hquad_neg y]
  exact hball hdist ((hS y).mpr hy_mem) (fun h ↦ hy_ne (by rw [← neg_neg y, h]))

private lemma ex54_four_ne {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (-0.07 : ℝ) (-0.06))
    (ht₂ : t₂ ∈ Ioo (-0.342 : ℝ) (-0.338)) :
    let a := ex54XI t₁; let b := ex54XII t₂
    a ≠ -a ∧ a ≠ b ∧ a ≠ -b ∧ -a ≠ b ∧ -a ≠ -b ∧ b ≠ -b := by
  have hy₁ : 0 < (ex54XI t₁) 1 := Real.sqrt_pos.mpr (by nlinarith [ht₁.1, ht₁.2])
  have hz₁ : 0 < (ex54XI t₁) 2 := Real.sqrt_pos.mpr (by positivity)
  have hy₂ : (ex54XII t₂) 1 < 0 :=
    neg_lt_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [ht₂.1, ht₂.2]))
  have hz₂ : 0 < (ex54XII t₂) 2 := Real.sqrt_pos.mpr (by positivity)
  have ne1 : ∀ {u v : EuclideanSpace ℝ (Fin 3)}, u 1 ≠ v 1 → u ≠ v := fun h heq ↦ h (by rw [heq])
  have ne2 : ∀ {u v : EuclideanSpace ℝ (Fin 3)}, u 2 ≠ v 2 → u ≠ v := fun h heq ↦ h (by rw [heq])
  exact ⟨ne2 (by simp; linarith), ne1 (by linarith), ne2 (by simp; linarith),
    ne2 (by simp; linarith), ne1 (by simp; linarith), ne2 (by simp; linarith)⟩

private lemma ex54_root3_global_bounds {t₃ : ℝ} (ht₃ : t₃ ∈ Ioo (0.360 : ℝ) 0.362)
    (hroot₃ : ex54GI t₃ = 0) :
    ex54XII t₃ ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ ∧
      quadForm ex54A₀ (ex54XII t₃) < -1.5 ∧
      IsGlobalMinOn (quadForm ex54A₀) (qq2FeasibleSet ex54A₁ ex54A₂) (ex54XII t₃) ∧
      IsGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) (ex54XII t₃) ∧
      (∀ x ∈ qq2FeasibleSet ex54A₁ ex54A₂,
        quadForm ex54A₀ x = quadForm ex54A₀ (ex54XII t₃) →
          x = ex54XII t₃ ∨ x = -ex54XII t₃) ∧
      (∀ x ∈ qq2FeasibleSet ex54A₁ ex54A₂,
        quadForm ex54A₀' x = quadForm ex54A₀' (ex54XII t₃) →
          x = ex54XII t₃ ∨ x = -ex54XII t₃) := by
  obtain ⟨hy_pos, hz_pos, hy2, hz2, hx_feas, hgrad, _, _, _⟩ :=
    ex54_branch_kkt_and_tangent (s := -1) (by norm_num) (by nlinarith [ht₃.1, ht₃.2]) hroot₃
  set y := Real.sqrt (9 / 10 - 3 * t₃ ^ 2)
  set z := Real.sqrt (1 / 10 + 2 * t₃ ^ 2)
  let xStar : EuclideanSpace ℝ (Fin 3) := !₂[t₃, (-1 : ℝ) * y, z]
  have hx_eq : xStar = ex54XII t₃ := by ext i; fin_cases i <;> simp [xStar, ex54XII, y, z]
  rw [← hx_eq]
  set α : ℝ := -(-1 : ℝ) * (t₃ + 3 * z) / (2 * y)
  set β : ℝ := (-1 : ℝ) * (t₃ + 3 * z) * (1 - 2 * y ^ 2) / (2 * y)
  let G : Matrix (Fin 3) (Fin 3) ℝ := ex54A₀ + α • ex54A₁ + β • ex54A₂
  have hGs : G.IsSymm := (ex54A₀_isSymm.add (ex54A₁_isSymm.smul α)).add (ex54A₂_isSymm.smul β)
  have hy_lo : (0.711 : ℝ) < y := Real.lt_sqrt (by norm_num) |>.mpr (by nlinarith [ht₃.1, ht₃.2])
  have hy_hi : y < 0.715 := Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith [ht₃.1, ht₃.2])
  have hz_lo : (0.599 : ℝ) < z := Real.lt_sqrt (by norm_num) |>.mpr (by nlinarith [ht₃.1, ht₃.2])
  have hz_hi : z < 0.602 := Real.sqrt_lt' (by norm_num) |>.mpr (by nlinarith [ht₃.1, ht₃.2])
  have hα_lo : (1.508 : ℝ) < α := by
    rw [show α = (t₃ + 3 * z) / (2 * y) by dsimp [α]; ring]
    exact (lt_div_iff₀ (by linarith only [hy_lo])).mpr (by nlinarith only [hy_hi, ht₃.1, hz_lo])
  have hα_hi : α < 1.525 := by
    rw [show α = (t₃ + 3 * z) / (2 * y) by dsimp [α]; ring]
    exact (div_lt_iff₀ (by linarith only [hy_lo])).mpr (by nlinarith only [hy_lo, ht₃.2, hz_hi])
  have h2y_lo : (0.013 : ℝ) < 2 * y ^ 2 - 1 := by
    rw [hy2]; nlinarith only [ht₃.1, ht₃.2]
  have h2y_hi : 2 * y ^ 2 - 1 < 0.023 := by
    rw [hy2]; nlinarith only [ht₃.1, ht₃.2]
  have hβ_eq : β = α * (2 * y ^ 2 - 1) := by dsimp [α, β]; ring
  have hβ_pos : 0 < β := by rw [hβ_eq]; exact mul_pos (by linarith) (by linarith)
  have hβ_hi : β < 0.036 := by
    rw [hβ_eq]; nlinarith only [hα_lo, hα_hi, h2y_lo, h2y_hi]
  have hG00_lo : (0.78 : ℝ) < α - 20 * β := by linarith only [hα_lo, hβ_hi]
  have hdet_pos : 0 < (α - 20 * β) * α - 1 / 4 := by
    nlinarith only [hG00_lo, hα_lo]
  have hG_quad : ∀ v : EuclideanSpace ℝ (Fin 3),
      0 ≤ quadForm G v ∧ (quadForm G v = 0 → v = (v 2 / z) • xStar) := fun v ↦ by
    let c : ℝ := v 2 / z
    let w : EuclideanSpace ℝ (Fin 3) := v - c • xStar
    have hw2 : w 2 = 0 := by
      change v 2 - (v 2 / z) * xStar 2 = 0
      dsimp [xStar]; field_simp [hz_pos.ne']; ring
    have hv_eq : v = w + c • xStar := by dsimp [w]; abel
    have hGx_zero : quadForm G xStar = 0 := by rw [quadForm_apply, hgrad, dotProduct_zero]
    have hcross : (c • xStar).ofLp ⬝ᵥ G *ᵥ w.ofLp = 0 := by
      have hsym : (c • xStar).ofLp ⬝ᵥ G *ᵥ w.ofLp = w.ofLp ⬝ᵥ G *ᵥ (c • xStar).ofLp := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hGs.eq, dotProduct_comm]
      rw [hsym, WithLp.ofLp_smul, mulVec_smul, hgrad, smul_zero, dotProduct_zero]
    have hGv_eq : quadForm G v = quadForm G w := by
      conv_lhs => rw [hv_eq]
      rw [quadForm_add hGs, quadForm_smul, hGx_zero, hcross]; ring
    have hGw_eq : quadForm G w =
        (α - 20 * β) * w 0 ^ 2 + w 0 * w 1 + α * w 1 ^ 2 := by
      change quadForm (ex54A₀ + α • ex54A₁ + β • ex54A₂) w = _
      rw [quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix,
        quadForm_ex54A₀, quadForm_ex54A₁, quadForm_ex54A₂, hw2]; ring
    have hsos : (α - 20 * β) * quadForm G w =
        ((α - 20 * β) * w 0 + (1 / 2) * w 1) ^ 2 + ((α - 20 * β) * α - 1 / 4) * w 1 ^ 2 := by
      rw [hGw_eq]; ring
    have hG00_pos : 0 < α - 20 * β := by linarith only [hG00_lo]
    have hnn : 0 ≤ quadForm G v := by
      rw [hGv_eq]
      have hprod : 0 ≤ (α - 20 * β) * quadForm G w := by
        rw [hsos]; exact add_nonneg (sq_nonneg _) (mul_nonneg hdet_pos.le (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hprod hG00_pos
    refine ⟨hnn, fun h0 ↦ ?_⟩
    rw [hGv_eq] at h0
    rw [h0, mul_zero] at hsos
    have hterm1 : ((α - 20 * β) * w 0 + (1 / 2) * w 1) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hdet_pos.le (sq_nonneg (w 1))]
    have hlin : (α - 20 * β) * w 0 + (1 / 2) * w 1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hterm1 (sq_nonneg _))
    have hterm2 : ((α - 20 * β) * α - 1 / 4) * w 1 ^ 2 = 0 := by
      rw [hlin, zero_pow two_ne_zero, zero_add] at hsos; exact hsos.symm
    have hw1 : w 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm2).resolve_left hdet_pos.ne')
    have hw0 : w 0 = 0 := by
      rw [hw1, mul_zero, add_zero] at hlin
      exact (mul_eq_zero.mp hlin).resolve_left hG00_pos.ne'
    have hw_zero : w = 0 := by ext i; fin_cases i <;> [exact hw0; exact hw1; exact hw2]
    calc v = w + c • xStar := hv_eq
      _ = 0 + c • xStar := by rw [hw_zero]
      _ = c • xStar := zero_add _
  have hx_qq2 : xStar ∈ qq2FeasibleSet ex54A₁ ex54A₂ := ⟨hx_feas.1, hx_feas.2.le⟩
  have hdiff₀ : ∀ x : EuclideanSpace ℝ (Fin 3), quadForm ex54A₁ x = 1 →
      quadForm ex54A₀ x - quadForm ex54A₀ xStar =
        quadForm G x + β * (1 - quadForm ex54A₂ x) := fun x hx1 ↦ by
    have hGx : quadForm G x =
        quadForm ex54A₀ x + α * quadForm ex54A₁ x + β * quadForm ex54A₂ x := by
      change quadForm (ex54A₀ + α • ex54A₁ + β • ex54A₂) x = _
      rw [quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix]
    have hGx0 : quadForm G xStar = 0 := by rw [quadForm_apply, hgrad, dotProduct_zero]
    have hGxs : quadForm G xStar =
        quadForm ex54A₀ xStar + α * quadForm ex54A₁ xStar + β * quadForm ex54A₂ xStar := by
      change quadForm (ex54A₀ + α • ex54A₁ + β • ex54A₂) xStar = _
      rw [quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix]
    rw [hx1, mul_one] at hGx
    rw [hGx0, hx_feas.1, hx_feas.2, mul_one, mul_one] at hGxs
    linarith
  have hdiff₀' : ∀ x : EuclideanSpace ℝ (Fin 3), quadForm ex54A₁ x = 1 →
      quadForm ex54A₀' x - quadForm ex54A₀' xStar =
        quadForm G x + (β + 1 / 2) * (1 - quadForm ex54A₂ x) := fun x hx1 ↦ by
    rw [quadForm_ex54A₀'_eq, quadForm_ex54A₀'_eq, hx_feas.2]
    linarith [hdiff₀ x hx1]
  have hval_lt : quadForm ex54A₀ xStar < -1.5 := by
    rw [quadForm_ex54A₀]
    have h1 : xStar 0 * xStar 1 < -0.360 * 0.711 := by
      change t₃ * ((-1 : ℝ) * y) < _; nlinarith only [ht₃.1, hy_lo]
    have h2 : 3 * xStar 1 * xStar 2 < -3 * 0.711 * 0.599 := by
      change 3 * ((-1 : ℝ) * y) * z < _; nlinarith only [hy_lo, hz_lo]
    linarith only [h1, h2]
  have hmin : IsGlobalMinOn (quadForm ex54A₀) (qq2FeasibleSet ex54A₁ ex54A₂) xStar := by
    refine ⟨hx_qq2, fun x hx ↦ ?_⟩
    have h0 := hdiff₀ x hx.1
    have hrem : 0 ≤ β * (1 - quadForm ex54A₂ x) := mul_nonneg hβ_pos.le (by linarith [hx.2])
    change quadForm ex54A₀ xStar ≤ quadForm ex54A₀ x
    linarith [h0, hrem, (hG_quad x).1]
  have hmin' : IsGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) xStar := by
    refine ⟨hx_qq2, fun x hx ↦ ?_⟩
    have h0 := hdiff₀' x hx.1
    have hrem : 0 ≤ (β + 1 / 2) * (1 - quadForm ex54A₂ x) :=
      mul_nonneg (by linarith only [hβ_pos]) (by linarith [hx.2])
    change quadForm ex54A₀' xStar ≤ quadForm ex54A₀' x
    linarith [h0, hrem, (hG_quad x).1]
  have huniq_of : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ qq2FeasibleSet ex54A₁ ex54A₂ →
      quadForm G x = 0 → x = xStar ∨ x = -xStar := fun x hx hGx ↦ by
    have hxc := (hG_quad x).2 hGx
    have hc2 : (x 2 / z) ^ 2 = 1 := by
      have h1 : quadForm ex54A₁ x = 1 := hx.1
      conv_lhs at h1 => rw [hxc]
      rw [quadForm_smul, hx_feas.1, mul_one] at h1
      exact h1
    rcases sq_eq_one_iff.mp hc2 with h1 | hm1
    · left; rw [hxc, h1, one_smul]
    · right; rw [hxc, hm1, neg_one_smul]
  have huniq : ∀ x ∈ qq2FeasibleSet ex54A₁ ex54A₂,
      quadForm ex54A₀ x = quadForm ex54A₀ xStar → x = xStar ∨ x = -xStar := fun x hx heq ↦ by
    have h0 := hdiff₀ x hx.1
    have hrem : 0 ≤ β * (1 - quadForm ex54A₂ x) := mul_nonneg hβ_pos.le (by linarith [hx.2])
    have hGx : quadForm G x = 0 := le_antisymm (by linarith) (hG_quad x).1
    exact huniq_of x hx hGx
  have huniq' : ∀ x ∈ qq2FeasibleSet ex54A₁ ex54A₂,
      quadForm ex54A₀' x = quadForm ex54A₀' xStar → x = xStar ∨ x = -xStar := fun x hx heq ↦ by
    have h0 := hdiff₀' x hx.1
    have hrem : 0 ≤ (β + 1 / 2) * (1 - quadForm ex54A₂ x) :=
      mul_nonneg (by linarith only [hβ_pos]) (by linarith [hx.2])
    have hGx : quadForm G x = 0 := le_antisymm (by linarith) (hG_quad x).1
    exact huniq_of x hx hGx
  exact ⟨hx_feas, hval_lt, hmin, hmin', huniq, huniq'⟩

private def ex54Poly (u : ℝ) : ℝ := 9 - 2190 * u + 34000 * u ^ 2 - 136000 * u ^ 3

private lemma ex54Poly_eq_zero_of_ex54GI {t : ℝ} (h : ex54GI t = 0) : ex54Poly (t ^ 2) = 0 := by
  have h1 : (9 - 60 * t ^ 2) * Real.sqrt (1 / 10 + 2 * t ^ 2) = -(45 * t - 360 * t ^ 3) := by
    dsimp [ex54GI] at h; linarith
  have hsq : (9 - 60 * t ^ 2) ^ 2 * (1 / 10 + 2 * t ^ 2) = (45 * t - 360 * t ^ 3) ^ 2 := by
    have h2 := congr_arg (· ^ 2) h1
    rw [mul_pow, Real.sq_sqrt (by positivity), neg_sq] at h2
    exact h2
  have hid : 9 * ex54Poly (t ^ 2) =
      10 * ((9 - 60 * t ^ 2) ^ 2 * (1 / 10 + 2 * t ^ 2) - (45 * t - 360 * t ^ 3) ^ 2) := by
    dsimp [ex54Poly]; ring
  linarith [hid, hsq]

private lemma ex54_gi_root_classify {t₁ t₂ t₃ t : ℝ}
    (ht₁ : t₁ ∈ Ioo (-0.07 : ℝ) (-0.06)) (hroot₁ : ex54GI t₁ = 0)
    (ht₂ : t₂ ∈ Ioo (-0.342 : ℝ) (-0.338)) (hroot₂ : ex54GI t₂ = 0)
    (ht₃ : t₃ ∈ Ioo (0.360 : ℝ) 0.362) (hroot₃ : ex54GI t₃ = 0)
    (hroot : ex54GI t = 0) : t = t₁ ∨ t = t₂ ∨ t = t₃ := by
  let u := t ^ 2; let u₁ := t₁ ^ 2; let u₂ := t₂ ^ 2; let u₃ := t₃ ^ 2
  have hp : ex54Poly u = 0 := ex54Poly_eq_zero_of_ex54GI hroot
  have hp₁ : ex54Poly u₁ = 0 := ex54Poly_eq_zero_of_ex54GI hroot₁
  have hp₂ : ex54Poly u₂ = 0 := ex54Poly_eq_zero_of_ex54GI hroot₂
  have hp₃ : ex54Poly u₃ = 0 := ex54Poly_eq_zero_of_ex54GI hroot₃
  have hu₁₂ : u₁ < u₂ := by
    have h1 : u₁ < 0.0049 := by dsimp [u₁]; nlinarith [ht₁.1, ht₁.2]
    have h2 : 0.114 < u₂ := by dsimp [u₂]; nlinarith [ht₂.1, ht₂.2]
    linarith
  have hu₂₃ : u₂ < u₃ := by
    have h2 : u₂ < 0.117 := by dsimp [u₂]; nlinarith [ht₂.1, ht₂.2]
    have h3 : 0.1296 < u₃ := by dsimp [u₃]; nlinarith [ht₃.1, ht₃.2]
    linarith
  have hu₁₃ : u₁ < u₃ := hu₁₂.trans hu₂₃
  let r12 : ℝ := -136000 * (u₂ ^ 2 + u₁ * u₂ + u₁ ^ 2) + 34000 * (u₂ + u₁) - 2190
  let r13 : ℝ := -136000 * (u₃ ^ 2 + u₁ * u₃ + u₁ ^ 2) + 34000 * (u₃ + u₁) - 2190
  let s123 : ℝ := -136000 * (u₁ + u₂ + u₃) + 34000
  have hr12 : r12 = 0 := by
    have hdiff : (u₂ - u₁) * r12 = ex54Poly u₂ - ex54Poly u₁ := by
      dsimp [r12, ex54Poly]; ring
    rw [hp₂, hp₁, sub_self] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hu₁₂.ne')
  have hr13 : r13 = 0 := by
    have hdiff : (u₃ - u₁) * r13 = ex54Poly u₃ - ex54Poly u₁ := by
      dsimp [r13, ex54Poly]; ring
    rw [hp₃, hp₁, sub_self] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hu₁₃.ne')
  have hs123 : s123 = 0 := by
    have hdiff : (u₃ - u₂) * s123 = r13 - r12 := by dsimp [r12, r13, s123]; ring
    rw [hr13, hr12, sub_self] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hu₂₃.ne')
  have hfac : ex54Poly u =
      ex54Poly u₁ + (u - u₁) * r12 + (u - u₁) * (u - u₂) * s123 -
        136000 * (u - u₁) * (u - u₂) * (u - u₃) := by
    dsimp [ex54Poly, r12, s123]; ring
  rw [hp₁, hr12, hs123, hp, mul_zero, mul_zero, add_zero, add_zero, zero_sub] at hfac
  have hprod : (u - u₁) * (u - u₂) * (u - u₃) = 0 := by linarith
  have hnot_neg : ∀ {r : ℝ}, 9 - 60 * r ^ 2 > 0 → ex54GI r = 0 → ex54GI (-r) ≠ 0 := by
    intro r hr_pos hr0 hrm
    have hsum : ex54GI (-r) + ex54GI r =
        2 * (9 - 60 * r ^ 2) * Real.sqrt (1 / 10 + 2 * r ^ 2) := by
      dsimp [ex54GI]; ring
    rw [hr0, hrm, add_zero] at hsum
    have hpos : 0 < 2 * (9 - 60 * r ^ 2) * Real.sqrt (1 / 10 + 2 * r ^ 2) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
    linarith
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h1) with rfl | rfl
      · exact Or.inl rfl
      · exfalso; exact hnot_neg (by nlinarith [ht₁.1, ht₁.2]) hroot₁ hroot
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h2) with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; exact hnot_neg (by nlinarith [ht₂.1, ht₂.2]) hroot₂ hroot
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h3) with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exfalso; exact hnot_neg (by nlinarith [ht₃.1, ht₃.2]) hroot₃ hroot

private noncomputable def ex54Curve (s u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u, s * Real.sqrt (9 / 10 - 3 * u ^ 2), Real.sqrt (1 / 10 + 2 * u ^ 2)]

private lemma ex54Curve_continuous (s : ℝ) : Continuous (ex54Curve s) :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_id
    · exact continuous_const.mul
        (continuous_const.sub (continuous_const.mul (continuous_pow 2))).sqrt
    · exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).sqrt)

private lemma ex54Curve_mem_eq {s u : ℝ} (hs : s ^ 2 = 1) (hu : 3 * u ^ 2 ≤ 9 / 10) :
    ex54Curve s u ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ := by
  rw [mem_qq2EqFeasibleSet_iff, quadForm_ex54A₁, quadForm_ex54A₂]
  simp only [ex54Curve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, hs, one_mul, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
  constructor <;> ring

private lemma ex54Curve_quadForm_neg (s u : ℝ) :
    quadForm ex54A₀ (ex54Curve (-s) u) = -quadForm ex54A₀ (ex54Curve s u) := by
  simp only [quadForm_ex54A₀, ex54Curve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ex54_not_isLocalMin_of_opp_strictMin {s t : ℝ} (hs : s ^ 2 = 1)
    (ht : 3 * t ^ 2 < 9 / 10)
    (hopp : ∀ᶠ u in 𝓝 t, u ≠ t →
      quadForm ex54A₀ (ex54Curve s t) < quadForm ex54A₀ (ex54Curve s u)) :
    ¬ IsLocalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) (ex54Curve (-s) t) := by
  intro hloc
  have hneg_s : (-s) ^ 2 = 1 := by rw [neg_sq]; exact hs
  have hcont : ContinuousAt (ex54Curve (-s)) t := (ex54Curve_continuous (-s)).continuousAt
  have hopen : ∀ᶠ u in 𝓝 t, 3 * u ^ 2 ≤ 9 / 10 := by
    have ho : IsOpen {u : ℝ | 3 * u ^ 2 < 9 / 10} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds ht] with u hu; exact hu.le
  have hfeas : ∀ᶠ u in 𝓝 t, ex54Curve (-s) u ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ := by
    filter_upwards [hopen] with u hu; exact ex54Curve_mem_eq hneg_s hu
  have hpull : ∀ᶠ u in 𝓝 t,
      quadForm ex54A₀ (ex54Curve (-s) t) ≤ quadForm ex54A₀ (ex54Curve (-s) u) :=
    (tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto, hfeas⟩).eventually hloc
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hopp.and hpull)
  have hdist : dist (t + r / 2) t < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]; exact half_lt_self hr_pos
  obtain ⟨h1, h2⟩ := hr hdist
  have hlt := h1 (by linarith)
  rw [ex54Curve_quadForm_neg, ex54Curve_quadForm_neg] at h2
  linarith

private lemma ex54_equality_localNonGlobalMin_classify {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-0.07 : ℝ) (-0.06)) (hroot₁ : ex54GI t₁ = 0)
    (ht₂ : t₂ ∈ Ioo (-0.342 : ℝ) (-0.338)) (hroot₂ : ex54GI t₂ = 0)
    (ht₃ : t₃ ∈ Ioo (0.360 : ℝ) 0.362) (hroot₃ : ex54GI t₃ = 0)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : IsLocalNonGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x) :
    x = ex54XI t₁ ∨ x = -ex54XI t₁ ∨ x = ex54XII t₂ ∨ x = -ex54XII t₂ := by
  have hpos_x2_case : ∀ {y : EuclideanSpace ℝ (Fin 3)}, 0 < y 2 →
      IsLocalNonGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) y →
      y = ex54XI t₁ ∨ y = ex54XII t₂ := by
    intro y hy2 hy_ng
    obtain ⟨hy2_sq, hy1_sq⟩ := ex54_eq_coords hy_ng.mem
    have hy1_ne : y 1 ≠ 0 := by
      intro hy1_eq
      have hy0_sq : y 0 ^ 2 = 3 / 10 := by
        rw [hy1_eq, zero_pow two_ne_zero] at hy1_sq; linarith
      have hy2_val : y 2 = Real.sqrt (7 / 10) := by
        rw [← Real.sqrt_sq hy2.le, hy2_sq, hy0_sq]; norm_num
      let s₀ : ℝ := if 0 < y 0 then 1 else -1
      have hs₀_sq : s₀ ^ 2 = 1 := by dsimp [s₀]; split_ifs <;> norm_num
      have hy0_val : y 0 = s₀ * Real.sqrt (3 / 10) := by
        have habs : |y 0| = Real.sqrt (3 / 10) := by rw [← Real.sqrt_sq_eq_abs, hy0_sq]
        have hy0_ne : y 0 ≠ 0 := fun h0 ↦ by rw [h0] at hy0_sq; norm_num at hy0_sq
        dsimp [s₀]; split_ifs with hp
        · rw [← abs_of_pos hp, habs, one_mul]
        · have hn : y 0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hy0_ne
          rw [← neg_neg (y 0), ← abs_of_neg hn, habs]; ring
      let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦
        !₂[s₀ * Real.sqrt (3 / 10 - u ^ 2 / 3), u, Real.sqrt (7 / 10 - 2 * u ^ 2 / 3)]
      have hγ_zero : γ 0 = y := by
        ext i; fin_cases i <;> simp [γ, hy0_val, hy1_eq, hy2_val]
      have hγ_cont : Continuous γ :=
        (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const.mul
              (continuous_const.sub ((continuous_pow 2).div_const 3)).sqrt
          · exact continuous_id
          · exact (continuous_const.sub
              ((continuous_const.mul (continuous_pow 2)).div_const 3)).sqrt)
      have hγ_mem : ∀ {u : ℝ}, |u| < 1 / 2 → γ u ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ := fun {u} hu ↦ by
        have hu2 : u ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp hu]
        rw [mem_qq2EqFeasibleSet_iff, quadForm_ex54A₁, quadForm_ex54A₂]
        simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [mul_pow, hs₀_sq, one_mul, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        constructor <;> ring
      have hγ_loc : ∀ᶠ u in 𝓝 (0 : ℝ),
          u ∈ Ioo (-1 / 2 : ℝ) (1 / 2) → quadForm ex54A₀ y ≤ quadForm ex54A₀ (γ u) := by
        have hnhds : Tendsto γ (𝓝 0) (𝓝 y) := by rw [← hγ_zero]; exact hγ_cont.tendsto 0
        have hpull : ∀ᶠ u in 𝓝 (0 : ℝ),
            γ u ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ → quadForm ex54A₀ y ≤ quadForm ex54A₀ (γ u) :=
          hnhds.eventually (eventually_nhdsWithin_iff.mp hy_ng.isLocalMinOn)
        filter_upwards [hpull] with u hu hu_ioo
        exact hu (hγ_mem (abs_lt.mpr ⟨by linarith [hu_ioo.1], by linarith [hu_ioo.2]⟩))
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hγ_loc
      let u := -min (r / 2) (1 / 4)
      have hu_neg : u < 0 := by
        dsimp [u]; linarith [lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
      have hu_ioo : u ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
        dsimp [u]; constructor <;> linarith [min_le_right (r / 2) (1 / 4),
          lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
      have hdist : dist u 0 < r := by
        rw [Real.dist_eq, sub_zero, show u = -min (r / 2) (1 / 4) from rfl, abs_neg,
          abs_of_pos (lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 4))]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hle := hr hdist hu_ioo
      have hy_val : quadForm ex54A₀ y = 0 := by rw [quadForm_ex54A₀, hy1_eq]; ring
      have hbr_pos : 0 < s₀ * Real.sqrt (3 / 10 - u ^ 2 / 3) +
          3 * Real.sqrt (7 / 10 - 2 * u ^ 2 / 3) := by
        have hu2 : u ^ 2 < 1 / 4 := by nlinarith [hu_ioo.1, hu_ioo.2]
        have hsq1 : (s₀ * Real.sqrt (3 / 10 - u ^ 2 / 3)) ^ 2 ≤ 3 / 10 := by
          rw [mul_pow, hs₀_sq, one_mul, Real.sq_sqrt (by linarith)]; linarith [sq_nonneg u]
        have hsq2 : 9 / 2 < (3 * Real.sqrt (7 / 10 - 2 * u ^ 2 / 3)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
        have h1_le : -Real.sqrt (9 / 2) < s₀ * Real.sqrt (3 / 10 - u ^ 2 / 3) := by
          nlinarith [Real.sqrt_nonneg (9 / 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 2)]
        have h2_gt : Real.sqrt (9 / 2) < 3 * Real.sqrt (7 / 10 - 2 * u ^ 2 / 3) := by
          nlinarith [Real.sqrt_nonneg (9 / 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 2),
            Real.sqrt_nonneg (7 / 10 - 2 * u ^ 2 / 3)]
        linarith
      have hval_u : quadForm ex54A₀ (γ u) =
          u * (s₀ * Real.sqrt (3 / 10 - u ^ 2 / 3) + 3 * Real.sqrt (7 / 10 - 2 * u ^ 2 / 3)) := by
        rw [quadForm_ex54A₀]; simp [γ]; ring
      have hneg := mul_neg_of_neg_of_pos hu_neg hbr_pos
      linarith
    let t := y 0
    let s : ℝ := if 0 < y 1 then 1 else -1
    have hs : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
    have ht : 3 * t ^ 2 < 9 / 10 := by
      have hsq : 0 < y 1 ^ 2 := sq_pos_of_ne_zero hy1_ne
      dsimp [t]; linarith
    have hy0_eq : y = ex54Curve s t := by
      have hsy : y 1 = s * Real.sqrt (9 / 10 - 3 * t ^ 2) := by
        have habs : |y 1| = Real.sqrt (9 / 10 - 3 * t ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs, show y 1 ^ 2 = 9 / 10 - 3 * t ^ 2 from hy1_sq]
        dsimp [s]; split_ifs with hp
        · rw [← abs_of_pos hp, habs, one_mul]
        · have hn : y 1 < 0 := lt_of_le_of_ne (not_lt.mp hp) hy1_ne
          rw [← neg_neg (y 1), ← abs_of_neg hn, habs]; ring
      have hz_eq : y 2 = Real.sqrt (1 / 10 + 2 * t ^ 2) := by
        rw [← Real.sqrt_sq hy2.le, show y 2 ^ 2 = 1 / 10 + 2 * t ^ 2 from hy2_sq]
      ext i; fin_cases i <;> [rfl; exact hsy; exact hz_eq]
    have hgi_t : ex54GI t = 0 := by
      let φ : ℝ → ℝ := fun u ↦ quadForm ex54A₀ (ex54Curve s u)
      have hopen : ∀ᶠ u in 𝓝 t, 3 * u ^ 2 ≤ 9 / 10 := by
        have ho : IsOpen {u : ℝ | 3 * u ^ 2 < 9 / 10} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds ht] with u hu; exact hu.le
      have hloc_φ : IsLocalMin φ t := by
        have hcont : Tendsto (ex54Curve s) (𝓝 t) (𝓝 y) := by
          rw [hy0_eq]; exact (ex54Curve_continuous s).tendsto t
        have hpull : ∀ᶠ u in 𝓝 t,
            ex54Curve s u ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ →
              quadForm ex54A₀ (ex54Curve s t) ≤ quadForm ex54A₀ (ex54Curve s u) := by
          rw [← hy0_eq]; exact hcont.eventually (eventually_nhdsWithin_iff.mp hy_ng.isLocalMinOn)
        filter_upwards [hpull, hopen] with u hu hle
        exact hu (ex54Curve_mem_eq hs hle)
      set yv := Real.sqrt (9 / 10 - 3 * t ^ 2)
      set zv := Real.sqrt (1 / 10 + 2 * t ^ 2)
      have hy_pos : 0 < yv := Real.sqrt_pos.mpr (by linarith)
      have hz_pos : 0 < zv := Real.sqrt_pos.mpr (by positivity)
      have hy2' : yv ^ 2 = 9 / 10 - 3 * t ^ 2 := Real.sq_sqrt (by linarith)
      have hz2' : zv ^ 2 = 1 / 10 + 2 * t ^ 2 := Real.sq_sqrt (by positivity)
      have hdy : HasDerivAt (fun u ↦ Real.sqrt (9 / 10 - 3 * u ^ 2)) ((-6 * t) / (2 * yv)) t :=
        (((hasDerivAt_const t (9 / 10)).sub ((hasDerivAt_pow 2 t).const_mul 3)).congr_deriv
          (by norm_num; ring)).sqrt (by linarith : (9 / 10 - 3 * t ^ 2 : ℝ) ≠ 0)
      have hdz : HasDerivAt (fun u ↦ Real.sqrt (1 / 10 + 2 * u ^ 2)) ((4 * t) / (2 * zv)) t :=
        (((hasDerivAt_const t (1 / 10)).add ((hasDerivAt_pow 2 t).const_mul 2)).congr_deriv
          (by norm_num; ring)).sqrt (by positivity : (1 / 10 + 2 * t ^ 2 : ℝ) ≠ 0)
      have hdsy : HasDerivAt (fun u ↦ s * Real.sqrt (9 / 10 - 3 * u ^ 2))
          (s * ((-6 * t) / (2 * yv))) t := hdy.const_mul s
      have hd1 : HasDerivAt (fun u ↦ u * (s * Real.sqrt (9 / 10 - 3 * u ^ 2)))
          (1 * (s * yv) + t * (s * ((-6 * t) / (2 * yv)))) t := (hasDerivAt_id' t).mul hdsy
      have hd2 : HasDerivAt (fun u ↦ 3 * (s * Real.sqrt (9 / 10 - 3 * u ^ 2)) *
            Real.sqrt (1 / 10 + 2 * u ^ 2))
          ((3 * (s * ((-6 * t) / (2 * yv)))) * zv + (3 * (s * yv)) * ((4 * t) / (2 * zv))) t :=
        (hdsy.const_mul 3).mul hdz
      have hφ_eq : φ = fun u ↦ u * (s * Real.sqrt (9 / 10 - 3 * u ^ 2)) +
          3 * (s * Real.sqrt (9 / 10 - 3 * u ^ 2)) * Real.sqrt (1 / 10 + 2 * u ^ 2) := by
        ext u; rw [show φ u = quadForm ex54A₀ (ex54Curve s u) from rfl, quadForm_ex54A₀]
        simp [ex54Curve]
      have hdφ : HasDerivAt φ (s * ex54GI t / (10 * yv * zv)) t := by
        rw [hφ_eq]; refine (hd1.add hd2).congr_deriv ?_
        dsimp [ex54GI]
        change 1 * (s * yv) + t * (s * (-6 * t / (2 * yv))) +
            (3 * (s * (-6 * t / (2 * yv))) * zv + 3 * (s * yv) * (4 * t / (2 * zv))) =
          s * ((9 - 60 * t ^ 2) * zv + 45 * t - 360 * t ^ 3) / (10 * yv * zv)
        field_simp [hy_pos.ne', hz_pos.ne']
        rw [hy2', hz2']; ring
      have hzero := hloc_φ.hasDerivAt_eq_zero hdφ
      have hden_ne : (10 : ℝ) * yv * zv ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hy_pos.ne') hz_pos.ne'
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hden_ne)).resolve_left hs_ne
    have hxi_eq : ∀ u : ℝ, ex54Curve 1 u = ex54XI u := fun u ↦ by
      ext i; fin_cases i <;> simp [ex54Curve, ex54XI]
    have hxii_eq : ∀ u : ℝ, ex54Curve (-1) u = ex54XII u := fun u ↦ by
      ext i; fin_cases i <;> simp [ex54Curve, ex54XII]
    rcases ex54_gi_root_classify ht₁ hroot₁ ht₂ hroot₂ ht₃ hroot₃ hgi_t with ht_eq | ht_eq | ht_eq
    · rw [ht_eq] at hy0_eq ht
      by_cases hs1 : s = 1
      · left; rw [hy0_eq, hs1, hxi_eq]
      · have hsm : s = -1 := by
          dsimp [s] at hs1 ⊢; split_ifs at hs1 ⊢ <;> [exact absurd rfl hs1; rfl]
        rw [hsm] at hy0_eq
        obtain ⟨_, hloc₁, _, _⟩ := ex54_root1_bounds ht₁ hroot₁
        have hopp : ∀ᶠ u in 𝓝 t₁, u ≠ t₁ →
            quadForm ex54A₀ (ex54Curve 1 t₁) < quadForm ex54A₀ (ex54Curve 1 u) := by
          have hcont : Tendsto (ex54Curve 1) (𝓝 t₁) (𝓝 (ex54XI t₁)) := by
            rw [← hxi_eq t₁]; exact (ex54Curve_continuous 1).tendsto t₁
          have hopen : ∀ᶠ u in 𝓝 t₁, 3 * u ^ 2 ≤ 9 / 10 := by
            have ho : IsOpen {u : ℝ | 3 * u ^ 2 < 9 / 10} :=
              isOpen_lt (by fun_prop) continuous_const
            filter_upwards [ho.mem_nhds ht] with u hu; exact hu.le
          filter_upwards [hcont.eventually hloc₁.2, hopen] with u hu hm hne
          have hne' : ex54Curve 1 u ≠ ex54XI t₁ := fun heq ↦ hne (by
            simpa [ex54Curve, ex54XI] using
              congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq)
          simpa only [hxi_eq t₁] using hu (ex54Curve_mem_eq (by norm_num) hm) hne'
        exact absurd (hy0_eq ▸ hy_ng.isLocalMinOn)
          (ex54_not_isLocalMin_of_opp_strictMin (s := 1) (by norm_num) ht hopp)
    · rw [ht_eq] at hy0_eq ht
      by_cases hsm : s = -1
      · right; rw [hy0_eq, hsm, hxii_eq]
      · have hs1 : s = 1 := by
          dsimp [s] at hsm ⊢; split_ifs at hsm ⊢ <;> [rfl; exact absurd rfl hsm]
        rw [hs1] at hy0_eq
        obtain ⟨_, hloc₂, _, _⟩ := ex54_root2_bounds
          ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ hroot₂
        have hopp : ∀ᶠ u in 𝓝 t₂, u ≠ t₂ →
            quadForm ex54A₀ (ex54Curve (-1) t₂) < quadForm ex54A₀ (ex54Curve (-1) u) := by
          have hcont : Tendsto (ex54Curve (-1)) (𝓝 t₂) (𝓝 (ex54XII t₂)) := by
            rw [← hxii_eq t₂]; exact (ex54Curve_continuous (-1)).tendsto t₂
          have hopen : ∀ᶠ u in 𝓝 t₂, 3 * u ^ 2 ≤ 9 / 10 := by
            have ho : IsOpen {u : ℝ | 3 * u ^ 2 < 9 / 10} :=
              isOpen_lt (by fun_prop) continuous_const
            filter_upwards [ho.mem_nhds ht] with u hu; exact hu.le
          filter_upwards [hcont.eventually hloc₂.2, hopen] with u hu hm hne
          have hne' : ex54Curve (-1) u ≠ ex54XII t₂ := fun heq ↦ hne (by
            simpa [ex54Curve, ex54XII] using
              congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq)
          simpa only [hxii_eq t₂] using hu (ex54Curve_mem_eq (by norm_num) hm) hne'
        have hloc' := ex54_not_isLocalMin_of_opp_strictMin (s := -1) (by norm_num) ht hopp
        rw [neg_neg] at hloc'
        exact absurd (hy0_eq ▸ hy_ng.isLocalMinOn) hloc'
    · exfalso
      rw [ht_eq] at hy0_eq ht
      obtain ⟨_, _, hmin₃, _, huniq₃, _⟩ := ex54_root3_global_bounds ht₃ hroot₃
      have hss : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> tauto
      rcases hss with hs1 | hsm
      · rw [hs1] at hy0_eq
        have hopp : ∀ᶠ u in 𝓝 t₃, u ≠ t₃ →
            quadForm ex54A₀ (ex54Curve (-1) t₃) < quadForm ex54A₀ (ex54Curve (-1) u) := by
          have ho : IsOpen {u : ℝ | 3 * u ^ 2 < 9 / 10} := isOpen_lt (by fun_prop) continuous_const
          filter_upwards [ho.mem_nhds ht] with u hu hne
          have hfeas_u : ex54Curve (-1) u ∈ qq2FeasibleSet ex54A₁ ex54A₂ :=
            let hm := ex54Curve_mem_eq (by norm_num) hu.le; ⟨hm.1, hm.2.le⟩
          have hle_u : quadForm ex54A₀ (ex54XII t₃) ≤ quadForm ex54A₀ (ex54XII u) := by
            rw [← hxii_eq u]; exact hmin₃.2 hfeas_u
          rw [hxii_eq t₃, hxii_eq u]
          refine lt_of_le_of_ne hle_u fun heq ↦ ?_
          rcases huniq₃ (ex54XII u) (hxii_eq u ▸ hfeas_u) heq.symm with hpos | hneg
          · exact hne (by
              simpa [ex54XII] using congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hpos)
          · have h2 : (ex54XII u) 2 = -(ex54XII t₃) 2 :=
              congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hneg
            have hp1 : 0 < (ex54XII u) 2 := Real.sqrt_pos.mpr (by positivity)
            have hp2 : 0 < (ex54XII t₃) 2 := Real.sqrt_pos.mpr (by positivity)
            linarith
        have hloc' := ex54_not_isLocalMin_of_opp_strictMin (s := -1) (by norm_num) ht hopp
        rw [neg_neg] at hloc'
        exact hloc' (hy0_eq ▸ hy_ng.isLocalMinOn)
      · rw [hsm, hxii_eq] at hy0_eq
        rw [← hy0_eq] at hmin₃
        obtain ⟨z, hz, hlt⟩ := hy_ng.2.2
        exact not_le_of_gt hlt (hmin₃.2 ⟨hz.1, hz.2.le⟩)
  obtain ⟨hx2_sq, _⟩ := ex54_eq_coords hx.mem
  have hx2_ne : x 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hx2_sq; nlinarith [sq_nonneg (x 0)]
  have hS_symm : ∀ y : EuclideanSpace ℝ (Fin 3),
      -y ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ ↔ y ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ := fun y ↦ by
    simp [mem_qq2EqFeasibleSet_iff, quadForm_apply, mulVec_neg, dotProduct_neg]
  rcases lt_or_gt_of_ne hx2_ne with hx2_neg | hx2_pos
  · have hmx : 0 < (-x) 2 := by simp; linarith
    rcases hpos_x2_case hmx (isLocalNonGlobalMinOn_quadForm_neg ex54A₀ hS_symm hx) with h | h
    · right; left; exact neg_eq_iff_eq_neg.mp h
    · right; right; right; exact neg_eq_iff_eq_neg.mp h
  · rcases hpos_x2_case hx2_pos hx with h | h
    · left; exact h
    · right; right; left; exact h

/-- **Global minimizers of `\eqref{eq:ex4}` on the equality intersection**:
there exists `t₃* ∈ (0.360, 0.362)` (`t₃* ≈ 0.3611`) such that `±x^{II}(t₃*)` are the unique
global minimizers of `quadForm ex54A₀` on `qq2EqFeasibleSet ex54A₁ ex54A₂` (and even on
`qq2FeasibleSet ex54A₁ ex54A₂`). -/
theorem ex54_equality_globalMin :
    ∃ t₃ ∈ Ioo (0.360 : ℝ) 0.362,
      let xGlob := ex54XII t₃
      IsGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) xGlob ∧
        IsGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) (-xGlob) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          IsGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x →
            x = xGlob ∨ x = -xGlob := by
  obtain ⟨t₃, ht₃, hroot₃⟩ := ex54_root_t3
  obtain ⟨hx_eq, _, hmin, _, huniq, _⟩ := ex54_root3_global_bounds ht₃ hroot₃
  have hS_symm : ∀ y : EuclideanSpace ℝ (Fin 3),
      -y ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ ↔ y ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ := fun y ↦ by
    simp [mem_qq2EqFeasibleSet_iff, quadForm_apply, mulVec_neg, dotProduct_neg]
  have hsub : qq2EqFeasibleSet ex54A₁ ex54A₂ ⊆ qq2FeasibleSet ex54A₁ ex54A₂ :=
    fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have hmin_eq : IsGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) (ex54XII t₃) :=
    ⟨hx_eq, fun _ hy ↦ hmin.2 (hsub hy)⟩
  have hmin_neg : IsGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂)
      (-ex54XII t₃) := by
    refine ⟨(hS_symm _).mpr hx_eq, fun y hy ↦ ?_⟩
    rw [show quadForm ex54A₀ (-ex54XII t₃) = quadForm ex54A₀ (ex54XII t₃) by
      simp [quadForm_apply, mulVec_neg, dotProduct_neg]]
    exact hmin_eq.2 hy
  refine ⟨t₃, ht₃, hmin_eq, hmin_neg, fun x hx ↦ ?_⟩
  exact huniq x (hsub hx.mem) (le_antisymm (hx.2 hx_eq) (hmin_eq.2 hx.mem))

/-- **Global minimizers of the shifted `(QQ2)` instance of `\eqref{eq:ex4}`**:
there exists `t₃* ∈ (0.360, 0.362)` (`t₃* ≈ 0.3611`) such that `±x^{II}(t₃*)` are the unique
global minimizers of `quadForm ex54A₀'` on `qq2FeasibleSet ex54A₁ ex54A₂`. -/
theorem ex54_perturbed_qq2_globalMin :
    ∃ t₃ ∈ Ioo (0.360 : ℝ) 0.362,
      let xGlob := ex54XII t₃
      IsGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) xGlob ∧
        IsGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) (-xGlob) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          IsGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) x →
            x = xGlob ∨ x = -xGlob := by
  obtain ⟨t₃, ht₃, hroot₃⟩ := ex54_root_t3
  obtain ⟨_, _, _, hmin', _, huniq'⟩ := ex54_root3_global_bounds ht₃ hroot₃
  have hS_symm : ∀ y : EuclideanSpace ℝ (Fin 3),
      -y ∈ qq2FeasibleSet ex54A₁ ex54A₂ ↔ y ∈ qq2FeasibleSet ex54A₁ ex54A₂ := fun y ↦ by
    simp [quadForm_apply, mulVec_neg, dotProduct_neg]
  have hmin_neg : IsGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂)
      (-ex54XII t₃) := by
    refine ⟨(hS_symm _).mpr hmin'.mem, fun y hy ↦ ?_⟩
    rw [show quadForm ex54A₀' (-ex54XII t₃) = quadForm ex54A₀' (ex54XII t₃) by
      simp [quadForm_apply, mulVec_neg, dotProduct_neg]]
    exact hmin'.2 hy
  refine ⟨t₃, ht₃, hmin', hmin_neg, fun x hx ↦ ?_⟩
  exact huniq' x hx.mem (le_antisymm (hx.2 hmin'.mem) (hmin'.2 hx.mem))

/-- **Four strict local non-global minimizers on the two-equality intersection**: on
`qq2EqFeasibleSet ex54A₁ ex54A₂`, there exist four pairwise distinct
points `±x^I(t₁*)` (`t₁* ∈ (-0.07, -0.06)`) and `±x^{II}(t₂*)` (`t₂* ∈ (-0.342, -0.338)`) that are
all the local (and strict local) non-global minimizers of `quadForm ex54A₀`. -/
theorem ex54_equality_four_strictLocalNonGlobalMin :
    ∃ x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin 3),
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧
      IsStrictLocalNonGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x₁ ∧
      IsStrictLocalNonGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x₂ ∧
      IsStrictLocalNonGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x₃ ∧
      IsStrictLocalNonGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x₄ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        IsLocalNonGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x →
          x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄ := by
  obtain ⟨t₁, ht₁, hroot₁⟩ := ex54_root_t1
  obtain ⟨t₂, ht₂, hroot₂⟩ := ex54_root_t2
  obtain ⟨t₃, ht₃, hroot₃⟩ := ex54_root_t3
  obtain ⟨_, hloc₁, _, hval₁⟩ := ex54_root1_bounds ht₁ hroot₁
  obtain ⟨_, hloc₂, _, hval₂⟩ :=
    ex54_root2_bounds ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ hroot₂
  obtain ⟨hx₃_feas, hval₃, _, _, _, _⟩ := ex54_root3_global_bounds ht₃ hroot₃
  have hS_symm : ∀ y : EuclideanSpace ℝ (Fin 3),
      -y ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ ↔ y ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ := fun y ↦ by
    simp [mem_qq2EqFeasibleSet_iff, quadForm_apply, mulVec_neg, dotProduct_neg]
  have hng₁ : IsStrictLocalNonGlobalMinOn (quadForm ex54A₀)
      (qq2EqFeasibleSet ex54A₁ ex54A₂) (ex54XI t₁) := ⟨hloc₁, ex54XII t₃, hx₃_feas, by linarith⟩
  have hng₂ : IsStrictLocalNonGlobalMinOn (quadForm ex54A₀)
      (qq2EqFeasibleSet ex54A₁ ex54A₂) (ex54XII t₂) := ⟨hloc₂, ex54XII t₃, hx₃_feas, by linarith⟩
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := ex54_four_ne ht₁ ht₂
  refine ⟨ex54XI t₁, -ex54XI t₁, ex54XII t₂, -ex54XII t₂, h12, h13, h14, h23, h24, h34, hng₁,
    isStrictLocalNonGlobalMinOn_quadForm_neg ex54A₀ hS_symm hng₁, hng₂,
    isStrictLocalNonGlobalMinOn_quadForm_neg ex54A₀ hS_symm hng₂, fun x hx ↦ ?_⟩
  exact ex54_equality_localNonGlobalMin_classify ht₁ hroot₁ ht₂ hroot₂ ht₃ hroot₃ hx

/-- **Four strict local non-global minimizers of `(QQ2)` under Polyak's assumptions**: under
`HasPencilPosDef ex54A₁ ex54A₂` and `HasSlaterQQ2 ex54A₁ ex54A₂`, the
perturbed instance `(ex54A₀', ex54A₁, ex54A₂)` with `ex54A₀' = ex54A₀ - (1 / 2) • ex54A₂` admits
four pairwise distinct strict local non-global minimizers on `qq2FeasibleSet ex54A₁ ex54A₂`, and
these four are all the local (and strict local) non-global minimizers. -/
theorem ex54_perturbed_qq2_four_strictLocalNonGlobalMin :
    HasPencilPosDef ex54A₁ ex54A₂ ∧ HasSlaterQQ2 ex54A₁ ex54A₂ ∧
      ∃ x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin 3),
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧
        IsStrictLocalNonGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) x₁ ∧
        IsStrictLocalNonGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) x₂ ∧
        IsStrictLocalNonGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) x₃ ∧
        IsStrictLocalNonGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) x₄ ∧
        ∀ x : EuclideanSpace ℝ (Fin 3),
          IsLocalNonGlobalMinOn (quadForm ex54A₀') (qq2FeasibleSet ex54A₁ ex54A₂) x →
            x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄ := by
  obtain ⟨t₁, ht₁, hroot₁⟩ := ex54_root_t1
  obtain ⟨t₂, ht₂, hroot₂⟩ := ex54_root_t2
  obtain ⟨t₃, ht₃, hroot₃⟩ := ex54_root_t3
  obtain ⟨hx₁_eq, _, hloc₁, hval₁⟩ := ex54_root1_bounds ht₁ hroot₁
  obtain ⟨hx₂_eq, _, hloc₂, hval₂⟩ :=
    ex54_root2_bounds ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ hroot₂
  obtain ⟨hx₃_eq, hval₃, _, hmin₃', _, _⟩ := ex54_root3_global_bounds ht₃ hroot₃
  have hx₃_feas : ex54XII t₃ ∈ qq2FeasibleSet ex54A₁ ex54A₂ :=
    ⟨((mem_qq2EqFeasibleSet_iff _ _ _).mp hx₃_eq).1,
      (((mem_qq2EqFeasibleSet_iff _ _ _).mp hx₃_eq).2).le⟩
  have hval' : ∀ x ∈ qq2EqFeasibleSet ex54A₁ ex54A₂,
      quadForm ex54A₀' x = quadForm ex54A₀ x - 1 / 2 := fun x hx ↦ by
    rw [quadForm_ex54A₀'_eq, ((mem_qq2EqFeasibleSet_iff _ _ _).mp hx).2]; ring
  have hval₁' := hval' _ hx₁_eq; have hval₂' := hval' _ hx₂_eq; have hval₃' := hval' _ hx₃_eq
  have hS_symm : ∀ y : EuclideanSpace ℝ (Fin 3),
      -y ∈ qq2FeasibleSet ex54A₁ ex54A₂ ↔ y ∈ qq2FeasibleSet ex54A₁ ex54A₂ := fun y ↦ by
    simp [quadForm_apply, mulVec_neg, dotProduct_neg]
  have hng₁ : IsStrictLocalNonGlobalMinOn (quadForm ex54A₀')
      (qq2FeasibleSet ex54A₁ ex54A₂) (ex54XI t₁) := ⟨hloc₁, ex54XII t₃, hx₃_feas, by linarith⟩
  have hng₂ : IsStrictLocalNonGlobalMinOn (quadForm ex54A₀')
      (qq2FeasibleSet ex54A₁ ex54A₂) (ex54XII t₂) := ⟨hloc₂, ex54XII t₃, hx₃_feas, by linarith⟩
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := ex54_four_ne ht₁ ht₂
  refine ⟨ex54_hasPencilPosDef, ex54_hasSlaterQQ2,
    ex54XI t₁, -ex54XI t₁, ex54XII t₂, -ex54XII t₂, h12, h13, h14, h23, h24, h34, hng₁,
    isStrictLocalNonGlobalMinOn_quadForm_neg ex54A₀' hS_symm hng₁, hng₂,
    isStrictLocalNonGlobalMinOn_quadForm_neg ex54A₀' hS_symm hng₂, fun x hx ↦ ?_⟩
  have hq2 : quadForm ex54A₂ x = 1 :=
    eq_one_of_isLocalNonGlobalMinOn_qq2 ex54A₀'_isSymm ex54A₁_isSymm hx
  have hx_eq : x ∈ qq2EqFeasibleSet ex54A₁ ex54A₂ :=
    (mem_qq2EqFeasibleSet_iff _ _ _).mpr ⟨hx.mem.1, hq2⟩
  have hsub : qq2EqFeasibleSet ex54A₁ ex54A₂ ⊆ qq2FeasibleSet ex54A₁ ex54A₂ :=
    fun _ hy ↦ ⟨hy.1, hy.2.le⟩
  have hloc_eq : IsLocalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x := by
    have hloc' := hx.isLocalMinOn.mono hsub
    filter_upwards [hloc', self_mem_nhdsWithin] with y hy hy_mem
    have hy' := hval' y hy_mem; have hx' := hval' x hx_eq
    change quadForm ex54A₀' x ≤ quadForm ex54A₀' y at hy
    linarith
  have hlt_eq : quadForm ex54A₀ (ex54XII t₃) < quadForm ex54A₀ x := by
    obtain ⟨w, hw, hlt⟩ := hx.2.2
    have hw_ge : quadForm ex54A₀' (ex54XII t₃) ≤ quadForm ex54A₀' w := hmin₃'.2 hw
    have hx' := hval' x hx_eq
    linarith
  have hx_ng : IsLocalNonGlobalMinOn (quadForm ex54A₀) (qq2EqFeasibleSet ex54A₁ ex54A₂) x :=
    ⟨hx_eq, hloc_eq, ex54XII t₃, hx₃_eq, hlt_eq⟩
  exact ex54_equality_localNonGlobalMin_classify ht₁ hroot₁ ht₂ hroot₂ ht₃ hroot₃ hx_ng

end Example5_4

end Papers.arxiv_2107_05816
