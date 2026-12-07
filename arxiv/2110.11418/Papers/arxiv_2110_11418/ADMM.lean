module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, Kapil Ahuja, Marc C.
   Steinbach, Thomas Wick, "SABMIS: Sparse approximation based blind multi-image steganography
   scheme", arXiv:2110.11418, https://arxiv.org/abs/2110.11418. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2110_11418.Optimization

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ADMM Convergence Analysis for the SABMIS LASSO Reconstruction Problem

Formalizes the Alternating Direction Method of Multipliers (ADMM) solver for the LASSO
formulation of Section 2.2 (`Subsec:L1SABMIS_StegoImageConstruction`, L349, and Section 3, L521;
following Boyd et al. 2011) of `arXiv:2110.11418`:

- Symmetric positive definiteness and invertibility of the ridge matrix `Φᵀ Φ + ρ I` for `ρ > 0`.
- Coordinatewise soft thresholding reusing `Real.softThreshold` and
  `Real.proximal_gap_softThreshold` from `PaperLib.Statistics.HighDimensional.SoftThresholding`.
- Scaled-form ADMM iteration `admmStep` / `admmIter`.
- Exact fixed-point ↔ global LASSO minimizer equivalence (`admm_fixedPoint_iff_lassoMinimizer`).
- Boyd's one-step Lyapunov descent inequality (`admm_lyapunov_descent`), telescoping $O(1/K)$
  residual summability (`admm_residual_sum_le`), primal/dual/measurement residual convergence to
  zero, global objective convergence `L(z^k) → L(x*)`, and strong iterate convergence
  `x^k, z^k → x*` when `Φ` has full column rank.

## Main definitions

- `admmSystemMatrix`, `vecSoftThreshold`, `ADMMState`, `admmStep`, `admmIter`, `admmLyapunov`,
  `admmStepEnergy`

## Main results

- `admmSystemMatrix_mulVec_injective`, `isUnit_admmSystemMatrix_det`
- `vecSoftThreshold_subgrad`, `eq_vecSoftThreshold_iff_subgrad`
- `admm_fixedPoint_iff_lassoMinimizer`, `exists_admm_fixedPoint_of_lassoMinimizer`
- `admm_lyapunov_descent`, `admm_residual_sum_le`, `admm_primal_residual_tendsto_zero`,
  `admm_dual_residual_tendsto_zero`, `admm_mulVec_residual_tendsto_zero`,
  `admm_lassoObj_tendsto`, `admm_tendsto_of_injective`
-/

public section

namespace Papers.arxiv_2110_11418

open scoped Matrix
open Filter

section ADMMHelpers

private lemma dotProduct_transpose_mulVec {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    dotProduct (Φᵀ *ᵥ u) v = dotProduct u (Φ *ᵥ v) := by
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

private lemma vecL2NormSq_nonneg' {J : Type*} [Fintype J] (v : J → ℝ) :
    0 ≤ vecL2NormSq v := by
  rw [vecL2NormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma vecL2NormSq_eq_zero_iff' {J : Type*} [Fintype J] {v : J → ℝ} :
    vecL2NormSq v = 0 ↔ v = 0 := by
  rw [vecL2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext j
    exact sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
  · intro h j _
    simp [h]

private lemma vecL2NormSq_eq_dotProduct' {J : Type*} [Fintype J] (v : J → ℝ) :
    vecL2NormSq v = dotProduct v v := by
  rw [vecL2NormSq_def, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_le_mul_sqrt_vecL2NormSq' {J : Type*} [Fintype J] (u v : J → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (vecL2NormSq u) * Real.sqrt (vecL2NormSq v) := by
  have hcs : (dotProduct u v) ^ 2 ≤ vecL2NormSq u * vecL2NormSq v := by
    rw [vecL2NormSq_def, vecL2NormSq_def, dotProduct]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (vecL2NormSq_nonneg' u)]
  exact Real.sqrt_le_sqrt hcs

private lemma two_mul_dotProduct_sub' {J : Type*} [Fintype J] (a b : J → ℝ) :
    2 * dotProduct a (a - b) =
      vecL2NormSq a - vecL2NormSq b + vecL2NormSq (a - b) := by
  simp only [vecL2NormSq_def, dotProduct, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma pi_norm_sq_le_vecL2NormSq' {J : Type*} [Fintype J] (v : J → ℝ) :
    ‖v‖ ^ 2 ≤ vecL2NormSq v := by
  by_cases hJ : Nonempty J
  · have hle : ∀ j : J, (v j) ^ 2 ≤ vecL2NormSq v := by
      intro j
      rw [vecL2NormSq_def]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j)
    have hnorm : ‖v‖ ≤ Real.sqrt (vecL2NormSq v) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hle j)
    calc
      ‖v‖ ^ 2 ≤ (Real.sqrt (vecL2NormSq v)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg v) hnorm 2
      _ = vecL2NormSq v := Real.sq_sqrt (vecL2NormSq_nonneg' v)
  · have : IsEmpty J := not_nonempty_iff.mp hJ
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv, vecL2NormSq_def]

private lemma continuous_sum_finset' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_vecL2NormSq' {J : Type*} [Fintype J] :
    Continuous (vecL2NormSq (J := J)) := by
  classical
  have hfun : (vecL2NormSq (J := J)) = fun v ↦ ∑ j : J, (v j) ^ 2 := by
    funext v; exact vecL2NormSq_def v
  rw [hfun]
  exact continuous_sum_finset' _ _ fun j _ ↦ (continuous_apply j).pow 2

private lemma continuous_mulVec' {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun s : Fin n → ℝ ↦ Φ *ᵥ s) := by
  refine continuous_pi fun i ↦ ?_
  have hrow : (fun s : Fin n → ℝ ↦ (Φ *ᵥ s) i) = fun s ↦ ∑ j : Fin n, Φ i j * s j := by
    funext s; rfl
  rw [hrow]
  exact continuous_sum_finset' _ _ fun j _ ↦ continuous_const.mul (continuous_apply j)

end ADMMHelpers

section ADMM

variable {p₂ p₃ : ℕ}

/-- Symmetric positive-definite linear system matrix `Φᵀ Φ + ρ I` arising in the ADMM `x`-update
for LASSO (Section 2.2, L349; Boyd et al. 2011). -/
@[expose]
def admmSystemMatrix (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (ρ : ℝ) : Matrix (Fin p₂) (Fin p₂) ℝ :=
  Φᵀ * Φ + ρ • (1 : Matrix (Fin p₂) (Fin p₂) ℝ)

/-- Exact quadratic-form identity for `admmSystemMatrix Φ ρ`. -/
theorem dotProduct_admmSystemMatrix_mulVec (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (ρ : ℝ)
    (v : Fin p₂ → ℝ) :
    dotProduct v ((admmSystemMatrix Φ ρ) *ᵥ v) =
      vecL2NormSq (Φ *ᵥ v) + ρ * vecL2NormSq v := by
  simp only [admmSystemMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, vecL2NormSq_eq_dotProduct']

/-- For every `ρ > 0` and every matrix `Φ`, `(Φᵀ Φ + ρ I).mulVec` is injective. -/
theorem admmSystemMatrix_mulVec_injective (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.Injective (admmSystemMatrix Φ ρ).mulVec := by
  intro u v huv
  have hsub : (admmSystemMatrix Φ ρ) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hquad := dotProduct_admmSystemMatrix_mulVec Φ ρ (u - v)
  rw [hsub, dotProduct_zero] at hquad
  have h0 : vecL2NormSq (u - v) = 0 := by
    have h1 := vecL2NormSq_nonneg' (Φ *ᵥ (u - v))
    have h2 := vecL2NormSq_nonneg' (u - v)
    nlinarith
  exact sub_eq_zero.mp (vecL2NormSq_eq_zero_iff'.mp h0)

/-- For every `ρ > 0` and every matrix `Φ`, `Φᵀ Φ + ρ I` is nonsingular (`IsUnit det`). -/
theorem isUnit_admmSystemMatrix_det (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (admmSystemMatrix Φ ρ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv := admmSystemMatrix_mulVec_injective Φ hρ (hv_zero.trans (Matrix.mulVec_zero _).symm)
  exact hv_ne hv

/-- Coordinatewise soft thresholding on `Fin p₂ → ℝ`, reusing `Real.softThreshold` from
`PaperLib.Statistics.HighDimensional.SoftThresholding`. -/
@[expose]
def vecSoftThreshold (κ : ℝ) (v : Fin p₂ → ℝ) : Fin p₂ → ℝ :=
  fun j ↦ Real.softThreshold κ (v j)

/-- Exact subgradient variational inequality for coordinatewise soft thresholding, derived from
`Real.proximal_gap_softThreshold` (`PaperLib.Statistics.HighDimensional.SoftThresholding`). -/
theorem vecSoftThreshold_subgrad {κ : ℝ} (hκ : 0 ≤ κ) (v w : Fin p₂ → ℝ) :
    κ * vecL1Norm (vecSoftThreshold κ v) - κ * vecL1Norm w ≤
      dotProduct (v - vecSoftThreshold κ v) (vecSoftThreshold κ v - w) := by
  simp only [vecL1Norm_def, dotProduct, Pi.sub_apply, vecSoftThreshold, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hgap := Real.proximal_gap_softThreshold hκ (v j) (w j)
  linarith

/-- Equivalence between `z = vecSoftThreshold κ v` and the coordinatewise subgradient variational
inequality. -/
theorem eq_vecSoftThreshold_iff_subgrad {κ : ℝ} (hκ : 0 ≤ κ) (v z : Fin p₂ → ℝ) :
    z = vecSoftThreshold κ v ↔
      ∀ w : Fin p₂ → ℝ, κ * vecL1Norm z - κ * vecL1Norm w ≤
        dotProduct (v - z) (z - w) := by
  constructor
  · rintro rfl w
    exact vecSoftThreshold_subgrad hκ v w
  · intro h
    have h1 := h (vecSoftThreshold κ v)
    have h2 := vecSoftThreshold_subgrad hκ v z
    have hid :
        dotProduct (v - z) (z - vecSoftThreshold κ v) +
            dotProduct (v - vecSoftThreshold κ v) (vecSoftThreshold κ v - z) =
          -vecL2NormSq (z - vecSoftThreshold κ v) := by
      simp only [dotProduct, vecL2NormSq_def, Pi.sub_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hzero : vecL2NormSq (z - vecSoftThreshold κ v) = 0 :=
      le_antisymm (by linarith) (vecL2NormSq_nonneg' _)
    exact sub_eq_zero.mp (vecL2NormSq_eq_zero_iff'.mp hzero)

/-- State `(x, z, u)` of Boyd's scaled-form ADMM iteration for LASSO (Section 2.2, L349). -/
@[ext]
structure ADMMState (p₂ : ℕ) where
  /-- Primal iterate `x` from the ridge linear solve. -/
  x : Fin p₂ → ℝ
  /-- Split iterate `z` from the $\ell_1$ soft-thresholding step. -/
  z : Fin p₂ → ℝ
  /-- Scaled dual iterate `u`. -/
  u : Fin p₂ → ℝ

/-- One iteration of scaled-form ADMM for LASSO (`min_x (1/2)‖Φ x - y‖₂² + λ‖x‖₁`) with penalty
parameter `ρ > 0` (Section 2.2, L349; Boyd et al. 2011). -/
@[expose]
noncomputable def admmStep (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ) (lam ρ : ℝ)
    (st : ADMMState p₂) : ADMMState p₂ :=
  let xNext := (admmSystemMatrix Φ ρ)⁻¹ *ᵥ (Φᵀ *ᵥ y + ρ • (st.z - st.u))
  let zNext := vecSoftThreshold (lam / ρ) (xNext + st.u)
  let uNext := st.u + xNext - zNext
  ⟨xNext, zNext, uNext⟩

/-- The `k`-th iterate of ADMM starting from initial state `st₀`. -/
@[expose]
noncomputable def admmIter (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ) (lam ρ : ℝ)
    (st₀ : ADMMState p₂) (k : ℕ) : ADMMState p₂ :=
  (admmStep Φ y lam ρ)^[k] st₀

/-- Stepping `admmIter` advances by one `admmStep`. -/
@[simp]
theorem admmIter_succ (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ) (lam ρ : ℝ)
    (st₀ : ADMMState p₂) (k : ℕ) :
    admmIter Φ y lam ρ st₀ (k + 1) = admmStep Φ y lam ρ (admmIter Φ y lam ρ st₀ k) :=
  Function.iterate_succ_apply' _ k st₀

/-- Exact optimality equation for the ADMM `x`-update. -/
theorem admmStep_x_optimality (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ) (lam : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (st : ADMMState p₂) :
    let st' := admmStep Φ y lam ρ st
    Φᵀ *ᵥ (Φ *ᵥ st'.x - y) + ρ • (st'.u + (st'.z - st.z)) = 0 := by
  dsimp only
  set st' := admmStep Φ y lam ρ st
  have hmul : (admmSystemMatrix Φ ρ) *ᵥ st'.x = Φᵀ *ᵥ y + ρ • (st.z - st.u) := by
    dsimp only [st', admmStep]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_admmSystemMatrix_det Φ hρ),
      Matrix.one_mulVec]
  have hu' : st'.u = st.u + st'.x - st'.z := rfl
  funext j
  have hj := congrFun hmul j
  simp only [admmSystemMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hj
  rw [hu']
  simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
    smul_eq_mul]
  linarith

/-- Exact subgradient optimality inequality for the ADMM `z`-update. -/
theorem admmStep_z_subgrad (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) (st : ADMMState p₂) (w : Fin p₂ → ℝ) :
    let st' := admmStep Φ y lam ρ st
    lam * vecL1Norm st'.z - lam * vecL1Norm w ≤
      ρ * dotProduct st'.u (st'.z - w) := by
  dsimp only
  set st' := admmStep Φ y lam ρ st
  have hz : st'.z = vecSoftThreshold (lam / ρ) (st'.x + st.u) := rfl
  have hdu : st'.x + st.u - st'.z = st'.u := by
    have hu : st'.u = st.u + st'.x - st'.z := rfl
    rw [hu]; funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hsub := vecSoftThreshold_subgrad (div_nonneg hlam hρ.le) (st'.x + st.u) w
  rw [← hz, hdu] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub hρ.le
  have hleft :
      ρ * (lam / ρ * vecL1Norm st'.z - lam / ρ * vecL1Norm w) =
        lam * vecL1Norm st'.z - lam * vecL1Norm w := by
    field_simp [hρ.ne']
  linarith

/-- **ADMM Fixed-Point ↔ Global LASSO Minimizer Equivalence**: for `ρ > 0` and `λ ≥ 0`, a state
`(x*, z*, u*)` is a fixed point of `admmStep` if and only if `x* = z*`, `x*` is a global LASSO
minimizer, and `Φᵀ (Φ x* - y) + ρ u* = 0`. -/
theorem admm_fixedPoint_iff_lassoMinimizer (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) (st : ADMMState p₂) :
    admmStep Φ y lam ρ st = st ↔
      st.x = st.z ∧ IsUnnormalizedLassoMinimizer Φ y lam st.x ∧
        Φᵀ *ᵥ (Φ *ᵥ st.x - y) + ρ • st.u = 0 := by
  constructor
  · intro hfix
    have hx_eq : (admmStep Φ y lam ρ st).x = st.x := congrArg ADMMState.x hfix
    have hz_eq : (admmStep Φ y lam ρ st).z = st.z := congrArg ADMMState.z hfix
    have hu_eq : (admmStep Φ y lam ρ st).u = st.u := congrArg ADMMState.u hfix
    have hxz : st.x = st.z := by
      have hu' : st.u + st.x - st.z = st.u := by
        calc
          st.u + st.x - st.z = st.u + (admmStep Φ y lam ρ st).x - (admmStep Φ y lam ρ st).z := by
            rw [hx_eq, hz_eq]
          _ = (admmStep Φ y lam ρ st).u := rfl
          _ = st.u := hu_eq
      funext j
      have hj := congrFun hu' j
      simp only [Pi.add_apply, Pi.sub_apply] at hj
      linarith
    have hkkt : Φᵀ *ᵥ (Φ *ᵥ st.x - y) + ρ • st.u = 0 := by
      have hopt := admmStep_x_optimality Φ y lam hρ st
      dsimp only at hopt
      rw [hx_eq, hz_eq, hu_eq, sub_self, add_zero] at hopt
      exact hopt
    refine ⟨hxz, ?_, hkkt⟩
    rw [isUnnormalizedLassoMinimizer_iff]
    intro w
    have hsub := admmStep_z_subgrad Φ y hlam hρ st w
    dsimp only at hsub
    rw [hz_eq, hu_eq, ← hxz] at hsub
    have hquad :
        (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ w - y) -
            (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ st.x - y) =
          dotProduct (Φᵀ *ᵥ (Φ *ᵥ st.x - y)) (w - st.x) +
            (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ (w - st.x)) := by
      rw [dotProduct_transpose_mulVec]
      simp only [vecL2NormSq_def, Matrix.mulVec_sub, dotProduct, Pi.sub_apply,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hlin : dotProduct (Φᵀ *ᵥ (Φ *ᵥ st.x - y)) (w - st.x) =
        ρ * dotProduct st.u (st.x - w) := by
      have hneg : Φᵀ *ᵥ (Φ *ᵥ st.x - y) = -(ρ • st.u) := eq_neg_of_add_eq_zero_left hkkt
      rw [hneg]
      simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hnn := vecL2NormSq_nonneg' (Φ *ᵥ (w - st.x))
    rw [unnormalizedLassoObj_eq, unnormalizedLassoObj_eq]
    linarith
  · rintro ⟨hxz, hmin, hkkt⟩
    rw [isUnnormalizedLassoMinimizer_iff] at hmin
    have hx_eq : (admmStep Φ y lam ρ st).x = st.x := by
      apply admmSystemMatrix_mulVec_injective Φ hρ
      have hmul : (admmSystemMatrix Φ ρ) *ᵥ (admmStep Φ y lam ρ st).x =
          Φᵀ *ᵥ y + ρ • (st.z - st.u) := by
        simp only [admmStep]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_admmSystemMatrix_det Φ hρ),
          Matrix.one_mulVec]
      rw [hmul]
      funext j
      have hj := congrFun hkkt j
      simp only [admmSystemMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        Pi.zero_apply, smul_eq_mul, ← hxz] at hj ⊢
      linarith
    have hsubgrad : ∀ w : Fin p₂ → ℝ,
        (lam / ρ) * vecL1Norm st.z - (lam / ρ) * vecL1Norm w ≤
          dotProduct (st.x + st.u - st.z) (st.z - w) := by
      intro w
      have hdir : ∀ t : ℝ, 0 < t → t ≤ 1 →
          0 ≤ dotProduct (Φᵀ *ᵥ (Φ *ᵥ st.x - y)) (w - st.x) +
            (t / 2) * vecL2NormSq (Φ *ᵥ (w - st.x)) +
            lam * vecL1Norm w - lam * vecL1Norm st.x := by
        intro t ht0 ht1
        let xt : Fin p₂ → ℝ := (1 - t) • st.x + t • w
        have hopt := hmin xt
        have hxt_sub : Φ *ᵥ xt - y = (Φ *ᵥ st.x - y) + t • (Φ *ᵥ (w - st.x)) := by
          funext i
          simp only [xt, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hquad_t :
            (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ xt - y) -
                (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ st.x - y) =
              t * dotProduct (Φᵀ *ᵥ (Φ *ᵥ st.x - y)) (w - st.x) +
                (t ^ 2 / 2) * vecL2NormSq (Φ *ᵥ (w - st.x)) := by
          rw [hxt_sub, dotProduct_transpose_mulVec]
          simp only [vecL2NormSq_def, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hl1_t :
            vecL1Norm xt ≤
              (1 - t) * vecL1Norm st.x + t * vecL1Norm w := by
          calc
            vecL1Norm xt
                ≤ vecL1Norm ((1 - t) • st.x) + vecL1Norm (t • w) :=
                  vecL1Norm_add_le _ _
            _ = |1 - t| * vecL1Norm st.x + |t| * vecL1Norm w := by
                  rw [vecL1Norm_smul, vecL1Norm_smul]
            _ = (1 - t) * vecL1Norm st.x + t * vecL1Norm w := by
                  rw [abs_of_nonneg (by linarith), abs_of_pos ht0]
        have hlam_t := mul_le_mul_of_nonneg_left hl1_t hlam
        rw [unnormalizedLassoObj_eq, unnormalizedLassoObj_eq] at hopt
        have hmul_t :
            0 ≤ t * (dotProduct (Φᵀ *ᵥ (Φ *ᵥ st.x - y)) (w - st.x) +
              (t / 2) * vecL2NormSq (Φ *ᵥ (w - st.x)) +
              lam * vecL1Norm w - lam * vecL1Norm st.x) := by
          nlinarith
        exact nonneg_of_mul_nonneg_right hmul_t ht0
      set A := dotProduct (Φᵀ *ᵥ (Φ *ᵥ st.x - y)) (w - st.x) +
        lam * vecL1Norm w - lam * vecL1Norm st.x
      set B := vecL2NormSq (Φ *ᵥ (w - st.x))
      have hA_nonneg : 0 ≤ A := by
        by_contra hlt
        push Not at hlt
        have hB : 0 ≤ B := vecL2NormSq_nonneg' _
        let t : ℝ := min 1 (-A / (B + 1))
        have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by linarith))
        have ht1 : t ≤ 1 := min_le_left _ _
        have htB : t * B ≤ -A := by
          have htle : t ≤ -A / (B + 1) := min_le_right _ _
          have h1 : t * (B + 1) ≤ -A := by
            have := mul_le_mul_of_nonneg_right htle (by linarith : (0 : ℝ) ≤ B + 1)
            rwa [div_mul_cancel₀ _ (by linarith : B + 1 ≠ 0)] at this
          nlinarith
        have hstep := hdir t ht0 ht1
        dsimp only [A, B] at hlt hB htB
        nlinarith
      have hlin : dotProduct (Φᵀ *ᵥ (Φ *ᵥ st.x - y)) (w - st.x) =
          ρ * dotProduct st.u (st.x - w) := by
        have hneg : Φᵀ *ᵥ (Φ *ᵥ st.x - y) = -(ρ • st.u) := eq_neg_of_add_eq_zero_left hkkt
        rw [hneg]
        simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hdu : st.x + st.u - st.z = st.u := by
        rw [hxz]; funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [hdu, ← hxz]
      have hmain : lam * vecL1Norm st.x - lam * vecL1Norm w ≤
          ρ * dotProduct st.u (st.x - w) := by
        dsimp only [A] at hA_nonneg; linarith
      have hdiv := div_le_div_of_nonneg_right hmain hρ.le
      have hrhs : ρ * dotProduct st.u (st.x - w) / ρ = dotProduct st.u (st.x - w) := by
        field_simp [hρ.ne']
      have hlhs :
          (lam * vecL1Norm st.x - lam * vecL1Norm w) / ρ =
            lam / ρ * vecL1Norm st.x - lam / ρ * vecL1Norm w := by
        ring
      linarith
    have hz_eq : (admmStep Φ y lam ρ st).z = st.z := by
      have hz_def : (admmStep Φ y lam ρ st).z = vecSoftThreshold (lam / ρ) (st.x + st.u) := by
        simp only [admmStep] at hx_eq ⊢
        rw [hx_eq]
      rw [hz_def]
      exact ((eq_vecSoftThreshold_iff_subgrad (div_nonneg hlam hρ.le) (st.x + st.u) st.z).mpr
        hsubgrad).symm
    have hu_eq : (admmStep Φ y lam ρ st).u = st.u := by
      have hu_def : (admmStep Φ y lam ρ st).u = st.u + st.x - st.z := by
        change st.u + (admmStep Φ y lam ρ st).x - (admmStep Φ y lam ρ st).z = _
        rw [hx_eq, hz_eq]
      rw [hu_def, hxz]
      funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
    exact ADMMState.ext hx_eq hz_eq hu_eq

/-- Every global LASSO minimizer lifts canonically to an ADMM fixed point. -/
theorem exists_admm_fixedPoint_of_lassoMinimizer (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ) {xStar : Fin p₂ → ℝ}
    (hx : IsUnnormalizedLassoMinimizer Φ y lam xStar) :
    ∃ stStar : ADMMState p₂, stStar.x = xStar ∧ stStar.z = xStar ∧
      admmStep Φ y lam ρ stStar = stStar := by
  let uStar : Fin p₂ → ℝ := -(1 / ρ) • (Φᵀ *ᵥ (Φ *ᵥ xStar - y))
  refine ⟨⟨xStar, xStar, uStar⟩, rfl, rfl, ?_⟩
  rw [admm_fixedPoint_iff_lassoMinimizer Φ y hlam hρ]
  refine ⟨rfl, hx, ?_⟩
  funext j
  simp only [uStar, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  field_simp [hρ.ne']
  ring

/-- Boyd et al. (2011) Lyapunov energy for ADMM convergence:
`V(st) = ρ ‖u - u*‖₂² + ρ ‖z - z*‖₂²`. -/
@[expose]
noncomputable def admmLyapunov (ρ : ℝ) (stStar st : ADMMState p₂) : ℝ :=
  ρ * vecL2NormSq (st.u - stStar.u) + ρ * vecL2NormSq (st.z - stStar.z)

/-- Nonnegativity of the Boyd Lyapunov energy for `ρ ≥ 0`. -/
theorem admmLyapunov_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (stStar st : ADMMState p₂) :
    0 ≤ admmLyapunov ρ stStar st :=
  add_nonneg (mul_nonneg hρ (vecL2NormSq_nonneg' _)) (mul_nonneg hρ (vecL2NormSq_nonneg' _))

/-- **Boyd One-Step Lyapunov Descent Inequality**: for every `k ≥ 1` (i.e., once `st` is the
output of an `admmStep`), one ADMM step decreases `V` by at least
`ρ ‖x' - z'‖₂² + ρ ‖z' - z‖₂² + 2 ‖Φ (x' - x*)‖₂²`. -/
theorem admm_lyapunov_descent (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {stStar prev : ADMMState p₂} (hfix : admmStep Φ y lam ρ stStar = stStar) :
    let st := admmStep Φ y lam ρ prev
    let st' := admmStep Φ y lam ρ st
    admmLyapunov ρ stStar st' +
        ρ * vecL2NormSq (st'.x - st'.z) +
        ρ * vecL2NormSq (st'.z - st.z) +
        2 * vecL2NormSq (Φ *ᵥ (st'.x - stStar.x)) ≤
      admmLyapunov ρ stStar st := by
  dsimp only
  set st := admmStep Φ y lam ρ prev
  set st' := admmStep Φ y lam ρ st
  have ⟨hxz_star, _, hkkt_star⟩ :=
    (admm_fixedPoint_iff_lassoMinimizer Φ y hlam hρ stStar).mp hfix
  have hx'_opt := admmStep_x_optimality Φ y lam hρ st
  dsimp only at hx'_opt
  have hdiff_opt :
      Φᵀ *ᵥ (Φ *ᵥ (st'.x - stStar.x)) +
        ρ • (st'.u - stStar.u) + ρ • (st'.z - st.z) = 0 := by
    funext j
    have h1 := congrFun hx'_opt j
    have h2 := congrFun hkkt_star j
    simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at h1 h2 ⊢
    linarith
  have hdot0 :
      vecL2NormSq (Φ *ᵥ (st'.x - stStar.x)) +
        ρ * dotProduct (st'.u - stStar.u) (st'.x - stStar.x) +
        ρ * dotProduct (st'.z - st.z) (st'.x - stStar.x) = 0 := by
    have h0 := congrArg (fun v ↦ dotProduct v (st'.x - stStar.x)) hdiff_opt
    simp only [zero_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h0
    rw [dotProduct_transpose_mulVec, ← vecL2NormSq_eq_dotProduct'] at h0
    exact h0
  have hr_eq : st'.u - st.u = st'.x - st'.z := by
    funext j
    simp only [st', admmStep, Pi.add_apply, Pi.sub_apply]
    ring
  have hdecomp : st'.x - stStar.x = (st'.u - st.u) + (st'.z - stStar.z) := by
    rw [hr_eq, hxz_star]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hmono_star : 0 ≤ ρ * dotProduct (st'.u - stStar.u) (st'.z - stStar.z) := by
    have h1 := admmStep_z_subgrad Φ y hlam hρ st stStar.z
    have h2 := admmStep_z_subgrad Φ y hlam hρ stStar st'.z
    dsimp only at h1 h2
    have hstStar_z : (admmStep Φ y lam ρ stStar).z = stStar.z := congrArg ADMMState.z hfix
    have hstStar_u : (admmStep Φ y lam ρ stStar).u = stStar.u := congrArg ADMMState.u hfix
    rw [hstStar_z, hstStar_u] at h2
    have hsum :
        ρ * dotProduct st'.u (st'.z - stStar.z) + ρ * dotProduct stStar.u (stStar.z - st'.z) =
          ρ * dotProduct (st'.u - stStar.u) (st'.z - stStar.z) := by
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hmono_step : 0 ≤ ρ * dotProduct (st'.z - st.z) (st'.u - st.u) := by
    have h1 := admmStep_z_subgrad Φ y hlam hρ st st.z
    have h2 := admmStep_z_subgrad Φ y hlam hρ prev st'.z
    dsimp only at h1 h2
    have hsum :
        ρ * dotProduct st'.u (st'.z - st.z) + ρ * dotProduct st.u (st.z - st'.z) =
          ρ * dotProduct (st'.z - st.z) (st'.u - st.u) := by
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hd1 : dotProduct (st'.u - stStar.u) (st'.x - stStar.x) =
      dotProduct (st'.u - stStar.u) (st'.u - st.u) +
        dotProduct (st'.u - stStar.u) (st'.z - stStar.z) := by
    rw [hdecomp, dotProduct_add]
  have hd2 : dotProduct (st'.z - st.z) (st'.x - stStar.x) =
      dotProduct (st'.z - st.z) (st'.u - st.u) +
        dotProduct (st'.z - st.z) (st'.z - stStar.z) := by
    rw [hdecomp, dotProduct_add]
  have hdot_split :
      vecL2NormSq (Φ *ᵥ (st'.x - stStar.x)) +
        ρ * dotProduct (st'.u - stStar.u) (st'.u - st.u) +
        ρ * dotProduct (st'.u - stStar.u) (st'.z - stStar.z) +
        ρ * dotProduct (st'.z - st.z) (st'.u - st.u) +
        ρ * dotProduct (st'.z - st.z) (st'.z - stStar.z) = 0 := by
    rw [hd1, hd2] at hdot0
    linarith
  have hu_sub : (st'.u - stStar.u) - (st.u - stStar.u) = st'.u - st.u := by
    funext j; simp only [Pi.sub_apply]; ring
  have hz_sub : (st'.z - stStar.z) - (st.z - stStar.z) = st'.z - st.z := by
    funext j; simp only [Pi.sub_apply]; ring
  have hcomm : dotProduct (st'.z - stStar.z) (st'.z - st.z) =
      dotProduct (st'.z - st.z) (st'.z - stStar.z) := dotProduct_comm _ _
  have hmain_le :
      2 * vecL2NormSq (Φ *ᵥ (st'.x - stStar.x)) +
        2 * ρ * dotProduct (st'.u - stStar.u) ((st'.u - stStar.u) - (st.u - stStar.u)) +
        2 * ρ * dotProduct (st'.z - stStar.z) ((st'.z - stStar.z) - (st.z - stStar.z)) ≤ 0 := by
    rw [hu_sub, hz_sub, hcomm]
    linarith
  have hpol_u := two_mul_dotProduct_sub' (st'.u - stStar.u) (st.u - stStar.u)
  have hpol_z := two_mul_dotProduct_sub' (st'.z - stStar.z) (st.z - stStar.z)
  have hu_diff : (st'.u - stStar.u) - (st.u - stStar.u) = st'.x - st'.z := by
    rw [hu_sub, hr_eq]
  have hpol_u_ρ :
      2 * ρ * dotProduct (st'.u - stStar.u) ((st'.u - stStar.u) - (st.u - stStar.u)) =
        ρ * (vecL2NormSq (st'.u - stStar.u) - vecL2NormSq (st.u - stStar.u) +
          vecL2NormSq (st'.x - st'.z)) := by
    have hmul := congrArg (ρ * ·) hpol_u
    rw [hu_diff] at hmul ⊢
    linarith
  have hpol_z_ρ :
      2 * ρ * dotProduct (st'.z - stStar.z) ((st'.z - stStar.z) - (st.z - stStar.z)) =
        ρ * (vecL2NormSq (st'.z - stStar.z) - vecL2NormSq (st.z - stStar.z) +
          vecL2NormSq (st'.z - st.z)) := by
    have hmul := congrArg (ρ * ·) hpol_z
    rw [hz_sub] at hmul ⊢
    linarith
  simp only [admmLyapunov]
  linarith

/-- One-step residual energy dropped at ADMM iteration `k + 2`. -/
@[expose]
noncomputable def admmStepEnergy (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam ρ : ℝ) (stStar st₀ : ADMMState p₂) (k : ℕ) : ℝ :=
  let st := admmIter Φ y lam ρ st₀ (k + 1)
  let st' := admmIter Φ y lam ρ st₀ (k + 2)
  ρ * vecL2NormSq (st'.x - st'.z) +
    ρ * vecL2NormSq (st'.z - st.z) +
    2 * vecL2NormSq (Φ *ᵥ (st'.x - stStar.x))

/-- Nonnegativity of `admmStepEnergy`. -/
theorem admmStepEnergy_nonneg (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    (lam : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (stStar st₀ : ADMMState p₂) (k : ℕ) :
    0 ≤ admmStepEnergy Φ y lam ρ stStar st₀ k := by
  simp only [admmStepEnergy]
  exact add_nonneg
    (add_nonneg (mul_nonneg hρ (vecL2NormSq_nonneg' _)) (mul_nonneg hρ (vecL2NormSq_nonneg' _)))
    (mul_nonneg (by positivity) (vecL2NormSq_nonneg' _))

/-- **Telescoping $O(1/K)$ Residual Summability Bound**: the sum of primal, dual, and measurement
residual energies over the first `K` steps (from `k = 1`) is bounded by the Lyapunov energy at
iteration `1`. -/
theorem admm_residual_sum_le (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {stStar : ADMMState p₂} (hfix : admmStep Φ y lam ρ stStar = stStar)
    (st₀ : ADMMState p₂) (K : ℕ) :
    ∑ k ∈ Finset.range K, admmStepEnergy Φ y lam ρ stStar st₀ k ≤
      admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ 1) := by
  have hstep : ∀ k : ℕ,
      admmStepEnergy Φ y lam ρ stStar st₀ k ≤
        admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (k + 1)) -
          admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (k + 2)) := by
    intro k
    have hdesc := admm_lyapunov_descent Φ y hlam hρ hfix (prev := admmIter Φ y lam ρ st₀ k)
    dsimp only at hdesc
    simp only [admmStepEnergy, admmIter_succ]
    linarith
  have hsum :
      ∑ k ∈ Finset.range K, admmStepEnergy Φ y lam ρ stStar st₀ k ≤
        ∑ k ∈ Finset.range K,
          (admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (k + 1)) -
            admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (k + 2))) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  have htele :
      ∑ k ∈ Finset.range K,
          (admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (k + 1)) -
            admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (k + 2))) =
        admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ 1) -
          admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (K + 1)) := by
    have h := Finset.sum_range_sub'
      (fun k ↦ admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (k + 1))) K
    simpa [Nat.add_assoc] using h
  have hnn := admmLyapunov_nonneg hρ.le stStar (admmIter Φ y lam ρ st₀ (K + 1))
  linarith

/-- Monotonicity of the Boyd Lyapunov energy along ADMM iterates for `k ≥ 1`. -/
theorem admmLyapunov_le_one (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {stStar : ADMMState p₂} (hfix : admmStep Φ y lam ρ stStar = stStar)
    (st₀ : ADMMState p₂) (k : ℕ) :
    admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ (k + 1)) ≤
      admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ 1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hdesc := admm_lyapunov_descent Φ y hlam hρ hfix (prev := admmIter Φ y lam ρ st₀ k)
    dsimp only at hdesc
    simp only [admmIter_succ] at hdesc ih ⊢
    have h1 := mul_nonneg hρ.le (vecL2NormSq_nonneg'
      ((admmStep Φ y lam ρ (admmStep Φ y lam ρ (admmIter Φ y lam ρ st₀ k))).x -
        (admmStep Φ y lam ρ (admmStep Φ y lam ρ (admmIter Φ y lam ρ st₀ k))).z))
    have h2 := mul_nonneg hρ.le (vecL2NormSq_nonneg'
      ((admmStep Φ y lam ρ (admmStep Φ y lam ρ (admmIter Φ y lam ρ st₀ k))).z -
        (admmStep Φ y lam ρ (admmIter Φ y lam ρ st₀ k)).z))
    have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2) (vecL2NormSq_nonneg'
      (Φ *ᵥ ((admmStep Φ y lam ρ (admmStep Φ y lam ρ (admmIter Φ y lam ρ st₀ k))).x - stStar.x)))
    linarith

/-- The total ADMM step energy converges to `0` as `k → ∞`. -/
theorem admmStepEnergy_tendsto_zero (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {stStar : ADMMState p₂} (hfix : admmStep Φ y lam ρ stStar = stStar)
    (st₀ : ADMMState p₂) :
    Tendsto (admmStepEnergy Φ y lam ρ stStar st₀) atTop (nhds 0) := by
  have hsumm : Summable (admmStepEnergy Φ y lam ρ stStar st₀) :=
    summable_of_sum_range_le
      (fun k ↦ admmStepEnergy_nonneg Φ y lam hρ.le stStar st₀ k)
      (fun K ↦ admm_residual_sum_le Φ y hlam hρ hfix st₀ K)
  exact hsumm.tendsto_atTop_zero

/-- **Primal Residual Convergence**: `‖x^k - z^k‖₂² → 0` as `k → ∞`. -/
theorem admm_primal_residual_tendsto_zero (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {stStar : ADMMState p₂} (hfix : admmStep Φ y lam ρ stStar = stStar)
    (st₀ : ADMMState p₂) :
    Tendsto
      (fun k ↦ vecL2NormSq ((admmIter Φ y lam ρ st₀ k).x - (admmIter Φ y lam ρ st₀ k).z))
      atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  refine squeeze_zero (g := fun k ↦ admmStepEnergy Φ y lam ρ stStar st₀ k / ρ)
    (fun k ↦ vecL2NormSq_nonneg' _) (fun k ↦ ?_) ?_
  · have hle :
        ρ * vecL2NormSq
            ((admmIter Φ y lam ρ st₀ (k + 2)).x - (admmIter Φ y lam ρ st₀ (k + 2)).z) ≤
          admmStepEnergy Φ y lam ρ stStar st₀ k := by
      simp only [admmStepEnergy]
      have h1 := mul_nonneg hρ.le (vecL2NormSq_nonneg'
        ((admmIter Φ y lam ρ st₀ (k + 2)).z - (admmIter Φ y lam ρ st₀ (k + 1)).z))
      have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2) (vecL2NormSq_nonneg'
        (Φ *ᵥ ((admmIter Φ y lam ρ st₀ (k + 2)).x - stStar.x)))
      linarith
    exact (le_div_iff₀ hρ).mpr (by linarith)
  · simpa using (admmStepEnergy_tendsto_zero Φ y hlam hρ hfix st₀).div_const ρ

/-- **Dual Residual Convergence**: `‖z^{k+1} - z^k‖₂² → 0` as `k → ∞`. -/
theorem admm_dual_residual_tendsto_zero (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {stStar : ADMMState p₂} (hfix : admmStep Φ y lam ρ stStar = stStar)
    (st₀ : ADMMState p₂) :
    Tendsto
      (fun k ↦ vecL2NormSq
        ((admmIter Φ y lam ρ st₀ (k + 1)).z - (admmIter Φ y lam ρ st₀ k).z))
      atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine squeeze_zero (g := fun k ↦ admmStepEnergy Φ y lam ρ stStar st₀ k / ρ)
    (fun k ↦ vecL2NormSq_nonneg' _) (fun k ↦ ?_) ?_
  · have hle :
        ρ * vecL2NormSq
            ((admmIter Φ y lam ρ st₀ (k + 2)).z - (admmIter Φ y lam ρ st₀ (k + 1)).z) ≤
          admmStepEnergy Φ y lam ρ stStar st₀ k := by
      simp only [admmStepEnergy]
      have h1 := mul_nonneg hρ.le (vecL2NormSq_nonneg'
        ((admmIter Φ y lam ρ st₀ (k + 2)).x - (admmIter Φ y lam ρ st₀ (k + 2)).z))
      have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2) (vecL2NormSq_nonneg'
        (Φ *ᵥ ((admmIter Φ y lam ρ st₀ (k + 2)).x - stStar.x)))
      linarith
    exact (le_div_iff₀ hρ).mpr (by linarith)
  · simpa using (admmStepEnergy_tendsto_zero Φ y hlam hρ hfix st₀).div_const ρ

/-- **Measurement Prediction Convergence**: `‖Φ x^k - Φ x*‖₂² → 0` as `k → ∞`. -/
theorem admm_mulVec_residual_tendsto_zero (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {stStar : ADMMState p₂} (hfix : admmStep Φ y lam ρ stStar = stStar)
    (st₀ : ADMMState p₂) :
    Tendsto
      (fun k ↦ vecL2NormSq (Φ *ᵥ ((admmIter Φ y lam ρ st₀ k).x - stStar.x)))
      atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  refine squeeze_zero (g := fun k ↦ admmStepEnergy Φ y lam ρ stStar st₀ k / 2)
    (fun k ↦ vecL2NormSq_nonneg' _) (fun k ↦ ?_) ?_
  · have hle :
        2 * vecL2NormSq (Φ *ᵥ ((admmIter Φ y lam ρ st₀ (k + 2)).x - stStar.x)) ≤
          admmStepEnergy Φ y lam ρ stStar st₀ k := by
      simp only [admmStepEnergy]
      have h1 := mul_nonneg hρ.le (vecL2NormSq_nonneg'
        ((admmIter Φ y lam ρ st₀ (k + 2)).x - (admmIter Φ y lam ρ st₀ (k + 2)).z))
      have h2 := mul_nonneg hρ.le (vecL2NormSq_nonneg'
        ((admmIter Φ y lam ρ st₀ (k + 2)).z - (admmIter Φ y lam ρ st₀ (k + 1)).z))
      linarith
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2)).mpr (by linarith)
  · simpa using (admmStepEnergy_tendsto_zero Φ y hlam hρ hfix st₀).div_const 2

private lemma sqrt_vecL2NormSq_add_le {J : Type*} [Fintype J] (a b : J → ℝ) :
    Real.sqrt (vecL2NormSq (a + b)) ≤
      Real.sqrt (vecL2NormSq a) + Real.sqrt (vecL2NormSq b) := by
  have hcs := dotProduct_le_mul_sqrt_vecL2NormSq' a b
  have hexp : vecL2NormSq (a + b) =
      vecL2NormSq a + 2 * dotProduct a b + vecL2NormSq b := by
    simp only [vecL2NormSq_def, dotProduct, Pi.add_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hle : vecL2NormSq (a + b) ≤
      (Real.sqrt (vecL2NormSq a) + Real.sqrt (vecL2NormSq b)) ^ 2 := by
    have ha := Real.sq_sqrt (vecL2NormSq_nonneg' a)
    have hb := Real.sq_sqrt (vecL2NormSq_nonneg' b)
    have hdot_le := (le_abs_self _).trans hcs
    nlinarith
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- **ADMM Global Objective Convergence (Boyd et al. 2011, §A.1)**: the LASSO objective along the
ADMM iterates `z^k` converges to the global minimum `L(x*)`. -/
theorem admm_lassoObj_tendsto (Φ : Matrix (Fin p₃) (Fin p₂) ℝ) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 < ρ)
    {stStar : ADMMState p₂} (hfix : admmStep Φ y lam ρ stStar = stStar)
    (st₀ : ADMMState p₂) :
    Tendsto (fun k ↦ unnormalizedLassoObj Φ y lam (admmIter Φ y lam ρ st₀ k).z)
      atTop (nhds (unnormalizedLassoObj Φ y lam stStar.x)) := by
  have ⟨hxz_star, hmin_star, _⟩ :=
    (admm_fixedPoint_iff_lassoMinimizer Φ y hlam hρ stStar).mp hfix
  rw [isUnnormalizedLassoMinimizer_iff] at hmin_star
  rw [← tendsto_add_atTop_iff_nat 2]
  set V1 := admmLyapunov ρ stStar (admmIter Φ y lam ρ st₀ 1)
  let C_u : ℝ := Real.sqrt (V1 / ρ) + Real.sqrt (vecL2NormSq stStar.u)
  let C_z : ℝ := Real.sqrt (V1 / ρ)
  let C_Φ : ℝ := Real.sqrt (∑ i : Fin p₃, ∑ j : Fin p₂, (Φ i j) ^ 2)
  have hΦ_bound : ∀ v : Fin p₂ → ℝ,
      Real.sqrt (vecL2NormSq (Φ *ᵥ v)) ≤ C_Φ * Real.sqrt (vecL2NormSq v) := by
    intro v
    have hsq : vecL2NormSq (Φ *ᵥ v) ≤
        (∑ i : Fin p₃, ∑ j : Fin p₂, (Φ i j) ^ 2) * vecL2NormSq v := by
      rw [vecL2NormSq_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hrow : (Φ *ᵥ v) i = ∑ j : Fin p₂, Φ i j * v j := rfl
      rw [hrow, vecL2NormSq_def]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Φ i j) v
    have hnn1 : 0 ≤ ∑ i : Fin p₃, ∑ j : Fin p₂, (Φ i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [C_Φ]
    rw [← Real.sqrt_mul hnn1]
    exact Real.sqrt_le_sqrt hsq
  let bound : ℕ → ℝ := fun k ↦
    let st := admmIter Φ y lam ρ st₀ (k + 1)
    let st' := admmIter Φ y lam ρ st₀ (k + 2)
    let nr := Real.sqrt (vecL2NormSq (st'.x - st'.z))
    let nd := Real.sqrt (vecL2NormSq (st'.z - st.z))
    ρ * C_u * nr + ρ * (nr + C_z) * nd +
      (1 / 2) * (C_Φ * nr) ^ 2 +
      (Real.sqrt (vecL2NormSq (Φ *ᵥ (st'.x - stStar.x))) +
        Real.sqrt (vecL2NormSq (Φ *ᵥ stStar.x - y))) * (C_Φ * nr)
  have hbound_tendsto : Tendsto bound atTop (nhds 0) := by
    have hr0 : Tendsto (fun k ↦ Real.sqrt (vecL2NormSq
        ((admmIter Φ y lam ρ st₀ (k + 2)).x - (admmIter Φ y lam ρ st₀ (k + 2)).z)))
        atTop (nhds 0) := by
      have h := (tendsto_add_atTop_iff_nat 2).mpr
        (admm_primal_residual_tendsto_zero Φ y hlam hρ hfix st₀)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h
    have hd0 : Tendsto (fun k ↦ Real.sqrt (vecL2NormSq
        ((admmIter Φ y lam ρ st₀ (k + 2)).z - (admmIter Φ y lam ρ st₀ (k + 1)).z)))
        atTop (nhds 0) := by
      have h := (tendsto_add_atTop_iff_nat 1).mpr
        (admm_dual_residual_tendsto_zero Φ y hlam hρ hfix st₀)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h
    have hΦ0 : Tendsto (fun k ↦ Real.sqrt (vecL2NormSq
        (Φ *ᵥ ((admmIter Φ y lam ρ st₀ (k + 2)).x - stStar.x))))
        atTop (nhds 0) := by
      have h := (tendsto_add_atTop_iff_nat 2).mpr
        (admm_mulVec_residual_tendsto_zero Φ y hlam hρ hfix st₀)
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h
    have h1 : Tendsto (fun k ↦ ρ * C_u * Real.sqrt (vecL2NormSq
        ((admmIter Φ y lam ρ st₀ (k + 2)).x - (admmIter Φ y lam ρ st₀ (k + 2)).z)))
        atTop (nhds 0) := by simpa using hr0.const_mul (ρ * C_u)
    have h2 : Tendsto (fun k ↦ ρ * (Real.sqrt (vecL2NormSq
        ((admmIter Φ y lam ρ st₀ (k + 2)).x - (admmIter Φ y lam ρ st₀ (k + 2)).z)) + C_z) *
        Real.sqrt (vecL2NormSq
        ((admmIter Φ y lam ρ st₀ (k + 2)).z - (admmIter Φ y lam ρ st₀ (k + 1)).z)))
        atTop (nhds 0) := by
      have hleft := (hr0.add (tendsto_const_nhds (x := C_z))).const_mul ρ
      simpa using hleft.mul hd0
    have h3 : Tendsto (fun k ↦ (1 / 2 : ℝ) * (C_Φ * Real.sqrt (vecL2NormSq
        ((admmIter Φ y lam ρ st₀ (k + 2)).x - (admmIter Φ y lam ρ st₀ (k + 2)).z))) ^ 2)
        atTop (nhds 0) := by
      simpa using ((hr0.const_mul C_Φ).pow 2).const_mul (1 / 2 : ℝ)
    have h4 : Tendsto (fun k ↦
        (Real.sqrt (vecL2NormSq (Φ *ᵥ ((admmIter Φ y lam ρ st₀ (k + 2)).x - stStar.x))) +
          Real.sqrt (vecL2NormSq (Φ *ᵥ stStar.x - y))) *
        (C_Φ * Real.sqrt (vecL2NormSq
          ((admmIter Φ y lam ρ st₀ (k + 2)).x - (admmIter Φ y lam ρ st₀ (k + 2)).z))))
        atTop (nhds 0) := by
      simpa using (hΦ0.add tendsto_const_nhds).mul (hr0.const_mul C_Φ)
    simpa [bound] using ((h1.add h2).add h3).add h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hbound_tendsto.const_add (unnormalizedLassoObj Φ y lam stStar.x))
    (fun k ↦ hmin_star (admmIter Φ y lam ρ st₀ (k + 2)).z) (fun k ↦ ?_)
  set st := admmIter Φ y lam ρ st₀ (k + 1)
  set st' := admmIter Φ y lam ρ st₀ (k + 2)
  have hst'_eq : st' = admmStep Φ y lam ρ st := admmIter_succ Φ y lam ρ st₀ (k + 1)
  have hV_le : admmLyapunov ρ stStar st' ≤ V1 :=
    admmLyapunov_le_one Φ y hlam hρ hfix st₀ (k + 1)
  have hu_diff_le : Real.sqrt (vecL2NormSq (st'.u - stStar.u)) ≤ Real.sqrt (V1 / ρ) := by
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hρ]
    simp only [admmLyapunov] at hV_le
    have hnn := mul_nonneg hρ.le (vecL2NormSq_nonneg' (st'.z - stStar.z))
    linarith
  have hz_diff_le : Real.sqrt (vecL2NormSq (st'.z - stStar.z)) ≤ C_z := by
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hρ]
    simp only [admmLyapunov] at hV_le
    have hnn := mul_nonneg hρ.le (vecL2NormSq_nonneg' (st'.u - stStar.u))
    linarith
  have hu_le : Real.sqrt (vecL2NormSq st'.u) ≤ C_u := by
    have hsplit : st'.u = (st'.u - stStar.u) + stStar.u := by
      funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hsplit]
    exact (sqrt_vecL2NormSq_add_le _ _).trans (add_le_add hu_diff_le le_rfl)
  have hx_diff_le : Real.sqrt (vecL2NormSq (st'.x - stStar.x)) ≤
      Real.sqrt (vecL2NormSq (st'.x - st'.z)) + C_z := by
    have hsplit : st'.x - stStar.x = (st'.x - st'.z) + (st'.z - stStar.z) := by
      rw [hxz_star]; funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hsplit]
    exact (sqrt_vecL2NormSq_add_le _ _).trans (add_le_add le_rfl hz_diff_le)
  have hf_diff :
      (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ st'.x - y) -
          (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ stStar.x - y) ≤
        -ρ * dotProduct (st'.u + (st'.z - st.z)) (st'.x - stStar.x) := by
    have hopt := admmStep_x_optimality Φ y lam hρ st
    dsimp only at hopt
    rw [← hst'_eq] at hopt
    have hgrad : Φᵀ *ᵥ (Φ *ᵥ st'.x - y) = -(ρ • (st'.u + (st'.z - st.z))) :=
      eq_neg_of_add_eq_zero_left hopt
    have hconv :
        (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ st'.x - y) -
            (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ stStar.x - y) =
          dotProduct (Φᵀ *ᵥ (Φ *ᵥ st'.x - y)) (st'.x - stStar.x) -
            (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ (st'.x - stStar.x)) := by
      rw [dotProduct_transpose_mulVec]
      simp only [vecL2NormSq_def, Matrix.mulVec_sub, dotProduct, Pi.sub_apply,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hconv, hgrad]
    have hneg : dotProduct (-(ρ • (st'.u + (st'.z - st.z)))) (st'.x - stStar.x) =
        -ρ * dotProduct (st'.u + (st'.z - st.z)) (st'.x - stStar.x) := by
      simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hneg]
    have hnn := vecL2NormSq_nonneg' (Φ *ᵥ (st'.x - stStar.x))
    linarith
  have hg_diff :
      lam * vecL1Norm st'.z - lam * vecL1Norm stStar.x ≤
        ρ * dotProduct st'.u (st'.z - stStar.x) := by
    have h := admmStep_z_subgrad Φ y hlam hρ st stStar.x
    dsimp only at h
    rwa [← hst'_eq] at h
  have hcross :
      -ρ * dotProduct (st'.u + (st'.z - st.z)) (st'.x - stStar.x) +
          ρ * dotProduct st'.u (st'.z - stStar.x) =
        -ρ * dotProduct st'.u (st'.x - st'.z) -
          ρ * dotProduct (st'.z - st.z) (st'.x - stStar.x) := by
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have ht1 :
      -ρ * dotProduct st'.u (st'.x - st'.z) ≤
        ρ * C_u * Real.sqrt (vecL2NormSq (st'.x - st'.z)) := by
    have hcs := dotProduct_le_mul_sqrt_vecL2NormSq' st'.u (st'.x - st'.z)
    have hneg := (neg_le_abs _).trans hcs
    have hle := mul_le_mul_of_nonneg_right hu_le
      (Real.sqrt_nonneg (vecL2NormSq (st'.x - st'.z)))
    nlinarith
  have ht2 :
      -ρ * dotProduct (st'.z - st.z) (st'.x - stStar.x) ≤
        ρ * (Real.sqrt (vecL2NormSq (st'.x - st'.z)) + C_z) *
          Real.sqrt (vecL2NormSq (st'.z - st.z)) := by
    have hcs := dotProduct_le_mul_sqrt_vecL2NormSq' (st'.z - st.z) (st'.x - stStar.x)
    have hneg := (neg_le_abs _).trans hcs
    have hle := mul_le_mul_of_nonneg_left hx_diff_le
      (Real.sqrt_nonneg (vecL2NormSq (st'.z - st.z)))
    nlinarith
  have hfz_fx :
      (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ st'.z - y) -
          (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ st'.x - y) ≤
        (1 / 2 : ℝ) * (C_Φ * Real.sqrt (vecL2NormSq (st'.x - st'.z))) ^ 2 +
          (Real.sqrt (vecL2NormSq (Φ *ᵥ (st'.x - stStar.x))) +
            Real.sqrt (vecL2NormSq (Φ *ᵥ stStar.x - y))) *
            (C_Φ * Real.sqrt (vecL2NormSq (st'.x - st'.z))) := by
    have hexp :
        (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ st'.z - y) -
            (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ st'.x - y) =
          (1 / 2 : ℝ) * vecL2NormSq (Φ *ᵥ (st'.x - st'.z)) -
            dotProduct (Φ *ᵥ st'.x - y) (Φ *ᵥ (st'.x - st'.z)) := by
      simp only [vecL2NormSq_def, Matrix.mulVec_sub, dotProduct, Pi.sub_apply,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp]
    have hsq1 : vecL2NormSq (Φ *ᵥ (st'.x - st'.z)) ≤
        (C_Φ * Real.sqrt (vecL2NormSq (st'.x - st'.z))) ^ 2 := by
      have h := hΦ_bound (st'.x - st'.z)
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (vecL2NormSq_nonneg' _)] at hpow
    have hdot_le :
        -dotProduct (Φ *ᵥ st'.x - y) (Φ *ᵥ (st'.x - st'.z)) ≤
          (Real.sqrt (vecL2NormSq (Φ *ᵥ (st'.x - stStar.x))) +
            Real.sqrt (vecL2NormSq (Φ *ᵥ stStar.x - y))) *
            (C_Φ * Real.sqrt (vecL2NormSq (st'.x - st'.z))) := by
      have hcs := dotProduct_le_mul_sqrt_vecL2NormSq' (Φ *ᵥ st'.x - y) (Φ *ᵥ (st'.x - st'.z))
      have hneg := (neg_le_abs _).trans hcs
      have hsplitΦ : Φ *ᵥ st'.x - y = Φ *ᵥ (st'.x - stStar.x) + (Φ *ᵥ stStar.x - y) := by
        funext i; simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
      have htr : Real.sqrt (vecL2NormSq (Φ *ᵥ st'.x - y)) ≤
          Real.sqrt (vecL2NormSq (Φ *ᵥ (st'.x - stStar.x))) +
            Real.sqrt (vecL2NormSq (Φ *ᵥ stStar.x - y)) := by
        rw [hsplitΦ]
        exact sqrt_vecL2NormSq_add_le _ _
      have hmul := mul_le_mul htr (hΦ_bound (st'.x - st'.z)) (Real.sqrt_nonneg _)
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      exact hneg.trans hmul
    linarith
  rw [unnormalizedLassoObj_eq, unnormalizedLassoObj_eq]
  dsimp only [bound]
  linarith

private lemma exists_pos_lower_bound_mulVec_of_injective {p₂ p₃ : ℕ}
    {Φ : Matrix (Fin p₃) (Fin p₂) ℝ} (hΦ : Function.Injective Φ.mulVec) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin p₂ → ℝ, c * vecL2NormSq v ≤ vecL2NormSq (Φ *ᵥ v) := by
  by_cases hp₂ : p₂ = 0
  · subst hp₂
    refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv, vecL2NormSq_def]
  · let S : Set (Fin p₂ → ℝ) := {v | vecL2NormSq v = 1}
    have hS_ne : S.Nonempty := by
      let e0 : Fin p₂ → ℝ := fun j ↦ if j.val = 0 then 1 else 0
      refine ⟨e0, ?_⟩
      change vecL2NormSq e0 = 1
      have h0 : 0 < p₂ := Nat.pos_of_ne_zero hp₂
      rw [vecL2NormSq_def]
      calc
        ∑ j : Fin p₂, (e0 j) ^ 2 = ∑ j : Fin p₂, if j = ⟨0, h0⟩ then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.val = 0
          · have hje : j = ⟨0, h0⟩ := Fin.ext hj
            simp [e0, hje]
          · have hje : j ≠ ⟨0, h0⟩ := fun heq ↦ hj (congrArg Fin.val heq)
            simp [e0, hj, hje]
        _ = 1 := by simp
    have hS_closed : IsClosed S := isClosed_eq continuous_vecL2NormSq' continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun v hv ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hv1 : vecL2NormSq v = 1 := hv
      have hsq : ‖v‖ ^ 2 ≤ 1 := by rw [← hv1]; exact pi_norm_sq_le_vecL2NormSq' v
      nlinarith [norm_nonneg v]
    have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    obtain ⟨v₀, hv₀S, hv₀Min⟩ := hS_compact.exists_isMinOn hS_ne
      (continuous_vecL2NormSq'.comp (continuous_mulVec' Φ)).continuousOn
    have hc_pos : 0 < vecL2NormSq (Φ *ᵥ v₀) := by
      have hne : Φ *ᵥ v₀ ≠ 0 := by
        intro h0
        have hv0 : v₀ = 0 := hΦ (h0.trans (Matrix.mulVec_zero Φ).symm)
        have hv1 : vecL2NormSq v₀ = 1 := hv₀S
        rw [hv0] at hv1
        simp [vecL2NormSq_def] at hv1
      exact lt_of_le_of_ne (vecL2NormSq_nonneg' _)
        (fun heq ↦ hne (vecL2NormSq_eq_zero_iff'.mp heq.symm))
    refine ⟨vecL2NormSq (Φ *ᵥ v₀), hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv, vecL2NormSq_def]
    · have hnorm_pos : 0 < vecL2NormSq v :=
        lt_of_le_of_ne (vecL2NormSq_nonneg' v) (fun h0 ↦ hv (vecL2NormSq_eq_zero_iff'.mp h0.symm))
      set r := Real.sqrt (vecL2NormSq v)
      let u : Fin p₂ → ℝ := r⁻¹ • v
      have huS : u ∈ S := by
        change vecL2NormSq u = 1
        simp only [u, vecL2NormSq_def, Pi.smul_apply, smul_eq_mul]
        calc
          ∑ j : Fin p₂, (r⁻¹ * v j) ^ 2 = (r ^ 2)⁻¹ * ∑ j : Fin p₂, (v j) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (vecL2NormSq v)⁻¹ * vecL2NormSq v := by
            rw [Real.sq_sqrt hnorm_pos.le, vecL2NormSq_def]
          _ = 1 := inv_mul_cancel₀ hnorm_pos.ne'
      have hmin : vecL2NormSq (Φ *ᵥ v₀) ≤ vecL2NormSq (Φ *ᵥ u) := hv₀Min huS
      have hscale : vecL2NormSq (Φ *ᵥ u) =
          (vecL2NormSq v)⁻¹ * vecL2NormSq (Φ *ᵥ v) := by
        have hr2 : r ^ 2 = vecL2NormSq v := Real.sq_sqrt hnorm_pos.le
        simp only [u, Matrix.mulVec_smul]
        rw [vecL2NormSq_def (r⁻¹ • (Φ *ᵥ v)), vecL2NormSq_def (Φ *ᵥ v),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_pow, inv_pow, hr2]
      rw [hscale] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hnorm_pos.le
      have hrhs :
          (vecL2NormSq v)⁻¹ * vecL2NormSq (Φ *ᵥ v) * vecL2NormSq v =
            vecL2NormSq (Φ *ᵥ v) := by
        field_simp [hnorm_pos.ne']
      rwa [hrhs] at hmul

/-- **Strong ADMM Iterate Convergence for Full-Column-Rank `Φ`**: in the generic overdetermined
SABMIS setting where `Φ.mulVec` is injective, both ADMM iterate sequences `x^k` and `z^k` converge
to the unique global LASSO minimizer `x*`. -/
theorem admm_tendsto_of_injective {Φ : Matrix (Fin p₃) (Fin p₂) ℝ}
    (hΦ : Function.Injective Φ.mulVec) (y : Fin p₃ → ℝ)
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 < ρ) (st₀ : ADMMState p₂) :
    ∃! xStar : Fin p₂ → ℝ, IsUnnormalizedLassoMinimizer Φ y lam xStar ∧
      Tendsto (fun k ↦ (admmIter Φ y lam ρ st₀ k).x) atTop (nhds xStar) ∧
      Tendsto (fun k ↦ (admmIter Φ y lam ρ st₀ k).z) atTop (nhds xStar) := by
  obtain ⟨xStar, hxMin⟩ := exists_unnormalizedLassoMinimizer Φ y hlam
  obtain ⟨stStar, hstx, _, hfix⟩ :=
    exists_admm_fixedPoint_of_lassoMinimizer Φ y hlam.le hρ hxMin
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_lower_bound_mulVec_of_injective hΦ
  have hx_l2 :
      Tendsto (fun k ↦ vecL2NormSq ((admmIter Φ y lam ρ st₀ k).x - xStar))
        atTop (nhds 0) := by
    refine squeeze_zero
      (g := fun k ↦ vecL2NormSq (Φ *ᵥ ((admmIter Φ y lam ρ st₀ k).x - xStar)) / c)
      (fun k ↦ vecL2NormSq_nonneg' _)
      (fun k ↦ (le_div_iff₀ hc_pos).mpr ?_) ?_
    · have hle := hc_le ((admmIter Φ y lam ρ st₀ k).x - xStar)
      linarith
    · have hmul := admm_mulVec_residual_tendsto_zero Φ y hlam.le hρ hfix st₀
      rw [hstx] at hmul
      simpa using hmul.div_const c
  have hx_tendsto : Tendsto (fun k ↦ (admmIter Φ y lam ρ st₀ k).x) atTop (nhds xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun k ↦ Real.sqrt (vecL2NormSq ((admmIter Φ y lam ρ st₀ k).x - xStar)))
      (fun k ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have hsq := pi_norm_sq_le_vecL2NormSq' ((admmIter Φ y lam ρ st₀ k).x - xStar)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    · simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hx_l2
  have hprimal_tendsto :
      Tendsto (fun k ↦ (admmIter Φ y lam ρ st₀ k).x - (admmIter Φ y lam ρ st₀ k).z)
        atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun k ↦ Real.sqrt (vecL2NormSq
        ((admmIter Φ y lam ρ st₀ k).x - (admmIter Φ y lam ρ st₀ k).z)))
      (fun k ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have hsq := pi_norm_sq_le_vecL2NormSq'
        ((admmIter Φ y lam ρ st₀ k).x - (admmIter Φ y lam ρ st₀ k).z)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    · simpa [Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp
          (admm_primal_residual_tendsto_zero Φ y hlam.le hρ hfix st₀)
  have hz_tendsto : Tendsto (fun k ↦ (admmIter Φ y lam ρ st₀ k).z) atTop (nhds xStar) := by
    have hsub := hx_tendsto.sub hprimal_tendsto
    have hfun : (fun k ↦ (admmIter Φ y lam ρ st₀ k).x -
        ((admmIter Φ y lam ρ st₀ k).x - (admmIter Φ y lam ρ st₀ k).z)) =
        fun k ↦ (admmIter Φ y lam ρ st₀ k).z := by
      funext k; simp
    simpa [hfun] using hsub
  refine ⟨xStar, ⟨hxMin, hx_tendsto, hz_tendsto⟩, ?_⟩
  rintro x' ⟨hx'Min, _, _⟩
  exact unique_unnormalizedLassoMinimizer_of_injective hΦ hlam.le hx'Min hxMin

end ADMM

end Papers.arxiv_2110_11418
