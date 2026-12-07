module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Ghilli, Dirk A. Lorenz,
   and Elena Resmerita, "Nonconvex flexible sparsity regularization: theory and
   monotone numerical schemes", arXiv:2111.06281 (2021-11-11),
   https://arxiv.org/abs/2111.06281. Original paper copyright (c) 2021 Daria Ghilli,
   Dirk A. Lorenz, and Elena Resmerita, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2111_06281.MonotoneAlgorithm

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Logarithmic-Penalty Monotone Variant and Discrete M-Matrix Gradient Operators

Formalization of Remark `\label{rem:algphilog}` and the finite-difference M-matrix gradient
operator from Section 5 of Ghilli, Lorenz, and Resmerita,
*Nonconvex flexible sparsity regularization: theory and monotone numerical schemes*
(`arXiv:2111.06281v1`).

## Main declarations

* `Papers.arxiv_2111_06281.regObjEpsLog`,
  `Papers.arxiv_2111_06281.summable_log_psiEps_sq`,
  `Papers.arxiv_2111_06281.logFactorSeq`, `Papers.arxiv_2111_06281.logFactorLinf`,
  `Papers.arxiv_2111_06281.logFactorOp`,
  `Papers.arxiv_2111_06281.existsUnique_monotoneLogStep`:
  logarithmic flexible penalty `log(Ψ_{ε, p_k}(|x_k|²) + 1)` and Lax–Milgram well-posedness of
  `(A* A + F M) x^{i+1} = A* y`.
* `Papers.arxiv_2111_06281.diffMatrix1D`,
  `Papers.arxiv_2111_06281.diffMatrix1D_mulVec_injective`,
  `Papers.arxiv_2111_06281.posDef_transpose_mul_diffMatrix1D`,
  `Papers.arxiv_2111_06281.dotProduct_transpose_mul_diffMatrix1D_pos`: 1D backward
  finite-difference matrix `D ∈ ℝ^{(d+1) × d}` and positive definiteness of `Dᵀ D`.
* `Papers.arxiv_2111_06281.gradMatrix2D`,
  `Papers.arxiv_2111_06281.gradMatrix2D_mulVec_injective`,
  `Papers.arxiv_2111_06281.posDef_transpose_mul_gradMatrix2D`,
  `Papers.arxiv_2111_06281.dotProduct_transpose_mul_gradMatrix2D_pos`: 2D backward
  finite-difference gradient matrix `A = (d + 1) [I ⊗ D; D ⊗ I]` and positive definiteness of
  `Aᵀ A`.
* `Papers.arxiv_2111_06281.exists_nontrivial_mMatrix_witness`: non-degenerate intended-domain
  witness combining `gradMatrix2D 2` on `ℓ²`, variable exponents `p_k ∈ [1 / 2, 3 / 4]`, monotone
  iteration stationarity, and `ε → 0⁺` strong minimizer convergence.

## Source correspondence

Read against `Arxiv2.tex` (`arXiv:2111.06281v1`, Section 5):

* `\label{rem:algphilog}` (lines 901–911): `regObjEpsLog`, `summable_log_psiEps_sq`,
  `logFactorSeq`, `logFactorLinf`, `logFactorOp`, `existsUnique_monotoneLogStep`.
* `\label{A}`, `\label{D}` (lines 929–942): `diffMatrix1D`, `gradMatrix2D`, positive definiteness
  of `Dᵀ D` and `Aᵀ A`, and `exists_nontrivial_mMatrix_witness`.

## Formalization Notes

None in the logarithmic-penalty operator or finite-difference matrix definitions formalized here.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2111_06281

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℝ) 2

/-! ### Logarithmic-penalty variant and Lax–Milgram step -/

section LogPenaltyDefs

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The smoothed objective with logarithmic flexible penalty `log(Ψ_{ε, p_k}(|x_k|²) + 1)`. -/
noncomputable def regObjEpsLog (A : ℓ² →L[ℝ] Y) (y : Y) (α ε : ℝ) (p : ℕ → ℝ) (x : ℓ²) : ℝ :=
  (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑' k, Real.log (psiEps ε (p k) (|x k| ^ 2) + 1)

/-- Definitional unfolding of `regObjEpsLog`. -/
theorem regObjEpsLog_def (A : ℓ² →L[ℝ] Y) (y : Y) (α ε : ℝ) (p : ℕ → ℝ) (x : ℓ²) :
    regObjEpsLog A y α ε p x =
      (1 / 2) * ‖A x - y‖ ^ 2 + α * ∑' k, Real.log (psiEps ε (p k) (|x k| ^ 2) + 1) := rfl

/-- Summability of `k ↦ Real.log (psiEps ε (p k) (|x k| ^ 2) + 1)` on `ℓ²`. -/
theorem summable_log_psiEps_sq {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k < 1) (x : ℓ²) :
    Summable fun k ↦ Real.log (psiEps ε (p k) (|x k| ^ 2) + 1) := by
  refine Summable.of_nonneg_of_le (fun k ↦ Real.log_nonneg ?_) (fun k ↦ ?_)
    (summable_psiEps_sq hε hp x)
  · linarith [psiEps_nonneg hε (hp k) (sq_nonneg |x k|)]
  · have hpos : 0 < psiEps ε (p k) (|x k| ^ 2) + 1 := by
      linarith [psiEps_nonneg hε (hp k) (sq_nonneg |x k|)]
    linarith [Real.log_le_sub_one_of_pos hpos]

/-- Diagonal factor `1 / (Ψ_{ε, p_k}(|x_k|²) + 1)` for the logarithmic reweighting scheme. -/
noncomputable def logFactorSeq (ε : ℝ) (p : ℕ → ℝ) (x : ℓ²) (k : ℕ) : ℝ :=
  1 / (psiEps ε (p k) (|x k| ^ 2) + 1)

/-- Definitional unfolding of `logFactorSeq`. -/
theorem logFactorSeq_def (ε : ℝ) (p : ℕ → ℝ) (x : ℓ²) (k : ℕ) :
    logFactorSeq ε p x k = 1 / (psiEps ε (p k) (|x k| ^ 2) + 1) := rfl

/-- Uniform bounds `0 < c ≤ logFactorSeq ε p x k ≤ 1` for fixed `x ∈ ℓ²`. -/
theorem logFactorSeq_bounds {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1)
    (x : ℓ²) (k : ℕ) :
    1 / (1 + ‖x‖ ^ 2 / (2 * min ε (ε ^ 2))) ≤ logFactorSeq ε p x k ∧
      logFactorSeq ε p x k ≤ 1 := by
  rw [logFactorSeq_def]
  have hnonneg : 0 ≤ psiEps ε (p k) (|x k| ^ 2) := psiEps_nonneg hε (hp k) (sq_nonneg _)
  have hmin_pos : 0 < min ε (ε ^ 2) := lt_min hε (sq_pos_of_pos hε)
  have hxk : |x k| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x k
  have hquad : psiEps ε (p k) (|x k| ^ 2) ≤ ‖x‖ ^ 2 / (2 * min ε (ε ^ 2)) := by
    calc psiEps ε (p k) (|x k| ^ 2) ≤ (p k / 2) * |x k| ^ 2 / ε ^ (2 - p k) :=
          psiEps_sq_le_quad hε (hp k) (x k)
      _ ≤ (1 / 2) * ‖x‖ ^ 2 / min ε (ε ^ 2) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul (mul_le_mul (by linarith [(hp k).2])
            (pow_le_pow_left₀ (abs_nonneg _) hxk 2) (sq_nonneg _) (by positivity))
            (inv_anti₀ hmin_pos (min_eps_sq_le_rpow hε (hp k))) (by positivity) (by positivity)
      _ = ‖x‖ ^ 2 / (2 * min ε (ε ^ 2)) := by ring
  exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith),
    div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The logarithmic diagonal factor bundled in `ℓ^∞(ℕ, ℝ)`. -/
noncomputable def logFactorLinf {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1)
    (x : ℓ²) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨logFactorSeq ε p x, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; have hb := logFactorSeq_bounds hε hp x k
    have hpos : 0 ≤ logFactorSeq ε p x k :=
      le_trans (by positivity : 0 ≤ 1 / (1 + ‖x‖ ^ 2 / (2 * min ε (ε ^ 2)))) hb.1
    simpa [Real.norm_eq_abs, abs_of_nonneg hpos] using hb.2⟩⟩

/-- Bounded diagonal operator `F : ℓ² →L[ℝ] ℓ²` in the logarithmic reweighting scheme. -/
noncomputable def logFactorOp {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1)
    (x : ℓ²) : ℓ² →L[ℝ] ℓ² := lp.diagonalCLM (logFactorLinf hε hp x)

/-- Coordinate evaluation of `logFactorOp`. -/
@[simp] theorem logFactorOp_apply {ε : ℝ} (hε : 0 < ε) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k ∧ p k < 1)
    (x u : ℓ²) (k : ℕ) : logFactorOp hε hp x u k = logFactorSeq ε p x k * u k := by
  simp [logFactorOp, logFactorLinf]

end LogPenaltyDefs

private lemma l2_summable_sq_mmatrix (x : ℓ²) : Summable fun k ↦ |x k| ^ 2 := by
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using
    (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma l2_norm_sq_eq_tsum_mmatrix (x : ℓ²) : ‖x‖ ^ 2 = ∑' k, |x k| ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma isCoercive_normalAddDiag_mmatrix {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : ℓ² →L[ℝ] Y) (D : ℓ² →L[ℝ] ℓ²) {c : ℝ} (hc : 0 < c)
    (hD : ∀ u : ℓ², c * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ) :
    IsCoercive ((innerSL ℝ (E := Y)).bilinearComp A A +
      (innerSL ℝ (E := ℓ²)).bilinearComp D (ContinuousLinearMap.id ℝ _)) := by
  refine ⟨c, hc, fun u ↦ ?_⟩; change c * ‖u‖ * ‖u‖ ≤ ⟪A u, A u⟫_ℝ + ⟪D u, u⟫_ℝ
  have : 0 ≤ ⟪A u, A u⟫_ℝ := real_inner_self_nonneg
  linarith [hD u, show c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 by ring]

/-- Well-posedness of `(A* A + F M) x_next = A* y` for the logarithmic penalty via Lax–Milgram. -/
theorem existsUnique_monotoneLogStep {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (A : ℓ² →L[ℝ] Y) (y : Y) {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ k, p₀ ≤ p k ∧ p k < 1) (x : ℓ²) :
    ∃! u : ℓ², A.adjoint (A u) +
        (logFactorOp hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) x).comp
          (weightOp α hε (fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩) x) u = A.adjoint y := by
  have hp' : ∀ k, 0 < p k ∧ p k < 1 := fun k ↦ ⟨hp₀.trans_le (hp k).1, (hp k).2⟩
  let FM := (logFactorOp hε hp' x).comp (weightOp α hε hp' x)
  have hmin_pos : 0 < min ε (ε ^ 2) := lt_min hε (sq_pos_of_pos hε)
  set cF : ℝ := 1 / (1 + ‖x‖ ^ 2 / (2 * min ε (ε ^ 2)))
  set cM : ℝ := α * p₀ / max (max 1 (ε ^ 2)) (max 1 ‖x‖ ^ 2)
  have hcF_pos : 0 < cF := by positivity
  have hcM_pos : 0 < cM := by
    have : 0 < max (max 1 (ε ^ 2)) (max 1 ‖x‖ ^ 2) :=
      lt_max_of_lt_left (lt_max_of_lt_left zero_lt_one)
    positivity
  have hcoerc := isCoercive_normalAddDiag_mmatrix A FM (mul_pos hcF_pos hcM_pos) fun u ↦ by
    have hFM_eq (k : ℕ) :
        ⟪(FM u) k, u k⟫_ℝ = (logFactorSeq ε p x k * weightSeq α ε p x k) * |u k| ^ 2 := by
      simp only [FM, ContinuousLinearMap.comp_apply, logFactorOp_apply, weightOp_apply,
        RCLike.inner_apply, conj_trivial, sq_abs]; ring
    rw [lp.inner_eq_tsum, l2_norm_sq_eq_tsum_mmatrix u, ← tsum_mul_left]
    calc ∑' k, (cF * cM) * |u k| ^ 2
        ≤ ∑' k, (logFactorSeq ε p x k * weightSeq α ε p x k) * |u k| ^ 2 :=
          ((l2_summable_sq_mmatrix u).mul_left (cF * cM)).tsum_le_tsum
            (fun k ↦ mul_le_mul_of_nonneg_right
              (mul_le_mul (logFactorSeq_bounds hε hp' x k).1
                (weightSeq_ge_of_norm_le hα hε hp₀ hp (le_refl ‖x‖) k) hcM_pos.le
                (hcF_pos.le.trans (logFactorSeq_bounds hε hp' x k).1)) (sq_nonneg _))
            ((lp.summable_inner (FM u) u).congr hFM_eq)
      _ = ∑' k, ⟪(FM u) k, u k⟫_ℝ := tsum_congr fun k ↦ (hFM_eq k).symm
  let Φ := hcoerc.continuousLinearEquivOfBilin
  refine ⟨Φ.symm (A.adjoint y), ext_inner_right ℝ fun v ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 := hcoerc.continuousLinearEquivOfBilin_apply (Φ.symm (A.adjoint y)) v
    rw [Φ.apply_symm_apply] at h1
    simp only [add_apply, ContinuousLinearMap.bilinearComp_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply] at h1
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]; exact h1.symm
  · rw [ContinuousLinearEquiv.eq_symm_apply]
    refine (hcoerc.unique_continuousLinearEquivOfBilin fun v ↦ ?_).symm
    simp only [add_apply, ContinuousLinearMap.bilinearComp_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_add_left, hu]

/-! ### Discrete backward finite-difference M-matrix operators -/

/-- 1D backward finite-difference matrix `D ∈ ℝ^{(d+1) × d}` with Dirichlet boundaries. -/
def diffMatrix1D (d : ℕ) : Matrix (Fin (d + 1)) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0

/-- Entry evaluation for `diffMatrix1D`. -/
@[simp] theorem diffMatrix1D_apply (d : ℕ) (i : Fin (d + 1)) (j : Fin d) :
    diffMatrix1D d i j =
      if (i : ℕ) = (j : ℕ) then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0 := rfl

/-- `diffMatrix1D d` has trivial kernel. -/
theorem diffMatrix1D_mulVec_eq_zero (d : ℕ) {v : Fin d → ℝ} (hv : diffMatrix1D d *ᵥ v = 0) :
    v = 0 := by
  have haux : ∀ k : ℕ, ∀ hk : k < d, v ⟨k, hk⟩ = 0 := by
    intro k; induction k with
    | zero =>
      intro hk; have hrow := congrFun hv ⟨0, Nat.lt_succ_of_lt hk⟩
      simp only [Matrix.mulVec, dotProduct, diffMatrix1D_apply, Pi.zero_apply] at hrow
      rw [Finset.sum_eq_single ⟨0, hk⟩] at hrow
      · simpa using hrow
      · intro j _ hj; have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h); simp [this.symm]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    | succ m ih =>
      intro hk; have hm : m < d := Nat.lt_of_succ_lt hk
      have hrow := congrFun hv ⟨m + 1, Nat.lt_succ_of_lt hk⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have hsplit (j : Fin d) : diffMatrix1D d ⟨m + 1, Nat.lt_succ_of_lt hk⟩ j * v j =
          (if (j : ℕ) = m + 1 then v j else 0) - (if (j : ℕ) = m then v j else 0) := by
        rw [diffMatrix1D_apply, Fin.val_mk]; split_ifs <;> first | ring1 | (exfalso; omega)
      simp_rw [hsplit, Finset.sum_sub_distrib] at hrow
      have hs (c : ℕ) (hc : c < d) :
          ∑ j : Fin d, (if (j : ℕ) = c then v j else 0) = v ⟨c, hc⟩ := by
        rw [Finset.sum_eq_single ⟨c, hc⟩]
        · simp
        · intro j _ hj; have : (j : ℕ) ≠ c := fun h ↦ hj (Fin.ext h); simp [this]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      rw [hs (m + 1) hk, hs m hm, ih hm] at hrow; linarith
  ext j; exact haux j.val j.isLt

/-- `diffMatrix1D d` defines an injective matrix-vector multiplication map. -/
theorem diffMatrix1D_mulVec_injective (d : ℕ) : Function.Injective (diffMatrix1D d).mulVec :=
  fun _ _ huv ↦
    sub_eq_zero.mp (diffMatrix1D_mulVec_eq_zero d (by rw [Matrix.mulVec_sub, huv, sub_self]))

private lemma posDef_transpose_mul_self_of_injective {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (hM : Function.Injective M.mulVec) : (Mᵀ * M).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [Matrix.mul_apply, mul_comm])
    fun v hv ↦ ?_
  have hMv : M *ᵥ v ≠ 0 := fun h ↦ hv (hM (h.trans (Matrix.mulVec_zero M).symm))
  have hsum_eq : dotProduct (star v) ((Mᵀ * M) *ᵥ v) = ∑ i : m, (M *ᵥ v) i ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  rw [hsum_eq]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hMv
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩

/-- `(diffMatrix1D d)ᵀ * diffMatrix1D d` is symmetric positive definite. -/
theorem posDef_transpose_mul_diffMatrix1D (d : ℕ) : ((diffMatrix1D d)ᵀ * diffMatrix1D d).PosDef :=
  posDef_transpose_mul_self_of_injective (diffMatrix1D d) (diffMatrix1D_mulVec_injective d)

/-- Quadratic form positivity for `(diffMatrix1D d)ᵀ * diffMatrix1D d`. -/
theorem dotProduct_transpose_mul_diffMatrix1D_pos (d : ℕ) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (((diffMatrix1D d)ᵀ * diffMatrix1D d) *ᵥ v) := by
  simpa using (posDef_transpose_mul_diffMatrix1D d).dotProduct_mulVec_pos hv

/-- The 2D discrete backward finite-difference gradient matrix `A = (d + 1) [I ⊗ D; D ⊗ I]`. -/
def gradMatrix2D (d : ℕ) :
    Matrix ((Fin d × Fin (d + 1)) ⊕ (Fin (d + 1) × Fin d)) (Fin d × Fin d) ℝ :=
  ((d : ℝ) + 1) • Matrix.fromRows ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ diffMatrix1D d)
    (diffMatrix1D d ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))

/-- `gradMatrix2D d` has trivial kernel. -/
theorem gradMatrix2D_mulVec_eq_zero (d : ℕ) {v : Fin d × Fin d → ℝ}
    (hv : gradMatrix2D d *ᵥ v = 0) : v = 0 := by
  have hfrom : Matrix.fromRows ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ diffMatrix1D d)
      (diffMatrix1D d ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v = 0 := by
    rw [gradMatrix2D, Matrix.smul_mulVec] at hv
    exact smul_eq_zero.mp hv |>.resolve_left (by positivity)
  rw [Matrix.fromRows_mulVec] at hfrom
  have htop : ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ diffMatrix1D d) *ᵥ v = 0 := by
    ext p; simpa using congrFun hfrom (Sum.inl p)
  ext ⟨r, j⟩; have hcol : diffMatrix1D d *ᵥ (fun c ↦ v (r, c)) = 0 := by
    ext i; have hi := congrFun htop (r, i)
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Pi.zero_apply] at hi ⊢
    have hred : ∑ x : Fin d, ∑ y : Fin d,
        (if r = x then (1 : ℝ) else 0) * diffMatrix1D d i y * v (x, y) =
        ∑ y : Fin d, diffMatrix1D d i y * v (r, y) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro a _ har; have : r ≠ a := har.symm; simp [this]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    exact hred.symm.trans hi
  exact congrFun (diffMatrix1D_mulVec_eq_zero d hcol) j

/-- `gradMatrix2D d` defines an injective matrix-vector multiplication map. -/
theorem gradMatrix2D_mulVec_injective (d : ℕ) : Function.Injective (gradMatrix2D d).mulVec :=
  fun _ _ huv ↦
    sub_eq_zero.mp (gradMatrix2D_mulVec_eq_zero d (by rw [Matrix.mulVec_sub, huv, sub_self]))

/-- `(gradMatrix2D d)ᵀ * gradMatrix2D d` is symmetric positive definite. -/
theorem posDef_transpose_mul_gradMatrix2D (d : ℕ) : ((gradMatrix2D d)ᵀ * gradMatrix2D d).PosDef :=
  posDef_transpose_mul_self_of_injective (gradMatrix2D d) (gradMatrix2D_mulVec_injective d)

/-- Quadratic form positivity for `(gradMatrix2D d)ᵀ * gradMatrix2D d`. -/
theorem dotProduct_transpose_mul_gradMatrix2D_pos (d : ℕ) {v : Fin d × Fin d → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (((gradMatrix2D d)ᵀ * gradMatrix2D d) *ᵥ v) := by
  simpa using (posDef_transpose_mul_gradMatrix2D d).dotProduct_mulVec_pos hv

/-- Non-degenerate intended-domain witness combining `gradMatrix2D 2` on `ℓ²`, variable exponents
`p_k ∈ [1/2, 3/4]`, monotone iteration stationarity, and `ε → 0⁺` strong minimizer convergence. -/
theorem exists_nontrivial_mMatrix_witness :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
      (A : ℓ² →L[ℝ] Y) (y : Y) (α : ℝ) (p : ℕ → ℝ) (p₀ : ℝ) (ε : ℕ → ℝ),
      A ≠ 0 ∧ y ≠ 0 ∧ 0 < α ∧ 0 < p₀ ∧ (∀ k, p₀ ≤ p k ∧ p k < 1) ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∃ (hp_ioo : ∀ k, 0 < p k ∧ p k < 1) (x_bar : ℓ²),
        IsOptCondEps A y α (by norm_num : (0 : ℝ) < 1 / 2) hp_ioo x_bar) ∧
      (∃ x_min : ℕ → ℓ², (∀ n, IsMinOn (regObjEps A y α (ε n) p) Set.univ (x_min n)) ∧
        ∃ x_star : ℓ², ∃ sub : ℕ → ℕ, StrictMono sub ∧ MemFlexLp p x_star ∧
          (∀ u : ℓ², MemFlexLp p u → regObjZero A y α p x_star ≤ regObjZero A y α p u) ∧
          Tendsto (fun j ↦ x_min (sub j)) atTop (𝓝 x_star)) := by
  let ι := (Fin 2 × Fin 3) ⊕ (Fin 3 × Fin 2); let Y := EuclideanSpace ℝ ι
  let proj4ₗ : ℓ² →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun ij : Fin 2 × Fin 2 ↦ x (2 * ij.1.val + ij.2.val)
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
  let proj4 : ℓ² →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) := proj4ₗ.mkContinuous 2 fun x ↦ by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖x‖)]
    refine (Real.sqrt_le_sqrt ?_).trans_eq' (Real.sqrt_sq (norm_nonneg _))
    have hsum : ∑ ij : Fin 2 × Fin 2, ‖x (2 * ij.1.val + ij.2.val)‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 :=
      (Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x _) 2).trans_eq (by
          simp [Finset.card_univ])
    simp only [Real.norm_eq_abs, sq_abs] at hsum
    simpa [EuclideanSpace.norm_sq_eq, proj4ₗ] using by linarith
  let A_finₗ : EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] Y :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.comp
      ((gradMatrix2D 2).mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin 2 × Fin 2 → ℝ)).toLinearMap)
  let A : ℓ² →L[ℝ] Y := A_finₗ.toContinuousLinearMap.comp proj4
  let y : Y := WithLp.toLp 2 fun _ : ι ↦ (1 : ℝ)
  let p : ℕ → ℝ := fun k ↦ 1 / 2 + 1 / (4 * ((k : ℝ) + 1))
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hp : ∀ k, (1 / 2 : ℝ) ≤ p k ∧ p k < 1 := fun k ↦ by
    have : (1 : ℝ) / (4 * ((k : ℝ) + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by dsimp [p]; linarith [(by positivity : 0 ≤ 1 / (4 * ((k : ℝ) + 1)))],
      by dsimp [p]; linarith⟩
  have hA_ne : A ≠ 0 := by
    intro h0; have hproj : proj4 (lp.single 2 0 (1 : ℝ)) ≠ 0 := fun hp0 ↦ by
      have h00 := congrFun (congrArg WithLp.ofLp hp0) (0, 0)
      simp [proj4, proj4ₗ, lp.single_apply] at h00
    have hker : gradMatrix2D 2 *ᵥ (proj4 (lp.single 2 0 (1 : ℝ))).ofLp = 0 := by
      have := congrArg WithLp.ofLp (DFunLike.congr_fun h0 (lp.single 2 0 (1 : ℝ)))
      simpa [A, A_finₗ] using this
    exact hproj (WithLp.ofLp_injective 2 (gradMatrix2D_mulVec_eq_zero 2 hker))
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    simpa [y] using congrFun (congrArg WithLp.ofLp hy0) (Sum.inl (0, 0))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by dsimp [ε]; push_cast; ring
  have hα_pos : (0 : ℝ) < 1 := zero_lt_one; have hε₀_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₀_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hx_spec := monotoneIter_spec A y hα_pos hε₀_pos hp₀_pos hp 0
  obtain ⟨x_bar, φ, hφ, hweak⟩ :=
    monotoneIter_exists_weakClusterPt A y hα_pos hε₀_pos hp₀_pos hp hx_spec
  have hopt := monotoneIter_isOptCondEps_of_tendsto_weak_subseq
    A y hα_pos hε₀_pos hp₀_pos hp hx_spec hφ hweak
  choose x_min hx_min using fun n : ℕ ↦ exists_isMin_regObjEps A y hα_pos (hε_pos n) hp₀_pos hp
  obtain ⟨x_star, sub, hsub, hflex, hmin_zero, hstrong⟩ :=
    minimizer_exists_subseq_tendsto_strong A y hα_pos hε_pos hε_lim hp₀_pos hp hx_min
  exact ⟨Y, inferInstance, inferInstance, inferInstance, A, y, 1, p, 1 / 2, ε,
    hA_ne, hy_ne, hα_pos, hp₀_pos, hp, hε_pos, hε_lim, ⟨_, x_bar, hopt⟩,
    ⟨x_min, hx_min, x_star, sub, hsub, hflex, hmin_zero, hstrong⟩⟩

end Papers.arxiv_2111_06281
