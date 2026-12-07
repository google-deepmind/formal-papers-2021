module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Mohammad Pirani, Themistoklis Charalambous, "Consensus-Based Distributed Estimation in
   the Presence of Heterogeneous, Time-Invariant Delays", arXiv:2104.00394 (v2),
   https://arxiv.org/abs/2104.00394. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2104_00394.Counterexamples

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Operational Matrix `ε`-Convergence Time and `Θ(1 / (1 - ρ))` Rate Bounds

This module formalizes Section III.C, Eq. (17) and Lemma 2 of
`arXiv:2104.00394v2` via the operational discrete-time matrix `ε`-convergence horizon
`matrixConvergenceTime M ε = sInf {K : ℕ | ∀ k ≥ K, ∀ e₀, ‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖}`:

1. **Operational attainment and Gelfand trajectory bounds**:
   - `exists_pow_mulVec_norm_le_of_realSpectralRadius_lt`: unconditional `ℓ_∞` vector-norm decay
     `‖(M ^ k) *ᵥ e₀‖ ≤ C * θ ^ k * ‖e₀‖` whenever `realSpectralRadius M < θ` (no external
     matrix-norm prefactor hypothesis).
   - `norm_pow_mulVec_le_of_matrixConvergenceTime_le` and `matrixConvergenceTime_le_iff`: exact
     minimal-horizon characterization for any Schur-stable matrix `M` and accuracy `0 < ε`.
2. **Two-sided non-asymptotic `Θ(1 / (1 - ρ))` bounds and exact Ghaderi–Srikant limit**:
   - `exists_vec_norm_pow_mulVec_ge_realSpectralRadius_pow`: for every step `k`, there exists a
     nonzero real initial state `e₀` satisfying `realSpectralRadius M ^ k * ‖e₀‖ ≤ ‖(M ^ k) *ᵥ e₀‖`.
   - `matrixConvergenceTime_lower_bound`: unconditional `Ω(log(1 / ε) / (1 - realSpectralRadius M))`
     lower bound `ρ * (log(1 / ε) / (1 - ρ)) ≤ log(1 / ε) / (-log ρ) ≤ matrixConvergenceTime M ε`.
   - `matrixConvergenceTime_upper_bound`: unconditional `O(log(C / ε) / (1 - realSpectralRadius M))`
     upper bound `(matrixConvergenceTime M ε : ℝ) ≤ 2 * log(C / ε) / (1 - ρ) + 1` derived directly
     from `M.IsSchurStable`.
   - `tendsto_matrixConvergenceTime_div_log` and `asymptoticConvergenceRate_bounds`: exact
     asymptotic limit `(matrixConvergenceTime M ε : ℝ) / log(1 / ε) → 1 / (-log ρ)` as `ε → 0⁺`,
     with `ρ / (1 - ρ) ≤ 1 / (-log ρ) ≤ 1 / (1 - ρ)`.
3. **Estimator trajectory convergence-time theorems (Eq. (17), Lemma 2)**:
   - `closedLoopDelayMatrix_uniform_convergenceRate`: exact uniform-delay spectral-gap rate
     `1 - ρ(\underline{\widehat{A}}) =`
     `1 - ρ(\widehat{A}_{\overline{\tau}})^{1 / (\overline{\tau} + 1)}`
     (Eq. (17)).
   - `augError_pow_noiseless` and `closedLoopDelayMatrix_convergenceTime_theta`: multi-step error
     propagation for Eqs. (5)–(6) under bounded delays (Eq. (12)) together with
     operational `ε`-accuracy decay and two-sided `Θ(1 / (1 - ρ(\underline{\widehat{A}})))`
     convergence-time bounds (Lemma 2).
   - `delayFreeError_pow_noiseless` and `delayFreeClosedLoopMatrix_convergenceTime_theta`:
     delay-free counterpart (Eq. (14)) with operational `ε`-accuracy decay and
     two-sided `Θ(1 / (1 - ρ(\widehat{A})))` convergence-time bounds (Lemma 2).

## Main declarations

* `Papers.arxiv_2104_00394.matrixConvergenceTime`,
  `Papers.arxiv_2104_00394.norm_pow_mulVec_le_of_matrixConvergenceTime_le`,
  `Papers.arxiv_2104_00394.matrixConvergenceTime_le_iff`.
* `Papers.arxiv_2104_00394.exists_vec_norm_pow_mulVec_ge_realSpectralRadius_pow`,
  `Papers.arxiv_2104_00394.matrixConvergenceTime_lower_bound`,
  `Papers.arxiv_2104_00394.matrixConvergenceTime_upper_bound`,
  `Papers.arxiv_2104_00394.tendsto_matrixConvergenceTime_div_log`,
  `Papers.arxiv_2104_00394.asymptoticConvergenceRate_bounds`.
* `Papers.arxiv_2104_00394.closedLoopDelayMatrix_uniform_convergenceRate`,
  `Papers.arxiv_2104_00394.augError_pow_noiseless`,
  `Papers.arxiv_2104_00394.closedLoopDelayMatrix_convergenceTime_theta`,
  `Papers.arxiv_2104_00394.delayFreeError_pow_noiseless`,
  `Papers.arxiv_2104_00394.delayFreeClosedLoopMatrix_convergenceTime_theta`.

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`):
* Section III.C, Eq. (17) (`dist_delay12.tex:L314-316`):
  `closedLoopDelayMatrix_uniform_convergenceRate`.
* Section III.C, Lemma 2 (`dist_delay12.tex:L305-309`):
  `matrixConvergenceTime`, `matrixConvergenceTime_lower_bound`,
  `matrixConvergenceTime_upper_bound`, `tendsto_matrixConvergenceTime_div_log`,
  `closedLoopDelayMatrix_convergenceTime_theta`,
  `delayFreeClosedLoopMatrix_convergenceTime_theta`.
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Operational Matrix `ε`-Convergence Time and Attainment -/

section OperationalConvergenceTime

/-- Operational discrete-time `ε`-convergence horizon of a matrix `M`: the minimal step `K : ℕ`
such that `‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖` holds for all `k ≥ K` and all initial states `e₀`. -/
noncomputable def matrixConvergenceTime {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (ε : ℝ) : ℕ :=
  sInf {K : ℕ | ∀ k ≥ K, ∀ e₀ : α → ℝ, ‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖}

/-- Definitional unfolding of `matrixConvergenceTime`. -/
theorem matrixConvergenceTime_def {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (ε : ℝ) :
    matrixConvergenceTime M ε =
      sInf {K : ℕ | ∀ k ≥ K, ∀ e₀ : α → ℝ, ‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖} :=
  rfl

/-- **Unconditional Gelfand vector-norm decay**: if `realSpectralRadius M < θ`, there exists a
prefactor `C ≥ 1` depending only on `M` and `θ` such that `‖(M ^ k) *ᵥ e₀‖ ≤ C * θ ^ k * ‖e₀‖`
for all `k : ℕ` and `e₀ : α → ℝ`. -/
theorem exists_pow_mulVec_norm_le_of_realSpectralRadius_lt {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} {θ : ℝ} (hθ : realSpectralRadius M < θ) :
    ∃ C ≥ (1 : ℝ), ∀ (k : ℕ) (e₀ : α → ℝ), ‖(M ^ k) *ᵥ e₀‖ ≤ C * θ ^ k * ‖e₀‖ := by
  have hθ_pos : 0 < θ := lt_of_le_of_lt (realSpectralRadius_nonneg M) hθ
  obtain ⟨C₀, hC₀_pos, ρ, ⟨hρ_pos, hρ_lt⟩, hentry⟩ := exists_norm_pow_le_of_realSpectralRadius_lt hθ
  let C : ℝ := max 1 ((Fintype.card α : ℝ) * C₀)
  have hC_ge_one : (1 : ℝ) ≤ C := le_max_left _ _
  have hC_ge_prod : (Fintype.card α : ℝ) * C₀ ≤ C := le_max_right _ _
  refine ⟨C, hC_ge_one, fun k e₀ ↦ ?_⟩
  have hrhs_nn : 0 ≤ C * θ ^ k * ‖e₀‖ :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hC_ge_one) (pow_nonneg hθ_pos.le k)) (norm_nonneg e₀)
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hρk_le : ρ ^ k ≤ θ ^ k := pow_le_pow_left₀ hρ_pos.le hρ_lt.le k
  calc |((M ^ k) *ᵥ e₀) i|
      = |∑ j : α, (M ^ k) i j * e₀ j| := rfl
    _ ≤ ∑ j : α, |(M ^ k) i j * e₀ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : α, |(M ^ k) i j| * |e₀ j| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ _j : α, (C₀ * θ ^ k) * ‖e₀‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : |(M ^ k) i j| ≤ C₀ * θ ^ k :=
          (hentry k i j).trans (mul_le_mul_of_nonneg_left hρk_le hC₀_pos.le)
        have h2 : |e₀ j| ≤ ‖e₀‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm e₀ j
        exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₀_pos.le (pow_nonneg hθ_pos.le k))
    _ = ((Fintype.card α : ℝ) * C₀) * θ ^ k * ‖e₀‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ C * θ ^ k * ‖e₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge_prod (pow_nonneg hθ_pos.le k)) (norm_nonneg e₀)

private lemma exists_horizon_of_pow_mulVec_bound {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} {C θ ε : ℝ} (hC : 1 ≤ C) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hbound : ∀ (k : ℕ) (e₀ : α → ℝ), ‖(M ^ k) *ᵥ e₀‖ ≤ C * θ ^ k * ‖e₀‖)
    (hε0 : 0 < ε) :
    let T : ℝ := max 0 (Real.log (C / ε) / (-Real.log θ))
    ∀ k ≥ ⌊T⌋₊ + 1, ∀ e₀ : α → ℝ, ‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖ := by
  intro T k hk e₀
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hneglog : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hT_le_k : Real.log (C / ε) / (-Real.log θ) ≤ (k : ℝ) := by
    have h1 : Real.log (C / ε) / (-Real.log θ) ≤ T := le_max_right _ _
    have h2 : T < (⌊T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one T
    have h3 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    push_cast at h3
    linarith
  have hmul : Real.log (C / ε) ≤ (k : ℝ) * (-Real.log θ) :=
    (div_le_iff₀ hneglog).mp hT_le_k
  have hlog_inv : Real.log (C / ε) = -Real.log (ε / C) := by
    have hinv : (C / ε)⁻¹ = ε / C := inv_div C ε
    rw [← hinv, Real.log_inv, neg_neg]
  have hlog_pow : Real.log (θ ^ k) ≤ Real.log (ε / C) := by
    have hp := Real.log_pow θ k
    linarith
  have hpow_le : θ ^ k ≤ ε / C :=
    (Real.log_le_log_iff (pow_pos hθ0 k) (div_pos hε0 hC_pos)).mp hlog_pow
  have hCθ_le : C * θ ^ k ≤ ε := by
    calc C * θ ^ k ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hpow_le hC_pos.le
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  calc ‖(M ^ k) *ᵥ e₀‖
      ≤ C * θ ^ k * ‖e₀‖ := hbound k e₀
    _ ≤ ε * ‖e₀‖ := mul_le_mul_of_nonneg_right hCθ_le (norm_nonneg e₀)

private lemma nonempty_convergenceSet_of_isSchurStable {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSchurStable) {ε : ℝ} (hε : 0 < ε) :
    {K : ℕ | ∀ k ≥ K, ∀ e₀ : α → ℝ, ‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖}.Nonempty := by
  have hρ_lt1 : realSpectralRadius M < 1 :=
    (isSchurStable_iff_realSpectralRadius_lt_one M).mp hM
  let θ : ℝ := (realSpectralRadius M + 1) / 2
  have hρ_nn : 0 ≤ realSpectralRadius M := realSpectralRadius_nonneg M
  have hθ0 : 0 < θ := by
    dsimp [θ]
    linarith
  have hθ1 : θ < 1 := by
    dsimp [θ]
    linarith
  have hρ_lt_θ : realSpectralRadius M < θ := by
    dsimp [θ]
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_pow_mulVec_norm_le_of_realSpectralRadius_lt hρ_lt_θ
  exact ⟨_, exists_horizon_of_pow_mulVec_bound hC hθ0 hθ1 hbound hε⟩

/-- Every step `k ≥ matrixConvergenceTime M ε` achieves `‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖` for any
Schur-stable matrix `M` and accuracy `0 < ε`. -/
theorem norm_pow_mulVec_le_of_matrixConvergenceTime_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSchurStable) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : matrixConvergenceTime M ε ≤ k) (e₀ : α → ℝ) :
    ‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖ :=
  Nat.sInf_mem (nonempty_convergenceSet_of_isSchurStable hM hε) k hk e₀

/-- Exact minimal-horizon characterization of `matrixConvergenceTime M ε`. -/
theorem matrixConvergenceTime_le_iff {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSchurStable) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    matrixConvergenceTime M ε ≤ K ↔
      ∀ k ≥ K, ∀ e₀ : α → ℝ, ‖(M ^ k) *ᵥ e₀‖ ≤ ε * ‖e₀‖ := by
  refine ⟨fun hle k hk e₀ ↦
      norm_pow_mulVec_le_of_matrixConvergenceTime_le hM hε (hle.trans hk) e₀,
    fun hmem ↦ Nat.sInf_le hmem⟩

end OperationalConvergenceTime

/-! ### 2. Spectral-Radius Lower Bound, Gelfand Upper Bound, and Asymptotic Limit -/

section SpectralRadiusRateBounds

/-- **Worst-case initial-state lower bound**: on any nonempty finite index type `α`, for every
matrix `M : Matrix α α ℝ` and every step `k : ℕ`, there exists a nonzero real vector `e₀ : α → ℝ`
such that `realSpectralRadius M ^ k * ‖e₀‖ ≤ ‖(M ^ k) *ᵥ e₀‖`. -/
theorem exists_vec_norm_pow_mulVec_ge_realSpectralRadius_pow {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] (M : Matrix α α ℝ) (k : ℕ) :
    ∃ e₀ : α → ℝ, e₀ ≠ 0 ∧ realSpectralRadius M ^ k * ‖e₀‖ ≤ ‖(M ^ k) *ᵥ e₀‖ := by
  let _ : NormedRing (Matrix α α ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix α α ℂ) := Matrix.linftyOpNormedAlgebra
  let Mℂ : Matrix α α ℂ := M.map Complex.ofRealHom
  have hspec_ne : (spectrum ℂ Mℂ).Nonempty := by
    have hdeg : Mℂ.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic Mℂ).ne_zero,
        Matrix.charpoly_natDegree_eq_dim]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    obtain ⟨μ₀, hμ₀⟩ := IsAlgClosed.exists_root Mℂ.charpoly hdeg
    exact ⟨μ₀, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₀⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hspec_ne
  have hρ_eq : realSpectralRadius M = ‖μ‖ := by
    rw [realSpectralRadius_def, ← hμ_eq, ENNReal.coe_toReal, coe_nnNorm]
  obtain ⟨v, hv_ne, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
  have hpow_eig : ((M ^ k).map Complex.ofRealHom) *ᵥ v = (μ ^ k) • v := by
    induction k with
    | zero => simp
    | succ m ihm =>
      have hmap : ∀ r : ℕ, (M ^ r).map Complex.ofRealHom = Mℂ ^ r :=
        fun r ↦ map_pow (RingHom.mapMatrix Complex.ofRealHom) M r
      rw [hmap (m + 1), pow_succ', ← Matrix.mulVec_mulVec, ← hmap m, ihm,
        Matrix.mulVec_smul, heig, smul_smul, ← pow_succ]
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : α ↦ ‖v i‖) Finset.univ_nonempty
  have hvi₀_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    apply hv_ne
    ext j
    exact norm_le_zero_iff.mp ((hi₀_max j (Finset.mem_univ j)).trans (not_lt.mp hle))
  have hrow_ge : realSpectralRadius M ^ k ≤ ∑ j : α, |(M ^ k) i₀ j| := by
    have hi := congrFun hpow_eig i₀
    have h1 : ‖μ ^ k * v i₀‖ = ‖∑ j : α, ((M ^ k) i₀ j : ℂ) * v j‖ := by
      simpa [Matrix.mulVec, dotProduct] using congrArg norm hi.symm
    rw [norm_mul, norm_pow, ← hρ_eq] at h1
    have h2 : realSpectralRadius M ^ k * ‖v i₀‖ ≤ (∑ j : α, |(M ^ k) i₀ j|) * ‖v i₀‖ := by
      rw [h1]
      calc ‖∑ j : α, ((M ^ k) i₀ j : ℂ) * v j‖
          ≤ ∑ j : α, ‖((M ^ k) i₀ j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j : α, |(M ^ k) i₀ j| * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ j : α, |(M ^ k) i₀ j| * ‖v i₀‖ :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j : α, |(M ^ k) i₀ j|) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
    exact le_of_mul_le_mul_right h2 hvi₀_pos
  let e₀ : α → ℝ := fun j ↦ if 0 ≤ (M ^ k) i₀ j then 1 else -1
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have he₀_abs : ∀ j : α, |e₀ j| = 1 := fun j ↦ by
    dsimp [e₀]
    split_ifs
    · norm_num
    · norm_num
  have he₀_norm : ‖e₀‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
      rw [Real.norm_eq_abs, he₀_abs j]
    · have h := norm_le_pi_norm e₀ a₀
      rwa [Real.norm_eq_abs, he₀_abs a₀] at h
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have hmul_abs : ∀ j : α, (M ^ k) i₀ j * e₀ j = |(M ^ k) i₀ j| := fun j ↦ by
    dsimp [e₀]
    split_ifs with hnn
    · rw [mul_one, abs_of_nonneg hnn]
    · push Not at hnn
      rw [mul_neg, mul_one, abs_of_neg hnn]
  have hcoord : ((M ^ k) *ᵥ e₀) i₀ = ∑ j : α, |(M ^ k) i₀ j| := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ hmul_abs j
  have hsum_nn : 0 ≤ ∑ j : α, |(M ^ k) i₀ j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨e₀, he₀_ne, ?_⟩
  rw [he₀_norm, mul_one]
  calc realSpectralRadius M ^ k
      ≤ ∑ j : α, |(M ^ k) i₀ j| := hrow_ge
    _ = |((M ^ k) *ᵥ e₀) i₀| := by rw [hcoord, abs_of_nonneg hsum_nn]
    _ ≤ ‖(M ^ k) *ᵥ e₀‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm ((M ^ k) *ᵥ e₀) i₀

/-- Elementary spectral-gap sandwich `ρ / (1 - ρ) ≤ 1 / (-log ρ) ≤ 1 / (1 - ρ)` for `0 < ρ < 1`. -/
theorem asymptoticConvergenceRate_bounds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ρ / (1 - ρ) ≤ 1 / (-Real.log ρ) ∧ 1 / (-Real.log ρ) ≤ 1 / (1 - ρ) := by
  have hneglog_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hsub_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine ⟨?_, ?_⟩
  · have h1 : 1 - ρ⁻¹ ≤ Real.log ρ := Real.one_sub_inv_le_log_of_pos hρ0
    have h2 : -Real.log ρ ≤ (1 - ρ) / ρ := by
      have hrew : (1 - ρ) / ρ = -(1 - ρ⁻¹) := by
        field_simp [hρ0.ne']
        ring
      linarith
    calc ρ / (1 - ρ) = 1 / ((1 - ρ) / ρ) := by field_simp [hρ0.ne', hsub_pos.ne']
      _ ≤ 1 / (-Real.log ρ) :=
          div_le_div_of_nonneg_left zero_le_one hneglog_pos h2
  · have hle : 1 - ρ ≤ -Real.log ρ := by linarith [Real.log_le_sub_one_of_pos hρ0]
    exact div_le_div_of_nonneg_left zero_le_one hsub_pos hle

/-- **Unconditional `Ω(1 / (1 - ρ))` lower bound on `matrixConvergenceTime` (Lemma 2)**:
for any Schur-stable matrix `M` with `0 < realSpectralRadius M` and any `0 < ε < 1`,
`ρ * (log(1 / ε) / (1 - ρ)) ≤ log(1 / ε) / (-log ρ) ≤ matrixConvergenceTime M ε`, where
`ρ = realSpectralRadius M`. -/
theorem matrixConvergenceTime_lower_bound {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : Matrix α α ℝ} (hρ0 : 0 < realSpectralRadius M) (hM : M.IsSchurStable)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    realSpectralRadius M * (Real.log (1 / ε) / (1 - realSpectralRadius M)) ≤
      Real.log (1 / ε) / (-Real.log (realSpectralRadius M)) ∧
    Real.log (1 / ε) / (-Real.log (realSpectralRadius M)) ≤
      (matrixConvergenceTime M ε : ℝ) := by
  let ρ : ℝ := realSpectralRadius M
  have hρ1 : ρ < 1 := (isSchurStable_iff_realSpectralRadius_lt_one M).mp hM
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
  have hneglog_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  refine ⟨?_, ?_⟩
  · have hrate := (asymptoticConvergenceRate_bounds hρ0 hρ1).1
    have hmul := mul_le_mul_of_nonneg_left hrate hlog_pos.le
    calc ρ * (Real.log (1 / ε) / (1 - ρ))
        = Real.log (1 / ε) * (ρ / (1 - ρ)) := by ring
      _ ≤ Real.log (1 / ε) * (1 / (-Real.log ρ)) := hmul
      _ = Real.log (1 / ε) / (-Real.log ρ) := by ring
  · let K : ℕ := matrixConvergenceTime M ε
    obtain ⟨e₀, he₀_ne, hlow⟩ := exists_vec_norm_pow_mulVec_ge_realSpectralRadius_pow M K
    have hup := norm_pow_mulVec_le_of_matrixConvergenceTime_le hM hε0 le_rfl e₀
    have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
    have hpow_le : ρ ^ K ≤ ε := le_of_mul_le_mul_right (hlow.trans hup) he₀_pos
    have hlog_le : Real.log (ρ ^ K) ≤ Real.log ε :=
      (Real.log_le_log_iff (pow_pos hρ0 K) hε0).mpr hpow_le
    have hlog_pow : Real.log (ρ ^ K) = (K : ℝ) * Real.log ρ := Real.log_pow ρ K
    have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have hmul_ge : Real.log (1 / ε) ≤ (K : ℝ) * (-Real.log ρ) := by linarith
    exact (div_le_iff₀ hneglog_pos).mpr hmul_ge

/-- **Unconditional `O(1 / (1 - ρ))` upper bound on `matrixConvergenceTime` (Lemma 2)**:
for any Schur-stable matrix `M`, there exists a constant `C ≥ 1` (depending only on `M`) such that
for all `0 < ε < 1`, `(matrixConvergenceTime M ε : ℝ) ≤ 2 * log(C / ε) / (1 - ρ) + 1`, where
`ρ = realSpectralRadius M`. -/
theorem matrixConvergenceTime_upper_bound {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSchurStable) :
    ∃ C ≥ (1 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 →
      (matrixConvergenceTime M ε : ℝ) ≤
        2 * Real.log (C / ε) / (1 - realSpectralRadius M) + 1 := by
  let ρ : ℝ := realSpectralRadius M
  have hρ_nn : 0 ≤ ρ := realSpectralRadius_nonneg M
  have hρ1 : ρ < 1 := (isSchurStable_iff_realSpectralRadius_lt_one M).mp hM
  let θ : ℝ := (ρ + 1) / 2
  have hθ0 : 0 < θ := by
    dsimp [θ]
    linarith
  have hθ1 : θ < 1 := by
    dsimp [θ]
    linarith
  have hρ_lt_θ : realSpectralRadius M < θ := by
    dsimp [θ, ρ]
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_pow_mulVec_norm_le_of_realSpectralRadius_lt hρ_lt_θ
  refine ⟨C, hC, fun ε hε0 hε1 ↦ ?_⟩
  have h1_lt : 1 < C / ε := (one_lt_div hε0).mpr (hε1.trans_le hC)
  have hlog_pos : 0 < Real.log (C / ε) := Real.log_pos h1_lt
  have hneglog : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  let T₀ : ℝ := Real.log (C / ε) / (-Real.log θ)
  have hT₀_pos : 0 < T₀ := div_pos hlog_pos hneglog
  have hmem := exists_horizon_of_pow_mulVec_bound hC hθ0 hθ1 hbound hε0
  have hmax_eq : max 0 T₀ = T₀ := max_eq_right hT₀_pos.le
  have hK_le : matrixConvergenceTime M ε ≤ ⌊max 0 T₀⌋₊ + 1 :=
    (matrixConvergenceTime_le_iff hM hε0 _).mpr hmem
  have hfloor_le : ((⌊T₀⌋₊ + 1 : ℕ) : ℝ) ≤ T₀ + 1 := by
    push_cast
    linarith [Nat.floor_le hT₀_pos.le]
  have hsub_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have hle_neglog : 1 - θ ≤ -Real.log θ := by linarith [Real.log_le_sub_one_of_pos hθ0]
  have hT₀_le : T₀ ≤ 2 * Real.log (C / ε) / (1 - ρ) := by
    have h1 : T₀ ≤ Real.log (C / ε) / (1 - θ) :=
      div_le_div_of_nonneg_left hlog_pos.le hsub_pos hle_neglog
    have h2 : 1 - θ = (1 - ρ) / 2 := by
      dsimp [θ]
      ring
    have hsub_ρ : (1 - ρ) ≠ 0 := (sub_pos.mpr hρ1).ne'
    have h3 : Real.log (C / ε) / ((1 - ρ) / 2) = 2 * Real.log (C / ε) / (1 - ρ) := by
      field_simp [hsub_ρ]
    rwa [h2, h3] at h1
  have hcast_le : (matrixConvergenceTime M ε : ℝ) ≤ ((⌊T₀⌋₊ + 1 : ℕ) : ℝ) := by
    rw [← hmax_eq]
    exact Nat.cast_le.mpr hK_le
  linarith

/-- **Exact Ghaderi–Srikant asymptotic convergence-time limit (Lemma 2)**: for any
Schur-stable matrix `M` on a nonempty finite index type with `0 < realSpectralRadius M`,
`(matrixConvergenceTime M ε : ℝ) / log(1 / ε) → 1 / (-log(realSpectralRadius M))` as `ε → 0⁺`. -/
theorem tendsto_matrixConvergenceTime_div_log {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {M : Matrix α α ℝ} (hρ0 : 0 < realSpectralRadius M) (hM : M.IsSchurStable) :
    Tendsto (fun ε : ℝ ↦ (matrixConvergenceTime M ε : ℝ) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (1 / (-Real.log (realSpectralRadius M)))) := by
  let ρ : ℝ := realSpectralRadius M
  have hρ1 : ρ < 1 := (isSchurStable_iff_realSpectralRadius_lt_one M).mp hM
  let negLog : ℝ := -Real.log ρ
  have hnegLog_pos : 0 < negLog := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  let L : ℝ := 1 / negLog
  rw [Metric.tendsto_nhds]
  intro δ hδ_pos
  let denom : ℝ := 1 + (δ / 2) * negLog
  have hdenom_pos : 0 < denom := by
    dsimp [denom]
    positivity
  have h1_lt_denom : 1 < denom := by
    dsimp [denom]
    linarith [mul_pos (half_pos hδ_pos) hnegLog_pos]
  let m : ℝ := negLog / denom
  have hm_pos : 0 < m := div_pos hnegLog_pos hdenom_pos
  have hm_lt : m < negLog := div_lt_self hnegLog_pos h1_lt_denom
  have hinv_m : 1 / m = L + δ / 2 := by
    dsimp [m, denom, L]
    field_simp [hnegLog_pos.ne', hdenom_pos.ne']
  let θ : ℝ := Real.exp (-m)
  have hθ0 : 0 < θ := Real.exp_pos (-m)
  have hθ1 : θ < 1 := by
    dsimp [θ]
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hm_pos)
  have hρ_lt_θ : realSpectralRadius M < θ := by
    have hlog_lt : Real.log ρ < -m := by
      dsimp [negLog] at hm_lt
      linarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_log hρ0] at hexp
  have hneglog_θ : -Real.log θ = m := by
    dsimp [θ]
    rw [Real.log_exp, neg_neg]
  obtain ⟨C, hC, hbound⟩ := exists_pow_mulVec_norm_le_of_realSpectralRadius_lt hρ_lt_θ
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC
  let A_const : ℝ := Real.log C / m + 1
  have hA_pos : 0 < A_const := by
    dsimp [A_const]
    positivity
  let ε_bar : ℝ := min 1 (Real.exp (-(2 * A_const / δ)))
  have hε_bar_pos : 0 < ε_bar := lt_min zero_lt_one (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhdsGT hε_bar_pos] with ε hε_mem
  have hε0 : 0 < ε := hε_mem.1
  have hε1 : ε < 1 := hε_mem.2.trans_le (min_le_left _ _)
  have hε_exp : ε < Real.exp (-(2 * A_const / δ)) := hε_mem.2.trans_le (min_le_right _ _)
  have hlog_eps_pos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
  have hlow_K := (matrixConvergenceTime_lower_bound hρ0 hM hε0 hε1).2
  have hlow_div : L ≤ (matrixConvergenceTime M ε : ℝ) / Real.log (1 / ε) := by
    have hdiv := div_le_div_of_nonneg_right hlow_K hlog_eps_pos.le
    have hsimp : (Real.log (1 / ε) / negLog) / Real.log (1 / ε) = L := by
      dsimp [L]
      field_simp [hlog_eps_pos.ne', hnegLog_pos.ne']
    rwa [hsimp] at hdiv
  have h1_lt_Cε : 1 < C / ε := (one_lt_div hε0).mpr (hε1.trans_le hC)
  let T₀ : ℝ := Real.log (C / ε) / (-Real.log θ)
  have hT₀_pos : 0 < T₀ := div_pos (Real.log_pos h1_lt_Cε) (hneglog_θ.symm ▸ hm_pos)
  have hmem := exists_horizon_of_pow_mulVec_bound hC hθ0 hθ1 hbound hε0
  have hK_le : matrixConvergenceTime M ε ≤ ⌊max 0 T₀⌋₊ + 1 :=
    (matrixConvergenceTime_le_iff hM hε0 _).mpr hmem
  have hmax_eq : max 0 T₀ = T₀ := max_eq_right hT₀_pos.le
  have hK_real_le : (matrixConvergenceTime M ε : ℝ) ≤ T₀ + 1 := by
    have h1 : (matrixConvergenceTime M ε : ℝ) ≤ ((⌊T₀⌋₊ + 1 : ℕ) : ℝ) := by
      rw [← hmax_eq]
      exact Nat.cast_le.mpr hK_le
    have h2 : ((⌊T₀⌋₊ + 1 : ℕ) : ℝ) ≤ T₀ + 1 := by
      push_cast
      linarith [Nat.floor_le hT₀_pos.le]
    exact h1.trans h2
  have hT₀_split : T₀ + 1 = Real.log (1 / ε) * (1 / m) + A_const := by
    dsimp [T₀, A_const]
    rw [hneglog_θ]
    have hlog_div : Real.log (C / ε) = Real.log C + Real.log (1 / ε) := by
      rw [Real.log_div hC_pos.ne' hε0.ne', one_div, Real.log_inv, sub_eq_add_neg]
    rw [hlog_div]
    field_simp [hm_pos.ne']
    ring
  have hlog_eps_gt : 2 * A_const / δ < Real.log (1 / ε) := by
    have hinv_gt : Real.exp (2 * A_const / δ) < 1 / ε := by
      have h1 : (Real.exp (-(2 * A_const / δ)))⁻¹ = Real.exp (2 * A_const / δ) := by
        rw [← Real.exp_neg, neg_neg]
      rw [one_div, ← h1]
      exact inv_strictAnti₀ hε0 hε_exp
    have hlog := Real.log_lt_log (Real.exp_pos _) hinv_gt
    rwa [Real.log_exp] at hlog
  have htail_lt : A_const / Real.log (1 / ε) < δ / 2 := by
    rw [div_lt_iff₀ hlog_eps_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hlog_eps_gt
    linarith
  have hup_div : (matrixConvergenceTime M ε : ℝ) / Real.log (1 / ε) < L + δ := by
    have hdiv := div_le_div_of_nonneg_right (hK_real_le.trans_eq hT₀_split) hlog_eps_pos.le
    have hsplit :
        (Real.log (1 / ε) * (1 / m) + A_const) / Real.log (1 / ε) =
          1 / m + A_const / Real.log (1 / ε) := by
      field_simp [hlog_eps_pos.ne']
    rw [hsplit, hinv_m] at hdiv
    linarith
  change dist ((matrixConvergenceTime M ε : ℝ) / Real.log (1 / ε)) L < δ
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlow_div, hδ_pos], by linarith only [hup_div]⟩

end SpectralRadiusRateBounds

/-! ### 3. Estimator Error Trajectories and Convergence-Time Order (Lemma 2 & Eq. (17)) -/

section EstimatorConvergenceRate

/-- **Uniform-delay asymptotic convergence rate (Eq. (17), `dist_delay12.tex:L314-316`)**:
under uniform link delays `∀ i j, τ i j = τBar` with `0 < N` and `0 < n`, the spectral-gap
convergence rate `1 - realSpectralRadius (closedLoopDelayMatrix P A C K τ τBar)` equals
`1 - realSpectralRadius (delayFreeClosedLoopMatrix P (A ^ (τBar + 1)) C K) ^ (1 / (τBar + 1))`. -/
theorem closedLoopDelayMatrix_uniform_convergenceRate {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j = τBar) :
    1 - realSpectralRadius (closedLoopDelayMatrix P A C K τ τBar) =
      1 - realSpectralRadius (delayFreeClosedLoopMatrix P (A ^ (τBar + 1)) C K) ^
        ((1 : ℝ) / ((τBar : ℝ) + 1)) := by
  rw [spectralRadius_closedLoopDelayMatrix_of_uniform hN hn P A C K hτ]

/-- **Multi-step noiseless delayed error trajectory (Eq. (12))**: for any initial horizon
`k₀ ≥ τBar`, iterating Eqs. (5)–(6) propagates the augmented estimation error according to
`e (k₀ + m) = (closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar ^ m) *ᵥ e k₀`. -/
theorem augError_pow_noiseless {N n : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : BoundedDelay τ τBar)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t : ℕ, x (t + 1) = A *ᵥ x t)
    (xHat : ℕ → Fin N → Fin n → ℝ) {k₀ : ℕ} (hk₀ : τBar ≤ k₀)
    (hpost : ∀ t ≥ k₀, ∀ i : Fin N, xHat (t + 1) i =
      localPosteriorUpdate C (K i) i (localAprioriUpdate P A τ τBar xHat (t + 1) i)
        (fun r ↦ (obsDiagMatrix C *ᵥ (fun p : Fin N × Fin n ↦ x (t + 1) p.2)) (i, r)))
    (m : ℕ) :
    let e : ℕ → Fin (τBar + 1) × (Fin N × Fin n) → ℝ := fun t ↦
      stackWindow τBar (fun s p ↦ x s p.2) t -
        stackWindow τBar (fun s p ↦ xHat s p.1 p.2) t
    e (k₀ + m) = (closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar ^ m) *ᵥ e k₀ := by
  intro e
  induction m with
  | zero => simp
  | succ m ihm =>
    have hstep : e (k₀ + m + 1) =
        closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar *ᵥ e (k₀ + m) :=
      augError_step_noiseless hP A C K hτ x hx xHat (hk₀.trans (Nat.le_add_right k₀ m))
        (hpost (k₀ + m) (Nat.le_add_right k₀ m))
    rw [← Nat.add_assoc, hstep, ihm, pow_succ', ← Matrix.mulVec_mulVec]

/-- **Multi-step noiseless delay-free error trajectory (Eq. (14))**: when all link
delays vanish (`τ = 0`, `τBar = 0`), the estimation error satisfies
`e m = (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K) ^ m) *ᵥ e 0` for all `m : ℕ`. -/
theorem delayFreeError_pow_noiseless {N n : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (K : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t : ℕ, x (t + 1) = A *ᵥ x t)
    (xHat : ℕ → Fin N → Fin n → ℝ)
    (hpost : ∀ t : ℕ, ∀ i : Fin N, xHat (t + 1) i =
      localPosteriorUpdate C (K i) i (localAprioriUpdate P A (fun _ _ ↦ 0) 0 xHat (t + 1) i)
        (fun r ↦ (obsDiagMatrix C *ᵥ (fun p : Fin N × Fin n ↦ x (t + 1) p.2)) (i, r)))
    (m : ℕ) :
    let e : ℕ → Fin N × Fin n → ℝ := fun t p ↦ x t p.2 - xHat t p.1 p.2
    e m = (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K) ^ m) *ᵥ e 0 := by
  intro e
  induction m with
  | zero => simp
  | succ m ihm =>
    have hstep : e (m + 1) = delayFreeClosedLoopMatrix P A C (gainDiagMatrix K) *ᵥ e m :=
      delayFreeError_step_noiseless hP A C K x hx xHat m (hpost m)
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ihm, hstep]

/-- **Delayed estimator `Θ(1 / (1 - ρ(\underline{\widehat{A}})))` convergence-time theorem
(Lemma 2)**: when `M_cl = closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar`
is Schur stable (`0 < N`, `0 < n`) with `0 < realSpectralRadius M_cl`, every noiseless trajectory
of Eqs. (5)–(6) satisfies `‖e (k₀ + m)‖ ≤ ε * ‖e k₀‖` for all
`m ≥ matrixConvergenceTime M_cl ε` (`0 < ε`), and `matrixConvergenceTime M_cl ε` obeys both
non-asymptotic `Ω(log(1 / ε) / (1 - ρ))` and `O(log(C / ε) / (1 - ρ))` bounds. -/
theorem closedLoopDelayMatrix_convergenceTime_theta {N n τBar : ℕ} (hN : 0 < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin N → Fin N → ℕ)
    (hρ0 : 0 < realSpectralRadius (closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar))
    (hstab : (closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar).IsSchurStable) :
    let M_cl := closedLoopDelayMatrix P A C (gainDiagMatrix K) τ τBar
    let ρ := realSpectralRadius M_cl
    (∀ ε > 0, ∀ m ≥ matrixConvergenceTime M_cl ε,
      ∀ e₀ : Fin (τBar + 1) × (Fin N × Fin n) → ℝ, ‖(M_cl ^ m) *ᵥ e₀‖ ≤ ε * ‖e₀‖) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ρ * (Real.log (1 / ε) / (1 - ρ)) ≤ (matrixConvergenceTime M_cl ε : ℝ)) ∧
    (∃ C_up ≥ (1 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 →
      (matrixConvergenceTime M_cl ε : ℝ) ≤ 2 * Real.log (C_up / ε) / (1 - ρ) + 1) := by
  have _ : Nonempty (Fin (τBar + 1) × (Fin N × Fin n)) := ⟨(0, ⟨0, hN⟩, ⟨0, hn⟩)⟩
  refine ⟨fun ε hε m hm e₀ ↦ norm_pow_mulVec_le_of_matrixConvergenceTime_le hstab hε hm e₀,
    fun ε hε0 hε1 ↦ ?_,
    matrixConvergenceTime_upper_bound hstab⟩
  have hb := matrixConvergenceTime_lower_bound hρ0 hstab hε0 hε1
  exact hb.1.trans hb.2

/-- **Delay-free estimator `Θ(1 / (1 - ρ(\widehat{A})))` convergence-time theorem
(Lemma 2)**: when `M_0 = delayFreeClosedLoopMatrix P A C (gainDiagMatrix K)`
is Schur stable (`0 < N`, `0 < n`) with `0 < realSpectralRadius M_0`, every noiseless trajectory
satisfies `‖e m‖ ≤ ε * ‖e 0‖` for all `m ≥ matrixConvergenceTime M_0 ε` (`0 < ε`), and
`matrixConvergenceTime M_0 ε` obeys both non-asymptotic `Ω(log(1 / ε) / (1 - ρ))` and
`O(log(C / ε) / (1 - ρ))` bounds. -/
theorem delayFreeClosedLoopMatrix_convergenceTime_theta {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (P : Matrix (Fin N) (Fin N) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin N) (Fin n) ℝ) (K : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hρ0 : 0 < realSpectralRadius (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K)))
    (hstab : (delayFreeClosedLoopMatrix P A C (gainDiagMatrix K)).IsSchurStable) :
    let M_0 := delayFreeClosedLoopMatrix P A C (gainDiagMatrix K)
    let ρ := realSpectralRadius M_0
    (∀ ε > 0, ∀ m ≥ matrixConvergenceTime M_0 ε,
      ∀ e₀ : Fin N × Fin n → ℝ, ‖(M_0 ^ m) *ᵥ e₀‖ ≤ ε * ‖e₀‖) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ρ * (Real.log (1 / ε) / (1 - ρ)) ≤ (matrixConvergenceTime M_0 ε : ℝ)) ∧
    (∃ C_up ≥ (1 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 →
      (matrixConvergenceTime M_0 ε : ℝ) ≤ 2 * Real.log (C_up / ε) / (1 - ρ) + 1) := by
  have _ : Nonempty (Fin N × Fin n) := ⟨(⟨0, hN⟩, ⟨0, hn⟩)⟩
  refine ⟨fun ε hε m hm e₀ ↦ norm_pow_mulVec_le_of_matrixConvergenceTime_le hstab hε hm e₀,
    fun ε hε0 hε1 ↦ ?_,
    matrixConvergenceTime_upper_bound hstab⟩
  have hb := matrixConvergenceTime_lower_bound hρ0 hstab hε0 hε1
  exact hb.1.trans hb.2

end EstimatorConvergenceRate

end Papers.arxiv_2104_00394
