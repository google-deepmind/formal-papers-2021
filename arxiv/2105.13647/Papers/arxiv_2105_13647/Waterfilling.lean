module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.SvdReduction

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Waterfilling Capacity Characterization and Baseband Optimality

This module formalizes the waterfilling spectral efficiency optimality of Section III.A
(Eqs. (6)–(8), problems `(P1)`–`(P3)`) from `arXiv:2105.13647v5`.

## Main declarations

- `spectralEfficiency_le_waterfillingRate_of_svd`, `exists_waterfilling_level`,
  `waterfillingRate_le_waterfillingPower`: SVD/log-majorization converse, existence of the
  waterfilling Lagrange level `η > 0`, and KKT optimality of `waterfillingPower`.
- `maxSpectralEfficiency_eq_waterfilling`, `maxSpectralEfficiency_eq_waterfillingPower_of_level`,
  `maxSpectralEfficiency_eq_zero_of_singularValues_eq_zero`,
  `maxSpectralEfficiency_eq_zero_of_Ptx_eq_zero`,
  `maxSpectralEfficiency_eq_of_singularValues_eq`,
  `maxSpectralEfficiency_le_of_singularValues_le`, `abs_maxSpectralEfficiency_sub_le`:
  singular-value characterization `R_max(H)` (Eq. (7)), monotonicity, and Lipschitz continuity.
- `hybridSpectralEfficiency_le_maxSpectralEfficiency`,
  `hybridSpectralEfficiency_optBaseband_eq_maxSpectralEfficiency`: exact optimality of the
  SVD/waterfilling baseband solution for `(P2)` under semi-unitary analog beamformers
  (Eqs. (6)–(8)).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Part 1: Convexity and Waterfilling Set Helpers -/

private theorem convexOn_logb_one_add_exp_sq_div {σSq : ℝ} (hσ : 0 < σSq) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.logb 2 (1 + (Real.exp t) ^ 2 / σSq)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfun : (fun t : ℝ ↦ Real.logb 2 (1 + (Real.exp t) ^ 2 / σSq)) =
      fun t ↦ (Real.log 2)⁻¹ * Real.log (1 + σSq⁻¹ * Real.exp (2 * t)) := by
    ext t
    rw [Real.logb, div_eq_inv_mul, ← Real.exp_nat_mul, Nat.cast_ofNat, div_eq_inv_mul]
  rw [hfun]
  refine ConvexOn.smul (inv_nonneg.mpr hlog2.le) ?_
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + σSq⁻¹ * Real.exp (2 * t))
  have hpos : ∀ t : ℝ, 0 < 1 + σSq⁻¹ * Real.exp (2 * t) := fun t ↦ by
    have : 0 < σSq⁻¹ * Real.exp (2 * t) := mul_pos (inv_pos.mpr hσ) (Real.exp_pos _)
    linarith
  have hderiv : ∀ t : ℝ, HasDerivAt g (2 - 2 / (1 + σSq⁻¹ * Real.exp (2 * t))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      have h := (hasDerivAt_id' t).const_smul (2 : ℝ)
      simp only [smul_eq_mul, mul_one] at h
      exact h
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t h1
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + σSq⁻¹ * Real.exp (2 * x))
        (σSq⁻¹ * (Real.exp (2 * t) * 2)) t := by
      have h := (hexp.const_smul σSq⁻¹).const_add (1 : ℝ)
      simp only [smul_eq_mul] at h
      exact h
    have h3 := (Real.hasDerivAt_log (hpos t).ne').comp t h2
    have h3' : HasDerivAt g ((1 + σSq⁻¹ * Real.exp (2 * t))⁻¹ *
        (σSq⁻¹ * (Real.exp (2 * t) * 2))) t := by
      exact h3
    refine h3'.congr_deriv ?_
    have hne : 1 + σSq⁻¹ * Real.exp (2 * t) ≠ 0 := (hpos t).ne'
    field_simp [hne]
    ring
  refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hderiv t).differentiableAt) ?_
  intro a b hab
  rw [(hderiv a).deriv, (hderiv b).deriv]
  have hle : 1 + σSq⁻¹ * Real.exp (2 * a) ≤ 1 + σSq⁻¹ * Real.exp (2 * b) := by
    gcongr
  have hdiv : 2 / (1 + σSq⁻¹ * Real.exp (2 * b)) ≤ 2 / (1 + σSq⁻¹ * Real.exp (2 * a)) :=
    div_le_div_of_nonneg_left (by norm_num) (hpos a) hle
  linarith

private lemma waterfillingRate_le_upper {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (H : Matrix m n ℂ)
    {p : Fin Ns → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) (hsum : ∑ ℓ, p ℓ ≤ Ptx) :
    waterfillingRate σSq Ns H p ≤
      ∑ ℓ : Fin Ns, Real.logb 2 (1 + Ptx / σSq * (singularValueOf H ℓ) ^ 2) := by
  rw [waterfillingRate_def]
  refine Finset.sum_le_sum fun ℓ _ ↦ Real.logb_le_logb_of_le (by norm_num) ?_ ?_
  · have : 0 ≤ p ℓ / σSq * (singularValueOf H ℓ) ^ 2 :=
      mul_nonneg (div_nonneg (hp ℓ) hσ.le) (sq_nonneg _)
    linarith
  · have hp_le : p ℓ ≤ Ptx :=
      (Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ ℓ)).trans hsum
    gcongr

private lemma waterfillingSet_nonempty {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Ns : ℕ) (σSq : ℝ) {Ptx : ℝ} (hP : 0 ≤ Ptx) (H : Matrix m n ℂ) :
    { r : ℝ | ∃ p : Fin Ns → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Ptx ∧
      r = waterfillingRate σSq Ns H p }.Nonempty :=
  ⟨0, fun _ ↦ 0, fun _ ↦ le_refl 0, by simpa using hP, by simp [waterfillingRate_def]⟩

private lemma waterfillingSet_bddAbove {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (H : Matrix m n ℂ) :
    BddAbove { r : ℝ | ∃ p : Fin Ns → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Ptx ∧
      r = waterfillingRate σSq Ns H p } := by
  refine ⟨∑ ℓ : Fin Ns, Real.logb 2 (1 + Ptx / σSq * (singularValueOf H ℓ) ^ 2), ?_⟩
  rintro r ⟨p, hp, hsum, rfl⟩
  exact waterfillingRate_le_upper hσ H hp hsum

/-! ### Part 2: Waterfilling Converse, Existence, KKT Optimality, Monotonicity & Continuity -/

/-- Waterfilling converse (Section III.A, Eqs. (6)–(7)): for any noise variance `0 < σSq`,
full-column-rank combiner `W` (`(Wᴴ * W).PosDef`), and precoder `F`, there exists a nonnegative
power allocation `p` with `∑ ℓ, p ℓ = ‖F‖_F^2` whose parallel-stream rate bounds
`spectralEfficiency σSq H W F` from above. -/
theorem spectralEfficiency_le_waterfillingRate_of_svd {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Ns : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (H : Matrix m n ℂ)
    {W : Matrix m (Fin Ns) ℂ} (hW : (Wᴴ * W).PosDef) (F : Matrix n (Fin Ns) ℂ) :
    ∃ p : Fin Ns → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ = frobeniusNormSq F ∧
      spectralEfficiency σSq H W F ≤ waterfillingRate σSq Ns H p := by
  classical
  obtain ⟨Q, d, hd, hWW⟩ := hW.exists_unitary_mul_diagonal_mul_conjTranspose
  let Qm : Matrix (Fin Ns) (Fin Ns) ℂ := Q
  have hQ1 : Qmᴴ * Qm = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQ2 : Qm * Qmᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp Q.2
  let S : Matrix (Fin Ns) (Fin Ns) ℂ :=
    Qm * Matrix.diagonal (fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)) * Qmᴴ
  let Sinv : Matrix (Fin Ns) (Fin Ns) ℂ :=
    Qm * Matrix.diagonal (fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ)) * Qmᴴ
  have hS_herm : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  have hS_Sinv : S * Sinv = 1 := by
    calc S * Sinv = Qm * (Matrix.diagonal (fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ)) *
          (Qmᴴ * Qm) * Matrix.diagonal (fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ))) * Qmᴴ := by
            simp only [S, Sinv, Matrix.mul_assoc]
      _ = Qm * (1 : Matrix (Fin Ns) (Fin Ns) ℂ) * Qmᴴ := by
            rw [hQ1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs
            · rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne',
                Complex.ofReal_one]
            · rfl
      _ = 1 := by rw [Matrix.mul_one, hQ2]
  have hSinv_S : Sinv * S = 1 := by
    calc Sinv * S = Qm * (Matrix.diagonal (fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ)) *
          (Qmᴴ * Qm) * Matrix.diagonal (fun i ↦ (((Real.sqrt (d i))⁻¹ : ℝ) : ℂ))) * Qmᴴ := by
            simp only [S, Sinv, Matrix.mul_assoc]
      _ = Qm * (1 : Matrix (Fin Ns) (Fin Ns) ℂ) * Qmᴴ := by
            rw [hQ1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs
            · rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne',
                Complex.ofReal_one]
            · rfl
      _ = 1 := by rw [Matrix.mul_one, hQ2]
  have hSinv_sq : Sinv * Sinv = Wᴴ * W := by
    calc Sinv * Sinv = Qm * (Matrix.diagonal (fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ)) *
          (Qmᴴ * Qm) * Matrix.diagonal (fun i ↦ ((Real.sqrt (d i) : ℝ) : ℂ))) * Qmᴴ := by
            simp only [Sinv, Matrix.mul_assoc]
      _ = Qm * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Qmᴴ := by
            rw [hQ1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            simp only [Matrix.diagonal_apply]
            split_ifs
            · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i).le]
            · rfl
      _ = Wᴴ * W := hWW.symm
  have hinv_smul : ((σSq : ℂ) • (Wᴴ * W))⁻¹ = ((σSq : ℂ)⁻¹) • (S * S) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ.ne'), one_smul, ← hSinv_sq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Sinv S, hSinv_S, Matrix.one_mul, hSinv_S]
  let G : Matrix m (Fin Ns) ℂ := W * S
  have hG : Gᴴ * G = 1 := by
    calc Gᴴ * G = Sᴴ * (Wᴴ * W) * S := by
            simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = S * (Sinv * Sinv) * S := by rw [hS_herm, hSinv_sq]
      _ = (S * Sinv) * (Sinv * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_Sinv, hSinv_S, Matrix.mul_one]
  let A : Matrix (Fin Ns) (Fin Ns) ℂ := Wᴴ * H * F
  let M : Matrix (Fin Ns) (Fin Ns) ℂ := Gᴴ * H * F
  have hM_eq : M = S * A := by
    simp only [M, G, A, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc]
  have hM_conj : Mᴴ = Aᴴ * S := by
    rw [hM_eq, Matrix.conjTranspose_mul, hS_herm]
  have hdet_eq : (1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ * (A * Aᴴ)).det =
      (1 + ((σSq : ℂ)⁻¹) • (M * Mᴴ)).det := by
    have hconj : Sinv * (1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ * (A * Aᴴ)) * S =
        1 + ((σSq : ℂ)⁻¹) • (M * Mᴴ) := by
      rw [hinv_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSinv_S,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hM_conj, hM_eq]
      congr 2
      calc Sinv * (S * S * (A * Aᴴ)) * S
          = (Sinv * S) * S * (A * Aᴴ) * S := by simp only [Matrix.mul_assoc]
        _ = S * A * (Aᴴ * S) := by rw [hSinv_S, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have hdet1 : Sinv.det * S.det = 1 := by rw [← Matrix.det_mul, hSinv_S, Matrix.det_one]
    calc (1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ * (A * Aᴴ)).det
        = (Sinv.det * S.det) * (1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ * (A * Aᴴ)).det := by
            rw [hdet1, one_mul]
      _ = Sinv.det * (1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ * (A * Aᴴ)).det * S.det := by ring
      _ = (Sinv * (1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ * (A * Aᴴ)) * S).det := by
            rw [← Matrix.det_mul, ← Matrix.det_mul]
      _ = (1 + ((σSq : ℂ)⁻¹) • (M * Mᴴ)).det := by rw [hconj]
  have hSE_eq : spectralEfficiency σSq H W F =
      ∑ ℓ : Fin Ns, Real.logb 2 (1 + (singularValueOf M ℓ) ^ 2 / σSq) := by
    rw [spectralEfficiency_def]
    change Real.logb 2 ((1 + ((σSq : ℂ) • (Wᴴ * W))⁻¹ * (A * Aᴴ)).det).re = _
    rw [hdet_eq, det_one_add_inv_smul_mul_conjTranspose, Complex.ofReal_re]
    rw [Real.logb, Real.log_prod (fun ℓ _ ↦ by
      have : 0 ≤ (singularValueOf M ℓ) ^ 2 / σSq := div_nonneg (sq_nonneg _) hσ.le
      linarith)]
    rw [Finset.sum_div]; rfl
  have hM_le_HF : ∀ ℓ : Fin Ns, singularValueOf M ℓ ≤ singularValueOf (H * F) ℓ := by
    intro ℓ
    rw [singularValueOf_def, singularValueOf_def]
    have hcomp : Matrix.toEuclideanLin M =
        Matrix.toEuclideanLin Gᴴ ∘ₗ Matrix.toEuclideanLin (H * F) := by
      have : M = Gᴴ * (H * F) := by simp only [M, Matrix.mul_assoc]
      rw [this, toEuclideanLin_mul]
    rw [hcomp]
    simpa [one_mul] using
      LinearMap.singularValues_comp_le (Matrix.toEuclideanLin Gᴴ)
        (Matrix.toEuclideanLin (H * F)) (norm_toEuclideanLin_conjTranspose_le hG) ℓ
  have hstep1 : ∑ ℓ : Fin Ns, Real.logb 2 (1 + (singularValueOf M ℓ) ^ 2 / σSq) ≤
      ∑ ℓ : Fin Ns, Real.logb 2 (1 + (singularValueOf (H * F) ℓ) ^ 2 / σSq) := by
    refine Finset.sum_le_sum fun ℓ _ ↦ Real.logb_le_logb_of_le (by norm_num) ?_ ?_
    · have : 0 ≤ (singularValueOf M ℓ) ^ 2 / σSq := div_nonneg (sq_nonneg _) hσ.le
      linarith
    · gcongr
      · exact singularValueOf_nonneg M ℓ
      · exact hM_le_HF ℓ
  let Sclm : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  let Tclm : EuclideanSpace ℂ (Fin Ns) →L[ℂ] EuclideanSpace ℂ n :=
    (Matrix.toEuclideanLin F).toContinuousLinearMap
  have hST_eq : (Sclm ∘L Tclm : EuclideanSpace ℂ (Fin Ns) →ₗ[ℂ] EuclideanSpace ℂ m) =
      Matrix.toEuclideanLin (H * F) := by
    rw [toEuclideanLin_mul]; rfl
  have hlogmaj : TauCeti.IsLogMajorizedBy
      (fun ℓ : Fin Ns ↦ singularValueOf (H * F) ℓ)
      (fun ℓ : Fin Ns ↦ singularValueOf H ℓ * singularValueOf F ℓ) := by
    have h := ContinuousLinearMap.isLogMajorizedBy_singularValue_comp Sclm Tclm Ns
    convert h using 1
    · ext ℓ
      rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues, hST_eq,
        singularValueOf_def]
    · ext ℓ
      rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
        ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
        singularValueOf_def, singularValueOf_def]
      rfl
  let ψ : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + x ^ 2 / σSq)
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
    intro x hx y hy hxy
    refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
    · have : 0 ≤ x ^ 2 / σSq := div_nonneg (sq_nonneg _) hσ.le
      linarith
    · gcongr
  have hstep2 := hlogmaj.sum_map_le hψ_mono (convexOn_logb_one_add_exp_sq_div hσ)
  refine ⟨fun ℓ ↦ (singularValueOf F ℓ) ^ 2, fun ℓ ↦ sq_nonneg _,
    sum_sq_singularValueOf_eq_frobeniusNormSq F, ?_⟩
  rw [hSE_eq]
  refine hstep1.trans (hstep2.trans_eq ?_)
  rw [waterfillingRate_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only [ψ]
  congr 2
  ring

/-- Existence of the waterfilling Lagrange multiplier `η > 0` (Section III.A):
whenever `0 < σSq`, `0 < Ptx`, and at least one of the first `Ns` singular values of `H` is
nonzero, there exists `η > 0` such that `∑ ℓ : Fin Ns, waterfillingPower σSq η (σ_ℓ(H)) = Ptx`. -/
theorem exists_waterfilling_level {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 < Ptx) {H : Matrix m n ℂ}
    (hH : ∃ ℓ : Fin Ns, singularValueOf H ℓ ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∑ ℓ : Fin Ns, waterfillingPower σSq η (singularValueOf H ℓ) = Ptx := by
  let f : ℝ → ℝ := fun μ ↦
    ∑ ℓ : Fin Ns, if singularValueOf H ℓ = 0 then 0
      else max (μ - σSq / (singularValueOf H ℓ) ^ 2) 0
  have hf_cont : Continuous f := by
    refine continuous_finsetSum Finset.univ fun ℓ _ ↦ ?_
    by_cases h0 : singularValueOf H ℓ = 0
    · simp [h0, continuous_const]
    · simp only [h0, ↓reduceIte]
      exact (continuous_id.sub continuous_const).max continuous_const
  have hf_zero : f 0 = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    split_ifs with h0
    · rfl
    · apply max_eq_right
      have : 0 < σSq / (singularValueOf H ℓ) ^ 2 :=
        div_pos hσ (sq_pos_of_ne_zero h0)
      linarith
  obtain ⟨ℓ₀, hℓ₀⟩ := hH
  let μ_hi : ℝ := Ptx + σSq / (singularValueOf H ℓ₀) ^ 2
  have hμ_hi_pos : 0 < μ_hi := add_pos hP (div_pos hσ (sq_pos_of_ne_zero hℓ₀))
  have hf_hi : Ptx ≤ f μ_hi := by
    have hnonneg : ∀ ℓ ∈ (Finset.univ : Finset (Fin Ns)),
        0 ≤ (if singularValueOf H ℓ = 0 then (0 : ℝ)
          else max (μ_hi - σSq / (singularValueOf H ℓ) ^ 2) 0) := by
      intro ℓ _; split_ifs <;> [exact le_refl 0; exact le_max_right _ _]
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ ℓ₀)
    simp only [hℓ₀, ↓reduceIte, μ_hi, add_sub_cancel_right, max_eq_left hP.le] at hle
    exact hle
  have hmem : Ptx ∈ Set.Icc (f 0) (f μ_hi) := ⟨hf_zero.symm ▸ hP.le, hf_hi⟩
  obtain ⟨μ, hμ_Icc, hμ_eq⟩ :=
    intermediate_value_Icc hμ_hi_pos.le hf_cont.continuousOn hmem
  have hμ_pos : 0 < μ := by
    rcases eq_or_lt_of_le hμ_Icc.1 with rfl | hlt
    · linarith [hf_zero, hμ_eq]
    · exact hlt
  refine ⟨μ⁻¹, inv_pos.mpr hμ_pos, ?_⟩
  simpa [f, waterfillingPower_def, inv_inv] using hμ_eq

/-- KKT optimality of the waterfilling power allocation (Section III.A):
for `0 < σSq` and `0 < η`, the waterfilling allocation `p ℓ = waterfillingPower σSq η (σ_ℓ(H))`
maximizes `waterfillingRate σSq Ns H q` over all nonnegative allocations `q` with
`∑ ℓ, q ℓ ≤ ∑ ℓ, p ℓ`. -/
theorem waterfillingRate_le_waterfillingPower {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Ns : ℕ} {σSq η : ℝ} (hσ : 0 < σSq) (hη : 0 < η) (H : Matrix m n ℂ)
    {q : Fin Ns → ℝ} (hq : ∀ ℓ, 0 ≤ q ℓ)
    (hsum : ∑ ℓ : Fin Ns, q ℓ ≤ ∑ ℓ : Fin Ns, waterfillingPower σSq η (singularValueOf H ℓ)) :
    waterfillingRate σSq Ns H q ≤
      waterfillingRate σSq Ns H (fun ℓ ↦ waterfillingPower σSq η (singularValueOf H ℓ)) := by
  let p : Fin Ns → ℝ := fun ℓ ↦ waterfillingPower σSq η (singularValueOf H ℓ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [waterfillingRate_def, waterfillingRate_def]
  simp only [Real.logb, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have hterm : ∀ ℓ : Fin Ns,
      Real.log (1 + q ℓ / σSq * (singularValueOf H ℓ) ^ 2) -
        Real.log (1 + p ℓ / σSq * (singularValueOf H ℓ) ^ 2) ≤
      η * (q ℓ - p ℓ) := by
    intro ℓ
    set s := singularValueOf H ℓ
    by_cases hs : s = 0
    · have hp0 : p ℓ = 0 := by
        dsimp only [p, s] at hs ⊢
        simp [waterfillingPower_def, hs]
      rw [hs, hp0]
      simp only [zero_pow two_ne_zero, mul_zero, add_zero, sub_self, sub_zero]
      exact mul_nonneg hη.le (hq ℓ)
    · set a : ℝ := s ^ 2 / σSq
      have ha : 0 < a := div_pos (sq_pos_of_ne_zero hs) hσ
      have hq_rew : q ℓ / σSq * s ^ 2 = q ℓ * a := by simp only [a]; ring
      have hp_rew : p ℓ / σSq * s ^ 2 = p ℓ * a := by simp only [a]; ring
      rw [hq_rew, hp_rew]
      have hp_nonneg : 0 ≤ p ℓ := waterfillingPower_nonneg σSq η s
      have h1q : 0 < 1 + q ℓ * a := by nlinarith [hq ℓ]
      have h1p : 0 < 1 + p ℓ * a := by nlinarith
      have hlog_le : Real.log (1 + q ℓ * a) - Real.log (1 + p ℓ * a) ≤
          (q ℓ - p ℓ) * (a / (1 + p ℓ * a)) := by
        rw [← Real.log_div h1q.ne' h1p.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos h1q h1p)).trans_eq ?_
        field_simp [h1p.ne']
        ring
      have hp_val : p ℓ = max (η⁻¹ - a⁻¹) 0 := by
        have hs' : singularValueOf H (ℓ : ℕ) ≠ 0 := hs
        dsimp only [p]
        rw [waterfillingPower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs']
        simp only [a, s, inv_div]
      refine hlog_le.trans ?_
      by_cases hact : 0 ≤ η⁻¹ - a⁻¹
      · have hpeq : p ℓ = η⁻¹ - a⁻¹ := hp_val.trans (max_eq_left hact)
        have hratio : a / (1 + p ℓ * a) = η := by
          rw [hpeq]
          have h1pa : 1 + (η⁻¹ - a⁻¹) * a = a * η⁻¹ := by
            field_simp [ha.ne']
            ring
          rw [h1pa]
          field_simp [ha.ne', hη.ne']
        rw [hratio, mul_comm]
      · push Not at hact
        have hpeq : p ℓ = 0 := hp_val.trans (max_eq_right hact.le)
        have ha_le_η : a ≤ η := ((inv_lt_inv₀ hη ha).mp (sub_neg.mp hact)).le
        rw [hpeq, zero_mul, add_zero, div_one, sub_zero, mul_comm]
        exact mul_le_mul_of_nonneg_right ha_le_η (hq ℓ)
  have hsum_le := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hterm ℓ
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_le
  have hrhs : η * (∑ ℓ : Fin Ns, q ℓ - ∑ ℓ : Fin Ns, p ℓ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr hsum)
  linarith

/-- Characterization of `maxSpectralEfficiency` as the supremum of `waterfillingRate` over feasible
power allocations (Eq. (7)). -/
theorem maxSpectralEfficiency_eq_waterfilling {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hm : Ns ≤ Fintype.card m) (hn : Ns ≤ Fintype.card n) (H : Matrix m n ℂ) :
    maxSpectralEfficiency σSq Ptx Ns H =
      sSup { r : ℝ | ∃ p : Fin Ns → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Ptx ∧
        r = waterfillingRate σSq Ns H p } := by
  classical
  let S_SE := { r : ℝ | ∃ (W : Matrix m (Fin Ns) ℂ) (F : Matrix n (Fin Ns) ℂ),
    (Wᴴ * W).PosDef ∧ frobeniusNormSq F ≤ Ptx ∧ r = spectralEfficiency σSq H W F }
  let S_WF := { r : ℝ | ∃ p : Fin Ns → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Ptx ∧
    r = waterfillingRate σSq Ns H p }
  obtain ⟨U, V, hU1, _, hV1, _, hH⟩ := exists_matrix_svd H
  have hWF_ne : S_WF.Nonempty := waterfillingSet_nonempty Ns σSq hP H
  have hWF_bdd : BddAbove S_WF := waterfillingSet_bddAbove hσ H
  have hsub : S_WF ⊆ S_SE := by
    rintro r ⟨p, hp, hsum, rfl⟩
    have hsvd := spectralEfficiency_svd_eq_waterfillingRate hσ hm hn hU1 hV1 hH hp
    refine ⟨optBasebandCombiner U hm, optBasebandPrecoder V hn p, hsvd.1, ?_, hsvd.2.symm⟩
    rw [optBasebandPrecoder_def,
      frobeniusNormSq_svd_precoder (isSemiUnitary_svdTruncCols hV1 (Fin.castLEEmb hn)) hp]
    exact hsum
  have hSE_ne : S_SE.Nonempty := hWF_ne.mono hsub
  have hSE_bdd : BddAbove S_SE := by
    obtain ⟨B, hB⟩ := hWF_bdd
    refine ⟨B, ?_⟩
    rintro r ⟨W, F, hW, hF, rfl⟩
    obtain ⟨p, hp, hsum, hle⟩ := spectralEfficiency_le_waterfillingRate_of_svd hσ H hW F
    exact hle.trans (hB ⟨p, hp, hsum.le.trans hF, rfl⟩)
  rw [maxSpectralEfficiency_def]
  change sSup S_SE = sSup S_WF
  refine le_antisymm ?_ (csSup_le_csSup hSE_bdd hWF_ne hsub)
  refine csSup_le hSE_ne ?_
  rintro r ⟨W, F, hW, hF, rfl⟩
  obtain ⟨p, hp, hsum, hle⟩ := spectralEfficiency_le_waterfillingRate_of_svd hσ H hW F
  exact hle.trans (le_csSup hWF_bdd ⟨p, hp, hsum.le.trans hF, rfl⟩)

/-- Exact attainment of `maxSpectralEfficiency` by the waterfilling power allocation when
`0 < Ptx` and at least one of the first `Ns` singular values of `H` is nonzero (Eq. (7)). -/
theorem maxSpectralEfficiency_eq_waterfillingPower_of_level {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Ns : ℕ} {σSq Ptx η : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hη : 0 < η) (hm : Ns ≤ Fintype.card m) (hn : Ns ≤ Fintype.card n) (H : Matrix m n ℂ)
    (hsum : ∑ ℓ : Fin Ns, waterfillingPower σSq η (singularValueOf H ℓ) = Ptx) :
    maxSpectralEfficiency σSq Ptx Ns H =
      waterfillingRate σSq Ns H (fun ℓ ↦ waterfillingPower σSq η (singularValueOf H ℓ)) := by
  rw [maxSpectralEfficiency_eq_waterfilling hσ hP hm hn H]
  let p : Fin Ns → ℝ := fun ℓ ↦ waterfillingPower σSq η (singularValueOf H ℓ)
  let S_WF := { r : ℝ | ∃ q : Fin Ns → ℝ, (∀ ℓ, 0 ≤ q ℓ) ∧ ∑ ℓ, q ℓ ≤ Ptx ∧
    r = waterfillingRate σSq Ns H q }
  have hp_mem : waterfillingRate σSq Ns H p ∈ S_WF :=
    ⟨p, fun ℓ ↦ waterfillingPower_nonneg σSq η _, hsum.le, rfl⟩
  have htop : ∀ r ∈ S_WF, r ≤ waterfillingRate σSq Ns H p := by
    rintro r ⟨q, hq, hqsum, rfl⟩
    exact waterfillingRate_le_waterfillingPower hσ hη H hq (hqsum.trans_eq hsum.symm)
  exact le_antisymm (csSup_le ⟨_, hp_mem⟩ htop) (le_csSup ⟨_, htop⟩ hp_mem)

/-- When all top `Ns` singular values vanish, `maxSpectralEfficiency σSq Ptx Ns H = 0`. -/
theorem maxSpectralEfficiency_eq_zero_of_singularValues_eq_zero {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq)
    (hP : 0 ≤ Ptx) (hm : Ns ≤ Fintype.card m) (hn : Ns ≤ Fintype.card n) {H : Matrix m n ℂ}
    (hH : ∀ ℓ : Fin Ns, singularValueOf H ℓ = 0) :
    maxSpectralEfficiency σSq Ptx Ns H = 0 := by
  rw [maxSpectralEfficiency_eq_waterfilling hσ hP hm hn H]
  have hset : { r : ℝ | ∃ p : Fin Ns → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Ptx ∧
      r = waterfillingRate σSq Ns H p } = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, _, _, rfl⟩
      rw [waterfillingRate_def]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      simp [hH ℓ]
    · rintro rfl
      refine ⟨fun _ ↦ 0, fun _ ↦ le_refl 0, by simpa using hP, ?_⟩
      simp [waterfillingRate_def]
  rw [hset, csSup_singleton]

/-- When the transmit power budget is zero (`Ptx = 0`), `maxSpectralEfficiency σSq 0 Ns H = 0`. -/
theorem maxSpectralEfficiency_eq_zero_of_Ptx_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {Ns : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (hm : Ns ≤ Fintype.card m) (hn : Ns ≤ Fintype.card n) (H : Matrix m n ℂ) :
    maxSpectralEfficiency σSq 0 Ns H = 0 := by
  classical
  rw [maxSpectralEfficiency_eq_waterfilling hσ (le_refl 0) hm hn H]
  have hset : { r : ℝ | ∃ p : Fin Ns → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ 0 ∧
      r = waterfillingRate σSq Ns H p } = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, hsum, rfl⟩
      have hp0 : ∀ ℓ : Fin Ns, p ℓ = 0 := fun ℓ ↦
        le_antisymm ((Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ ℓ)).trans hsum) (hp ℓ)
      rw [waterfillingRate_def]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      simp [hp0 ℓ]
    · rintro rfl
      exact ⟨fun _ ↦ 0, fun _ ↦ le_refl 0, by simp, by simp [waterfillingRate_def]⟩
  rw [hset, csSup_singleton]

/-- `maxSpectralEfficiency` depends only on the top `Ns` singular values of the channel
(Section III.A, Eq. (7)). -/
theorem maxSpectralEfficiency_eq_of_singularValues_eq {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hm₁ : Ns ≤ Fintype.card m₁) (hn₁ : Ns ≤ Fintype.card n₁)
    (hm₂ : Ns ≤ Fintype.card m₂) (hn₂ : Ns ≤ Fintype.card n₂)
    {H₁ : Matrix m₁ n₁ ℂ} {H₂ : Matrix m₂ n₂ ℂ}
    (hsv : ∀ ℓ : Fin Ns, singularValueOf H₁ ℓ = singularValueOf H₂ ℓ) :
    maxSpectralEfficiency σSq Ptx Ns H₁ = maxSpectralEfficiency σSq Ptx Ns H₂ := by
  rw [maxSpectralEfficiency_eq_waterfilling hσ hP hm₁ hn₁ H₁,
    maxSpectralEfficiency_eq_waterfilling hσ hP hm₂ hn₂ H₂]
  have hrate : ∀ p : Fin Ns → ℝ, waterfillingRate σSq Ns H₁ p = waterfillingRate σSq Ns H₂ p := by
    intro p
    rw [waterfillingRate_def, waterfillingRate_def]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hsv ℓ]
  simp only [hrate]

/-- Monotonicity of `maxSpectralEfficiency` in the top `Ns` singular values. -/
theorem maxSpectralEfficiency_le_of_singularValues_le {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hm₁ : Ns ≤ Fintype.card m₁) (hn₁ : Ns ≤ Fintype.card n₁)
    (hm₂ : Ns ≤ Fintype.card m₂) (hn₂ : Ns ≤ Fintype.card n₂)
    {H₁ : Matrix m₁ n₁ ℂ} {H₂ : Matrix m₂ n₂ ℂ}
    (hsv : ∀ ℓ : Fin Ns, singularValueOf H₁ ℓ ≤ singularValueOf H₂ ℓ) :
    maxSpectralEfficiency σSq Ptx Ns H₁ ≤ maxSpectralEfficiency σSq Ptx Ns H₂ := by
  rw [maxSpectralEfficiency_eq_waterfilling hσ hP hm₁ hn₁ H₁,
    maxSpectralEfficiency_eq_waterfilling hσ hP hm₂ hn₂ H₂]
  refine csSup_le (waterfillingSet_nonempty Ns σSq hP H₁) ?_
  rintro r ⟨p, hp, hsum, rfl⟩
  have hle : waterfillingRate σSq Ns H₁ p ≤ waterfillingRate σSq Ns H₂ p := by
    rw [waterfillingRate_def, waterfillingRate_def]
    refine Finset.sum_le_sum fun ℓ _ ↦ Real.logb_le_logb_of_le (by norm_num) ?_ ?_
    · have : 0 ≤ p ℓ / σSq * (singularValueOf H₁ ℓ) ^ 2 :=
        mul_nonneg (div_nonneg (hp ℓ) hσ.le) (sq_nonneg _)
      linarith
    · gcongr
      · exact div_nonneg (hp ℓ) hσ.le
      · exact singularValueOf_nonneg H₁ ℓ
      · exact hsv ℓ
  exact hle.trans (le_csSup (waterfillingSet_bddAbove hσ H₂) ⟨p, hp, hsum, rfl⟩)

private theorem abs_log_one_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (1 + x) - Real.log (1 + y)| ≤ |x - y| := by
  have hside : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a → Real.log (1 + a) - Real.log (1 + b) ≤ a - b := by
    intro a b hb hba
    have h1a : 0 < 1 + a := by linarith
    have h1b : 0 < 1 + b := by linarith
    rw [← Real.log_div h1a.ne' h1b.ne']
    calc Real.log ((1 + a) / (1 + b))
        ≤ (1 + a) / (1 + b) - 1 := Real.log_le_sub_one_of_pos (div_pos h1a h1b)
      _ = (a - b) / (1 + b) := by field_simp [h1b.ne']; ring
      _ ≤ (a - b) / 1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hba) one_pos (by linarith)
      _ = a - b := div_one _
  rcases le_total y x with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hside hy hle
  · rw [abs_sub_comm (Real.log (1 + x)), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hside hx hle

private theorem abs_maxSpectralEfficiency_sub_le_aux {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hm₁ : Ns ≤ Fintype.card m₁) (hn₁ : Ns ≤ Fintype.card n₁)
    (hm₂ : Ns ≤ Fintype.card m₂) (hn₂ : Ns ≤ Fintype.card n₂)
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    maxSpectralEfficiency σSq Ptx Ns A - maxSpectralEfficiency σSq Ptx Ns B ≤
      Ptx / (σSq * Real.log 2) *
        ∑ ℓ : Fin Ns, |(singularValueOf A ℓ) ^ 2 - (singularValueOf B ℓ) ^ 2| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [maxSpectralEfficiency_eq_waterfilling hσ hP hm₁ hn₁ A,
    maxSpectralEfficiency_eq_waterfilling hσ hP hm₂ hn₂ B, sub_le_iff_le_add]
  refine csSup_le (waterfillingSet_nonempty Ns σSq hP A) ?_
  rintro r ⟨p, hp, hsum, rfl⟩
  have hdiff : waterfillingRate σSq Ns A p - waterfillingRate σSq Ns B p ≤
      Ptx / (σSq * Real.log 2) *
        ∑ ℓ : Fin Ns, |(singularValueOf A ℓ) ^ 2 - (singularValueOf B ℓ) ^ 2| := by
    rw [waterfillingRate_def, waterfillingRate_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hp_le : p ℓ ≤ Ptx :=
      (Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ ℓ)).trans hsum
    have hx : 0 ≤ p ℓ / σSq * (singularValueOf A ℓ) ^ 2 :=
      mul_nonneg (div_nonneg (hp ℓ) hσ.le) (sq_nonneg _)
    have hy : 0 ≤ p ℓ / σSq * (singularValueOf B ℓ) ^ 2 :=
      mul_nonneg (div_nonneg (hp ℓ) hσ.le) (sq_nonneg _)
    calc Real.logb 2 (1 + p ℓ / σSq * (singularValueOf A ℓ) ^ 2) -
          Real.logb 2 (1 + p ℓ / σSq * (singularValueOf B ℓ) ^ 2)
        = (Real.log (1 + p ℓ / σSq * (singularValueOf A ℓ) ^ 2) -
            Real.log (1 + p ℓ / σSq * (singularValueOf B ℓ) ^ 2)) / Real.log 2 := by
            rw [Real.logb, Real.logb, sub_div]
      _ ≤ |Real.log (1 + p ℓ / σSq * (singularValueOf A ℓ) ^ 2) -
            Real.log (1 + p ℓ / σSq * (singularValueOf B ℓ) ^ 2)| / Real.log 2 :=
            div_le_div_of_nonneg_right (le_abs_self _) hlog2.le
      _ ≤ |p ℓ / σSq * (singularValueOf A ℓ) ^ 2 -
            p ℓ / σSq * (singularValueOf B ℓ) ^ 2| / Real.log 2 :=
            div_le_div_of_nonneg_right (abs_log_one_add_sub_le hx hy) hlog2.le
      _ = (p ℓ / (σSq * Real.log 2)) *
            |(singularValueOf A ℓ) ^ 2 - (singularValueOf B ℓ) ^ 2| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (hp ℓ) hσ.le)]
            ring
      _ ≤ (Ptx / (σSq * Real.log 2)) *
            |(singularValueOf A ℓ) ^ 2 - (singularValueOf B ℓ) ^ 2| := by gcongr
  have hB_le : waterfillingRate σSq Ns B p ≤
      sSup { r : ℝ | ∃ p : Fin Ns → ℝ, (∀ ℓ, 0 ≤ p ℓ) ∧ ∑ ℓ, p ℓ ≤ Ptx ∧
        r = waterfillingRate σSq Ns B p } :=
    le_csSup (waterfillingSet_bddAbove hσ B) ⟨p, hp, hsum, rfl⟩
  linarith

/-- Explicit Lipschitz continuity bound for `maxSpectralEfficiency` with respect to squared
singular values:
`|R_max(H₁) - R_max(H₂)| ≤ (Ptx / (σSq * log 2)) * ∑_{ℓ < Ns} |σ_ℓ(H₁)^2 - σ_ℓ(H₂)^2|`. -/
theorem abs_maxSpectralEfficiency_sub_le {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    {Ns : ℕ} {σSq Ptx : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx)
    (hm₁ : Ns ≤ Fintype.card m₁) (hn₁ : Ns ≤ Fintype.card n₁)
    (hm₂ : Ns ≤ Fintype.card m₂) (hn₂ : Ns ≤ Fintype.card n₂)
    (H₁ : Matrix m₁ n₁ ℂ) (H₂ : Matrix m₂ n₂ ℂ) :
    |maxSpectralEfficiency σSq Ptx Ns H₁ - maxSpectralEfficiency σSq Ptx Ns H₂| ≤
      Ptx / (σSq * Real.log 2) *
        ∑ ℓ : Fin Ns, |(singularValueOf H₁ ℓ) ^ 2 - (singularValueOf H₂ ℓ) ^ 2| := by
  rw [abs_le]
  refine ⟨?_, abs_maxSpectralEfficiency_sub_le_aux hσ hP hm₁ hn₁ hm₂ hn₂ H₁ H₂⟩
  have hsym := abs_maxSpectralEfficiency_sub_le_aux hσ hP hm₂ hn₂ hm₁ hn₁ H₂ H₁
  have habs_eq : ∑ ℓ : Fin Ns, |(singularValueOf H₂ ℓ) ^ 2 - (singularValueOf H₁ ℓ) ^ 2| =
      ∑ ℓ : Fin Ns, |(singularValueOf H₁ ℓ) ^ 2 - (singularValueOf H₂ ℓ) ^ 2| :=
    Finset.sum_congr rfl fun ℓ _ ↦ abs_sub_comm _ _
  rw [habs_eq] at hsym
  linarith

/-! ### Part 3: Optimality of `(P2)` under Semi-Unitary Analog Beamformers (Eqs. (6)–(8)) -/

/-- Upper bound for `(P2)` under semi-unitary analog beamformers: any feasible baseband pair
`(W_BB, F_BB)` achieves spectral efficiency at most `R_max(H_eff)`. -/
theorem hybridSpectralEfficiency_le_maxSpectralEfficiency {r t rRF tRF Ns : ℕ}
    {σSq Ptx : ℝ} (hσ : 0 < σSq) (H : Matrix (Fin r) (Fin t) ℂ)
    {W_RF : Matrix (Fin r) (Fin rRF) ℂ} {F_RF : Matrix (Fin t) (Fin tRF) ℂ}
    (hW_RF : IsSemiUnitary W_RF) (hF_RF : IsSemiUnitary F_RF)
    {W_BB : Matrix (Fin rRF) (Fin Ns) ℂ} {F_BB : Matrix (Fin tRF) (Fin Ns) ℂ}
    (hW_BB : (W_BBᴴ * W_BB).PosDef) (hPow : frobeniusNormSq (F_RF * F_BB) ≤ Ptx) :
    hybridSpectralEfficiency σSq H W_RF W_BB F_RF F_BB ≤
      maxSpectralEfficiency σSq Ptx Ns (effectiveChannel W_RF H F_RF) := by
  rw [hybridSpectralEfficiency_eq_of_semiUnitary σSq H hW_RF W_BB F_RF F_BB]
  rw [frobeniusNormSq_mul_of_isSemiUnitary hF_RF F_BB] at hPow
  have hWF_bdd : BddAbove { x : ℝ | ∃ (W : Matrix (Fin rRF) (Fin Ns) ℂ)
      (F : Matrix (Fin tRF) (Fin Ns) ℂ),
      (Wᴴ * W).PosDef ∧ frobeniusNormSq F ≤ Ptx ∧
      x = spectralEfficiency σSq (effectiveChannel W_RF H F_RF) W F } := by
    obtain ⟨B, hB⟩ := waterfillingSet_bddAbove hσ (effectiveChannel W_RF H F_RF)
    refine ⟨B, ?_⟩
    rintro x ⟨W, F, hW', hF', rfl⟩
    obtain ⟨p, hp, hsum, hle⟩ :=
      spectralEfficiency_le_waterfillingRate_of_svd hσ (effectiveChannel W_RF H F_RF) hW' F
    exact hle.trans (hB ⟨p, hp, hsum.le.trans hF', rfl⟩)
  rw [maxSpectralEfficiency_def]
  exact le_csSup hWF_bdd ⟨W_BB, F_BB, hW_BB, hPow, rfl⟩

/-- Exact attainment of `R_max(H_eff)` for `(P2)` by the SVD/waterfilling baseband pair
`(optBasebandCombiner U_eff, optBasebandPrecoder V_eff p⋆)` (Eqs. (6)–(8)). -/
theorem hybridSpectralEfficiency_optBaseband_eq_maxSpectralEfficiency
    {r t rRF tRF Ns : ℕ} {σSq Ptx η : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ Ptx) (hη : 0 < η)
    (hm : Ns ≤ rRF) (hn : Ns ≤ tRF) (H : Matrix (Fin r) (Fin t) ℂ)
    {W_RF : Matrix (Fin r) (Fin rRF) ℂ} {F_RF : Matrix (Fin t) (Fin tRF) ℂ}
    (hW_RF : IsSemiUnitary W_RF) (hF_RF : IsSemiUnitary F_RF)
    {U_eff : Matrix (Fin rRF) (Fin (Fintype.card (Fin rRF))) ℂ}
    {V_eff : Matrix (Fin tRF) (Fin (Fintype.card (Fin tRF))) ℂ}
    (hU : U_effᴴ * U_eff = 1) (hV : V_effᴴ * V_eff = 1)
    (hHeff : effectiveChannel W_RF H F_RF =
      U_eff * Matrix.of (fun (i : Fin (Fintype.card (Fin rRF)))
        (j : Fin (Fintype.card (Fin tRF))) ↦
        if (i : ℕ) = (j : ℕ) then
          (singularValueOf (effectiveChannel W_RF H F_RF) i : ℂ) else 0) * V_effᴴ)
    (hsum : ∑ ℓ : Fin Ns,
      waterfillingPower σSq η (singularValueOf (effectiveChannel W_RF H F_RF) ℓ) = Ptx) :
    let hm' : Ns ≤ Fintype.card (Fin rRF) := by simpa only [Fintype.card_fin] using hm
    let hn' : Ns ≤ Fintype.card (Fin tRF) := by simpa only [Fintype.card_fin] using hn
    let p : Fin Ns → ℝ :=
      fun ℓ ↦ waterfillingPower σSq η (singularValueOf (effectiveChannel W_RF H F_RF) ℓ)
    let W_BB := optBasebandCombiner U_eff hm'
    let F_BB := optBasebandPrecoder V_eff hn' p
    (W_BBᴴ * W_BB).PosDef ∧
    frobeniusNormSq (F_RF * F_BB) = Ptx ∧
    hybridSpectralEfficiency σSq H W_RF W_BB F_RF F_BB =
      maxSpectralEfficiency σSq Ptx Ns (effectiveChannel W_RF H F_RF) := by
  intro hm' hn' p W_BB F_BB
  have hsvd := spectralEfficiency_svd_eq_waterfillingRate hσ hm' hn' hU hV hHeff (p := p)
    (fun ℓ ↦ waterfillingPower_nonneg σSq η _)
  refine ⟨hsvd.1, ?_, ?_⟩
  · dsimp only [F_BB]
    rw [frobeniusNormSq_mul_of_isSemiUnitary hF_RF, optBasebandPrecoder_def,
      frobeniusNormSq_svd_precoder (isSemiUnitary_svdTruncCols hV (Fin.castLEEmb hn'))
        (p := p) (fun ℓ ↦ waterfillingPower_nonneg σSq η _)]
    exact hsum
  · rw [hybridSpectralEfficiency_eq_of_semiUnitary σSq H hW_RF, hsvd.2,
      ← maxSpectralEfficiency_eq_waterfillingPower_of_level hσ hP hη hm' hn'
        (effectiveChannel W_RF H F_RF) hsum]

end Papers.arxiv_2105_13647

end
