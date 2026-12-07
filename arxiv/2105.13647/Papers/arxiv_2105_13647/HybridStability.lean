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

public import Papers.arxiv_2105_13647.NarrowbandAnalog

import PaperLib.Analysis.Matrix.HermitianLogDet

/-!
# Hybrid Spectral Efficiency Perturbation and Loewner Stability Bounds

This module establishes the Cauchy–Schwarz Frobenius quadratic distortion bounds and Loewner
log-determinant stability bounds (Section III.D) for near-semi-unitary analog precoders and
combiners in `arXiv:2105.13647v5`.

## Main declarations

- `abs_re_trace_mul_le`, `abs_frobeniusNormSq_mul_sub_le`, `abs_re_star_dotProduct_mulVec_le`:
  Cauchy–Schwarz Frobenius quadratic perturbation bounds for near-semi-unitary analog matrices.
- `loewner_conjTranspose_mul_of_isSemiUnitary`,
  `abs_hybridSpectralEfficiency_sub_spectralEfficiency_le`: Loewner matrix monotonicity and
  log-determinant stability of `hybridSpectralEfficiency` with respect to colored combiner noise.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Cauchy–Schwarz Quadratic and Loewner Log-Determinant Stability Bounds -/

/-- Entrywise Cauchy–Schwarz bound on the real part of a matrix product trace:
`|(trace (E * Y)).re| ≤ √(‖E‖_F^2) * √(‖Y‖_F^2)`. -/
theorem abs_re_trace_mul_le {n : Type*} [Fintype n] (E Y : Matrix n n ℂ) :
    |((E * Y).trace).re| ≤ Real.sqrt (frobeniusNormSq E) * Real.sqrt (frobeniusNormSq Y) := by
  have hre : |((E * Y).trace).re| ≤ ‖(E * Y).trace‖ := Complex.abs_re_le_norm _
  have htr : (E * Y).trace = ∑ p : n × n, E p.1 p.2 * Y p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  have hnorm : ‖∑ p : n × n, E p.1 p.2 * Y p.2 p.1‖ ≤
      ∑ p : n × n, ‖E p.1 p.2‖ * ‖Y p.2 p.1‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ norm_mul _ _)
  have hcs : (∑ p : n × n, ‖E p.1 p.2‖ * ‖Y p.2 p.1‖) ^ 2 ≤
      (∑ p : n × n, ‖E p.1 p.2‖ ^ 2) * (∑ p : n × n, ‖Y p.2 p.1‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : n × n ↦ ‖E p.1 p.2‖) (fun p : n × n ↦ ‖Y p.2 p.1‖)
  have hE : ∑ p : n × n, ‖E p.1 p.2‖ ^ 2 = frobeniusNormSq E := by
    rw [Fintype.sum_prod_type, frobeniusNormSq_def]
  have hY : ∑ p : n × n, ‖Y p.2 p.1‖ ^ 2 = frobeniusNormSq Y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, frobeniusNormSq_def]
  rw [hE, hY] at hcs
  have hsqrt : ∑ p : n × n, ‖E p.1 p.2‖ * ‖Y p.2 p.1‖ ≤
      Real.sqrt (frobeniusNormSq E) * Real.sqrt (frobeniusNormSq Y) := by
    rw [← Real.sqrt_mul (frobeniusNormSq_nonneg E)]
    exact Real.le_sqrt_of_sq_le hcs
  exact hre.trans ((htr ▸ hnorm).trans hsqrt)

/-- Quadratic Frobenius norm distortion bound:
`|‖F_RF * X‖_F^2 - ‖X‖_F^2| ≤ √(‖F_RFᴴ * F_RF - 1‖_F^2) * ‖X‖_F^2`. -/
theorem abs_frobeniusNormSq_mul_sub_le {t tRF s : Type*} [Fintype t] [Fintype tRF] [Fintype s]
    [DecidableEq tRF] (F_RF : Matrix t tRF ℂ) (X : Matrix tRF s ℂ) :
    |frobeniusNormSq (F_RF * X) - frobeniusNormSq X| ≤
      Real.sqrt (frobeniusNormSq (F_RFᴴ * F_RF - 1)) * frobeniusNormSq X := by
  have htr : ((frobeniusNormSq (F_RF * X) - frobeniusNormSq X : ℝ) : ℂ) =
      ((F_RFᴴ * F_RF - 1) * (X * Xᴴ)).trace := by
    rw [Complex.ofReal_sub, frobeniusNormSq_eq_trace_conjTranspose_mul,
      frobeniusNormSq_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.mul_assoc]
    have hc1 : (Xᴴ * (F_RFᴴ * (F_RF * X))).trace = ((F_RFᴴ * F_RF) * (X * Xᴴ)).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hc2 : (Xᴴ * X).trace = (X * Xᴴ).trace := Matrix.trace_mul_comm Xᴴ X
    rw [hc1, hc2]
  have hre : frobeniusNormSq (F_RF * X) - frobeniusNormSq X =
      (((F_RFᴴ * F_RF - 1) * (X * Xᴴ)).trace).re := by
    have := congrArg Complex.re htr
    simpa only [Complex.ofReal_re] using this
  have hY : Real.sqrt (frobeniusNormSq (X * Xᴴ)) ≤ frobeniusNormSq X := by
    have hmul : frobeniusNormSq (X * Xᴴ) ≤ (frobeniusNormSq X) ^ 2 := by
      calc frobeniusNormSq (X * Xᴴ) ≤ frobeniusNormSq X * frobeniusNormSq Xᴴ :=
            frobeniusNormSq_mul_le X Xᴴ
        _ = (frobeniusNormSq X) ^ 2 := by rw [frobeniusNormSq_conjTranspose, sq]
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (frobeniusNormSq_nonneg X))
  rw [hre]
  refine (abs_re_trace_mul_le (F_RFᴴ * F_RF - 1) (X * Xᴴ)).trans ?_
  exact mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _)

/-- Coordinate-vector Rayleigh perturbation bound:
`|(star x ⬝ᵥ (E *ᵥ x)).re| ≤ √(‖E‖_F^2) * vecNormSq x`. -/
theorem abs_re_star_dotProduct_mulVec_le {n : Type*} [Fintype n] (E : Matrix n n ℂ)
    (x : n → ℂ) :
    |(star x ⬝ᵥ (E *ᵥ x)).re| ≤ Real.sqrt (frobeniusNormSq E) * vecNormSq x := by
  have hre : |(star x ⬝ᵥ (E *ᵥ x)).re| ≤ ‖star x ⬝ᵥ (E *ᵥ x)‖ := Complex.abs_re_le_norm _
  have hsum : star x ⬝ᵥ (E *ᵥ x) = ∑ p : n × n, E p.1 p.2 * (star x p.1 * x p.2) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnorm : ‖∑ p : n × n, E p.1 p.2 * (star x p.1 * x p.2)‖ ≤
      ∑ p : n × n, ‖E p.1 p.2‖ * (‖x p.1‖ * ‖x p.2‖) :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
      rw [norm_mul, norm_mul, Pi.star_apply, norm_star])
  have hcs : (∑ p : n × n, ‖E p.1 p.2‖ * (‖x p.1‖ * ‖x p.2‖)) ^ 2 ≤
      (∑ p : n × n, ‖E p.1 p.2‖ ^ 2) * (∑ p : n × n, (‖x p.1‖ * ‖x p.2‖) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : n × n ↦ ‖E p.1 p.2‖) (fun p : n × n ↦ ‖x p.1‖ * ‖x p.2‖)
  have hE : ∑ p : n × n, ‖E p.1 p.2‖ ^ 2 = frobeniusNormSq E := by
    rw [Fintype.sum_prod_type, frobeniusNormSq_def]
  have hx : ∑ p : n × n, (‖x p.1‖ * ‖x p.2‖) ^ 2 = (vecNormSq x) ^ 2 := by
    rw [Fintype.sum_prod_type, vecNormSq_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hE, hx] at hcs
  have hsqrt : ∑ p : n × n, ‖E p.1 p.2‖ * (‖x p.1‖ * ‖x p.2‖) ≤
      Real.sqrt (frobeniusNormSq E) * vecNormSq x := by
    have hsq : Real.sqrt (frobeniusNormSq E) * vecNormSq x =
        Real.sqrt (frobeniusNormSq E * (vecNormSq x) ^ 2) := by
      rw [Real.sqrt_mul (frobeniusNormSq_nonneg E), Real.sqrt_sq (vecNormSq_nonneg x)]
    rw [hsq]
    exact Real.le_sqrt_of_sq_le hcs
  exact hre.trans ((hsum ▸ hnorm).trans hsqrt)

/-- Loewner two-sided sandwich and positive definiteness for `(W_RF * W_BB)ᴴ * (W_RF * W_BB)` when
`W_BBᴴ * W_BB = 1`. -/
theorem loewner_conjTranspose_mul_of_isSemiUnitary {r rRF s : Type*}
    [Fintype r] [Fintype rRF] [Finite s] [DecidableEq rRF] [DecidableEq s]
    (W_RF : Matrix r rRF ℂ) {W_BB : Matrix rRF s ℂ} (hBB : W_BBᴴ * W_BB = 1) :
    let ε := Real.sqrt (frobeniusNormSq (W_RFᴴ * W_RF - 1))
    let G := (W_RF * W_BB)ᴴ * (W_RF * W_BB)
    (G - ((1 - ε : ℝ) : ℂ) • (1 : Matrix s s ℂ)).PosSemidef ∧
    (((1 + ε : ℝ) : ℂ) • (1 : Matrix s s ℂ) - G).PosSemidef ∧
    (ε < 1 → G.PosDef) := by
  intro ε G
  have := Fintype.ofFinite s
  have hG_herm : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self (W_RF * W_BB)
  have hI_herm : ∀ c : ℝ, (((c : ℝ) : ℂ) • (1 : Matrix s s ℂ)).IsHermitian := fun c ↦
    Matrix.isHermitian_one.smul (Complex.conj_ofReal c)
  have hquad : ∀ z : s → ℂ,
      |(star z ⬝ᵥ (G *ᵥ z)).re - vecNormSq z| ≤ ε * vecNormSq z := by
    intro z
    let y : rRF → ℂ := W_BB *ᵥ z
    have hstar_y : star y = star z ᵥ* W_BBᴴ := by
      dsimp only [y]
      rw [Matrix.vecMul_conjTranspose, star_star]
    have hzy : star z ⬝ᵥ (G *ᵥ z) = star y ⬝ᵥ ((W_RFᴴ * W_RF) *ᵥ y) := by
      calc star z ⬝ᵥ (G *ᵥ z)
          = star z ⬝ᵥ ((W_BBᴴ * (W_RFᴴ * W_RF) * W_BB) *ᵥ z) := by
            simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = star z ⬝ᵥ (W_BBᴴ *ᵥ ((W_RFᴴ * W_RF) *ᵥ (W_BB *ᵥ z))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (star z ᵥ* W_BBᴴ) ⬝ᵥ ((W_RFᴴ * W_RF) *ᵥ y) :=
            Matrix.dotProduct_mulVec _ _ _
        _ = star y ⬝ᵥ ((W_RFᴴ * W_RF) *ᵥ y) := by rw [← hstar_y]
    have hy_norm : vecNormSq y = vecNormSq z := by
      rw [vecNormSq_eq_re_star_dotProduct, vecNormSq_eq_re_star_dotProduct]
      have hdot : star y ⬝ᵥ y = star z ⬝ᵥ z := by
        calc star y ⬝ᵥ y
            = (star z ᵥ* W_BBᴴ) ⬝ᵥ (W_BB *ᵥ z) := by rw [hstar_y]
          _ = star z ⬝ᵥ (W_BBᴴ *ᵥ (W_BB *ᵥ z)) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star z ⬝ᵥ ((W_BBᴴ * W_BB) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
          _ = star z ⬝ᵥ z := by rw [hBB, Matrix.one_mulVec]
      rw [hdot]
    have hdiff : (star z ⬝ᵥ (G *ᵥ z)).re - vecNormSq z =
        (star y ⬝ᵥ ((W_RFᴴ * W_RF - 1) *ᵥ y)).re := by
      rw [hzy, ← hy_norm, vecNormSq_eq_re_star_dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec,
        dotProduct_sub, Complex.sub_re]
    rw [hdiff, ← hy_norm]
    exact abs_re_star_dotProduct_mulVec_le (W_RFᴴ * W_RF - 1) y
  have hlo : (G - ((1 - ε : ℝ) : ℂ) • (1 : Matrix s s ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hG_herm.sub (hI_herm (1 - ε))) fun z ↦ ?_
    have hB := hG_herm.sub (hI_herm (1 - ε))
    rw [RCLike.nonneg_iff]
    refine ⟨?_, by simpa using hB.im_star_dotProduct_mulVec_self z⟩
    have hre : (star z ⬝ᵥ ((G - ((1 - ε : ℝ) : ℂ) • 1) *ᵥ z)).re =
        (star z ⬝ᵥ (G *ᵥ z)).re - (1 - ε) * vecNormSq z := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← vecNormSq_eq_re_star_dotProduct]
    rw [RCLike.re_to_complex, hre]
    linarith [(abs_le.mp (hquad z)).1]
  have hhi : (((1 + ε : ℝ) : ℂ) • (1 : Matrix s s ℂ) - G).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hI_herm (1 + ε)).sub hG_herm) fun z ↦ ?_
    have hB := (hI_herm (1 + ε)).sub hG_herm
    rw [RCLike.nonneg_iff]
    refine ⟨?_, by simpa using hB.im_star_dotProduct_mulVec_self z⟩
    have hre : (star z ⬝ᵥ ((((1 + ε : ℝ) : ℂ) • 1 - G) *ᵥ z)).re =
        (1 + ε) * vecNormSq z - (star z ⬝ᵥ (G *ᵥ z)).re := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← vecNormSq_eq_re_star_dotProduct]
    rw [RCLike.re_to_complex, hre]
    linarith [(abs_le.mp (hquad z)).2]
  refine ⟨hlo, hhi, fun hε ↦ ?_⟩
  have hpos_c : (0 : ℂ) < ((1 - ε : ℝ) : ℂ) :=
    RCLike.pos_iff.mpr ⟨sub_pos.mpr hε, by simp⟩
  have hpd1 : (((1 - ε : ℝ) : ℂ) • (1 : Matrix s s ℂ)).PosDef := Matrix.PosDef.one.smul hpos_c
  have hsum := hpd1.add_posSemidef hlo
  simpa only [add_sub_cancel] using hsum

private lemma ofReal_re_det_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : ((A.det.re : ℝ) : ℂ) = A.det :=
  Complex.conj_eq_iff_re.mp (by
    simpa [RCLike.star_def] using
      (Matrix.det_conjTranspose A).symm.trans (congrArg Matrix.det hA.eq))

private lemma re_det_ne_zero_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : A.det.re ≠ 0 := by
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hof : ((A.det.re : ℝ) : ℂ) = A.det := ofReal_re_det_of_isHermitian hA.isHermitian
  intro h0
  rw [h0, Complex.ofReal_zero] at hof
  exact hunit.ne_zero hof.symm

private lemma re_det_smul_posDef {Ns : ℕ} {c : ℝ}
    {A : Matrix (Fin Ns) (Fin Ns) ℂ} (hA : A.PosDef) :
    (((c : ℂ) • A).det).re = c ^ Ns * (A.det).re := by
  have hof : ((A.det.re : ℝ) : ℂ) = A.det := ofReal_re_det_of_isHermitian hA.isHermitian
  rw [Matrix.det_smul, Fintype.card_fin]
  conv_lhs => rw [← hof, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Loewner log-determinant perturbation bound comparing the colored-noise hybrid spectral
efficiency against the white-noise baseband spectral efficiency over `effectiveChannel W_RF H F_RF`
whenever `W_BBᴴ * W_BB = 1` and `√(‖W_RFᴴ W_RF - 1‖_F^2) < 1`. -/
theorem abs_hybridSpectralEfficiency_sub_spectralEfficiency_le
    {r t : Type*} [Fintype r] [Fintype t] {rRF tRF Ns : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (H : Matrix r t ℂ)
    (W_RF : Matrix r (Fin rRF) ℂ) {W_BB : Matrix (Fin rRF) (Fin Ns) ℂ}
    (hBB : W_BBᴴ * W_BB = 1)
    (F_RF : Matrix t (Fin tRF) ℂ) (F_BB : Matrix (Fin tRF) (Fin Ns) ℂ)
    (hε : Real.sqrt (frobeniusNormSq (W_RFᴴ * W_RF - 1)) < 1) :
    let ε := Real.sqrt (frobeniusNormSq (W_RFᴴ * W_RF - 1))
    |hybridSpectralEfficiency σSq H W_RF W_BB F_RF F_BB -
      spectralEfficiency σSq (effectiveChannel W_RF H F_RF) W_BB F_BB| ≤
      (Ns : ℝ) * (Real.log (1 + ε) - Real.log (1 - ε)) / Real.log 2 := by
  intro ε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have h1m : 0 < 1 - ε := sub_pos.mpr hε
  have h1p : 0 < 1 + ε := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs := loewner_conjTranspose_mul_of_isSemiUnitary W_RF hBB
  have hG_pd : ((W_RF * W_BB)ᴴ * (W_RF * W_BB)).PosDef := hs.2.2 hε
  have hσ_c : (0 : ℂ) < (σSq : ℂ) := RCLike.pos_iff.mpr ⟨hσ, by simp⟩
  let G := (W_RF * W_BB)ᴴ * (W_RF * W_BB)
  let K : Matrix (Fin Ns) (Fin Ns) ℂ := (σSq : ℂ) • G
  have hK_pd : K.PosDef := hG_pd.smul hσ_c
  let A : Matrix (Fin Ns) (Fin Ns) ℂ := W_BBᴴ * (W_RFᴴ * H * F_RF) * F_BB
  let M : Matrix (Fin Ns) (Fin Ns) ℂ := A * Aᴴ
  have hM_psd : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  have hK_lo : (K - (((1 - ε) * σSq : ℝ) : ℂ) • (1 : Matrix (Fin Ns) (Fin Ns) ℂ)).PosSemidef := by
    have hsm : (K - (((1 - ε) * σSq : ℝ) : ℂ) • 1) =
        (σSq : ℂ) • (G - ((1 - ε : ℝ) : ℂ) • 1) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
      simp only [K, mul_comm σSq (1 - ε)]
    rw [hsm]
    exact hs.1.smul (RCLike.nonneg_iff.mpr ⟨hσ.le, by simp⟩)
  have hK_hi : ((((1 + ε) * σSq : ℝ) : ℂ) • (1 : Matrix (Fin Ns) (Fin Ns) ℂ) - K).PosSemidef := by
    have hsm : ((((1 + ε) * σSq : ℝ) : ℂ) • 1 - K) =
        (σSq : ℂ) • (((1 + ε : ℝ) : ℂ) • 1 - G) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
      simp only [K, mul_comm σSq (1 + ε)]
    rw [hsm]
    exact hs.2.1.smul (RCLike.nonneg_iff.mpr ⟨hσ.le, by simp⟩)
  let Iσ : Matrix (Fin Ns) (Fin Ns) ℂ := (σSq : ℂ) • (1 : Matrix (Fin Ns) (Fin Ns) ℂ)
  have hIσ_pd : Iσ.PosDef := Matrix.PosDef.one.smul hσ_c
  have hIσM_pd : (Iσ + M).PosDef := hIσ_pd.add_posSemidef hM_psd
  let K_lo : Matrix (Fin Ns) (Fin Ns) ℂ := (((1 - ε) * σSq : ℝ) : ℂ) • 1
  let K_hi : Matrix (Fin Ns) (Fin Ns) ℂ := (((1 + ε) * σSq : ℝ) : ℂ) • 1
  have hK_lo_pd : K_lo.PosDef :=
    Matrix.PosDef.one.smul (RCLike.pos_iff.mpr ⟨mul_pos h1m hσ, by simp⟩)
  have hK_hi_pd : K_hi.PosDef :=
    Matrix.PosDef.one.smul (RCLike.pos_iff.mpr ⟨mul_pos h1p hσ, by simp⟩)
  have hratio : ∀ {X : Matrix (Fin Ns) (Fin Ns) ℂ} (hX : X.PosDef),
      ((1 + X⁻¹ * M).det).re = ((X + M).det).re / (X.det).re := by
    intro X hX
    have hX_unit : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
    have hmul : 1 + X⁻¹ * M = X⁻¹ * (X + M) := by
      rw [Matrix.mul_add, Matrix.nonsing_inv_mul X hX_unit]
    have hdet_inv : X⁻¹.det = (X.det)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul X hX_unit,
        Matrix.det_one])
    have hXM_pd : (X + M).PosDef := hX.add_posSemidef hM_psd
    have h1 : ((X.det.re : ℝ) : ℂ) = X.det := ofReal_re_det_of_isHermitian hX.isHermitian
    have h2 : (((X + M).det.re : ℝ) : ℂ) = (X + M).det :=
      ofReal_re_det_of_isHermitian hXM_pd.isHermitian
    rw [hmul, Matrix.det_mul, hdet_inv]
    conv_lhs => rw [← h1, ← h2, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [div_eq_mul_inv, mul_comm]
  have hhyb_eq : hybridSpectralEfficiency σSq H W_RF W_BB F_RF F_BB =
      (Real.log ((K + M).det).re - Real.log (K.det).re) / Real.log 2 := by
    have hA_eq : (W_RF * W_BB)ᴴ * H * (F_RF * F_BB) = A := by
      simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hybridSpectralEfficiency_def, spectralEfficiency_def, hA_eq]
    change Real.logb 2 ((1 + K⁻¹ * M).det).re = _
    rw [hratio hK_pd, Real.logb]
    have hp1 : ((K + M).det).re ≠ 0 := re_det_ne_zero_of_posDef (hK_pd.add_posSemidef hM_psd)
    have hp2 : (K.det).re ≠ 0 := re_det_ne_zero_of_posDef hK_pd
    rw [Real.log_div hp1 hp2]
  have hbase_eq : spectralEfficiency σSq (effectiveChannel W_RF H F_RF) W_BB F_BB =
      (Real.log ((Iσ + M).det).re - Real.log (Iσ.det).re) / Real.log 2 := by
    rw [spectralEfficiency_def, effectiveChannel_def, hBB]
    change Real.logb 2 ((1 + Iσ⁻¹ * M).det).re = _
    rw [hratio hIσ_pd, Real.logb]
    have hp1 : ((Iσ + M).det).re ≠ 0 := re_det_ne_zero_of_posDef hIσM_pd
    have hp2 : (Iσ.det).re ≠ 0 := re_det_ne_zero_of_posDef hIσ_pd
    rw [Real.log_div hp1 hp2]
  have hK_lo_log : Real.log (K_lo.det).re ≤ Real.log (K.det).re := by
    simpa only [RCLike.re_to_complex] using hK_lo_pd.log_re_det_le_of_sub_posSemidef hK_lo
  have hK_hi_log : Real.log (K.det).re ≤ Real.log (K_hi.det).re := by
    simpa only [RCLike.re_to_complex] using hK_pd.log_re_det_le_of_sub_posSemidef hK_hi
  have hKM_lo_psd : ((K + M) - ((1 - ε : ℝ) : ℂ) • (Iσ + M)).PosSemidef := by
    have hsplit : (K + M) - ((1 - ε : ℝ) : ℂ) • (Iσ + M) =
        (K - K_lo) + (ε : ℂ) • M := by
      have hK_lo_eq : K_lo = ((1 - ε : ℝ) : ℂ) • Iσ := by
        simp only [K_lo, Iσ, smul_smul, Complex.ofReal_mul]
      rw [hK_lo_eq, smul_add]
      calc (K + M) - (((1 - ε : ℝ) : ℂ) • Iσ + ((1 - ε : ℝ) : ℂ) • M)
          = (K - ((1 - ε : ℝ) : ℂ) • Iσ) + (M - ((1 - ε : ℝ) : ℂ) • M) := by abel
        _ = (K - ((1 - ε : ℝ) : ℂ) • Iσ) + (ε : ℂ) • M := by
            congr 1
            calc M - ((1 - ε : ℝ) : ℂ) • M = ((1 : ℂ) - ((1 - ε : ℝ) : ℂ)) • M := by
                  rw [sub_smul, one_smul]
              _ = (ε : ℂ) • M := by congr 1; push_cast; ring
    rw [hsplit]
    exact hK_lo.add (hM_psd.smul (RCLike.nonneg_iff.mpr ⟨hε0, by simp⟩))
  have hKM_hi_psd : (((1 + ε : ℝ) : ℂ) • (Iσ + M) - (K + M)).PosSemidef := by
    have hsplit : ((1 + ε : ℝ) : ℂ) • (Iσ + M) - (K + M) =
        (K_hi - K) + (ε : ℂ) • M := by
      have hK_hi_eq : K_hi = ((1 + ε : ℝ) : ℂ) • Iσ := by
        simp only [K_hi, Iσ, smul_smul, Complex.ofReal_mul]
      rw [hK_hi_eq, smul_add]
      calc (((1 + ε : ℝ) : ℂ) • Iσ + ((1 + ε : ℝ) : ℂ) • M) - (K + M)
          = (((1 + ε : ℝ) : ℂ) • Iσ - K) + (((1 + ε : ℝ) : ℂ) • M - M) := by abel
        _ = (((1 + ε : ℝ) : ℂ) • Iσ - K) + (ε : ℂ) • M := by
            congr 1
            calc ((1 + ε : ℝ) : ℂ) • M - M = (((1 + ε : ℝ) : ℂ) - (1 : ℂ)) • M := by
                  rw [sub_smul, one_smul]
              _ = (ε : ℂ) • M := by congr 1; push_cast; ring
    rw [hsplit]
    exact hK_hi.add (hM_psd.smul (RCLike.nonneg_iff.mpr ⟨hε0, by simp⟩))
  have h1mIσM_pd : (((1 - ε : ℝ) : ℂ) • (Iσ + M)).PosDef :=
    hIσM_pd.smul (RCLike.pos_iff.mpr ⟨h1m, by simp⟩)
  have hKM_pd : (K + M).PosDef := hK_pd.add_posSemidef hM_psd
  have hKM_lo_log : Real.log ((((1 - ε : ℝ) : ℂ) • (Iσ + M)).det).re ≤ Real.log ((K + M).det).re :=
    by simpa only [RCLike.re_to_complex] using
      h1mIσM_pd.log_re_det_le_of_sub_posSemidef hKM_lo_psd
  have hKM_hi_log : Real.log ((K + M).det).re ≤ Real.log ((((1 + ε : ℝ) : ℂ) • (Iσ + M)).det).re :=
    by simpa only [RCLike.re_to_complex] using hKM_pd.log_re_det_le_of_sub_posSemidef hKM_hi_psd
  have hIσ_pos : (Iσ.det).re ≠ 0 := re_det_ne_zero_of_posDef hIσ_pd
  have hIσM_pos : ((Iσ + M).det).re ≠ 0 := re_det_ne_zero_of_posDef hIσM_pd
  have hK_lo_det : Real.log (K_lo.det).re = (Ns : ℝ) * Real.log (1 - ε) + Real.log (Iσ.det).re := by
    have hK_lo_eq : K_lo = ((1 - ε : ℝ) : ℂ) • Iσ := by
      simp only [K_lo, Iσ, smul_smul, Complex.ofReal_mul]
    rw [hK_lo_eq, re_det_smul_posDef hIσ_pd,
      Real.log_mul (pow_pos h1m Ns).ne' hIσ_pos, Real.log_pow]
  have hK_hi_det : Real.log (K_hi.det).re = (Ns : ℝ) * Real.log (1 + ε) + Real.log (Iσ.det).re := by
    have hK_hi_eq : K_hi = ((1 + ε : ℝ) : ℂ) • Iσ := by
      simp only [K_hi, Iσ, smul_smul, Complex.ofReal_mul]
    rw [hK_hi_eq, re_det_smul_posDef hIσ_pd,
      Real.log_mul (pow_pos h1p Ns).ne' hIσ_pos, Real.log_pow]
  have h1mIσM_det : Real.log ((((1 - ε : ℝ) : ℂ) • (Iσ + M)).det).re =
      (Ns : ℝ) * Real.log (1 - ε) + Real.log ((Iσ + M).det).re := by
    rw [re_det_smul_posDef hIσM_pd, Real.log_mul (pow_pos h1m Ns).ne' hIσM_pos, Real.log_pow]
  have h1pIσM_det : Real.log ((((1 + ε : ℝ) : ℂ) • (Iσ + M)).det).re =
      (Ns : ℝ) * Real.log (1 + ε) + Real.log ((Iσ + M).det).re := by
    rw [re_det_smul_posDef hIσM_pd, Real.log_mul (pow_pos h1p Ns).ne' hIσM_pos, Real.log_pow]
  rw [hhyb_eq, hbase_eq, ← sub_div, abs_div, abs_of_pos hlog2]
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  rw [abs_le]
  refine ⟨by linarith, by linarith⟩


end Papers.arxiv_2105_13647

end
