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

public import Papers.arxiv_2105_13647.ChannelGram

import PaperLib.Analysis.Matrix.HermitianRayleigh
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# IRS Reflection Matrix Design: Lemma 1, Appendix A, and Proposition 1

This module formalizes the single-path IRS phase-alignment design of Section III.B and Appendix A
of `arXiv:2105.13647v5`:

- `vecNormSq_qVec_eq_re_quadratic`: quadratic-form identity `‖q‖₂² = Re((Φ a)ᴴ (H_IRᴴ H_IR) (Φ a))`
  (Eq. (50)).
- `lemma1_norm_q_sq_le`, `lemma1_norm_q_sq_eq_of_eigenvector`, `lemma1_norm_q_sq_eq_iff`: Lemma 1
  and Appendix A characterizing `‖q‖₂² ≤ λ₀(H_IRᴴ H_IR)` and its eigenvector equality condition
  (Eq. (12)).
- `isUnitModulusDiag_proposedIrsMatrix`, `proposedIrsMatrix_mulVec_upaResponse`: feasibility and
  exact phase alignment `Φ a_r(TI, j) = a_t(IR, 0)` (Eq. (13)).
- `tendsto_hir_gram_mulVec_at`, `tendsto_maxEigenvalue_hir_gram`,
  `proposition1_tendsto_norm_q_sq_sub_maxEigenvalue`: asymptotic eigenvector property (Eq. (14)),
  maximum eigenvalue convergence `λ₀(H_IRᴴ H_IR) → |α_{IR,0}|²` (Eq. (15)), Proposition 1, and
  uniform asymptotic boundedness `eventually_vecNormSq_qVec_le`.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Lemma 1 and Appendix A Proof (Eq. (12) and Eq. (50)) -/

/-- Quadratic-form expression `‖q‖₂² = Re((Φ a)ᴴ (H_IRᴴ H_IR) (Φ a))` (Appendix A, Eq. (50)). -/
theorem vecNormSq_qVec_eq_re_quadratic {r m : Type*} [Fintype r] [Fintype m]
    (H_IR : Matrix r m ℂ) (Φ : Matrix m m ℂ) (a : m → ℂ) :
    vecNormSq (qVec H_IR Φ a) =
      (star (Φ *ᵥ a) ⬝ᵥ ((H_IRᴴ * H_IR) *ᵥ (Φ *ᵥ a))).re := by
  rw [qVec_def, ← Matrix.mulVec_mulVec, vecNormSq_eq_re_star_dotProduct,
    star_mulVec_dotProduct_mulVec]

/-- **Lemma 1 (Inequality, Eq. (12))**: For any unit-modulus diagonal IRS matrix `Φ` and UPA
steering vector `a_r(φ, θ)`, `‖q‖₂² ≤ λ₀(H_IRᴴ H_IR)`. -/
theorem lemma1_norm_q_sq_le {r : Type*} [Fintype r] {mH mV : ℕ}
    [NeZero mH] [NeZero mV]
    (H_IR : Matrix r (Fin mH × Fin mV) ℂ)
    {Φ : Matrix (Fin mH × Fin mV) (Fin mH × Fin mV) ℂ} (hΦ : IsUnitModulusDiag Φ)
    (ρ φ θ : ℝ) :
    vecNormSq (qVec H_IR Φ (upaResponse mH mV ρ φ θ)) ≤
      (Matrix.isHermitian_conjTranspose_mul_self H_IR).maxEigenvalue := by
  rw [vecNormSq_qVec_eq_re_quadratic]
  have hunit : ∑ p : Fin mH × Fin mV, ‖(Φ *ᵥ upaResponse mH mV ρ φ θ) p‖ ^ 2 = 1 := by
    rw [← vecNormSq_def, vecNormSq_unitModulusDiag_mulVec hΦ,
      vecNormSq_upaResponse (NeZero.pos mH) (NeZero.pos mV)]
  have hbound := (Matrix.isHermitian_conjTranspose_mul_self H_IR).sum_norm_sq_le_maxEigenvalue_mul
    (Φ *ᵥ upaResponse mH mV ρ φ θ)
  rw [hunit, mul_one, RCLike.re_to_complex] at hbound
  exact hbound

/-- **Lemma 1 (Equality sufficiency, Appendix A)**: If `Φ a_r(φ, θ)` is a dominant eigenvector of
`H_IRᴴ H_IR`, then `‖q‖₂² = λ₀(H_IRᴴ H_IR)`. -/
theorem lemma1_norm_q_sq_eq_of_eigenvector {r : Type*} [Fintype r] {mH mV : ℕ}
    [NeZero mH] [NeZero mV]
    (H_IR : Matrix r (Fin mH × Fin mV) ℂ)
    {Φ : Matrix (Fin mH × Fin mV) (Fin mH × Fin mV) ℂ} (hΦ : IsUnitModulusDiag Φ)
    (ρ φ θ : ℝ)
    (heig : (H_IRᴴ * H_IR) *ᵥ (Φ *ᵥ upaResponse mH mV ρ φ θ) =
      (((Matrix.isHermitian_conjTranspose_mul_self H_IR).maxEigenvalue : ℝ) : ℂ) •
        (Φ *ᵥ upaResponse mH mV ρ φ θ)) :
    vecNormSq (qVec H_IR Φ (upaResponse mH mV ρ φ θ)) =
      (Matrix.isHermitian_conjTranspose_mul_self H_IR).maxEigenvalue := by
  rw [vecNormSq_qVec_eq_re_quadratic, heig, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← vecNormSq_eq_re_star_dotProduct, vecNormSq_unitModulusDiag_mulVec hΦ,
    vecNormSq_upaResponse (NeZero.pos mH) (NeZero.pos mV), mul_one]

/-- **Lemma 1 (Equality characterization)**: `‖q‖₂² = λ₀(H_IRᴴ H_IR)` if and only if
`Φ a_r(φ, θ)` is an eigenvector of `H_IRᴴ H_IR` for `λ₀(H_IRᴴ H_IR)`. -/
theorem lemma1_norm_q_sq_eq_iff {r : Type*} [Fintype r] {mH mV : ℕ}
    [NeZero mH] [NeZero mV]
    (H_IR : Matrix r (Fin mH × Fin mV) ℂ)
    {Φ : Matrix (Fin mH × Fin mV) (Fin mH × Fin mV) ℂ} (hΦ : IsUnitModulusDiag Φ)
    (ρ φ θ : ℝ) :
    vecNormSq (qVec H_IR Φ (upaResponse mH mV ρ φ θ)) =
      (Matrix.isHermitian_conjTranspose_mul_self H_IR).maxEigenvalue ↔
      (H_IRᴴ * H_IR) *ᵥ (Φ *ᵥ upaResponse mH mV ρ φ θ) =
        (((Matrix.isHermitian_conjTranspose_mul_self H_IR).maxEigenvalue : ℝ) : ℂ) •
          (Φ *ᵥ upaResponse mH mV ρ φ θ) := by
  refine ⟨fun heq ↦ ?_, lemma1_norm_q_sq_eq_of_eigenvector H_IR hΦ ρ φ θ⟩
  have hunit : ∑ p : Fin mH × Fin mV, ‖(Φ *ᵥ upaResponse mH mV ρ φ θ) p‖ ^ 2 = 1 := by
    rw [← vecNormSq_def, vecNormSq_unitModulusDiag_mulVec hΦ,
      vecNormSq_upaResponse (NeZero.pos mH) (NeZero.pos mV)]
  have hH := Matrix.isHermitian_conjTranspose_mul_self H_IR
  refine hH.mulVec_eq_maxEigenvalue_smul_of_re_dotProduct_eq ?_
  rw [hunit, mul_one, RCLike.re_to_complex]
  simpa only [vecNormSq_qVec_eq_re_quadratic] using heq

/-! ### Proposition 1 (Eqs. (13)–(15)) -/

/-- The closed-form IRS reflection matrix `Φ = diag(v)` from Proposition 1 is unit-modulus
diagonal whenever `0 < mH` and `0 < mV`. -/
theorem isUnitModulusDiag_proposedIrsMatrix {mH mV : ℕ} (hmH : 0 < mH) (hmV : 0 < mV)
    (ρ φTI θTI φIR θIR : ℝ) :
    IsUnitModulusDiag (proposedIrsMatrix mH mV ρ φTI θTI φIR θIR) := by
  rw [isUnitModulusDiag_iff, proposedIrsMatrix_def]
  refine ⟨irsSteeringVec mH mV ρ φTI θTI φIR θIR, rfl, fun p ↦ ?_⟩
  have hpos : (0 : ℝ) < ((mH * mV : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hmH hmV
  rw [irsSteeringVec_apply, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_conj,
    norm_upaResponse_apply, norm_upaResponse_apply, ← mul_inv, Real.mul_self_sqrt hpos.le]
  exact mul_inv_cancel₀ hpos.ne'

/-- Exact phase-alignment identity `Φ a_r(φ^r_{TI,j}, θ^r_{TI,j}) = a_t(φ^t_{IR,0}, θ^t_{IR,0})`
(Eq. (13)). -/
theorem proposedIrsMatrix_mulVec_upaResponse {mH mV : ℕ} (hmH : 0 < mH) (hmV : 0 < mV)
    (ρ φTI θTI φIR θIR : ℝ) :
    proposedIrsMatrix mH mV ρ φTI θTI φIR θIR *ᵥ upaResponse mH mV ρ φTI θTI =
      upaResponse mH mV ρ φIR θIR := by
  have hpos : (0 : ℝ) < ((mH * mV : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hmH hmV
  funext p
  rw [proposedIrsMatrix_def, Matrix.mulVec_diagonal, irsSteeringVec_apply]
  have hca : conj (upaResponse mH mV ρ φTI θTI p) * upaResponse mH mV ρ φTI θTI p =
      (((mH * mV : ℕ) : ℂ))⁻¹ := by
    rw [Complex.conj_mul', norm_upaResponse_apply, ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt hpos.le, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hne : ((mH * mV : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hmH hmV).ne'
  calc ((mH * mV : ℕ) : ℂ) *
        (conj (upaResponse mH mV ρ φTI θTI p) * upaResponse mH mV ρ φIR θIR p) *
        upaResponse mH mV ρ φTI θTI p
      = ((mH * mV : ℕ) : ℂ) *
          (conj (upaResponse mH mV ρ φTI θTI p) * upaResponse mH mV ρ φTI θTI p) *
          upaResponse mH mV ρ φIR θIR p := by ring
    _ = ((mH * mV : ℕ) : ℂ) * (((mH * mV : ℕ) : ℂ))⁻¹ * upaResponse mH mV ρ φIR θIR p := by
        rw [hca]
    _ = upaResponse mH mV ρ φIR θIR p := by rw [mul_inv_cancel₀ hne, one_mul]

private lemma tendsto_finset_sum_nhds {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter ι} (s : Finset α) {f : α → ι → E} {L : α → E}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (L a))) :
    Filter.Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (nhds (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Asymptotic eigenvector property `(H_IRᴴ H_IR) a_t(IR, m) → |α_{IR,m}|² a_t(IR, m)`
as `N_r, M → ∞` (Eq. (14)). -/
theorem tendsto_hir_gram_mulVec_at {ι : Type*} {l : Filter ι}
    {nIR : ℕ} {rH rV mH mV : ι → ℕ} {ρ : ℝ} {P_IR : ChannelPathData nIR}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (hNonAliasR : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azR a) (P_IR.elR a) (P_IR.azR b) (P_IR.elR b))
    (hNonAliasT : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azT a) (P_IR.elT a) (P_IR.azT b) (P_IR.elT b))
    (m : Fin nIR) :
    Filter.Tendsto
      (fun k ↦
        let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
        let aT := upaResponse (mH k) (mV k) ρ (P_IR.azT m) (P_IR.elT m)
        vecNormSq ((H_IRᴴ * H_IR) *ᵥ aT - ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) • aT))
      l (nhds 0) := by
  let coeff : ι → Fin nIR → ℂ := fun k p ↦
    conj (P_IR.gain p) * ∑ q : Fin nIR,
      ((rxArrayMatrix (rH k) (rV k) ρ P_IR)ᴴ * rxArrayMatrix (rH k) (rV k) ρ P_IR) p q *
      (P_IR.gain q *
        ((txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ * txArrayMatrix (mH k) (mV k) ρ P_IR) q m)
  have hdiff : ∀ k,
      let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
      let aT := upaResponse (mH k) (mV k) ρ (P_IR.azT m) (P_IR.elT m)
      (H_IRᴴ * H_IR) *ᵥ aT - ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) • aT =
        ∑ p : Fin nIR,
          (coeff k p - if p = m then ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) else 0) •
            upaResponse (mH k) (mV k) ρ (P_IR.azT p) (P_IR.elT p) := by
    intro k
    dsimp only
    set A_r := rxArrayMatrix (rH k) (rV k) ρ P_IR
    set A_t := txArrayMatrix (mH k) (mV k) ρ P_IR
    set G := gainMatrix P_IR
    set a_m := upaResponse (mH k) (mV k) ρ (P_IR.azT m) (P_IR.elT m)
    have hH : svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR = A_r * G * A_tᴴ :=
      svChannel_eq_mul_gain_mul_conjTranspose _ _ _ _ ρ P_IR
    have h1 : A_tᴴ *ᵥ a_m = fun q ↦ (A_tᴴ * A_t) q m := by
      funext q
      rw [conjTranspose_txArrayMatrix_mul_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, A_t, a_m,
        txArrayMatrix_apply, Pi.star_apply, RCLike.star_def]
    have h2 : G *ᵥ (A_tᴴ *ᵥ a_m) = fun q ↦ P_IR.gain q * (A_tᴴ * A_t) q m := by
      rw [h1]; funext q; simp only [G, gainMatrix_def, Matrix.mulVec_diagonal]
    have h3 : (Gᴴ * (A_rᴴ * A_r) * G) *ᵥ (A_tᴴ *ᵥ a_m) = coeff k := by
      rw [Matrix.mul_assoc Gᴴ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
      funext p
      have hGd : Gᴴ = Matrix.diagonal (star P_IR.gain) := by
        dsimp only [G]
        rw [gainMatrix_def, Matrix.diagonal_conjTranspose]
      rw [hGd, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
      simp only [Matrix.mulVec, dotProduct, coeff, A_r, A_t]
    have hmul : ((A_r * G * A_tᴴ)ᴴ * (A_r * G * A_tᴴ)) *ᵥ a_m =
        ∑ p : Fin nIR, coeff k p • upaResponse (mH k) (mV k) ρ (P_IR.azT p) (P_IR.elT p) := by
      have hgram : (A_r * G * A_tᴴ)ᴴ * (A_r * G * A_tᴴ) =
          A_t * (Gᴴ * (A_rᴴ * A_r) * G * A_tᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hsub : (Gᴴ * (A_rᴴ * A_r) * G * A_tᴴ) *ᵥ a_m = coeff k := by
        rw [← Matrix.mulVec_mulVec, h3]
      rw [hgram, ← Matrix.mulVec_mulVec, hsub]
      funext u
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        A_t, txArrayMatrix_apply]
      exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ (coeff k p)
    rw [hH, hmul]
    have hdiag : ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) • a_m =
        ∑ p : Fin nIR, (if p = m then ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) else 0) •
          upaResponse (mH k) (mV k) ρ (P_IR.azT p) (P_IR.elT p) := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, a_m]
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ (sub_smul _ _ _).symm
  have hle : ∀ k,
      let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
      let aT := upaResponse (mH k) (mV k) ρ (P_IR.azT m) (P_IR.elT m)
      vecNormSq ((H_IRᴴ * H_IR) *ᵥ aT - ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) • aT) ≤
        (nIR : ℝ) * ∑ p : Fin nIR,
          ‖coeff k p - if p = m then ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) else 0‖ ^ 2 := by
    intro k; dsimp only; rw [hdiff k]
    refine (vecNormSq_sum_le Finset.univ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (Nat.cast_nonneg _)
    rw [vecNormSq_smul]
    exact mul_le_of_le_one_right (sq_nonneg _) (vecNormSq_upaResponse_le_one _ _ _ _ _)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _)
    (Filter.Eventually.of_forall hle) ?_
  have hR_lim : ∀ a b : Fin nIR,
      Filter.Tendsto
        (fun k ↦ ((rxArrayMatrix (rH k) (rV k) ρ P_IR)ᴴ *
          rxArrayMatrix (rH k) (rV k) ρ P_IR) a b)
        l (nhds (if a = b then 1 else 0)) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine tendsto_const_nhds.congr' (hrPos.mono fun k hk ↦ ?_)
      dsimp only
      rw [conjTranspose_rxArrayMatrix_mul_apply, star_dotProduct_upaResponse_self hk.1 hk.2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      simp_rw [conjTranspose_rxArrayMatrix_mul_apply]
      exact tendsto_star_dotProduct_upaResponse_zero hrPos hrTop (hNonAliasR a b hab)
  have hT_lim : ∀ a b : Fin nIR,
      Filter.Tendsto
        (fun k ↦ ((txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ *
          txArrayMatrix (mH k) (mV k) ρ P_IR) a b)
        l (nhds (if a = b then 1 else 0)) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine tendsto_const_nhds.congr' (hmPos.mono fun k hk ↦ ?_)
      dsimp only
      rw [conjTranspose_txArrayMatrix_mul_apply, star_dotProduct_upaResponse_self hk.1 hk.2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      simp_rw [conjTranspose_txArrayMatrix_mul_apply]
      exact tendsto_star_dotProduct_upaResponse_zero hmPos hmTop (hNonAliasT a b hab)
  have hcoeff : ∀ p : Fin nIR,
      Filter.Tendsto
        (fun k ↦ coeff k p - if p = m then ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) else 0)
        l (nhds 0) := by
    intro p
    have hsum : Filter.Tendsto (fun k ↦ coeff k p) l
        (nhds (if p = m then ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) else 0)) := by
      have hterm : ∀ q : Fin nIR,
          Filter.Tendsto (fun k ↦
            ((rxArrayMatrix (rH k) (rV k) ρ P_IR)ᴴ * rxArrayMatrix (rH k) (rV k) ρ P_IR) p q *
            (P_IR.gain q *
              ((txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ * txArrayMatrix (mH k) (mV k) ρ P_IR) q m))
            l (nhds ((if p = q then (1 : ℂ) else 0) *
              (P_IR.gain q * (if q = m then (1 : ℂ) else 0)))) :=
        fun q ↦ (hR_lim p q).mul ((hT_lim q m).const_mul (P_IR.gain q))
      have hfin := tendsto_finset_sum_nhds Finset.univ fun q _ ↦ hterm q
      have hmul := hfin.const_mul (conj (P_IR.gain p))
      have hval : conj (P_IR.gain p) * ∑ q : Fin nIR,
          (if p = q then (1 : ℂ) else 0) * (P_IR.gain q * (if q = m then (1 : ℂ) else 0)) =
          if p = m then ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) else 0 := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        split_ifs with hpm
        · subst hpm; rw [mul_one, Complex.conj_mul', Complex.ofReal_pow]
        · simp
      rw [hval] at hmul
      exact hmul
    by_cases hpm : p = m
    · subst hpm
      convert hsum.sub (tendsto_const_nhds (x := ((‖P_IR.gain p‖ ^ 2 : ℝ) : ℂ))) using 1
      · simp
      · simp
    · simpa only [hpm, ↓reduceIte, sub_zero] using hsum
  have hsum0 := tendsto_sum_zero (Finset.univ : Finset (Fin nIR))
    (fun p k ↦ ‖coeff k p - if p = m then ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) else 0‖ ^ 2)
    fun p _ ↦ by simpa only [norm_zero, zero_pow two_ne_zero] using ((hcoeff p).norm).pow 2
  simpa only [mul_zero] using hsum0.const_mul (nIR : ℝ)

theorem vecNormSq_hir_mulVec_at_tendsto {ι : Type*} {l : Filter ι}
    {nIR : ℕ} {rH rV mH mV : ι → ℕ} {ρ : ℝ} {P_IR : ChannelPathData nIR}
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (hNonAliasR : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azR a) (P_IR.elR a) (P_IR.azR b) (P_IR.elR b))
    (hNonAliasT : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azT a) (P_IR.elT a) (P_IR.azT b) (P_IR.elT b))
    (m : Fin nIR) :
    Filter.Tendsto
      (fun k ↦
        vecNormSq (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR *ᵥ
          upaResponse (mH k) (mV k) ρ (P_IR.azT m) (P_IR.elT m)))
      l (nhds (‖P_IR.gain m‖ ^ 2)) := by
  have heig := tendsto_hir_gram_mulVec_at hrPos hmPos hrTop hmTop hNonAliasR hNonAliasT m
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsqrt : Filter.Tendsto
      (fun k ↦
        let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
        let aT := upaResponse (mH k) (mV k) ρ (P_IR.azT m) (P_IR.elT m)
        Real.sqrt (vecNormSq ((H_IRᴴ * H_IR) *ᵥ aT - ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) • aT)))
      l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp heig
  filter_upwards [hmPos, hsqrt.eventually (Metric.ball_mem_nhds 0 hε)] with k hk hball
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hball
  set H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
  set aT := upaResponse (mH k) (mV k) ρ (P_IR.azT m) (P_IR.elT m)
  set d := (H_IRᴴ * H_IR) *ᵥ aT - ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) • aT
  have hunit : vecNormSq aT = 1 := vecNormSq_upaResponse hk.1 hk.2 _ _ _
  have hdiff : vecNormSq (H_IR *ᵥ aT) - ‖P_IR.gain m‖ ^ 2 = (star aT ⬝ᵥ d).re := by
    rw [vecNormSq_eq_re_star_dotProduct, star_mulVec_dotProduct_mulVec]
    have hd : d = (H_IRᴴ * H_IR) *ᵥ aT - ((‖P_IR.gain m‖ ^ 2 : ℝ) : ℂ) • aT := rfl
    rw [hd, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← vecNormSq_eq_re_star_dotProduct, hunit, mul_one]
  rw [Real.dist_eq, hdiff]
  calc |(star aT ⬝ᵥ d).re| ≤ ‖star aT ⬝ᵥ d‖ := Complex.abs_re_le_norm _
    _ ≤ Real.sqrt (vecNormSq aT) * Real.sqrt (vecNormSq d) :=
        norm_star_dotProduct_le_sqrt_vecNormSq aT d
    _ = Real.sqrt (vecNormSq d) := by rw [hunit, Real.sqrt_one, one_mul]
    _ < ε := hball

/-- Asymptotic convergence of the maximum eigenvalue `λ₀(H_IRᴴ H_IR) → |α_{IR,0}|²`
as `N_r, M → ∞` (Eq. (15)). -/
theorem tendsto_maxEigenvalue_hir_gram {ι : Type*} {l : Filter ι}
    {nIR : ℕ} {rH rV mH mV : ι → ℕ} {ρ : ℝ} {P_IR : ChannelPathData nIR}
    [∀ k, NeZero (mH k)] [∀ k, NeZero (mV k)]
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hOrd : P_IR.IsGainOrdered)
    (hNonAliasR : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azR a) (P_IR.elR a) (P_IR.azR b) (P_IR.elR b))
    (hNonAliasT : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azT a) (P_IR.elT a) (P_IR.azT b) (P_IR.elT b)) :
    Filter.Tendsto
      (fun k ↦
        (Matrix.isHermitian_conjTranspose_mul_self
          (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)).maxEigenvalue)
      l (nhds (‖P_IR.gain ⟨0, hnIR⟩‖ ^ 2)) := by
  have hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k :=
    Filter.Eventually.of_forall fun k ↦ ⟨NeZero.pos (mH k), NeZero.pos (mV k)⟩
  let m₀ : Fin nIR := ⟨0, hnIR⟩
  have hlower_lim := vecNormSq_hir_mulVec_at_tendsto hrPos hmPos hrTop hmTop
    hNonAliasR hNonAliasT m₀
  have hlower_le : ∀ k,
      vecNormSq (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR *ᵥ
        upaResponse (mH k) (mV k) ρ (P_IR.azT m₀) (P_IR.elT m₀)) ≤
      (Matrix.isHermitian_conjTranspose_mul_self
        (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)).maxEigenvalue := by
    intro k
    have h1 : IsUnitModulusDiag (1 : Matrix (Fin (mH k) × Fin (mV k))
        (Fin (mH k) × Fin (mV k)) ℂ) := by
      rw [isUnitModulusDiag_iff]
      exact ⟨fun _ ↦ 1, Matrix.diagonal_one.symm, fun _ ↦ norm_one⟩
    have hq := lemma1_norm_q_sq_le (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
      h1 ρ (P_IR.azT m₀) (P_IR.elT m₀)
    simpa only [qVec_def, Matrix.mul_one] using hq
  let εR : ι → ℝ := fun k ↦
    offDiagNormSum ((rxArrayMatrix (rH k) (rV k) ρ P_IR)ᴴ * rxArrayMatrix (rH k) (rV k) ρ P_IR)
  let εT : ι → ℝ := fun k ↦
    offDiagNormSum ((txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ * txArrayMatrix (mH k) (mV k) ρ P_IR)
  have hεR : Filter.Tendsto εR l (nhds 0) := by
    simp only [εR, offDiagNormSum_def]
    exact tendsto_sum_zero Finset.univ _ fun a _ ↦
      tendsto_sum_zero (Finset.univ.erase a) _ fun b hb ↦ by
        simp_rw [conjTranspose_rxArrayMatrix_mul_apply]
        simpa only [norm_zero] using
          (tendsto_star_dotProduct_upaResponse_zero hrPos hrTop
            (hNonAliasR a b (Finset.ne_of_mem_erase hb).symm)).norm
  have hεT : Filter.Tendsto εT l (nhds 0) := by
    simp only [εT, offDiagNormSum_def]
    exact tendsto_sum_zero Finset.univ _ fun a _ ↦
      tendsto_sum_zero (Finset.univ.erase a) _ fun b hb ↦ by
        simp_rw [conjTranspose_txArrayMatrix_mul_apply]
        simpa only [norm_zero] using
          (tendsto_star_dotProduct_upaResponse_zero hmPos hmTop
            (hNonAliasT a b (Finset.ne_of_mem_erase hb).symm)).norm
  have hupper_lim : Filter.Tendsto
      (fun k ↦ (1 + εR k) * ‖P_IR.gain m₀‖ ^ 2 * (1 + εT k)) l
      (nhds (‖P_IR.gain m₀‖ ^ 2)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hεR).mul_const
      (‖P_IR.gain m₀‖ ^ 2)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hεT)
    simpa only [add_zero, one_mul, mul_one] using h1
  have hupper_le : ∀ᶠ k in l,
      (Matrix.isHermitian_conjTranspose_mul_self
        (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)).maxEigenvalue ≤
        (1 + εR k) * ‖P_IR.gain m₀‖ ^ 2 * (1 + εT k) := by
    filter_upwards [hrPos] with k hrk
    set H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
    set hH := Matrix.isHermitian_conjTranspose_mul_self H_IR
    rcases hH.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨i₀, hi₀⟩
    set v : EuclideanSpace ℂ (Fin (mH k) × Fin (mV k)) := hH.eigenvectorBasis i₀
    set x : Fin (mH k) × Fin (mV k) → ℂ := v.ofLp
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
    have hx_unit : vecNormSq x = 1 := by
      rw [vecNormSq_def]
      have := EuclideanSpace.norm_sq_eq v
      rw [hv_norm, one_pow] at this
      exact this.symm
    have hquad_eq : vecNormSq (H_IR *ᵥ x) = hH.maxEigenvalue := by
      rw [vecNormSq_eq_re_star_dotProduct, star_mulVec_dotProduct_mulVec]
      have hlin : (H_IRᴴ * H_IR).toEuclideanLin v = (hH.eigenvalues i₀ : ℂ) • v :=
        hH.toEuclideanLin_eigenvectorBasis i₀
      have hmv : (H_IRᴴ * H_IR) *ᵥ x = (hH.maxEigenvalue : ℂ) • x := by
        rw [← hi₀]
        funext u
        have h := congrFun (congrArg WithLp.ofLp hlin) u
        simpa [Matrix.toLpLin_apply, x] using h
      rw [hmv, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← vecNormSq_eq_re_star_dotProduct, hx_unit, mul_one]
    rw [← hquad_eq]
    dsimp only [H_IR]
    rw [svChannel_eq_mul_gain_mul_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    set A_r := rxArrayMatrix (rH k) (rV k) ρ P_IR
    set A_t := txArrayMatrix (mH k) (mV k) ρ P_IR
    have hAr : ∀ q, (A_rᴴ * A_r) q q = 1 := fun q ↦ by
      rw [conjTranspose_rxArrayMatrix_mul_apply, star_dotProduct_upaResponse_self hrk.1 hrk.2]
    have hAt : ∀ q, (A_tᴴ * A_t) q q = 1 := fun q ↦ by
      rw [conjTranspose_txArrayMatrix_mul_apply,
        star_dotProduct_upaResponse_self (NeZero.pos (mH k)) (NeZero.pos (mV k))]
    have hG : ∀ z : Fin nIR → ℂ,
        vecNormSq (gainMatrix P_IR *ᵥ z) ≤ ‖P_IR.gain m₀‖ ^ 2 * vecNormSq z := by
      intro z
      rw [vecNormSq_def, vecNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [gainMatrix_def, Matrix.mulVec_diagonal, norm_mul, mul_pow]
      have hq : ‖P_IR.gain q‖ ≤ ‖P_IR.gain m₀‖ :=
        (ChannelPathData.isGainOrdered_iff P_IR).mp hOrd (Fin.mk_le_mk.mpr (Nat.zero_le q.val))
      have hq2 : ‖P_IR.gain q‖ ^ 2 ≤ ‖P_IR.gain m₀‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (P_IR.gain q), norm_nonneg (P_IR.gain m₀)]) hq
      exact mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
    calc vecNormSq (A_r *ᵥ (gainMatrix P_IR *ᵥ (A_tᴴ *ᵥ x)))
        ≤ (1 + εR k) * vecNormSq (gainMatrix P_IR *ᵥ (A_tᴴ *ᵥ x)) :=
          vecNormSq_mulVec_le_one_add_offDiag A_r hAr _
      _ ≤ (1 + εR k) * (‖P_IR.gain m₀‖ ^ 2 * vecNormSq (A_tᴴ *ᵥ x)) :=
          mul_le_mul_of_nonneg_left (hG _) (by linarith [offDiagNormSum_nonneg (A_rᴴ * A_r)])
      _ ≤ (1 + εR k) * (‖P_IR.gain m₀‖ ^ 2 * ((1 + εT k) * vecNormSq x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith [offDiagNormSum_nonneg (A_rᴴ * A_r)])
          exact mul_le_mul_of_nonneg_left
            (vecNormSq_conjTranspose_mulVec_le_one_add_offDiag A_t hAt x) (sq_nonneg _)
      _ = (1 + εR k) * ‖P_IR.gain m₀‖ ^ 2 * (1 + εT k) := by rw [hx_unit, mul_one]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim
    (Filter.Eventually.of_forall hlower_le) hupper_le

/-- **Proposition 1 (Eq. (15))**: With the closed-form IRS reflection matrix `Φ = diag(v)` aligned
to path `j` of `H_TI` and dominant path `0` of `H_IR`, both `‖q_j‖₂² → |α_{IR,0}|²` and
`|‖q_j‖₂² - λ₀(H_IRᴴ H_IR)| → 0` as `N_r, M → ∞`. -/
theorem proposition1_tendsto_norm_q_sq_sub_maxEigenvalue {ι : Type*} {l : Filter ι}
    {nIR nTI : ℕ} {rH rV mH mV : ι → ℕ} {ρ : ℝ}
    {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    [∀ k, NeZero (mH k)] [∀ k, NeZero (mV k)]
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hOrd : P_IR.IsGainOrdered)
    (hNonAliasR : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azR a) (P_IR.elR a) (P_IR.azR b) (P_IR.elR b))
    (hNonAliasT : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azT a) (P_IR.elT a) (P_IR.azT b) (P_IR.elT b))
    (j : Fin nTI) :
    let m₀ : Fin nIR := ⟨0, hnIR⟩
    let H_IR := fun k ↦ svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
    let Φ := fun k ↦ proposedIrsMatrix (mH k) (mV k) ρ
      (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀)
    let qj := fun k ↦ qVec (H_IR k) (Φ k)
      (upaResponse (mH k) (mV k) ρ (P_TI.azR j) (P_TI.elR j))
    Filter.Tendsto (fun k ↦ vecNormSq (qj k)) l (nhds (‖P_IR.gain m₀‖ ^ 2)) ∧
      Filter.Tendsto
        (fun k ↦ |vecNormSq (qj k) -
          (Matrix.isHermitian_conjTranspose_mul_self (H_IR k)).maxEigenvalue|)
        l (nhds 0) := by
  intro m₀ H_IR Φ qj
  have hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k :=
    Filter.Eventually.of_forall fun k ↦ ⟨NeZero.pos (mH k), NeZero.pos (mV k)⟩
  have hqj_eq : ∀ k, qj k = H_IR k *ᵥ upaResponse (mH k) (mV k) ρ (P_IR.azT m₀) (P_IR.elT m₀) := by
    intro k
    dsimp only [qj, Φ]
    rw [qVec_def, ← Matrix.mulVec_mulVec,
      proposedIrsMatrix_mulVec_upaResponse (NeZero.pos (mH k)) (NeZero.pos (mV k))]
  have hlim_q : Filter.Tendsto (fun k ↦ vecNormSq (qj k)) l (nhds (‖P_IR.gain m₀‖ ^ 2)) := by
    simp_rw [hqj_eq]
    exact vecNormSq_hir_mulVec_at_tendsto hrPos hmPos hrTop hmTop hNonAliasR hNonAliasT m₀
  have hlim_eig := tendsto_maxEigenvalue_hir_gram hrPos hrTop hmTop hnIR hOrd hNonAliasR hNonAliasT
  refine ⟨hlim_q, ?_⟩
  have hdiff := (hlim_q.sub hlim_eig).abs
  dsimp only [m₀] at hdiff
  simpa only [sub_self, abs_zero] using hdiff

/-- Uniform asymptotic upper bound on `‖q‖₂² = ‖H_IR Φ a_r(φ, θ)‖₂²` over all unit-modulus
diagonal IRS matrices `Φ` and arrival angles `(φ, θ)` as `N_r, M → ∞`. -/
theorem eventually_vecNormSq_qVec_le {ι : Type*} {l : Filter ι}
    {nIR : ℕ} {rH rV mH mV : ι → ℕ} {ρ : ℝ} {P_IR : ChannelPathData nIR}
    [∀ k, NeZero (mH k)] [∀ k, NeZero (mV k)]
    (hrPos : ∀ᶠ k in l, 0 < rH k ∧ 0 < rV k)
    (hrTop : Filter.Tendsto (fun k ↦ rH k * rV k) l Filter.atTop)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (hnIR : 0 < nIR) (hOrd : P_IR.IsGainOrdered)
    (hNonAliasR : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azR a) (P_IR.elR a) (P_IR.azR b) (P_IR.elR b))
    (hNonAliasT : ∀ a b : Fin nIR, a ≠ b →
      AnglePairNonAliased ρ (P_IR.azT a) (P_IR.elT a) (P_IR.azT b) (P_IR.elT b)) :
    ∀ᶠ k in l,
      ∀ (Φ : Matrix (Fin (mH k) × Fin (mV k)) (Fin (mH k) × Fin (mV k)) ℂ),
        IsUnitModulusDiag Φ → ∀ (φ θ : ℝ),
          vecNormSq (qVec (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR) Φ
            (upaResponse (mH k) (mV k) ρ φ θ)) ≤
            ‖P_IR.gain ⟨0, hnIR⟩‖ ^ 2 + 1 := by
  have hlim := tendsto_maxEigenvalue_hir_gram hrPos hrTop hmTop hnIR hOrd hNonAliasR hNonAliasT
  have hev : ∀ᶠ k in l,
      (Matrix.isHermitian_conjTranspose_mul_self
        (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)).maxEigenvalue <
        ‖P_IR.gain ⟨0, hnIR⟩‖ ^ 2 + 1 :=
    hlim.eventually_lt_const (lt_add_one _)
  filter_upwards [hev] with k hk Φ hΦ φ θ
  exact (lemma1_norm_q_sq_le _ hΦ ρ φ θ).trans hk.le

end Papers.arxiv_2105_13647

end
