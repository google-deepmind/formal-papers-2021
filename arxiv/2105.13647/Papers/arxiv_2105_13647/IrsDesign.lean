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

public import Papers.arxiv_2105_13647.IrsReflection

/-!
# IRS Coupling Matrix and Asymptotic Gram Expansion

This module formalizes the first half of Section III.B of `arXiv:2105.13647v5`:

- `diffFreqF`, `diffFreqG`, `irs_coupling_entry_eq_upaVec_dot`, `tendsto_irs_coupling_matrix`:
  exact UPA inner-product representation and Kronecker-delta limit of `C = (A_t^IR)ᴴ Φ A_r^TI`
  (Eqs. (16), (24)).
- `qVec_eq_sum_coupling`, `tendsto_vecNormSq_qVec_off_zero`,
  `tendsto_vecNormSq_qVec_target_sub`: off-index suppression `‖q_p‖₂² → 0` for `p ≠ j` and
  target-index convergence `q_j → α_{IR, m₀} a_r(IR, m₀)` (Eqs. (18), (21)).
- `tendsto_frobeniusNormSq_totalChannel_gram_proposed`: asymptotic Gram expansion of `H_tot H_totᴴ`
  under `Φ = proposedIrsMatrix` as `N_t, M → ∞` (Eq. (22)).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Part 1: Coupling Matrix `C = (A_t^IR)ᴴ Φ A_r^TI` & `q_p` Asymptotics (Eqs. (16)–(24)) -/

/-- Horizontal spatial frequency difference `f_{m, p}` defined below Eq. (16). -/
def diffFreqF {nIR nTI : ℕ} (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (m : Fin nIR) (p : Fin nTI) : ℝ :=
  Real.sin (P_IR.azT m) * Real.sin (P_IR.elT m) -
    Real.sin (P_TI.azR p) * Real.sin (P_TI.elR p)

theorem diffFreqF_def {nIR nTI : ℕ} (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (m : Fin nIR) (p : Fin nTI) :
    diffFreqF P_IR P_TI m p =
      Real.sin (P_IR.azT m) * Real.sin (P_IR.elT m) -
        Real.sin (P_TI.azR p) * Real.sin (P_TI.elR p) := by rfl

/-- Vertical spatial frequency difference `g_{m, p}` defined below Eq. (16). -/
def diffFreqG {nIR nTI : ℕ} (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (m : Fin nIR) (p : Fin nTI) : ℝ :=
  Real.cos (P_IR.elT m) - Real.cos (P_TI.elR p)

theorem diffFreqG_def {nIR nTI : ℕ} (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (m : Fin nIR) (p : Fin nTI) :
    diffFreqG P_IR P_TI m p = Real.cos (P_IR.elT m) - Real.cos (P_TI.elR p) := by rfl

/-- Exact UPA inner-product representation of the coupling matrix `C = (A_t^IR)ᴴ Φ A_r^TI`
(Eqs. (16) and (24)). -/
theorem irs_coupling_entry_eq_upaVec_dot {nIR nTI mH mV : ℕ} (hmH : 0 < mH) (hmV : 0 < mV)
    (ρ : ℝ) (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (m₀ m : Fin nIR) (j p : Fin nTI) :
    ((txArrayMatrix mH mV ρ P_IR)ᴴ *
        proposedIrsMatrix mH mV ρ (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀) *
        rxArrayMatrix mH mV ρ P_TI) m p =
      star (upaVec mH mV ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)) ⬝ᵥ
        upaVec mH mV ρ (diffFreqF P_IR P_TI m₀ j) (diffFreqG P_IR P_TI m₀ j) := by
  have hpos : (0 : ℝ) < ((mH * mV : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hmH hmV
  have hne : ((mH * mV : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hmH hmV).ne'
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, txArrayMatrix_apply, proposedIrsMatrix_def,
    Matrix.diagonal_mul, rxArrayMatrix_apply, irsSteeringVec_apply, dotProduct, Pi.star_apply,
    RCLike.star_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [upaResponse_apply, upaVec_def, map_mul, map_inv₀, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, neg_mul]
  have hmag : ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
      (((mH * mV : ℕ) : ℂ) *
        (((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
          ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹)) *
        ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹)) =
      ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
        ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) := by
    have hsq : ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
        ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) = ((mH * mV : ℕ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
    calc ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
          (((mH * mV : ℕ) : ℂ) *
            (((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
              ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹)) *
            ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹))
        = (((mH * mV : ℕ) : ℂ) *
            (((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
              ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹))) *
          (((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹)) := by ring
      _ = (((mH * mV : ℕ) : ℂ) * ((mH * mV : ℕ) : ℂ)⁻¹) *
          (((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹)) := by rw [hsq]
      _ = _ := by rw [mul_inv_cancel₀ hne, one_mul]
  have hexp :
      Complex.exp (-(Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * (Real.sin (P_IR.azT m) * Real.sin (P_IR.elT m)) +
            (u.2 : ℕ) * Real.cos (P_IR.elT m)) : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * (Real.sin (P_TI.azR j) * Real.sin (P_TI.elR j)) +
            (u.2 : ℕ) * Real.cos (P_TI.elR j)) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * (Real.sin (P_IR.azT m₀) * Real.sin (P_IR.elT m₀)) +
            (u.2 : ℕ) * Real.cos (P_IR.elT m₀)) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * (Real.sin (P_TI.azR p) * Real.sin (P_TI.elR p)) +
            (u.2 : ℕ) * Real.cos (P_TI.elR p)) : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * diffFreqF P_IR P_TI m p +
            (u.2 : ℕ) * diffFreqG P_IR P_TI m p) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * diffFreqF P_IR P_TI m₀ j +
            (u.2 : ℕ) * diffFreqG P_IR P_TI m₀ j) : ℝ) : ℂ)) := by
    simp only [← Complex.exp_add, diffFreqF_def, diffFreqG_def]
    congr 1; push_cast; ring
  calc _ = (((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
        (((mH * mV : ℕ) : ℂ) *
          (((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹)) *
          ((Real.sqrt ((mH * mV : ℕ) : ℝ) : ℂ)⁻¹))) *
      (Complex.exp (-(Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * (Real.sin (P_IR.azT m) * Real.sin (P_IR.elT m)) +
            (u.2 : ℕ) * Real.cos (P_IR.elT m)) : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * (Real.sin (P_TI.azR j) * Real.sin (P_TI.elR j)) +
            (u.2 : ℕ) * Real.cos (P_TI.elR j)) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * (Real.sin (P_IR.azT m₀) * Real.sin (P_IR.elT m₀)) +
            (u.2 : ℕ) * Real.cos (P_IR.elT m₀)) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi * ρ *
          ((u.1 : ℕ) * (Real.sin (P_TI.azR p) * Real.sin (P_TI.elR p)) +
            (u.2 : ℕ) * Real.cos (P_TI.elR p)) : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hmag, hexp]; ring

/-- Asymptotic Kronecker-delta convergence of the IRS coupling matrix
`C = (A_t^IR)ᴴ Φ A_r^TI → δ_{m, m₀} δ_{p, j}` as `M = mH * mV → ∞` (Eq. (24)). -/
theorem tendsto_irs_coupling_matrix {ι : Type*} {l : Filter ι}
    {nIR nTI : ℕ} {mH mV : ι → ℕ} {ρ : ℝ}
    {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (m₀ : Fin nIR) (j : Fin nTI)
    (hNonAlias : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (m₀, j) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI m₀ j) (diffFreqG P_IR P_TI m₀ j))
    (m : Fin nIR) (p : Fin nTI) :
    Filter.Tendsto
      (fun k ↦ ((txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ *
        proposedIrsMatrix (mH k) (mV k) ρ
          (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀) *
        rxArrayMatrix (mH k) (mV k) ρ P_TI) m p)
      l (nhds (if m = m₀ ∧ p = j then 1 else 0)) := by
  by_cases hmp : m = m₀ ∧ p = j
  · rcases hmp with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]
    refine tendsto_const_nhds.congr' (hmPos.mono fun k hk ↦ ?_)
    dsimp only
    rw [irs_coupling_entry_eq_upaVec_dot hk.1 hk.2, star_dotProduct_upaVec_self hk.1 hk.2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmp]
    have hne : (m, p) ≠ (m₀, j) := fun h ↦ hmp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    refine (tendsto_star_dotProduct_upaVec_zero hmPos hmTop (hNonAlias m p hne)).congr'
      (hmPos.mono fun k hk ↦
        (irs_coupling_entry_eq_upaVec_dot hk.1 hk.2 ρ P_IR P_TI m₀ m j p).symm)

theorem qVec_eq_sum_coupling {nIR nTI rH rV mH mV : ℕ} (ρ : ℝ)
    (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (Φ : Matrix (Fin mH × Fin mV) (Fin mH × Fin mV) ℂ) (p : Fin nTI) :
    qVec (svChannel rH rV mH mV ρ P_IR) Φ (upaResponse mH mV ρ (P_TI.azR p) (P_TI.elR p)) =
      ∑ m : Fin nIR,
        (P_IR.gain m *
          ((txArrayMatrix mH mV ρ P_IR)ᴴ * Φ * rxArrayMatrix mH mV ρ P_TI) m p) •
        upaResponse rH rV ρ (P_IR.azR m) (P_IR.elR m) := by
  funext u
  rw [qVec_def, svChannel_eq_mul_gain_mul_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    rxArrayMatrix_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm (P_IR.gain m * _)]
  congr 1
  simp only [gainMatrix_def, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, rxArrayMatrix_apply]

/-- Off-index suppression `‖q_p‖₂² → 0` for `p ≠ j` as `M = mH * mV → ∞`, uniformly in
`(rH, rV)` (Eq. (18)). -/
theorem tendsto_vecNormSq_qVec_off_zero {ι : Type*} {l : Filter ι}
    {nIR nTI : ℕ} {rH rV mH mV : ι → ℕ} {ρ : ℝ}
    {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (m₀ : Fin nIR) (j p : Fin nTI) (hpj : p ≠ j)
    (hNonAlias : ∀ (m : Fin nIR) (q : Fin nTI), (m, q) ≠ (m₀, j) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m q) (diffFreqG P_IR P_TI m q)
        (diffFreqF P_IR P_TI m₀ j) (diffFreqG P_IR P_TI m₀ j)) :
    Filter.Tendsto
      (fun k ↦
        vecNormSq (qVec (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
          (proposedIrsMatrix (mH k) (mV k) ρ
            (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀))
          (upaResponse (mH k) (mV k) ρ (P_TI.azR p) (P_TI.elR p))))
      l (nhds 0) := by
  let C := fun k ↦ (txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ *
    proposedIrsMatrix (mH k) (mV k) ρ (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀) *
    rxArrayMatrix (mH k) (mV k) ρ P_TI
  have hle : ∀ k,
      vecNormSq (qVec (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
        (proposedIrsMatrix (mH k) (mV k) ρ
          (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀))
        (upaResponse (mH k) (mV k) ρ (P_TI.azR p) (P_TI.elR p))) ≤
        (nIR : ℝ) * ∑ m : Fin nIR, ‖P_IR.gain m * C k m p‖ ^ 2 := by
    intro k
    rw [qVec_eq_sum_coupling]
    refine (vecNormSq_sum_le Finset.univ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg _)
    rw [vecNormSq_smul]
    exact mul_le_of_le_one_right (sq_nonneg _) (vecNormSq_upaResponse_le_one _ _ _ _ _)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _)
    (Filter.Eventually.of_forall hle) ?_
  have hsum := tendsto_sum_zero (Finset.univ : Finset (Fin nIR))
    (fun m k ↦ ‖P_IR.gain m * C k m p‖ ^ 2) fun m _ ↦ by
      have hc := tendsto_irs_coupling_matrix hmPos hmTop m₀ j hNonAlias m p
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hpj] at hc
      simpa only [mul_zero, norm_zero, zero_pow two_ne_zero] using
        ((hc.const_mul (P_IR.gain m)).norm).pow 2
  simpa only [mul_zero] using hsum.const_mul (nIR : ℝ)

/-- Target-index convergence `q_j → α_{IR, m₀} a_r(IR, m₀)` in `ℓ₂`-norm as `M = mH * mV → ∞`
(Eq. (21)). -/
theorem tendsto_vecNormSq_qVec_target_sub {ι : Type*} {l : Filter ι}
    {nIR nTI : ℕ} {rH rV mH mV : ι → ℕ} {ρ : ℝ}
    {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (m₀ : Fin nIR) (j : Fin nTI)
    (hNonAlias : ∀ (m : Fin nIR) (q : Fin nTI), (m, q) ≠ (m₀, j) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m q) (diffFreqG P_IR P_TI m q)
        (diffFreqF P_IR P_TI m₀ j) (diffFreqG P_IR P_TI m₀ j)) :
    Filter.Tendsto
      (fun k ↦
        vecNormSq (qVec (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
          (proposedIrsMatrix (mH k) (mV k) ρ
            (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀))
          (upaResponse (mH k) (mV k) ρ (P_TI.azR j) (P_TI.elR j)) -
          P_IR.gain m₀ • upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀)))
      l (nhds 0) := by
  let C := fun k ↦ (txArrayMatrix (mH k) (mV k) ρ P_IR)ᴴ *
    proposedIrsMatrix (mH k) (mV k) ρ (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀) *
    rxArrayMatrix (mH k) (mV k) ρ P_TI
  have hle : ∀ k,
      vecNormSq (qVec (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
        (proposedIrsMatrix (mH k) (mV k) ρ
          (P_TI.azR j) (P_TI.elR j) (P_IR.azT m₀) (P_IR.elT m₀))
        (upaResponse (mH k) (mV k) ρ (P_TI.azR j) (P_TI.elR j)) -
        P_IR.gain m₀ • upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀)) ≤
        (nIR : ℝ) * ∑ m : Fin nIR, ‖P_IR.gain m * (C k m j - if m = m₀ then 1 else 0)‖ ^ 2 := by
    intro k
    rw [qVec_eq_sum_coupling]
    have hdiag : P_IR.gain m₀ • upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀) =
        ∑ m : Fin nIR, (P_IR.gain m * (if m = m₀ then (1 : ℂ) else 0)) •
          upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m) := by
      simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hdiag, ← Finset.sum_sub_distrib]
    have hcongr : (∑ m : Fin nIR,
        ((P_IR.gain m * C k m j) • upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m) -
          (P_IR.gain m * if m = m₀ then 1 else 0) •
            upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m))) =
        ∑ m : Fin nIR, (P_IR.gain m * (C k m j - if m = m₀ then 1 else 0)) •
          upaResponse (rH k) (rV k) ρ (P_IR.azR m) (P_IR.elR m) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← sub_smul, ← mul_sub]
    rw [hcongr]
    refine (vecNormSq_sum_le Finset.univ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg _)
    rw [vecNormSq_smul]
    exact mul_le_of_le_one_right (sq_nonneg _) (vecNormSq_upaResponse_le_one _ _ _ _ _)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _)
    (Filter.Eventually.of_forall hle) ?_
  have hsum := tendsto_sum_zero (Finset.univ : Finset (Fin nIR))
    (fun m k ↦ ‖P_IR.gain m * (C k m j - if m = m₀ then 1 else 0)‖ ^ 2) fun m _ ↦ by
      have hc := tendsto_irs_coupling_matrix hmPos hmTop m₀ j hNonAlias m j
      have hsub : Filter.Tendsto (fun k ↦ C k m j - if m = m₀ then (1 : ℂ) else 0) l (nhds 0) := by
        have hc' : Filter.Tendsto (fun k ↦ C k m j) l (nhds (if m = m₀ then 1 else 0)) := by
          simpa only [and_true] using hc
        simpa only [sub_self] using
          hc'.sub (tendsto_const_nhds (x := if m = m₀ then (1 : ℂ) else 0))
      simpa only [mul_zero, norm_zero, zero_pow two_ne_zero] using
        ((hsub.const_mul (P_IR.gain m)).norm).pow 2
  simpa only [mul_zero] using hsum.const_mul (nIR : ℝ)

/-! ### Part 2: Asymptotic Gram Expansion (Eq. (22)) & Proposition 2 (Eqs. (19)–(20)) -/

private lemma vecNormSq_qVec_proposed_le {nIR nTI rH rV mH mV : ℕ}
    (hmH : 0 < mH) (hmV : 0 < mV) (ρ : ℝ)
    (P_IR : ChannelPathData nIR) (P_TI : ChannelPathData nTI)
    (m₀ : Fin nIR) (jStar j : Fin nTI) :
    vecNormSq (qVec (svChannel rH rV mH mV ρ P_IR)
      (proposedIrsMatrix mH mV ρ (P_TI.azR jStar) (P_TI.elR jStar) (P_IR.azT m₀) (P_IR.elT m₀))
      (upaResponse mH mV ρ (P_TI.azR j) (P_TI.elR j))) ≤
      (nIR : ℝ) * ∑ m : Fin nIR, ‖P_IR.gain m‖ ^ 2 := by
  rw [qVec_eq_sum_coupling]
  refine (vecNormSq_sum_le Finset.univ _).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (Nat.cast_nonneg _)
  rw [vecNormSq_smul]
  refine (mul_le_of_le_one_right (sq_nonneg _)
    (vecNormSq_upaResponse_le_one _ _ _ _ _)).trans ?_
  rw [norm_mul, mul_pow]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [irs_coupling_entry_eq_upaVec_dot hmH hmV]
  have hnorm : ‖star (upaVec mH mV ρ (diffFreqF P_IR P_TI m j) (diffFreqG P_IR P_TI m j)) ⬝ᵥ
      upaVec mH mV ρ (diffFreqF P_IR P_TI m₀ jStar) (diffFreqG P_IR P_TI m₀ jStar)‖ ≤ 1 := by
    refine (norm_star_dotProduct_le_sqrt_vecNormSq _ _).trans_eq ?_
    rw [vecNormSq_def, vecNormSq_def, sum_norm_sq_upaVec hmH hmV, sum_norm_sq_upaVec hmH hmV]
    norm_num
  nlinarith [norm_nonneg (star (upaVec mH mV ρ (diffFreqF P_IR P_TI m j)
    (diffFreqG P_IR P_TI m j)) ⬝ᵥ
    upaVec mH mV ρ (diffFreqF P_IR P_TI m₀ jStar) (diffFreqG P_IR P_TI m₀ jStar))]

private lemma tendsto_quad_cross_bounded {ι α₁ α₂ : Type*} {l : Filter ι}
    {tH tV : ι → ℕ} {ρ : ℝ}
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (s₁ : Finset α₁) (s₂ : α₁ → Finset α₂) (n₀ C : ℝ)
    (c : α₁ → α₂ → ℂ) (φ₁ θ₁ : α₁ → ℝ) (φ₂ θ₂ : α₂ → ℝ)
    (hna : ∀ a ∈ s₁, ∀ b ∈ s₂ a, AnglePairNonAliased ρ (φ₁ a) (θ₁ a) (φ₂ b) (θ₂ b)) :
    Filter.Tendsto (fun k ↦ 4 * (n₀ * ∑ a ∈ s₁, ((s₂ a).card : ℝ) * ∑ b ∈ s₂ a,
      ‖c a b * (star (upaResponse (tH k) (tV k) ρ (φ₁ a) (θ₁ a)) ⬝ᵥ
        upaResponse (tH k) (tV k) ρ (φ₂ b) (θ₂ b))‖ ^ 2 * C)) l (nhds 0) := by
  have hs := tendsto_sum_zero s₁
    (fun a k ↦ ((s₂ a).card : ℝ) * ∑ b ∈ s₂ a,
      ‖c a b * (star (upaResponse (tH k) (tV k) ρ (φ₁ a) (θ₁ a)) ⬝ᵥ
        upaResponse (tH k) (tV k) ρ (φ₂ b) (θ₂ b))‖ ^ 2 * C)
    fun a ha ↦ by
      have hin := tendsto_sum_zero (s₂ a)
        (fun b k ↦ ‖c a b * (star (upaResponse (tH k) (tV k) ρ (φ₁ a) (θ₁ a)) ⬝ᵥ
          upaResponse (tH k) (tV k) ρ (φ₂ b) (θ₂ b))‖ ^ 2 * C)
        fun b hb ↦ by
          have h0 := (tendsto_star_dotProduct_upaResponse_zero htPos htTop
            (hna a ha b hb)).const_mul (c a b)
          simpa only [mul_zero, norm_zero, zero_pow two_ne_zero, zero_mul] using
            ((h0.norm).pow 2).mul_const C
      simpa only [mul_zero] using hin.const_mul ((s₂ a).card : ℝ)
  simpa only [mul_zero] using (hs.const_mul n₀).const_mul 4

/-- Asymptotic Gram expansion under the proposed IRS reflection matrix `Φ = proposedIrsMatrix`:
`H_tot H_totᴴ` converges in Frobenius norm to the rank-`(N_path^TR + 1)` asymptotic Gram
matrix as `N_t, M → ∞` (Eq. (22)). -/
theorem tendsto_frobeniusNormSq_totalChannel_gram_proposed {ι : Type*} {l : Filter ι}
    {nTR nIR nTI : ℕ} {rH rV mH mV tH tV : ι → ℕ} {ρ : ℝ}
    {P_TR : ChannelPathData nTR} {P_IR : ChannelPathData nIR} {P_TI : ChannelPathData nTI}
    (hmPos : ∀ᶠ k in l, 0 < mH k ∧ 0 < mV k)
    (htPos : ∀ᶠ k in l, 0 < tH k ∧ 0 < tV k)
    (hmTop : Filter.Tendsto (fun k ↦ mH k * mV k) l Filter.atTop)
    (htTop : Filter.Tendsto (fun k ↦ tH k * tV k) l Filter.atTop)
    (hTR : ∀ s₁ s₂ : Fin nTR, s₁ ≠ s₂ →
      AnglePairNonAliased ρ (P_TR.azT s₁) (P_TR.elT s₁) (P_TR.azT s₂) (P_TR.elT s₂))
    (hTI : ∀ j₁ j₂ : Fin nTI, j₁ ≠ j₂ →
      AnglePairNonAliased ρ (P_TI.azT j₁) (P_TI.elT j₁) (P_TI.azT j₂) (P_TI.elT j₂))
    (hCross : ∀ (s : Fin nTR) (j : Fin nTI),
      AnglePairNonAliased ρ (P_TR.azT s) (P_TR.elT s) (P_TI.azT j) (P_TI.elT j))
    (m₀ : Fin nIR) (jStar : Fin nTI)
    (hNonAliasIrs : ∀ (m : Fin nIR) (p : Fin nTI), (m, p) ≠ (m₀, jStar) →
      SpatialFreqNonAliased ρ (diffFreqF P_IR P_TI m p) (diffFreqG P_IR P_TI m p)
        (diffFreqF P_IR P_TI m₀ jStar) (diffFreqG P_IR P_TI m₀ jStar)) :
    Filter.Tendsto
      (fun k ↦
        let H_TR := svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR
        let H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
        let H_TI := svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI
        let Φ := proposedIrsMatrix (mH k) (mV k) ρ
          (P_TI.azR jStar) (P_TI.elR jStar) (P_IR.azT m₀) (P_IR.elT m₀)
        let H_tot := totalChannel H_TR H_IR Φ H_TI
        let L_target :=
          (∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s))
              (star (upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s)))) +
          ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀))
              (star (upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀)))
        frobeniusNormSq (H_tot * H_totᴴ - L_target))
      l (nhds 0) := by
  let Cq : ℝ := (nIR : ℝ) * ∑ m : Fin nIR, ‖P_IR.gain m‖ ^ 2
  let C : ℝ := max 1 Cq * max 1 Cq
  let q : ∀ k, Fin nTI → Fin (rH k) × Fin (rV k) → ℂ := fun k j ↦
    qVec (svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR)
      (proposedIrsMatrix (mH k) (mV k) ρ
        (P_TI.azR jStar) (P_TI.elR jStar) (P_IR.azT m₀) (P_IR.elT m₀))
      (upaResponse (mH k) (mV k) ρ (P_TI.azR j) (P_TI.elR j))
  let aR : ∀ k, Fin nTR → Fin (rH k) × Fin (rV k) → ℂ := fun k s ↦
    upaResponse (rH k) (rV k) ρ (P_TR.azR s) (P_TR.elR s)
  let aIR : ∀ k, Fin (rH k) × Fin (rV k) → ℂ := fun k ↦
    upaResponse (rH k) (rV k) ρ (P_IR.azR m₀) (P_IR.elR m₀)
  let b1 : ι → ℝ := fun k ↦
    4 * ((nTR : ℝ) * ∑ s₁ : Fin nTR, ((Finset.univ.erase s₁).card : ℝ) *
      ∑ s₂ ∈ Finset.univ.erase s₁,
        ‖P_TR.gain s₁ * conj (P_TR.gain s₂) *
          (star (upaResponse (tH k) (tV k) ρ (P_TR.azT s₁) (P_TR.elT s₁)) ⬝ᵥ
            upaResponse (tH k) (tV k) ρ (P_TR.azT s₂) (P_TR.elT s₂))‖ ^ 2 * C) +
    4 * ((nTR : ℝ) * ∑ s : Fin nTR, (nTI : ℝ) * ∑ j : Fin nTI,
      ‖P_TR.gain s * conj (P_TI.gain j) *
        (star (upaResponse (tH k) (tV k) ρ (P_TR.azT s) (P_TR.elT s)) ⬝ᵥ
          upaResponse (tH k) (tV k) ρ (P_TI.azT j) (P_TI.elT j))‖ ^ 2 * C) +
    4 * ((nTI : ℝ) * ∑ j : Fin nTI, (nTR : ℝ) * ∑ s : Fin nTR,
      ‖P_TI.gain j * conj (P_TR.gain s) *
        (star (upaResponse (tH k) (tV k) ρ (P_TI.azT j) (P_TI.elT j)) ⬝ᵥ
          upaResponse (tH k) (tV k) ρ (P_TR.azT s) (P_TR.elT s))‖ ^ 2 * C) +
    4 * ((nTI : ℝ) * ∑ j₁ : Fin nTI, ((Finset.univ.erase j₁).card : ℝ) *
      ∑ j₂ ∈ Finset.univ.erase j₁,
        ‖P_TI.gain j₁ * conj (P_TI.gain j₂) *
          (star (upaResponse (tH k) (tV k) ρ (P_TI.azT j₁) (P_TI.elT j₁)) ⬝ᵥ
            upaResponse (tH k) (tV k) ρ (P_TI.azT j₂) (P_TI.elT j₂))‖ ^ 2 * C)
  let b2 : ι → ℝ := fun k ↦
    2 * (((nTI : ℝ) * ∑ j ∈ Finset.univ.erase jStar,
      ‖P_TI.gain j‖ ^ 4 * (vecNormSq (q k j)) ^ 2) +
    ‖P_TI.gain jStar‖ ^ 4 * (2 * (vecNormSq (q k jStar - P_IR.gain m₀ • aIR k) * Cq) +
      2 * (‖P_IR.gain m₀‖ ^ 2 * vecNormSq (q k jStar - P_IR.gain m₀ • aIR k))))
  have hb1 : Filter.Tendsto b1 l (nhds 0) := by
    have h1 := tendsto_quad_cross_bounded htPos htTop
      Finset.univ (fun s₁ ↦ Finset.univ.erase s₁) (nTR : ℝ) C
      (fun s₁ s₂ ↦ P_TR.gain s₁ * conj (P_TR.gain s₂))
      P_TR.azT P_TR.elT P_TR.azT P_TR.elT
      fun s₁ _ s₂ hs₂ ↦ hTR s₁ s₂ (Finset.ne_of_mem_erase hs₂).symm
    have h2 := tendsto_quad_cross_bounded htPos htTop
      Finset.univ (fun _ ↦ Finset.univ) (nTR : ℝ) C
      (fun s j ↦ P_TR.gain s * conj (P_TI.gain j))
      P_TR.azT P_TR.elT P_TI.azT P_TI.elT fun s _ j _ ↦ hCross s j
    have h3 := tendsto_quad_cross_bounded htPos htTop
      Finset.univ (fun _ ↦ Finset.univ) (nTI : ℝ) C
      (fun j s ↦ P_TI.gain j * conj (P_TR.gain s))
      P_TI.azT P_TI.elT P_TR.azT P_TR.elT fun j _ s _ ↦ (hCross s j).symm
    have h4 := tendsto_quad_cross_bounded htPos htTop
      Finset.univ (fun j₁ ↦ Finset.univ.erase j₁) (nTI : ℝ) C
      (fun j₁ j₂ ↦ P_TI.gain j₁ * conj (P_TI.gain j₂))
      P_TI.azT P_TI.elT P_TI.azT P_TI.elT
      fun j₁ _ j₂ hj₂ ↦ hTI j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm
    simp only [Finset.card_univ, Fintype.card_fin] at h2 h3
    simpa only [b1, add_zero] using ((h1.add h2).add h3).add h4
  have hb2 : Filter.Tendsto b2 l (nhds 0) := by
    have hoff := tendsto_sum_zero (Finset.univ.erase jStar)
      (fun j k ↦ ‖P_TI.gain j‖ ^ 4 * (vecNormSq (q k j)) ^ 2)
      fun j hj ↦ by
        have hq0 := tendsto_vecNormSq_qVec_off_zero (rH := rH) (rV := rV) hmPos hmTop m₀ jStar j
          (Finset.ne_of_mem_erase hj) hNonAliasIrs
        simpa only [zero_pow two_ne_zero, mul_zero] using ((hq0.pow 2).const_mul _)
    have htar := tendsto_vecNormSq_qVec_target_sub (rH := rH) (rV := rV)
      hmPos hmTop m₀ jStar hNonAliasIrs
    have htar1 := (htar.mul_const Cq).const_mul 2
    have hterm2 := (htar1.add
      ((htar.const_mul (‖P_IR.gain m₀‖ ^ 2)).const_mul 2)).const_mul (‖P_TI.gain jStar‖ ^ 4)
    have hsum := ((hoff.const_mul (nTI : ℝ)).add hterm2).const_mul 2
    simpa only [b2, mul_zero, zero_mul, add_zero] using hsum
  have hg : Filter.Tendsto (fun k ↦ 2 * b1 k + 2 * b2 k) l (nhds 0) := by
    simpa only [mul_zero, add_zero] using (hb1.const_mul 2).add (hb2.const_mul 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ frobeniusNormSq_nonneg _) ?_ hg
  filter_upwards [hmPos, htPos] with k hmk htk
  set H_TR := svChannel (rH k) (rV k) (tH k) (tV k) ρ P_TR
  set H_IR := svChannel (rH k) (rV k) (mH k) (mV k) ρ P_IR
  set H_TI := svChannel (mH k) (mV k) (tH k) (tV k) ρ P_TI
  set Φk := proposedIrsMatrix (mH k) (mV k) ρ
    (P_TI.azR jStar) (P_TI.elR jStar) (P_IR.azT m₀) (P_IR.elT m₀)
  set H_tot := totalChannel H_TR H_IR Φk H_TI
  set L_q :=
    (∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (aR k s) (star (aR k s))) +
    (∑ j : Fin nTI, ((‖P_TI.gain j‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (q k j) (star (q k j)))
  set L_target :=
    (∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (aR k s) (star (aR k s))) +
    ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
      Matrix.vecMulVec (aIR k) (star (aIR k))
  have htri : frobeniusNormSq (H_tot * H_totᴴ - L_target) ≤
      2 * frobeniusNormSq (H_tot * H_totᴴ - L_q) + 2 * frobeniusNormSq (L_q - L_target) := by
    have : H_tot * H_totᴴ - L_target = (H_tot * H_totᴴ - L_q) + (L_q - L_target) := by
      abel
    rw [this]
    exact frobeniusNormSq_add_le _ _
  have h1_le : frobeniusNormSq (H_tot * H_totᴴ - L_q) ≤ b1 k := by
    have hgram := frobeniusNormSq_totalChannel_gram_sub_le (ρ := ρ) htk.1 htk.2 P_TR P_TI H_IR Φk
    have hq_le : ∀ j : Fin nTI, vecNormSq (q k j) ≤ Cq :=
      fun j ↦ vecNormSq_qVec_proposed_le hmk.1 hmk.2 ρ P_IR P_TI m₀ jStar j
    have ha_le : ∀ s : Fin nTR, vecNormSq (aR k s) ≤ 1 :=
      fun s ↦ vecNormSq_upaResponse_le_one _ _ _ _ _
    have ha_C : ∀ s : Fin nTR, vecNormSq (aR k s) ≤ max 1 Cq :=
      fun s ↦ (ha_le s).trans (le_max_left _ _)
    have hq_C : ∀ j : Fin nTI, vecNormSq (q k j) ≤ max 1 Cq :=
      fun j ↦ (hq_le j).trans (le_max_right _ _)
    refine hgram.trans ?_
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_ <;>
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul (by first | exact ha_C _ | exact hq_C _)
              (by first | exact ha_C _ | exact hq_C _) (vecNormSq_nonneg _)
              (le_trans zero_le_one (le_max_left _ _)))
            (sq_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num)
  have h2_le : frobeniusNormSq (L_q - L_target) ≤ b2 k := by
    have hdiff : L_q - L_target =
        (∑ j ∈ Finset.univ.erase jStar, ((‖P_TI.gain j‖ ^ 2 : ℝ) : ℂ) •
          Matrix.vecMulVec (q k j) (star (q k j))) +
        ((‖P_TI.gain jStar‖ ^ 2 : ℝ) : ℂ) •
          (Matrix.vecMulVec (q k jStar) (star (q k jStar)) -
            Matrix.vecMulVec (P_IR.gain m₀ • aIR k) (star (P_IR.gain m₀ • aIR k))) := by
      dsimp only [L_q, L_target]
      have hsub_add : ((∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (aR k s) (star (aR k s))) +
          ∑ j : Fin nTI, ((‖P_TI.gain j‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (q k j) (star (q k j))) -
          ((∑ s : Fin nTR, ((‖P_TR.gain s‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (aR k s) (star (aR k s))) +
          ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (aIR k) (star (aIR k))) =
          (∑ j : Fin nTI, ((‖P_TI.gain j‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (q k j) (star (q k j))) -
          ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (aIR k) (star (aIR k)) := by abel
      rw [hsub_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ jStar)]
      have hscale : ((‖P_TI.gain jStar‖ ^ 2 * ‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (aIR k) (star (aIR k)) =
          ((‖P_TI.gain jStar‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (P_IR.gain m₀ • aIR k) (star (P_IR.gain m₀ • aIR k)) := by
        ext i u
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.smul_apply,
          Pi.star_apply, RCLike.star_def, map_mul, Complex.ofReal_mul]
        calc ((‖P_TI.gain jStar‖ ^ 2 : ℝ) : ℂ) * ((‖P_IR.gain m₀‖ ^ 2 : ℝ) : ℂ) *
              (aIR k i * conj (aIR k u))
            = ((‖P_TI.gain jStar‖ ^ 2 : ℝ) : ℂ) *
                ((P_IR.gain m₀ * conj (P_IR.gain m₀)) * (aIR k i * conj (aIR k u))) := by
                rw [Complex.mul_conj', ← Complex.ofReal_pow, mul_assoc]
          _ = _ := by ring
      rw [hscale, smul_sub]
      abel
    rw [hdiff]
    refine (frobeniusNormSq_add_le _ _).trans ?_
    rw [← mul_add]
    dsimp only [b2]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · refine (frobeniusNormSq_sum_le (Finset.univ.erase jStar) _).trans ?_
      refine mul_le_mul
        (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.erase jStar)))
        (Finset.sum_le_sum fun j _ ↦ ?_)
        (Finset.sum_nonneg fun _ _ ↦ frobeniusNormSq_nonneg _) (Nat.cast_nonneg _)
      rw [frobeniusNormSq_smul, frobeniusNormSq_vecMulVec_eq, vecNormSq_star]
      have hn : ‖((‖P_TI.gain j‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖P_TI.gain j‖ ^ 4 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring
      rw [hn, sq]
    · rw [frobeniusNormSq_smul]
      have hn : ‖((‖P_TI.gain jStar‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖P_TI.gain jStar‖ ^ 4 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring
      rw [hn]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
      have hv : Matrix.vecMulVec (q k jStar) (star (q k jStar)) -
          Matrix.vecMulVec (P_IR.gain m₀ • aIR k) (star (P_IR.gain m₀ • aIR k)) =
          Matrix.vecMulVec (q k jStar - P_IR.gain m₀ • aIR k) (star (q k jStar)) +
          Matrix.vecMulVec (P_IR.gain m₀ • aIR k) (star (q k jStar - P_IR.gain m₀ • aIR k)) := by
        ext i u
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
          Pi.star_apply, RCLike.star_def, map_sub]
        ring
      rw [hv]
      refine (frobeniusNormSq_add_le _ _).trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [frobeniusNormSq_vecMulVec_eq, vecNormSq_star]
        exact mul_le_mul_of_nonneg_left (vecNormSq_qVec_proposed_le hmk.1 hmk.2 ρ P_IR P_TI
          m₀ jStar jStar) (vecNormSq_nonneg _)
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [frobeniusNormSq_vecMulVec_eq, vecNormSq_star, vecNormSq_smul]
        refine mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _)
        exact mul_le_of_le_one_right (sq_nonneg _) (vecNormSq_upaResponse_le_one _ _ _ _ _)
  exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left h1_le (by norm_num))
    (mul_le_mul_of_nonneg_left h2_le (by norm_num)))

end Papers.arxiv_2105_13647

end
