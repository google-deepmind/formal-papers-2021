module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Peilan Wang, S. H. Song, Khaled B.
   Letaief, "Perceptive Mobile Network with Distributed Target Monitoring Terminals: Leaking
   Communication Energy for Sensing", arXiv:2112.14391 (v2), https://arxiv.org/abs/2112.14391.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14391.ZFTransmitter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beam Synthesis Transmitter and MVDR Receive Beamformer

This module formalizes Section IV.A.2 (Eqs. 42–51, Propositions 2–3, Remarks 3–4), Appendix C
(Eqs. 61–68), and Section IV.B (Eqs. 52–53) of `arXiv:2112.14391v2`, building on `ZFTransmitter`
and `SystemModel` under standard Lean axioms.

## Main declarations

* `fPerp`, `conjTranspose_Hc_mulVec_fPerp`, `vecInner_aTt_fPerp`,
  `conjTranspose_zfPrecoder_mulVec_fPerp`, `vecInner_zfPrecoderCol_fPerp`, `vecNormSq_fPerp`:
  null-space projection beamformer $\mathbf{f}_\perp$, zero-interference and unit-gain identities,
  ZF orthogonality, and squared norm $\|\mathbf{f}_\perp\|^2 = 1 / C_b$.
* `bsynCommBlock`, `bsynRadarBlock`, `bsynPrecoder`, `ueSINR_bsyn`, `alphaStar`,
  `ueSINR_bsyn_alphaStar`, `frobNormSq_bsyn_blocks`, `frobNormSq_bsynPrecoder`,
  `frobNormSq_bsynPrecoder_le_P_iff`:
  Beam Synthesis (B-syn) unified precoder $\mathbf{F}_{\mathrm{B\text{-}syn}}$, UE SINR, equal-rate
  weight $\alpha_\star$, and transmit power budget equivalence.
* `bsynTargetPower`, `PqCoeff`, `CtgtCoeff`, `bsynTargetPower_eq_cross_add_Ctgt`,
  `bsynTargetPower_zero_beta`, `optimalBeta`, `optimalNu`, `bsynMaxTargetPower`,
  `bsynTargetPower_le_bsynMaxTargetPower`, `bsynTargetPower_optimalBeta_eq`,
  `bsynTargetPower_eq_bsynMaxTargetPower_iff`, `paperPrintedBeta_suboptimal_counterexample`:
  Proposition 2 / Appendix C global optimality and uniqueness over
  $\|\boldsymbol{\beta}\|^2 + \|\boldsymbol{\nu}\|^2 \le P_q$, dedicated-sensing baseline
  $C_{\mathrm{tgt}}$, and complex-channel counterexample to the printed un-conjugated numerator.
* `bsynMaxTargetPower_sub_zfTargetPower`, `zfTargetPower_le_bsynMaxTargetPower`,
  `bsynMaxTargetPower_eq_zfTargetPower_iff`, `zfPrecoder_conjTranspose_mulVec_eq_zero_iff`,
  `bsynMaxTargetPower_eq_zfTargetPower_iff_Hc`, `bsynTargetPower_zero_sensing_streams_eq_max`,
  `integral_normSq_targetBasebandSignal_bsyn`, `integral_normSq_targetBasebandSignal_zfIsac`:
  Proposition 3 closed-form sensing power gain of B-syn over ZF-ISAC, Remarks 3–4 zero-gain and
  zero-dedicated-stream ($N_s = K$) optimality, and second-moment expectation bridges.
* `effectiveSCNR`, `radarSCNR_eq_effectiveSCNR`, `mvdrReceiver`, `mvdrReceiver_distortionless`,
  `mvdrReceiver_variance`, `mvdrReceiver_min_variance`, `mvdrReceiver_min_variance_eq_iff`,
  `effectiveSCNR_mvdrReceiver`, `effectiveSCNR_le_mvdrReceiver`,
  `effectiveSCNR_eq_mvdrReceiver_iff`, `radarSCNR_le_mvdr_clutterNoiseCov`:
  Section IV.B MVDR receive beamformer on canonical `Matrix.PosDef` covariance matrices, exact
  uniqueness characterizations, and direct bridges to `SystemModel.radarSCNR` and
  `SystemModel.clutterNoiseCov`.
* `intended_domain_linear_transceiver_nonvacuity`:
  joint multi-antenna PMN-TMT non-vacuity witness with genuine clutter and strict B-syn gain.

## Source correspondence

* Section IV.A.1 (Eq. 41), Section IV.A.2, Eqs. (42)–(51) (`\label{Fbs}`, Proposition 2
  `\label{Ptgt}`, Eq. 48, Proposition 3 `\label{ineq}`, Remarks 3–4), Appendix C, Eqs.
  (61)–(68), and Section IV.B, Eqs. (52)–(53) of `ISAC_PMN_test2.tex` (`arXiv:2112.14391v2`).

## Formalization notes

* In Section IV.A.2, Proposition 2 (Eq. 48, line 717) and Appendix C (Eq. 65,
  line 1274), the $i$-th entry of $\mathbf{a}_{\mathrm{tgt}}$ is printed as
  $\mathbf{f}_{\mathrm{ZF}, i}^\mathrm{H}\mathbf{a}_T(\phi_t)$ (with denominator
  $\|\mathbf{F}_{\mathrm{ZF}}\mathbf{a}_T(\phi_t)\|$), whereas Appendix C (Eq. 61,
  line 1236) and Section V.B (line 902) require the conjugate
  $\mathbf{a}_T^\mathrm{H}(\phi_t)\mathbf{f}_{\mathrm{ZF}, i}$ and denominator
  $\|\mathbf{F}_{\mathrm{ZF}}^\mathrm{H}\mathbf{a}_T(\phi_t)\|$ (`optimalBeta`); see
  `paperPrintedBeta_suboptimal_counterexample`.
-/

public section

namespace Papers.arxiv_2112_14391

open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Section IV.A.2 — Null-Space Projection and Beam Synthesis Precoder -/

/-- Null-space projection vector $\mathbf{f}_\perp \in \mathbb{C}^{N_t}$ directed towards the
sensing target in $\mathrm{col}(\mathbf{H}_c)^\perp$. -/
noncomputable def fPerp {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) :
    Fin Nt → ℂ :=
  ((CbCoeff Hc aTt : ℂ)⁻¹) • (aTt - Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt)))
theorem fPerp_def {Nt K : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) :
    fPerp Hc aTt = ((CbCoeff Hc aTt : ℂ)⁻¹) •
      (aTt - Hc *ᵥ ((gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt))) := by rfl

/-- Null-space orthogonality $\mathbf{H}_c^\mathrm{H}\mathbf{f}_\perp = \mathbf{0}$. -/
theorem conjTranspose_Hc_mulVec_fPerp {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) : Hcᴴ *ᵥ fPerp Hc aTt = 0 := by
  rw [fPerp_def, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← gramMatrix_def,
    Matrix.mulVec_mulVec, gramMatrix_mul_inv hHc, Matrix.one_mulVec, sub_self, smul_zero]

/-- Columnwise orthogonality $\mathbf{h}_{c,k}^\mathrm{H}\mathbf{f}_\perp = 0$. -/
theorem vecInner_col_fPerp {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) (k : Fin K) :
    vecInner (precoderCol Hc k) (fPerp Hc aTt) = 0 := by
  rw [← conjTranspose_mulVec_apply, conjTranspose_Hc_mulVec_fPerp hHc, Pi.zero_apply]

/-- Unit directional gain $\mathbf{a}_T^\mathrm{H}(\phi_t)\mathbf{f}_\perp = 1$. -/
theorem vecInner_aTt_fPerp {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt)
    (hCb : CbCoeff Hc aTt ≠ 0) : vecInner aTt (fPerp Hc aTt) = 1 := by
  rw [fPerp_def, vecInner_smul_right, vecInner_sub_right, ha.vecInner_self,
    vecInner_Hc_gramInv_Hc_eq_one_sub_Cb hHc aTt]
  have hCbC : (CbCoeff Hc aTt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCb
  push_cast; field_simp; ring

/-- Orthogonality $\mathbf{F}_{\mathrm{ZF}}^\mathrm{H}\mathbf{f}_\perp = \mathbf{0}$. -/
theorem conjTranspose_zfPrecoder_mulVec_fPerp {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) :
    (zfPrecoder P Hc)ᴴ *ᵥ fPerp Hc aTt = 0 := by
  rw [zfPrecoder_def, Matrix.conjTranspose_smul, Matrix.smul_mulVec, Matrix.conjTranspose_mul,
    ← Matrix.mulVec_mulVec, conjTranspose_Hc_mulVec_fPerp hHc, Matrix.mulVec_zero, smul_zero]

/-- Columnwise ZF orthogonality $\mathbf{f}_{\mathrm{ZF}, k}^\mathrm{H}\mathbf{f}_\perp = 0$. -/
theorem vecInner_zfPrecoderCol_fPerp {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) (k : Fin K) :
    vecInner (precoderCol (zfPrecoder P Hc) k) (fPerp Hc aTt) = 0 := by
  rw [← conjTranspose_mulVec_apply, conjTranspose_zfPrecoder_mulVec_fPerp P hHc, Pi.zero_apply]

/-- Squared Euclidean norm $\|\mathbf{f}_\perp\|^2 = 1 / C_b$. -/
theorem vecNormSq_fPerp {Nt K : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt)
    (hCb : CbCoeff Hc aTt ≠ 0) : vecNormSq (fPerp Hc aTt) = 1 / CbCoeff Hc aTt := by
  rw [fPerp_def, vecNormSq_smul, map_inv₀, Complex.normSq_ofReal,
    ← CbCoeff_eq_vecNormSq_residual hHc ha]
  field_simp

/-- Beam Synthesis communication block $\mathbf{F}_{\mathrm{B\text{-}syn}, c}$. -/
noncomputable def bsynCommBlock {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) : Matrix (Fin Nt) (Fin K) ℂ :=
  Matrix.of fun m i ↦ α i * zfPrecoder P Hc m i + β i * fPerp Hc aTt m
theorem bsynCommBlock_def {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (α β : Fin K → ℂ) : bsynCommBlock P Hc aTt α β =
      Matrix.of fun m i ↦ α i * zfPrecoder P Hc m i + β i * fPerp Hc aTt m := by rfl
@[simp] theorem bsynCommBlock_apply {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (m : Fin Nt) (i : Fin K) :
    bsynCommBlock P Hc aTt α β m i = α i * zfPrecoder P Hc m i + β i * fPerp Hc aTt m := by rfl
theorem precoderCol_bsynCommBlock {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (i : Fin K) :
    precoderCol (bsynCommBlock P Hc aTt α β) i =
      α i • precoderCol (zfPrecoder P Hc) i + β i • fPerp Hc aTt := by ext m; simp

/-- Beam Synthesis dedicated sensing block $\mathbf{F}_{\mathrm{B\text{-}syn}, R}$. -/
noncomputable def bsynRadarBlock {Nt K NsR : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (ν : Fin NsR → ℂ) : Matrix (Fin Nt) (Fin NsR) ℂ :=
  Matrix.of fun m j ↦ ν j * fPerp Hc aTt m
theorem bsynRadarBlock_def {Nt K NsR : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (ν : Fin NsR → ℂ) :
    bsynRadarBlock Hc aTt ν = Matrix.of fun m j ↦ ν j * fPerp Hc aTt m := by rfl
@[simp] theorem bsynRadarBlock_apply {Nt K NsR : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (ν : Fin NsR → ℂ) (m : Fin Nt) (j : Fin NsR) :
    bsynRadarBlock Hc aTt ν m j = ν j * fPerp Hc aTt m := by rfl
theorem precoderCol_bsynRadarBlock {Nt K NsR : ℕ} (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (ν : Fin NsR → ℂ) (j : Fin NsR) :
    precoderCol (bsynRadarBlock Hc aTt ν) j = ν j • fPerp Hc aTt := by ext m; simp

/-- Unified Beam Synthesis precoder $\mathbf{F}_{\mathrm{B\text{-}syn}} =
[\mathbf{F}_{\mathrm{B\text{-}syn}, c}, \mathbf{F}_{\mathrm{B\text{-}syn}, R}]$. -/
noncomputable def bsynPrecoder {Nt K NsR : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    Matrix (Fin Nt) (Fin K ⊕ Fin NsR) ℂ :=
  precoderMatrix (bsynCommBlock P Hc aTt α β) (bsynRadarBlock Hc aTt ν)
theorem bsynPrecoder_def {Nt K NsR : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ)
    (α β : Fin K → ℂ) (ν : Fin NsR → ℂ) : bsynPrecoder P Hc aTt α β ν =
      precoderMatrix (bsynCommBlock P Hc aTt α β) (bsynRadarBlock Hc aTt ν) := by rfl
@[simp] theorem commBlock_bsynPrecoder {Nt K NsR : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    commBlock (bsynPrecoder P Hc aTt α β ν) = bsynCommBlock P Hc aTt α β :=
  commBlock_precoderMatrix _ _
@[simp] theorem radarBlock_bsynPrecoder {Nt K NsR : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    radarBlock (bsynPrecoder P Hc aTt α β ν) = bsynRadarBlock Hc aTt ν :=
  radarBlock_precoderMatrix _ _

theorem vecInner_col_bsynCommBlock {Nt K : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (k i : Fin K) :
    vecInner (precoderCol Hc k) (precoderCol (bsynCommBlock P Hc aTt α β) i) =
      if k = i then α k * (zfScale P Hc : ℂ) else 0 := by
  rw [precoderCol_bsynCommBlock, vecInner_add_right, vecInner_smul_right, vecInner_smul_right,
    vecInner_col_zfPrecoder P hHc k i, vecInner_col_fPerp hHc aTt k, mul_zero, add_zero]
  split_ifs with hki
  · subst hki; rfl
  · exact mul_zero _

theorem vecInner_col_bsynRadarBlock {Nt K NsR : ℕ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) (ν : Fin NsR → ℂ) (k : Fin K)
    (j : Fin NsR) : vecInner (precoderCol Hc k) (precoderCol (bsynRadarBlock Hc aTt ν) j) = 0 := by
  rw [precoderCol_bsynRadarBlock, vecInner_smul_right, vecInner_col_fPerp hHc aTt k, mul_zero]

/-- Under B-syn, the SINR of the $k$-th UE is $\gamma_k = |\alpha_k|^2 \mu^2 / \sigma_c^2$. -/
theorem ueSINR_bsyn {Nt K NsR : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (ν : Fin NsR → ℂ)
    (σcSq : ℝ) (k : Fin K) :
    ueSINR (precoderCol Hc k) (bsynCommBlock P Hc aTt α β) (bsynRadarBlock Hc aTt ν) σcSq k =
      Complex.normSq (α k) * zfScale P Hc ^ 2 / σcSq := by
  have hMUI : multiUserInterference (precoderCol Hc k) (bsynCommBlock P Hc aTt α β) k = 0 := by
    rw [multiUserInterference_def]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [vecInner_col_bsynCommBlock P hHc aTt α β k i]; simp [(Finset.ne_of_mem_erase hi).symm]
  have hSI : sensingInterference (precoderCol Hc k) (bsynRadarBlock Hc aTt ν) = 0 := by
    rw [sensingInterference_def, vecNormSq_conjTranspose_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [vecInner_col_bsynRadarBlock hHc aTt ν k j, Complex.normSq_zero]
  rw [ueSINR_of_zero_interference _ _ _ _ _ hMUI hSI, vecInner_col_bsynCommBlock P hHc aTt α β k k]
  simp [Complex.normSq_ofReal, sq]

/-- Equal-rate communication weight $\alpha_\star = \sqrt{\Gamma \sigma_c^2 / \mu^2}$. -/
noncomputable def alphaStar {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) : ℝ :=
  Real.sqrt (Γ * σcSq / zfScale P Hc ^ 2)
theorem alphaStar_def {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) :
    alphaStar P Γ σcSq Hc = Real.sqrt (Γ * σcSq / zfScale P Hc ^ 2) := by rfl
theorem alphaStar_nonneg {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) :
    0 ≤ alphaStar P Γ σcSq Hc := Real.sqrt_nonneg _
theorem alphaStar_sq {Nt K : ℕ} (P : ℝ) {Γ σcSq : ℝ} (Hc : Matrix (Fin Nt) (Fin K) ℂ) (hΓ : 0 ≤ Γ)
    (hσ : 0 ≤ σcSq) : alphaStar P Γ σcSq Hc ^ 2 = Γ * σcSq / zfScale P Hc ^ 2 :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hΓ hσ) (sq_nonneg _))
theorem alphaStar_pos {Nt K : ℕ} [NeZero K] {P Γ σcSq : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) (hP : 0 < P) (hΓ : 0 < Γ) (hσ : 0 < σcSq) :
    0 < alphaStar P Γ σcSq Hc :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hΓ hσ) (pow_pos (zfScale_pos hHc hP) 2))

/-- Equal-rate B-syn guarantees $\gamma_k = \Gamma$ for every UE $k$. -/
theorem ueSINR_bsyn_alphaStar {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ)
    (β : Fin K → ℂ) (ν : Fin NsR → ℂ) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 < σcSq) (k : Fin K) :
    ueSINR (precoderCol Hc k) (bsynCommBlock P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) β)
        (bsynRadarBlock Hc aTt ν) σcSq k = Γ := by
  have hμ : zfScale P Hc ≠ 0 := ne_of_gt (zfScale_pos hHc hP)
  rw [ueSINR_bsyn P hHc, Complex.normSq_ofReal, ← sq, alphaStar_sq P Hc hΓ (le_of_lt hσ),
    div_mul_cancel₀ _ (pow_ne_zero 2 hμ), mul_div_cancel_right₀ Γ (ne_of_gt hσ)]

/-- Total transmit power decomposition of the B-syn communication and sensing blocks. -/
theorem frobNormSq_bsyn_blocks {Nt K NsR : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt)
    (hCb : CbCoeff Hc aTt ≠ 0) (α0 : ℝ) (β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    frobNormSq (bsynCommBlock P Hc aTt (fun _ ↦ (α0 : ℂ)) β) +
        frobNormSq (bsynRadarBlock Hc aTt ν) =
      α0 ^ 2 * frobNormSq (zfPrecoder P Hc) + (vecNormSq β + vecNormSq ν) / CbCoeff Hc aTt := by
  rw [frobNormSq_eq_sum_vecNormSq_col, frobNormSq_eq_sum_vecNormSq_col,
    frobNormSq_eq_sum_vecNormSq_col]
  have hrad : (∑ j : Fin NsR, vecNormSq (precoderCol (bsynRadarBlock Hc aTt ν) j)) =
      vecNormSq ν / CbCoeff Hc aTt := by
    rw [vecNormSq_def, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [precoderCol_bsynRadarBlock, vecNormSq_smul, vecNormSq_fPerp hHc ha hCb, one_div]
  have hcomm : (∑ i : Fin K, vecNormSq (precoderCol (bsynCommBlock P Hc aTt (fun _ ↦ (α0 : ℂ)) β)
      i)) = α0 ^ 2 * (∑ i : Fin K, vecNormSq (precoderCol (zfPrecoder P Hc) i)) +
        vecNormSq β / CbCoeff Hc aTt := by
    rw [vecNormSq_def, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [precoderCol_bsynCommBlock]
    have horth : vecInner ((α0 : ℂ) • precoderCol (zfPrecoder P Hc) i) (β i • fPerp Hc aTt) = 0 :=
      by rw [vecInner_smul_left, vecInner_smul_right, vecInner_zfPrecoderCol_fPerp P hHc aTt i,
        mul_zero, mul_zero]
    rw [vecNormSq_add_of_vecInner_eq_zero horth, vecNormSq_real_smul, vecNormSq_smul,
      vecNormSq_fPerp hHc ha hCb, one_div]
  rw [hcomm, hrad, add_assoc, add_div]

/-- Total transmit power $\|\mathbf{F}_{\mathrm{B\text{-}syn}}\|_F^2 =
\alpha_0^2 P + (\|\boldsymbol{\beta}\|^2 + \|\boldsymbol{\nu}\|^2) / C_b$. -/
theorem frobNormSq_bsynPrecoder {Nt K NsR : ℕ} [NeZero K] {P : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt) (hP : 0 ≤ P)
    (hCb : CbCoeff Hc aTt ≠ 0) (α0 : ℝ) (β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    frobNormSq (bsynPrecoder P Hc aTt (fun _ ↦ (α0 : ℂ)) β ν) =
      α0 ^ 2 * P + (vecNormSq β + vecNormSq ν) / CbCoeff Hc aTt := by
  rw [bsynPrecoder_def, frobNormSq_precoderMatrix, frobNormSq_bsyn_blocks P hHc ha hCb,
    frobNormSq_zfPrecoder hHc hP]

/-! ### Section IV.A.2 & Appendix C — Proposition 2 Optimal B-syn Power Allocation -/

/-- Overall B-syn transmit power towards the sensing target. -/
noncomputable def bsynTargetPower {Nt K NsR : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (ν : Fin NsR → ℂ) : ℝ :=
  overallBeamPattern aTt (bsynPrecoder P Hc aTt α β ν)
theorem bsynTargetPower_def {Nt K NsR : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    bsynTargetPower P Hc aTt α β ν = overallBeamPattern aTt (bsynPrecoder P Hc aTt α β ν) := by
  rfl

theorem bsynTargetPower_eq_blocks {Nt K NsR : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    bsynTargetPower P Hc aTt α β ν =
      overallBeamPattern aTt (bsynCommBlock P Hc aTt α β) +
        overallBeamPattern aTt (bsynRadarBlock Hc aTt ν) := by
  rw [bsynTargetPower_def, overallBeamPattern_eq_sum_streamBeamPattern,
    overallBeamPattern_eq_sum_streamBeamPattern, overallBeamPattern_eq_sum_streamBeamPattern,
    Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ congrArg (streamBeamPattern aTt) (by
    ext m; simp [bsynPrecoder_def])

/-- Residual power budget $P_q = (P - \Gamma \sigma_c^2 \Re(\mathrm{tr}(
(\mathbf{H}_c^\mathrm{H}\mathbf{H}_c)^{-1}))) C_b$ for $(\boldsymbol{\beta}, \boldsymbol{\nu})$. -/
noncomputable def PqCoeff {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : ℝ :=
  (P - Γ * σcSq * (Matrix.trace (gramMatrix Hc)⁻¹).re) * CbCoeff Hc aTt
theorem PqCoeff_def {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) :
    PqCoeff P Γ σcSq Hc aTt =
      (P - Γ * σcSq * (Matrix.trace (gramMatrix Hc)⁻¹).re) * CbCoeff Hc aTt := by rfl

/-- Baseline target power term $C_{\mathrm{tgt}}$ in the B-syn expansion. -/
noncomputable def CtgtCoeff {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : ℝ :=
  Γ * σcSq * (vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re +
    PqCoeff P Γ σcSq Hc aTt
theorem CtgtCoeff_def {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : CtgtCoeff P Γ σcSq Hc aTt = Γ * σcSq *
      (vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re +
      PqCoeff P Γ σcSq Hc aTt := by rfl

private theorem frobNormSq_bsynPrecoder_alphaStar {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq)
    (hCb : CbCoeff Hc aTt ≠ 0) (β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    frobNormSq (bsynPrecoder P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) β ν) =
      Γ * σcSq * (Matrix.trace (gramMatrix Hc)⁻¹).re +
        (vecNormSq β + vecNormSq ν) / CbCoeff Hc aTt := by
  have htr : (Matrix.trace (gramMatrix Hc)⁻¹).re ≠ 0 := ne_of_gt (trace_gramMatrix_inv_re_pos hHc)
  have hPne : P ≠ 0 := ne_of_gt hP
  rw [frobNormSq_bsynPrecoder hHc ha (le_of_lt hP) hCb, alphaStar_sq P Hc hΓ hσ,
    zfScale_sq hHc (le_of_lt hP)]
  congr 1; field_simp

/-- Equivalence of $\|\mathbf{F}_{\mathrm{B\text{-}syn}}\|_F^2 \le P$ and
$\|\boldsymbol{\beta}\|^2 + \|\boldsymbol{\nu}\|^2 \le P_q$. -/
theorem frobNormSq_bsynPrecoder_le_P_iff {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq)
    (hCb : 0 < CbCoeff Hc aTt) (β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    frobNormSq (bsynPrecoder P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) β ν) ≤ P ↔
      vecNormSq β + vecNormSq ν ≤ PqCoeff P Γ σcSq Hc aTt := by
  rw [frobNormSq_bsynPrecoder_alphaStar hHc ha hP hΓ hσ (ne_of_gt hCb), PqCoeff_def,
    ← le_sub_iff_add_le', div_le_iff₀ hCb]

/-- Equivalence of $\|\mathbf{F}_{\mathrm{B\text{-}syn}}\|_F^2 = P$ and
$\|\boldsymbol{\beta}\|^2 + \|\boldsymbol{\nu}\|^2 = P_q$. -/
theorem frobNormSq_bsynPrecoder_eq_P_iff {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq)
    (hCb : CbCoeff Hc aTt ≠ 0) (β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    frobNormSq (bsynPrecoder P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) β ν) = P ↔
      vecNormSq β + vecNormSq ν = PqCoeff P Γ σcSq Hc aTt := by
  rw [frobNormSq_bsynPrecoder_alphaStar hHc ha hP hΓ hσ hCb, PqCoeff_def]
  constructor <;> intro h
  · have hsub : (vecNormSq β + vecNormSq ν) / CbCoeff Hc aTt =
        P - Γ * σcSq * (Matrix.trace (gramMatrix Hc)⁻¹).re := by linarith
    rw [← hsub, div_mul_cancel₀ _ hCb]
  · rw [h, mul_div_cancel_right₀ _ hCb]; ring

private theorem bsynTargetPower_expand {Nt K NsR : ℕ} (P : ℝ) {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt)
    (hCb : CbCoeff Hc aTt ≠ 0) (α0 : ℝ) (β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    bsynTargetPower P Hc aTt (fun _ ↦ (α0 : ℂ)) β ν =
      α0 ^ 2 * vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) +
        2 * α0 * (∑ i : Fin K, (star (β i) * vecInner aTt (precoderCol (zfPrecoder P Hc) i)).re) +
        vecNormSq β + vecNormSq ν := by
  rw [bsynTargetPower_eq_blocks, overallBeamPattern_eq_sum_streamBeamPattern,
    overallBeamPattern_eq_sum_streamBeamPattern]
  have hrad : (∑ j : Fin NsR, streamBeamPattern aTt (precoderCol (bsynRadarBlock Hc aTt ν) j)) =
      vecNormSq ν := by
    rw [vecNormSq_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [streamBeamPattern_def, precoderCol_bsynRadarBlock, vecInner_smul_right,
      vecInner_aTt_fPerp hHc ha hCb, mul_one]
  have hcomm : (∑ i : Fin K, streamBeamPattern aTt (precoderCol (bsynCommBlock P Hc aTt
      (fun _ ↦ (α0 : ℂ)) β) i)) = α0 ^ 2 * vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) +
        2 * α0 * (∑ i : Fin K, (star (β i) * vecInner aTt (precoderCol (zfPrecoder P Hc) i)).re) +
        vecNormSq β := by
    rw [vecNormSq_conjTranspose_mulVec, vecNormSq_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [streamBeamPattern_def, precoderCol_bsynCommBlock, vecInner_add_right, vecInner_smul_right,
      vecInner_smul_right, vecInner_aTt_fPerp hHc ha hCb, mul_one]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hcomm, hrad]

private theorem sum_alphaStar_zf_target_eq {Nt K : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ)
    (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq) :
    alphaStar P Γ σcSq Hc ^ 2 * vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) = Γ * σcSq *
      (vecInner aTt (Hc *ᵥ (((gramMatrix Hc)⁻¹ * (gramMatrix Hc)⁻¹) *ᵥ (Hcᴴ *ᵥ aTt)))).re := by
  rw [alphaStar_sq P Hc hΓ hσ, vecNormSq_zfPrecoder_conjTranspose_mulVec P hHc aTt, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (zfScale_pos hHc hP)))]

/-- Target transmit power expansion under $\|\boldsymbol{\beta}\|^2 + \|\boldsymbol{\nu}\|^2 =
P_q$. -/
theorem bsynTargetPower_eq_cross_add_Ctgt {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq)
    (hCb : CbCoeff Hc aTt ≠ 0) {β : Fin K → ℂ} {ν : Fin NsR → ℂ}
    (hq : vecNormSq β + vecNormSq ν = PqCoeff P Γ σcSq Hc aTt) :
    bsynTargetPower P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) β ν =
      2 * alphaStar P Γ σcSq Hc *
        (∑ i : Fin K, (star (β i) * vecInner aTt (precoderCol (zfPrecoder P Hc) i)).re) +
        CtgtCoeff P Γ σcSq Hc aTt := by
  rw [bsynTargetPower_expand P hHc ha hCb (alphaStar P Γ σcSq Hc) β ν,
    sum_alphaStar_zf_target_eq hHc aTt hP hΓ hσ, add_assoc, hq, CtgtCoeff_def]; ring

/-- Dedicated-sensing baseline ($\boldsymbol{\beta} = \mathbf{0}$, $\|\boldsymbol{\nu}\|^2 = P_q$):
the target transmit power equals $C_{\mathrm{tgt}}$. -/
theorem bsynTargetPower_zero_beta {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq)
    (hCb : CbCoeff Hc aTt ≠ 0) {ν : Fin NsR → ℂ} (hν : vecNormSq ν = PqCoeff P Γ σcSq Hc aTt) :
    bsynTargetPower P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) 0 ν =
      CtgtCoeff P Γ σcSq Hc aTt := by
  have hq : vecNormSq (0 : Fin K → ℂ) + vecNormSq ν = PqCoeff P Γ σcSq Hc aTt := by
    rw [vecNormSq_zero, zero_add, hν]
  rw [bsynTargetPower_eq_cross_add_Ctgt hHc ha hP hΓ hσ hCb hq]; simp

private noncomputable def bsynTargetVec {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : Fin K → ℂ :=
  fun i ↦ vecInner aTt (precoderCol (zfPrecoder P Hc) i)
private theorem vecNormSq_bsynTargetVec {Nt K : ℕ} (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) :
    vecNormSq (bsynTargetVec P Hc aTt) = vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) := by
  rw [vecNormSq_def, vecNormSq_conjTranspose_mulVec]; rfl

/-- Optimal dedicated sensing weights $\boldsymbol{\nu}^\star = \mathbf{0}$. -/
def optimalNu {NsR : ℕ} : Fin NsR → ℂ := 0
@[simp] theorem vecNormSq_optimalNu {NsR : ℕ} : vecNormSq (optimalNu (NsR := NsR)) = 0 :=
  vecNormSq_zero

/-- Optimal communication leakage weights $\boldsymbol{\beta}^\star \in \mathbb{C}^K$ in B-syn,
using the repaired conjugate target response
$\mathbf{a}_T^\mathrm{H}(\phi_t)\mathbf{f}_{\mathrm{ZF}, i}$. -/
noncomputable def optimalBeta {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : Fin K → ℂ :=
  fun i ↦ ((Real.sqrt (PqCoeff P Γ σcSq Hc aTt) /
    Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) : ℝ) : ℂ) *
    vecInner aTt (precoderCol (zfPrecoder P Hc) i)
theorem optimalBeta_def {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : optimalBeta P Γ σcSq Hc aTt = fun i ↦
      ((Real.sqrt (PqCoeff P Γ σcSq Hc aTt) /
        Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) : ℝ) : ℂ) *
        vecInner aTt (precoderCol (zfPrecoder P Hc) i) := by rfl
@[simp] theorem optimalBeta_apply {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (i : Fin K) : optimalBeta P Γ σcSq Hc aTt i =
      ((Real.sqrt (PqCoeff P Γ σcSq Hc aTt) /
        Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) : ℝ) : ℂ) *
        vecInner aTt (precoderCol (zfPrecoder P Hc) i) := by rfl
private theorem optimalBeta_eq_smul {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : optimalBeta P Γ σcSq Hc aTt = ((Real.sqrt (PqCoeff P Γ σcSq Hc aTt) /
      Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) : ℝ) : ℂ) • bsynTargetVec P Hc aTt := by
  ext i; rfl

/-- Maximum B-syn target transmit power
$P_{\mathrm{B\text{-}syn,tgt}}^\star = 2 \alpha_\star \sqrt{P_q}
\|\mathbf{F}_{\mathrm{ZF}}^\mathrm{H}\mathbf{a}_T(\phi_t)\| + C_{\mathrm{tgt}}$. -/
noncomputable def bsynMaxTargetPower {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : ℝ :=
  2 * alphaStar P Γ σcSq Hc * Real.sqrt (PqCoeff P Γ σcSq Hc aTt) *
    Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) + CtgtCoeff P Γ σcSq Hc aTt
theorem bsynMaxTargetPower_def {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : bsynMaxTargetPower P Γ σcSq Hc aTt =
      2 * alphaStar P Γ σcSq Hc * Real.sqrt (PqCoeff P Γ σcSq Hc aTt) *
        Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) + CtgtCoeff P Γ σcSq Hc aTt := by rfl

private theorem re_vecInner_le_sqrt_Pq_mul_norm {Nt K NsR : ℕ} {P Γ σcSq : ℝ}
    (Hc : Matrix (Fin Nt) (Fin K) ℂ) (aTt : Fin Nt → ℂ) {β : Fin K → ℂ} {ν : Fin NsR → ℂ}
    (hq : vecNormSq β + vecNormSq ν ≤ PqCoeff P Γ σcSq Hc aTt) :
    (∑ i : Fin K, (star (β i) * vecInner aTt (precoderCol (zfPrecoder P Hc) i)).re) ≤
      Real.sqrt (PqCoeff P Γ σcSq Hc aTt) * Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) := by
  have hsum : (∑ i : Fin K, (star (β i) * vecInner aTt (precoderCol (zfPrecoder P Hc) i)).re) =
      (vecInner β (bsynTargetVec P Hc aTt)).re := by
    simp [vecInner_apply, bsynTargetVec, Complex.re_sum]
  rw [hsum]
  have hre : (vecInner β (bsynTargetVec P Hc aTt)).re ≤
      Real.sqrt (Complex.normSq (vecInner β (bsynTargetVec P Hc aTt))) := by
    have hsq : (vecInner β (bsynTargetVec P Hc aTt)).re ^ 2 ≤
        Complex.normSq (vecInner β (bsynTargetVec P Hc aTt)) := by
      rw [Complex.normSq_apply]; linarith [sq_nonneg (vecInner β (bsynTargetVec P Hc aTt)).im]
    exact le_trans (le_abs_self _) (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq)
  have hcs : Complex.normSq (vecInner β (bsynTargetVec P Hc aTt)) ≤
      PqCoeff P Γ σcSq Hc aTt * vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) := by
    have h1 := normSq_vecInner_le β (bsynTargetVec P Hc aTt)
    rw [vecNormSq_bsynTargetVec] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith [vecNormSq_nonneg ν])
      (vecNormSq_nonneg _))
  rw [← Real.sqrt_mul (le_trans (add_nonneg (vecNormSq_nonneg β) (vecNormSq_nonneg ν)) hq)]
  exact le_trans hre (Real.sqrt_le_sqrt hcs)

/-- Global optimality upper bound over the full feasible ball
$\|\boldsymbol{\beta}\|^2 + \|\boldsymbol{\nu}\|^2 \le P_q$. -/
theorem bsynTargetPower_le_bsynMaxTargetPower {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq)
    (hCb : CbCoeff Hc aTt ≠ 0) {β : Fin K → ℂ} {ν : Fin NsR → ℂ}
    (hq : vecNormSq β + vecNormSq ν ≤ PqCoeff P Γ σcSq Hc aTt) :
    bsynTargetPower P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) β ν ≤
      bsynMaxTargetPower P Γ σcSq Hc aTt := by
  rw [bsynTargetPower_expand P hHc ha hCb (alphaStar P Γ σcSq Hc) β ν,
    sum_alphaStar_zf_target_eq hHc aTt hP hΓ hσ, bsynMaxTargetPower_def, CtgtCoeff_def]
  have hmul := mul_le_mul_of_nonneg_left (re_vecInner_le_sqrt_Pq_mul_norm Hc aTt hq)
    (mul_nonneg zero_le_two (alphaStar_nonneg P Γ σcSq Hc))
  linarith

/-- Exact power budget identity $\|\boldsymbol{\beta}^\star\|^2 + \|\boldsymbol{\nu}^\star\|^2 =
P_q$. -/
theorem vecNormSq_optimalBeta {Nt K NsR : ℕ} {P Γ σcSq : ℝ} (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (hPq : 0 ≤ PqCoeff P Γ σcSq Hc aTt)
    (haT : 0 < vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) :
    vecNormSq (optimalBeta P Γ σcSq Hc aTt) + vecNormSq (optimalNu (NsR := NsR)) =
      PqCoeff P Γ σcSq Hc aTt := by
  rw [vecNormSq_optimalNu, add_zero, optimalBeta_eq_smul, vecNormSq_real_smul,
    vecNormSq_bsynTargetVec, div_pow, Real.sq_sqrt hPq, Real.sq_sqrt (le_of_lt haT),
    div_mul_cancel₀ _ (ne_of_gt haT)]

/-- The optimal allocation $(\boldsymbol{\beta}^\star, \boldsymbol{\nu}^\star)$ attains
$P_{\mathrm{B\text{-}syn,tgt}}^\star$. -/
theorem bsynTargetPower_optimalBeta_eq {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq)
    (hCb : CbCoeff Hc aTt ≠ 0) (hPq : 0 ≤ PqCoeff P Γ σcSq Hc aTt)
    (haT : 0 < vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) :
    bsynTargetPower P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) (optimalBeta P Γ σcSq Hc aTt)
        (optimalNu (NsR := NsR)) = bsynMaxTargetPower P Γ σcSq Hc aTt := by
  have hq := vecNormSq_optimalBeta (NsR := NsR) Hc aTt hPq haT
  rw [bsynTargetPower_eq_cross_add_Ctgt hHc ha hP hΓ hσ hCb hq, bsynMaxTargetPower_def]
  set N := vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)
  have hsum : (∑ i : Fin K, (star (optimalBeta P Γ σcSq Hc aTt i) *
      vecInner aTt (precoderCol (zfPrecoder P Hc) i)).re) =
      Real.sqrt (PqCoeff P Γ σcSq Hc aTt) * Real.sqrt N := by
    have h1 : (∑ i : Fin K, (star (optimalBeta P Γ σcSq Hc aTt i) *
        vecInner aTt (precoderCol (zfPrecoder P Hc) i)).re) =
        (Real.sqrt (PqCoeff P Γ σcSq Hc aTt) / Real.sqrt N) * N := by
      have hN_eq : N = vecNormSq (bsynTargetVec P Hc aTt) := (vecNormSq_bsynTargetVec P Hc aTt).symm
      conv_rhs => rhs; rw [hN_eq]
      rw [vecNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [optimalBeta_apply, Complex.star_def, map_mul, Complex.conj_ofReal, mul_assoc,
        mul_comm (conj _) _, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
      rfl
    rw [h1]
    have hsqrtN : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr haT)
    calc (Real.sqrt (PqCoeff P Γ σcSq Hc aTt) / Real.sqrt N) * N
        = (Real.sqrt (PqCoeff P Γ σcSq Hc aTt) / Real.sqrt N) * (Real.sqrt N * Real.sqrt N) := by
          rw [Real.mul_self_sqrt (le_of_lt haT)]
      _ = Real.sqrt (PqCoeff P Γ σcSq Hc aTt) * Real.sqrt N := by
          rw [← mul_assoc, div_mul_cancel₀ _ hsqrtN]
  rw [hsum]; ring

/-- Uniqueness of the optimal B-syn leakage allocation over the feasible ball
$\|\boldsymbol{\beta}\|^2 + \|\boldsymbol{\nu}\|^2 \le P_q$. -/
theorem bsynTargetPower_eq_bsynMaxTargetPower_iff {Nt K NsR : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 < Γ) (hσ : 0 < σcSq)
    (hCb : 0 < CbCoeff Hc aTt) (hPq : 0 < PqCoeff P Γ σcSq Hc aTt)
    (haT : (zfPrecoder P Hc)ᴴ *ᵥ aTt ≠ 0) {β : Fin K → ℂ} {ν : Fin NsR → ℂ}
    (hq : vecNormSq β + vecNormSq ν ≤ PqCoeff P Γ σcSq Hc aTt) :
    bsynTargetPower P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ)) β ν =
        bsynMaxTargetPower P Γ σcSq Hc aTt ↔
      β = optimalBeta P Γ σcSq Hc aTt ∧ ν = 0 := by
  have hN : 0 < vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) := (vecNormSq_pos_iff _).mpr haT
  constructor
  · intro heq
    set v := bsynTargetVec P Hc aTt
    set Pq := PqCoeff P Γ σcSq Hc aTt
    set N := vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)
    have h2αpos : 0 < 2 * alphaStar P Γ σcSq Hc :=
      mul_pos zero_lt_two (alphaStar_pos hHc hP hΓ hσ)
    have hcs := re_vecInner_le_sqrt_Pq_mul_norm Hc aTt hq
    have hsum_eq : (∑ i : Fin K, (star (β i) * vecInner aTt (precoderCol (zfPrecoder P Hc) i)).re)
        = (vecInner β v).re := by simp [vecInner_apply, v, bsynTargetVec, Complex.re_sum]
    rw [bsynTargetPower_expand P hHc ha (ne_of_gt hCb) (alphaStar P Γ σcSq Hc) β ν,
      sum_alphaStar_zf_target_eq hHc aTt hP (le_of_lt hΓ) (le_of_lt hσ),
      bsynMaxTargetPower_def, CtgtCoeff_def] at heq
    have hmul_le := mul_le_mul_of_nonneg_left hcs (le_of_lt h2αpos)
    have hq_eq : vecNormSq β + vecNormSq ν = Pq := by linarith
    have hre_eq : (vecInner β v).re = Real.sqrt Pq * Real.sqrt N :=
      mul_left_cancel₀ (ne_of_gt h2αpos) (by rw [← hsum_eq]; linarith)
    set c : ℝ := Real.sqrt Pq / Real.sqrt N
    have hsqrtN : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
    have hc_prod : c * (Real.sqrt Pq * Real.sqrt N) = Pq := by
      dsimp [c]; field_simp; exact Real.sq_sqrt (le_of_lt hPq)
    have hc2N : c ^ 2 * N = Pq := by
      dsimp [c]
      rw [div_pow, Real.sq_sqrt (le_of_lt hPq), Real.sq_sqrt (le_of_lt hN),
        div_mul_cancel₀ _ (ne_of_gt hN)]
    have hdiff_zero : vecNormSq (β - optimalBeta P Γ σcSq Hc aTt) + vecNormSq ν = 0 := by
      rw [optimalBeta_eq_smul, vecNormSq_sub, vecInner_smul_right, Complex.re_ofReal_mul,
        vecNormSq_real_smul, vecNormSq_bsynTargetVec]
      change vecNormSq β - 2 * (c * (vecInner β v).re) + c ^ 2 * N + vecNormSq ν = 0
      rw [hre_eq, hc_prod, hc2N]; linarith
    have hβ0 : vecNormSq (β - optimalBeta P Γ σcSq Hc aTt) = 0 := by
      linarith [vecNormSq_nonneg (β - optimalBeta P Γ σcSq Hc aTt), vecNormSq_nonneg ν]
    have hν0 : vecNormSq ν = 0 := by
      linarith [vecNormSq_nonneg (β - optimalBeta P Γ σcSq Hc aTt), vecNormSq_nonneg ν]
    exact ⟨sub_eq_zero.mp ((vecNormSq_eq_zero_iff _).mp hβ0), (vecNormSq_eq_zero_iff _).mp hν0⟩
  · rintro ⟨rfl, rfl⟩
    exact bsynTargetPower_optimalBeta_eq hHc ha hP (le_of_lt hΓ) (le_of_lt hσ) (ne_of_gt hCb)
      (le_of_lt hPq) hN

/-- Un-conjugated weight formula with $\mathbf{f}_{\mathrm{ZF}, i}^\mathrm{H}\mathbf{a}_T(\phi_t)$
in the numerator (as printed in Proposition 2, Eq. 48, line 717). -/
noncomputable def paperPrintedBeta {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : Fin K → ℂ :=
  fun i ↦ ((Real.sqrt (PqCoeff P Γ σcSq Hc aTt) /
    Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) : ℝ) : ℂ) *
    vecInner (precoderCol (zfPrecoder P Hc) i) aTt
theorem paperPrintedBeta_def {Nt K : ℕ} (P Γ σcSq : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) : paperPrintedBeta P Γ σcSq Hc aTt = fun i ↦
      ((Real.sqrt (PqCoeff P Γ σcSq Hc aTt) /
        Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) : ℝ) : ℂ) *
        vecInner (precoderCol (zfPrecoder P Hc) i) aTt := by rfl

private noncomputable def witnessHc : Matrix (Fin 2) (Fin 1) ℂ :=
  let s : ℝ := 1 / Real.sqrt 2
  Matrix.of fun m _ ↦ if m = 0 then (s : ℂ) * Complex.I else s
private def witnessATt : Fin 2 → ℂ := fun m ↦ if m = 0 then 1 else 0

private theorem witness_props :
    gramMatrix witnessHc = 1 ∧ IsUnit (gramMatrix witnessHc).det ∧
    (gramMatrix witnessHc)⁻¹ = 1 ∧ IsUnitSteering witnessATt ∧
    (Matrix.trace (gramMatrix witnessHc)⁻¹).re = 1 ∧
    witnessHcᴴ *ᵥ witnessATt = (fun _ ↦ -((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) ∧
    witnessHcᴴ *ᵥ witnessATt ≠ 0 ∧ CbCoeff witnessHc witnessATt = 1 / 2 ∧
    (vecInner witnessATt (witnessHc *ᵥ (((gramMatrix witnessHc)⁻¹ * (gramMatrix witnessHc)⁻¹) *ᵥ
      (witnessHcᴴ *ᵥ witnessATt)))).re = 1 / 2 ∧ CaCoeff witnessHc witnessATt = 2 := by
  set s : ℝ := 1 / Real.sqrt 2
  have hss : s * s = 1 / 2 := by
    have : s ^ 2 = 1 / 2 := by dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hG : gramMatrix witnessHc = 1 := by
    ext i j; fin_cases i; fin_cases j; rw [gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [witnessHc, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.isValue, h10, ↓reduceIte,
      map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Matrix.one_apply]
    have hcalc : ((s : ℂ) * -Complex.I) * ((s : ℂ) * Complex.I) + (s : ℂ) * (s : ℂ) =
        ((s * s + s * s : ℝ) : ℂ) := by
      push_cast; have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (s : ℂ) * -Complex.I * ((s : ℂ) * Complex.I) + (s : ℂ) * (s : ℂ)
          = -(s : ℂ) * (s : ℂ) * (Complex.I * Complex.I) + (s : ℂ) * (s : ℂ) := by ring
        _ = (s : ℂ) * (s : ℂ) + (s : ℂ) * (s : ℂ) := by rw [hI]; ring
    rw [hcalc, hss]; norm_num
  have hHc : IsUnit (gramMatrix witnessHc).det := by rw [hG, Matrix.det_one]; exact isUnit_one
  have hGinv : (gramMatrix witnessHc)⁻¹ = 1 := by
    calc (gramMatrix witnessHc)⁻¹ = 1 * (gramMatrix witnessHc)⁻¹ := (Matrix.one_mul _).symm
      _ = gramMatrix witnessHc * (gramMatrix witnessHc)⁻¹ := by rw [hG]
      _ = 1 := gramMatrix_mul_inv hHc
  have haTt : IsUnitSteering witnessATt := by
    rw [isUnitSteering_iff, vecNormSq_def, Fin.sum_univ_two]; simp [witnessATt]
  have htr : (Matrix.trace (gramMatrix witnessHc)⁻¹).re = 1 := by
    rw [hGinv, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hHc_aTt : witnessHcᴴ *ᵥ witnessATt = fun _ ↦ -(s : ℂ) * Complex.I := by
    ext k; fin_cases k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [witnessHc, witnessATt, s]
  have hHc_aTt_ne : witnessHcᴴ *ᵥ witnessATt ≠ 0 := by
    intro h0
    have h1 : -(s : ℂ) * Complex.I = 0 := by simpa [hHc_aTt] using congrFun h0 0
    have h2 : s = 0 := Complex.ofReal_eq_zero.mp
      (neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero))
    nlinarith [hss]
  have hCb : CbCoeff witnessHc witnessATt = 1 / 2 := by
    rw [CbCoeff_def, vecInner_mulVec, hGinv, Matrix.one_mulVec, vecInner_self_re, hHc_aTt,
      vecNormSq_def, Fin.sum_univ_one]
    simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_I,
      mul_one]; linarith [hss]
  have hquad2 : (vecInner witnessATt (witnessHc *ᵥ (((gramMatrix witnessHc)⁻¹ *
      (gramMatrix witnessHc)⁻¹) *ᵥ (witnessHcᴴ *ᵥ witnessATt)))).re = 1 / 2 := by
    rw [← vecNormSq_gramMatrix_inv_mulVec hHc, hGinv, Matrix.one_mulVec, hHc_aTt, vecNormSq_def,
      Fin.sum_univ_one]
    simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_I,
      mul_one]; linarith [hss]
  have hCa : CaCoeff witnessHc witnessATt = 2 := by rw [CaCoeff_def, htr, hquad2, hCb]; norm_num
  exact ⟨hG, hHc, hGinv, haTt, htr, hHc_aTt, hHc_aTt_ne, hCb, hquad2, hCa⟩

/-- Complex-channel counterexample showing that `paperPrintedBeta` is strictly suboptimal
(achieving target power $0$) while `optimalBeta` attains the global maximum $2$. -/
theorem paperPrintedBeta_suboptimal_counterexample :
    ∃ (Hc : Matrix (Fin 2) (Fin 1) ℂ) (aTt : Fin 2 → ℂ),
      IsUnit (gramMatrix Hc).det ∧ IsUnitSteering aTt ∧ 0 < CbCoeff Hc aTt ∧
      0 < PqCoeff 2 1 1 Hc aTt ∧ 0 < vecNormSq ((zfPrecoder 2 Hc)ᴴ *ᵥ aTt) ∧
      bsynMaxTargetPower 2 1 1 Hc aTt = 2 ∧
      bsynTargetPower 2 Hc aTt (fun _ ↦ (alphaStar 2 1 1 Hc : ℂ))
        (optimalBeta 2 1 1 Hc aTt) (optimalNu (NsR := 1)) = 2 ∧
      bsynTargetPower 2 Hc aTt (fun _ ↦ (alphaStar 2 1 1 Hc : ℂ))
        (paperPrintedBeta 2 1 1 Hc aTt) (optimalNu (NsR := 1)) = 0 := by
  refine ⟨witnessHc, witnessATt, ?_⟩
  rcases witness_props with ⟨_, hHc, hGinv, haTt, htr, _, _, hCb, hquad2, _⟩
  set s : ℝ := 1 / Real.sqrt 2
  have hss : s * s = 1 / 2 := by
    have : s ^ 2 = 1 / 2 := by dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hμ : zfScale 2 witnessHc = Real.sqrt 2 := by rw [zfScale_def, htr, div_one]
  have hFzf : zfPrecoder 2 witnessHc = Matrix.of (fun m _ ↦ if m = 0 then Complex.I else 1) := by
    have hsqrt2 : (Real.sqrt 2 : ℂ) * (s : ℂ) = 1 := by
      dsimp [s]; rw [← Complex.ofReal_mul, mul_one_div,
        div_self (ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)), Complex.ofReal_one]
    ext m j; fin_cases j
    rw [zfPrecoder_def, hμ, hGinv, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    fin_cases m
    · dsimp [witnessHc]
      rw [← mul_assoc]
      exact (congrArg (· * Complex.I) hsqrt2).trans (one_mul _)
    · dsimp [witnessHc]
      exact hsqrt2
  have hinner_zf : vecInner witnessATt (precoderCol (zfPrecoder 2 witnessHc) 0) = Complex.I := by
    rw [vecInner_apply, Fin.sum_univ_two, hFzf]; simp [witnessATt]
  have hnorm_zf : vecNormSq ((zfPrecoder 2 witnessHc)ᴴ *ᵥ witnessATt) = 1 := by
    rw [vecNormSq_conjTranspose_mulVec, Fin.sum_univ_one, hinner_zf, Complex.normSq_I]
  have hPq : PqCoeff 2 1 1 witnessHc witnessATt = 1 / 2 := by rw [PqCoeff_def, htr, hCb]; norm_num
  have hCtgt : CtgtCoeff 2 1 1 witnessHc witnessATt = 1 := by
    rw [CtgtCoeff_def, hquad2, hPq]; norm_num
  have hα : alphaStar 2 1 1 witnessHc = s := by
    rw [alphaStar_def, hμ, Real.sq_sqrt (by positivity), one_mul, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
  have hmax : bsynMaxTargetPower 2 1 1 witnessHc witnessATt = 2 := by
    rw [bsynMaxTargetPower_def, hα, hPq, hnorm_zf, Real.sqrt_one, mul_one, hCtgt,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    change 2 * s * s + 1 = 2; linarith [hss]
  have hopt : bsynTargetPower 2 witnessHc witnessATt (fun _ ↦ (alphaStar 2 1 1 witnessHc : ℂ))
      (optimalBeta 2 1 1 witnessHc witnessATt) (optimalNu (NsR := 1)) = 2 := by
    rw [bsynTargetPower_optimalBeta_eq hHc haTt zero_lt_two zero_le_one zero_le_one
      (by rw [hCb]; norm_num) (by rw [hPq]; norm_num) (by rw [hnorm_zf]; exact zero_lt_one), hmax]
  have hprinted_beta : paperPrintedBeta 2 1 1 witnessHc witnessATt =
      fun _ ↦ -(s : ℂ) * Complex.I := by
    ext k; fin_cases k
    have hrev : vecInner (precoderCol (zfPrecoder 2 witnessHc) 0) witnessATt = -Complex.I := by
      rw [← star_vecInner witnessATt, hinner_zf, Complex.star_def, Complex.conj_I]
    dsimp [paperPrintedBeta]
    rw [hPq, hnorm_zf, Real.sqrt_one, div_one, hrev, Real.sqrt_div zero_le_one, Real.sqrt_one]
    change (s : ℂ) * (-Complex.I) = -(s : ℂ) * Complex.I; ring
  have hprinted_q : vecNormSq (paperPrintedBeta 2 1 1 witnessHc witnessATt) +
      vecNormSq (optimalNu (NsR := 1)) = PqCoeff 2 1 1 witnessHc witnessATt := by
    rw [vecNormSq_optimalNu, add_zero, hprinted_beta, hPq, vecNormSq_def, Fin.sum_univ_one]
    simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_I,
      mul_one]; linarith [hss]
  have hprinted : bsynTargetPower 2 witnessHc witnessATt (fun _ ↦ (alphaStar 2 1 1 witnessHc : ℂ))
      (paperPrintedBeta 2 1 1 witnessHc witnessATt) (optimalNu (NsR := 1)) = 0 := by
    rw [bsynTargetPower_eq_cross_add_Ctgt hHc haTt zero_lt_two zero_le_one zero_le_one
      (by rw [hCb]; norm_num) hprinted_q, Fin.sum_univ_one, hprinted_beta, hinner_zf, hα, hCtgt]
    have hre : (star (-(s : ℂ) * Complex.I) * Complex.I).re = -s := by simp
    rw [hre]; linarith
  exact ⟨hHc, haTt, by rw [hCb]; norm_num, by rw [hPq]; norm_num,
    by rw [hnorm_zf]; exact zero_lt_one, hmax, hopt, hprinted⟩

/-! ### Section IV.A.2 — Proposition 3 and Remark 3: B-syn vs. ZF-ISAC Gain -/

/-- Proposition 3: exact closed-form target-power improvement of B-syn over ZF-ISAC. -/
theorem bsynMaxTargetPower_sub_zfTargetPower {Nt K : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ)
    (hP : 0 < P) (hCb : CbCoeff Hc aTt ≠ 0) (hPq : 0 ≤ PqCoeff P Γ σcSq Hc aTt) :
    bsynMaxTargetPower P Γ σcSq Hc aTt - zfTargetPower P Γ σcSq Hc aTt =
      2 * Γ * σcSq / zfScale P Hc ^ 2 * vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) +
        2 * Real.sqrt (Γ * σcSq * PqCoeff P Γ σcSq Hc aTt / zfScale P Hc ^ 2) *
          Real.sqrt (vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)) := by
  have hμ : zfScale P Hc ≠ 0 := ne_of_gt (zfScale_pos hHc hP)
  have hdiff : CtgtCoeff P Γ σcSq Hc aTt - zfTargetPower P Γ σcSq Hc aTt =
      2 * Γ * σcSq / zfScale P Hc ^ 2 * vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) := by
    rw [CtgtCoeff_def, PqCoeff_def, zfTargetPower_def, CaCoeff_def,
      vecNormSq_zfPrecoder_conjTranspose_mulVec P hHc aTt]
    field_simp; ring
  have hsqrt : alphaStar P Γ σcSq Hc * Real.sqrt (PqCoeff P Γ σcSq Hc aTt) =
      Real.sqrt (Γ * σcSq * PqCoeff P Γ σcSq Hc aTt / zfScale P Hc ^ 2) := by
    rw [alphaStar_def, ← Real.sqrt_mul' _ hPq, div_mul_eq_mul_div]
  rw [bsynMaxTargetPower_def, mul_assoc 2 (alphaStar P Γ σcSq Hc), hsqrt]; linarith

/-- Nonnegativity of the target-power gain of B-syn over ZF-ISAC. -/
theorem zfTargetPower_le_bsynMaxTargetPower {Nt K : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ)
    (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σcSq) (hCb : CbCoeff Hc aTt ≠ 0)
    (hPq : 0 ≤ PqCoeff P Γ σcSq Hc aTt) :
    zfTargetPower P Γ σcSq Hc aTt ≤ bsynMaxTargetPower P Γ σcSq Hc aTt := by
  rw [← sub_nonneg, bsynMaxTargetPower_sub_zfTargetPower hHc aTt hP hCb hPq]
  exact add_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hΓ) hσ) (sq_nonneg _))
      (vecNormSq_nonneg _))
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- Zero-gain characterization in terms of $\mathbf{F}_{\mathrm{ZF}}^\mathrm{H}\mathbf{a}_T$. -/
theorem bsynMaxTargetPower_eq_zfTargetPower_iff {Nt K : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ)
    (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 < σcSq) (hCb : CbCoeff Hc aTt ≠ 0)
    (hPq : 0 ≤ PqCoeff P Γ σcSq Hc aTt) :
    bsynMaxTargetPower P Γ σcSq Hc aTt = zfTargetPower P Γ σcSq Hc aTt ↔
      Γ = 0 ∨ (zfPrecoder P Hc)ᴴ *ᵥ aTt = 0 := by
  have hμ : zfScale P Hc ≠ 0 := ne_of_gt (zfScale_pos hHc hP)
  rw [← sub_eq_zero, bsynMaxTargetPower_sub_zfTargetPower hHc aTt hP hCb hPq]
  set N := vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt)
  have h1 : 0 ≤ 2 * Γ * σcSq / zfScale P Hc ^ 2 * N :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hΓ) (le_of_lt hσ)) (sq_nonneg _))
      (vecNormSq_nonneg _)
  have h2 : 0 ≤ 2 * Real.sqrt (Γ * σcSq * PqCoeff P Γ σcSq Hc aTt / zfScale P Hc ^ 2) *
      Real.sqrt N := mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  constructor
  · intro hsum
    rcases mul_eq_zero.mp (by linarith : 2 * Γ * σcSq / zfScale P Hc ^ 2 * N = 0) with hdiv | hN0
    · rcases div_eq_zero_iff.mp hdiv with hmul | hμ2
      · rcases mul_eq_zero.mp hmul with h2Γ | hσ0
        · exact Or.inl (by linarith)
        · exact absurd hσ0 (ne_of_gt hσ)
      · exact absurd hμ2 (pow_ne_zero 2 hμ)
    · exact Or.inr ((vecNormSq_eq_zero_iff _).mp hN0)
  · rintro (rfl | hF0)
    · simp
    · have hN0 : N = 0 := (vecNormSq_eq_zero_iff _).mpr hF0
      simp [hN0]

/-- Equivalence $\mathbf{F}_{\mathrm{ZF}}^\mathrm{H}\mathbf{a}_T = \mathbf{0} \iff
\mathbf{H}_c^\mathrm{H}\mathbf{a}_T = \mathbf{0}$. -/
theorem zfPrecoder_conjTranspose_mulVec_eq_zero_iff {Nt K : ℕ} [NeZero K] {P : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) (hP : 0 < P)
    (aTt : Fin Nt → ℂ) : (zfPrecoder P Hc)ᴴ *ᵥ aTt = 0 ↔ Hcᴴ *ᵥ aTt = 0 := by
  have hμ : zfScale P Hc ≠ 0 := ne_of_gt (zfScale_pos hHc hP)
  rw [zfPrecoder_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mulVec, Matrix.conjTranspose_mul, gramMatrix_inv_conjTranspose hHc,
    ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h1 : (gramMatrix Hc)⁻¹ *ᵥ (Hcᴴ *ᵥ aTt) = 0 :=
      (smul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hμ)
    have h2 := congrArg (gramMatrix Hc *ᵥ ·) h1
    rwa [Matrix.mulVec_mulVec, gramMatrix_mul_inv hHc, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  · intro h; rw [h, Matrix.mulVec_zero, smul_zero]

/-- Remark 3: B-syn achieves zero target-power gain over ZF-ISAC if and only if
$\Gamma = 0$ or $\mathbf{H}_c^\mathrm{H}\mathbf{a}_T(\phi_t) = \mathbf{0}$. -/
theorem bsynMaxTargetPower_eq_zfTargetPower_iff_Hc {Nt K : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) (aTt : Fin Nt → ℂ)
    (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 < σcSq) (hCb : CbCoeff Hc aTt ≠ 0)
    (hPq : 0 ≤ PqCoeff P Γ σcSq Hc aTt) :
    bsynMaxTargetPower P Γ σcSq Hc aTt = zfTargetPower P Γ σcSq Hc aTt ↔
      Γ = 0 ∨ Hcᴴ *ᵥ aTt = 0 := by
  rw [bsynMaxTargetPower_eq_zfTargetPower_iff hHc aTt hP hΓ hσ hCb hPq,
    zfPrecoder_conjTranspose_mulVec_eq_zero_iff hHc hP aTt]

/-- Zero dedicated sensing streams ($N_s = K$, $N_{s,R} = 0$) optimality: with `Fin K ⊕ Fin 0`
streams, the optimal B-syn precoder satisfies $\|\mathbf{F}\|_F^2 = P$, meets $\gamma_k = \Gamma$
for every UE $k$, attains the global maximum target power $P_{\mathrm{B\text{-}syn,tgt}}^\star$,
and strictly outperforms $P_{\mathrm{ZF,tgt}}$ whenever $\Gamma > 0$ and
$\mathbf{H}_c^\mathrm{H}\mathbf{a}_T(\phi_t) \neq \mathbf{0}$. -/
theorem bsynTargetPower_zero_sensing_streams_eq_max {Nt K : ℕ} [NeZero K] {P Γ σcSq : ℝ}
    {Hc : Matrix (Fin Nt) (Fin K) ℂ} (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ}
    (ha : IsUnitSteering aTt) (hP : 0 < P) (hΓ : 0 ≤ Γ) (hσ : 0 < σcSq)
    (hCb : CbCoeff Hc aTt ≠ 0) (hPq : 0 ≤ PqCoeff P Γ σcSq Hc aTt)
    (hHc_aTt : Hcᴴ *ᵥ aTt ≠ 0) :
    let F := bsynPrecoder P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ))
      (optimalBeta P Γ σcSq Hc aTt) (optimalNu (NsR := 0))
    frobNormSq F = P ∧
    (∀ k : Fin K, ueSINR (precoderCol Hc k) (commBlock F) (radarBlock F) σcSq k = Γ) ∧
    bsynTargetPower P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ))
      (optimalBeta P Γ σcSq Hc aTt) (optimalNu (NsR := 0)) =
      bsynMaxTargetPower P Γ σcSq Hc aTt ∧
    (0 < Γ → zfTargetPower P Γ σcSq Hc aTt <
      bsynTargetPower P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ))
        (optimalBeta P Γ σcSq Hc aTt) (optimalNu (NsR := 0))) := by
  dsimp only
  have hFzf_ne : (zfPrecoder P Hc)ᴴ *ᵥ aTt ≠ 0 :=
    mt (zfPrecoder_conjTranspose_mulVec_eq_zero_iff hHc hP aTt).mp hHc_aTt
  have haT : 0 < vecNormSq ((zfPrecoder P Hc)ᴴ *ᵥ aTt) := (vecNormSq_pos_iff _).mpr hFzf_ne
  have hpow : frobNormSq (bsynPrecoder P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ))
      (optimalBeta P Γ σcSq Hc aTt) (optimalNu (NsR := 0))) = P :=
    (frobNormSq_bsynPrecoder_eq_P_iff hHc ha hP hΓ (le_of_lt hσ) hCb _ _).mpr
      (vecNormSq_optimalBeta (NsR := 0) Hc aTt hPq haT)
  have hsinr : ∀ k : Fin K,
      ueSINR (precoderCol Hc k)
        (commBlock (bsynPrecoder P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ))
          (optimalBeta P Γ σcSq Hc aTt) (optimalNu (NsR := 0))))
        (radarBlock (bsynPrecoder P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ))
          (optimalBeta P Γ σcSq Hc aTt) (optimalNu (NsR := 0)))) σcSq k = Γ := by
    intro k
    rw [commBlock_bsynPrecoder, radarBlock_bsynPrecoder]
    exact ueSINR_bsyn_alphaStar hHc aTt _ _ hP hΓ hσ k
  have hmax : bsynTargetPower P Hc aTt (fun _ ↦ (alphaStar P Γ σcSq Hc : ℂ))
      (optimalBeta P Γ σcSq Hc aTt) (optimalNu (NsR := 0)) =
      bsynMaxTargetPower P Γ σcSq Hc aTt :=
    bsynTargetPower_optimalBeta_eq (NsR := 0) hHc ha hP hΓ (le_of_lt hσ) hCb hPq haT
  refine ⟨hpow, hsinr, hmax, fun hΓpos ↦ ?_⟩
  rw [hmax]
  have hle : zfTargetPower P Γ σcSq Hc aTt ≤ bsynMaxTargetPower P Γ σcSq Hc aTt :=
    zfTargetPower_le_bsynMaxTargetPower hHc aTt hP hΓ (le_of_lt hσ) hCb hPq
  have hne : bsynMaxTargetPower P Γ σcSq Hc aTt ≠ zfTargetPower P Γ σcSq Hc aTt := by
    intro heq
    rcases (bsynMaxTargetPower_eq_zfTargetPower_iff_Hc hHc aTt hP hΓ hσ hCb hPq).mp heq with
      hΓ0 | h0
    · linarith
    · exact hHc_aTt h0
  exact lt_of_le_of_ne hle hne.symm

/-! ### Probabilistic Second-Moment Bridges for B-syn and ZF-ISAC -/

/-- Second-moment expectation bridge for the B-syn target probing signal:
$\mathbb{E}[|\mathbf{a}_T^\mathrm{H}(\phi_t)\mathbf{F}_{\mathrm{B\text{-}syn}}\mathbf{s}|^2]
= P_{\mathrm{B\text{-}syn,tgt}}$ for unit-variance uncorrelated symbols $\mathbf{s}$. -/
theorem integral_normSq_targetBasebandSignal_bsyn {Ω : Type*} [MeasurableSpace Ω]
    {Nt K NsR : ℕ} {μ : MeasureTheory.Measure Ω} {s : Ω → Fin K ⊕ Fin NsR → ℂ}
    (hs : IsUncorrelatedCov μ (fun _ ↦ 1) s) (P : ℝ) (Hc : Matrix (Fin Nt) (Fin K) ℂ)
    (aTt : Fin Nt → ℂ) (α β : Fin K → ℂ) (ν : Fin NsR → ℂ) :
    ∫ ω, Complex.normSq (targetBasebandSignal aTt (bsynPrecoder P Hc aTt α β ν) (s ω)) ∂μ =
      bsynTargetPower P Hc aTt α β ν := by
  rw [integral_normSq_targetBasebandSignal hs, bsynTargetPower_def]

/-- Second-moment expectation bridge for the optimal ZF-ISAC target probing signal:
$\mathbb{E}[|\mathbf{a}_T^\mathrm{H}(\phi_t)\mathbf{F}_{\mathrm{ZF\text{-}ISAC}}\mathbf{s}|^2]
= P_{\mathrm{ZF,tgt}}$ at $\lambda_a = \lambda_a^\star$ for unit-variance uncorrelated
symbols $\mathbf{s}$. -/
theorem integral_normSq_targetBasebandSignal_zfIsac {Ω : Type*} [MeasurableSpace Ω] {Nt K : ℕ}
    {μ : MeasureTheory.Measure Ω} {s : Ω → Fin K ⊕ Unit → ℂ}
    (hs : IsUncorrelatedCov μ (fun _ ↦ 1) s) {P Γ σcSq : ℝ} {Hc : Matrix (Fin Nt) (Fin K) ℂ}
    (hHc : IsUnit (gramMatrix Hc).det) {aTt : Fin Nt → ℂ} (ha : IsUnitSteering aTt)
    (hP : 0 < P) (hΓ : 0 < Γ) (hσ : 0 < σcSq) (hCb : 0 < CbCoeff Hc aTt)
    (hbudget : Γ * σcSq * CaCoeff Hc aTt < P) :
    ∫ ω, Complex.normSq
        (targetBasebandSignal aTt
          (zfIsacPrecoder P Hc aTt (zfOptimalLambda P Γ σcSq Hc aTt)) (s ω)) ∂μ =
      zfTargetPower P Γ σcSq Hc aTt := by
  rw [integral_normSq_targetBasebandSignal hs,
    overallBeamPattern_zfIsac_optimalLambda_eq_zfTargetPower hHc ha hP hΓ hσ hCb hbudget]

/-! ### Section IV.B — MVDR Receive Beamformer on Canonical `Matrix.PosDef` -/

/-- Effective receive SCNR for an effective receive beamformer $\mathbf{w}_{\mathrm{eff}}$. -/
noncomputable def effectiveSCNR {Nr : ℕ} (σtSq Ptgt : ℝ) (aRt : Fin Nr → ℂ)
    (RCN : Matrix (Fin Nr) (Fin Nr) ℂ) (weff : Fin Nr → ℂ) : ℝ :=
  σtSq * Ptgt * Complex.normSq (vecInner weff aRt) / (vecInner weff (RCN *ᵥ weff)).re
theorem effectiveSCNR_def {Nr : ℕ} (σtSq Ptgt : ℝ) (aRt : Fin Nr → ℂ)
    (RCN : Matrix (Fin Nr) (Fin Nr) ℂ) (weff : Fin Nr → ℂ) :
    effectiveSCNR σtSq Ptgt aRt RCN weff =
      σtSq * Ptgt * Complex.normSq (vecInner weff aRt) / (vecInner weff (RCN *ᵥ weff)).re := by rfl

/-- Exact bridge from `SystemModel.radarSCNR` with rank-one target response
$\mathbf{A}_R = \mathbf{a}_R\mathbf{a}_T^\mathrm{H}$ to `effectiveSCNR` on
`SystemModel.clutterNoiseCov`. -/
theorem radarSCNR_eq_effectiveSCNR {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] (σtSq : ℝ)
    (aRt : Fin Nr → ℂ) (aTt : Fin Nt → ℂ) (σclSq : Fin L → ℝ)
    (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) (σnSq : ℝ) (w : Fin Nrf → ℂ)
    (WRF : Matrix (Fin Nr) (Fin Nrf) ℂ) (F : Matrix (Fin Nt) Ns ℂ) :
    radarSCNR σtSq (responseMatrix aRt aTt) σclSq Ac σnSq w WRF F =
      effectiveSCNR σtSq (overallBeamPattern aTt F) aRt
        (clutterNoiseCov σclSq Ac σnSq F) (WRF *ᵥ w) := by
  rw [radarSCNR_def, radarSignalPower_responseMatrix_eq, receiveBeamPattern_def,
    ← vecInner_clutterNoiseCov_eq_clutterPlusNoise, effectiveSCNR_def]
  ring

/-- Minimum Variance Distortionless Response (MVDR) receive beamformer
$\mathbf{w}_{\mathrm{eff}} = (\mathbf{a}_R^\mathrm{H}\mathbf{R}_{CN}^{-1}\mathbf{a}_R)^{-1}
\mathbf{R}_{CN}^{-1}\mathbf{a}_R$. -/
noncomputable def mvdrReceiver {Nr : ℕ} (RCN : Matrix (Fin Nr) (Fin Nr) ℂ) (aRt : Fin Nr → ℂ) :
    Fin Nr → ℂ :=
  ((vecInner aRt (RCN⁻¹ *ᵥ aRt))⁻¹) • (RCN⁻¹ *ᵥ aRt)
theorem mvdrReceiver_def {Nr : ℕ} (RCN : Matrix (Fin Nr) (Fin Nr) ℂ) (aRt : Fin Nr → ℂ) :
    mvdrReceiver RCN aRt = ((vecInner aRt (RCN⁻¹ *ᵥ aRt))⁻¹) • (RCN⁻¹ *ᵥ aRt) := by rfl

private theorem mvdr_mulVec_eq {Nr : ℕ} {RCN : Matrix (Fin Nr) (Fin Nr) ℂ} (hRCN : RCN.PosDef)
    (aRt : Fin Nr → ℂ) :
    RCN *ᵥ mvdrReceiver RCN aRt = ((vecInner aRt (RCN⁻¹ *ᵥ aRt))⁻¹) • aRt := by
  rw [mvdrReceiver_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv RCN (posDef_isUnit_det hRCN), Matrix.one_mulVec]

/-- Distortionless target response $\mathbf{w}_{\mathrm{eff}}^\mathrm{H}\mathbf{a}_R = 1$. -/
theorem mvdrReceiver_distortionless {Nr : ℕ} {RCN : Matrix (Fin Nr) (Fin Nr) ℂ} (hRCN : RCN.PosDef)
    {aRt : Fin Nr → ℂ} (ha : aRt ≠ 0) : vecInner (mvdrReceiver RCN aRt) aRt = 1 := by
  have hreal : vecInner aRt (RCN⁻¹ *ᵥ aRt) = ((vecInner aRt (RCN⁻¹ *ᵥ aRt)).re : ℂ) :=
    vecInner_hermitian_mulVec_eq_ofReal_re hRCN.inv.isHermitian aRt
  have hstar : star (vecInner aRt (RCN⁻¹ *ᵥ aRt)) = vecInner aRt (RCN⁻¹ *ᵥ aRt) := by
    rw [hreal, Complex.star_def, Complex.conj_ofReal]
  have hne : vecInner aRt (RCN⁻¹ *ᵥ aRt) ≠ 0 := by
    rw [hreal]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (posDef_vecInner_re_pos hRCN.inv ha))
  rw [mvdrReceiver_def, vecInner_smul_left, star_inv₀, hstar, ← star_vecInner aRt, hstar,
    inv_mul_cancel₀ hne]

/-- Output clutter-plus-noise variance $(\Re(\mathbf{a}_R^\mathrm{H}\mathbf{R}_{CN}^{-1}
\mathbf{a}_R))^{-1}$ of the MVDR receiver. -/
theorem mvdrReceiver_variance {Nr : ℕ} {RCN : Matrix (Fin Nr) (Fin Nr) ℂ} (hRCN : RCN.PosDef)
    {aRt : Fin Nr → ℂ} (ha : aRt ≠ 0) :
    (vecInner (mvdrReceiver RCN aRt) (RCN *ᵥ mvdrReceiver RCN aRt)).re =
      (vecInner aRt (RCN⁻¹ *ᵥ aRt)).re⁻¹ := by
  have hreal : vecInner aRt (RCN⁻¹ *ᵥ aRt) = ((vecInner aRt (RCN⁻¹ *ᵥ aRt)).re : ℂ) :=
    vecInner_hermitian_mulVec_eq_ofReal_re hRCN.inv.isHermitian aRt
  rw [mvdr_mulVec_eq hRCN, vecInner_smul_right, mvdrReceiver_distortionless hRCN ha, mul_one]
  conv_lhs => rw [hreal]
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

private theorem mvdr_orth_decomp {Nr : ℕ} {RCN : Matrix (Fin Nr) (Fin Nr) ℂ} (hRCN : RCN.PosDef)
    {aRt weff : Fin Nr → ℂ} (c : ℂ) (hd : vecInner aRt (weff - c • mvdrReceiver RCN aRt) = 0) :
    (vecInner weff (RCN *ᵥ weff)).re =
      Complex.normSq c * (vecInner (mvdrReceiver RCN aRt) (RCN *ᵥ mvdrReceiver RCN aRt)).re +
        (vecInner (weff - c • mvdrReceiver RCN aRt)
          (RCN *ᵥ (weff - c • mvdrReceiver RCN aRt))).re := by
  set w0 := mvdrReceiver RCN aRt
  set d := weff - c • w0
  have hHerm : RCNᴴ = RCN := hRCN.isHermitian.eq
  have hcross : vecInner w0 (RCN *ᵥ d) = 0 := by
    rw [vecInner_mulVec, hHerm, mvdr_mulVec_eq hRCN, vecInner_smul_left, hd, mul_zero]
  have hcross2 : vecInner d (RCN *ᵥ w0) = 0 := by
    rw [vecInner_mulVec, hHerm, ← star_vecInner w0 (RCN *ᵥ d), hcross, star_zero]
  conv_lhs => rw [(add_sub_cancel (c • w0) weff).symm]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, vecInner_add_left, vecInner_add_right,
    vecInner_add_right, vecInner_smul_left, vecInner_smul_right, vecInner_smul_left,
    vecInner_smul_right, hcross, hcross2, mul_zero, mul_zero, add_zero, zero_add, Complex.add_re,
    ← mul_assoc, Complex.star_def, mul_comm (conj c) c, Complex.mul_conj, Complex.re_ofReal_mul]

/-- Minimum-variance optimality of the MVDR receiver among all distortionless combiners. -/
theorem mvdrReceiver_min_variance {Nr : ℕ} {RCN : Matrix (Fin Nr) (Fin Nr) ℂ} (hRCN : RCN.PosDef)
    {aRt : Fin Nr → ℂ} (ha : aRt ≠ 0) {weff : Fin Nr → ℂ} (hdist : vecInner weff aRt = 1) :
    (vecInner (mvdrReceiver RCN aRt) (RCN *ᵥ mvdrReceiver RCN aRt)).re ≤
      (vecInner weff (RCN *ᵥ weff)).re := by
  have hd : vecInner aRt (weff - (1 : ℂ) • mvdrReceiver RCN aRt) = 0 := by
    rw [one_smul, ← star_vecInner _ aRt, vecInner_sub_left, hdist,
      mvdrReceiver_distortionless hRCN ha, sub_self, star_zero]
  have hexp := mvdr_orth_decomp hRCN 1 hd
  rw [Complex.normSq_one, one_mul] at hexp
  linarith [posSemidef_vecInner_re_nonneg hRCN.posSemidef (weff - (1 : ℂ) • mvdrReceiver RCN aRt)]

/-- Uniqueness of the MVDR minimum-variance combiner among distortionless combiners
($\mathbf{w}_{\mathrm{eff}}^\mathrm{H}\mathbf{a}_R = 1$). -/
theorem mvdrReceiver_min_variance_eq_iff {Nr : ℕ} {RCN : Matrix (Fin Nr) (Fin Nr) ℂ}
    (hRCN : RCN.PosDef) {aRt : Fin Nr → ℂ} (ha : aRt ≠ 0) {weff : Fin Nr → ℂ}
    (hdist : vecInner weff aRt = 1) :
    (vecInner weff (RCN *ᵥ weff)).re =
        (vecInner (mvdrReceiver RCN aRt) (RCN *ᵥ mvdrReceiver RCN aRt)).re ↔
      weff = mvdrReceiver RCN aRt := by
  constructor
  · intro heq
    have hd : vecInner aRt (weff - (1 : ℂ) • mvdrReceiver RCN aRt) = 0 := by
      rw [one_smul, ← star_vecInner _ aRt, vecInner_sub_left, hdist,
        mvdrReceiver_distortionless hRCN ha, sub_self, star_zero]
    have hexp := mvdr_orth_decomp hRCN 1 hd
    rw [Complex.normSq_one, one_mul, one_smul] at hexp
    have hzero :
        (vecInner (weff - mvdrReceiver RCN aRt) (RCN *ᵥ (weff - mvdrReceiver RCN aRt))).re = 0 := by
      linarith
    by_contra hne
    have hpos := posDef_vecInner_re_pos hRCN (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl; rfl

/-- Effective SCNR achieved by the MVDR receive beamformer. -/
theorem effectiveSCNR_mvdrReceiver {Nr : ℕ} (σtSq Ptgt : ℝ) {RCN : Matrix (Fin Nr) (Fin Nr) ℂ}
    (hRCN : RCN.PosDef) {aRt : Fin Nr → ℂ} (ha : aRt ≠ 0) :
    effectiveSCNR σtSq Ptgt aRt RCN (mvdrReceiver RCN aRt) =
      σtSq * Ptgt * (vecInner aRt (RCN⁻¹ *ᵥ aRt)).re := by
  rw [effectiveSCNR_def, mvdrReceiver_distortionless hRCN ha, Complex.normSq_one, mul_one,
    mvdrReceiver_variance hRCN ha, div_inv_eq_mul]

/-- Global SCNR optimality of the MVDR receiver over all nonzero $\mathbf{w}_{\mathrm{eff}}$. -/
theorem effectiveSCNR_le_mvdrReceiver {Nr : ℕ} {σtSq Ptgt : ℝ} (hσt : 0 ≤ σtSq) (hPtgt : 0 ≤ Ptgt)
    {RCN : Matrix (Fin Nr) (Fin Nr) ℂ} (hRCN : RCN.PosDef) {aRt : Fin Nr → ℂ} (ha : aRt ≠ 0)
    {weff : Fin Nr → ℂ} (hweff : weff ≠ 0) :
    effectiveSCNR σtSq Ptgt aRt RCN weff ≤
      effectiveSCNR σtSq Ptgt aRt RCN (mvdrReceiver RCN aRt) := by
  rw [effectiveSCNR_mvdrReceiver σtSq Ptgt hRCN ha, effectiveSCNR_def]
  have hpos_aRt : 0 < (vecInner aRt (RCN⁻¹ *ᵥ aRt)).re := posDef_vecInner_re_pos hRCN.inv ha
  rw [div_le_iff₀ (posDef_vecInner_re_pos hRCN hweff), mul_assoc (σtSq * Ptgt)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hσt hPtgt)
  set c := vecInner aRt weff
  have hd : vecInner aRt (weff - c • mvdrReceiver RCN aRt) = 0 := by
    rw [vecInner_sub_right, vecInner_smul_right, ← star_vecInner (mvdrReceiver RCN aRt) aRt,
      mvdrReceiver_distortionless hRCN ha, star_one, mul_one, sub_self]
  have hexp := mvdr_orth_decomp hRCN c hd
  have hle : Complex.normSq c * (vecInner (mvdrReceiver RCN aRt) (RCN *ᵥ mvdrReceiver RCN aRt)).re
      ≤ (vecInner weff (RCN *ᵥ weff)).re := by
    linarith [posSemidef_vecInner_re_nonneg hRCN.posSemidef (weff - c • mvdrReceiver RCN aRt)]
  have hnorm_c : Complex.normSq (vecInner weff aRt) = Complex.normSq c := by
    rw [← star_vecInner aRt weff, Complex.star_def, Complex.normSq_conj]
  rw [mvdrReceiver_variance hRCN ha] at hle
  rw [hnorm_c, mul_comm _ (vecInner weff (RCN *ᵥ weff)).re]
  exact (div_le_iff₀ hpos_aRt).mp (by simpa [div_eq_mul_inv] using hle)

/-- Exact equality characterization for MVDR SCNR optimality: a nonzero combiner achieves the
maximum MVDR SCNR if and only if it is a nonzero scalar multiple of the MVDR receiver. -/
theorem effectiveSCNR_eq_mvdrReceiver_iff {Nr : ℕ} {σtSq Ptgt : ℝ} (hσt : 0 < σtSq)
    (hPtgt : 0 < Ptgt) {RCN : Matrix (Fin Nr) (Fin Nr) ℂ} (hRCN : RCN.PosDef)
    {aRt : Fin Nr → ℂ} (ha : aRt ≠ 0) {weff : Fin Nr → ℂ} (hweff : weff ≠ 0) :
    effectiveSCNR σtSq Ptgt aRt RCN weff =
        effectiveSCNR σtSq Ptgt aRt RCN (mvdrReceiver RCN aRt) ↔
      ∃ c : ℂ, c ≠ 0 ∧ weff = c • mvdrReceiver RCN aRt := by
  constructor
  · intro heq
    have hpos_aRt : 0 < (vecInner aRt (RCN⁻¹ *ᵥ aRt)).re := posDef_vecInner_re_pos hRCN.inv ha
    have hpos_w : 0 < (vecInner weff (RCN *ᵥ weff)).re := posDef_vecInner_re_pos hRCN hweff
    rw [effectiveSCNR_mvdrReceiver σtSq Ptgt hRCN ha, effectiveSCNR_def,
      div_eq_iff (ne_of_gt hpos_w), mul_assoc (σtSq * Ptgt)] at heq
    have hnorm_eq : Complex.normSq (vecInner weff aRt) =
        (vecInner aRt (RCN⁻¹ *ᵥ aRt)).re * (vecInner weff (RCN *ᵥ weff)).re :=
      mul_left_cancel₀ (ne_of_gt (mul_pos hσt hPtgt)) heq
    set c := vecInner aRt weff
    have hd : vecInner aRt (weff - c • mvdrReceiver RCN aRt) = 0 := by
      rw [vecInner_sub_right, vecInner_smul_right, ← star_vecInner (mvdrReceiver RCN aRt) aRt,
        mvdrReceiver_distortionless hRCN ha, star_one, mul_one, sub_self]
    have hexp := mvdr_orth_decomp hRCN c hd
    have hnorm_c : Complex.normSq c =
        (vecInner aRt (RCN⁻¹ *ᵥ aRt)).re * (vecInner weff (RCN *ᵥ weff)).re := by
      rwa [← star_vecInner aRt weff, Complex.star_def, Complex.normSq_conj] at hnorm_eq
    have hprod : Complex.normSq c * (vecInner aRt (RCN⁻¹ *ᵥ aRt)).re⁻¹ =
        (vecInner weff (RCN *ᵥ weff)).re := by
      rw [hnorm_c, mul_comm, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos_aRt), one_mul]
    rw [mvdrReceiver_variance hRCN ha, hprod] at hexp
    have hzero : (vecInner (weff - c • mvdrReceiver RCN aRt)
        (RCN *ᵥ (weff - c • mvdrReceiver RCN aRt))).re = 0 := by linarith
    have hweff_eq : weff = c • mvdrReceiver RCN aRt := by
      by_contra hne
      have hpos := posDef_vecInner_re_pos hRCN (sub_ne_zero.mpr hne)
      linarith
    have hc : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hweff_eq
      exact hweff hweff_eq
    exact ⟨c, hc, hweff_eq⟩
  · rintro ⟨c, hc, rfl⟩
    set w0 := mvdrReceiver RCN aRt
    have hnum : Complex.normSq (vecInner (c • w0) aRt) =
        Complex.normSq c * Complex.normSq (vecInner w0 aRt) := by
      rw [vecInner_smul_left, map_mul, Complex.star_def, Complex.normSq_conj]
    have hden : (vecInner (c • w0) (RCN *ᵥ (c • w0))).re =
        Complex.normSq c * (vecInner w0 (RCN *ᵥ w0)).re := by
      rw [Matrix.mulVec_smul, vecInner_smul_left, vecInner_smul_right, ← mul_assoc,
        Complex.star_def, mul_comm (conj c) c, Complex.mul_conj, Complex.re_ofReal_mul]
    rw [effectiveSCNR_def, effectiveSCNR_def, hnum, hden,
      ← mul_assoc (σtSq * Ptgt), mul_comm (σtSq * Ptgt) (Complex.normSq c), mul_assoc,
      mul_div_mul_left _ _ (ne_of_gt (Complex.normSq_pos.mpr hc))]

/-- Direct `clutterNoiseCov` corollary: the MVDR receiver upper-bounds `radarSCNR` for any hybrid
combiner $(\mathbf{w}, \mathbf{W}_{RF})$ with $\mathbf{W}_{RF}\mathbf{w} \neq \mathbf{0}$. -/
theorem radarSCNR_le_mvdr_clutterNoiseCov {Nr Nrf Nt L : ℕ} {Ns : Type*} [Fintype Ns] {σtSq : ℝ}
    (hσt : 0 ≤ σtSq) {aRt : Fin Nr → ℂ} (haRt : aRt ≠ 0) (aTt : Fin Nt → ℂ) {σclSq : Fin L → ℝ}
    (hσcl : ∀ l : Fin L, 0 ≤ σclSq l) (Ac : Fin L → Matrix (Fin Nr) (Fin Nt) ℂ) {σnSq : ℝ}
    (hσn : 0 < σnSq) {w : Fin Nrf → ℂ} {WRF : Matrix (Fin Nr) (Fin Nrf) ℂ} (hw : WRF *ᵥ w ≠ 0)
    (F : Matrix (Fin Nt) Ns ℂ) :
    radarSCNR σtSq (responseMatrix aRt aTt) σclSq Ac σnSq w WRF F ≤
      effectiveSCNR σtSq (overallBeamPattern aTt F) aRt (clutterNoiseCov σclSq Ac σnSq F)
        (mvdrReceiver (clutterNoiseCov σclSq Ac σnSq F) aRt) := by
  rw [radarSCNR_eq_effectiveSCNR]
  exact effectiveSCNR_le_mvdrReceiver hσt (overallBeamPattern_nonneg aTt F)
    (clutterNoiseCov_posDef hσcl Ac hσn F) haRt hw

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain multi-antenna PMN-TMT non-vacuity witness with non-orthogonal complex
channel and steering vectors, active B-syn precoder, genuine nonzero clutter, positive-definite
`clutterNoiseCov`, strict B-syn target-power gain over ZF-ISAC, and strictly positive MVDR SCNR. -/
theorem intended_domain_linear_transceiver_nonvacuity :
    ∃ (Hc : Matrix (Fin 2) (Fin 1) ℂ) (aTt aRt aRc aTc : Fin 2 → ℂ),
      let F := bsynPrecoder 3 Hc aTt (fun _ ↦ (alphaStar 3 1 1 Hc : ℂ))
        (optimalBeta 3 1 1 Hc aTt) (optimalNu (NsR := 1))
      let σclSq : Fin 1 → ℝ := fun _ ↦ 1
      let Ac : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ responseMatrix aRc aTc
      let RCN := clutterNoiseCov σclSq Ac 1 F
      IsUnit (gramMatrix Hc).det ∧ IsUnitSteering aTt ∧ IsUnitSteering aRt ∧
      IsUnitSteering aRc ∧ IsUnitSteering aTc ∧
      0 < CbCoeff Hc aTt ∧ CbCoeff Hc aTt < 1 ∧ Hcᴴ *ᵥ aTt ≠ 0 ∧
      0 < PqCoeff 3 1 1 Hc aTt ∧ 0 < zfTargetPower 3 1 1 Hc aTt ∧
      zfTargetPower 3 1 1 Hc aTt < bsynMaxTargetPower 3 1 1 Hc aTt ∧
      frobNormSq F = 3 ∧ overallBeamPattern aTt F = bsynMaxTargetPower 3 1 1 Hc aTt ∧
      RCN.PosDef ∧ 0 < effectiveSCNR 1 (overallBeamPattern aTt F) aRt RCN
        (mvdrReceiver RCN aRt) := by
  let aRc : Fin 2 → ℂ := fun m ↦ if m = 1 then 1 else 0
  refine ⟨witnessHc, witnessATt, witnessATt, aRc, aRc, ?_⟩
  dsimp only
  rcases witness_props with ⟨_, hHc, _, haTt, htr, _, hHc_aTt_ne, hCb, hquad2, hCa⟩
  have haRc : IsUnitSteering aRc := by
    rw [isUnitSteering_iff, vecNormSq_def, Fin.sum_univ_two]; simp [aRc]
  have hPq : PqCoeff 3 1 1 witnessHc witnessATt = 1 := by rw [PqCoeff_def, htr, hCb]; norm_num
  have hPzf : zfTargetPower 3 1 1 witnessHc witnessATt = 1 / 2 := by
    rw [zfTargetPower_def, hCa, hCb]; norm_num
  have hCtgt : CtgtCoeff 3 1 1 witnessHc witnessATt = 3 / 2 := by
    rw [CtgtCoeff_def, hquad2, hPq]; norm_num
  have hPbsyn_ge : 3 / 2 ≤ bsynMaxTargetPower 3 1 1 witnessHc witnessATt := by
    rw [bsynMaxTargetPower_def, hCtgt]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (alphaStar_nonneg 3 1 1 witnessHc))
      (Real.sqrt_nonneg (PqCoeff 3 1 1 witnessHc witnessATt)))
      (Real.sqrt_nonneg (vecNormSq ((zfPrecoder 3 witnessHc)ᴴ *ᵥ witnessATt)))]
  have hnorm_pos : 0 < vecNormSq ((zfPrecoder 3 witnessHc)ᴴ *ᵥ witnessATt) := by
    rw [vecNormSq_pos_iff]
    exact mt (zfPrecoder_conjTranspose_mulVec_eq_zero_iff hHc (by norm_num) witnessATt).mp
      hHc_aTt_ne
  let F := bsynPrecoder 3 witnessHc witnessATt (fun _ ↦ (alphaStar 3 1 1 witnessHc : ℂ))
    (optimalBeta 3 1 1 witnessHc witnessATt) (optimalNu (NsR := 1))
  let σclSq : Fin 1 → ℝ := fun _ ↦ 1
  let Ac : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ responseMatrix aRc aRc
  let RCN := clutterNoiseCov σclSq Ac 1 F
  have hF_pow : frobNormSq F = 3 := by
    rw [frobNormSq_bsynPrecoder_eq_P_iff hHc haTt (by norm_num) zero_le_one zero_le_one
      (by rw [hCb]; norm_num)]
    exact vecNormSq_optimalBeta witnessHc witnessATt (by rw [hPq]; norm_num) hnorm_pos
  have hF_pat : overallBeamPattern witnessATt F = bsynMaxTargetPower 3 1 1 witnessHc witnessATt :=
    bsynTargetPower_optimalBeta_eq hHc haTt (by norm_num) zero_le_one zero_le_one
      (by rw [hCb]; norm_num) (by rw [hPq]; norm_num) hnorm_pos
  have hRCN : RCN.PosDef := clutterNoiseCov_posDef (fun _ ↦ zero_le_one) Ac zero_lt_one F
  have hSCNR : 0 < effectiveSCNR 1 (overallBeamPattern witnessATt F) witnessATt RCN
      (mvdrReceiver RCN witnessATt) := by
    rw [effectiveSCNR_mvdrReceiver 1 _ hRCN haTt.ne_zero, hF_pat]
    have h1 : 0 < bsynMaxTargetPower 3 1 1 witnessHc witnessATt := by linarith
    have h2 : 0 < (vecInner witnessATt (RCN⁻¹ *ᵥ witnessATt)).re :=
      posDef_vecInner_re_pos hRCN.inv haTt.ne_zero
    positivity
  exact ⟨hHc, haTt, haTt, haRc, haRc, by rw [hCb]; norm_num, by rw [hCb]; norm_num, hHc_aTt_ne,
    by rw [hPq]; norm_num, by rw [hPzf]; norm_num, by linarith, hF_pow, hF_pat, hRCN, hSCNR⟩

end Papers.arxiv_2112_14391
