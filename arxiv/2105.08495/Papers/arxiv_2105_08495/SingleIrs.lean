module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Kang, Changsheng You, Rui Zhang,
   "IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling", arXiv:2105.08495
   (v1), https://arxiv.org/abs/2105.08495, DOI: https://doi.org/10.1109/LWC.2021.3123075.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08495.SystemModel

/-!
# Single-IRS Deployment and Capacity Scaling for IRS-Aided Wireless Relaying

This module formalizes the channel models, optimal passive beamforming designs, closed-form
achievable capacities, and asymptotic capacity scaling orders for single-IRS deployment strategies
in an intelligent reflecting surface (IRS)-aided decode-and-forward (DF) wireless relaying system.

## Main declarations

### Single-IRS Deployment near Relay `R`
* `Papers.arxiv_2105_08495.vecSI`, `Papers.arxiv_2105_08495.vecIR`,
  `Papers.arxiv_2105_08495.vecRI`, `Papers.arxiv_2105_08495.vecID`: narrowband LoS channel
  vectors for the links between source `S`, relay `R`, destination `D`, and relay-side IRS `I`.
* `Papers.arxiv_2105_08495.singleIrsNearRChannelSR`,
  `Papers.arxiv_2105_08495.singleIrsNearRChannelRD`: effective SISO channels for the `S → R` and
  `R → D` hops with a single IRS deployed near `R`.
* `Papers.arxiv_2105_08495.singleIrsNearRRateSR`,
  `Papers.arxiv_2105_08495.singleIrsNearRRateRD`,
  `Papers.arxiv_2105_08495.singleIrsNearRCapacity`: hop achievable rates and half-duplex DF
  relay system capacity $C^{\mathrm{(R)}}$.
* `Papers.arxiv_2105_08495.optSingleIrsNearRPhaseSR`,
  `Papers.arxiv_2105_08495.optSingleIrsNearRPhaseRD`: coherent phase-alignment passive
  beamforming matrices, global rate optimality (`singleIrsNearRRateSR_le_opt`,
  `singleIrsNearRRateRD_le_opt`), supremum attainment (`sSup_singleIrsNearRRateSR_eq_opt`,
  `sSup_singleIrsNearRRateRD_eq_opt`, `sSup_singleIrsNearRRateSR`,
  `sSup_singleIrsNearRRateRD`), hop symmetry (`sSup_singleIrsNearRRateSR_eq_RD`), and exact
  closed-form capacity (`singleIrsNearRCapacity_eq`).
* `Papers.arxiv_2105_08495.proposition1_singleIrsNearR_scaling`: asymptotic capacity scaling
  order $\lim_{M \to \infty} C^{\mathrm{(R)}} / \log_2 M = 1$.

### Single-IRS Deployment near Source `S` or Destination `D`
* `Papers.arxiv_2105_08495.nearSVecSI`, `Papers.arxiv_2105_08495.nearSVecIR`,
  `Papers.arxiv_2105_08495.singleIrsNearSChannelSR`,
  `Papers.arxiv_2105_08495.singleIrsNearSChannelRD`,
  `Papers.arxiv_2105_08495.singleIrsNearSRateSR`,
  `Papers.arxiv_2105_08495.singleIrsNearSRateRD`,
  `Papers.arxiv_2105_08495.optSingleIrsNearSPhaseSR`,
  `Papers.arxiv_2105_08495.singleIrsNearSCapacity`: channels, rates, optimal beamforming, and
  capacity $C^{\mathrm{(S)}}$ for single-IRS deployment near `S`, with supremum attainment
  (`sSup_singleIrsNearSRateSR_eq_opt`), strict hop dominance (`singleIrsNearSRateSR_opt_gt_RD`),
  and closed-form capacity (`singleIrsNearSCapacity_eq`).
* `Papers.arxiv_2105_08495.proposition2_singleIrsNearS_scaling`: asymptotic capacity scaling
  order $\lim_{M \to \infty} C^{\mathrm{(S)}} / \log_2 M = 0$.
* `Papers.arxiv_2105_08495.nearDVecRI`, `Papers.arxiv_2105_08495.nearDVecID`,
  `Papers.arxiv_2105_08495.singleIrsNearDChannelSR`,
  `Papers.arxiv_2105_08495.singleIrsNearDChannelRD`,
  `Papers.arxiv_2105_08495.singleIrsNearDRateSR`,
  `Papers.arxiv_2105_08495.singleIrsNearDRateRD`,
  `Papers.arxiv_2105_08495.optSingleIrsNearDPhaseRD`,
  `Papers.arxiv_2105_08495.singleIrsNearDCapacity`: single-IRS deployment near `D`, supremum
  attainment (`sSup_singleIrsNearDRateRD_eq_opt`), strict hop dominance
  (`singleIrsNearDRateRD_opt_gt_SR`), equality $C^{\mathrm{(D)}} = C^{\mathrm{(S)}}$
  (`singleIrsNearDCapacity_eq_nearS`), and zero scaling order (`singleIrsNearDCapacity_scaling`).
* `Papers.arxiv_2105_08495.corollary1_singleIrs_comparison`,
  `Papers.arxiv_2105_08495.singleIrsNearSCapacity_le_nearR`,
  `Papers.arxiv_2105_08495.singleIrsNearSCapacity_lt_nearR`,
  `Papers.arxiv_2105_08495.singleIrsNearDCapacity_lt_nearR`,
  `Papers.arxiv_2105_08495.eventually_singleIrsNearS_div_log2_lt_nearR`: scaling-order
  comparison $1 > 0 = 0$ and non-asymptotic capacity strict dominance
  $C^{\mathrm{(S)}} = C^{\mathrm{(D)}} < C^{\mathrm{(R)}}$ for all $M > 0$.

## Source correspondence

Formalizes Section III (Sections III.A and III.B, equations `(2)`–`(10)`, Proposition 1,
Proposition 2, and Corollary 1) of Zhenyu Kang, Changsheng You, and Rui Zhang, *IRS-Aided
Wireless Relaying: Optimal Deployment and Capacity Scaling*, `arXiv:2105.08495v2`
(`you_WCL.tex`).
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### Private Algebraic and Optimization Helpers -/

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_half_mul_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← sq, rpow_half_sq hx]

private lemma rpow_div_two_sq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ (a / 2 : ℝ)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hexp : a / 2 * (2 : ℕ) = a := by ring
  rw [hexp]

private lemma logb_reflectRate_le_opt {n : Type*} [Fintype n] [DecidableEq n]
    {γ : ℝ} (hγ : 0 ≤ γ) (g₀ : ℂ) (gR gT : n → ℂ) {Φ : Matrix n n ℂ}
    (hΦ : InformationTheory.IsUnimodularDiag Φ) :
    Real.logb 2 (1 + γ * ‖InformationTheory.singleReflectChannel g₀ gR gT Φ‖ ^ 2) ≤
      Real.logb 2
        (1 + γ *
          ‖InformationTheory.singleReflectChannel g₀ gR gT
            (InformationTheory.optSingleReflectPhase g₀ gR gT)‖ ^ 2) := by
  have hnorm := InformationTheory.norm_singleReflectChannel_le_optSingleReflectPhase g₀ gR gT hΦ
  have hsq : ‖InformationTheory.singleReflectChannel g₀ gR gT Φ‖ ^ 2 ≤
      ‖InformationTheory.singleReflectChannel g₀ gR gT
        (InformationTheory.optSingleReflectPhase g₀ gR gT)‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (InformationTheory.singleReflectChannel g₀ gR gT Φ)]) hnorm
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_left hsq hγ]

private lemma sSup_logb_reflectRate_eq_opt {n : Type*} [Fintype n] [DecidableEq n]
    {γ : ℝ} (hγ : 0 ≤ γ) (g₀ : ℂ) (gR gT : n → ℂ) :
    sSup
        ((fun Φ : Matrix n n ℂ ↦
          Real.logb 2 (1 + γ * ‖InformationTheory.singleReflectChannel g₀ gR gT Φ‖ ^ 2)) ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      Real.logb 2
        (1 + γ *
          ‖InformationTheory.singleReflectChannel g₀ gR gT
            (InformationTheory.optSingleReflectPhase g₀ gR gT)‖ ^ 2) := by
  let Φopt := InformationTheory.optSingleReflectPhase g₀ gR gT
  have hmax :
      IsGreatest
        ((fun Φ : Matrix n n ℂ ↦
          Real.logb 2 (1 + γ * ‖InformationTheory.singleReflectChannel g₀ gR gT Φ‖ ^ 2)) ''
          {Φ | InformationTheory.IsUnimodularDiag Φ})
        (Real.logb 2 (1 + γ * ‖InformationTheory.singleReflectChannel g₀ gR gT Φopt‖ ^ 2)) := by
    refine ⟨⟨Φopt, InformationTheory.isUnimodularDiag_optSingleReflectPhase g₀ gR gT, rfl⟩, ?_⟩
    rintro _ ⟨Φ, hΦ, rfl⟩
    exact logb_reflectRate_le_opt hγ g₀ gR gT hΦ
  exact hmax.csSup_eq

private lemma sSup_logb_reflectRate_eq {n : Type*} [Fintype n]
    {γ : ℝ} (hγ : 0 ≤ γ) (g₀ : ℂ) (gR gT : n → ℂ) :
    sSup
        ((fun Φ : Matrix n n ℂ ↦
          Real.logb 2 (1 + γ * ‖InformationTheory.singleReflectChannel g₀ gR gT Φ‖ ^ 2)) ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate (γ * (‖g₀‖ + ∑ i : n, ‖gR i‖ * ‖gT i‖) ^ 2) := by
  classical
  rw [sSup_logb_reflectRate_eq_opt hγ g₀ gR gT,
    InformationTheory.norm_singleReflectChannel_optSingleReflectPhase,
    InformationTheory.halfLog2Rate_def]
  ring

private lemma sSup_const_unimodular {n : Type*} (c : ℝ) :
    sSup (Function.const (Matrix n n ℂ) c '' {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      c := by
  classical
  have hne : ({Φ : Matrix n n ℂ | InformationTheory.IsUnimodularDiag Φ}).Nonempty :=
    ⟨1, InformationTheory.isUnimodularDiag_one⟩
  change sSup ((fun _ ↦ c) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) = c
  rw [hne.image_const, csSup_singleton]

private lemma reflectGain_sum_eq {n : Type*} [Fintype n] (p : ChannelParams)
    {den₁ den₂ : ℝ} {gR gT : n → ℂ}
    (hgR : ∀ i, ‖gR i‖ = p.refGain ^ (1 / 2 : ℝ) / den₂)
    (hgT : ∀ i, ‖gT i‖ = p.refGain ^ (1 / 2 : ℝ) / den₁) :
    ∑ i : n, ‖gR i‖ * ‖gT i‖ =
      (Fintype.card n : ℝ) * p.refGain / (den₂ * den₁) := by
  have hterm : ∀ i : n, ‖gR i‖ * ‖gT i‖ = p.refGain / (den₂ * den₁) := by
    intro i
    rw [hgR i, hgT i, div_mul_div_comm, rpow_half_mul_rpow_half p.refGain_pos.le]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc']

private lemma halfLog2Rate_direct_le_reflect (g : RelayGeometry) (p : ChannelParams)
    (M : ℕ) {H : ℝ} (hH : 0 < H) :
    InformationTheory.halfLog2Rate (snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp) ≤
      InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            (M : ℝ) * p.refGain /
              (H ^ (p.pathLossExp / 2 : ℝ) *
                (H ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) := by
  have hnonneg : 0 ≤ snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp :=
    by positivity [snrRatio_pos p, p.refGain_pos, g.halfDist_pos]
  refine InformationTheory.halfLog2Rate_mono (by linarith) ?_
  have hsq :
      (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ)) ^ 2 ≤
        (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
          (M : ℝ) * p.refGain /
            (H ^ (p.pathLossExp / 2 : ℝ) *
              (H ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity [p.refGain_pos, g.halfDist_pos]) ?_ 2
    exact le_add_of_nonneg_right (by positivity [p.refGain_pos, hH, g.halfDist_pos])
  rw [div_pow, rpow_half_sq p.refGain_pos.le, rpow_div_two_sq g.halfDist_pos.le] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (snrRatio_pos p).le
  rwa [← mul_div_assoc] at hmul

private lemma halfLog2Rate_direct_lt_reflect (g : RelayGeometry) (p : ChannelParams)
    {M : ℕ} (hM : 0 < M) {H : ℝ} (hH : 0 < H) :
    InformationTheory.halfLog2Rate (snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp) <
      InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            (M : ℝ) * p.refGain /
              (H ^ (p.pathLossExp / 2 : ℝ) *
                (H ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) := by
  have hnonneg : 0 ≤ snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp :=
    by positivity [snrRatio_pos p, p.refGain_pos, g.halfDist_pos]
  refine InformationTheory.halfLog2Rate_strictMono (by linarith) ?_
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdelta :
      0 < (M : ℝ) * p.refGain /
        (H ^ (p.pathLossExp / 2 : ℝ) *
          (H ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ)) :=
    div_pos (mul_pos hMpos p.refGain_pos)
      (mul_pos (Real.rpow_pos_of_pos hH _)
        (Real.rpow_pos_of_pos (by positivity [g.halfDist_pos]) _))
  have hbase : 0 < p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) :=
    div_pos (Real.rpow_pos_of_pos p.refGain_pos _) (Real.rpow_pos_of_pos g.halfDist_pos _)
  have hsq :
      (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ)) ^ 2 <
        (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
          (M : ℝ) * p.refGain /
            (H ^ (p.pathLossExp / 2 : ℝ) *
              (H ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2 := by
    nlinarith
  rw [div_pow, rpow_half_sq p.refGain_pos.le, rpow_div_two_sq g.halfDist_pos.le] at hsq
  have hmul := mul_lt_mul_of_pos_left hsq (snrRatio_pos p)
  rwa [← mul_div_assoc] at hmul

/-! ### 1. Single-IRS Deployment near Relay `R` -/

section NearRelay

/-- LoS channel vector from source `S` to relay-side IRS `I` for UPA partition `sI`. -/
noncomputable def vecSI (g : RelayGeometry) (p : ChannelParams) (angSI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) : Fin sI.horiz × Fin sI.vert → ℂ :=
  fun i ↦
    losLinkMatrix p (sourcePos g) (relayIrsPos g) angSI sI UpaPartition.single
      i (⟨0, by simp⟩, ⟨0, by simp⟩)

/-- Definitional unfolding of `vecSI`. -/
theorem vecSI_def (g : RelayGeometry) (p : ChannelParams) (angSI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) :
    vecSI g p angSI sI =
      fun i ↦
        losLinkMatrix p (sourcePos g) (relayIrsPos g) angSI sI UpaPartition.single
          i (⟨0, by simp⟩, ⟨0, by simp⟩) :=
  rfl

/-- Pointwise evaluation of `vecSI`. -/
theorem vecSI_apply (g : RelayGeometry) (p : ChannelParams) (angSI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    vecSI g p angSI sI i =
      losLinkMatrix p (sourcePos g) (relayIrsPos g) angSI sI UpaPartition.single
        i (⟨0, by simp⟩, ⟨0, by simp⟩) :=
  rfl

/-- Entrywise modulus of `vecSI`. -/
@[simp]
theorem norm_vecSI (g : RelayGeometry) (p : ChannelParams) (angSI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    ‖vecSI g p angSI sI i‖ =
      p.refGain ^ (1 / 2 : ℝ) /
        (g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ) := by
  rw [vecSI_apply, norm_losLinkMatrix, dist_sourcePos_relayIrsPos,
    norm_losLinkGain_sqrt p (by positivity [g.halfDist_pos]), add_comm]

/-- Conjugated LoS channel vector from relay-side IRS `I` to relay `R` for UPA partition `sI`. -/
noncomputable def vecIR (g : RelayGeometry) (p : ChannelParams) (angIR : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) : Fin sI.horiz × Fin sI.vert → ℂ :=
  fun i ↦
    star (losLinkMatrix p (relayIrsPos g) (relayPos g) angIR UpaPartition.single sI
      (⟨0, by simp⟩, ⟨0, by simp⟩) i)

/-- Definitional unfolding of `vecIR`. -/
theorem vecIR_def (g : RelayGeometry) (p : ChannelParams) (angIR : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) :
    vecIR g p angIR sI =
      fun i ↦
        star (losLinkMatrix p (relayIrsPos g) (relayPos g) angIR UpaPartition.single sI
          (⟨0, by simp⟩, ⟨0, by simp⟩) i) :=
  rfl

/-- Pointwise evaluation of `vecIR`. -/
theorem vecIR_apply (g : RelayGeometry) (p : ChannelParams) (angIR : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    vecIR g p angIR sI i =
      star (losLinkMatrix p (relayIrsPos g) (relayPos g) angIR UpaPartition.single sI
        (⟨0, by simp⟩, ⟨0, by simp⟩) i) :=
  rfl

/-- Entrywise modulus of `vecIR`. -/
@[simp]
theorem norm_vecIR (g : RelayGeometry) (p : ChannelParams) (angIR : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    ‖vecIR g p angIR sI i‖ =
      p.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) := by
  rw [vecIR_apply, norm_star, norm_losLinkMatrix, dist_relayIrsPos_relayPos,
    norm_losLinkGain p (altRelayIrs_pos g)]

/-- LoS channel vector from relay `R` to relay-side IRS `I` for UPA partition `sI`. -/
noncomputable def vecRI (g : RelayGeometry) (p : ChannelParams) (angRI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) : Fin sI.horiz × Fin sI.vert → ℂ :=
  fun i ↦
    losLinkMatrix p (relayPos g) (relayIrsPos g) angRI sI UpaPartition.single
      i (⟨0, by simp⟩, ⟨0, by simp⟩)

/-- Definitional unfolding of `vecRI`. -/
theorem vecRI_def (g : RelayGeometry) (p : ChannelParams) (angRI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) :
    vecRI g p angRI sI =
      fun i ↦
        losLinkMatrix p (relayPos g) (relayIrsPos g) angRI sI UpaPartition.single
          i (⟨0, by simp⟩, ⟨0, by simp⟩) :=
  rfl

/-- Pointwise evaluation of `vecRI`. -/
theorem vecRI_apply (g : RelayGeometry) (p : ChannelParams) (angRI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    vecRI g p angRI sI i =
      losLinkMatrix p (relayPos g) (relayIrsPos g) angRI sI UpaPartition.single
        i (⟨0, by simp⟩, ⟨0, by simp⟩) :=
  rfl

/-- Entrywise modulus of `vecRI`. -/
@[simp]
theorem norm_vecRI (g : RelayGeometry) (p : ChannelParams) (angRI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    ‖vecRI g p angRI sI i‖ =
      p.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) := by
  rw [vecRI_apply, norm_losLinkMatrix, dist_relayPos_relayIrsPos,
    norm_losLinkGain p (altRelayIrs_pos g)]

/-- Conjugated LoS channel vector from relay-side IRS `I` to destination `D` for UPA partition
`sI`. -/
noncomputable def vecID (g : RelayGeometry) (p : ChannelParams) (angID : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) : Fin sI.horiz × Fin sI.vert → ℂ :=
  fun i ↦
    star (losLinkMatrix p (relayIrsPos g) (destPos g) angID UpaPartition.single sI
      (⟨0, by simp⟩, ⟨0, by simp⟩) i)

/-- Definitional unfolding of `vecID`. -/
theorem vecID_def (g : RelayGeometry) (p : ChannelParams) (angID : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) :
    vecID g p angID sI =
      fun i ↦
        star (losLinkMatrix p (relayIrsPos g) (destPos g) angID UpaPartition.single sI
          (⟨0, by simp⟩, ⟨0, by simp⟩) i) :=
  rfl

/-- Pointwise evaluation of `vecID`. -/
theorem vecID_apply (g : RelayGeometry) (p : ChannelParams) (angID : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    vecID g p angID sI i =
      star (losLinkMatrix p (relayIrsPos g) (destPos g) angID UpaPartition.single sI
        (⟨0, by simp⟩, ⟨0, by simp⟩) i) :=
  rfl

/-- Entrywise modulus of `vecID`. -/
@[simp]
theorem norm_vecID (g : RelayGeometry) (p : ChannelParams) (angID : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    ‖vecID g p angID sI i‖ =
      p.refGain ^ (1 / 2 : ℝ) /
        (g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ) := by
  rw [vecID_apply, norm_star, norm_losLinkMatrix, dist_relayIrsPos_destPos,
    norm_losLinkGain_sqrt p (by positivity [g.halfDist_pos]), add_comm]

/-- Effective SISO channel from source `S` to relay `R` with a single IRS deployed near `R`,
combining the direct LoS link `S → R` and the single-reflection path `S → I → R`. -/
noncomputable def singleIrsNearRChannelSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℂ :=
  InformationTheory.singleReflectChannel
    (scalarLosGain p (sourcePos g) (relayPos g))
    (vecIR g p angIR sI)
    (vecSI g p angSI sI)
    Φ

/-- Definitional unfolding of `singleIrsNearRChannelSR`. -/
theorem singleIrsNearRChannelSR_def (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) :
    singleIrsNearRChannelSR g p angSI sI angIR Φ =
      InformationTheory.singleReflectChannel
        (scalarLosGain p (sourcePos g) (relayPos g))
        (vecIR g p angIR sI)
        (vecSI g p angSI sI)
        Φ :=
  rfl

/-- Effective SISO channel from relay `R` to destination `D` with a single IRS deployed near `R`,
combining the direct LoS link `R → D` and the single-reflection path `R → I → D`. -/
noncomputable def singleIrsNearRChannelRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℂ :=
  InformationTheory.singleReflectChannel
    (scalarLosGain p (relayPos g) (destPos g))
    (vecID g p angID sI)
    (vecRI g p angRI sI)
    Φ

/-- Definitional unfolding of `singleIrsNearRChannelRD`. -/
theorem singleIrsNearRChannelRD_def (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) :
    singleIrsNearRChannelRD g p angRI sI angID Φ =
      InformationTheory.singleReflectChannel
        (scalarLosGain p (relayPos g) (destPos g))
        (vecID g p angID sI)
        (vecRI g p angRI sI)
        Φ :=
  rfl

/-- Maximum achievable rate in bps/Hz on the `S → R` hop for single-IRS deployment near `R`. -/
noncomputable def singleIrsNearRRateSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatio p * ‖singleIrsNearRChannelSR g p angSI sI angIR Φ‖ ^ 2)

/-- Definitional unfolding of `singleIrsNearRRateSR`. -/
theorem singleIrsNearRRateSR_def (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) :
    singleIrsNearRRateSR g p angSI sI angIR Φ =
      Real.logb 2 (1 + snrRatio p * ‖singleIrsNearRChannelSR g p angSI sI angIR Φ‖ ^ 2) :=
  rfl

/-- Maximum achievable rate in bps/Hz on the `R → D` hop for single-IRS deployment near `R`. -/
noncomputable def singleIrsNearRRateRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatio p * ‖singleIrsNearRChannelRD g p angRI sI angID Φ‖ ^ 2)

/-- Definitional unfolding of `singleIrsNearRRateRD`. -/
theorem singleIrsNearRRateRD_def (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) :
    singleIrsNearRRateRD g p angRI sI angID Φ =
      Real.logb 2 (1 + snrRatio p * ‖singleIrsNearRChannelRD g p angRI sI angID Φ‖ ^ 2) :=
  rfl

/-- End-to-end half-duplex DF relay capacity $C^{\mathrm{(R)}}$ for single-IRS deployment near `R`,
optimized over unimodular diagonal IRS phase-shift matrices on each hop. -/
noncomputable def singleIrsNearRCapacity (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M)
    (angIR angRI angID : LinkAngles) : ℝ :=
  (1 / 2 : ℝ) * min
    (sSup (singleIrsNearRRateSR g p angSI sI angIR ''
      {Φ | InformationTheory.IsUnimodularDiag Φ}))
    (sSup (singleIrsNearRRateRD g p angRI sI angID ''
      {Φ | InformationTheory.IsUnimodularDiag Φ}))

/-- Definitional unfolding of `singleIrsNearRCapacity`. -/
theorem singleIrsNearRCapacity_def (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M)
    (angIR angRI angID : LinkAngles) :
    singleIrsNearRCapacity g p angSI sI angIR angRI angID =
      (1 / 2 : ℝ) * min
        (sSup (singleIrsNearRRateSR g p angSI sI angIR ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}))
        (sSup (singleIrsNearRRateRD g p angRI sI angID ''
          {Φ | InformationTheory.IsUnimodularDiag Φ})) :=
  rfl

/-- Optimal coherent phase-alignment IRS reflection matrix for the `S → I → R` link when the IRS is
deployed near `R`. -/
noncomputable def optSingleIrsNearRPhaseSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ :=
  InformationTheory.optSingleReflectPhase
    (scalarLosGain p (sourcePos g) (relayPos g))
    (vecIR g p angIR sI)
    (vecSI g p angSI sI)

/-- Definitional unfolding of `optSingleIrsNearRPhaseSR`. -/
theorem optSingleIrsNearRPhaseSR_def (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    optSingleIrsNearRPhaseSR g p angSI sI angIR =
      InformationTheory.optSingleReflectPhase
        (scalarLosGain p (sourcePos g) (relayPos g))
        (vecIR g p angIR sI)
        (vecSI g p angSI sI) :=
  rfl

/-- Optimal coherent phase-alignment IRS reflection matrix for the `R → I → D` link when the IRS is
deployed near `R`. -/
noncomputable def optSingleIrsNearRPhaseRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ :=
  InformationTheory.optSingleReflectPhase
    (scalarLosGain p (relayPos g) (destPos g))
    (vecID g p angID sI)
    (vecRI g p angRI sI)

/-- Definitional unfolding of `optSingleIrsNearRPhaseRD`. -/
theorem optSingleIrsNearRPhaseRD_def (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    optSingleIrsNearRPhaseRD g p angRI sI angID =
      InformationTheory.optSingleReflectPhase
        (scalarLosGain p (relayPos g) (destPos g))
        (vecID g p angID sI)
        (vecRI g p angRI sI) :=
  rfl

/-- `optSingleIrsNearRPhaseSR` is a unimodular diagonal reflection matrix. -/
@[simp]
theorem isUnimodularDiag_optSingleIrsNearRPhaseSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    InformationTheory.IsUnimodularDiag (optSingleIrsNearRPhaseSR g p angSI sI angIR) :=
  InformationTheory.isUnimodularDiag_optSingleReflectPhase _ _ _

/-- `optSingleIrsNearRPhaseRD` is a unimodular diagonal reflection matrix. -/
@[simp]
theorem isUnimodularDiag_optSingleIrsNearRPhaseRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    InformationTheory.IsUnimodularDiag (optSingleIrsNearRPhaseRD g p angRI sI angID) :=
  InformationTheory.isUnimodularDiag_optSingleReflectPhase _ _ _

/-- Global optimality of `optSingleIrsNearRPhaseSR` for the `S → R` rate among all unimodular
diagonal IRS phase-shift matrices. -/
theorem singleIrsNearRRateSR_le_opt (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    {Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ}
    (hΦ : InformationTheory.IsUnimodularDiag Φ) :
    singleIrsNearRRateSR g p angSI sI angIR Φ ≤
      singleIrsNearRRateSR g p angSI sI angIR (optSingleIrsNearRPhaseSR g p angSI sI angIR) :=
  logb_reflectRate_le_opt (snrRatio_pos p).le _ _ _ hΦ

/-- Global optimality of `optSingleIrsNearRPhaseRD` for the `R → D` rate among all unimodular
diagonal IRS phase-shift matrices. -/
theorem singleIrsNearRRateRD_le_opt (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    {Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ}
    (hΦ : InformationTheory.IsUnimodularDiag Φ) :
    singleIrsNearRRateRD g p angRI sI angID Φ ≤
      singleIrsNearRRateRD g p angRI sI angID (optSingleIrsNearRPhaseRD g p angRI sI angID) :=
  logb_reflectRate_le_opt (snrRatio_pos p).le _ _ _ hΦ

/-- Attainment of the supremum `S → R` hop rate at `optSingleIrsNearRPhaseSR` for single-IRS
deployment near relay `R`. -/
theorem sSup_singleIrsNearRRateSR_eq_opt (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    sSup (singleIrsNearRRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      singleIrsNearRRateSR g p angSI sI angIR (optSingleIrsNearRPhaseSR g p angSI sI angIR) :=
  sSup_logb_reflectRate_eq_opt (snrRatio_pos p).le _ _ _

/-- Attainment of the supremum `R → D` hop rate at `optSingleIrsNearRPhaseRD` for single-IRS
deployment near relay `R`. -/
theorem sSup_singleIrsNearRRateRD_eq_opt (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    sSup (singleIrsNearRRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      singleIrsNearRRateRD g p angRI sI angID (optSingleIrsNearRPhaseRD g p angRI sI angID) :=
  sSup_logb_reflectRate_eq_opt (snrRatio_pos p).le _ _ _

/-- Supremum attainment on the `S → R` hop for single-IRS deployment near `R`. -/
theorem sSup_singleIrsNearRRateSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    sSup (singleIrsNearRRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            (M : ℝ) * p.refGain /
              (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
                (g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) := by
  have hfn :
      singleIrsNearRRateSR g p angSI sI angIR = fun Φ ↦
        Real.logb 2
          (1 + snrRatio p *
            ‖InformationTheory.singleReflectChannel
              (scalarLosGain p (sourcePos g) (relayPos g))
              (vecIR g p angIR sI) (vecSI g p angSI sI) Φ‖ ^ 2) :=
    rfl
  rw [hfn, sSup_logb_reflectRate_eq (snrRatio_pos p).le, scalarLosGain_def,
    dist_sourcePos_relayPos, norm_losLinkGain p g.halfDist_pos]
  have hsum := reflectGain_sum_eq p (norm_vecIR g p angIR sI) (norm_vecSI g p angSI sI)
  rw [UpaPartition.card_prod_eq] at hsum
  rw [hsum]

/-- Supremum attainment on the `R → D` hop for single-IRS deployment near `R`. -/
theorem sSup_singleIrsNearRRateRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    sSup (singleIrsNearRRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            (M : ℝ) * p.refGain /
              (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
                (g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) := by
  have hfn :
      singleIrsNearRRateRD g p angRI sI angID = fun Φ ↦
        Real.logb 2
          (1 + snrRatio p *
            ‖InformationTheory.singleReflectChannel
              (scalarLosGain p (relayPos g) (destPos g))
              (vecID g p angID sI) (vecRI g p angRI sI) Φ‖ ^ 2) :=
    rfl
  rw [hfn, sSup_logb_reflectRate_eq (snrRatio_pos p).le, scalarLosGain_def,
    dist_relayPos_destPos, norm_losLinkGain p g.halfDist_pos]
  have hsum := reflectGain_sum_eq p (norm_vecID g p angID sI) (norm_vecRI g p angRI sI)
  rw [UpaPartition.card_prod_eq,
    mul_comm ((g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))] at hsum
  rw [hsum]

/-- Link symmetry between the maximum `S → R` and `R → D` achievable rates under single-IRS
deployment near relay `R`. -/
theorem sSup_singleIrsNearRRateSR_eq_RD (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR angRI angID : LinkAngles) :
    sSup (singleIrsNearRRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      sSup (singleIrsNearRRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
  rw [sSup_singleIrsNearRRateSR, sSup_singleIrsNearRRateRD]

/-- Reduction of `singleIrsNearRCapacity` to half the maximum `S → R` hop rate by link symmetry. -/
theorem singleIrsNearRCapacity_eq_half_sSup_SR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR angRI angID : LinkAngles) :
    singleIrsNearRCapacity g p angSI sI angIR angRI angID =
      (1 / 2 : ℝ) * sSup (singleIrsNearRRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
  rw [singleIrsNearRCapacity_def, sSup_singleIrsNearRRateSR_eq_RD g p angSI sI angIR angRI angID,
    min_self]

/-- Exact closed-form capacity $C^{\mathrm{(R)}}$ for single-IRS deployment near relay `R`. -/
theorem singleIrsNearRCapacity_eq (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M)
    (angIR angRI angID : LinkAngles) :
    singleIrsNearRCapacity g p angSI sI angIR angRI angID =
      InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            (M : ℝ) * p.refGain /
              (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
                (g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) := by
  rw [singleIrsNearRCapacity_eq_half_sSup_SR, sSup_singleIrsNearRRateSR]
  ring

/-- Asymptotic logarithmic capacity scaling law for single-IRS deployment near relay `R`:
the normalized capacity `C^(R)(M) / log₂ M` converges to `1` as `M → ∞`. -/
theorem proposition1_singleIrsNearR_scaling (g : RelayGeometry) (p : ChannelParams)
    (sI : ∀ M, UpaPartition M) (angSI angIR angRI angID : ℕ → LinkAngles) :
    Filter.Tendsto
      (fun M : ℕ ↦
        singleIrsNearRCapacity g p (angSI M) (sI M) (angIR M) (angRI M) (angID M) /
          Real.logb 2 M)
      Filter.atTop (nhds 1) := by
  let a : ℝ := p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ)
  let b : ℝ :=
    p.refGain /
      (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))
  have hb : 0 < b :=
    div_pos p.refGain_pos
      (mul_pos (Real.rpow_pos_of_pos (altRelayIrs_pos g) _)
        (Real.rpow_pos_of_pos (by positivity [g.halfDist_pos]) _))
  have hlim := InformationTheory.tendsto_halfLog2Rate_linear_div_log2 (a := a) (snrRatio_pos p) hb
  refine hlim.congr (fun M ↦ ?_)
  rw [singleIrsNearRCapacity_eq]
  have hmul :
      (M : ℝ) * p.refGain /
          (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
            (g.altRelayIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ)) =
        b * (M : ℝ) := by
    simp only [b]
    ring
  rw [hmul]

end NearRelay

/-! ### 2. Single-IRS Deployment near Source `S` or Destination `D` -/

section NearEndNodes

/-- LoS channel vector from source `S` to source-side IRS `I` for UPA partition `sI`. -/
noncomputable def nearSVecSI (g : RelayGeometry) (p : ChannelParams) (angSI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) : Fin sI.horiz × Fin sI.vert → ℂ :=
  fun i ↦
    losLinkMatrix p (sourcePos g) (sourceIrsPos g) angSI sI UpaPartition.single
      i (⟨0, by simp⟩, ⟨0, by simp⟩)

/-- Definitional unfolding of `nearSVecSI`. -/
theorem nearSVecSI_def (g : RelayGeometry) (p : ChannelParams) (angSI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) :
    nearSVecSI g p angSI sI =
      fun i ↦
        losLinkMatrix p (sourcePos g) (sourceIrsPos g) angSI sI UpaPartition.single
          i (⟨0, by simp⟩, ⟨0, by simp⟩) :=
  rfl

/-- Pointwise evaluation of `nearSVecSI`. -/
theorem nearSVecSI_apply (g : RelayGeometry) (p : ChannelParams) (angSI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    nearSVecSI g p angSI sI i =
      losLinkMatrix p (sourcePos g) (sourceIrsPos g) angSI sI UpaPartition.single
        i (⟨0, by simp⟩, ⟨0, by simp⟩) :=
  rfl

/-- Entrywise modulus of `nearSVecSI`. -/
@[simp]
theorem norm_nearSVecSI (g : RelayGeometry) (p : ChannelParams) (angSI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    ‖nearSVecSI g p angSI sI i‖ =
      p.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) := by
  rw [nearSVecSI_apply, norm_losLinkMatrix, dist_sourcePos_sourceIrsPos,
    norm_losLinkGain p g.altEndIrs_pos]

/-- Conjugated LoS channel vector from source-side IRS `I` to relay `R` for UPA partition `sI`. -/
noncomputable def nearSVecIR (g : RelayGeometry) (p : ChannelParams) (angIR : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) : Fin sI.horiz × Fin sI.vert → ℂ :=
  fun i ↦
    star (losLinkMatrix p (sourceIrsPos g) (relayPos g) angIR UpaPartition.single sI
      (⟨0, by simp⟩, ⟨0, by simp⟩) i)

/-- Definitional unfolding of `nearSVecIR`. -/
theorem nearSVecIR_def (g : RelayGeometry) (p : ChannelParams) (angIR : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) :
    nearSVecIR g p angIR sI =
      fun i ↦
        star (losLinkMatrix p (sourceIrsPos g) (relayPos g) angIR UpaPartition.single sI
          (⟨0, by simp⟩, ⟨0, by simp⟩) i) :=
  rfl

/-- Pointwise evaluation of `nearSVecIR`. -/
theorem nearSVecIR_apply (g : RelayGeometry) (p : ChannelParams) (angIR : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    nearSVecIR g p angIR sI i =
      star (losLinkMatrix p (sourceIrsPos g) (relayPos g) angIR UpaPartition.single sI
        (⟨0, by simp⟩, ⟨0, by simp⟩) i) :=
  rfl

/-- Entrywise modulus of `nearSVecIR`. -/
@[simp]
theorem norm_nearSVecIR (g : RelayGeometry) (p : ChannelParams) (angIR : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    ‖nearSVecIR g p angIR sI i‖ =
      p.refGain ^ (1 / 2 : ℝ) /
        (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ) := by
  rw [nearSVecIR_apply, norm_star, norm_losLinkMatrix, dist_sourceIrsPos_relayPos,
    norm_losLinkGain_sqrt p (by positivity [g.halfDist_pos]), add_comm]

/-- Effective SISO channel from source `S` to relay `R` with a single IRS deployed near `S`. -/
noncomputable def singleIrsNearSChannelSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℂ :=
  InformationTheory.singleReflectChannel
    (scalarLosGain p (sourcePos g) (relayPos g))
    (nearSVecIR g p angIR sI)
    (nearSVecSI g p angSI sI)
    Φ

/-- Definitional unfolding of `singleIrsNearSChannelSR`. -/
theorem singleIrsNearSChannelSR_def (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) :
    singleIrsNearSChannelSR g p angSI sI angIR Φ =
      InformationTheory.singleReflectChannel
        (scalarLosGain p (sourcePos g) (relayPos g))
        (nearSVecIR g p angIR sI)
        (nearSVecSI g p angSI sI)
        Φ :=
  rfl

/-- Effective SISO channel from relay `R` to destination `D` when a single IRS is deployed near
source `S` (direct LoS link only). -/
noncomputable def singleIrsNearSChannelRD (g : RelayGeometry) (p : ChannelParams) : ℂ :=
  scalarLosGain p (relayPos g) (destPos g)

/-- Definitional unfolding of `singleIrsNearSChannelRD`. -/
theorem singleIrsNearSChannelRD_def (g : RelayGeometry) (p : ChannelParams) :
    singleIrsNearSChannelRD g p = scalarLosGain p (relayPos g) (destPos g) :=
  rfl

/-- Maximum achievable rate in bps/Hz on the `S → R` hop for single-IRS deployment near `S`. -/
noncomputable def singleIrsNearSRateSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatio p * ‖singleIrsNearSChannelSR g p angSI sI angIR Φ‖ ^ 2)

/-- Definitional unfolding of `singleIrsNearSRateSR`. -/
theorem singleIrsNearSRateSR_def (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) :
    singleIrsNearSRateSR g p angSI sI angIR Φ =
      Real.logb 2 (1 + snrRatio p * ‖singleIrsNearSChannelSR g p angSI sI angIR Φ‖ ^ 2) :=
  rfl

/-- Achievable rate in bps/Hz on the unassisted `R → D` hop for single-IRS deployment near `S`. -/
noncomputable def singleIrsNearSRateRD (g : RelayGeometry) (p : ChannelParams) : ℝ :=
  Real.logb 2 (1 + snrRatio p * ‖singleIrsNearSChannelRD g p‖ ^ 2)

/-- Definitional unfolding of `singleIrsNearSRateRD`. -/
theorem singleIrsNearSRateRD_def (g : RelayGeometry) (p : ChannelParams) :
    singleIrsNearSRateRD g p =
      Real.logb 2 (1 + snrRatio p * ‖singleIrsNearSChannelRD g p‖ ^ 2) :=
  rfl

/-- Closed-form evaluation of `singleIrsNearSRateRD`. -/
theorem singleIrsNearSRateRD_eq (g : RelayGeometry) (p : ChannelParams) :
    singleIrsNearSRateRD g p =
      2 * InformationTheory.halfLog2Rate (snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp) := by
  rw [singleIrsNearSRateRD_def, singleIrsNearSChannelRD_def, scalarLosGain_def,
    dist_relayPos_destPos, norm_losLinkGain p g.halfDist_pos, div_pow,
    rpow_half_sq p.refGain_pos.le, rpow_div_two_sq g.halfDist_pos.le,
    InformationTheory.halfLog2Rate_def, mul_div_assoc]
  ring

/-- Optimal coherent phase-alignment IRS reflection matrix for the `S → I → R` link when the IRS is
deployed near source `S`. -/
noncomputable def optSingleIrsNearSPhaseSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ :=
  InformationTheory.optSingleReflectPhase
    (scalarLosGain p (sourcePos g) (relayPos g))
    (nearSVecIR g p angIR sI)
    (nearSVecSI g p angSI sI)

/-- Definitional unfolding of `optSingleIrsNearSPhaseSR`. -/
theorem optSingleIrsNearSPhaseSR_def (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    optSingleIrsNearSPhaseSR g p angSI sI angIR =
      InformationTheory.optSingleReflectPhase
        (scalarLosGain p (sourcePos g) (relayPos g))
        (nearSVecIR g p angIR sI)
        (nearSVecSI g p angSI sI) :=
  rfl

/-- `optSingleIrsNearSPhaseSR` is unimodular diagonal. -/
@[simp]
theorem isUnimodularDiag_optSingleIrsNearSPhaseSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    InformationTheory.IsUnimodularDiag (optSingleIrsNearSPhaseSR g p angSI sI angIR) :=
  InformationTheory.isUnimodularDiag_optSingleReflectPhase _ _ _

/-- End-to-end half-duplex DF relay capacity $C^{\mathrm{(S)}}$ for single-IRS deployment near
source `S`. -/
noncomputable def singleIrsNearSCapacity (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) : ℝ :=
  (1 / 2 : ℝ) * min
    (sSup (singleIrsNearSRateSR g p angSI sI angIR ''
      {Φ | InformationTheory.IsUnimodularDiag Φ}))
    (sSup (Function.const
      (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
      (singleIrsNearSRateRD g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}))

/-- Definitional unfolding of `singleIrsNearSCapacity`. -/
theorem singleIrsNearSCapacity_def (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    singleIrsNearSCapacity g p angSI sI angIR =
      (1 / 2 : ℝ) * min
        (sSup (singleIrsNearSRateSR g p angSI sI angIR ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}))
        (sSup (Function.const
          (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
          (singleIrsNearSRateRD g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ})) :=
  rfl

/-- Attainment of the supremum `S → R` hop rate at `optSingleIrsNearSPhaseSR` for single-IRS
deployment near source `S`. -/
theorem sSup_singleIrsNearSRateSR_eq_opt (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    sSup (singleIrsNearSRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      singleIrsNearSRateSR g p angSI sI angIR (optSingleIrsNearSPhaseSR g p angSI sI angIR) :=
  sSup_logb_reflectRate_eq_opt (snrRatio_pos p).le _ _ _

/-- Closed-form maximum `S → R` hop rate for single-IRS deployment near source `S`. -/
theorem sSup_singleIrsNearSRateSR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    sSup (singleIrsNearSRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            (M : ℝ) * p.refGain /
              (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
                (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) := by
  have hfn :
      singleIrsNearSRateSR g p angSI sI angIR = fun Φ ↦
        Real.logb 2
          (1 + snrRatio p *
            ‖InformationTheory.singleReflectChannel
              (scalarLosGain p (sourcePos g) (relayPos g))
              (nearSVecIR g p angIR sI) (nearSVecSI g p angSI sI) Φ‖ ^ 2) :=
    rfl
  rw [hfn, sSup_logb_reflectRate_eq (snrRatio_pos p).le, scalarLosGain_def,
    dist_sourcePos_relayPos, norm_losLinkGain p g.halfDist_pos]
  have hsum := reflectGain_sum_eq p (norm_nearSVecIR g p angIR sI) (norm_nearSVecSI g p angSI sI)
  rw [UpaPartition.card_prod_eq,
    mul_comm ((g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))] at hsum
  rw [hsum]

/-- Non-strict hop dominance: the maximum `S → R` rate is at least the `R → D` rate for all
`M : ℕ` under single-IRS deployment near `S`. -/
theorem singleIrsNearSRateRD_le_sSup_SR (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    sSup (Function.const
      (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
      (singleIrsNearSRateRD g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) ≤
      sSup (singleIrsNearSRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
  rw [sSup_const_unimodular, singleIrsNearSRateRD_eq, sSup_singleIrsNearSRateSR]
  exact mul_le_mul_of_nonneg_left
    (halfLog2Rate_direct_le_reflect g p M g.altEndIrs_pos) (by positivity)

/-- Strict hop rate dominance under single-IRS deployment near source `S`: for any positive element
count `0 < M`, the optimal `S → R` hop rate strictly exceeds the `R → D` hop rate. -/
theorem singleIrsNearSRateSR_opt_gt_RD (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (hM : 0 < M) (sI : UpaPartition M) (angIR : LinkAngles) :
    sSup (Function.const
      (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
      (singleIrsNearSRateRD g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) <
      sSup (singleIrsNearSRateSR g p angSI sI angIR ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
  rw [sSup_const_unimodular, singleIrsNearSRateRD_eq, sSup_singleIrsNearSRateSR]
  exact mul_lt_mul_of_pos_left
    (halfLog2Rate_direct_lt_reflect g p hM g.altEndIrs_pos) (by positivity)

/-- Exact closed-form capacity $C^{\mathrm{(S)}}$ for single-IRS deployment near source `S`,
bottlenecked by the unassisted `R → D` hop. -/
theorem singleIrsNearSCapacity_eq (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR : LinkAngles) :
    singleIrsNearSCapacity g p angSI sI angIR =
      InformationTheory.halfLog2Rate (snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp) := by
  rw [singleIrsNearSCapacity_def, min_eq_right (singleIrsNearSRateRD_le_sSup_SR g p angSI sI angIR),
    sSup_const_unimodular, singleIrsNearSRateRD_eq]
  ring

/-- Asymptotic logarithmic capacity scaling law for single-IRS deployment near source `S`:
the normalized capacity `C^(S)(M) / log₂ M` converges to `0` as `M → ∞`. -/
theorem proposition2_singleIrsNearS_scaling (g : RelayGeometry) (p : ChannelParams)
    (sI : ∀ M, UpaPartition M) (angSI angIR : ℕ → LinkAngles) :
    Filter.Tendsto
      (fun M : ℕ ↦
        singleIrsNearSCapacity g p (angSI M) (sI M) (angIR M) / Real.logb 2 M)
      Filter.atTop (nhds 0) := by
  have hlim := InformationTheory.tendsto_halfLog2Rate_const_div_log2
    (snr := snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp)
    (by positivity [snrRatio_pos p, p.refGain_pos, g.halfDist_pos])
  refine hlim.congr (fun M ↦ ?_)
  rw [singleIrsNearSCapacity_eq]

/-- LoS channel vector from relay `R` to destination-side IRS `I` for UPA partition `sI`. -/
noncomputable def nearDVecRI (g : RelayGeometry) (p : ChannelParams) (angRI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) : Fin sI.horiz × Fin sI.vert → ℂ :=
  fun i ↦
    losLinkMatrix p (relayPos g) (destIrsPos g) angRI sI UpaPartition.single
      i (⟨0, by simp⟩, ⟨0, by simp⟩)

/-- Definitional unfolding of `nearDVecRI`. -/
theorem nearDVecRI_def (g : RelayGeometry) (p : ChannelParams) (angRI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) :
    nearDVecRI g p angRI sI =
      fun i ↦
        losLinkMatrix p (relayPos g) (destIrsPos g) angRI sI UpaPartition.single
          i (⟨0, by simp⟩, ⟨0, by simp⟩) :=
  rfl

/-- Pointwise evaluation of `nearDVecRI`. -/
theorem nearDVecRI_apply (g : RelayGeometry) (p : ChannelParams) (angRI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    nearDVecRI g p angRI sI i =
      losLinkMatrix p (relayPos g) (destIrsPos g) angRI sI UpaPartition.single
        i (⟨0, by simp⟩, ⟨0, by simp⟩) :=
  rfl

/-- Entrywise modulus of `nearDVecRI`. -/
@[simp]
theorem norm_nearDVecRI (g : RelayGeometry) (p : ChannelParams) (angRI : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    ‖nearDVecRI g p angRI sI i‖ =
      p.refGain ^ (1 / 2 : ℝ) /
        (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ) := by
  rw [nearDVecRI_apply, norm_losLinkMatrix, dist_relayPos_destIrsPos,
    norm_losLinkGain_sqrt p (by positivity [g.halfDist_pos]), add_comm]

/-- Conjugated LoS channel vector from destination-side IRS `I` to destination `D` for UPA
partition `sI`. -/
noncomputable def nearDVecID (g : RelayGeometry) (p : ChannelParams) (angID : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) : Fin sI.horiz × Fin sI.vert → ℂ :=
  fun i ↦
    star (losLinkMatrix p (destIrsPos g) (destPos g) angID UpaPartition.single sI
      (⟨0, by simp⟩, ⟨0, by simp⟩) i)

/-- Definitional unfolding of `nearDVecID`. -/
theorem nearDVecID_def (g : RelayGeometry) (p : ChannelParams) (angID : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) :
    nearDVecID g p angID sI =
      fun i ↦
        star (losLinkMatrix p (destIrsPos g) (destPos g) angID UpaPartition.single sI
          (⟨0, by simp⟩, ⟨0, by simp⟩) i) :=
  rfl

/-- Pointwise evaluation of `nearDVecID`. -/
theorem nearDVecID_apply (g : RelayGeometry) (p : ChannelParams) (angID : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    nearDVecID g p angID sI i =
      star (losLinkMatrix p (destIrsPos g) (destPos g) angID UpaPartition.single sI
        (⟨0, by simp⟩, ⟨0, by simp⟩) i) :=
  rfl

/-- Entrywise modulus of `nearDVecID`. -/
@[simp]
theorem norm_nearDVecID (g : RelayGeometry) (p : ChannelParams) (angID : LinkAngles)
    {M : ℕ} (sI : UpaPartition M) (i : Fin sI.horiz × Fin sI.vert) :
    ‖nearDVecID g p angID sI i‖ =
      p.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) := by
  rw [nearDVecID_apply, norm_star, norm_losLinkMatrix, dist_destIrsPos_destPos,
    norm_losLinkGain p g.altEndIrs_pos]

/-- Effective SISO channel from source `S` to relay `R` when a single IRS is deployed near
destination `D` (direct LoS link only). -/
noncomputable def singleIrsNearDChannelSR (g : RelayGeometry) (p : ChannelParams) : ℂ :=
  scalarLosGain p (sourcePos g) (relayPos g)

/-- Definitional unfolding of `singleIrsNearDChannelSR`. -/
theorem singleIrsNearDChannelSR_def (g : RelayGeometry) (p : ChannelParams) :
    singleIrsNearDChannelSR g p = scalarLosGain p (sourcePos g) (relayPos g) :=
  rfl

/-- Effective SISO channel from relay `R` to destination `D` with a single IRS deployed near `D`. -/
noncomputable def singleIrsNearDChannelRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℂ :=
  InformationTheory.singleReflectChannel
    (scalarLosGain p (relayPos g) (destPos g))
    (nearDVecID g p angID sI)
    (nearDVecRI g p angRI sI)
    Φ

/-- Definitional unfolding of `singleIrsNearDChannelRD`. -/
theorem singleIrsNearDChannelRD_def (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) :
    singleIrsNearDChannelRD g p angRI sI angID Φ =
      InformationTheory.singleReflectChannel
        (scalarLosGain p (relayPos g) (destPos g))
        (nearDVecID g p angID sI)
        (nearDVecRI g p angRI sI)
        Φ :=
  rfl

/-- Achievable rate in bps/Hz on the unassisted `S → R` hop for single-IRS deployment near `D`. -/
noncomputable def singleIrsNearDRateSR (g : RelayGeometry) (p : ChannelParams) : ℝ :=
  Real.logb 2 (1 + snrRatio p * ‖singleIrsNearDChannelSR g p‖ ^ 2)

/-- Definitional unfolding of `singleIrsNearDRateSR`. -/
theorem singleIrsNearDRateSR_def (g : RelayGeometry) (p : ChannelParams) :
    singleIrsNearDRateSR g p =
      Real.logb 2 (1 + snrRatio p * ‖singleIrsNearDChannelSR g p‖ ^ 2) :=
  rfl

/-- Maximum achievable rate in bps/Hz on the `R → D` hop for single-IRS deployment near `D`. -/
noncomputable def singleIrsNearDRateRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatio p * ‖singleIrsNearDChannelRD g p angRI sI angID Φ‖ ^ 2)

/-- Definitional unfolding of `singleIrsNearDRateRD`. -/
theorem singleIrsNearDRateRD_def (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles)
    (Φ : Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ) :
    singleIrsNearDRateRD g p angRI sI angID Φ =
      Real.logb 2 (1 + snrRatio p * ‖singleIrsNearDChannelRD g p angRI sI angID Φ‖ ^ 2) :=
  rfl

/-- Closed-form evaluation of `singleIrsNearDRateSR`. -/
theorem singleIrsNearDRateSR_eq (g : RelayGeometry) (p : ChannelParams) :
    singleIrsNearDRateSR g p =
      2 * InformationTheory.halfLog2Rate (snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp) := by
  rw [singleIrsNearDRateSR_def, singleIrsNearDChannelSR_def, scalarLosGain_def,
    dist_sourcePos_relayPos, norm_losLinkGain p g.halfDist_pos, div_pow,
    rpow_half_sq p.refGain_pos.le, rpow_div_two_sq g.halfDist_pos.le,
    InformationTheory.halfLog2Rate_def, mul_div_assoc]
  ring

/-- Optimal coherent phase-alignment IRS reflection matrix for the `R → I → D` link when the IRS is
deployed near destination `D`. -/
noncomputable def optSingleIrsNearDPhaseRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ :=
  InformationTheory.optSingleReflectPhase
    (scalarLosGain p (relayPos g) (destPos g))
    (nearDVecID g p angID sI)
    (nearDVecRI g p angRI sI)

/-- Definitional unfolding of `optSingleIrsNearDPhaseRD`. -/
theorem optSingleIrsNearDPhaseRD_def (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    optSingleIrsNearDPhaseRD g p angRI sI angID =
      InformationTheory.optSingleReflectPhase
        (scalarLosGain p (relayPos g) (destPos g))
        (nearDVecID g p angID sI)
        (nearDVecRI g p angRI sI) :=
  rfl

/-- `optSingleIrsNearDPhaseRD` is unimodular diagonal. -/
@[simp]
theorem isUnimodularDiag_optSingleIrsNearDPhaseRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    InformationTheory.IsUnimodularDiag (optSingleIrsNearDPhaseRD g p angRI sI angID) :=
  InformationTheory.isUnimodularDiag_optSingleReflectPhase _ _ _

/-- End-to-end half-duplex DF relay capacity $C^{\mathrm{(D)}}$ for single-IRS deployment near
destination `D`. -/
noncomputable def singleIrsNearDCapacity (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) : ℝ :=
  (1 / 2 : ℝ) * min
    (sSup (Function.const
      (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
      (singleIrsNearDRateSR g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}))
    (sSup (singleIrsNearDRateRD g p angRI sI angID ''
      {Φ | InformationTheory.IsUnimodularDiag Φ}))

/-- Definitional unfolding of `singleIrsNearDCapacity`. -/
theorem singleIrsNearDCapacity_def (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    singleIrsNearDCapacity g p angRI sI angID =
      (1 / 2 : ℝ) * min
        (sSup (Function.const
          (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
          (singleIrsNearDRateSR g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}))
        (sSup (singleIrsNearDRateRD g p angRI sI angID ''
          {Φ | InformationTheory.IsUnimodularDiag Φ})) :=
  rfl

/-- Attainment of the supremum `R → D` hop rate at `optSingleIrsNearDPhaseRD` for single-IRS
deployment near destination `D`. -/
theorem sSup_singleIrsNearDRateRD_eq_opt (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    sSup (singleIrsNearDRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      singleIrsNearDRateRD g p angRI sI angID (optSingleIrsNearDPhaseRD g p angRI sI angID) :=
  sSup_logb_reflectRate_eq_opt (snrRatio_pos p).le _ _ _

/-- Closed-form maximum `R → D` hop rate for single-IRS deployment near destination `D`. -/
theorem sSup_singleIrsNearDRateRD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    sSup (singleIrsNearDRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) =
      2 * InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            (M : ℝ) * p.refGain /
              (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
                (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) := by
  have hfn :
      singleIrsNearDRateRD g p angRI sI angID = fun Φ ↦
        Real.logb 2
          (1 + snrRatio p *
            ‖InformationTheory.singleReflectChannel
              (scalarLosGain p (relayPos g) (destPos g))
              (nearDVecID g p angID sI) (nearDVecRI g p angRI sI) Φ‖ ^ 2) :=
    rfl
  rw [hfn, sSup_logb_reflectRate_eq (snrRatio_pos p).le, scalarLosGain_def,
    dist_relayPos_destPos, norm_losLinkGain p g.halfDist_pos]
  have hsum := reflectGain_sum_eq p (norm_nearDVecID g p angID sI) (norm_nearDVecRI g p angRI sI)
  rw [UpaPartition.card_prod_eq] at hsum
  rw [hsum]

/-- Non-strict hop dominance under single-IRS deployment near `D`: the `S → R` rate is at most
the maximum `R → D` rate for all `M : ℕ`. -/
theorem singleIrsNearDRateSR_le_sSup_RD (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    sSup (Function.const
      (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
      (singleIrsNearDRateSR g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) ≤
      sSup (singleIrsNearDRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
  rw [sSup_const_unimodular, singleIrsNearDRateSR_eq, sSup_singleIrsNearDRateRD]
  exact mul_le_mul_of_nonneg_left
    (halfLog2Rate_direct_le_reflect g p M g.altEndIrs_pos) (by positivity)

/-- Strict hop rate dominance under single-IRS deployment near destination `D`: for any positive
element count `0 < M`, the optimal `R → D` hop rate strictly exceeds the `S → R` hop rate. -/
theorem singleIrsNearDRateRD_opt_gt_SR (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (hM : 0 < M) (sI : UpaPartition M) (angID : LinkAngles) :
    sSup (Function.const
      (Matrix (Fin sI.horiz × Fin sI.vert) (Fin sI.horiz × Fin sI.vert) ℂ)
      (singleIrsNearDRateSR g p) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) <
      sSup (singleIrsNearDRateRD g p angRI sI angID ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
  rw [sSup_const_unimodular, singleIrsNearDRateSR_eq, sSup_singleIrsNearDRateRD]
  exact mul_lt_mul_of_pos_left
    (halfLog2Rate_direct_lt_reflect g p hM g.altEndIrs_pos) (by positivity)

/-- Exact closed-form capacity $C^{\mathrm{(D)}}$ for single-IRS deployment near destination `D`,
bottlenecked by the unassisted `S → R` hop. -/
theorem singleIrsNearDCapacity_eq (g : RelayGeometry) (p : ChannelParams)
    (angRI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angID : LinkAngles) :
    singleIrsNearDCapacity g p angRI sI angID =
      InformationTheory.halfLog2Rate (snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp) := by
  rw [singleIrsNearDCapacity_def, min_eq_left (singleIrsNearDRateSR_le_sSup_RD g p angRI sI angID),
    sSup_const_unimodular, singleIrsNearDRateSR_eq]
  ring

/-- Equality $C^{\mathrm{(D)}} = C^{\mathrm{(S)}}$ between single-IRS deployments near destination
`D` and near source `S`. -/
theorem singleIrsNearDCapacity_eq_nearS (g : RelayGeometry) (p : ChannelParams)
    (angSI : LinkAngles) {M : ℕ} (sI : UpaPartition M) (angIR angRI angID : LinkAngles) :
    singleIrsNearDCapacity g p angRI sI angID = singleIrsNearSCapacity g p angSI sI angIR := by
  rw [singleIrsNearDCapacity_eq, singleIrsNearSCapacity_eq]

/-- Asymptotic logarithmic capacity scaling law for single-IRS deployment near destination `D`:
the normalized capacity `C^(D)(M) / log₂ M` converges to `0` as `M → ∞`. -/
theorem singleIrsNearDCapacity_scaling (g : RelayGeometry) (p : ChannelParams)
    (sI : ∀ M, UpaPartition M) (angRI angID : ℕ → LinkAngles) :
    Filter.Tendsto
      (fun M : ℕ ↦
        singleIrsNearDCapacity g p (angRI M) (sI M) (angID M) / Real.logb 2 M)
      Filter.atTop (nhds 0) := by
  have hlim := InformationTheory.tendsto_halfLog2Rate_const_div_log2
    (snr := snrRatio p * p.refGain / g.halfDist ^ p.pathLossExp)
    (by positivity [snrRatio_pos p, p.refGain_pos, g.halfDist_pos])
  refine hlim.congr (fun M ↦ ?_)
  rw [singleIrsNearDCapacity_eq]

/-! ### 3. Comparison of Single-IRS Deployment Strategies -/

/-- Non-asymptotic capacity dominance $C^{\mathrm{(S)}} \le C^{\mathrm{(R)}}$ for all
element counts `M : ℕ`. -/
theorem singleIrsNearSCapacity_le_nearR (g : RelayGeometry) (p : ChannelParams)
    (angSI_S : LinkAngles) {M : ℕ} (sI : UpaPartition M)
    (angIR_S angSI angIR angRI angID : LinkAngles) :
    singleIrsNearSCapacity g p angSI_S sI angIR_S ≤
      singleIrsNearRCapacity g p angSI sI angIR angRI angID := by
  rw [singleIrsNearSCapacity_eq, singleIrsNearRCapacity_eq]
  exact halfLog2Rate_direct_le_reflect g p M (altRelayIrs_pos g)

/-- Non-asymptotic strict capacity dominance $C^{\mathrm{(S)}} < C^{\mathrm{(R)}}$: for every
positive IRS element count `0 < M`, deploying the single IRS near relay `R` achieves strictly higher
capacity than deploying it near source `S`. -/
theorem singleIrsNearSCapacity_lt_nearR (g : RelayGeometry) (p : ChannelParams)
    (angSI_S : LinkAngles) {M : ℕ} (hM : 0 < M) (sI : UpaPartition M)
    (angIR_S angSI angIR angRI angID : LinkAngles) :
    singleIrsNearSCapacity g p angSI_S sI angIR_S <
      singleIrsNearRCapacity g p angSI sI angIR angRI angID := by
  rw [singleIrsNearSCapacity_eq, singleIrsNearRCapacity_eq]
  exact halfLog2Rate_direct_lt_reflect g p hM (altRelayIrs_pos g)

/-- Non-asymptotic strict capacity dominance $C^{\mathrm{(D)}} < C^{\mathrm{(R)}}$: for every
positive IRS element count `0 < M`, deploying the single IRS near relay `R` achieves strictly higher
capacity than deploying it near destination `D`. -/
theorem singleIrsNearDCapacity_lt_nearR (g : RelayGeometry) (p : ChannelParams)
    (angRI_D : LinkAngles) {M : ℕ} (hM : 0 < M) (sI : UpaPartition M)
    (angID_D angSI angIR angRI angID : LinkAngles) :
    singleIrsNearDCapacity g p angRI_D sI angID_D <
      singleIrsNearRCapacity g p angSI sI angIR angRI angID := by
  rw [singleIrsNearDCapacity_eq_nearS g p LinkAngles.broadside sI LinkAngles.broadside
    angRI_D angID_D]
  exact singleIrsNearSCapacity_lt_nearR g p LinkAngles.broadside hM sI LinkAngles.broadside
    angSI angIR angRI angID

/-- Eventual strict dominance of normalized capacity $C^{\mathrm{(S)}}(M) / \log_2 M <
C^{\mathrm{(R)}}(M) / \log_2 M$ as $M \to \infty$. -/
theorem eventually_singleIrsNearS_div_log2_lt_nearR (g : RelayGeometry) (p : ChannelParams)
    (sI : ∀ M, UpaPartition M)
    (angSI angIR angRI angID angSI_S angIR_S : ℕ → LinkAngles) :
    ∀ᶠ M : ℕ in Filter.atTop,
      singleIrsNearSCapacity g p (angSI_S M) (sI M) (angIR_S M) / Real.logb 2 M <
        singleIrsNearRCapacity g p (angSI M) (sI M) (angIR M) (angRI M) (angID M) /
          Real.logb 2 M :=
  (proposition2_singleIrsNearS_scaling g p sI angSI_S angIR_S).eventually_lt
    (proposition1_singleIrsNearR_scaling g p sI angSI angIR angRI angID) zero_lt_one

/-- Asymptotic and non-asymptotic comparison across single-IRS deployment strategies: deploying
near relay `R` achieves logarithmic scaling order `1`, strictly exceeding the scaling order `0` of
deployments near source `S` or destination `D`, with $C^{\mathrm{(D)}} = C^{\mathrm{(S)}} <
C^{\mathrm{(R)}}$ for all `0 < M`. -/
theorem corollary1_singleIrs_comparison (g : RelayGeometry) (p : ChannelParams)
    (sI : ∀ M, UpaPartition M)
    (angSI angIR angRI angID angSI_S angIR_S angRI_D angID_D : ℕ → LinkAngles) :
    Filter.Tendsto
      (fun M : ℕ ↦
        singleIrsNearRCapacity g p (angSI M) (sI M) (angIR M) (angRI M) (angID M) /
          Real.logb 2 M)
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun M : ℕ ↦
        singleIrsNearSCapacity g p (angSI_S M) (sI M) (angIR_S M) / Real.logb 2 M)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun M : ℕ ↦
        singleIrsNearDCapacity g p (angRI_D M) (sI M) (angID_D M) / Real.logb 2 M)
      Filter.atTop (nhds 0) ∧
    (∀ M : ℕ,
      singleIrsNearDCapacity g p (angRI_D M) (sI M) (angID_D M) =
        singleIrsNearSCapacity g p (angSI_S M) (sI M) (angIR_S M)) ∧
    (∀ M : ℕ, 0 < M →
      singleIrsNearSCapacity g p (angSI_S M) (sI M) (angIR_S M) <
        singleIrsNearRCapacity g p (angSI M) (sI M) (angIR M) (angRI M) (angID M)) :=
  ⟨proposition1_singleIrsNearR_scaling g p sI angSI angIR angRI angID,
   proposition2_singleIrsNearS_scaling g p sI angSI_S angIR_S,
   singleIrsNearDCapacity_scaling g p sI angRI_D angID_D,
   fun M ↦ singleIrsNearDCapacity_eq_nearS g p (angSI_S M) (sI M) (angIR_S M) (angRI_D M)
     (angID_D M),
   fun M hM ↦ singleIrsNearSCapacity_lt_nearR g p (angSI_S M) hM (sI M) (angIR_S M)
     (angSI M) (angIR M) (angRI M) (angID M)⟩

/-- Benchmark evaluation of `singleIrsNearRCapacity` and `singleIrsNearSCapacity` on
`pythagoreanGeometry` and `section5ChannelParams`. -/
theorem pythagorean_singleIrs_benchmark {M : ℕ} (hM : 0 < M) (sI : UpaPartition M) :
    singleIrsNearRCapacity pythagoreanGeometry section5ChannelParams
        LinkAngles.broadside sI LinkAngles.broadside LinkAngles.broadside LinkAngles.broadside =
      InformationTheory.halfLog2Rate
        (1e12 * (1e-3 ^ (1 / 2 : ℝ) / 60 + (M : ℝ) * 1e-3 / (91 * 109)) ^ 2) ∧
    singleIrsNearSCapacity pythagoreanGeometry section5ChannelParams
        LinkAngles.broadside sI LinkAngles.broadside <
      singleIrsNearRCapacity pythagoreanGeometry section5ChannelParams
        LinkAngles.broadside sI LinkAngles.broadside LinkAngles.broadside
        LinkAngles.broadside := by
  refine ⟨?_, singleIrsNearSCapacity_lt_nearR pythagoreanGeometry section5ChannelParams
    LinkAngles.broadside hM sI LinkAngles.broadside LinkAngles.broadside LinkAngles.broadside
    LinkAngles.broadside LinkAngles.broadside⟩
  have hL : pythagoreanGeometry.halfDist = 60 := rfl
  have hH1 : pythagoreanGeometry.altRelayIrs = 91 := rfl
  have hB0 : section5ChannelParams.refGain = 1e-3 := rfl
  have hA : section5ChannelParams.pathLossExp = 2 := rfl
  rw [singleIrsNearRCapacity_eq, section5ChannelParams_snrRatio, hL, hH1, hB0, hA]
  have h60 : (60 : ℝ) ^ ((2 : ℝ) / 2) = 60 := by norm_num
  have h91 : (91 : ℝ) ^ ((2 : ℝ) / 2) = 91 := by norm_num
  have h109 : ((91 : ℝ) ^ 2 + (60 : ℝ) ^ 2) ^ ((2 : ℝ) / 4) = 109 := by
    have hsq : (91 : ℝ) ^ 2 + (60 : ℝ) ^ 2 = (109 : ℝ) ^ 2 := by norm_num
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h60, h91, h109]

end NearEndNodes

end Papers.arxiv_2105_08495

end
