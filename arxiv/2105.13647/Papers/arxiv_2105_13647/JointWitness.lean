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

public import Papers.arxiv_2105_13647.OfdmBeamformer

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Joint Non-Degenerate Non-Vacuity Witness (Algorithms 1 & 2)

This module constructs a concrete, non-degenerate mmWave MIMO / MIMO-OFDM channel witness
simultaneously satisfying every hypothesis of `tendsto_algorithm1_narrowband` and
`tendsto_algorithm2_ofdm`, verifying non-vacuity with non-trivial RF-chain truncation
`rRF = tRF = 2 < nTR + 1 = 3` and strictly positive active capacity.

## Main declarations

- `witnessP_TR`, `witnessP_IR`, `witnessP_TI`: concrete 2-path Pythagorean-angle channel data.
- `witnessPerm`, `witness_isGainOrdered`, `witness_nonAlias`, `witness_allR`, `witness_allT`,
  `witness_antitone`, `witness_gap`: joint non-aliasing, ordering, and singular-value gap proofs.
- `joint_algorithm1_algorithm2_nonvacuous`: end-to-end joint instantiation of Algorithm 1 and
  Algorithm 2 optimality theorems.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2105_13647

/-! ### Joint Non-Degenerate Non-Vacuity Witness (Algorithms 1 & 2) -/

private lemma exp_two_pi_mul_ne_one {r : ℝ} (hne : r ≠ 0) (hlt : |r| < 1) :
    Complex.exp (Complex.I * ((2 * Real.pi * r : ℝ) : ℂ)) ≠ 1 := by
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have him : 2 * Real.pi * r = (n : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hn
    simpa [mul_comm Complex.I] using h
  have hr_eq : r = (n : ℝ) := by
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    linarith [mul_right_cancel₀ hpi (by linarith : r * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi))]
  subst r
  have hn0 : n ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
  have h1r : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
  linarith

private lemma spatialFreqNonAliased_half {f₁ g₁ f₂ g₂ : ℝ}
    (hf0 : f₂ - f₁ ≠ 0) (hf1 : |(1 / 2 : ℝ) * (f₂ - f₁)| < 1)
    (hg0 : g₂ - g₁ ≠ 0) (hg1 : |(1 / 2 : ℝ) * (g₂ - g₁)| < 1) :
    SpatialFreqNonAliased (1 / 2) f₁ g₁ f₂ g₂ := by
  rw [spatialFreqNonAliased_iff, mul_assoc (2 * Real.pi), mul_assoc (2 * Real.pi)]
  refine ⟨exp_two_pi_mul_ne_one (mul_ne_zero (by norm_num) hf0) hf1,
    exp_two_pi_mul_ne_one (mul_ne_zero (by norm_num) hg0) hg1⟩

/-- Concrete 2-path TX–RX channel data with Pythagorean-triple angles and ordered path gains
`[2, 1]`. -/
def witnessP_TR : ChannelPathData 2 where
  gain := ![(2 : ℂ), 1]
  azR := fun _ ↦ Real.pi / 2
  elR := ![Real.arccos (3 / 5), Real.arccos (4 / 5)]
  azT := fun _ ↦ Real.pi / 2
  elT := ![Real.arccos (3 / 5), Real.arccos (4 / 5)]

/-- Concrete 2-path IRS–RX channel data with Pythagorean-triple angles and ordered path gains
`[3, 1]`. -/
def witnessP_IR : ChannelPathData 2 where
  gain := ![(3 : ℂ), 1]
  azR := fun _ ↦ Real.pi / 2
  elR := ![Real.arccos (5 / 13), Real.arccos (12 / 13)]
  azT := fun _ ↦ Real.pi / 2
  elT := ![Real.arccos (3 / 5), Real.arccos (7 / 25)]

/-- Concrete 2-path TX–IRS channel data with Pythagorean-triple angles and ordered path gains
`[3, 1]`. -/
def witnessP_TI : ChannelPathData 2 where
  gain := ![(3 : ℂ), 1]
  azR := fun _ ↦ Real.pi / 2
  elR := ![Real.arccos (4 / 5), Real.arccos (8 / 17)]
  azT := fun _ ↦ Real.pi / 2
  elT := ![Real.arccos (5 / 13), Real.arccos (12 / 13)]

/-- Sorting permutation `![2, 0, 1]` on `Fin 3`, ordering the active path gain norms
`[‖9‖, ‖2‖, ‖1‖]`. -/
def witnessPerm : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by fin_cases a <;> rfl

theorem witness_isGainOrdered :
    witnessP_TR.IsGainOrdered ∧ witnessP_IR.IsGainOrdered ∧ witnessP_TI.IsGainOrdered := by
  simp only [ChannelPathData.isGainOrdered_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [witnessP_TR] at hab ⊢
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [witnessP_IR] at hab ⊢
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [witnessP_TI] at hab ⊢

private lemma sin_arccos_sq {q s : ℝ} (hs : 0 ≤ s) (hsq : 1 - q ^ 2 = s ^ 2) :
    Real.sin (Real.arccos q) = s := by
  rw [Real.sin_arccos, hsq, Real.sqrt_sq hs]

private lemma cos_arccos_3_5 : Real.cos (Real.arccos (3 / 5 : ℝ)) = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_arccos_3_5 : Real.sin (Real.arccos (3 / 5 : ℝ)) = 4 / 5 :=
  sin_arccos_sq (by norm_num) (by norm_num)

private lemma cos_arccos_4_5 : Real.cos (Real.arccos (4 / 5 : ℝ)) = 4 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_arccos_4_5 : Real.sin (Real.arccos (4 / 5 : ℝ)) = 3 / 5 :=
  sin_arccos_sq (by norm_num) (by norm_num)

private lemma cos_arccos_5_13 : Real.cos (Real.arccos (5 / 13 : ℝ)) = 5 / 13 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_arccos_5_13 : Real.sin (Real.arccos (5 / 13 : ℝ)) = 12 / 13 :=
  sin_arccos_sq (by norm_num) (by norm_num)

private lemma cos_arccos_12_13 : Real.cos (Real.arccos (12 / 13 : ℝ)) = 12 / 13 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_arccos_12_13 : Real.sin (Real.arccos (12 / 13 : ℝ)) = 5 / 13 :=
  sin_arccos_sq (by norm_num) (by norm_num)

theorem witness_nonAlias :
    ∀ (m : Fin 2) (p : Fin 2), (m, p) ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) →
      SpatialFreqNonAliased (1 / 2)
        (diffFreqF witnessP_IR witnessP_TI m p) (diffFreqG witnessP_IR witnessP_TI m p)
        (diffFreqF witnessP_IR witnessP_TI ⟨0, by decide⟩ ⟨0, by decide⟩)
        (diffFreqG witnessP_IR witnessP_TI ⟨0, by decide⟩ ⟨0, by decide⟩) := by
  have hc725 : Real.cos (Real.arccos (7 / 25 : ℝ)) = 7 / 25 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hs725 : Real.sin (Real.arccos (7 / 25 : ℝ)) = 24 / 25 :=
    sin_arccos_sq (by norm_num) (by norm_num)
  have hc817 : Real.cos (Real.arccos (8 / 17 : ℝ)) = 8 / 17 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hs817 : Real.sin (Real.arccos (8 / 17 : ℝ)) = 15 / 17 :=
    sin_arccos_sq (by norm_num) (by norm_num)
  intro m p hne
  fin_cases m <;> fin_cases p
  · exact absurd rfl hne
  all_goals
    rw [diffFreqF_def, diffFreqG_def, diffFreqF_def, diffFreqG_def]
    dsimp [witnessP_IR, witnessP_TI]
    rw [Real.sin_pi_div_two]
    simp only [one_mul]
    rw [cos_arccos_3_5, sin_arccos_3_5, cos_arccos_4_5, sin_arccos_4_5]
    try rw [hc725]
    try rw [hs725]
    try rw [hc817]
    try rw [hs817]
    exact spatialFreqNonAliased_half (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma candidateRxAngles_witness (a : Fin (2 + 2)) :
    candidateRxAngles witnessP_TR witnessP_IR a =
      ![(Real.pi / 2, Real.arccos (3 / 5)), (Real.pi / 2, Real.arccos (4 / 5)),
        (Real.pi / 2, Real.arccos (5 / 13)), (Real.pi / 2, Real.arccos (12 / 13))] a := by
  fin_cases a
  · exact candidateRxAngles_castAdd witnessP_TR witnessP_IR 0
  · exact candidateRxAngles_castAdd witnessP_TR witnessP_IR 1
  · exact candidateRxAngles_natAdd witnessP_TR witnessP_IR 0
  · exact candidateRxAngles_natAdd witnessP_TR witnessP_IR 1

private lemma candidateTxAngles_witness (a : Fin (2 + 2)) :
    candidateTxAngles witnessP_TR witnessP_TI a =
      ![(Real.pi / 2, Real.arccos (3 / 5)), (Real.pi / 2, Real.arccos (4 / 5)),
        (Real.pi / 2, Real.arccos (5 / 13)), (Real.pi / 2, Real.arccos (12 / 13))] a := by
  fin_cases a
  · exact candidateTxAngles_castAdd witnessP_TR witnessP_TI 0
  · exact candidateTxAngles_castAdd witnessP_TR witnessP_TI 1
  · exact candidateTxAngles_natAdd witnessP_TR witnessP_TI 0
  · exact candidateTxAngles_natAdd witnessP_TR witnessP_TI 1

private lemma witness_angleVec_nonAliased {v : Fin (2 + 2) → ℝ × ℝ}
    (hv : v = ![(Real.pi / 2, Real.arccos (3 / 5)), (Real.pi / 2, Real.arccos (4 / 5)),
      (Real.pi / 2, Real.arccos (5 / 13)), (Real.pi / 2, Real.arccos (12 / 13))])
    {a b : Fin (2 + 2)} (hne : a ≠ b) :
    AnglePairNonAliased (1 / 2) (v a).1 (v a).2 (v b).1 (v b).2 := by
  subst hv
  fin_cases a <;> fin_cases b
  all_goals
    first
    | exact absurd rfl hne
    | (simp only [anglePairNonAliased_iff]
       dsimp
       rw [Real.sin_pi_div_two, one_mul, one_mul]
       try rw [cos_arccos_3_5]
       try rw [sin_arccos_3_5]
       try rw [cos_arccos_4_5]
       try rw [sin_arccos_4_5]
       try rw [cos_arccos_5_13]
       try rw [sin_arccos_5_13]
       try rw [cos_arccos_12_13]
       try rw [sin_arccos_12_13]
       exact spatialFreqNonAliased_half (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem witness_allR :
    ∀ a b : Fin (2 + 2), a ≠ b →
      AnglePairNonAliased (1 / 2)
        (candidateRxAngles witnessP_TR witnessP_IR a).1
        (candidateRxAngles witnessP_TR witnessP_IR a).2
        (candidateRxAngles witnessP_TR witnessP_IR b).1
        (candidateRxAngles witnessP_TR witnessP_IR b).2 := by
  intro a b hne
  simpa only [candidateRxAngles_witness] using
    witness_angleVec_nonAliased (v := fun x ↦ candidateRxAngles witnessP_TR witnessP_IR x)
      (funext candidateRxAngles_witness) hne

theorem witness_allT :
    ∀ a b : Fin (2 + 2), a ≠ b →
      AnglePairNonAliased (1 / 2)
        (candidateTxAngles witnessP_TR witnessP_TI a).1
        (candidateTxAngles witnessP_TR witnessP_TI a).2
        (candidateTxAngles witnessP_TR witnessP_TI b).1
        (candidateTxAngles witnessP_TR witnessP_TI b).2 := by
  intro a b hne
  simpa only [candidateTxAngles_witness] using
    witness_angleVec_nonAliased (v := fun x ↦ candidateTxAngles witnessP_TR witnessP_TI x)
      (funext candidateTxAngles_witness) hne

private lemma witness_activeGainNorm (a : Fin 3) :
    ‖activePathGains witnessP_TR (witnessP_TI.gain ⟨0, by decide⟩)
        (witnessP_IR.gain ⟨0, by decide⟩) (witnessPerm a)‖ =
      ![(9 : ℝ), 2, 1] a := by
  fin_cases a
  · dsimp
    rw [show witnessPerm 0 = Fin.last 2 from rfl, activePathGains_last]
    simp [witnessP_IR, witnessP_TI]
    norm_num
  · dsimp
    rw [show witnessPerm 1 = Fin.castSucc 0 from rfl, activePathGains_castSucc]
    simp [witnessP_TR]
  · dsimp
    rw [show witnessPerm 2 = Fin.castSucc 1 from rfl, activePathGains_castSucc]
    simp [witnessP_TR]

theorem witness_antitone :
    Antitone (fun a : Fin 3 ↦
      ‖activePathGains witnessP_TR (witnessP_TI.gain ⟨0, by decide⟩)
        (witnessP_IR.gain ⟨0, by decide⟩) (witnessPerm a)‖) := by
  intro a b hab
  simp only [witness_activeGainNorm]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢
  norm_num

theorem witness_gap :
    ∀ hk : 2 < 2 + 1,
      ‖activePathGains witnessP_TR (witnessP_TI.gain ⟨0, by decide⟩)
        (witnessP_IR.gain ⟨0, by decide⟩) (witnessPerm ⟨2, hk⟩)‖ = 0 ∨
      (∃ _ : 0 < 2,
        ‖activePathGains witnessP_TR (witnessP_TI.gain ⟨0, by decide⟩)
          (witnessP_IR.gain ⟨0, by decide⟩) (witnessPerm ⟨2, hk⟩)‖ <
        ‖activePathGains witnessP_TR (witnessP_TI.gain ⟨0, by decide⟩)
          (witnessP_IR.gain ⟨0, by decide⟩) (witnessPerm ⟨2 - 1, by omega⟩)‖) := by
  intro hk
  right
  refine ⟨by decide, ?_⟩
  have h2 : (⟨2, hk⟩ : Fin 3) = 2 := rfl
  have h1 : (⟨2 - 1, by omega⟩ : Fin 3) = 1 := rfl
  rw [h2, h1, witness_activeGainNorm, witness_activeGainNorm]
  norm_num

/-- Joint non-degenerate non-vacuity witness for both `tendsto_algorithm1_narrowband` and
`tendsto_algorithm2_ofdm`: with `nTR = nIR = nTI = K = rRF = tRF = Ns = 2`, non-trivial RF
truncation `rRF = tRF = 2 < 3`, spacing `ρ = 1 / 2`, noise `σSq = 1`, narrowband power `4`, OFDM
powers `![4, 2]`, growing UPA dimensions `k + 2` along `Filter.atTop`, ordered path gains, and
Pythagorean-triple spatial frequencies, every hypothesis holds jointly and both end-to-end
asymptotic optimality theorems yield non-degenerate positive capacities and active power
normalization `γ⋆ → 1`. -/
theorem joint_algorithm1_algorithm2_nonvacuous :
    let l : Filter ℕ := Filter.atTop
    let sz : ℕ → ℕ := fun k ↦ k + 2
    let Ptx_ofdm : Fin 2 → ℝ := ![4, 2]
    let m₀ : Fin 2 := ⟨0, by decide⟩
    let j₀ : Fin 2 := ⟨0, by decide⟩
    let g := activePathGains witnessP_TR (witnessP_TI.gain j₀) (witnessP_IR.gain m₀)
    let D_ideal := idealActiveChannel 2 g
    let Φ_star := fun k ↦ proposedIrsMatrix (sz k) (sz k) (1 / 2)
      (witnessP_TI.azR j₀) (witnessP_TI.elR j₀) (witnessP_IR.azT m₀) (witnessP_IR.elT m₀)
    let H_tot_nb := fun k ↦ proposedTotalChannel (by decide : 0 < 2) (by decide : 0 < 2)
      (sz k) (sz k) (sz k) (sz k) (sz k) (sz k) (1 / 2) witnessP_TR witnessP_IR witnessP_TI
    let W_RF_nb := fun k ↦ alg1AnalogCombiner (by decide : 2 ≤ 2 + 2)
      (sz k) (sz k) (1 / 2) witnessP_TR witnessP_IR (H_tot_nb k)
    let F_RF_nb := fun k ↦ alg1AnalogPrecoder (by decide : 2 ≤ 2 + 2)
      (sz k) (sz k) (1 / 2) witnessP_TR witnessP_TI (H_tot_nb k)
    let H_eff_nb := fun k ↦ effectiveChannel (W_RF_nb k) (H_tot_nb k) (F_RF_nb k)
    let W_BB_nb := fun k ↦ alg1BasebandCombiner (by decide : 2 ≤ 2) (H_eff_nb k)
    let F_hat_BB_nb := fun k ↦ alg1UnscaledBasebandPrecoder 1 4 (by decide : 2 ≤ 2) (H_eff_nb k)
    let γ_nb := fun k ↦ basebandScaleFactor 4 (F_RF_nb k) (F_hat_BB_nb k)
    let F_BB_nb := fun k ↦ alg1BasebandPrecoder 1 4 (by decide : 2 ≤ 2) (F_RF_nb k) (H_eff_nb k)
    let H_tot_ofdm := fun m k ↦ proposedOfdmTotalChannel (by decide : 0 < 2)
      (by decide : 0 < 2) 2 k (sz m) (sz m) (sz m) (sz m) (sz m) (sz m) (1 / 2)
      witnessP_TR witnessP_IR witnessP_TI
    let W_RF_ofdm := fun m ↦ alg2AnalogCombiner (by decide : 2 ≤ 2 + 2)
      (sz m) (sz m) (sz m) (sz m) (1 / 2) witnessP_TR witnessP_IR (H_tot_ofdm m)
    let F_RF_ofdm := fun m ↦ alg2AnalogPrecoder (by decide : 2 ≤ 2 + 2)
      (sz m) (sz m) (sz m) (sz m) (1 / 2) witnessP_TR witnessP_TI (H_tot_ofdm m)
    let H_eff_ofdm := fun m k ↦ effectiveChannel (W_RF_ofdm m) (H_tot_ofdm m k) (F_RF_ofdm m)
    let W_BB_ofdm := fun m k ↦ alg2BasebandCombiner (by decide : 2 ≤ 2) (H_eff_ofdm m k)
    let F_hat_BB_ofdm := fun m k ↦
      alg1UnscaledBasebandPrecoder 1 (Ptx_ofdm k) (by decide : 2 ≤ 2) (H_eff_ofdm m k)
    let γ_ofdm := fun m k ↦ basebandScaleFactor (Ptx_ofdm k) (F_RF_ofdm m) (F_hat_BB_ofdm m k)
    let F_BB_ofdm := fun m k ↦
      alg2BasebandPrecoder 1 (Ptx_ofdm k) (by decide : 2 ≤ 2) (F_RF_ofdm m) (H_eff_ofdm m k)
    0 < maxSpectralEfficiency 1 4 2 D_ideal ∧
    ((∀ᶠ k in l, IsUnitModulusDiag (Φ_star k)) ∧
     (∀ k, HasConstantModulus (1 / Real.sqrt ((sz k * sz k : ℕ) : ℝ)) (W_RF_nb k)) ∧
     (∀ k, HasConstantModulus (1 / Real.sqrt ((sz k * sz k : ℕ) : ℝ)) (F_RF_nb k)) ∧
     (∀ᶠ k in l, ((W_RF_nb k * W_BB_nb k)ᴴ * (W_RF_nb k * W_BB_nb k)).PosDef) ∧
     (∀ᶠ k in l, frobeniusNormSq (F_RF_nb k * F_BB_nb k) = 4) ∧
     Filter.Tendsto γ_nb l (nhds 1) ∧
     Filter.Tendsto (fun k ↦ hybridSpectralEfficiency 1 (H_tot_nb k)
       (W_RF_nb k) (W_BB_nb k) (F_RF_nb k) (F_BB_nb k)) l
       (nhds (maxSpectralEfficiency 1 4 2 D_ideal)) ∧
     Filter.Tendsto (fun k ↦ |hybridSpectralEfficiency 1 (H_tot_nb k)
       (W_RF_nb k) (W_BB_nb k) (F_RF_nb k) (F_BB_nb k) -
       maxSpectralEfficiency 1 4 2 (H_tot_nb k)|) l (nhds 0)) ∧
    ((∀ m, HasConstantModulus (1 / Real.sqrt ((sz m * sz m : ℕ) : ℝ)) (W_RF_ofdm m)) ∧
     (∀ m, HasConstantModulus (1 / Real.sqrt ((sz m * sz m : ℕ) : ℝ)) (F_RF_ofdm m)) ∧
     (∀ᶠ m in l, ∀ k : Fin 2,
       ((W_RF_ofdm m * W_BB_ofdm m k)ᴴ * (W_RF_ofdm m * W_BB_ofdm m k)).PosDef) ∧
     (∀ᶠ m in l, ∀ k : Fin 2, frobeniusNormSq (F_RF_ofdm m * F_BB_ofdm m k) = Ptx_ofdm k) ∧
     (∀ k : Fin 2, Filter.Tendsto (fun m ↦ γ_ofdm m k) l (nhds 1)) ∧
     Filter.Tendsto (fun m ↦ ∑ k : Fin 2, hybridSpectralEfficiency 1 (H_tot_ofdm m k)
       (W_RF_ofdm m) (W_BB_ofdm m k) (F_RF_ofdm m) (F_BB_ofdm m k)) l
       (nhds (∑ k : Fin 2, maxSpectralEfficiency 1 (Ptx_ofdm k) 2 D_ideal)) ∧
     Filter.Tendsto (fun m ↦ |∑ k : Fin 2, hybridSpectralEfficiency 1 (H_tot_ofdm m k)
       (W_RF_ofdm m) (W_BB_ofdm m k) (F_RF_ofdm m) (F_BB_ofdm m k) -
       ∑ k : Fin 2, maxSpectralEfficiency 1 (Ptx_ofdm k) 2 (H_tot_ofdm m k)|) l
       (nhds 0)) := by
  intro l sz Ptx_ofdm m₀ j₀ g D_ideal Φ_star H_tot_nb W_RF_nb F_RF_nb H_eff_nb
    W_BB_nb F_hat_BB_nb γ_nb F_BB_nb H_tot_ofdm W_RF_ofdm F_RF_ofdm H_eff_ofdm
    W_BB_ofdm F_hat_BB_ofdm γ_ofdm F_BB_ofdm
  have hpos : ∀ᶠ k in l, 0 < sz k ∧ 0 < sz k :=
    Filter.Eventually.of_forall fun k ↦ by dsimp only [sz]; exact ⟨by omega, by omega⟩
  have htop : Filter.Tendsto (fun k ↦ sz k * sz k) l Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by
      dsimp only [sz]
      have h1 : 1 ≤ a + 2 := by omega
      nlinarith⟩
  have hns : ∀ᶠ k in l, 2 ≤ sz k * sz k :=
    Filter.Eventually.of_forall fun k ↦ by
      dsimp only [sz]
      have hk : 2 ≤ k + 2 := by omega
      nlinarith
  have hP_ofdm : ∀ k : Fin 2, 0 ≤ Ptx_ofdm k := fun k ↦ by
    fin_cases k <;> norm_num [Ptx_ofdm]
  have hag : ∃ a : Fin 3, g a ≠ 0 := ⟨⟨0, by decide⟩, by
    simp [g, m₀, j₀, witnessP_TR, witnessP_IR, witnessP_TI, activePathGains_def]⟩
  have hD_pos : 0 < maxSpectralEfficiency 1 4 2 D_ideal :=
    idealActiveChannel_maxSpectralEfficiency_pos (by norm_num) (by norm_num) (by decide) hag
  have halg1 := tendsto_algorithm1_narrowband (l := l) (rH := sz) (rV := sz) (mH := sz) (mV := sz)
    (tH := sz) (tV := sz) (ρ := (1 / 2 : ℝ)) (P_TR := witnessP_TR) (P_IR := witnessP_IR)
    (P_TI := witnessP_TI) hpos hpos hpos htop htop htop (by decide) (by decide)
    (σSq := 1) (Ptx := 4) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) hns hns witness_nonAlias witness_allR witness_allT witnessPerm witness_antitone
    witness_gap witness_gap
  have halg2 := tendsto_algorithm2_ofdm (l := l) (K := 2) (rH := sz) (rV := sz) (mH := sz)
    (mV := sz) (tH := sz) (tV := sz) (ρ := (1 / 2 : ℝ)) (P_TR := witnessP_TR)
    (P_IR := witnessP_IR) (P_TI := witnessP_TI) (by decide) hpos hpos hpos htop htop htop
    (by decide) (by decide) (σSq := 1) Ptx_ofdm (by norm_num) hP_ofdm (by decide) (by decide)
    (by decide) (by decide) hns hns witness_nonAlias witness_allR witness_allT witnessPerm
    witness_antitone witness_gap witness_gap
  have hpow_nb_cond : (4 : ℝ) = 0 ∨ ((0 : ℝ) < 4 ∧ 0 < 2 ∧ ∃ a, g a ≠ 0) :=
    Or.inr ⟨by norm_num, by decide, hag⟩
  have hpow_ofdm_cond : ∀ k : Fin 2, Ptx_ofdm k = 0 ∨ (0 < Ptx_ofdm k ∧ 0 < 2 ∧ ∃ a, g a ≠ 0) :=
    fun k ↦ Or.inr ⟨by fin_cases k <;> norm_num [Ptx_ofdm], by decide, hag⟩
  refine ⟨hD_pos,
    ⟨halg1.1, halg1.2.1, halg1.2.2.1, halg1.2.2.2.1, halg1.2.2.2.2.2.1 hpow_nb_cond,
      halg1.2.2.2.2.2.2.1 ⟨by norm_num, by decide, hag⟩,
      halg1.2.2.2.2.2.2.2.1, halg1.2.2.2.2.2.2.2.2⟩,
    ⟨halg2.2.1, halg2.2.2.1, halg2.2.2.2.1, halg2.2.2.2.2.2.1 hpow_ofdm_cond,
      fun k ↦ halg2.2.2.2.2.2.2.1 k ⟨by fin_cases k <;> norm_num [Ptx_ofdm], by decide, hag⟩,
      halg2.2.2.2.2.2.2.2.1, halg2.2.2.2.2.2.2.2.2⟩⟩

end Papers.arxiv_2105_13647

end
