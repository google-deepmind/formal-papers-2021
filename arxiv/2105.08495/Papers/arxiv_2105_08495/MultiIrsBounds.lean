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

public import Papers.arxiv_2105_08495.MultiIrsBeamforming

/-!
# Multi-IRS Capacity Bounds, Favorable Channels, and Lemma 2 Counterexample

This module formalizes Sections IV.A–IV.B (`Lemma 1`, `Definition 1`, and `Lemma 2`, eqs.
`(19)`–`(24)`) of Zhenyu Kang, Changsheng You, and Rui Zhang, *IRS-Aided Wireless Relaying:
Optimal Deployment and Capacity Scaling*, `arXiv:2105.08495v2`
(`you_WCL.tex`), together with constructive joint satisfiability
of the favorable channel conditions and a counterexample to the swapped-altitude upper bound in
eq. `(24)`.

## Main declarations

* `Papers.arxiv_2105_08495.multiIrsCapacityLow`,
  `Papers.arxiv_2105_08495.lemma1_multiIrs_capacity_ge_low`: closed-form capacity lower bound
  $C^{\mathrm{(M)}}_{\mathrm{low}}$ and proof that $C^{\mathrm{(M)}} \ge
  C^{\mathrm{(M)}}_{\mathrm{low}}$ whenever `M₁ = M₃` (Lemma 1, eqs. `(19)`–`(20)`).
* `Papers.arxiv_2105_08495.multiIrsUppChannelGain`,
  `Papers.arxiv_2105_08495.multiIrsCapacityUpp`, `Papers.arxiv_2105_08495.IsFavorableChannel`,
  `Papers.arxiv_2105_08495.IsFavorableChannelRD`,
  `Papers.arxiv_2105_08495.lemma2_multiIrs_capacity_le_upp`,
  `Papers.arxiv_2105_08495.lemma2_multiIrs_capacity_eq_upp_of_favorable`,
  `Papers.arxiv_2105_08495.lemma2_multiIrs_capacity_eq_upp_of_favorable_mirror`: favorable
  channel conditions (Definition 1, eqs. `(21)`–`(22)`), universal capacity upper bound
  $C^{\mathrm{(M)}} \le C^{\mathrm{(M)}}_{\mathrm{upp}}$, and exact attainment under favorable
  channels (Lemma 2, eqs. `(23)`–`(24)`).
* `Papers.arxiv_2105_08495.pythagorean_isFavorableChannel`,
  `Papers.arxiv_2105_08495.pythagorean_isFavorableChannelRD`,
  `Papers.arxiv_2105_08495.pythagorean_lemma2_attainment`: joint satisfiability of
  `IsFavorableChannel` and `IsFavorableChannelRD` for all positive `(M₁, M₂, M₃)` on
  `(pythagoreanGeometry, section5ChannelParams)` under broadside angles.
* `Papers.arxiv_2105_08495.paperMultiIrsUppChannelGain`,
  `Papers.arxiv_2105_08495.paperMultiIrsCapacityUpp`,
  `Papers.arxiv_2105_08495.paperMultiIrsCapacityUpp_lt_of_lt`,
  `Papers.arxiv_2105_08495.erratum2_lemma2_counterexample`: literal source upper bound
  with swapped $(H_1, H_2)$ in eq. `(24)` and constructive counterexample when $M_2 < M_1$.

## Source correspondence

Formalizes Lemma 1 (eqs. `(19)`–`(20)`), Definition 1 (eqs. `(21)`–`(22)`), and Lemma 2
(eqs. `(23)`–`(24)`) of `arXiv:2105.08495v2`.

## Formalization notes

1. **Swapped $(H_1, H_2)$ altitudes in Lemma 2 (eqs. `(23)`–`(24)`)**: the
   unnumbered display of Lemma 2 and step `(f)` of eq. `(24)` write the single-reflection
   upper-bound sum as $\sum_{k=1}^2 \frac{M_k \beta_0}{H_k^{\alpha/2} (L^2 + H_k^2)^{\alpha/4}}$,
   associating end-IRS element count $M_1$ with relay-IRS altitude $H_1$ and relay-IRS element
   count $M_2$ with end-IRS altitude $H_2$, whereas the true single-reflection norms are
   $\|\boldsymbol{g}_{\mathrm{I_1, R}}^H\| \|\boldsymbol{g}_{\mathrm{S, I_1}}\| =
   \frac{M_1 \beta_0}{H_2^{\alpha/2} (L^2 + H_2^2)^{\alpha/4}}$ and
   $\|\boldsymbol{g}_{\mathrm{I_2, R}}^H\| \|\boldsymbol{g}_{\mathrm{S, I_2}}\| =
   \frac{M_2 \beta_0}{H_1^{\alpha/2} (L^2 + H_1^2)^{\alpha/4}}$. Because $0 < H_2 < H_1$,
   whenever $M_2 < M_1$ (e.g. $\rho \in (1/3, 1/2)$) and favorable channel conditions hold,
   `multiIrsCapacity` exceeds the literal source bound (`erratum2_lemma2_counterexample`).
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### 1. Multi-IRS Capacity Bounds and Favorable Channel Conditions -/

section CapacityBounds

private lemma rpow_half_mul_rpow_half_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma upaResponse_broadside_bounds (d wavelength : ℝ) (mh mv : ℕ)
    (i : Fin mh × Fin mv) :
    InformationTheory.upaResponse d wavelength (Real.pi / 2) (Real.pi / 2) mh mv i = 1 := by
  simp [InformationTheory.upaResponse_apply, InformationTheory.steeringVector_apply]

private lemma star_mul_exp_I_arg (w : ℂ) :
    star w * Complex.exp (Complex.I * (Complex.arg w : ℂ)) = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · simp [hw]
  · conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_comm (Complex.exp _) (‖w‖ : ℂ),
      mul_assoc, ← Complex.exp_add,
      show ((Complex.arg w : ℂ) * -Complex.I + Complex.I * (Complex.arg w : ℂ)) = 0 from by ring,
      Complex.exp_zero, mul_one]

private lemma eq_ofReal_norm_of_arg_eq_zero {z : ℂ} (hz : Complex.arg z = 0) :
    z = (‖z‖ : ℂ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]; simp

/-- Capacity lower bound $C^{\mathrm{(M)}}_{\mathrm{low}}$ (Lemma 1, eq. `(19)`). -/
noncomputable def multiIrsCapacityLow (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : ℝ :=
  InformationTheory.halfLog2Rate (snrRatio p * (multiIrsLowChannelGain g p M₁ M₂) ^ 2)

theorem multiIrsCapacityLow_def (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) :
    multiIrsCapacityLow g p M₁ M₂ =
      InformationTheory.halfLog2Rate (snrRatio p * (multiIrsLowChannelGain g p M₁ M₂) ^ 2) := rfl

@[simp] theorem multiIrsCapacityLow_nonneg (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : 0 ≤ multiIrsCapacityLow g p M₁ M₂ :=
  InformationTheory.halfLog2Rate_nonneg (mul_nonneg (snrRatio_pos p).le (sq_nonneg _))

/-- Closed-form upper bound on the effective SISO channel modulus
$|h^{\mathrm{(M)}}_{\mathrm{S,R}}|$ under multi-IRS deployment. -/
noncomputable def multiIrsUppChannelGain (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : ℝ :=
  p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
    (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
      ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
        (p.pathLossExp / 2 : ℝ)) +
    (M₁ : ℝ) * p.refGain /
      (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)) +
    (M₂ : ℝ) * p.refGain /
      (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ))

theorem multiIrsUppChannelGain_def (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) :
    multiIrsUppChannelGain g p M₁ M₂ =
      p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
        (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
          ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
            (p.pathLossExp / 2 : ℝ)) +
        (M₁ : ℝ) * p.refGain /
          (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
            (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)) +
        (M₂ : ℝ) * p.refGain /
          (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
            (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)) := rfl

theorem multiIrsUppChannelGain_pos (g : RelayGeometry) (p : ChannelParams) (M₁ M₂ : ℕ) :
    0 < multiIrsUppChannelGain g p M₁ M₂ := by
  have := p.refGain_pos; have := g.halfDist_pos; have := altRelayIrs_pos g
  have := g.altEndIrs_pos; have := dist_sourceIrsPos_relayIrsPos_pos g
  have hd : 0 < p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) := by positivity
  have hsq1 : 0 ≤ g.halfDist ^ 2 + g.altEndIrs ^ 2 := by positivity
  have hsq2 : 0 ≤ g.halfDist ^ 2 + g.altRelayIrs ^ 2 := by positivity
  have h1 : 0 ≤ (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
      ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
        (p.pathLossExp / 2 : ℝ)) :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.rpow_nonneg p.refGain_pos.le _)) (by positivity)
  have h2 : 0 ≤ (M₁ : ℝ) * p.refGain / (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
      (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.refGain_pos.le)
      (mul_nonneg (Real.rpow_nonneg g.altEndIrs_pos.le _) (Real.rpow_nonneg hsq1 _))
  have h3 : 0 ≤ (M₂ : ℝ) * p.refGain / (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
      (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.refGain_pos.le)
      (mul_nonneg (Real.rpow_nonneg (altRelayIrs_pos g).le _) (Real.rpow_nonneg hsq2 _))
  rw [multiIrsUppChannelGain]; linarith

@[simp] theorem multiIrsUppChannelGain_nonneg (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : 0 ≤ multiIrsUppChannelGain g p M₁ M₂ :=
  (multiIrsUppChannelGain_pos g p M₁ M₂).le

/-- Capacity upper bound $C^{\mathrm{(M)}}_{\mathrm{upp}}$ (Lemma 2, eq. `(23)`). -/
noncomputable def multiIrsCapacityUpp (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : ℝ :=
  InformationTheory.halfLog2Rate (snrRatio p * (multiIrsUppChannelGain g p M₁ M₂) ^ 2)

@[simp] theorem multiIrsCapacityUpp_nonneg (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : 0 ≤ multiIrsCapacityUpp g p M₁ M₂ :=
  InformationTheory.halfLog2Rate_nonneg (mul_nonneg (snrRatio_pos p).le (sq_nonneg _))

/-- Literal source upper-bound channel gain from Lemma 2 (`\label{lem2}`, eq. `(24)`) of
`arXiv:2105.08495v2`, which swaps `H₁` and `H₂` in the two single-reflection terms. -/
noncomputable def paperMultiIrsUppChannelGain (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : ℝ :=
  p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
    (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
      ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
        (p.pathLossExp / 2 : ℝ)) +
    (M₁ : ℝ) * p.refGain /
      (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)) +
    (M₂ : ℝ) * p.refGain /
      (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ))

@[simp] theorem paperMultiIrsUppChannelGain_nonneg (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : 0 ≤ paperMultiIrsUppChannelGain g p M₁ M₂ := by
  have := p.refGain_pos; have := g.halfDist_pos; have := altRelayIrs_pos g
  have := g.altEndIrs_pos; have := dist_sourceIrsPos_relayIrsPos_pos g
  rw [paperMultiIrsUppChannelGain]
  positivity

/-- Literal source capacity upper bound from Lemma 2 (`\label{lem2}`, eqs. `(23)`–`(24)`) of
`arXiv:2105.08495v2`. -/
noncomputable def paperMultiIrsCapacityUpp (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : ℝ :=
  InformationTheory.halfLog2Rate (snrRatio p * (paperMultiIrsUppChannelGain g p M₁ M₂) ^ 2)

/-- Because $0 < H_2 < H_1$, the literal source upper bound `paperMultiIrsUppChannelGain` strictly
underestimates `multiIrsUppChannelGain` whenever `M₂ < M₁`. -/
theorem paperMultiIrsUppChannelGain_lt_of_lt (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (hM : M₂ < M₁) :
    paperMultiIrsUppChannelGain g p M₁ M₂ < multiIrsUppChannelGain g p M₁ M₂ := by
  set w₂ := p.refGain / (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
    (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ))
  set w₁ := p.refGain / (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
    (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ))
  have hd₂ : 0 < g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
      (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos g.altEndIrs_pos _)
      (Real.rpow_pos_of_pos (by positivity [g.halfDist_pos]) _)
  have hw : w₁ < w₂ := div_lt_div_of_pos_left p.refGain_pos hd₂ (mul_lt_mul''
    (Real.rpow_lt_rpow g.altEndIrs_pos.le g.altEndIrs_lt_altRelayIrs (half_pos p.pathLossExp_pos))
    (Real.rpow_lt_rpow (by positivity [g.halfDist_pos])
      (by nlinarith [g.altEndIrs_pos, g.altEndIrs_lt_altRelayIrs])
      (by positivity [p.pathLossExp_pos]))
    (Real.rpow_nonneg g.altEndIrs_pos.le _) (Real.rpow_nonneg (by positivity [g.halfDist_pos]) _))
  have hdiff : 0 < ((M₁ : ℝ) - (M₂ : ℝ)) * (w₂ - w₁) :=
    mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hM)) (sub_pos.mpr hw)
  rw [paperMultiIrsUppChannelGain, multiIrsUppChannelGain]; simp only [mul_div_assoc]; linarith

/-- Because $0 < H_2 < H_1$, the literal source capacity upper bound `paperMultiIrsCapacityUpp`
strictly underestimates `multiIrsCapacityUpp` whenever `M₂ < M₁`. -/
theorem paperMultiIrsCapacityUpp_lt_of_lt (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (hM : M₂ < M₁) :
    paperMultiIrsCapacityUpp g p M₁ M₂ < multiIrsCapacityUpp g p M₁ M₂ := by
  have h0 : 0 ≤ paperMultiIrsUppChannelGain g p M₁ M₂ :=
    paperMultiIrsUppChannelGain_nonneg g p M₁ M₂
  have hlt := paperMultiIrsUppChannelGain_lt_of_lt g p hM
  have hsq : paperMultiIrsUppChannelGain g p M₁ M₂ ^ 2 < multiIrsUppChannelGain g p M₁ M₂ ^ 2 :=
    sq_lt_sq' (by linarith) hlt
  have hsnr := mul_lt_mul_of_pos_left hsq (snrRatio_pos p)
  rw [paperMultiIrsCapacityUpp, multiIrsCapacityUpp]
  exact InformationTheory.halfLog2Rate_strictMono
    (lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatio_pos p).le (sq_nonneg _)))
    hsnr

private lemma singleReflect_alt_gain (g : RelayGeometry) (p : ChannelParams) (h : ℝ) :
    (p.refGain ^ (1 / 2 : ℝ) / (g.halfDist ^ 2 + h ^ 2) ^ (p.pathLossExp / 4 : ℝ)) *
      (p.refGain ^ (1 / 2 : ℝ) / h ^ (p.pathLossExp / 2 : ℝ)) =
      p.refGain / (h ^ (p.pathLossExp / 2 : ℝ) *
        (g.halfDist ^ 2 + h ^ 2) ^ (p.pathLossExp / 4 : ℝ)) := by
  rw [div_mul_div_comm, rpow_half_mul_rpow_half_bounds p.refGain_pos.le, mul_comm _ (h ^ _)]

private lemma uppChannelGain_eq_of_alt (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) (hA hB : ℝ) (hhA : 0 ≤ hA) (hhB : 0 ≤ hB)
    (hAB : hB * hA = g.altRelayIrs * g.altEndIrs) :
    (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ)) +
      ((M₂ : ℝ) * ((p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ)) *
        (p.refGain ^ (1 / 2 : ℝ) /
          dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))) *
      ((M₁ : ℝ) * ((p.refGain ^ (1 / 2 : ℝ) /
          dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ)))) +
      (M₁ : ℝ) * ((p.refGain ^ (1 / 2 : ℝ) /
          (g.halfDist ^ 2 + hA ^ 2) ^ (p.pathLossExp / 4 : ℝ)) *
        (p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ))) +
      (M₂ : ℝ) * ((p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ)) *
        (p.refGain ^ (1 / 2 : ℝ) /
          (g.halfDist ^ 2 + hB ^ 2) ^ (p.pathLossExp / 4 : ℝ))) =
    p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
      (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ)) +
      (M₁ : ℝ) * p.refGain /
        (hA ^ (p.pathLossExp / 2 : ℝ) * (g.halfDist ^ 2 + hA ^ 2) ^ (p.pathLossExp / 4 : ℝ)) +
      (M₂ : ℝ) * p.refGain /
        (hB ^ (p.pathLossExp / 2 : ℝ) * (g.halfDist ^ 2 + hB ^ 2) ^ (p.pathLossExp / 4 : ℝ)) := by
  have hdr := doubleReflect_constModulus_prod_alt g p M₁ M₂ hA hB hhA hhB hAB
  rw [singleReflect_alt_gain g p hA,
    mul_comm (p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ))
      (p.refGain ^ (1 / 2 : ℝ) / (g.halfDist ^ 2 + hB ^ 2) ^ (p.pathLossExp / 4 : ℝ)),
    singleReflect_alt_gain g p hB,
    show ((M₂ : ℝ) * ((p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ)) *
      (p.refGain ^ (1 / 2 : ℝ) /
        dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))) *
    ((M₁ : ℝ) * ((p.refGain ^ (1 / 2 : ℝ) /
        dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
      (p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ)))) =
    (M₂ : ℝ) * (M₁ : ℝ) * (p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ)) *
      (p.refGain ^ (1 / 2 : ℝ) /
        dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
      (p.refGain ^ (1 / 2 : ℝ) /
        dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
      (p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ)) from by ring, hdr]
  ring

private lemma norm_totalChannel_le_upp {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    {Φ₁ : Matrix m₁ m₁ ℂ} {Φ₂ : Matrix m₂ m₂ ℂ}
    (hΦ₁ : InformationTheory.IsUnimodularDiag Φ₁)
    (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂)
    (g : RelayGeometry) (p : ChannelParams) (M₁ M₂ : ℕ) (hA hB : ℝ)
    (hhA : 0 ≤ hA) (hhB : 0 ≤ hB) (hc₁ : Fintype.card m₁ = M₁) (hc₂ : Fintype.card m₂ = M₂)
    (hg₀ : ‖g₀‖ = p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ))
    (hgT₁ : ∀ i, ‖gT₁ i‖ = p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ))
    (hgR₁ : ∀ i, ‖gR₁ i‖ = p.refGain ^ (1 / 2 : ℝ) /
      (g.halfDist ^ 2 + hA ^ 2) ^ (p.pathLossExp / 4 : ℝ))
    (ht₂ : ∀ i, ‖t₂ i‖ = (p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))
    (ht₁ : ∀ j, ‖t₁ j‖ = (p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))
    (hgT₂ : ∀ j, ‖gT₂ j‖ = p.refGain ^ (1 / 2 : ℝ) /
      (g.halfDist ^ 2 + hB ^ 2) ^ (p.pathLossExp / 4 : ℝ))
    (hgR₂ : ∀ j, ‖gR₂ j‖ = p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ))
    (hAB : hB * hA = g.altRelayIrs * g.altEndIrs) :
    ‖g₀ + InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂ +
        InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁ +
        InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂‖ ≤
      p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
        (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
          ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
            (p.pathLossExp / 2 : ℝ)) +
        (M₁ : ℝ) * p.refGain /
          (hA ^ (p.pathLossExp / 2 : ℝ) * (g.halfDist ^ 2 + hA ^ 2) ^ (p.pathLossExp / 4 : ℝ)) +
        (M₂ : ℝ) * p.refGain /
          (hB ^ (p.pathLossExp / 2 : ℝ) * (g.halfDist ^ 2 + hB ^ 2) ^ (p.pathLossExp / 4 : ℝ)) := by
  have hle := InformationTheory.norm_multiReflectSuperposition_le
    g₀ gR₂ t₁ gT₂ (Matrix.vecMulVec t₁ (star t₂)) t₂ gT₁ gR₁ rfl hΦ₁ hΦ₂
  simp only [hg₀, hgR₂, ht₁, ht₂, hgT₁, hgR₁, hgT₂, Finset.sum_const, Finset.card_univ, hc₁, hc₂,
    nsmul_eq_mul] at hle
  rwa [uppChannelGain_eq_of_alt g p M₁ M₂ hA hB hhA hhB hAB] at hle

/-- Universal channel modulus upper bound $|h^{\mathrm{(M)}}_{\mathrm{S,R}}| \le
\mathrm{multiIrsUppChannelGain}$ for all unimodular diagonal reflection matrices `(Φ₁, Φ₂)`
(step `(e)`–`(f)` of eq. `(24)`). -/
theorem norm_multiIrsChannelSR_le_upp (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    {Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ}
    {Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ}
    (hΦ₁ : InformationTheory.IsUnimodularDiag Φ₁)
    (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂) :
    ‖multiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂‖ ≤ multiIrsUppChannelGain g p M₁ M₂ := by
  rw [multiIrsChannelSR_def, losLinkMatrix_interIrs_eq_vecMulVec, multiIrsUppChannelGain]
  exact norm_totalChannel_le_upp (scalarLosGain p (sourcePos g) (relayPos g))
    (vecI₂R g p ang.angI₂R s₂) (interIrsFactor₁ g p ang s₂) (vecSI₂ g p ang.angSI₂ s₂)
    (interIrsFactor₂ g p ang s₁) (vecSI₁ g p ang.angSI₁ s₁) (vecI₁R g p ang.angI₁R s₁)
    hΦ₁ hΦ₂ g p M₁ M₂ g.altEndIrs g.altRelayIrs
    g.altEndIrs_pos.le (altRelayIrs_pos g).le s₁.card_prod_eq s₂.card_prod_eq
    (by rw [scalarLosGain_def, dist_sourcePos_relayPos, norm_losLinkGain p g.halfDist_pos])
    (norm_vecSI₁ g p ang.angSI₁ s₁) (norm_vecI₁R g p ang.angI₁R s₁)
    (norm_interIrsFactor₂ g p ang s₁) (norm_interIrsFactor₁ g p ang s₂)
    (norm_vecSI₂ g p ang.angSI₂ s₂) (norm_vecI₂R g p ang.angI₂R s₂) rfl

/-- Universal channel modulus upper bound on the `R → D` hop. -/
theorem norm_multiIrsChannelRD_le_upp (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    {Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ}
    {Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ}
    (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂)
    (hΦ₃ : InformationTheory.IsUnimodularDiag Φ₃) :
    ‖multiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃‖ ≤ multiIrsUppChannelGain g p M₃ M₂ := by
  rw [multiIrsChannelRD_def, losLinkMatrix_interIrsRD_eq_vecMulVec]
  have hle := norm_totalChannel_le_upp (scalarLosGain p (relayPos g) (destPos g))
    (vecI₃D g p ang.angI₃D s₃) (interIrsRDFactor₁ g p ang s₃) (vecRI₃ g p ang.angRI₃ s₃)
    (interIrsRDFactor₂ g p ang s₂) (vecRI₂ g p ang.angRI₂ s₂) (vecI₂D g p ang.angI₂D s₂)
    hΦ₂ hΦ₃ g p M₂ M₃ g.altRelayIrs g.altEndIrs
    (altRelayIrs_pos g).le g.altEndIrs_pos.le s₂.card_prod_eq s₃.card_prod_eq
    (by rw [scalarLosGain_def, dist_relayPos_destPos, norm_losLinkGain p g.halfDist_pos])
    (norm_vecRI₂ g p ang.angRI₂ s₂) (norm_vecI₂D g p ang.angI₂D s₂)
    (norm_interIrsRDFactor₂ g p ang s₂) (norm_interIrsRDFactor₁ g p ang s₃)
    (norm_vecRI₃ g p ang.angRI₃ s₃) (norm_vecI₃D g p ang.angI₃D s₃) (mul_comm _ _)
  rw [multiIrsUppChannelGain]
  rw [show (M₂ : ℝ) * (M₃ : ℝ) = (M₃ : ℝ) * (M₂ : ℝ) from mul_comm _ _] at hle
  linarith

private lemma two_mul_halfLog2Rate_bounds (x : ℝ) :
    2 * InformationTheory.halfLog2Rate x = Real.logb 2 (1 + x) := by
  rw [InformationTheory.halfLog2Rate_def]; ring

private lemma halfLog2Rate_mono_sq_bounds {γ x y : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    InformationTheory.halfLog2Rate (γ * x ^ 2) ≤ InformationTheory.halfLog2Rate (γ * y ^ 2) :=
  InformationTheory.halfLog2Rate_mono
    (by linarith [mul_nonneg hγ (sq_nonneg x)])
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hxy) hγ)

private lemma bddAbove_logb_rate {α : Type*} (f : α → ℝ) (S : Set α) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x ∈ S, f x ≤ Real.logb 2 (1 + M)) : BddAbove (f '' S) := by
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (hf x hx).trans ?_
  rw [Real.logb]
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this; exact this
  have hlog : Real.log (1 + M) ≤ M := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + M); linarith
  calc Real.log (1 + M) / Real.log 2 ≤ M / (1 / 2 : ℝ) := div_le_div₀ hM hlog (by norm_num) hln2
    _ = 2 * M := by ring

/-- Boundedness from above of the feasible `S → R` hop rate set. -/
theorem bddAbove_multiIrsRateSR (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (angSR : MultiIrsLinkAnglesSR) :
    BddAbove ((fun q :
        Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
      multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  refine bddAbove_logb_rate _ _ (snrRatio p * multiIrsUppChannelGain g p M₁ M₂ ^ 2)
    (mul_nonneg (snrRatio_pos p).le (sq_nonneg _)) ?_
  rintro ⟨A, B⟩ ⟨hA, hB⟩
  exact Real.logb_le_logb_of_le one_lt_two (by positivity [snrRatio_pos p])
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (multiIrsChannelSR g p s₁ s₂ angSR A B),
        multiIrsUppChannelGain_nonneg g p M₁ M₂])
        (norm_multiIrsChannelSR_le_upp g p s₁ s₂ angSR hA hB)) (snrRatio_pos p).le) 1)

private lemma bddAbove_multiIrsRateRD (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (angRD : MultiIrsLinkAnglesRD) :
    BddAbove ((fun q :
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
        Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
      multiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  refine bddAbove_logb_rate _ _ (snrRatio p * multiIrsUppChannelGain g p M₃ M₂ ^ 2)
    (mul_nonneg (snrRatio_pos p).le (sq_nonneg _)) ?_
  rintro ⟨A, B⟩ ⟨hA, hB⟩
  exact Real.logb_le_logb_of_le one_lt_two (by positivity [snrRatio_pos p])
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (multiIrsChannelRD g p s₂ s₃ angRD A B),
        multiIrsUppChannelGain_nonneg g p M₃ M₂])
        (norm_multiIrsChannelRD_le_upp g p s₂ s₃ angRD hA hB)) (snrRatio_pos p).le) 1)

private lemma half_min_sSup_ge_of_witness (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ M₃ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) (C : ℝ)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (hΦ₁ : InformationTheory.IsUnimodularDiag Φ₁) (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂)
    (hSR : 2 * C ≤ multiIrsRateSR g p s₁ s₂ angSR Φ₁ Φ₂)
    (Φ₂' : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃' : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ)
    (hΦ₂' : InformationTheory.IsUnimodularDiag Φ₂') (hΦ₃' : InformationTheory.IsUnimodularDiag Φ₃')
    (hRD : 2 * C ≤ multiIrsRateRD g p s₂ s₃ angRD Φ₂' Φ₃') :
    C ≤ multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD := by
  have h1 := hSR.trans (le_csSup (bddAbove_multiIrsRateSR g p s₁ s₂ angSR)
    ⟨(Φ₁, Φ₂), ⟨hΦ₁, hΦ₂⟩, rfl⟩)
  have h2 := hRD.trans (le_csSup (bddAbove_multiIrsRateRD g p s₂ s₃ angRD)
    ⟨(Φ₂', Φ₃'), ⟨hΦ₂', hΦ₃'⟩, rfl⟩)
  rw [multiIrsCapacity_def]; linarith [le_min h1 h2]

/-- **Lemma 1** of `arXiv:2105.08495v2` (eqs. `(19)`–`(20)`): when `M₁ = M₃`, the multi-IRS DF
relay capacity is lower-bounded by `multiIrsCapacityLow g p M₁ M₂`. -/
theorem lemma1_multiIrs_capacity_ge_low (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ M₃ : ℕ} (hM : M₁ = M₃)
    (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    multiIrsCapacityLow g p M₁ M₂ ≤
      multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD := by
  subst hM
  refine half_min_sSup_ge_of_witness g p s₁ s₂ s₃ angSR angRD (multiIrsCapacityLow g p M₁ M₂)
    (coopPhase₁ g p s₁ s₂ angSR) (coopPhase₂ g p s₁ s₂ angSR)
    (isUnimodularDiag_coopPhase₁ g p s₁ s₂ angSR) (isUnimodularDiag_coopPhase₂ g p s₁ s₂ angSR)
    ?_ (coopPhaseRD₂ g p s₂ s₃ angRD) (coopPhaseRD₃ g p s₂ s₃ angRD)
    (InformationTheory.isUnimodularDiag_coopPhaseShift₁ _ _ _ _)
    (InformationTheory.isUnimodularDiag_coopPhaseShift₂ _ _ _ _) ?_
  · have hm := halfLog2Rate_mono_sq_bounds (snrRatio_pos p).le
      (multiIrsLowChannelGain_nonneg g p M₁ M₂)
      (norm_multiIrsChannelSR_coop_ge g p s₁ s₂ angSR)
    rw [← multiIrsCapacityLow] at hm
    rw [multiIrsRateSR_def, ← two_mul_halfLog2Rate_bounds]
    linarith
  · have hm := halfLog2Rate_mono_sq_bounds (snrRatio_pos p).le
      (multiIrsLowChannelGain_nonneg g p M₁ M₂)
      (norm_multiIrsChannelRD_coop_ge g p s₂ s₃ angRD)
    rw [← multiIrsCapacityLow] at hm
    rw [multiIrsRateRD_def, ← two_mul_halfLog2Rate_bounds]
    linarith

/-- **Definition 1** of `arXiv:2105.08495v2` (eqs. `(21)`–`(22)`): favorable channel condition on
the `S → R` hop, requiring `(coopPhase₁, coopPhase₂)` to align `h_sr1`, `h_sr2` and all four
propagation paths (`S → R`, `S → I₁ → I₂ → R`, `S → I₁ → R`, `S → I₂ → R`) to share a common
phase. -/
def IsFavorableChannel (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂)
    (ang : MultiIrsLinkAnglesSR) : Prop :=
  let Φ₁ := coopPhase₁ g p s₁ s₂ ang
  let Φ₂ := coopPhase₂ g p s₁ s₂ ang
  let h_dr := InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
    (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
    (vecSI₁ g p ang.angSI₁ s₁) Φ₁ Φ₂
  let h_sr1 := InformationTheory.singleReflectChannel 0 (vecI₁R g p ang.angI₁R s₁)
    (vecSI₁ g p ang.angSI₁ s₁) Φ₁
  let h_sr2 := InformationTheory.singleReflectChannel 0 (vecI₂R g p ang.angI₂R s₂)
    (vecSI₂ g p ang.angSI₂ s₂) Φ₂
  (∀ i, Complex.exp (Complex.I *
      Complex.arg (star (vecSI₁ g p ang.angSI₁ s₁ i) * vecI₁R g p ang.angI₁R s₁ i)) = Φ₁ i i) ∧
  (∀ j, Complex.exp (Complex.I *
      Complex.arg (star (vecSI₂ g p ang.angSI₂ s₂ j) * vecI₂R g p ang.angI₂R s₂ j)) = Φ₂ j j) ∧
  Complex.arg h_dr = Complex.arg h_sr1 ∧
  Complex.arg h_sr1 = Complex.arg h_sr2 ∧
  Complex.arg h_sr2 = Complex.arg (scalarLosGain p (sourcePos g) (relayPos g))

/-- Favorable channel condition on the `R → D` hop, symmetric to `IsFavorableChannel`. -/
def IsFavorableChannelRD (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (ang : MultiIrsLinkAnglesRD) : Prop :=
  let Φ₂ := coopPhaseRD₂ g p s₂ s₃ ang
  let Φ₃ := coopPhaseRD₃ g p s₂ s₃ ang
  let h_dr := InformationTheory.doubleReflectChannel (vecI₃D g p ang.angI₃D s₃)
    (losLinkMatrix p (relayIrsPos g) (destIrsPos g) ang.angI₂I₃ s₃ s₂)
    (vecRI₂ g p ang.angRI₂ s₂) Φ₂ Φ₃
  let h_rd1 := InformationTheory.singleReflectChannel 0 (vecI₂D g p ang.angI₂D s₂)
    (vecRI₂ g p ang.angRI₂ s₂) Φ₂
  let h_rd2 := InformationTheory.singleReflectChannel 0 (vecI₃D g p ang.angI₃D s₃)
    (vecRI₃ g p ang.angRI₃ s₃) Φ₃
  (∀ j, Complex.exp (Complex.I *
      Complex.arg (star (vecRI₂ g p ang.angRI₂ s₂ j) * vecI₂D g p ang.angI₂D s₂ j)) = Φ₂ j j) ∧
  (∀ k, Complex.exp (Complex.I *
      Complex.arg (star (vecRI₃ g p ang.angRI₃ s₃ k) * vecI₃D g p ang.angI₃D s₃ k)) = Φ₃ k k) ∧
  Complex.arg h_dr = Complex.arg h_rd1 ∧
  Complex.arg h_rd1 = Complex.arg h_rd2 ∧
  Complex.arg h_rd2 = Complex.arg (scalarLosGain p (relayPos g) (destPos g))

/-- **Lemma 2 (Upper Bound)** of `arXiv:2105.08495v2` (eq. `(23)`): universal capacity upper
bound `multiIrsCapacity ≤ multiIrsCapacityUpp g p M₁ M₂`. -/
theorem lemma2_multiIrs_capacity_le_upp (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD ≤
      multiIrsCapacityUpp g p M₁ M₂ := by
  have hSR :
      sSup ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) ≤
      2 * multiIrsCapacityUpp g p M₁ M₂ := by
    refine csSup_le ⟨_, ⟨(1, 1), ⟨InformationTheory.isUnimodularDiag_one,
      InformationTheory.isUnimodularDiag_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨Φ₁, Φ₂⟩, ⟨hΦ₁, hΦ₂⟩, rfl⟩
    dsimp only
    have hm := halfLog2Rate_mono_sq_bounds (snrRatio_pos p).le
      (norm_nonneg (multiIrsChannelSR g p s₁ s₂ angSR Φ₁ Φ₂))
      (norm_multiIrsChannelSR_le_upp g p s₁ s₂ angSR hΦ₁ hΦ₂)
    rw [← multiIrsCapacityUpp] at hm
    rw [multiIrsRateSR_def, ← two_mul_halfLog2Rate_bounds]
    linarith
  rw [multiIrsCapacity_def]
  linarith [min_le_left
    (sSup ((fun q :
        Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
      multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))
    (sSup ((fun q :
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
        Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
      multiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))]

private lemma singleReflect_eq_ofReal_sum {m : Type} [Fintype m]
    (gR gT : m → ℂ) (Φ : Matrix m m ℂ)
    (hΦ : ∀ idx, Complex.exp (Complex.I * Complex.arg (star (gT idx) * gR idx)) = Φ idx idx) :
    InformationTheory.singleReflectChannel 0 gR gT Φ =
      ((∑ idx : m, ‖gR idx‖ * ‖gT idx‖ : ℝ) : ℂ) := by
  rw [InformationTheory.singleReflectChannel_def, zero_add, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [← hΦ idx, show star (gR idx) *
      Complex.exp (Complex.I * Complex.arg (star (gT idx) * gR idx)) * gT idx =
      star (star (gT idx) * gR idx) *
        Complex.exp (Complex.I * Complex.arg (star (gT idx) * gR idx)) from by
    rw [star_mul, star_star]; ring,
    star_mul_exp_I_arg, norm_mul, norm_star, mul_comm (‖gT idx‖), Complex.ofReal_mul]

private lemma norm_multiReflect_eq_of_favorable {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (Φ₁ : Matrix m₁ m₁ ℂ) (Φ₂ : Matrix m₂ m₂ ℂ)
    (hΦ₁ : ∀ i, Complex.exp (Complex.I * Complex.arg (star (gT₁ i) * gR₁ i)) = Φ₁ i i)
    (hΦ₂ : ∀ j, Complex.exp (Complex.I * Complex.arg (star (gT₂ j) * gR₂ j)) = Φ₂ j j)
    (harg1 : Complex.arg (InformationTheory.doubleReflectChannel gR₂
      (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂) =
      Complex.arg (InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁))
    (_harg2 : Complex.arg (InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁) =
      Complex.arg (InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂))
    (harg3 : Complex.arg (InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂) =
      Complex.arg g₀) :
    ‖g₀ + InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂ +
        InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁ +
        InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂‖ =
      ‖g₀‖ +
        ‖InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂‖ +
        (∑ i, ‖gR₁ i‖ * ‖gT₁ i‖) + (∑ j, ‖gR₂ j‖ * ‖gT₂ j‖) := by
  have h1_real := singleReflect_eq_ofReal_sum gR₁ gT₁ Φ₁ hΦ₁
  have h2_real := singleReflect_eq_ofReal_sum gR₂ gT₂ Φ₂ hΦ₂
  have h1_arg : Complex.arg (InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁) = 0 := by
    rw [h1_real]
    exact Complex.arg_ofReal_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h2_arg : Complex.arg (InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂) = 0 := by
    rw [h2_real]
    exact Complex.arg_ofReal_of_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hdr_eq := eq_ofReal_norm_of_arg_eq_zero (harg1.trans h1_arg)
  have hg₀_eq := eq_ofReal_norm_of_arg_eq_zero (harg3.symm.trans h2_arg)
  have hsum_real :
      g₀ + InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂ +
          InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁ +
          InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂ =
        ((‖g₀‖ +
          ‖InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂‖ +
          (∑ i, ‖gR₁ i‖ * ‖gT₁ i‖) + (∑ j, ‖gR₂ j‖ * ‖gT₂ j‖) : ℝ) : ℂ) := by
    conv_lhs => rw [hg₀_eq, hdr_eq, h1_real, h2_real]
    push_cast; ring
  have hpos : 0 ≤ ‖g₀‖ +
      ‖InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁ Φ₁ Φ₂‖ +
      (∑ i, ‖gR₁ i‖ * ‖gT₁ i‖) + (∑ j, ‖gR₂ j‖ * ‖gT₂ j‖) :=
    add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hsum_real, Complex.norm_real, Real.norm_of_nonneg hpos]

/-- Under `IsFavorableChannel`, `(coopPhase₁, coopPhase₂)` attains `multiIrsUppChannelGain`. -/
theorem norm_multiIrsChannelSR_coop_eq_upp_of_favorable (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (hfav : IsFavorableChannel g p s₁ s₂ ang) :
    ‖multiIrsChannelSR g p s₁ s₂ ang
        (coopPhase₁ g p s₁ s₂ ang) (coopPhase₂ g p s₁ s₂ ang)‖ =
      multiIrsUppChannelGain g p M₁ M₂ := by
  rcases hfav with ⟨hΦ₁, hΦ₂, harg1, harg2, harg3⟩
  have hdr := norm_doubleReflect_coop_eq g p s₁ s₂ ang
  rw [losLinkMatrix_interIrs_eq_vecMulVec] at hdr harg1
  rw [multiIrsChannelSR_def, losLinkMatrix_interIrs_eq_vecMulVec,
    norm_multiReflect_eq_of_favorable _ _ _ _ _ _ _ _ _ hΦ₁ hΦ₂ harg1 harg2 harg3, hdr]
  simp only [scalarLosGain_def, dist_sourcePos_relayPos, norm_losLinkGain p g.halfDist_pos,
    norm_vecI₁R, norm_vecSI₁, norm_vecI₂R, norm_vecSI₂,
    Finset.sum_const, Finset.card_univ, s₁.card_prod_eq, s₂.card_prod_eq, nsmul_eq_mul]
  rw [singleReflect_alt_gain g p g.altEndIrs,
    mul_comm (p.refGain ^ _ / g.altRelayIrs ^ _),
    singleReflect_alt_gain g p g.altRelayIrs, multiIrsUppChannelGain]
  simp only [mul_div_assoc]

/-- Under `IsFavorableChannelRD`, `(coopPhaseRD₂, coopPhaseRD₃)` attains
`multiIrsUppChannelGain g p M₃ M₂`. -/
theorem norm_multiIrsChannelRD_coop_eq_upp_of_favorable (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (hfav : IsFavorableChannelRD g p s₂ s₃ ang) :
    ‖multiIrsChannelRD g p s₂ s₃ ang
        (coopPhaseRD₂ g p s₂ s₃ ang) (coopPhaseRD₃ g p s₂ s₃ ang)‖ =
      multiIrsUppChannelGain g p M₃ M₂ := by
  rcases hfav with ⟨hΦ₂, hΦ₃, harg1, harg2, harg3⟩
  rw [losLinkMatrix_interIrsRD_eq_vecMulVec] at harg1
  have hdr :
      ‖InformationTheory.doubleReflectChannel (vecI₃D g p ang.angI₃D s₃)
          (Matrix.vecMulVec (interIrsRDFactor₁ g p ang s₃) (star (interIrsRDFactor₂ g p ang s₂)))
          (vecRI₂ g p ang.angRI₂ s₂)
          (coopPhaseRD₂ g p s₂ s₃ ang) (coopPhaseRD₃ g p s₂ s₃ ang)‖ =
        (M₂ : ℝ) * (M₃ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
          ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
            (p.pathLossExp / 2 : ℝ)) := by
    rw [coopPhaseRD₂_def, coopPhaseRD₃_def, InformationTheory.norm_doubleReflectChannel_coop]
    simp only [norm_vecI₃D, norm_interIrsRDFactor₁, norm_interIrsRDFactor₂, norm_vecRI₂,
      Finset.sum_const, Finset.card_univ, UpaPartition.card_prod_eq, nsmul_eq_mul]
    convert doubleReflect_constModulus_prod_alt g p M₂ M₃ g.altRelayIrs g.altEndIrs
      (altRelayIrs_pos g).le g.altEndIrs_pos.le (mul_comm _ _) using 1
    ring
  rw [multiIrsChannelRD_def, losLinkMatrix_interIrsRD_eq_vecMulVec,
    norm_multiReflect_eq_of_favorable _ _ _ _ _ _ _ _ _ hΦ₂ hΦ₃ harg1 harg2 harg3, hdr]
  simp only [scalarLosGain_def, dist_relayPos_destPos, norm_losLinkGain p g.halfDist_pos,
    norm_vecI₂D, norm_vecRI₂, norm_vecI₃D, norm_vecRI₃,
    Finset.sum_const, Finset.card_univ, s₂.card_prod_eq, s₃.card_prod_eq, nsmul_eq_mul]
  rw [singleReflect_alt_gain g p g.altRelayIrs,
    mul_comm (p.refGain ^ _ / g.altEndIrs ^ _),
    singleReflect_alt_gain g p g.altEndIrs, multiIrsUppChannelGain]
  simp only [mul_div_assoc]; ring

/-- **Lemma 2 (Tightness under Favorable Channels)** of `arXiv:2105.08495v2` (eqs. `(23)`–`(24)`):
when `M₁ = M₃` and both hops satisfy favorable channel conditions (`IsFavorableChannel` and
`IsFavorableChannelRD`), the multi-IRS DF relay capacity attains `multiIrsCapacityUpp g p M₁ M₂`.
-/
theorem lemma2_multiIrs_capacity_eq_upp_of_favorable (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ M₃ : ℕ} (hM : M₁ = M₃)
    (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD)
    (hSR : IsFavorableChannel g p s₁ s₂ angSR)
    (hRD : IsFavorableChannelRD g p s₂ s₃ angRD) :
    multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD =
      multiIrsCapacityUpp g p M₁ M₂ := by
  subst hM
  refine le_antisymm (lemma2_multiIrs_capacity_le_upp g p M₁ M₂ M₁ s₁ s₂ s₃ angSR angRD) ?_
  refine half_min_sSup_ge_of_witness g p s₁ s₂ s₃ angSR angRD (multiIrsCapacityUpp g p M₁ M₂)
    (coopPhase₁ g p s₁ s₂ angSR) (coopPhase₂ g p s₁ s₂ angSR)
    (isUnimodularDiag_coopPhase₁ g p s₁ s₂ angSR) (isUnimodularDiag_coopPhase₂ g p s₁ s₂ angSR)
    ?_ (coopPhaseRD₂ g p s₂ s₃ angRD) (coopPhaseRD₃ g p s₂ s₃ angRD)
    (InformationTheory.isUnimodularDiag_coopPhaseShift₁ _ _ _ _)
    (InformationTheory.isUnimodularDiag_coopPhaseShift₂ _ _ _ _) ?_
  · rw [multiIrsCapacityUpp, multiIrsRateSR_def,
      norm_multiIrsChannelSR_coop_eq_upp_of_favorable g p s₁ s₂ angSR hSR,
      two_mul_halfLog2Rate_bounds]
  · rw [multiIrsCapacityUpp, multiIrsRateRD_def,
      norm_multiIrsChannelRD_coop_eq_upp_of_favorable g p s₂ s₃ angRD hRD,
      two_mul_halfLog2Rate_bounds]

/-- Mirror-symmetric variant of Lemma 2: when `M₁ = M₃`, `s₃ = hM ▸ s₁`, and
`angRD = angSR.mirrorRD`, `IsFavorableChannel` on the `S → R` hop alone suffices for
`multiIrsCapacity` to attain `multiIrsCapacityUpp g p M₁ M₂`. -/
theorem lemma2_multiIrs_capacity_eq_upp_of_favorable_mirror (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ M₃ : ℕ} (hM : M₁ = M₃)
    (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (hs : s₃ = hM ▸ s₁) (angSR : MultiIrsLinkAnglesSR) {angRD : MultiIrsLinkAnglesRD}
    (hang : angRD = angSR.mirrorRD)
    (hSR : IsFavorableChannel g p s₁ s₂ angSR) :
    multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD =
      multiIrsCapacityUpp g p M₁ M₂ := by
  refine le_antisymm (lemma2_multiIrs_capacity_le_upp g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD) ?_
  rw [multiIrsCapacity_eq_half_sSup_SR_of_mirror g p hM s₁ s₂ s₃ hs angSR hang]
  have hle := le_csSup (bddAbove_multiIrsRateSR g p s₁ s₂ angSR)
    ⟨(coopPhase₁ g p s₁ s₂ angSR, coopPhase₂ g p s₁ s₂ angSR),
      ⟨isUnimodularDiag_coopPhase₁ g p s₁ s₂ angSR,
       isUnimodularDiag_coopPhase₂ g p s₁ s₂ angSR⟩, rfl⟩
  change Real.logb 2 (1 + snrRatio p * ‖multiIrsChannelSR g p s₁ s₂ angSR
      (coopPhase₁ g p s₁ s₂ angSR) (coopPhase₂ g p s₁ s₂ angSR)‖ ^ 2) ≤ _ at hle
  rw [norm_multiIrsChannelSR_coop_eq_upp_of_favorable g p s₁ s₂ angSR hSR,
    ← two_mul_halfLog2Rate_bounds] at hle
  rw [multiIrsCapacityUpp]
  linarith

end CapacityBounds

/-! ### 2. Joint Satisfiability of Favorable Channel Conditions and Lemma 2 Counterexample -/

section FavorableWitnessAndErratum2

private lemma losLinkGain_section5_nat {d : ℕ} (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ losLinkGain section5ChannelParams d = (r : ℂ) := by
  refine ⟨section5ChannelParams.refGain ^ (1 / 2 : ℝ) / (d : ℝ),
    div_pos (Real.rpow_pos_of_pos section5ChannelParams.refGain_pos _) (Nat.cast_pos.mpr hd), ?_⟩
  rw [losLinkGain_def]
  have hden : (d : ℝ) ^ (section5ChannelParams.pathLossExp / 2 : ℝ) = (d : ℝ) := by
    rw [show section5ChannelParams.pathLossExp = 2 from rfl,
      show (2 : ℝ) / 2 = 1 from by norm_num, Real.rpow_one]
  let k : ℤ := -((20 * d : ℕ) : ℤ)
  have hphase : -Complex.I * ((2 * Real.pi / section5ChannelParams.wavelength * (d : ℝ) : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [k]
    rw [show section5ChannelParams.wavelength = 0.05 from rfl]
    push_cast
    ring
  rw [hden, hphase, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp

private lemma isFavorable_of_posReal {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] [Nonempty m₁] [Nonempty m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (r₀ rR₂ r₁ rT₂ r₂ rT₁ rR₁ : ℝ)
    (hr₀ : 0 < r₀) (hrR₂ : 0 < rR₂) (hr₁ : 0 < r₁) (hrT₂ : 0 < rT₂)
    (hr₂ : 0 < r₂) (hrT₁ : 0 < rT₁) (hrR₁ : 0 < rR₁)
    (hg₀ : g₀ = (r₀ : ℂ)) (hgR₂ : ∀ j, gR₂ j = (rR₂ : ℂ))
    (ht₁ : ∀ j, t₁ j = (r₁ : ℂ)) (hgT₂ : ∀ j, gT₂ j = (rT₂ : ℂ))
    (ht₂ : ∀ i, t₂ i = (r₂ : ℂ)) (hgT₁ : ∀ i, gT₁ i = (rT₁ : ℂ))
    (hgR₁ : ∀ i, gR₁ i = (rR₁ : ℂ)) :
    let Φ₁ := InformationTheory.coopPhaseShift₁ t₁ gT₂ t₂ gT₁
    let Φ₂ := InformationTheory.coopPhaseShift₂ t₂ gR₁ gR₂ t₁
    let h_dr := InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
      Φ₁ Φ₂
    let h_sr1 := InformationTheory.singleReflectChannel 0 gR₁ gT₁ Φ₁
    let h_sr2 := InformationTheory.singleReflectChannel 0 gR₂ gT₂ Φ₂
    (∀ i, Complex.exp (Complex.I * Complex.arg (star (gT₁ i) * gR₁ i)) = Φ₁ i i) ∧
    (∀ j, Complex.exp (Complex.I * Complex.arg (star (gT₂ j) * gR₂ j)) = Φ₂ j j) ∧
    Complex.arg h_dr = Complex.arg h_sr1 ∧
    Complex.arg h_sr1 = Complex.arg h_sr2 ∧
    Complex.arg h_sr2 = Complex.arg g₀ := by
  dsimp only
  have hm₁ : (0 : ℝ) < (Fintype.card m₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm₂ : (0 : ℝ) < (Fintype.card m₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs₁ : (∑ j : m₂, star (t₁ j) * gT₂ j) =
      (((Fintype.card m₂ : ℝ) * (r₁ * rT₂) : ℝ) : ℂ) := by
    simp_rw [ht₁, hgT₂, Complex.star_def, Complex.conj_ofReal, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    push_cast; ring
  have hs₂ : (∑ i : m₁, star (gR₁ i) * t₂ i) =
      (((Fintype.card m₁ : ℝ) * (rR₁ * r₂) : ℝ) : ℂ) := by
    simp_rw [hgR₁, ht₂, Complex.star_def, Complex.conj_ofReal, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    push_cast; ring
  have harg_s₁ : Complex.arg (∑ j : m₂, star (t₁ j) * gT₂ j) = 0 := by
    rw [hs₁]
    exact Complex.arg_ofReal_of_nonneg (mul_pos hm₂ (mul_pos hr₁ hrT₂)).le
  have harg_s₂ : Complex.arg (∑ i : m₁, star (gR₁ i) * t₂ i) = 0 := by
    rw [hs₂]
    exact Complex.arg_ofReal_of_nonneg (mul_pos hm₁ (mul_pos hrR₁ hr₂)).le
  have hΦ₁ : ∀ i, InformationTheory.coopPhaseShift₁ t₁ gT₂ t₂ gT₁ i i = 1 := by
    intro i
    rw [InformationTheory.coopPhaseShift₁_apply_self, harg_s₁, ht₂ i, hgT₁ i, Complex.star_def,
      Complex.conj_ofReal, Complex.arg_ofReal_of_nonneg hr₂.le,
      Complex.arg_ofReal_of_nonneg hrT₁.le]
    simp
  have hΦ₂ : ∀ j, InformationTheory.coopPhaseShift₂ t₂ gR₁ gR₂ t₁ j j = 1 := by
    intro j
    rw [InformationTheory.coopPhaseShift₂_apply_self, harg_s₂, hgR₂ j, ht₁ j, Complex.star_def,
      Complex.conj_ofReal, Complex.arg_ofReal_of_nonneg hrR₂.le,
      Complex.arg_ofReal_of_nonneg hr₁.le]
    simp
  have harg_dr :
      Complex.arg (InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
        (InformationTheory.coopPhaseShift₁ t₁ gT₂ t₂ gT₁)
        (InformationTheory.coopPhaseShift₂ t₂ gR₁ gR₂ t₁)) = 0 := by
    rw [InformationTheory.doubleReflectChannel_coop_eq, harg_s₁, harg_s₂]
    simp only [add_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact Complex.arg_ofReal_of_nonneg (mul_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have harg_sr1 :
      Complex.arg (InformationTheory.singleReflectChannel 0 gR₁ gT₁
        (InformationTheory.coopPhaseShift₁ t₁ gT₂ t₂ gT₁)) = 0 := by
    rw [InformationTheory.singleReflectChannel_def, zero_add]
    have hsum : (∑ i : m₁,
        star (gR₁ i) * InformationTheory.coopPhaseShift₁ t₁ gT₂ t₂ gT₁ i i * gT₁ i) =
        (((Fintype.card m₁ : ℝ) * (rR₁ * rT₁) : ℝ) : ℂ) := by
      simp_rw [hgR₁, hΦ₁, hgT₁, Complex.star_def, Complex.conj_ofReal, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      push_cast; ring
    rw [hsum]
    exact Complex.arg_ofReal_of_nonneg (mul_pos hm₁ (mul_pos hrR₁ hrT₁)).le
  have harg_sr2 :
      Complex.arg (InformationTheory.singleReflectChannel 0 gR₂ gT₂
        (InformationTheory.coopPhaseShift₂ t₂ gR₁ gR₂ t₁)) = 0 := by
    rw [InformationTheory.singleReflectChannel_def, zero_add]
    have hsum : (∑ j : m₂,
        star (gR₂ j) * InformationTheory.coopPhaseShift₂ t₂ gR₁ gR₂ t₁ j j * gT₂ j) =
        (((Fintype.card m₂ : ℝ) * (rR₂ * rT₂) : ℝ) : ℂ) := by
      simp_rw [hgR₂, hΦ₂, hgT₂, Complex.star_def, Complex.conj_ofReal, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      push_cast; ring
    rw [hsum]
    exact Complex.arg_ofReal_of_nonneg (mul_pos hm₂ (mul_pos hrR₂ hrT₂)).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hΦ₁ i, hgT₁ i, hgR₁ i]
    have hmul : star (rT₁ : ℂ) * (rR₁ : ℂ) = ((rT₁ * rR₁ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [hmul, Complex.arg_ofReal_of_nonneg (mul_pos hrT₁ hrR₁).le]
    simp
  · intro j
    rw [hΦ₂ j, hgT₂ j, hgR₂ j]
    have hmul : star (rT₂ : ℂ) * (rR₂ : ℂ) = ((rT₂ * rR₂ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [hmul, Complex.arg_ofReal_of_nonneg (mul_pos hrT₂ hrR₂).le]
    simp
  · rw [harg_dr, harg_sr1]
  · rw [harg_sr1, harg_sr2]
  · rw [harg_sr2, hg₀, Complex.arg_ofReal_of_nonneg hr₀.le]

private lemma balancedFactor_posReal {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z = (r : ℂ)) :
    ((Real.sqrt ‖z‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt r : ℝ) : ℂ) := by
  rw [hz, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.arg_ofReal_of_nonneg hr.le]
  simp only [zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

/-- **Joint Satisfiability of Definition 1 (`S → R` hop)**: on `pythagoreanGeometry` with
`section5ChannelParams` and broadside link angles, `IsFavorableChannel` holds for every positive
element pair `0 < M₁` and `0 < M₂` and arbitrary UPA partitions `(s₁, s₂)`. -/
theorem pythagorean_isFavorableChannel {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) :
    IsFavorableChannel pythagoreanGeometry section5ChannelParams s₁ s₂
      MultiIrsLinkAnglesSR.broadside := by
  have : Nonempty (Fin s₁.horiz × Fin s₁.vert) :=
    Fintype.card_pos_iff.mp (by rw [s₁.card_prod_eq]; exact hM₁)
  have : Nonempty (Fin s₂.horiz × Fin s₂.vert) :=
    Fintype.card_pos_iff.mp (by rw [s₂.card_prod_eq]; exact hM₂)
  obtain ⟨h60, h109, h91, h11, h61, h100⟩ := pythagoreanGeometry_distances
  obtain ⟨r60, hr60, hg60⟩ := losLinkGain_section5_nat (by norm_num : 0 < 60)
  obtain ⟨r109, hr109, hg109⟩ := losLinkGain_section5_nat (by norm_num : 0 < 109)
  obtain ⟨r91, hr91, hg91⟩ := losLinkGain_section5_nat (by norm_num : 0 < 91)
  obtain ⟨r11, hr11, hg11⟩ := losLinkGain_section5_nat (by norm_num : 0 < 11)
  obtain ⟨r61, hr61, hg61⟩ := losLinkGain_section5_nat (by norm_num : 0 < 61)
  obtain ⟨r100, hr100, hg100⟩ := losLinkGain_section5_nat (by norm_num : 0 < 100)
  have hb100 := balancedFactor_posReal hr100 hg100
  simp only [Nat.cast_ofNat] at hg60 hg109 hg91 hg11 hg61 hg100 hb100
  rw [IsFavorableChannel, losLinkMatrix_interIrs_eq_vecMulVec, coopPhase₁_def, coopPhase₂_def]
  refine isFavorable_of_posReal
    (scalarLosGain section5ChannelParams (sourcePos pythagoreanGeometry)
      (relayPos pythagoreanGeometry))
    (vecI₂R pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesSR.broadside.angI₂R s₂)
    (interIrsFactor₁ pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesSR.broadside s₂)
    (vecSI₂ pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesSR.broadside.angSI₂ s₂)
    (interIrsFactor₂ pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesSR.broadside s₁)
    (vecSI₁ pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesSR.broadside.angSI₁ s₁)
    (vecI₁R pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesSR.broadside.angI₁R s₁)
    r60 r91 (Real.sqrt r100) r109 (Real.sqrt r100) r11 r61
    hr60 hr91 (Real.sqrt_pos.mpr hr100) hr109 (Real.sqrt_pos.mpr hr100) hr11 hr61
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [scalarLosGain_def, h60]; exact hg60
  · intro j; rw [vecI₂R_def]; dsimp only; rw [losLinkMatrix_apply, h91, hg91]
    simp only [MultiIrsLinkAnglesSR.broadside_angI₂R, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, LinkAngles.broadside_azT, LinkAngles.broadside_elT,
      upaResponse_broadside_bounds, star_one, Complex.star_def, Complex.conj_ofReal, mul_one]
  · intro j; rw [interIrsFactor₁_def]; dsimp only; rw [h100, hb100]
    simp only [MultiIrsLinkAnglesSR.broadside_angI₁I₂, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, upaResponse_broadside_bounds, mul_one]
  · intro j; rw [vecSI₂_def]; dsimp only; rw [losLinkMatrix_apply, h109, hg109]
    simp only [MultiIrsLinkAnglesSR.broadside_angSI₂, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, LinkAngles.broadside_azT, LinkAngles.broadside_elT,
      upaResponse_broadside_bounds, star_one, mul_one]
  · intro i; rw [interIrsFactor₂_def]; dsimp only; rw [h100, hb100]
    simp only [MultiIrsLinkAnglesSR.broadside_angI₁I₂, LinkAngles.broadside_azT,
      LinkAngles.broadside_elT, upaResponse_broadside_bounds, Complex.star_def,
      Complex.conj_ofReal, mul_one]
  · intro i; rw [vecSI₁_def]; dsimp only; rw [losLinkMatrix_apply, h11, hg11]
    simp only [MultiIrsLinkAnglesSR.broadside_angSI₁, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, LinkAngles.broadside_azT, LinkAngles.broadside_elT,
      upaResponse_broadside_bounds, star_one, mul_one]
  · intro i; rw [vecI₁R_def]; dsimp only; rw [losLinkMatrix_apply, h61, hg61]
    simp only [MultiIrsLinkAnglesSR.broadside_angI₁R, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, LinkAngles.broadside_azT, LinkAngles.broadside_elT,
      upaResponse_broadside_bounds, star_one, Complex.star_def, Complex.conj_ofReal, mul_one]

/-- **Joint Satisfiability of Definition 1 (`R → D` hop)**: on `pythagoreanGeometry` with
`section5ChannelParams` and broadside link angles, `IsFavorableChannelRD` holds for every positive
element pair `0 < M₂` and `0 < M₃` and arbitrary UPA partitions `(s₂, s₃)`. -/
theorem pythagorean_isFavorableChannelRD {M₂ M₃ : ℕ} (hM₂ : 0 < M₂) (hM₃ : 0 < M₃)
    (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) :
    IsFavorableChannelRD pythagoreanGeometry section5ChannelParams s₂ s₃
      MultiIrsLinkAnglesRD.broadside := by
  have : Nonempty (Fin s₂.horiz × Fin s₂.vert) :=
    Fintype.card_pos_iff.mp (by rw [s₂.card_prod_eq]; exact hM₂)
  have : Nonempty (Fin s₃.horiz × Fin s₃.vert) :=
    Fintype.card_pos_iff.mp (by rw [s₃.card_prod_eq]; exact hM₃)
  obtain ⟨h60, h109, h91, h11, h61, h100⟩ := pythagoreanGeometry_distances
  obtain ⟨r60, hr60, hg60⟩ := losLinkGain_section5_nat (by norm_num : 0 < 60)
  obtain ⟨r109, hr109, hg109⟩ := losLinkGain_section5_nat (by norm_num : 0 < 109)
  obtain ⟨r91, hr91, hg91⟩ := losLinkGain_section5_nat (by norm_num : 0 < 91)
  obtain ⟨r11, hr11, hg11⟩ := losLinkGain_section5_nat (by norm_num : 0 < 11)
  obtain ⟨r61, hr61, hg61⟩ := losLinkGain_section5_nat (by norm_num : 0 < 61)
  obtain ⟨r100, hr100, hg100⟩ := losLinkGain_section5_nat (by norm_num : 0 < 100)
  have hb100 := balancedFactor_posReal hr100 hg100
  simp only [Nat.cast_ofNat] at hg60 hg109 hg91 hg11 hg61 hg100 hb100
  rw [IsFavorableChannelRD, losLinkMatrix_interIrsRD_eq_vecMulVec,
    coopPhaseRD₂_def, coopPhaseRD₃_def]
  refine isFavorable_of_posReal
    (scalarLosGain section5ChannelParams (relayPos pythagoreanGeometry)
      (destPos pythagoreanGeometry))
    (vecI₃D pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesRD.broadside.angI₃D s₃)
    (interIrsRDFactor₁ pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesRD.broadside s₃)
    (vecRI₃ pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesRD.broadside.angRI₃ s₃)
    (interIrsRDFactor₂ pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesRD.broadside s₂)
    (vecRI₂ pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesRD.broadside.angRI₂ s₂)
    (vecI₂D pythagoreanGeometry section5ChannelParams
      MultiIrsLinkAnglesRD.broadside.angI₂D s₂)
    r60 r11 (Real.sqrt r100) r61 (Real.sqrt r100) r91 r109
    hr60 hr11 (Real.sqrt_pos.mpr hr100) hr61 (Real.sqrt_pos.mpr hr100) hr91 hr109
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [scalarLosGain_def, dist_relayPos_destPos, ← dist_sourcePos_relayPos, h60]; exact hg60
  · intro k
    rw [vecI₃D_def]; dsimp only
    rw [losLinkMatrix_apply, dist_destIrsPos_destPos, ← dist_sourcePos_sourceIrsPos, h11, hg11]
    simp only [MultiIrsLinkAnglesRD.broadside_angI₃D, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, LinkAngles.broadside_azT, LinkAngles.broadside_elT,
      upaResponse_broadside_bounds, star_one, Complex.star_def, Complex.conj_ofReal, mul_one]
  · intro k
    rw [interIrsRDFactor₁_def]; dsimp only
    rw [dist_relayIrsPos_destIrsPos, ← dist_sourceIrsPos_relayIrsPos, h100, hb100]
    simp only [MultiIrsLinkAnglesRD.broadside_angI₂I₃, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, upaResponse_broadside_bounds, mul_one]
  · intro k
    rw [vecRI₃_def]; dsimp only
    rw [losLinkMatrix_apply, dist_relayPos_destIrsPos, ← dist_sourceIrsPos_relayPos, h61, hg61]
    simp only [MultiIrsLinkAnglesRD.broadside_angRI₃, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, LinkAngles.broadside_azT, LinkAngles.broadside_elT,
      upaResponse_broadside_bounds, star_one, mul_one]
  · intro j
    rw [interIrsRDFactor₂_def]; dsimp only
    rw [dist_relayIrsPos_destIrsPos, ← dist_sourceIrsPos_relayIrsPos, h100, hb100]
    simp only [MultiIrsLinkAnglesRD.broadside_angI₂I₃, LinkAngles.broadside_azT,
      LinkAngles.broadside_elT, upaResponse_broadside_bounds, Complex.star_def,
      Complex.conj_ofReal, mul_one]
  · intro j
    rw [vecRI₂_def]; dsimp only
    rw [losLinkMatrix_apply, dist_relayPos_relayIrsPos, ← dist_relayIrsPos_relayPos, h91, hg91]
    simp only [MultiIrsLinkAnglesRD.broadside_angRI₂, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, LinkAngles.broadside_azT, LinkAngles.broadside_elT,
      upaResponse_broadside_bounds, star_one, mul_one]
  · intro j
    rw [vecI₂D_def]; dsimp only
    rw [losLinkMatrix_apply, dist_relayIrsPos_destPos, ← dist_sourcePos_relayIrsPos, h109, hg109]
    simp only [MultiIrsLinkAnglesRD.broadside_angI₂D, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, LinkAngles.broadside_azT, LinkAngles.broadside_elT,
      upaResponse_broadside_bounds, star_one, Complex.star_def, Complex.conj_ofReal, mul_one]

/-- Exact attainment of the capacity upper bound `multiIrsCapacityUpp` on `pythagoreanGeometry`
with `section5ChannelParams` and broadside link angles for all positive `M₁ = M₃` and `M₂`. -/
theorem pythagorean_lemma2_attainment {M₁ M₂ M₃ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hM : M₁ = M₃) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) :
    multiIrsCapacity pythagoreanGeometry section5ChannelParams M₁ M₂ M₃ s₁ s₂ s₃
        MultiIrsLinkAnglesSR.broadside MultiIrsLinkAnglesRD.broadside =
      multiIrsCapacityUpp pythagoreanGeometry section5ChannelParams M₁ M₂ :=
  lemma2_multiIrs_capacity_eq_upp_of_favorable pythagoreanGeometry section5ChannelParams
    hM s₁ s₂ s₃ MultiIrsLinkAnglesSR.broadside MultiIrsLinkAnglesRD.broadside
    (pythagorean_isFavorableChannel hM₁ hM₂ s₁ s₂)
    (pythagorean_isFavorableChannelRD hM₂ (hM ▸ hM₁) s₂ s₃)

/-- **Counterexample to Lemma 2 (`\label{lem2}`, eqs. `(23)`–`(24)`)**: on `pythagoreanGeometry`
with `section5ChannelParams`, broadside link angles, and `M₁ = M₃ = 2`, `M₂ = 1`
(`ρ = 2 / 5 ∈ (0, 1 / 2)`), both favorable channel conditions hold and `multiIrsCapacity` attains
`multiIrsCapacityUpp`, strictly exceeding the literal source upper bound
`paperMultiIrsCapacityUpp` in eqs. `(23)`–`(24)`. -/
theorem erratum2_lemma2_counterexample
    (s₁ : UpaPartition 2) (s₂ : UpaPartition 1) (s₃ : UpaPartition 2) :
    paperMultiIrsCapacityUpp pythagoreanGeometry section5ChannelParams 2 1 <
      multiIrsCapacity pythagoreanGeometry section5ChannelParams 2 1 2 s₁ s₂ s₃
        MultiIrsLinkAnglesSR.broadside MultiIrsLinkAnglesRD.broadside := by
  rw [pythagorean_lemma2_attainment (by decide) (by decide) rfl s₁ s₂ s₃]
  exact paperMultiIrsCapacityUpp_lt_of_lt pythagoreanGeometry section5ChannelParams (by decide)

end FavorableWitnessAndErratum2

end Papers.arxiv_2105_08495

end
