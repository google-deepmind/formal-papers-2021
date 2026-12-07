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

public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Cooperative
public import Papers.arxiv_2105_08495.SystemModel

/-!
# Multi-IRS Channel Model, Mirror Symmetry, and Cooperative Passive Beamforming

This module formalizes Section IV (introductory multi-IRS model and Section IV.A cooperative
passive beamforming design, eqs. `(12)`–`(18)` and eq. `(20)`) of Zhenyu Kang, Changsheng You,
and Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling*,
`arXiv:2105.08495v2` (`you_WCL.tex`), where $M$ reflecting
elements are distributed across three separate IRSs near source `S` ($\mathrm{I}_1$, $M_1$),
relay `R` ($\mathrm{I}_2$, $M_2$), and destination `D` ($\mathrm{I}_3$, $M_3$).

## Main declarations

* `Papers.arxiv_2105_08495.MultiIrsLinkAnglesSR`,
  `Papers.arxiv_2105_08495.MultiIrsLinkAnglesRD`, `Papers.arxiv_2105_08495.LinkAngles.mirror`,
  `Papers.arxiv_2105_08495.MultiIrsLinkAnglesSR.mirrorRD`: link angle collections and mirror
  reflection across the relay plane `x = L`.
* `Papers.arxiv_2105_08495.vecSI₁`, `Papers.arxiv_2105_08495.vecI₁R`,
  `Papers.arxiv_2105_08495.vecSI₂`, `Papers.arxiv_2105_08495.vecI₂R`,
  `Papers.arxiv_2105_08495.vecRI₂`, `Papers.arxiv_2105_08495.vecI₂D`,
  `Papers.arxiv_2105_08495.vecRI₃`, `Papers.arxiv_2105_08495.vecI₃D`: LoS channel vectors.
* `Papers.arxiv_2105_08495.multiIrsChannelSR`, `Papers.arxiv_2105_08495.multiIrsChannelRD`,
  `Papers.arxiv_2105_08495.multiIrsRateSR`, `Papers.arxiv_2105_08495.multiIrsRateRD`,
  `Papers.arxiv_2105_08495.multiIrsCapacity`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_eq_half_sSup_SR_of_mirror`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_eq_half_sSup_SR_of_mirror_dims`: effective
  multi-IRS SISO channels (eq. `(12)`), hop achievable rates (eq. `(13)`), end-to-end half-duplex
  DF capacity $C^{\mathrm{(M)}}$ (eq. `(14)`), and mirror-symmetry reduction `(b)`.
* `Papers.arxiv_2105_08495.interIrsFactor₁`, `Papers.arxiv_2105_08495.interIrsFactor₂`,
  `Papers.arxiv_2105_08495.losLinkMatrix_interIrs_eq_vecMulVec`,
  `Papers.arxiv_2105_08495.paperCoopPhase₁`, `Papers.arxiv_2105_08495.paperCoopPhase₂`,
  `Papers.arxiv_2105_08495.coopPhase₁`, `Papers.arxiv_2105_08495.coopPhase₂`,
  `Papers.arxiv_2105_08495.norm_doubleReflect_le_coop`,
  `Papers.arxiv_2105_08495.norm_doubleReflect_coop_eq`,
  `Papers.arxiv_2105_08495.norm_multiIrsSuperposition_coop_eq`: rank-1 inter-IRS factorization
  $\boldsymbol{G}_{\mathrm{I_1, I_2}} = \boldsymbol{t}_1 \boldsymbol{t}_2^H$ (eq. `(15)`),
  cooperative passive beamforming matrices (eqs. `(16)`–`(18)`), double-reflection norm
  maximization, and simultaneous constructive superposition of all three reflected paths (step
  `(d)` of eq. `(20)`).
* `Papers.arxiv_2105_08495.erratum1ChannelParams`,
  `Papers.arxiv_2105_08495.erratum1_eq18_eq20_phase_and_superposition_counterexample`,
  `Papers.arxiv_2105_08495.erratum1_eq20_lower_bound_counterexample`: explicit rational-distance
  Pythagorean counterexamples showing that eq. `(18)`'s conjugated inner-product phase leaves
  $h_{\mathrm{sr, I_1}}$ anti-phase to $h_{\mathrm{dr}}$ and violates step `(d)` and the final
  bound of eq. `(20)` when $\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2) \notin
  \{0, \pi\}$.

## Formalization notes

1. **Conjugate inner-product argument in eq. `(18)`**: the source defines
   $[\hat{\boldsymbol{\Phi}}_2]_{m_2, m_2} = \exp(\jmath(\arg(\boldsymbol{t}_2^H
   \boldsymbol{g}_{\mathrm{I_1, R}}) - \arg([\boldsymbol{g}_{\mathrm{I_2, R}}^H]_{m_2}) -
   \arg([\boldsymbol{t}_1]_{m_2})))$ instead of $\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H
   \boldsymbol{t}_2)$. Because $\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}} =
   \overline{\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2}$, the resulting $h_{\mathrm{sr,
   I_1}}$ has phase $\arg(\boldsymbol{t}_1^H \boldsymbol{g}_{\mathrm{S, I_2}}) +
   \arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2)$ whereas $h_{\mathrm{dr}}$ and
   $h_{\mathrm{sr, I_2}}$ have phase $\arg(\boldsymbol{t}_1^H \boldsymbol{g}_{\mathrm{S, I_2}})
   - \arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2)$, refuting both eq. `(16)`'s
   alignment condition and step `(d)` of eq. `(20)` whenever
   $\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2) \notin \{0, \pi\}$.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### Private Algebraic and Mirror-Symmetry Helpers -/

private lemma rpow_half_mul_rpow_half {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_add' hx (by norm_num), ← Real.rpow_add' hx (by norm_num)]; norm_num

private lemma upaResponse_pi_sub (d wavelength az el : ℝ) (mh mv : ℕ) (i : Fin mh × Fin mv) :
    InformationTheory.upaResponse d wavelength (Real.pi - az) (Real.pi - el) mh mv i =
      star (InformationTheory.upaResponse d wavelength az el mh mv i) := by
  rw [InformationTheory.upaResponse_apply, InformationTheory.upaResponse_apply,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub,
    show 2 * d / wavelength * -Real.cos az * Real.sin el =
      -(2 * d / wavelength * Real.cos az * Real.sin el) from by ring,
    show 2 * d / wavelength * -Real.cos el = -(2 * d / wavelength * Real.cos el) from by ring,
    ← InformationTheory.star_steeringVector, ← InformationTheory.star_steeringVector,
    ← star_mul, mul_comm]

private lemma upaResponse_single (d wavelength az el : ℝ)
    (i : Fin UpaPartition.single.horiz × Fin UpaPartition.single.vert) :
    InformationTheory.upaResponse d wavelength az el
      UpaPartition.single.horiz UpaPartition.single.vert i = 1 := by
  simp only [InformationTheory.upaResponse_apply, InformationTheory.steeringVector_apply]
  rcases i with ⟨i₁, i₂⟩
  simp [Nat.lt_one_iff.mp i₁.isLt, Nat.lt_one_iff.mp i₂.isLt]

private lemma upaResponse_broadside (d wavelength : ℝ) (mh mv : ℕ) (i : Fin mh × Fin mv) :
    InformationTheory.upaResponse d wavelength (Real.pi / 2) (Real.pi / 2) mh mv i = 1 := by
  simp [InformationTheory.upaResponse_apply, InformationTheory.steeringVector_apply]

private lemma norm_balancedPhaseFactor (z : ℂ) :
    ‖((Real.sqrt ‖z‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg z / 2 : ℝ) : ℂ) * Complex.I)‖ =
      ‖z‖ ^ (1 / 2 : ℝ) := by
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]

private lemma phaseShiftDiag_sub_eq_smul_opt {m : Type} [DecidableEq m]
    (ψ : ℝ) (gR gT : m → ℂ) :
    InformationTheory.phaseShiftDiag
        (fun i ↦ ψ - Complex.arg (star (gR i)) - Complex.arg (gT i)) =
      Complex.exp (Complex.I * (ψ : ℂ)) •
        InformationTheory.optSingleReflectPhase 0 gR gT := by
  ext i k
  by_cases hik : i = k
  · subst hik
    simp only [InformationTheory.phaseShiftDiag_apply_self, Matrix.smul_apply, smul_eq_mul,
      InformationTheory.optSingleReflectPhase_apply_self, Complex.arg_zero, zero_sub,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp [hik]

/-! ### 1. Multi-IRS Link Angles and Mirror Symmetry -/

section MultiIrsAngles

/-- Link angle configuration for the `S → R` slot in the multi-IRS relaying system. -/
@[ext] structure MultiIrsLinkAnglesSR where
  /-- Angles on the `S → I₁` link. -/
  angSI₁ : LinkAngles
  /-- Angles on the `I₁ → R` link. -/
  angI₁R : LinkAngles
  /-- Angles on the `S → I₂` link. -/
  angSI₂ : LinkAngles
  /-- Angles on the `I₂ → R` link. -/
  angI₂R : LinkAngles
  /-- Angles on the inter-IRS `I₁ → I₂` link. -/
  angI₁I₂ : LinkAngles

/-- Broadside link angles `(π / 2, π / 2, π / 2, π / 2)` on all `S → R` links. -/
noncomputable def MultiIrsLinkAnglesSR.broadside : MultiIrsLinkAnglesSR :=
  ⟨LinkAngles.broadside, LinkAngles.broadside, LinkAngles.broadside,
    LinkAngles.broadside, LinkAngles.broadside⟩

@[simp] theorem MultiIrsLinkAnglesSR.broadside_angSI₁ :
    MultiIrsLinkAnglesSR.broadside.angSI₁ = LinkAngles.broadside := rfl

@[simp] theorem MultiIrsLinkAnglesSR.broadside_angI₁R :
    MultiIrsLinkAnglesSR.broadside.angI₁R = LinkAngles.broadside := rfl

@[simp] theorem MultiIrsLinkAnglesSR.broadside_angSI₂ :
    MultiIrsLinkAnglesSR.broadside.angSI₂ = LinkAngles.broadside := rfl

@[simp] theorem MultiIrsLinkAnglesSR.broadside_angI₂R :
    MultiIrsLinkAnglesSR.broadside.angI₂R = LinkAngles.broadside := rfl

@[simp] theorem MultiIrsLinkAnglesSR.broadside_angI₁I₂ :
    MultiIrsLinkAnglesSR.broadside.angI₁I₂ = LinkAngles.broadside := rfl

/-- Link angle configuration for the `R → D` slot in the multi-IRS relaying system. -/
@[ext] structure MultiIrsLinkAnglesRD where
  /-- Angles on the `R → I₂` link. -/
  angRI₂ : LinkAngles
  /-- Angles on the `I₂ → D` link. -/
  angI₂D : LinkAngles
  /-- Angles on the `R → I₃` link. -/
  angRI₃ : LinkAngles
  /-- Angles on the `I₃ → D` link. -/
  angI₃D : LinkAngles
  /-- Angles on the inter-IRS `I₂ → I₃` link. -/
  angI₂I₃ : LinkAngles

/-- Broadside link angles `(π / 2, π / 2, π / 2, π / 2)` on all `R → D` links. -/
noncomputable def MultiIrsLinkAnglesRD.broadside : MultiIrsLinkAnglesRD :=
  ⟨LinkAngles.broadside, LinkAngles.broadside, LinkAngles.broadside,
    LinkAngles.broadside, LinkAngles.broadside⟩

@[simp] theorem MultiIrsLinkAnglesRD.broadside_angRI₂ :
    MultiIrsLinkAnglesRD.broadside.angRI₂ = LinkAngles.broadside := rfl

@[simp] theorem MultiIrsLinkAnglesRD.broadside_angI₂D :
    MultiIrsLinkAnglesRD.broadside.angI₂D = LinkAngles.broadside := rfl

@[simp] theorem MultiIrsLinkAnglesRD.broadside_angRI₃ :
    MultiIrsLinkAnglesRD.broadside.angRI₃ = LinkAngles.broadside := rfl

@[simp] theorem MultiIrsLinkAnglesRD.broadside_angI₃D :
    MultiIrsLinkAnglesRD.broadside.angI₃D = LinkAngles.broadside := rfl

@[simp] theorem MultiIrsLinkAnglesRD.broadside_angI₂I₃ :
    MultiIrsLinkAnglesRD.broadside.angI₂I₃ = LinkAngles.broadside := rfl

/-- Spatial reflection and endpoint reversal `(θ^r, ϑ^r, θ^t, ϑ^t) ↦ (π - θ^t, π - ϑ^t, π - θ^r,
π - ϑ^r)` of a directed LoS link across the relay symmetry plane `x = L`. -/
noncomputable def LinkAngles.mirror (a : LinkAngles) : LinkAngles where
  azR := Real.pi - a.azT
  elR := Real.pi - a.elT
  azT := Real.pi - a.azR
  elT := Real.pi - a.elR
  azR_mem := ⟨sub_nonneg.mpr a.azT_mem.2, sub_le_self _ a.azT_mem.1⟩
  elR_mem := ⟨sub_nonneg.mpr a.elT_mem.2, sub_le_self _ a.elT_mem.1⟩
  azT_mem := ⟨sub_nonneg.mpr a.azR_mem.2, sub_le_self _ a.azR_mem.1⟩
  elT_mem := ⟨sub_nonneg.mpr a.elR_mem.2, sub_le_self _ a.elR_mem.1⟩

@[simp] theorem LinkAngles.mirror_mirror (a : LinkAngles) : a.mirror.mirror = a := by
  ext <;> simp [LinkAngles.mirror]

@[simp] theorem LinkAngles.broadside_mirror :
    LinkAngles.broadside.mirror = LinkAngles.broadside := by
  ext <;> simp [LinkAngles.mirror] <;> ring

/-- Mirror-symmetric `R → D` link angles induced by `S → R` link angles across `x = L`. -/
noncomputable def MultiIrsLinkAnglesSR.mirrorRD (ang : MultiIrsLinkAnglesSR) :
    MultiIrsLinkAnglesRD where
  angRI₂ := ang.angI₂R.mirror
  angI₂D := ang.angSI₂.mirror
  angRI₃ := ang.angI₁R.mirror
  angI₃D := ang.angSI₁.mirror
  angI₂I₃ := ang.angI₁I₂.mirror

@[simp] theorem MultiIrsLinkAnglesSR.broadside_mirrorRD :
    MultiIrsLinkAnglesSR.broadside.mirrorRD = MultiIrsLinkAnglesRD.broadside := by
  ext <;> simp [MultiIrsLinkAnglesSR.mirrorRD, MultiIrsLinkAnglesSR.broadside,
    MultiIrsLinkAnglesRD.broadside]

end MultiIrsAngles

/-! ### 2. Multi-IRS Channel Vectors, Effective Channels, Rates, and Capacity -/

section MultiIrsChannels

/-- LoS channel vector from source `S` to source-side IRS `I₁` (`M₁` elements). -/
noncomputable def vecSI₁ (g : RelayGeometry) (p : ChannelParams) (angSI₁ : LinkAngles)
    {M₁ : ℕ} (s₁ : UpaPartition M₁) : Fin s₁.horiz × Fin s₁.vert → ℂ :=
  fun i ↦ losLinkMatrix p (sourcePos g) (sourceIrsPos g) angSI₁ s₁ UpaPartition.single
    i (⟨0, by simp⟩, ⟨0, by simp⟩)

theorem vecSI₁_def (g : RelayGeometry) (p : ChannelParams) (angSI₁ : LinkAngles)
    {M₁ : ℕ} (s₁ : UpaPartition M₁) :
    vecSI₁ g p angSI₁ s₁ =
      fun i ↦ losLinkMatrix p (sourcePos g) (sourceIrsPos g) angSI₁ s₁ UpaPartition.single
        i (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl

@[simp] theorem norm_vecSI₁ (g : RelayGeometry) (p : ChannelParams) (angSI₁ : LinkAngles)
    {M₁ : ℕ} (s₁ : UpaPartition M₁) (i : Fin s₁.horiz × Fin s₁.vert) :
    ‖vecSI₁ g p angSI₁ s₁ i‖ = p.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) := by
  rw [vecSI₁, norm_losLinkMatrix, dist_sourcePos_sourceIrsPos, norm_losLinkGain p g.altEndIrs_pos]

/-- Conjugated LoS channel vector from source-side IRS `I₁` to relay `R` (`M₁` elements). -/
noncomputable def vecI₁R (g : RelayGeometry) (p : ChannelParams) (angI₁R : LinkAngles)
    {M₁ : ℕ} (s₁ : UpaPartition M₁) : Fin s₁.horiz × Fin s₁.vert → ℂ :=
  fun i ↦ star (losLinkMatrix p (sourceIrsPos g) (relayPos g) angI₁R UpaPartition.single s₁
    (⟨0, by simp⟩, ⟨0, by simp⟩) i)

theorem vecI₁R_def (g : RelayGeometry) (p : ChannelParams) (angI₁R : LinkAngles)
    {M₁ : ℕ} (s₁ : UpaPartition M₁) :
    vecI₁R g p angI₁R s₁ =
      fun i ↦ star (losLinkMatrix p (sourceIrsPos g) (relayPos g) angI₁R UpaPartition.single s₁
        (⟨0, by simp⟩, ⟨0, by simp⟩) i) := rfl

@[simp] theorem norm_vecI₁R (g : RelayGeometry) (p : ChannelParams) (angI₁R : LinkAngles)
    {M₁ : ℕ} (s₁ : UpaPartition M₁) (i : Fin s₁.horiz × Fin s₁.vert) :
    ‖vecI₁R g p angI₁R s₁ i‖ =
      p.refGain ^ (1 / 2 : ℝ) / (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ) := by
  rw [vecI₁R, norm_star, norm_losLinkMatrix, dist_sourceIrsPos_relayPos,
    norm_losLinkGain_sqrt p (by positivity [g.halfDist_pos])]

/-- LoS channel vector from source `S` to relay-side IRS `I₂` (`M₂` elements). -/
noncomputable def vecSI₂ (g : RelayGeometry) (p : ChannelParams) (angSI₂ : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) : Fin s₂.horiz × Fin s₂.vert → ℂ :=
  fun j ↦ losLinkMatrix p (sourcePos g) (relayIrsPos g) angSI₂ s₂ UpaPartition.single
    j (⟨0, by simp⟩, ⟨0, by simp⟩)

theorem vecSI₂_def (g : RelayGeometry) (p : ChannelParams) (angSI₂ : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) :
    vecSI₂ g p angSI₂ s₂ =
      fun j ↦ losLinkMatrix p (sourcePos g) (relayIrsPos g) angSI₂ s₂ UpaPartition.single
        j (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl

@[simp] theorem norm_vecSI₂ (g : RelayGeometry) (p : ChannelParams) (angSI₂ : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) (j : Fin s₂.horiz × Fin s₂.vert) :
    ‖vecSI₂ g p angSI₂ s₂ j‖ =
      p.refGain ^ (1 / 2 : ℝ) / (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ) := by
  rw [vecSI₂, norm_losLinkMatrix, dist_sourcePos_relayIrsPos,
    norm_losLinkGain_sqrt p (by positivity [g.halfDist_pos])]

/-- Conjugated LoS channel vector from relay-side IRS `I₂` to relay `R` (`M₂` elements). -/
noncomputable def vecI₂R (g : RelayGeometry) (p : ChannelParams) (angI₂R : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) : Fin s₂.horiz × Fin s₂.vert → ℂ :=
  fun j ↦ star (losLinkMatrix p (relayIrsPos g) (relayPos g) angI₂R UpaPartition.single s₂
    (⟨0, by simp⟩, ⟨0, by simp⟩) j)

theorem vecI₂R_def (g : RelayGeometry) (p : ChannelParams) (angI₂R : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) :
    vecI₂R g p angI₂R s₂ =
      fun j ↦ star (losLinkMatrix p (relayIrsPos g) (relayPos g) angI₂R UpaPartition.single s₂
        (⟨0, by simp⟩, ⟨0, by simp⟩) j) := rfl

@[simp] theorem norm_vecI₂R (g : RelayGeometry) (p : ChannelParams) (angI₂R : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) (j : Fin s₂.horiz × Fin s₂.vert) :
    ‖vecI₂R g p angI₂R s₂ j‖ =
      p.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) := by
  rw [vecI₂R, norm_star, norm_losLinkMatrix, dist_relayIrsPos_relayPos,
    norm_losLinkGain p (altRelayIrs_pos g)]

/-- LoS channel vector from relay `R` to relay-side IRS `I₂` (`M₂` elements). -/
noncomputable def vecRI₂ (g : RelayGeometry) (p : ChannelParams) (angRI₂ : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) : Fin s₂.horiz × Fin s₂.vert → ℂ :=
  fun j ↦ losLinkMatrix p (relayPos g) (relayIrsPos g) angRI₂ s₂ UpaPartition.single
    j (⟨0, by simp⟩, ⟨0, by simp⟩)

theorem vecRI₂_def (g : RelayGeometry) (p : ChannelParams) (angRI₂ : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) :
    vecRI₂ g p angRI₂ s₂ =
      fun j ↦ losLinkMatrix p (relayPos g) (relayIrsPos g) angRI₂ s₂ UpaPartition.single
        j (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl

@[simp] theorem norm_vecRI₂ (g : RelayGeometry) (p : ChannelParams) (angRI₂ : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) (j : Fin s₂.horiz × Fin s₂.vert) :
    ‖vecRI₂ g p angRI₂ s₂ j‖ =
      p.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) := by
  rw [vecRI₂, norm_losLinkMatrix, dist_relayPos_relayIrsPos, norm_losLinkGain p (altRelayIrs_pos g)]

/-- Conjugated LoS channel vector from relay-side IRS `I₂` to destination `D` (`M₂` elements). -/
noncomputable def vecI₂D (g : RelayGeometry) (p : ChannelParams) (angI₂D : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) : Fin s₂.horiz × Fin s₂.vert → ℂ :=
  fun j ↦ star (losLinkMatrix p (relayIrsPos g) (destPos g) angI₂D UpaPartition.single s₂
    (⟨0, by simp⟩, ⟨0, by simp⟩) j)

theorem vecI₂D_def (g : RelayGeometry) (p : ChannelParams) (angI₂D : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) :
    vecI₂D g p angI₂D s₂ =
      fun j ↦ star (losLinkMatrix p (relayIrsPos g) (destPos g) angI₂D UpaPartition.single s₂
        (⟨0, by simp⟩, ⟨0, by simp⟩) j) := rfl

@[simp] theorem norm_vecI₂D (g : RelayGeometry) (p : ChannelParams) (angI₂D : LinkAngles)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) (j : Fin s₂.horiz × Fin s₂.vert) :
    ‖vecI₂D g p angI₂D s₂ j‖ =
      p.refGain ^ (1 / 2 : ℝ) / (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ) := by
  rw [vecI₂D, norm_star, norm_losLinkMatrix, dist_relayIrsPos_destPos,
    norm_losLinkGain_sqrt p (by positivity [g.halfDist_pos])]

/-- LoS channel vector from relay `R` to destination-side IRS `I₃` (`M₃` elements). -/
noncomputable def vecRI₃ (g : RelayGeometry) (p : ChannelParams) (angRI₃ : LinkAngles)
    {M₃ : ℕ} (s₃ : UpaPartition M₃) : Fin s₃.horiz × Fin s₃.vert → ℂ :=
  fun k ↦ losLinkMatrix p (relayPos g) (destIrsPos g) angRI₃ s₃ UpaPartition.single
    k (⟨0, by simp⟩, ⟨0, by simp⟩)

theorem vecRI₃_def (g : RelayGeometry) (p : ChannelParams) (angRI₃ : LinkAngles)
    {M₃ : ℕ} (s₃ : UpaPartition M₃) :
    vecRI₃ g p angRI₃ s₃ =
      fun k ↦ losLinkMatrix p (relayPos g) (destIrsPos g) angRI₃ s₃ UpaPartition.single
        k (⟨0, by simp⟩, ⟨0, by simp⟩) := rfl

@[simp] theorem norm_vecRI₃ (g : RelayGeometry) (p : ChannelParams) (angRI₃ : LinkAngles)
    {M₃ : ℕ} (s₃ : UpaPartition M₃) (k : Fin s₃.horiz × Fin s₃.vert) :
    ‖vecRI₃ g p angRI₃ s₃ k‖ =
      p.refGain ^ (1 / 2 : ℝ) / (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ) := by
  rw [vecRI₃, norm_losLinkMatrix, dist_relayPos_destIrsPos,
    norm_losLinkGain_sqrt p (by positivity [g.halfDist_pos])]

/-- Conjugated LoS channel vector from destination-side IRS `I₃` to destination `D` (`M₃`
elements). -/
noncomputable def vecI₃D (g : RelayGeometry) (p : ChannelParams) (angI₃D : LinkAngles)
    {M₃ : ℕ} (s₃ : UpaPartition M₃) : Fin s₃.horiz × Fin s₃.vert → ℂ :=
  fun k ↦ star (losLinkMatrix p (destIrsPos g) (destPos g) angI₃D UpaPartition.single s₃
    (⟨0, by simp⟩, ⟨0, by simp⟩) k)

theorem vecI₃D_def (g : RelayGeometry) (p : ChannelParams) (angI₃D : LinkAngles)
    {M₃ : ℕ} (s₃ : UpaPartition M₃) :
    vecI₃D g p angI₃D s₃ =
      fun k ↦ star (losLinkMatrix p (destIrsPos g) (destPos g) angI₃D UpaPartition.single s₃
        (⟨0, by simp⟩, ⟨0, by simp⟩) k) := rfl

@[simp] theorem norm_vecI₃D (g : RelayGeometry) (p : ChannelParams) (angI₃D : LinkAngles)
    {M₃ : ℕ} (s₃ : UpaPartition M₃) (k : Fin s₃.horiz × Fin s₃.vert) :
    ‖vecI₃D g p angI₃D s₃ k‖ = p.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) := by
  rw [vecI₃D, norm_star, norm_losLinkMatrix, dist_destIrsPos_destPos,
    norm_losLinkGain p g.altEndIrs_pos]

/-- Effective SISO channel $h^{\mathrm{(M)}}_{\mathrm{S,R}}$ from source `S` to relay `R`
(eq. `(12)`). -/
noncomputable def multiIrsChannelSR (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) : ℂ :=
  scalarLosGain p (sourcePos g) (relayPos g) +
    InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
      (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
      (vecSI₁ g p ang.angSI₁ s₁) Φ₁ Φ₂ +
    InformationTheory.singleReflectChannel 0 (vecI₁R g p ang.angI₁R s₁)
      (vecSI₁ g p ang.angSI₁ s₁) Φ₁ +
    InformationTheory.singleReflectChannel 0 (vecI₂R g p ang.angI₂R s₂)
      (vecSI₂ g p ang.angSI₂ s₂) Φ₂

theorem multiIrsChannelSR_def (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :
    multiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂ =
      scalarLosGain p (sourcePos g) (relayPos g) +
        InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
          (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
          (vecSI₁ g p ang.angSI₁ s₁) Φ₁ Φ₂ +
        InformationTheory.singleReflectChannel 0 (vecI₁R g p ang.angI₁R s₁)
          (vecSI₁ g p ang.angSI₁ s₁) Φ₁ +
        InformationTheory.singleReflectChannel 0 (vecI₂R g p ang.angI₂R s₂)
          (vecSI₂ g p ang.angSI₂ s₂) Φ₂ := rfl

/-- Effective SISO channel $h^{\mathrm{(M)}}_{\mathrm{R,D}}$ from relay `R` to destination `D`. -/
noncomputable def multiIrsChannelRD (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) : ℂ :=
  scalarLosGain p (relayPos g) (destPos g) +
    InformationTheory.doubleReflectChannel (vecI₃D g p ang.angI₃D s₃)
      (losLinkMatrix p (relayIrsPos g) (destIrsPos g) ang.angI₂I₃ s₃ s₂)
      (vecRI₂ g p ang.angRI₂ s₂) Φ₂ Φ₃ +
    InformationTheory.singleReflectChannel 0 (vecI₂D g p ang.angI₂D s₂)
      (vecRI₂ g p ang.angRI₂ s₂) Φ₂ +
    InformationTheory.singleReflectChannel 0 (vecI₃D g p ang.angI₃D s₃)
      (vecRI₃ g p ang.angRI₃ s₃) Φ₃

theorem multiIrsChannelRD_def (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) :
    multiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃ =
      scalarLosGain p (relayPos g) (destPos g) +
        InformationTheory.doubleReflectChannel (vecI₃D g p ang.angI₃D s₃)
          (losLinkMatrix p (relayIrsPos g) (destIrsPos g) ang.angI₂I₃ s₃ s₂)
          (vecRI₂ g p ang.angRI₂ s₂) Φ₂ Φ₃ +
        InformationTheory.singleReflectChannel 0 (vecI₂D g p ang.angI₂D s₂)
          (vecRI₂ g p ang.angRI₂ s₂) Φ₂ +
        InformationTheory.singleReflectChannel 0 (vecI₃D g p ang.angI₃D s₃)
          (vecRI₃ g p ang.angRI₃ s₃) Φ₃ := rfl

/-- Achievable rate $r^{\mathrm{(M)}}_{\mathrm{S,R}}$ in bps/Hz on the `S → R` hop (eq. `(13)`). -/
noncomputable def multiIrsRateSR (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatio p * ‖multiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂‖ ^ 2)

theorem multiIrsRateSR_def (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :
    multiIrsRateSR g p s₁ s₂ ang Φ₁ Φ₂ =
      Real.logb 2 (1 + snrRatio p * ‖multiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂‖ ^ 2) := rfl

/-- Achievable rate $r^{\mathrm{(M)}}_{\mathrm{R,D}}$ in bps/Hz on the `R → D` hop. -/
noncomputable def multiIrsRateRD (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) : ℝ :=
  Real.logb 2 (1 + snrRatio p * ‖multiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃‖ ^ 2)

theorem multiIrsRateRD_def (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) :
    multiIrsRateRD g p s₂ s₃ ang Φ₂ Φ₃ =
      Real.logb 2 (1 + snrRatio p * ‖multiIrsChannelRD g p s₂ s₃ ang Φ₂ Φ₃‖ ^ 2) := rfl

/-- End-to-end half-duplex DF relay capacity $C^{\mathrm{(M)}}$ under multi-IRS deployment
(eq. `(14)`). -/
noncomputable def multiIrsCapacity (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) : ℝ :=
  (1 / 2 : ℝ) * min
    (sSup ((fun q :
        Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
      multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))
    (sSup ((fun q :
        Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
        Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
      multiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
      {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))

theorem multiIrsCapacity_def (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD =
      (1 / 2 : ℝ) * min
        (sSup ((fun q :
            Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
            Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
          multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}))
        (sSup ((fun q :
            Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
            Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
          multiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2})) :=
  rfl

private lemma singleReflectChannel_star {m : Type} [Fintype m]
    (a b : m → ℂ) (Φ : Matrix m m ℂ) :
    InformationTheory.singleReflectChannel 0 (star a) (star b) Φ =
      InformationTheory.singleReflectChannel 0 b a Φ := by
  rw [InformationTheory.singleReflectChannel_def, InformationTheory.singleReflectChannel_def]
  congr 1; refine Finset.sum_congr rfl fun idx _ ↦ ?_; simp only [Pi.star_apply, star_star]; ring

/-- Mirror-symmetric channel identity between `R → D` and `S → R` under `ang.mirrorRD`. -/
theorem multiIrsChannelRD_mirrorRD (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :
    multiIrsChannelRD g p s₂ s₁ ang.mirrorRD Φ₂ Φ₁ =
      multiIrsChannelSR g p s₁ s₂ ang Φ₁ Φ₂ := by
  have hRI₂ : vecRI₂ g p ang.mirrorRD.angRI₂ s₂ = star (vecI₂R g p ang.angI₂R s₂) := by
    ext j; simp only [Pi.star_apply, vecRI₂, vecI₂R, star_star, losLinkMatrix_apply,
      dist_relayPos_relayIrsPos, dist_relayIrsPos_relayPos, MultiIrsLinkAnglesSR.mirrorRD,
      LinkAngles.mirror, upaResponse_single, star_one, mul_one]; rw [upaResponse_pi_sub]
  have hI₂D : vecI₂D g p ang.mirrorRD.angI₂D s₂ = star (vecSI₂ g p ang.angSI₂ s₂) := by
    ext j; simp only [Pi.star_apply, vecI₂D, vecSI₂, losLinkMatrix_apply,
      dist_relayIrsPos_destPos, dist_sourcePos_relayIrsPos, MultiIrsLinkAnglesSR.mirrorRD,
      LinkAngles.mirror, upaResponse_single, star_one, mul_one]; rw [upaResponse_pi_sub, star_star]
  have hRI₃ : vecRI₃ g p ang.mirrorRD.angRI₃ s₁ = star (vecI₁R g p ang.angI₁R s₁) := by
    ext i; simp only [Pi.star_apply, vecRI₃, vecI₁R, star_star, losLinkMatrix_apply,
      dist_relayPos_destIrsPos, dist_sourceIrsPos_relayPos, MultiIrsLinkAnglesSR.mirrorRD,
      LinkAngles.mirror, upaResponse_single, star_one, mul_one]; rw [upaResponse_pi_sub]
  have hI₃D : vecI₃D g p ang.mirrorRD.angI₃D s₁ = star (vecSI₁ g p ang.angSI₁ s₁) := by
    ext i; simp only [Pi.star_apply, vecI₃D, vecSI₁, losLinkMatrix_apply,
      dist_destIrsPos_destPos, dist_sourcePos_sourceIrsPos, MultiIrsLinkAnglesSR.mirrorRD,
      LinkAngles.mirror, upaResponse_single, star_one, mul_one]; rw [upaResponse_pi_sub, star_star]
  have hG : losLinkMatrix p (relayIrsPos g) (destIrsPos g) ang.mirrorRD.angI₂I₃ s₁ s₂ =
      (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)ᵀ := by
    ext i j; simp only [Matrix.transpose_apply, losLinkMatrix_apply, dist_relayIrsPos_destIrsPos,
      dist_sourceIrsPos_relayIrsPos, MultiIrsLinkAnglesSR.mirrorRD, LinkAngles.mirror,
      upaResponse_pi_sub, star_star]; ring
  have hg : scalarLosGain p (relayPos g) (destPos g) =
      scalarLosGain p (sourcePos g) (relayPos g) := by
    rw [scalarLosGain_def, scalarLosGain_def, dist_relayPos_destPos, dist_sourcePos_relayPos]
  rw [multiIrsChannelRD, multiIrsChannelSR, hRI₂, hI₂D, hRI₃, hI₃D, hG, hg]
  have hdr :
      InformationTheory.doubleReflectChannel (star (vecSI₁ g p ang.angSI₁ s₁))
          (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)ᵀ
          (star (vecI₂R g p ang.angI₂R s₂)) Φ₂ Φ₁ =
        InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
          (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
          (vecSI₁ g p ang.angSI₁ s₁) Φ₁ Φ₂ := by
    rw [InformationTheory.doubleReflectChannel_def, InformationTheory.doubleReflectChannel_def,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, star_star, Matrix.transpose_apply]; ring
  rw [hdr, singleReflectChannel_star, singleReflectChannel_star]; ring

/-- Mirror-symmetric hop-rate identity between `R → D` and `S → R` under `ang.mirrorRD`. -/
theorem multiIrsRateRD_mirrorRD (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :
    multiIrsRateRD g p s₂ s₁ ang.mirrorRD Φ₂ Φ₁ =
      multiIrsRateSR g p s₁ s₂ ang Φ₁ Φ₂ := by
  rw [multiIrsRateRD, multiIrsRateSR, multiIrsChannelRD_mirrorRD]

/-- Reduction of `multiIrsCapacity` to half the maximum `S → R` hop rate under mirror symmetry
`angRD = angSR.mirrorRD` when `M₁ = M₃` and `s₃ = hM ▸ s₁` (equality `(b)` of eq. `(14)`). -/
theorem multiIrsCapacity_eq_half_sSup_SR_of_mirror (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ M₃ : ℕ} (hM : M₁ = M₃)
    (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (hs : s₃ = hM ▸ s₁) (angSR : MultiIrsLinkAnglesSR) {angRD : MultiIrsLinkAnglesRD}
    (hang : angRD = angSR.mirrorRD) :
    multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD =
      (1 / 2 : ℝ) * sSup ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  subst hang; subst hM; cases hs; rw [multiIrsCapacity]
  have hset :
      ((fun q :
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ↦
        multiIrsRateRD g p s₂ s₁ angSR.mirrorRD q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
      ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
    ext x; constructor
    · rintro ⟨⟨Φ₂, Φ₁⟩, ⟨hΦ₂, hΦ₁⟩, rfl⟩
      exact ⟨(Φ₁, Φ₂), ⟨hΦ₁, hΦ₂⟩, (multiIrsRateRD_mirrorRD g p s₁ s₂ angSR Φ₁ Φ₂).symm⟩
    · rintro ⟨⟨Φ₁, Φ₂⟩, ⟨hΦ₁, hΦ₂⟩, rfl⟩
      exact ⟨(Φ₂, Φ₁), ⟨hΦ₂, hΦ₁⟩, multiIrsRateRD_mirrorRD g p s₁ s₂ angSR Φ₁ Φ₂⟩
  rw [hset, min_self]

/-- Variant of `multiIrsCapacity_eq_half_sSup_SR_of_mirror` parameterized by matching UPA
dimensions `s₃.horiz = s₁.horiz` and `s₃.vert = s₁.vert`. -/
theorem multiIrsCapacity_eq_half_sSup_SR_of_mirror_dims (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ M₃ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃)
    (hh : s₃.horiz = s₁.horiz) (hv : s₃.vert = s₁.vert)
    (angSR : MultiIrsLinkAnglesSR) {angRD : MultiIrsLinkAnglesRD}
    (hang : angRD = angSR.mirrorRD) :
    multiIrsCapacity g p M₁ M₂ M₃ s₁ s₂ s₃ angSR angRD =
      (1 / 2 : ℝ) * sSup ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) := by
  have hM : M₁ = M₃ := by rw [← s₁.horiz_mul_vert, ← s₃.horiz_mul_vert, hh, hv]
  subst hM
  exact multiIrsCapacity_eq_half_sSup_SR_of_mirror g p rfl s₁ s₂ s₃ (UpaPartition.ext hh hv)
    angSR hang

end MultiIrsChannels

/-! ### 3. Inter-IRS Rank-1 Decomposition and Cooperative Passive Beamforming -/

section CooperativeBeamforming

/-- First balanced outer-product factor `t₁` in $\boldsymbol{G}_{\mathrm{I_1, I_2}} =
\boldsymbol{t}_1 \boldsymbol{t}_2^H$ (eq. `(15)`). -/
noncomputable def interIrsFactor₁ (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesSR) {M₂ : ℕ} (s₂ : UpaPartition M₂) :
    Fin s₂.horiz × Fin s₂.vert → ℂ :=
  let g₁₂ := losLinkGain p (dist (sourceIrsPos g) (relayIrsPos g))
  let ζ : ℂ := ((Real.sqrt ‖g₁₂‖ : ℝ) : ℂ) *
    Complex.exp (((Complex.arg g₁₂ / 2 : ℝ) : ℂ) * Complex.I)
  fun j ↦ ζ * InformationTheory.upaResponse p.elemSpacing p.wavelength
    ang.angI₁I₂.azR ang.angI₁I₂.elR s₂.horiz s₂.vert j

theorem interIrsFactor₁_def (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesSR) {M₂ : ℕ} (s₂ : UpaPartition M₂) :
    interIrsFactor₁ g p ang s₂ =
      let g₁₂ := losLinkGain p (dist (sourceIrsPos g) (relayIrsPos g))
      let ζ : ℂ := ((Real.sqrt ‖g₁₂‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg g₁₂ / 2 : ℝ) : ℂ) * Complex.I)
      fun j ↦ ζ * InformationTheory.upaResponse p.elemSpacing p.wavelength
        ang.angI₁I₂.azR ang.angI₁I₂.elR s₂.horiz s₂.vert j := rfl

/-- Second balanced outer-product factor `t₂` in $\boldsymbol{G}_{\mathrm{I_1, I_2}} =
\boldsymbol{t}_1 \boldsymbol{t}_2^H$ (eq. `(15)`). -/
noncomputable def interIrsFactor₂ (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesSR) {M₁ : ℕ} (s₁ : UpaPartition M₁) :
    Fin s₁.horiz × Fin s₁.vert → ℂ :=
  let g₁₂ := losLinkGain p (dist (sourceIrsPos g) (relayIrsPos g))
  let ζ : ℂ := ((Real.sqrt ‖g₁₂‖ : ℝ) : ℂ) *
    Complex.exp (((Complex.arg g₁₂ / 2 : ℝ) : ℂ) * Complex.I)
  fun i ↦ star ζ * InformationTheory.upaResponse p.elemSpacing p.wavelength
    ang.angI₁I₂.azT ang.angI₁I₂.elT s₁.horiz s₁.vert i

theorem interIrsFactor₂_def (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesSR) {M₁ : ℕ} (s₁ : UpaPartition M₁) :
    interIrsFactor₂ g p ang s₁ =
      let g₁₂ := losLinkGain p (dist (sourceIrsPos g) (relayIrsPos g))
      let ζ : ℂ := ((Real.sqrt ‖g₁₂‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg g₁₂ / 2 : ℝ) : ℂ) * Complex.I)
      fun i ↦ star ζ * InformationTheory.upaResponse p.elemSpacing p.wavelength
        ang.angI₁I₂.azT ang.angI₁I₂.elT s₁.horiz s₁.vert i := rfl

@[simp] theorem norm_interIrsFactor₁ (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesSR) {M₂ : ℕ} (s₂ : UpaPartition M₂)
    (j : Fin s₂.horiz × Fin s₂.vert) :
    ‖interIrsFactor₁ g p ang s₂ j‖ =
      (p.refGain ^ (1 / 2 : ℝ) /
        dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [interIrsFactor₁]; dsimp only
  rw [norm_mul, InformationTheory.norm_upaResponse, mul_one, norm_balancedPhaseFactor,
    norm_losLinkGain p (dist_sourceIrsPos_relayIrsPos_pos g)]

@[simp] theorem norm_interIrsFactor₂ (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesSR) {M₁ : ℕ} (s₁ : UpaPartition M₁)
    (i : Fin s₁.horiz × Fin s₁.vert) :
    ‖interIrsFactor₂ g p ang s₁ i‖ =
      (p.refGain ^ (1 / 2 : ℝ) /
        dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [interIrsFactor₂]; dsimp only
  rw [norm_mul, norm_star, InformationTheory.norm_upaResponse, mul_one, norm_balancedPhaseFactor,
    norm_losLinkGain p (dist_sourceIrsPos_relayIrsPos_pos g)]

/-- Exact rank-1 outer-product factorization
$\boldsymbol{G}_{\mathrm{I_1, I_2}} = \boldsymbol{t}_1 \boldsymbol{t}_2^H$ (eq. `(15)`). -/
theorem losLinkMatrix_interIrs_eq_vecMulVec (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesSR) {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) :
    losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁ =
      Matrix.vecMulVec (interIrsFactor₁ g p ang s₂) (star (interIrsFactor₂ g p ang s₁)) := by
  rw [losLinkMatrix_def]
  exact InformationTheory.losChannelMatrix_eq_vecMulVec_balanced
    (losLinkGain p (dist (sourceIrsPos g) (relayIrsPos g)))
    p.elemSpacing p.wavelength ang.angI₁I₂.azR ang.angI₁I₂.elR
    ang.angI₁I₂.azT ang.angI₁I₂.elT s₂.horiz s₂.vert s₁.horiz s₁.vert

/-- Source literal cooperative passive beamforming matrix $\hat{\boldsymbol{\Phi}}_1$
(eq. `(17)`). -/
noncomputable def paperCoopPhase₁ (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ :=
  InformationTheory.phaseShiftDiag (fun i ↦
    Complex.arg (∑ j, star (interIrsFactor₁ g p ang s₂ j) * vecSI₂ g p ang.angSI₂ s₂ j) -
      Complex.arg (star (interIrsFactor₂ g p ang s₁ i)) -
      Complex.arg (vecSI₁ g p ang.angSI₁ s₁ i))

/-- Source literal cooperative passive beamforming matrix $\hat{\boldsymbol{\Phi}}_2$
(eq. `(18)`), using $\arg(\boldsymbol{t}_2^H \boldsymbol{g}_{\mathrm{I_1, R}})$. -/
noncomputable def paperCoopPhase₂ (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ :=
  InformationTheory.phaseShiftDiag (fun j ↦
    Complex.arg (∑ i, star (interIrsFactor₂ g p ang s₁ i) * vecI₁R g p ang.angI₁R s₁ i) -
      Complex.arg (star (vecI₂R g p ang.angI₂R s₂ j)) -
      Complex.arg (interIrsFactor₁ g p ang s₂ j))

/-- Phase-consistent cooperative passive beamforming matrix `coopPhase₁` on $\mathrm{I}_1$. -/
noncomputable def coopPhase₁ (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ :=
  InformationTheory.coopPhaseShift₁
    (interIrsFactor₁ g p ang s₂) (vecSI₂ g p ang.angSI₂ s₂)
    (interIrsFactor₂ g p ang s₁) (vecSI₁ g p ang.angSI₁ s₁)

theorem coopPhase₁_def (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    coopPhase₁ g p s₁ s₂ ang =
      InformationTheory.coopPhaseShift₁
        (interIrsFactor₁ g p ang s₂) (vecSI₂ g p ang.angSI₂ s₂)
        (interIrsFactor₂ g p ang s₁) (vecSI₁ g p ang.angSI₁ s₁) := rfl

/-- `coopPhase₁` agrees identically with `paperCoopPhase₁` (eq. `(17)`). -/
theorem coopPhase₁_eq_paperCoopPhase₁ (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    coopPhase₁ g p s₁ s₂ ang = paperCoopPhase₁ g p s₁ s₂ ang := by
  rw [coopPhase₁, paperCoopPhase₁]
  ext i k
  by_cases hik : i = k
  · subst hik
    rw [InformationTheory.coopPhaseShift₁_apply_self, InformationTheory.phaseShiftDiag_apply_self]
  · simp [hik]

@[simp] theorem isUnimodularDiag_coopPhase₁ (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    InformationTheory.IsUnimodularDiag (coopPhase₁ g p s₁ s₂ ang) :=
  InformationTheory.isUnimodularDiag_coopPhaseShift₁ _ _ _ _

/-- Phase-consistent cooperative passive beamforming matrix `coopPhase₂` on $\mathrm{I}_2$,
using $\arg(\boldsymbol{g}_{\mathrm{I_1, R}}^H \boldsymbol{t}_2)$. -/
noncomputable def coopPhase₂ (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ :=
  InformationTheory.coopPhaseShift₂
    (interIrsFactor₂ g p ang s₁) (vecI₁R g p ang.angI₁R s₁)
    (vecI₂R g p ang.angI₂R s₂) (interIrsFactor₁ g p ang s₂)

theorem coopPhase₂_def (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    coopPhase₂ g p s₁ s₂ ang =
      InformationTheory.coopPhaseShift₂
        (interIrsFactor₂ g p ang s₁) (vecI₁R g p ang.angI₁R s₁)
        (vecI₂R g p ang.angI₂R s₂) (interIrsFactor₁ g p ang s₂) := rfl

@[simp] theorem isUnimodularDiag_coopPhase₂ (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    InformationTheory.IsUnimodularDiag (coopPhase₂ g p s₁ s₂ ang) :=
  InformationTheory.isUnimodularDiag_coopPhaseShift₂ _ _ _ _

/-- Algebraic product identity for double-reflection constant-modulus gains across altitudes
`hA` and `hB` with `hB * hA = H₁ * H₂`. -/
theorem doubleReflect_constModulus_prod_alt (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) (hA hB : ℝ) (hhA : 0 ≤ hA) (hhB : 0 ≤ hB)
    (hAB : hB * hA = g.altRelayIrs * g.altEndIrs) :
    (M₂ : ℝ) * (M₁ : ℝ) *
        (p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ)) *
        (p.refGain ^ (1 / 2 : ℝ) /
          dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (p.refGain ^ (1 / 2 : ℝ) /
          dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ)) =
      (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ)) := by
  set d₁₂ := dist (sourceIrsPos g) (relayIrsPos g)
  have hd₁₂ : 0 < d₁₂ := dist_sourceIrsPos_relayIrsPos_pos g
  have hs : (p.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
      (p.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) =
      p.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.pathLossExp / 2 : ℝ) :=
    rpow_half_mul_rpow_half (by positivity [p.refGain_pos, hd₁₂])
  have hnum := rpow_three_halves_eq p.refGain_pos.le
  have hden : hB ^ (p.pathLossExp / 2 : ℝ) * d₁₂ ^ (p.pathLossExp / 2 : ℝ) *
      hA ^ (p.pathLossExp / 2 : ℝ) =
      (g.altRelayIrs * g.altEndIrs * d₁₂) ^ (p.pathLossExp / 2 : ℝ) := by
    rw [← hAB, Real.mul_rpow (mul_nonneg hhB hhA) hd₁₂.le, Real.mul_rpow hhB hhA]; ring
  rw [show (M₂ : ℝ) * (M₁ : ℝ) * (p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ)) *
      (p.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
      (p.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
      (p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ)) =
    (M₁ : ℝ) * (M₂ : ℝ) * (p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ)) *
      ((p.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) *
       (p.refGain ^ (1 / 2 : ℝ) / d₁₂ ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ)) *
      (p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ)) from by ring,
    hs, ← hnum, ← hden]
  ring

/-- Global optimality of `(coopPhase₁, coopPhase₂)` for the double-reflection channel modulus
over all unimodular diagonal reflection matrices `(Φ₁, Φ₂)` (eq. `(16)`). -/
theorem norm_doubleReflect_le_coop (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR)
    {Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ}
    {Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ}
    (hΦ₁ : InformationTheory.IsUnimodularDiag Φ₁)
    (hΦ₂ : InformationTheory.IsUnimodularDiag Φ₂) :
    ‖InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
        (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
        (vecSI₁ g p ang.angSI₁ s₁) Φ₁ Φ₂‖ ≤
      ‖InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
        (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
        (vecSI₁ g p ang.angSI₁ s₁)
        (coopPhase₁ g p s₁ s₂ ang) (coopPhase₂ g p s₁ s₂ ang)‖ := by
  rw [losLinkMatrix_interIrs_eq_vecMulVec, coopPhase₁, coopPhase₂]
  exact InformationTheory.norm_doubleReflectChannel_le_coop
    (vecI₂R g p ang.angI₂R s₂) (interIrsFactor₁ g p ang s₂) (vecSI₂ g p ang.angSI₂ s₂)
    (interIrsFactor₂ g p ang s₁) (vecSI₁ g p ang.angSI₁ s₁) (vecI₁R g p ang.angI₁R s₁)
    hΦ₁ hΦ₂

/-- Closed-form modulus of the double-reflection channel at `(coopPhase₁, coopPhase₂)`. -/
@[simp] theorem norm_doubleReflect_coop_eq (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    ‖InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
        (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
        (vecSI₁ g p ang.angSI₁ s₁)
        (coopPhase₁ g p s₁ s₂ ang) (coopPhase₂ g p s₁ s₂ ang)‖ =
      (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ)) := by
  rw [losLinkMatrix_interIrs_eq_vecMulVec, coopPhase₁, coopPhase₂,
    InformationTheory.norm_doubleReflectChannel_coop]
  simp only [norm_vecI₂R, norm_interIrsFactor₁, norm_interIrsFactor₂, norm_vecSI₁,
    Finset.sum_const, Finset.card_univ, UpaPartition.card_prod_eq, nsmul_eq_mul]
  convert doubleReflect_constModulus_prod_alt g p M₁ M₂ g.altEndIrs g.altRelayIrs
    g.altEndIrs_pos.le (altRelayIrs_pos g).le rfl using 1
  ring

/-- The literal source pair `(paperCoopPhase₁, paperCoopPhase₂)` also attains the maximum
double-reflection modulus (even though `paperCoopPhase₂` does not align `h_sr1`). -/
theorem norm_doubleReflect_paperCoop_eq (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    ‖InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
        (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
        (vecSI₁ g p ang.angSI₁ s₁)
        (paperCoopPhase₁ g p s₁ s₂ ang) (paperCoopPhase₂ g p s₁ s₂ ang)‖ =
      (M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ)) := by
  rw [losLinkMatrix_interIrs_eq_vecMulVec,
    InformationTheory.doubleReflectChannel_rankOne_eq_singleReflect, norm_mul]
  have hsmul : ∀ (m : Type) [Fintype m] (c : ℂ) (gR gT : m → ℂ) (Φ : Matrix m m ℂ),
      InformationTheory.singleReflectChannel 0 gR gT (c • Φ) =
        c * InformationTheory.singleReflectChannel 0 gR gT Φ := by
    intro m _ c gR gT Φ
    simp only [InformationTheory.singleReflectChannel_def, zero_add, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_; ring
  rw [paperCoopPhase₁, paperCoopPhase₂, phaseShiftDiag_sub_eq_smul_opt,
    phaseShiftDiag_sub_eq_smul_opt, hsmul _ _, hsmul _ _, norm_mul, norm_mul,
    Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal, one_mul, one_mul,
    InformationTheory.norm_singleReflectChannel_optSingleReflectPhase,
    InformationTheory.norm_singleReflectChannel_optSingleReflectPhase,
    norm_zero, zero_add, zero_add]
  simp only [norm_vecI₂R, norm_interIrsFactor₁, norm_interIrsFactor₂, norm_vecSI₁,
    Finset.sum_const, Finset.card_univ, UpaPartition.card_prod_eq, nsmul_eq_mul]
  convert doubleReflect_constModulus_prod_alt g p M₁ M₂ g.altEndIrs g.altRelayIrs
    g.altEndIrs_pos.le (altRelayIrs_pos g).le rfl using 1
  ring

/-- Simultaneous phase alignment and constructive superposition of the double-reflection and both
single-reflection channels at `(coopPhase₁, coopPhase₂)` (step `(d)` of eq. `(20)`). -/
theorem norm_multiIrsSuperposition_coop_eq (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    ‖InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
        (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
        (vecSI₁ g p ang.angSI₁ s₁)
        (coopPhase₁ g p s₁ s₂ ang) (coopPhase₂ g p s₁ s₂ ang) +
      InformationTheory.singleReflectChannel 0 (vecI₁R g p ang.angI₁R s₁)
        (vecSI₁ g p ang.angSI₁ s₁) (coopPhase₁ g p s₁ s₂ ang) +
      InformationTheory.singleReflectChannel 0 (vecI₂R g p ang.angI₂R s₂)
        (vecSI₂ g p ang.angSI₂ s₂) (coopPhase₂ g p s₁ s₂ ang)‖ =
      ‖InformationTheory.doubleReflectChannel (vecI₂R g p ang.angI₂R s₂)
          (losLinkMatrix p (sourceIrsPos g) (relayIrsPos g) ang.angI₁I₂ s₂ s₁)
          (vecSI₁ g p ang.angSI₁ s₁)
          (coopPhase₁ g p s₁ s₂ ang) (coopPhase₂ g p s₁ s₂ ang)‖ +
        ‖InformationTheory.singleReflectChannel 0 (vecI₁R g p ang.angI₁R s₁)
          (vecSI₁ g p ang.angSI₁ s₁) (coopPhase₁ g p s₁ s₂ ang)‖ +
        ‖InformationTheory.singleReflectChannel 0 (vecI₂R g p ang.angI₂R s₂)
          (vecSI₂ g p ang.angSI₂ s₂) (coopPhase₂ g p s₁ s₂ ang)‖ := by
  have hc₁ : 0 < (p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos p.refGain_pos _)
      (Real.rpow_pos_of_pos (dist_sourceIrsPos_relayIrsPos_pos g) _)) _
  rw [losLinkMatrix_interIrs_eq_vecMulVec, coopPhase₁, coopPhase₂]
  exact InformationTheory.norm_coop_superposition_eq
    (vecI₂R g p ang.angI₂R s₂) (interIrsFactor₁ g p ang s₂) (vecSI₂ g p ang.angSI₂ s₂)
    (interIrsFactor₂ g p ang s₁) (vecSI₁ g p ang.angSI₁ s₁) (vecI₁R g p ang.angI₁R s₁)
    (p.refGain ^ (1 / 2 : ℝ) / g.altEndIrs ^ (p.pathLossExp / 2 : ℝ))
    ((p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))
    ((p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))
    (p.refGain ^ (1 / 2 : ℝ) / g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ))
    hc₁ hc₁ (norm_vecSI₁ g p ang.angSI₁ s₁) (norm_interIrsFactor₂ g p ang s₁)
    (norm_interIrsFactor₁ g p ang s₂) (norm_vecI₂R g p ang.angI₂R s₂)

/-- First balanced outer-product factor for the `R → D` inter-IRS link `I₂ → I₃`. -/
noncomputable def interIrsRDFactor₁ (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesRD) {M₃ : ℕ} (s₃ : UpaPartition M₃) :
    Fin s₃.horiz × Fin s₃.vert → ℂ :=
  let g₂₃ := losLinkGain p (dist (relayIrsPos g) (destIrsPos g))
  let ζ : ℂ := ((Real.sqrt ‖g₂₃‖ : ℝ) : ℂ) *
    Complex.exp (((Complex.arg g₂₃ / 2 : ℝ) : ℂ) * Complex.I)
  fun k ↦ ζ * InformationTheory.upaResponse p.elemSpacing p.wavelength
    ang.angI₂I₃.azR ang.angI₂I₃.elR s₃.horiz s₃.vert k

theorem interIrsRDFactor₁_def (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesRD) {M₃ : ℕ} (s₃ : UpaPartition M₃) :
    interIrsRDFactor₁ g p ang s₃ =
      let g₂₃ := losLinkGain p (dist (relayIrsPos g) (destIrsPos g))
      let ζ : ℂ := ((Real.sqrt ‖g₂₃‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg g₂₃ / 2 : ℝ) : ℂ) * Complex.I)
      fun k ↦ ζ * InformationTheory.upaResponse p.elemSpacing p.wavelength
        ang.angI₂I₃.azR ang.angI₂I₃.elR s₃.horiz s₃.vert k := rfl

/-- Second balanced outer-product factor for the `R → D` inter-IRS link `I₂ → I₃`. -/
noncomputable def interIrsRDFactor₂ (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesRD) {M₂ : ℕ} (s₂ : UpaPartition M₂) :
    Fin s₂.horiz × Fin s₂.vert → ℂ :=
  let g₂₃ := losLinkGain p (dist (relayIrsPos g) (destIrsPos g))
  let ζ : ℂ := ((Real.sqrt ‖g₂₃‖ : ℝ) : ℂ) *
    Complex.exp (((Complex.arg g₂₃ / 2 : ℝ) : ℂ) * Complex.I)
  fun j ↦ star ζ * InformationTheory.upaResponse p.elemSpacing p.wavelength
    ang.angI₂I₃.azT ang.angI₂I₃.elT s₂.horiz s₂.vert j

theorem interIrsRDFactor₂_def (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesRD) {M₂ : ℕ} (s₂ : UpaPartition M₂) :
    interIrsRDFactor₂ g p ang s₂ =
      let g₂₃ := losLinkGain p (dist (relayIrsPos g) (destIrsPos g))
      let ζ : ℂ := ((Real.sqrt ‖g₂₃‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg g₂₃ / 2 : ℝ) : ℂ) * Complex.I)
      fun j ↦ star ζ * InformationTheory.upaResponse p.elemSpacing p.wavelength
        ang.angI₂I₃.azT ang.angI₂I₃.elT s₂.horiz s₂.vert j := rfl

@[simp] theorem norm_interIrsRDFactor₁ (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesRD) {M₃ : ℕ} (s₃ : UpaPartition M₃)
    (k : Fin s₃.horiz × Fin s₃.vert) :
    ‖interIrsRDFactor₁ g p ang s₃ k‖ =
      (p.refGain ^ (1 / 2 : ℝ) /
        dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [interIrsRDFactor₁]; dsimp only
  rw [norm_mul, InformationTheory.norm_upaResponse, mul_one, norm_balancedPhaseFactor,
    dist_relayIrsPos_destIrsPos, ← dist_sourceIrsPos_relayIrsPos,
    norm_losLinkGain p (dist_sourceIrsPos_relayIrsPos_pos g)]

@[simp] theorem norm_interIrsRDFactor₂ (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesRD) {M₂ : ℕ} (s₂ : UpaPartition M₂)
    (j : Fin s₂.horiz × Fin s₂.vert) :
    ‖interIrsRDFactor₂ g p ang s₂ j‖ =
      (p.refGain ^ (1 / 2 : ℝ) /
        dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [interIrsRDFactor₂]; dsimp only
  rw [norm_mul, norm_star, InformationTheory.norm_upaResponse, mul_one, norm_balancedPhaseFactor,
    dist_relayIrsPos_destIrsPos, ← dist_sourceIrsPos_relayIrsPos,
    norm_losLinkGain p (dist_sourceIrsPos_relayIrsPos_pos g)]

/-- Rank-1 outer-product factorization of the `R → D` inter-IRS link `I₂ → I₃`. -/
theorem losLinkMatrix_interIrsRD_eq_vecMulVec (g : RelayGeometry) (p : ChannelParams)
    (ang : MultiIrsLinkAnglesRD) {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) :
    losLinkMatrix p (relayIrsPos g) (destIrsPos g) ang.angI₂I₃ s₃ s₂ =
      Matrix.vecMulVec (interIrsRDFactor₁ g p ang s₃) (star (interIrsRDFactor₂ g p ang s₂)) := by
  rw [losLinkMatrix_def]
  exact InformationTheory.losChannelMatrix_eq_vecMulVec_balanced
    (losLinkGain p (dist (relayIrsPos g) (destIrsPos g)))
    p.elemSpacing p.wavelength ang.angI₂I₃.azR ang.angI₂I₃.elR
    ang.angI₂I₃.azT ang.angI₂I₃.elT s₃.horiz s₃.vert s₂.horiz s₂.vert

/-- Phase-consistent cooperative passive beamforming matrix `coopPhaseRD₂` on $\mathrm{I}_2$
for the `R → D` slot. -/
noncomputable def coopPhaseRD₂ (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD) :
    Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ :=
  InformationTheory.coopPhaseShift₁
    (interIrsRDFactor₁ g p ang s₃) (vecRI₃ g p ang.angRI₃ s₃)
    (interIrsRDFactor₂ g p ang s₂) (vecRI₂ g p ang.angRI₂ s₂)

theorem coopPhaseRD₂_def (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD) :
    coopPhaseRD₂ g p s₂ s₃ ang =
      InformationTheory.coopPhaseShift₁
        (interIrsRDFactor₁ g p ang s₃) (vecRI₃ g p ang.angRI₃ s₃)
        (interIrsRDFactor₂ g p ang s₂) (vecRI₂ g p ang.angRI₂ s₂) := rfl

/-- Phase-consistent cooperative passive beamforming matrix `coopPhaseRD₃` on $\mathrm{I}_3$
for the `R → D` slot. -/
noncomputable def coopPhaseRD₃ (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD) :
    Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ :=
  InformationTheory.coopPhaseShift₂
    (interIrsRDFactor₂ g p ang s₂) (vecI₂D g p ang.angI₂D s₂)
    (vecI₃D g p ang.angI₃D s₃) (interIrsRDFactor₁ g p ang s₃)

theorem coopPhaseRD₃_def (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD) :
    coopPhaseRD₃ g p s₂ s₃ ang =
      InformationTheory.coopPhaseShift₂
        (interIrsRDFactor₂ g p ang s₂) (vecI₂D g p ang.angI₂D s₂)
        (vecI₃D g p ang.angI₃D s₃) (interIrsRDFactor₁ g p ang s₃) := rfl

/-- Closed-form constructive channel gain lower bound (eq. `(20)`):
$\max\bigl(\frac{M_1 M_2 \beta_0^{3/2}}{(H_1 H_2 D_{\mathrm{I_1, I_2}})^{\alpha/2}} -
\frac{\beta_0^{1/2}}{L^{\alpha/2}},\, 0\bigr)$. -/
noncomputable def multiIrsLowChannelGain (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : ℝ :=
  max
    ((M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ)) -
      p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ))
    0

theorem multiIrsLowChannelGain_def (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) :
    multiIrsLowChannelGain g p M₁ M₂ =
      max
        ((M₁ : ℝ) * (M₂ : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
            ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
              (p.pathLossExp / 2 : ℝ)) -
          p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ))
        0 := rfl

@[simp] theorem multiIrsLowChannelGain_nonneg (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₂ : ℕ) : 0 ≤ multiIrsLowChannelGain g p M₁ M₂ := le_max_right _ _

private lemma norm_coop_channel_gain_ge {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    (g₀ : ℂ) (gR₂ t₁ gT₂ : m₂ → ℂ) (t₂ gT₁ gR₁ : m₁ → ℂ)
    (g : RelayGeometry) (p : ChannelParams) (M₁ M₂ : ℕ) (hA hB : ℝ)
    (hhA : 0 ≤ hA) (hhB : 0 ≤ hB) (hc₁ : Fintype.card m₁ = M₁) (hc₂ : Fintype.card m₂ = M₂)
    (hg₀ : ‖g₀‖ = p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ))
    (hgT₁ : ∀ i, ‖gT₁ i‖ = p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ))
    (ht₂ : ∀ i, ‖t₂ i‖ = (p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))
    (ht₁ : ∀ j, ‖t₁ j‖ = (p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))
    (hgR₂ : ∀ j, ‖gR₂ j‖ = p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ))
    (hAB : hB * hA = g.altRelayIrs * g.altEndIrs) :
    multiIrsLowChannelGain g p M₁ M₂ ≤
      ‖g₀ + InformationTheory.doubleReflectChannel gR₂ (Matrix.vecMulVec t₁ (star t₂)) gT₁
          (InformationTheory.coopPhaseShift₁ t₁ gT₂ t₂ gT₁)
          (InformationTheory.coopPhaseShift₂ t₂ gR₁ gR₂ t₁) +
        InformationTheory.singleReflectChannel 0 gR₁ gT₁
          (InformationTheory.coopPhaseShift₁ t₁ gT₂ t₂ gT₁) +
        InformationTheory.singleReflectChannel 0 gR₂ gT₂
          (InformationTheory.coopPhaseShift₂ t₂ gR₁ gR₂ t₁)‖ := by
  have hspos : 0 < (p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos p.refGain_pos _)
      (Real.rpow_pos_of_pos (dist_sourceIrsPos_relayIrsPos_pos g) _)) _
  have hge := InformationTheory.norm_coop_totalChannel_constModulus_ge
    g₀ gR₂ t₁ gT₂ t₂ gT₁ gR₁
    (p.refGain ^ (1 / 2 : ℝ) / hA ^ (p.pathLossExp / 2 : ℝ))
    ((p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))
    ((p.refGain ^ (1 / 2 : ℝ) /
      dist (sourceIrsPos g) (relayIrsPos g) ^ (p.pathLossExp / 2 : ℝ)) ^ (1 / 2 : ℝ))
    (p.refGain ^ (1 / 2 : ℝ) / hB ^ (p.pathLossExp / 2 : ℝ))
    hspos hspos hgT₁ ht₂ ht₁ hgR₂
  rw [hc₁, hc₂, hg₀, doubleReflect_constModulus_prod_alt g p M₁ M₂ hA hB hhA hhB hAB] at hge
  exact hge

/-- Constructive channel modulus lower bound on the `S → R` hop at `(coopPhase₁, coopPhase₂)`
(eq. `(20)`). -/
theorem norm_multiIrsChannelSR_coop_ge (g : RelayGeometry) (p : ChannelParams)
    {M₁ M₂ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) (ang : MultiIrsLinkAnglesSR) :
    multiIrsLowChannelGain g p M₁ M₂ ≤
      ‖multiIrsChannelSR g p s₁ s₂ ang
        (coopPhase₁ g p s₁ s₂ ang) (coopPhase₂ g p s₁ s₂ ang)‖ := by
  rw [multiIrsChannelSR, losLinkMatrix_interIrs_eq_vecMulVec, coopPhase₁, coopPhase₂]
  exact norm_coop_channel_gain_ge
    (scalarLosGain p (sourcePos g) (relayPos g))
    (vecI₂R g p ang.angI₂R s₂) (interIrsFactor₁ g p ang s₂) (vecSI₂ g p ang.angSI₂ s₂)
    (interIrsFactor₂ g p ang s₁) (vecSI₁ g p ang.angSI₁ s₁) (vecI₁R g p ang.angI₁R s₁)
    g p M₁ M₂ g.altEndIrs g.altRelayIrs
    g.altEndIrs_pos.le (altRelayIrs_pos g).le s₁.card_prod_eq s₂.card_prod_eq
    (by rw [scalarLosGain_def, dist_sourcePos_relayPos, norm_losLinkGain p g.halfDist_pos])
    (norm_vecSI₁ g p ang.angSI₁ s₁) (norm_interIrsFactor₂ g p ang s₁)
    (norm_interIrsFactor₁ g p ang s₂) (norm_vecI₂R g p ang.angI₂R s₂) rfl

/-- Constructive channel modulus lower bound on the `R → D` hop at
`(coopPhaseRD₂, coopPhaseRD₃)`. -/
theorem norm_multiIrsChannelRD_coop_ge (g : RelayGeometry) (p : ChannelParams)
    {M₂ M₃ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition M₃) (ang : MultiIrsLinkAnglesRD) :
    multiIrsLowChannelGain g p M₃ M₂ ≤
      ‖multiIrsChannelRD g p s₂ s₃ ang
        (coopPhaseRD₂ g p s₂ s₃ ang) (coopPhaseRD₃ g p s₂ s₃ ang)‖ := by
  rw [multiIrsChannelRD, losLinkMatrix_interIrsRD_eq_vecMulVec, coopPhaseRD₂, coopPhaseRD₃]
  have hge := norm_coop_channel_gain_ge
    (scalarLosGain p (relayPos g) (destPos g))
    (vecI₃D g p ang.angI₃D s₃) (interIrsRDFactor₁ g p ang s₃) (vecRI₃ g p ang.angRI₃ s₃)
    (interIrsRDFactor₂ g p ang s₂) (vecRI₂ g p ang.angRI₂ s₂) (vecI₂D g p ang.angI₂D s₂)
    g p M₂ M₃ g.altRelayIrs g.altEndIrs
    (altRelayIrs_pos g).le g.altEndIrs_pos.le s₂.card_prod_eq s₃.card_prod_eq
    (by rw [scalarLosGain_def, dist_relayPos_destPos, norm_losLinkGain p g.halfDist_pos])
    (norm_vecRI₂ g p ang.angRI₂ s₂) (norm_interIrsRDFactor₂ g p ang s₂)
    (norm_interIrsRDFactor₁ g p ang s₃) (norm_vecI₃D g p ang.angI₃D s₃) (mul_comm _ _)
  rw [multiIrsLowChannelGain, mul_comm (M₃ : ℝ) (M₂ : ℝ)]
  exact hge

end CooperativeBeamforming

/-! ### 4. Counterexamples to Eq. (18) and Eq. (20) -/

section Erratum1Counterexample

/-- Channel parameter configuration (`P = 1`, `σ² = 1`, `β₀ = 1`, `α = 2`, `λ = 4`, `d_I = 1`)
paired with `pythagoreanGeometry` (`D_{I₁, I₂} = 100 = 25λ`, `D_{I₁, R} = 61 = 15λ + λ/4`)
to witness the conjugate inner-product sign discrepancy in eq. `(18)` and eq. `(20)`. -/
def erratum1ChannelParams : ChannelParams where
  txPower := 1
  noisePower := 1
  refGain := 1
  pathLossExp := 2
  wavelength := 4
  elemSpacing := 1
  txPower_pos := by norm_num
  noisePower_pos := by norm_num
  refGain_pos := by norm_num
  pathLossExp_pos := by norm_num
  wavelength_pos := by norm_num
  elemSpacing_pos := by norm_num

private lemma exp_neg_I_mul_pi_div_two_mul_four_nat (n : ℕ) :
    Complex.exp (-Complex.I * ((Real.pi / 2 * ((4 * n : ℕ) : ℝ) : ℝ) : ℂ)) = 1 := by
  have h : -Complex.I * ((Real.pi / 2 * ((4 * n : ℕ) : ℝ) : ℝ) : ℂ) =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp_neg_I_mul_pi_div_two_mul_four_add_one (n : ℕ) :
    Complex.exp (-Complex.I * ((Real.pi / 2 * ((4 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) = -Complex.I := by
  have h : -Complex.I * ((Real.pi / 2 * ((4 * n + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      -(Real.pi / 2 * Complex.I) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma exp_neg_I_mul_pi_div_two_mul_four_add_three (n : ℕ) :
    Complex.exp (-Complex.I * ((Real.pi / 2 * ((4 * n + 3 : ℕ) : ℝ) : ℝ) : ℂ)) = Complex.I := by
  let k : ℤ := -((n + 1 : ℕ) : ℤ)
  have h : -Complex.I * ((Real.pi / 2 * ((4 * n + 3 : ℕ) : ℝ) : ℝ) : ℂ) =
      (Real.pi / 2 * Complex.I) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [k]; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_div_two_mul_I]

private lemma erratum1_losLinkGain_nat (d : ℕ) :
    losLinkGain erratum1ChannelParams d =
      Complex.exp (-Complex.I * ((Real.pi / 2 * (d : ℝ) : ℝ) : ℂ)) / (d : ℂ) := by
  rw [losLinkGain_def]
  have href : ((erratum1ChannelParams.refGain ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    simp [erratum1ChannelParams]
  have hden : (((d : ℝ) ^ (erratum1ChannelParams.pathLossExp / 2 : ℝ) : ℝ) : ℂ) = (d : ℂ) := by
    rw [show erratum1ChannelParams.pathLossExp = 2 from rfl,
      show (2 : ℝ) / 2 = 1 from by norm_num, Real.rpow_one]
    simp
  have hphase : 2 * Real.pi / erratum1ChannelParams.wavelength * (d : ℝ) =
      Real.pi / 2 * (d : ℝ) := by
    have hw : erratum1ChannelParams.wavelength = 4 := rfl
    rw [hw]; ring
  rw [href, one_mul, hden, hphase]

private lemma erratum1_gains :
    losLinkGain erratum1ChannelParams (dist (sourcePos pythagoreanGeometry)
      (relayPos pythagoreanGeometry)) = (1 / 60 : ℂ) ∧
    losLinkGain erratum1ChannelParams (dist (sourceIrsPos pythagoreanGeometry)
      (relayIrsPos pythagoreanGeometry)) = (1 / 100 : ℂ) ∧
    losLinkGain erratum1ChannelParams (dist (sourcePos pythagoreanGeometry)
      (sourceIrsPos pythagoreanGeometry)) = Complex.I / 11 ∧
    losLinkGain erratum1ChannelParams (dist (sourceIrsPos pythagoreanGeometry)
      (relayPos pythagoreanGeometry)) = -Complex.I / 61 ∧
    losLinkGain erratum1ChannelParams (dist (sourcePos pythagoreanGeometry)
      (relayIrsPos pythagoreanGeometry)) = -Complex.I / 109 ∧
    losLinkGain erratum1ChannelParams (dist (relayIrsPos pythagoreanGeometry)
      (relayPos pythagoreanGeometry)) = Complex.I / 91 := by
  obtain ⟨h60, h109, h91, h11, h61, h100⟩ := pythagoreanGeometry_distances
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h60, show (60 : ℝ) = ((4 * 15 : ℕ) : ℝ) by norm_num,
      erratum1_losLinkGain_nat, exp_neg_I_mul_pi_div_two_mul_four_nat]
    push_cast; ring
  · rw [h100, show (100 : ℝ) = ((4 * 25 : ℕ) : ℝ) by norm_num,
      erratum1_losLinkGain_nat, exp_neg_I_mul_pi_div_two_mul_four_nat]
    push_cast; ring
  · rw [h11, show (11 : ℝ) = ((4 * 2 + 3 : ℕ) : ℝ) by norm_num,
      erratum1_losLinkGain_nat, exp_neg_I_mul_pi_div_two_mul_four_add_three]
    push_cast; ring
  · rw [h61, show (61 : ℝ) = ((4 * 15 + 1 : ℕ) : ℝ) by norm_num,
      erratum1_losLinkGain_nat, exp_neg_I_mul_pi_div_two_mul_four_add_one]
    push_cast; ring
  · rw [h109, show (109 : ℝ) = ((4 * 27 + 1 : ℕ) : ℝ) by norm_num,
      erratum1_losLinkGain_nat, exp_neg_I_mul_pi_div_two_mul_four_add_one]
    push_cast; ring
  · rw [h91, show (91 : ℝ) = ((4 * 22 + 3 : ℕ) : ℝ) by norm_num,
      erratum1_losLinkGain_nat, exp_neg_I_mul_pi_div_two_mul_four_add_three]
    push_cast; ring

private lemma erratum1_paperCoop_eval {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (s₁ : UpaPartition M₁) (s₂ : UpaPartition M₂) :
    let Φ₁ := paperCoopPhase₁ pythagoreanGeometry erratum1ChannelParams
      s₁ s₂ MultiIrsLinkAnglesSR.broadside
    let Φ₂ := paperCoopPhase₂ pythagoreanGeometry erratum1ChannelParams
      s₁ s₂ MultiIrsLinkAnglesSR.broadside
    InformationTheory.doubleReflectChannel
        (vecI₂R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside s₂)
        (losLinkMatrix erratum1ChannelParams (sourceIrsPos pythagoreanGeometry)
          (relayIrsPos pythagoreanGeometry) LinkAngles.broadside s₂ s₁)
        (vecSI₁ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside s₁) Φ₁ Φ₂ =
      (((M₁ : ℝ) * (M₂ : ℝ) / 100100 : ℝ) : ℂ) ∧
    InformationTheory.singleReflectChannel 0
        (vecI₁R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside s₁)
        (vecSI₁ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside s₁) Φ₁ =
      ((-(M₁ : ℝ) / 671 : ℝ) : ℂ) ∧
    InformationTheory.singleReflectChannel 0
        (vecI₂R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside s₂)
        (vecSI₂ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside s₂) Φ₂ =
      (((M₂ : ℝ) / 9919 : ℝ) : ℂ) := by
  obtain ⟨_, hg100, hg11, hg61, hg109, hg91⟩ := erratum1_gains
  have hvSI₁ : ∀ i, vecSI₁ pythagoreanGeometry erratum1ChannelParams
      LinkAngles.broadside s₁ i = Complex.I / 11 := by
    intro i
    rw [vecSI₁, losLinkMatrix_apply, LinkAngles.broadside_azR, LinkAngles.broadside_elR,
      LinkAngles.broadside_azT, LinkAngles.broadside_elT, upaResponse_broadside,
      upaResponse_broadside, hg11]
    simp
  have hvI₁R : ∀ i, vecI₁R pythagoreanGeometry erratum1ChannelParams
      LinkAngles.broadside s₁ i = Complex.I / 61 := by
    intro i
    rw [vecI₁R, losLinkMatrix_apply, LinkAngles.broadside_azR, LinkAngles.broadside_elR,
      LinkAngles.broadside_azT, LinkAngles.broadside_elT, upaResponse_broadside,
      upaResponse_broadside, hg61]
    simp
  have hvSI₂ : ∀ j, vecSI₂ pythagoreanGeometry erratum1ChannelParams
      LinkAngles.broadside s₂ j = -Complex.I / 109 := by
    intro j
    rw [vecSI₂, losLinkMatrix_apply, LinkAngles.broadside_azR, LinkAngles.broadside_elR,
      LinkAngles.broadside_azT, LinkAngles.broadside_elT, upaResponse_broadside,
      upaResponse_broadside, hg109]
    simp
  have hvI₂R : ∀ j, vecI₂R pythagoreanGeometry erratum1ChannelParams
      LinkAngles.broadside s₂ j = -Complex.I / 91 := by
    intro j
    rw [vecI₂R, losLinkMatrix_apply, LinkAngles.broadside_azR, LinkAngles.broadside_elR,
      LinkAngles.broadside_azT, LinkAngles.broadside_elT, upaResponse_broadside,
      upaResponse_broadside, hg91]
    simp
  have hsqrt : Real.sqrt (1 / 100 : ℝ) = (1 / 10 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    norm_num
  have ht₁ : ∀ j, interIrsFactor₁ pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₂ j = (1 / 10 : ℂ) := by
    intro j
    simp only [interIrsFactor₁, MultiIrsLinkAnglesSR.broadside, LinkAngles.broadside_azR,
      LinkAngles.broadside_elR, upaResponse_broadside, mul_one, hg100]
    have hnorm : ‖(1 / 100 : ℂ)‖ = (1 / 100 : ℝ) := by norm_num
    have harg : Complex.arg (1 / 100 : ℂ) = 0 := by
      simpa using Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [hnorm, harg, hsqrt]
    simp
  have ht₂ : ∀ i, interIrsFactor₂ pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₁ i = (1 / 10 : ℂ) := by
    intro i
    simp only [interIrsFactor₂, MultiIrsLinkAnglesSR.broadside, LinkAngles.broadside_azT,
      LinkAngles.broadside_elT, upaResponse_broadside, mul_one, hg100]
    have hnorm : ‖(1 / 100 : ℂ)‖ = (1 / 100 : ℝ) := by norm_num
    have harg : Complex.arg (1 / 100 : ℂ) = 0 := by
      simpa using Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [hnorm, harg, hsqrt]
    simp
  have hsum₁ : (∑ j, star (interIrsFactor₁ pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₂ j) *
      vecSI₂ pythagoreanGeometry erratum1ChannelParams MultiIrsLinkAnglesSR.broadside.angSI₂ s₂ j) =
      (((M₂ : ℝ) / 1090 : ℝ) : ℂ) * (-Complex.I) := by
    change (∑ j, star (interIrsFactor₁ pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₂ j) *
      vecSI₂ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside s₂ j) = _
    simp_rw [ht₁, hvSI₂, Finset.sum_const, Finset.card_univ, s₂.card_prod_eq, nsmul_eq_mul]
    simp; ring
  have hsum₂ : (∑ i, star (interIrsFactor₂ pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₁ i) *
      vecI₁R pythagoreanGeometry erratum1ChannelParams MultiIrsLinkAnglesSR.broadside.angI₁R s₁ i) =
      (((M₁ : ℝ) / 610 : ℝ) : ℂ) * Complex.I := by
    change (∑ i, star (interIrsFactor₂ pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₁ i) *
      vecI₁R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside s₁ i) = _
    simp_rw [ht₂, hvI₁R, Finset.sum_const, Finset.card_univ, s₁.card_prod_eq, nsmul_eq_mul]
    simp; ring
  have hnegI_arg : Complex.arg (-Complex.I) = -(Real.pi / 2) := by
    simp
  have harg_s₁ : Complex.arg (∑ j, star (interIrsFactor₁ pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₂ j) *
      vecSI₂ pythagoreanGeometry erratum1ChannelParams MultiIrsLinkAnglesSR.broadside.angSI₂ s₂ j) =
      -(Real.pi / 2) := by
    rw [hsum₁, Complex.arg_real_mul _ (div_pos (Nat.cast_pos.mpr hM₂) (by norm_num)), hnegI_arg]
  have harg_s₂ : Complex.arg (∑ i, star (interIrsFactor₂ pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₁ i) *
      vecI₁R pythagoreanGeometry erratum1ChannelParams MultiIrsLinkAnglesSR.broadside.angI₁R s₁ i) =
      Real.pi / 2 := by
    rw [hsum₂, Complex.arg_real_mul _ (div_pos (Nat.cast_pos.mpr hM₁) (by norm_num)),
      Complex.arg_I]
  have hΦ₁ : ∀ i, paperCoopPhase₁ pythagoreanGeometry erratum1ChannelParams
      s₁ s₂ MultiIrsLinkAnglesSR.broadside i i = -1 := by
    intro i
    rw [paperCoopPhase₁, InformationTheory.phaseShiftDiag_apply_self, harg_s₁, ht₂ i]
    change Complex.exp (Complex.I * ↑(-(Real.pi / 2) - Complex.arg (star (1 / 10 : ℂ)) -
      Complex.arg (vecSI₁ pythagoreanGeometry erratum1ChannelParams
        LinkAngles.broadside s₁ i))) = -1
    rw [hvSI₁ i]
    have ha1 : Complex.arg (star (1 / 10 : ℂ)) = 0 := by
      simpa using Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have ha2 : Complex.arg (Complex.I / 11) = Real.pi / 2 := by
      rw [show Complex.I / 11 = (((1 / 11 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.arg_real_mul _ (by norm_num), Complex.arg_I]
    rw [ha1, ha2]
    have hexp : Complex.I * (((-(Real.pi / 2) - 0 - Real.pi / 2 : ℝ) : ℂ)) =
        -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hΦ₂ : ∀ j, paperCoopPhase₂ pythagoreanGeometry erratum1ChannelParams
      s₁ s₂ MultiIrsLinkAnglesSR.broadside j j = 1 := by
    intro j
    rw [paperCoopPhase₂, InformationTheory.phaseShiftDiag_apply_self, harg_s₂, ht₁ j]
    change Complex.exp (Complex.I * ↑(Real.pi / 2 -
      Complex.arg (star (vecI₂R pythagoreanGeometry erratum1ChannelParams
        LinkAngles.broadside s₂ j)) -
      Complex.arg (1 / 10 : ℂ))) = 1
    rw [hvI₂R j]
    have ha1 : Complex.arg (star (-Complex.I / 91)) = Real.pi / 2 := by
      rw [show star (-Complex.I / 91) = (((1 / 91 : ℝ) : ℂ) * Complex.I) by simp; ring,
        Complex.arg_real_mul _ (by norm_num), Complex.arg_I]
    have ha2 : Complex.arg (1 / 10 : ℂ) = 0 := by
      simpa using Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [ha1, ha2]
    simp
  refine ⟨?_, ?_, ?_⟩
  · have hG := losLinkMatrix_interIrs_eq_vecMulVec pythagoreanGeometry erratum1ChannelParams
      MultiIrsLinkAnglesSR.broadside s₁ s₂
    change losLinkMatrix erratum1ChannelParams (sourceIrsPos pythagoreanGeometry)
        (relayIrsPos pythagoreanGeometry) LinkAngles.broadside s₂ s₁ =
      Matrix.vecMulVec
        (interIrsFactor₁ pythagoreanGeometry erratum1ChannelParams
          MultiIrsLinkAnglesSR.broadside s₂)
        (star (interIrsFactor₂ pythagoreanGeometry erratum1ChannelParams
          MultiIrsLinkAnglesSR.broadside s₁)) at hG
    rw [hG, InformationTheory.doubleReflectChannel_rankOne]
    simp_rw [hvI₂R, hΦ₂, ht₁, ht₂, hΦ₁, hvSI₁, Finset.sum_const, Finset.card_univ,
      s₁.card_prod_eq, s₂.card_prod_eq, nsmul_eq_mul]
    simp
    linear_combination -((M₁ : ℂ) * (M₂ : ℂ) / 100100) * Complex.I_mul_I
  · rw [InformationTheory.singleReflectChannel_def, zero_add]
    simp_rw [hvI₁R, hΦ₁, hvSI₁, Finset.sum_const, Finset.card_univ, s₁.card_prod_eq, nsmul_eq_mul]
    simp
    linear_combination ((M₁ : ℂ) / 671) * Complex.I_mul_I
  · rw [InformationTheory.singleReflectChannel_def, zero_add]
    simp_rw [hvI₂R, hΦ₂, hvSI₂, Finset.sum_const, Finset.card_univ, s₂.card_prod_eq, nsmul_eq_mul]
    simp
    linear_combination -((M₂ : ℂ) / 9919) * Complex.I_mul_I

/-- **Counterexample to Eq. `(18)` and Step `(d)` of Eq. `(20)`**: on `pythagoreanGeometry` with
`erratum1ChannelParams` (`λ = 4`, `M₁ = M₂ = 1`) and broadside angles, the literal passive
beamforming matrices `(paperCoopPhase₁, paperCoopPhase₂)` produce `h_dr > 0` and `h_sr1 < 0`,
refuting both $\arg(h_{\mathrm{dr}}) = \arg(h_{\mathrm{sr, I_1}})$ in eq. `(16)` and the
constructive equality $|h_{\mathrm{dr}} + h_{\mathrm{sr, I_1}} + h_{\mathrm{sr, I_2}}| =
|h_{\mathrm{dr}}| + |h_{\mathrm{sr, I_1}}| + |h_{\mathrm{sr, I_2}}|$ in step `(d)` of eq. `(20)`.
-/
theorem erratum1_eq18_eq20_phase_and_superposition_counterexample :
    let Φ₁ := paperCoopPhase₁ pythagoreanGeometry erratum1ChannelParams
      UpaPartition.single UpaPartition.single MultiIrsLinkAnglesSR.broadside
    let Φ₂ := paperCoopPhase₂ pythagoreanGeometry erratum1ChannelParams
      UpaPartition.single UpaPartition.single MultiIrsLinkAnglesSR.broadside
    let h_dr := InformationTheory.doubleReflectChannel
      (vecI₂R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside UpaPartition.single)
      (losLinkMatrix erratum1ChannelParams (sourceIrsPos pythagoreanGeometry)
        (relayIrsPos pythagoreanGeometry) LinkAngles.broadside
        UpaPartition.single UpaPartition.single)
      (vecSI₁ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside UpaPartition.single)
      Φ₁ Φ₂
    let h_sr1 := InformationTheory.singleReflectChannel 0
      (vecI₁R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside UpaPartition.single)
      (vecSI₁ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside UpaPartition.single) Φ₁
    let h_sr2 := InformationTheory.singleReflectChannel 0
      (vecI₂R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside UpaPartition.single)
      (vecSI₂ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside UpaPartition.single) Φ₂
    Complex.arg h_dr ≠ Complex.arg h_sr1 ∧
      ‖h_dr + h_sr1 + h_sr2‖ < ‖h_dr‖ + ‖h_sr1‖ + ‖h_sr2‖ := by
  obtain ⟨hdr, hsr1, hsr2⟩ := erratum1_paperCoop_eval one_pos one_pos
    UpaPartition.single UpaPartition.single
  dsimp only
  rw [hdr, hsr1, hsr2]
  simp only [Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [Complex.arg_ofReal_of_nonneg (by norm_num), Complex.arg_ofReal_of_neg (by norm_num)]
    exact Real.pi_ne_zero.symm
  · rw [show ((1 * 1 / 100100 : ℝ) : ℂ) + ((-1 / 671 : ℝ) : ℂ) + ((1 / 9919 : ℝ) : ℂ) =
      (((1 * 1 / 100100 + -1 / 671 + 1 / 9919 : ℝ) : ℂ)) by push_cast; ring]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    norm_num

/-- **Counterexample to the Final Inequality of Eq. `(20)`**: on `pythagoreanGeometry` with
`erratum1ChannelParams` (`λ = 4`, `M₁ = 200`, `M₂ = 100`, `ρ = 2/5 ∈ (0, 1/2)`), the literal
matrices `(paperCoopPhase₁, paperCoopPhase₂)` yield strictly smaller channel modulus than the
claimed lower bound in eq. `(20)`, whereas `(coopPhase₁, coopPhase₂)` satisfies
`norm_multiIrsChannelSR_coop_ge`. -/
theorem erratum1_eq20_lower_bound_counterexample :
    ‖multiIrsChannelSR pythagoreanGeometry erratum1ChannelParams
        (UpaPartition.linear 200) (UpaPartition.linear 100) MultiIrsLinkAnglesSR.broadside
        (paperCoopPhase₁ pythagoreanGeometry erratum1ChannelParams
          (UpaPartition.linear 200) (UpaPartition.linear 100) MultiIrsLinkAnglesSR.broadside)
        (paperCoopPhase₂ pythagoreanGeometry erratum1ChannelParams
          (UpaPartition.linear 200) (UpaPartition.linear 100) MultiIrsLinkAnglesSR.broadside)‖ <
      multiIrsLowChannelGain pythagoreanGeometry erratum1ChannelParams 200 100 := by
  obtain ⟨h60, _, _, _, _, h100⟩ := pythagoreanGeometry_distances
  obtain ⟨hdr, hsr1, hsr2⟩ := erratum1_paperCoop_eval (by norm_num : 0 < 200)
    (by norm_num : 0 < 100) (UpaPartition.linear 200) (UpaPartition.linear 100)
  have hgdir : scalarLosGain erratum1ChannelParams
      (sourcePos pythagoreanGeometry) (relayPos pythagoreanGeometry) = (1 / 60 : ℂ) :=
    erratum1_gains.1
  rw [multiIrsChannelSR]
  change ‖scalarLosGain erratum1ChannelParams
      (sourcePos pythagoreanGeometry) (relayPos pythagoreanGeometry) +
    InformationTheory.doubleReflectChannel
      (vecI₂R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside
        (UpaPartition.linear 100))
      (losLinkMatrix erratum1ChannelParams (sourceIrsPos pythagoreanGeometry)
        (relayIrsPos pythagoreanGeometry) LinkAngles.broadside
        (UpaPartition.linear 100) (UpaPartition.linear 200))
      (vecSI₁ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside
        (UpaPartition.linear 200))
      (paperCoopPhase₁ pythagoreanGeometry erratum1ChannelParams
        (UpaPartition.linear 200) (UpaPartition.linear 100) MultiIrsLinkAnglesSR.broadside)
      (paperCoopPhase₂ pythagoreanGeometry erratum1ChannelParams
        (UpaPartition.linear 200) (UpaPartition.linear 100) MultiIrsLinkAnglesSR.broadside) +
    InformationTheory.singleReflectChannel 0
      (vecI₁R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside
        (UpaPartition.linear 200))
      (vecSI₁ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside
        (UpaPartition.linear 200))
      (paperCoopPhase₁ pythagoreanGeometry erratum1ChannelParams
        (UpaPartition.linear 200) (UpaPartition.linear 100) MultiIrsLinkAnglesSR.broadside) +
    InformationTheory.singleReflectChannel 0
      (vecI₂R pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside
        (UpaPartition.linear 100))
      (vecSI₂ pythagoreanGeometry erratum1ChannelParams LinkAngles.broadside
        (UpaPartition.linear 100))
      (paperCoopPhase₂ pythagoreanGeometry erratum1ChannelParams
        (UpaPartition.linear 200) (UpaPartition.linear 100) MultiIrsLinkAnglesSR.broadside)‖ < _
  rw [hgdir, hdr, hsr1, hsr2,
    show (1 / 60 : ℂ) + ((((200 : ℕ) : ℝ) * ((100 : ℕ) : ℝ) / 100100 : ℝ) : ℂ) +
      (((-((200 : ℕ) : ℝ) / 671 : ℝ) : ℂ)) + ((((100 : ℕ) : ℝ) / 9919 : ℝ) : ℂ) =
      (((1 / 60 + 200 * 100 / 100100 + -200 / 671 + 100 / 9919 : ℝ) : ℂ)) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, multiIrsLowChannelGain, h100]
  have hp1 : (91 : ℝ) * 11 * 100 = 100100 := by norm_num
  have hp2 : erratum1ChannelParams.refGain = 1 := rfl
  have hp3 : erratum1ChannelParams.pathLossExp = 2 := rfl
  have hp4 : pythagoreanGeometry.altRelayIrs = 91 := rfl
  have hp5 : pythagoreanGeometry.altEndIrs = 11 := rfl
  have hp6 : pythagoreanGeometry.halfDist = 60 := rfl
  rw [hp2, hp3, hp4, hp5, hp6, hp1]
  norm_num

end Erratum1Counterexample

end Papers.arxiv_2105_08495

end
