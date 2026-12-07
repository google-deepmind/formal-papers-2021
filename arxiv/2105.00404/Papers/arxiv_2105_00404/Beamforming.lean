module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou, Jun Wang, Yuanwei Liu, Xin Sun,
Anna Li, and Bo Ai, "A Joint Design for STAR-RIS enhanced NOMA-CoMP Networks: A
Simultaneous-Signal-Enhancement-and-Cancellation-based (SSECB) Design", arXiv:2105.00404 (v3),
https://arxiv.org/abs/2105.00404. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2105_00404.SystemModel

/-!
# SSECB Passive Beamforming Designs for STAR-RIS Enhanced NOMA-CoMP Networks

This module formalizes the Simultaneous-Signal-Enhancement-and-Cancellation-Based (SSECB) passive
beamforming design and element-count feasibility analysis from Section III ("SSECB Beamforming
Designs", lines 160–303, Eqs. (11)–(22), Table I, and Remark 1 / Eq. (26)) of Tianwei Hou,
Jun Wang, Yuanwei Liu, Xin Sun, Anna Li, and Bo Ai, *A Joint Design for STAR-RIS enhanced
NOMA-CoMP Networks: A Simultaneous-Signal-Enhancement-and-Cancellation-based (SSECB) Design*
(`STAR_RIS_CoMP_SSEC_letter.tex`, `arXiv:2105.00404v3`).

## Main declarations

- `Papers.arxiv_2105_00404.risPhaseFactor`, `Papers.arxiv_2105_00404.risPhaseFactor_def`,
  `Papers.arxiv_2105_00404.risPhaseFactor_zero`, `Papers.arxiv_2105_00404.risPhaseFactor_pi`,
  `Papers.arxiv_2105_00404.norm_risPhaseFactor`, `Papers.arxiv_2105_00404.risPhaseFactor_neg`,
  `Papers.arxiv_2105_00404.risPhaseFactor_add`: unit-modulus complex phase-shift factor
  $\phi_l = \exp(j\theta_l)$ and its algebraic and norm properties.
- `Papers.arxiv_2105_00404.risCoeffVec`, `Papers.arxiv_2105_00404.risCoeffVec_def`,
  `Papers.arxiv_2105_00404.risCoeffVec_apply`,
  `Papers.arxiv_2105_00404.norm_risCoeffVec_apply`,
  `Papers.arxiv_2105_00404.risDiagMatrix`, `Papers.arxiv_2105_00404.risDiagMatrix_def`,
  `Papers.arxiv_2105_00404.risDiagMatrix_apply_same`,
  `Papers.arxiv_2105_00404.risDiagMatrix_apply_ne`: STAR-RIS passive beamforming coefficient
  vector $\overline{\mathbf{\Phi}}$ and diagonal matrix
  $\mathbf{\Phi} = \mathrm{diag}(\beta_1 \phi_1, \dots, \beta_L \phi_L)$.
- `Papers.arxiv_2105_00404.risCascadedForm`, `Papers.arxiv_2105_00404.risCascadedForm_def`,
  `Papers.arxiv_2105_00404.risCascadedForm_diagonal`,
  `Papers.arxiv_2105_00404.desiredReceivedSignal`,
  `Papers.arxiv_2105_00404.desiredReceivedSignal_def`,
  `Papers.arxiv_2105_00404.interCellInterferenceSignal`,
  `Papers.arxiv_2105_00404.interCellInterferenceSignal_def`,
  `Papers.arxiv_2105_00404.receivedUserSignal`,
  `Papers.arxiv_2105_00404.receivedUserSignal_def`,
  `Papers.arxiv_2105_00404.receivedUserSignal_eq_desired_add_noise_of_interference_eq_zero`:
  bilinear cascaded RIS channel form $\mathbf{R}\mathbf{\Phi}\mathbf{H}$, desired signal,
  inter-cell interference signal, and composite received signal decomposition.
- `Papers.arxiv_2105_00404.IsPassiveAmplitudePair`,
  `Papers.arxiv_2105_00404.isPassiveAmplitudePair_def`,
  `Papers.arxiv_2105_00404.IsLosslessAmplitudePair`,
  `Papers.arxiv_2105_00404.isLosslessAmplitudePair_def`,
  `Papers.arxiv_2105_00404.IsLosslessAmplitudePair.isPassiveAmplitudePair`,
  `Papers.arxiv_2105_00404.IsPassiveAmplitudePair.left_le_one`,
  `Papers.arxiv_2105_00404.IsPassiveAmplitudePair.right_le_one`,
  `Papers.arxiv_2105_00404.losslessReflectionAmplitude`,
  `Papers.arxiv_2105_00404.losslessReflectionAmplitude_def`,
  `Papers.arxiv_2105_00404.isLosslessAmplitudePair_losslessReflectionAmplitude`,
  `Papers.arxiv_2105_00404.losslessReflectionAmplitude_pos_iff`:
  STAR-RIS passive and lossless energy-splitting amplitude constraints
  $\beta_{\mathrm{R},l}^2 + \beta_{\mathrm{T},l}^2 \le 1$ and
  $\beta_{\mathrm{R},l} = \sqrt{1 - \beta_{\mathrm{T},l}^2}$.
- `Papers.arxiv_2105_00404.effectiveTransmissionMatrix`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_def`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_zero`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_one`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_zero`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_one`,
  `Papers.arxiv_2105_00404.interferenceCancellationTarget`,
  `Papers.arxiv_2105_00404.interferenceCancellationTarget_def`,
  `Papers.arxiv_2105_00404.interferenceCancellationTarget_zero`,
  `Papers.arxiv_2105_00404.interferenceCancellationTarget_one`,
  `Papers.arxiv_2105_00404.zeroForcingEquation_iff_interference_eq_zero`,
  `Papers.arxiv_2105_00404.zeroForcingRightInverseVec`,
  `Papers.arxiv_2105_00404.zeroForcingRightInverseVec_def`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_zeroForcingRightInverseVec`,
  `Papers.arxiv_2105_00404.zeroForcingPseudoinverse`,
  `Papers.arxiv_2105_00404.zeroForcingPseudoinverse_def`,
  `Papers.arxiv_2105_00404.mul_zeroForcingPseudoinverse`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_zeroForcingPseudoinverse`,
  `Papers.arxiv_2105_00404.zeroForcingSquareInverseVec`,
  `Papers.arxiv_2105_00404.zeroForcingSquareInverseVec_def`,
  `Papers.arxiv_2105_00404.mulVec_zeroForcingSquareInverseVec`:
  $2 \times L$ effective transmission matrix $\overline{\mathbf{H}}_{2,\mathrm{T}}$,
  interference cancellation target vector $\mathbf{I}_{2,1}$, equivalence between
  $\overline{\mathbf{H}}_{2,\mathrm{T}} \overline{\mathbf{\Phi}}_{2,\mathrm{T}} = \mathbf{I}_{2,1}$
  and simultaneous inter-cell interference cancellation at CCU1 and CEU1, and right-inverse /
  Moore–Penrose pseudoinverse / $2 \times 2$ inverse zero-forcing solutions.
- `Papers.arxiv_2105_00404.effectiveReflectionVec`,
  `Papers.arxiv_2105_00404.effectiveReflectionVec_def`,
  `Papers.arxiv_2105_00404.effectiveReflectionVec_apply`,
  `Papers.arxiv_2105_00404.compositeReflectionChannel`,
  `Papers.arxiv_2105_00404.compositeReflectionChannel_def`,
  `Papers.arxiv_2105_00404.desiredReceivedSignal_eq_compositeReflectionChannel_mul`,
  `Papers.arxiv_2105_00404.coherentCcuChannelGain`,
  `Papers.arxiv_2105_00404.coherentCcuChannelGain_def`,
  `Papers.arxiv_2105_00404.norm_compositeReflectionChannel_le_coherentCcuChannelGain`,
  `Papers.arxiv_2105_00404.paperReflectionPhaseShift`,
  `Papers.arxiv_2105_00404.paperReflectionPhaseShift_def`,
  `Papers.arxiv_2105_00404.paperReflectionPhaseShift_apply`,
  `Papers.arxiv_2105_00404.cophasedReflectionPhaseShift`,
  `Papers.arxiv_2105_00404.cophasedReflectionPhaseShift_def`,
  `Papers.arxiv_2105_00404.cophasedReflectionPhaseShift_apply`,
  `Papers.arxiv_2105_00404.cophasedReflectionPhaseShift_eq_neg_paperReflectionPhaseShift`,
  `Papers.arxiv_2105_00404.norm_compositeReflectionChannel_cophased_eq`,
  `Papers.arxiv_2105_00404.norm_compositeReflectionChannel_le_cophased`,
  `Papers.arxiv_2105_00404.paperReflectionPhaseShift_counterexample`,
  `Papers.arxiv_2105_00404.paperReflectionPhaseShift_counterexample_of_pos`:
  effective reflection channel vector $\overline{\mathbf{H}}_{1,\mathrm{R},c}$, composite
  desired channel gain, triangle-inequality upper bound $|h|_{1,1,c}$, attainment of the
  coherent channel gain under the co-phasing angle
  $\theta_{1,\mathrm{R},l} = \arg(w_{1,1,c}) - \arg(\overline{\mathbf{H}}_{1,\mathrm{R},c,l})$,
  and counterexamples to the printed sign in Eq. (21).
- `Papers.arxiv_2105_00404.minElementsThreshold`,
  `Papers.arxiv_2105_00404.minElementsThreshold_def`,
  `Papers.arxiv_2105_00404.minElementsThreshold_le_card_of_unitGain_zeroForcing`,
  `Papers.arxiv_2105_00404.minElementsThreshold_lt_card_of_unitGain_ssecb`,
  `Papers.arxiv_2105_00404.not_exists_unitGain_ssecb_of_card_le_minElementsThreshold`,
  `Papers.arxiv_2105_00404.allOnes_zeroForcing_requires_equal_targets`,
  `Papers.arxiv_2105_00404.exists_singleUser_unitGain_ssecb_iff`,
  `Papers.arxiv_2105_00404.exists_twoUser_unitGain_ssecb_witness`:
  Remark 1 / Eq. (26) minimum STAR-RIS element-count threshold in the strong-LoS unit-gain
  regime, strict inequality $L > \max\{\sqrt{\varepsilon_{2,1,c}/\varepsilon_{2,\mathrm{T},c}},
  \sqrt{\varepsilon_{2,1,e}/\varepsilon_{2,\mathrm{T},e}}\}$ whenever reflection amplitude is
  strictly positive, contrapositive impossibility for $L \le \mathrm{minElementsThreshold}$,
  rank-1 degeneracy for literally identical all-ones rows, constructive necessary and sufficient
  condition for single-user unit-gain SSECB feasibility, and a non-degenerate two-user
  joint-hypothesis witness.

## Source correspondence

Source file: `STAR_RIS_CoMP_SSEC_letter.tex` (`arXiv:2105.00404v3`,
Section III, lines 160–303):

- Eq. (11) (`STAR_RIS_CoMP_SSEC_letter.tex:164–171`; source writes
  $\varepsilon_{1,\mathrm{T},c}$ and $\mathbf{T}_{1,2,c}$ in the BS2-to-CCU1 interference term where
  Eqs. (13a), (14), and (16) use $\varepsilon_{2,\mathrm{T},c}$ and $\mathbf{T}_{2,1,c}$):
  `Papers.arxiv_2105_00404.risPhaseFactor`, `Papers.arxiv_2105_00404.risDiagMatrix`,
  `Papers.arxiv_2105_00404.risCascadedForm`, `Papers.arxiv_2105_00404.desiredReceivedSignal`,
  `Papers.arxiv_2105_00404.interCellInterferenceSignal`,
  `Papers.arxiv_2105_00404.receivedUserSignal`,
  `Papers.arxiv_2105_00404.receivedUserSignal_eq_desired_add_noise_of_interference_eq_zero`.
- Eq. (12) (`STAR_RIS_CoMP_SSEC_letter.tex:173–177`):
  `Papers.arxiv_2105_00404.IsPassiveAmplitudePair`,
  `Papers.arxiv_2105_00404.IsLosslessAmplitudePair`,
  `Papers.arxiv_2105_00404.IsLosslessAmplitudePair.isPassiveAmplitudePair`,
  `Papers.arxiv_2105_00404.IsPassiveAmplitudePair.left_le_one`,
  `Papers.arxiv_2105_00404.IsPassiveAmplitudePair.right_le_one`,
  `Papers.arxiv_2105_00404.losslessReflectionAmplitude`,
  `Papers.arxiv_2105_00404.isLosslessAmplitudePair_losslessReflectionAmplitude`,
  `Papers.arxiv_2105_00404.losslessReflectionAmplitude_pos_iff`.
- Eqs. (13a–d), (14), (15), (16), (17) (`STAR_RIS_CoMP_SSEC_letter.tex:182–219`; prose on
  line 212 writes "CCU1 and CCU2" for CCU1 and CEU1, and Eq. (17) writes
  $\overline{\mathbf{H}}_{2,\mathrm{T}}^{-1}$ for a $2 \times L$ matrix right inverse /
  Moore–Penrose pseudoinverse):
  `Papers.arxiv_2105_00404.risCoeffVec`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_zero`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_one`,
  `Papers.arxiv_2105_00404.interferenceCancellationTarget`,
  `Papers.arxiv_2105_00404.zeroForcingEquation_iff_interference_eq_zero`,
  `Papers.arxiv_2105_00404.zeroForcingRightInverseVec`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_zeroForcingRightInverseVec`,
  `Papers.arxiv_2105_00404.zeroForcingPseudoinverse`,
  `Papers.arxiv_2105_00404.mul_zeroForcingPseudoinverse`,
  `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_zeroForcingPseudoinverse`,
  `Papers.arxiv_2105_00404.zeroForcingSquareInverseVec`,
  `Papers.arxiv_2105_00404.mulVec_zeroForcingSquareInverseVec`.
- Eqs. (18)–(22) and Table I (`STAR_RIS_CoMP_SSEC_letter.tex:221–279`):
  `Papers.arxiv_2105_00404.effectiveReflectionVec`,
  `Papers.arxiv_2105_00404.compositeReflectionChannel`,
  `Papers.arxiv_2105_00404.desiredReceivedSignal_eq_compositeReflectionChannel_mul`,
  `Papers.arxiv_2105_00404.coherentCcuChannelGain`,
  `Papers.arxiv_2105_00404.norm_compositeReflectionChannel_le_coherentCcuChannelGain`,
  `Papers.arxiv_2105_00404.paperReflectionPhaseShift`,
  `Papers.arxiv_2105_00404.cophasedReflectionPhaseShift`,
  `Papers.arxiv_2105_00404.cophasedReflectionPhaseShift_eq_neg_paperReflectionPhaseShift`,
  `Papers.arxiv_2105_00404.norm_compositeReflectionChannel_cophased_eq`,
  `Papers.arxiv_2105_00404.norm_compositeReflectionChannel_le_cophased`,
  `Papers.arxiv_2105_00404.paperReflectionPhaseShift_counterexample`,
  `Papers.arxiv_2105_00404.paperReflectionPhaseShift_counterexample_of_pos`.
- Remark 1 / Eq. (26) (`STAR_RIS_CoMP_SSEC_letter.tex:297–303`):
  `Papers.arxiv_2105_00404.minElementsThreshold`,
  `Papers.arxiv_2105_00404.minElementsThreshold_le_card_of_unitGain_zeroForcing`,
  `Papers.arxiv_2105_00404.minElementsThreshold_lt_card_of_unitGain_ssecb`,
  `Papers.arxiv_2105_00404.not_exists_unitGain_ssecb_of_card_le_minElementsThreshold`,
  `Papers.arxiv_2105_00404.allOnes_zeroForcing_requires_equal_targets`,
  `Papers.arxiv_2105_00404.exists_singleUser_unitGain_ssecb_iff`,
  `Papers.arxiv_2105_00404.exists_twoUser_unitGain_ssecb_witness`.

## Formalization notes

1. **Reversed phase-difference sign in Eq. (21) (`STAR_RIS_CoMP_SSEC_letter.tex:253–255`)**:
   The paper defines $\phi_{1,\mathrm{R},l} = \exp(j\theta_{1,\mathrm{R},l})$ in Eq. (11) (line 171)
   and sets the reflection phase shift in Eq. (21) to
   $\widetilde{\mathbf{\Phi}}_{1,\mathrm{R}}^T = \arg(\overline{\mathbf{H}}_{1,\mathrm{R},c}) -
   \arg(w_{1,1,c})$, claiming in Eq. (22) (`STAR_RIS_CoMP_SSEC_letter.tex:257–259`)
   that this co-phases the reflected and direct links to yield the coherent sum
   $|h|_{1,1,c} = \sqrt{\varepsilon_{1,\mathrm{R},c}} \sum_{l=1}^L
   |h_{1,\mathrm{R},l} r_{1,c,l} \beta_{1,\mathrm{R},l}| + \sqrt{\varepsilon_{1,1,c}} |w_{1,1,c}|$.
   Multiplying $h_{1,\mathrm{R},l} r_{1,c,l}$ by
   $\exp(j(\arg(h_{1,\mathrm{R},l} r_{1,c,l}) - \arg(w_{1,1,c})))$ produces phase
   $2\arg(h_{1,\mathrm{R},l} r_{1,c,l}) - \arg(w_{1,1,c})$ rather than $\arg(w_{1,1,c})$.
   We formalize the paper's literal formula as
   `Papers.arxiv_2105_00404.paperReflectionPhaseShift` and prove in
   `Papers.arxiv_2105_00404.paperReflectionPhaseShift_counterexample` (and
   `Papers.arxiv_2105_00404.paperReflectionPhaseShift_counterexample_of_pos` for any $L \ge 1$) that
   for $\varepsilon_{1,1,c} = \varepsilon_{1,\mathrm{R},c} = 1$, $w_{1,1,c} = 1$,
   $h_{1,\mathrm{R},l} = j$, $r_{1,c,l} = 1$, and $\beta_{1,\mathrm{R},l} = 1$, the paper's phase
   shift yields $|1 - L| \ne 1 + L$ ($|0| = 0 \ne 2$ for $L = 1$). The negated angle
   $\arg(w_{1,1,c}) - \arg(\overline{\mathbf{H}}_{1,\mathrm{R},c})$
   (`Papers.arxiv_2105_00404.cophasedReflectionPhaseShift`) achieves Eq. (22) identically
   (`Papers.arxiv_2105_00404.norm_compositeReflectionChannel_cophased_eq`).
2. **Right-inverse notation in Eq. (17) (`STAR_RIS_CoMP_SSEC_letter.tex:217–219`) and unit-modulus
   versus all-ones strong-LoS rows in Remark 1 (`STAR_RIS_CoMP_SSEC_letter.tex:297–303`)**:
   In Eq. (17), $\overline{\mathbf{H}}_{2,\mathrm{T}}$ has size $2 \times L$, so
   $\overline{\mathbf{H}}_{2,\mathrm{T}}^{-1}$ denotes a right inverse (canonically the
   Moore–Penrose pseudoinverse $\overline{\mathbf{H}}_{2,\mathrm{T}}^H
   (\overline{\mathbf{H}}_{2,\mathrm{T}} \overline{\mathbf{H}}_{2,\mathrm{T}}^H)^{-1}$) when
   $L \ge 2$ (`Papers.arxiv_2105_00404.zeroForcingRightInverseVec`,
   `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_zeroForcingRightInverseVec`,
   `Papers.arxiv_2105_00404.zeroForcingPseudoinverse`,
   `Papers.arxiv_2105_00404.effectiveTransmissionMatrix_mulVec_zeroForcingPseudoinverse`), and
   coincides with the literal $2 \times 2$ matrix inverse when $L = 2$
   (`Papers.arxiv_2105_00404.zeroForcingSquareInverseVec`,
   `Papers.arxiv_2105_00404.mulVec_zeroForcingSquareInverseVec`). In Remark 1, if all channel
   entries are set literally to $1 \in \mathbb{C}$, the two rows of
   $\overline{\mathbf{H}}_{2,\mathrm{T}}$ are identical all-ones vectors and two-user zero-forcing
   requires equal target path-loss ratios
   (`Papers.arxiv_2105_00404.allOnes_zeroForcing_requires_equal_targets`), whereas unit-modulus
   LoS channels ($|h_{2,\mathrm{R},l}| = |t_{2,1,u,l}| = |w_{2,1,u}| = 1$) yield Eq. (26) for
   arbitrary target ratios
   (`Papers.arxiv_2105_00404.minElementsThreshold_lt_card_of_unitGain_ssecb`,
   `Papers.arxiv_2105_00404.not_exists_unitGain_ssecb_of_card_le_minElementsThreshold`).
-/

public section

namespace Papers.arxiv_2105_00404

open Matrix

/-! ### STAR-RIS phase-shift diagonal matrices and received signal model -/

/-- Unit-modulus complex phase-shift factor `exp (I * θ)` of a STAR-RIS element at phase angle
`θ`. -/
@[nolint defsWithUnderscore]
noncomputable def risPhaseFactor (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

/-- Definitional unfolding of `risPhaseFactor`. -/
theorem risPhaseFactor_def (θ : ℝ) :
    risPhaseFactor θ = Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

/-- At zero phase shift, the RIS phase factor equals `1`. -/
@[simp, grind =]
theorem risPhaseFactor_zero : risPhaseFactor 0 = 1 := by
  simp [risPhaseFactor_def]

/-- At phase shift `π`, the RIS phase factor equals `-1`. -/
@[simp, grind =]
theorem risPhaseFactor_pi : risPhaseFactor Real.pi = -1 := by
  rw [risPhaseFactor_def, mul_comm, Complex.exp_pi_mul_I]

/-- Every RIS phase factor has unit complex norm. -/
@[simp, grind =]
theorem norm_risPhaseFactor (θ : ℝ) : ‖risPhaseFactor θ‖ = 1 := by
  rw [risPhaseFactor_def, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Negating the phase angle inverts the RIS phase factor. -/
theorem risPhaseFactor_neg (θ : ℝ) : risPhaseFactor (-θ) = (risPhaseFactor θ)⁻¹ := by
  rw [risPhaseFactor_def, risPhaseFactor_def, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

/-- Adding phase angles multiplies the corresponding RIS phase factors. -/
theorem risPhaseFactor_add (θ₁ θ₂ : ℝ) :
    risPhaseFactor (θ₁ + θ₂) = risPhaseFactor θ₁ * risPhaseFactor θ₂ := by
  rw [risPhaseFactor_def, risPhaseFactor_def, risPhaseFactor_def, Complex.ofReal_add, mul_add,
    Complex.exp_add]

/-- Vector of STAR-RIS passive beamforming coefficients `l ↦ β l * exp (I * θ l)` combining
amplitude coefficients `β` and phase shifts `θ`. -/
@[nolint defsWithUnderscore]
noncomputable def risCoeffVec {L : ℕ} (β θ : Fin L → ℝ) : Fin L → ℂ :=
  fun l ↦ (β l : ℂ) * risPhaseFactor (θ l)

/-- Definitional unfolding of `risCoeffVec`. -/
theorem risCoeffVec_def {L : ℕ} (β θ : Fin L → ℝ) :
    risCoeffVec β θ = fun l ↦ (β l : ℂ) * risPhaseFactor (θ l) := by
  rfl

/-- Coordinatewise evaluation of `risCoeffVec`. -/
@[simp, grind =]
theorem risCoeffVec_apply {L : ℕ} (β θ : Fin L → ℝ) (l : Fin L) :
    risCoeffVec β θ l = (β l : ℂ) * risPhaseFactor (θ l) := by
  rfl

/-- The complex norm of the `l`-th STAR-RIS passive beamforming coefficient equals its nonnegative
amplitude coefficient `β l`. -/
theorem norm_risCoeffVec_apply {L : ℕ} {β : Fin L → ℝ} (θ : Fin L → ℝ) (l : Fin L)
    (hβ : 0 ≤ β l) : ‖risCoeffVec β θ l‖ = β l := by
  rw [risCoeffVec_apply, norm_mul, norm_risPhaseFactor, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hβ]

/-- Diagonal `L × L` STAR-RIS passive beamforming matrix `diag(Φ₁, …, Φ_L)`. -/
def risDiagMatrix {L : ℕ} (Φ : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal Φ

/-- Definitional unfolding of `risDiagMatrix`. -/
theorem risDiagMatrix_def {L : ℕ} (Φ : Fin L → ℂ) :
    risDiagMatrix Φ = Matrix.diagonal Φ := by
  rfl

/-- Diagonal entry of `risDiagMatrix`. -/
@[simp, grind =]
theorem risDiagMatrix_apply_same {L : ℕ} (Φ : Fin L → ℂ) (l : Fin L) :
    risDiagMatrix Φ l l = Φ l :=
  Matrix.diagonal_apply_eq Φ l

/-- Off-diagonal entry of `risDiagMatrix`. -/
theorem risDiagMatrix_apply_ne {L : ℕ} (Φ : Fin L → ℂ) {l₁ l₂ : Fin L} (h : l₁ ≠ l₂) :
    risDiagMatrix Φ l₁ l₂ = 0 :=
  Matrix.diagonal_apply_ne Φ h

/-- Cascaded bilinear RIS channel gain `R Φ H = ∑ l, r l * (Φ *ᵥ h) l` coupling BS-to-RIS vector
`h`, RIS matrix `Φ`, and RIS-to-user vector `r`. -/
def risCascadedForm {L : ℕ} (r : Fin L → ℂ) (Φ : Matrix (Fin L) (Fin L) ℂ) (h : Fin L → ℂ) : ℂ :=
  ∑ l : Fin L, r l * (Φ *ᵥ h) l

/-- Definitional unfolding of `risCascadedForm`. -/
theorem risCascadedForm_def {L : ℕ} (r : Fin L → ℂ) (Φ : Matrix (Fin L) (Fin L) ℂ)
    (h : Fin L → ℂ) : risCascadedForm r Φ h = ∑ l : Fin L, r l * (Φ *ᵥ h) l := by
  rfl

/-- For a diagonal RIS matrix `Matrix.diagonal Φ`, the cascaded bilinear form simplifies to
`∑ l, h l * r l * Φ l`. -/
@[simp, grind =]
theorem risCascadedForm_diagonal {L : ℕ} (r Φ h : Fin L → ℂ) :
    risCascadedForm r (Matrix.diagonal Φ) h = ∑ l : Fin L, h l * r l * Φ l := by
  rw [risCascadedForm_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Desired signal component `√εDirect * w * p + √εRefl * (R ΦRefl H₁) * p` combining the direct
BS1-to-user link and the RIS1-reflected link. -/
noncomputable def desiredReceivedSignal {L : ℕ} (εDirect : ℝ) (w : ℂ) (εRefl : ℝ)
    (r : Fin L → ℂ) (ΦRefl : Matrix (Fin L) (Fin L) ℂ) (h1 : Fin L → ℂ) (p : ℂ) : ℂ :=
  (Real.sqrt εDirect : ℂ) * w * p + (Real.sqrt εRefl : ℂ) * risCascadedForm r ΦRefl h1 * p

/-- Definitional unfolding of `desiredReceivedSignal`. -/
theorem desiredReceivedSignal_def {L : ℕ} (εDirect : ℝ) (w : ℂ) (εRefl : ℝ)
    (r : Fin L → ℂ) (ΦRefl : Matrix (Fin L) (Fin L) ℂ) (h1 : Fin L → ℂ) (p : ℂ) :
    desiredReceivedSignal εDirect w εRefl r ΦRefl h1 p =
      (Real.sqrt εDirect : ℂ) * w * p + (Real.sqrt εRefl : ℂ) * risCascadedForm r ΦRefl h1 * p := by
  rfl

/-- Inter-cell interference component `√εInt * wInt * p + √εTrans * (T ΦTrans H₂) * p` combining
the direct BS2-to-user interference link and the RIS2-transmitted link. -/
noncomputable def interCellInterferenceSignal {L : ℕ} (εInt : ℝ) (wInt : ℂ) (εTrans : ℝ)
    (t : Fin L → ℂ) (ΦTrans : Matrix (Fin L) (Fin L) ℂ) (h2 : Fin L → ℂ) (p : ℂ) : ℂ :=
  (Real.sqrt εInt : ℂ) * wInt * p + (Real.sqrt εTrans : ℂ) * risCascadedForm t ΦTrans h2 * p

/-- Definitional unfolding of `interCellInterferenceSignal`. -/
theorem interCellInterferenceSignal_def {L : ℕ} (εInt : ℝ) (wInt : ℂ) (εTrans : ℝ)
    (t : Fin L → ℂ) (ΦTrans : Matrix (Fin L) (Fin L) ℂ) (h2 : Fin L → ℂ) (p : ℂ) :
    interCellInterferenceSignal εInt wInt εTrans t ΦTrans h2 p =
      (Real.sqrt εInt : ℂ) * wInt * p +
        (Real.sqrt εTrans : ℂ) * risCascadedForm t ΦTrans h2 * p := by
  rfl

/-- Total received baseband signal at a cell-1 user, equal to the sum of the desired signal,
the inter-cell interference signal, and additive noise `n0`. -/
noncomputable def receivedUserSignal {L : ℕ} (εDirect : ℝ) (w : ℂ) (εRefl : ℝ)
    (r : Fin L → ℂ) (ΦRefl : Matrix (Fin L) (Fin L) ℂ) (h1 : Fin L → ℂ)
    (εInt : ℝ) (wInt : ℂ) (εTrans : ℝ) (t : Fin L → ℂ)
    (ΦTrans : Matrix (Fin L) (Fin L) ℂ) (h2 : Fin L → ℂ) (p n0 : ℂ) : ℂ :=
  desiredReceivedSignal εDirect w εRefl r ΦRefl h1 p +
    interCellInterferenceSignal εInt wInt εTrans t ΦTrans h2 p + n0

/-- Definitional unfolding of `receivedUserSignal`. -/
theorem receivedUserSignal_def {L : ℕ} (εDirect : ℝ) (w : ℂ) (εRefl : ℝ)
    (r : Fin L → ℂ) (ΦRefl : Matrix (Fin L) (Fin L) ℂ) (h1 : Fin L → ℂ)
    (εInt : ℝ) (wInt : ℂ) (εTrans : ℝ) (t : Fin L → ℂ)
    (ΦTrans : Matrix (Fin L) (Fin L) ℂ) (h2 : Fin L → ℂ) (p n0 : ℂ) :
    receivedUserSignal εDirect w εRefl r ΦRefl h1 εInt wInt εTrans t ΦTrans h2 p n0 =
      desiredReceivedSignal εDirect w εRefl r ΦRefl h1 p +
        interCellInterferenceSignal εInt wInt εTrans t ΦTrans h2 p + n0 := by
  rfl

/-- When the inter-cell interference signal is cancelled to zero, the received user signal reduces
to the desired signal plus additive noise. -/
theorem receivedUserSignal_eq_desired_add_noise_of_interference_eq_zero {L : ℕ}
    (εDirect : ℝ) (w : ℂ) (εRefl : ℝ) (r : Fin L → ℂ) (ΦRefl : Matrix (Fin L) (Fin L) ℂ)
    (h1 : Fin L → ℂ) (εInt : ℝ) (wInt : ℂ) (εTrans : ℝ) (t : Fin L → ℂ)
    (ΦTrans : Matrix (Fin L) (Fin L) ℂ) (h2 : Fin L → ℂ) (p n0 : ℂ)
    (hInt : interCellInterferenceSignal εInt wInt εTrans t ΦTrans h2 p = 0) :
    receivedUserSignal εDirect w εRefl r ΦRefl h1 εInt wInt εTrans t ΦTrans h2 p n0 =
      desiredReceivedSignal εDirect w εRefl r ΦRefl h1 p + n0 := by
  rw [receivedUserSignal_def, hInt, add_zero]

/-! ### STAR-RIS amplitude energy conservation constraint -/

/-- Passive energy-splitting amplitude constraint `0 ≤ βR ∧ 0 ≤ βT ∧ βR ^ 2 + βT ^ 2 ≤ 1` for a
STAR-RIS element's reflection amplitude `βR` and transmission amplitude `βT`. -/
def IsPassiveAmplitudePair (βR βT : ℝ) : Prop :=
  0 ≤ βR ∧ 0 ≤ βT ∧ βR ^ 2 + βT ^ 2 ≤ 1

/-- Definitional iff characterization of `IsPassiveAmplitudePair`. -/
theorem isPassiveAmplitudePair_def (βR βT : ℝ) :
    IsPassiveAmplitudePair βR βT ↔ 0 ≤ βR ∧ 0 ≤ βT ∧ βR ^ 2 + βT ^ 2 ≤ 1 := by
  rfl

/-- Lossless energy-splitting amplitude constraint `0 ≤ βR ∧ 0 ≤ βT ∧ βR ^ 2 + βT ^ 2 = 1` for a
STAR-RIS element. -/
def IsLosslessAmplitudePair (βR βT : ℝ) : Prop :=
  0 ≤ βR ∧ 0 ≤ βT ∧ βR ^ 2 + βT ^ 2 = 1

/-- Definitional iff characterization of `IsLosslessAmplitudePair`. -/
theorem isLosslessAmplitudePair_def (βR βT : ℝ) :
    IsLosslessAmplitudePair βR βT ↔ 0 ≤ βR ∧ 0 ≤ βT ∧ βR ^ 2 + βT ^ 2 = 1 := by
  rfl

/-- Every lossless STAR-RIS amplitude pair satisfies the passive amplitude constraint. -/
theorem IsLosslessAmplitudePair.isPassiveAmplitudePair {βR βT : ℝ}
    (h : IsLosslessAmplitudePair βR βT) : IsPassiveAmplitudePair βR βT :=
  ⟨h.1, h.2.1, h.2.2.le⟩

/-- In any passive STAR-RIS amplitude pair, the reflection amplitude is at most `1`. -/
theorem IsPassiveAmplitudePair.left_le_one {βR βT : ℝ}
    (h : IsPassiveAmplitudePair βR βT) : βR ≤ 1 := by
  nlinarith [sq_nonneg βT, h.1, h.2.2]

/-- In any passive STAR-RIS amplitude pair, the transmission amplitude is at most `1`. -/
theorem IsPassiveAmplitudePair.right_le_one {βR βT : ℝ}
    (h : IsPassiveAmplitudePair βR βT) : βT ≤ 1 := by
  nlinarith [sq_nonneg βR, h.2.1, h.2.2]

/-- Lossless reflection amplitude `√(1 - βT ^ 2)` determined by a transmission amplitude `βT`. -/
noncomputable def losslessReflectionAmplitude (βT : ℝ) : ℝ :=
  Real.sqrt (1 - βT ^ 2)

/-- Definitional unfolding of `losslessReflectionAmplitude`. -/
theorem losslessReflectionAmplitude_def (βT : ℝ) :
    losslessReflectionAmplitude βT = Real.sqrt (1 - βT ^ 2) := by
  rfl

/-- For any transmission amplitude `βT ∈ [0, 1]`, pairing `losslessReflectionAmplitude βT` with
`βT` forms a lossless STAR-RIS amplitude pair. -/
theorem isLosslessAmplitudePair_losslessReflectionAmplitude {βT : ℝ}
    (h₀ : 0 ≤ βT) (h₁ : βT ≤ 1) :
    IsLosslessAmplitudePair (losslessReflectionAmplitude βT) βT := by
  refine ⟨Real.sqrt_nonneg _, h₀, ?_⟩
  have hsub : 0 ≤ 1 - βT ^ 2 := by nlinarith
  rw [losslessReflectionAmplitude_def, Real.sq_sqrt hsub, sub_add_cancel]

/-- For `βT ∈ [0, 1]`, the lossless reflection amplitude `√(1 - βT ^ 2)` is strictly positive if
and only if `βT < 1`. -/
theorem losslessReflectionAmplitude_pos_iff {βT : ℝ} (h₀ : 0 ≤ βT) (h₁ : βT ≤ 1) :
    0 < losslessReflectionAmplitude βT ↔ βT < 1 := by
  rw [losslessReflectionAmplitude_def, Real.sqrt_pos, sub_pos]
  constructor <;> intro h <;> nlinarith

/-! ### Zero-forcing inter-cell interference cancellation at RIS2 -/

/-- Effective `2 × L` BS2-RIS2-user transmission channel matrix whose rows contain the elementwise
products `h2 l * tc l` (for CCU1, row `0`) and `h2 l * te l` (for CEU1, row `1`). -/
def effectiveTransmissionMatrix {L : ℕ} (h2 tc te : Fin L → ℂ) : Matrix (Fin 2) (Fin L) ℂ :=
  Matrix.of fun u l ↦ if u = 0 then h2 l * tc l else h2 l * te l

/-- Definitional unfolding of `effectiveTransmissionMatrix`. -/
theorem effectiveTransmissionMatrix_def {L : ℕ} (h2 tc te : Fin L → ℂ) :
    effectiveTransmissionMatrix h2 tc te =
      Matrix.of fun u l ↦ if u = 0 then h2 l * tc l else h2 l * te l := by
  rfl

/-- Row `0` (CCU1) entry of `effectiveTransmissionMatrix`. -/
@[simp, grind =]
theorem effectiveTransmissionMatrix_zero {L : ℕ} (h2 tc te : Fin L → ℂ) (l : Fin L) :
    effectiveTransmissionMatrix h2 tc te 0 l = h2 l * tc l := by
  rfl

/-- Row `1` (CEU1) entry of `effectiveTransmissionMatrix`. -/
@[simp, grind =]
theorem effectiveTransmissionMatrix_one {L : ℕ} (h2 tc te : Fin L → ℂ) (l : Fin L) :
    effectiveTransmissionMatrix h2 tc te 1 l = h2 l * te l := by
  rfl

/-- Row `0` of `effectiveTransmissionMatrix h2 tc te *ᵥ Φ` equals the cascaded RIS channel gain
`risCascadedForm tc (Matrix.diagonal Φ) h2` for CCU1. -/
theorem effectiveTransmissionMatrix_mulVec_zero {L : ℕ} (h2 tc te Φ : Fin L → ℂ) :
    (effectiveTransmissionMatrix h2 tc te *ᵥ Φ) 0 =
      risCascadedForm tc (Matrix.diagonal Φ) h2 := by
  simp [Matrix.mulVec, dotProduct, risCascadedForm_diagonal]

/-- Row `1` of `effectiveTransmissionMatrix h2 tc te *ᵥ Φ` equals the cascaded RIS channel gain
`risCascadedForm te (Matrix.diagonal Φ) h2` for CEU1. -/
theorem effectiveTransmissionMatrix_mulVec_one {L : ℕ} (h2 tc te Φ : Fin L → ℂ) :
    (effectiveTransmissionMatrix h2 tc te *ᵥ Φ) 1 =
      risCascadedForm te (Matrix.diagonal Φ) h2 := by
  simp [Matrix.mulVec, dotProduct, risCascadedForm_diagonal]

/-- Two-element inter-cell interference cancellation target vector `I_{2,1}` with components
`-√(εIntC / εTransC) * wIntC` (at CCU1) and `-√(εIntE / εTransE) * wIntE` (at CEU1). -/
noncomputable def interferenceCancellationTarget (εIntC εTransC : ℝ) (wIntC : ℂ)
    (εIntE εTransE : ℝ) (wIntE : ℂ) : Fin 2 → ℂ :=
  fun u ↦
    if u = 0 then -(pathLossRatioSqrt εIntC εTransC : ℂ) * wIntC
    else -(pathLossRatioSqrt εIntE εTransE : ℂ) * wIntE

/-- Definitional unfolding of `interferenceCancellationTarget`. -/
theorem interferenceCancellationTarget_def (εIntC εTransC : ℝ) (wIntC : ℂ)
    (εIntE εTransE : ℝ) (wIntE : ℂ) :
    interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE =
      fun u ↦
        if u = 0 then -(pathLossRatioSqrt εIntC εTransC : ℂ) * wIntC
        else -(pathLossRatioSqrt εIntE εTransE : ℂ) * wIntE := by
  rfl

/-- Component `0` (CCU1) of `interferenceCancellationTarget`. -/
@[simp, grind =]
theorem interferenceCancellationTarget_zero (εIntC εTransC : ℝ) (wIntC : ℂ)
    (εIntE εTransE : ℝ) (wIntE : ℂ) :
    interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE 0 =
      -(pathLossRatioSqrt εIntC εTransC : ℂ) * wIntC := by
  rfl

/-- Component `1` (CEU1) of `interferenceCancellationTarget`. -/
@[simp, grind =]
theorem interferenceCancellationTarget_one (εIntC εTransC : ℝ) (wIntC : ℂ)
    (εIntE εTransE : ℝ) (wIntE : ℂ) :
    interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE 1 =
      -(pathLossRatioSqrt εIntE εTransE : ℂ) * wIntE := by
  rfl

/-- Helper lemma equating a single user's zero-forcing linear equation to vanishing of its
inter-cell interference signal for nonzero transmit amplitude `p`. -/
private theorem singleUser_zeroForcing_iff_interference_eq_zero {L : ℕ} {εInt εTrans : ℝ}
    (hI : 0 ≤ εInt) (hT : 0 < εTrans) (wInt : ℂ) (h2 t Φ : Fin L → ℂ) {p : ℂ} (hp : p ≠ 0) :
    risCascadedForm t (Matrix.diagonal Φ) h2 = -(pathLossRatioSqrt εInt εTrans : ℂ) * wInt ↔
      interCellInterferenceSignal εInt wInt εTrans t (Matrix.diagonal Φ) h2 p = 0 := by
  have hsqrtT : (Real.sqrt εTrans : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have hratio :
      (Real.sqrt εTrans : ℂ) * (pathLossRatioSqrt εInt εTrans : ℂ) = (Real.sqrt εInt : ℂ) := by
    rw [pathLossRatioSqrt_def, Real.sqrt_div hI]
    exact_mod_cast mul_div_cancel₀ (Real.sqrt εInt) (Real.sqrt_pos.mpr hT).ne'
  rw [interCellInterferenceSignal_def]
  have hfactor :
      (Real.sqrt εInt : ℂ) * wInt * p +
          (Real.sqrt εTrans : ℂ) * risCascadedForm t (Matrix.diagonal Φ) h2 * p =
        (Real.sqrt εTrans : ℂ) *
          (risCascadedForm t (Matrix.diagonal Φ) h2 -
            (-(pathLossRatioSqrt εInt εTrans : ℂ) * wInt)) * p := by
    calc
      (Real.sqrt εInt : ℂ) * wInt * p +
          (Real.sqrt εTrans : ℂ) * risCascadedForm t (Matrix.diagonal Φ) h2 * p
        = ((Real.sqrt εTrans : ℂ) * (pathLossRatioSqrt εInt εTrans : ℂ)) * wInt * p +
            (Real.sqrt εTrans : ℂ) * risCascadedForm t (Matrix.diagonal Φ) h2 * p := by
          rw [hratio]
      _ = (Real.sqrt εTrans : ℂ) *
            (risCascadedForm t (Matrix.diagonal Φ) h2 -
              (-(pathLossRatioSqrt εInt εTrans : ℂ) * wInt)) * p := by
          ring
  rw [hfactor, mul_eq_zero, mul_eq_zero, or_iff_left hp, or_iff_right hsqrtT, sub_eq_zero]

/-- For nonzero transmit power factor `p`, the zero-forcing matrix equation
`effectiveTransmissionMatrix h2 tc te *ᵥ Φ = interferenceCancellationTarget ...` holds if and only
if the inter-cell interference signals at both CCU1 and CEU1 vanish simultaneously. -/
theorem zeroForcingEquation_iff_interference_eq_zero {L : ℕ}
    {εIntC εTransC εIntE εTransE : ℝ} (hIC : 0 ≤ εIntC) (hTC : 0 < εTransC)
    (hIE : 0 ≤ εIntE) (hTE : 0 < εTransE) (wIntC wIntE : ℂ) (h2 tc te Φ : Fin L → ℂ)
    {p : ℂ} (hp : p ≠ 0) :
    effectiveTransmissionMatrix h2 tc te *ᵥ Φ =
        interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE ↔
      interCellInterferenceSignal εIntC wIntC εTransC tc (Matrix.diagonal Φ) h2 p = 0 ∧
        interCellInterferenceSignal εIntE wIntE εTransE te (Matrix.diagonal Φ) h2 p = 0 := by
  rw [funext_iff, Fin.forall_fin_two, effectiveTransmissionMatrix_mulVec_zero,
    effectiveTransmissionMatrix_mulVec_one, interferenceCancellationTarget_zero,
    interferenceCancellationTarget_one,
    singleUser_zeroForcing_iff_interference_eq_zero hIC hTC wIntC h2 tc Φ hp,
    singleUser_zeroForcing_iff_interference_eq_zero hIE hTE wIntE h2 te Φ hp]

/-- Right-inverse (or pseudoinverse) zero-forcing transmission beamforming vector
`HRightInv *ᵥ I21` for an `L × 2` right inverse `HRightInv` of `effectiveTransmissionMatrix`. -/
noncomputable def zeroForcingRightInverseVec {L : ℕ}
    (HRightInv : Matrix (Fin L) (Fin 2) ℂ) (I21 : Fin 2 → ℂ) : Fin L → ℂ :=
  HRightInv *ᵥ I21

/-- Definitional unfolding of `zeroForcingRightInverseVec`. -/
theorem zeroForcingRightInverseVec_def {L : ℕ}
    (HRightInv : Matrix (Fin L) (Fin 2) ℂ) (I21 : Fin 2 → ℂ) :
    zeroForcingRightInverseVec HRightInv I21 = HRightInv *ᵥ I21 := by
  rfl

/-- If `HRightInv` is a right inverse of `effectiveTransmissionMatrix h2 tc te`, then
`zeroForcingRightInverseVec HRightInv I21` solves the zero-forcing equation
`effectiveTransmissionMatrix h2 tc te *ᵥ Φ = I21`. -/
theorem effectiveTransmissionMatrix_mulVec_zeroForcingRightInverseVec {L : ℕ}
    (h2 tc te : Fin L → ℂ) (HRightInv : Matrix (Fin L) (Fin 2) ℂ) (I21 : Fin 2 → ℂ)
    (hInv : effectiveTransmissionMatrix h2 tc te * HRightInv = 1) :
    effectiveTransmissionMatrix h2 tc te *ᵥ zeroForcingRightInverseVec HRightInv I21 = I21 := by
  rw [zeroForcingRightInverseVec_def, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

/-- Canonical Moore–Penrose right pseudoinverse `Hᴴ * (H * Hᴴ)⁻¹` of a `2 × L` effective
transmission matrix `H` (Eq. (17)). -/
noncomputable def zeroForcingPseudoinverse {L : ℕ} (H : Matrix (Fin 2) (Fin L) ℂ) :
    Matrix (Fin L) (Fin 2) ℂ :=
  Hᴴ * (H * Hᴴ)⁻¹

/-- Definitional unfolding of `zeroForcingPseudoinverse`. -/
theorem zeroForcingPseudoinverse_def {L : ℕ} (H : Matrix (Fin 2) (Fin L) ℂ) :
    zeroForcingPseudoinverse H = Hᴴ * (H * Hᴴ)⁻¹ := by
  rfl

/-- When `H * Hᴴ` is invertible (`IsUnit (H * Hᴴ).det`), the Moore–Penrose pseudoinverse
`zeroForcingPseudoinverse H` is a right inverse of `H`. -/
theorem mul_zeroForcingPseudoinverse {L : ℕ} (H : Matrix (Fin 2) (Fin L) ℂ)
    (hDet : IsUnit (H * Hᴴ).det) :
    H * zeroForcingPseudoinverse H = 1 := by
  rw [zeroForcingPseudoinverse_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (H * Hᴴ) hDet]

/-- When `H * Hᴴ` is invertible, `zeroForcingRightInverseVec (zeroForcingPseudoinverse H) I21`
solves the zero-forcing equation `H *ᵥ Φ = I21` for any `L`. -/
theorem effectiveTransmissionMatrix_mulVec_zeroForcingPseudoinverse {L : ℕ}
    (h2 tc te : Fin L → ℂ) (I21 : Fin 2 → ℂ)
    (hDet : IsUnit
      (effectiveTransmissionMatrix h2 tc te * (effectiveTransmissionMatrix h2 tc te)ᴴ).det) :
    effectiveTransmissionMatrix h2 tc te *ᵥ
        zeroForcingRightInverseVec
          (zeroForcingPseudoinverse (effectiveTransmissionMatrix h2 tc te)) I21 = I21 :=
  effectiveTransmissionMatrix_mulVec_zeroForcingRightInverseVec h2 tc te
    (zeroForcingPseudoinverse (effectiveTransmissionMatrix h2 tc te)) I21
    (mul_zeroForcingPseudoinverse (effectiveTransmissionMatrix h2 tc te) hDet)

/-- Square `2 × 2` matrix-inverse zero-forcing transmission beamforming vector `H⁻¹ *ᵥ I21` when
`L = 2`. -/
noncomputable def zeroForcingSquareInverseVec
    (H : Matrix (Fin 2) (Fin 2) ℂ) (I21 : Fin 2 → ℂ) : Fin 2 → ℂ :=
  H⁻¹ *ᵥ I21

/-- Definitional unfolding of `zeroForcingSquareInverseVec`. -/
theorem zeroForcingSquareInverseVec_def
    (H : Matrix (Fin 2) (Fin 2) ℂ) (I21 : Fin 2 → ℂ) :
    zeroForcingSquareInverseVec H I21 = H⁻¹ *ᵥ I21 := by
  rfl

/-- When the `2 × 2` effective transmission matrix `H` has invertible determinant,
`zeroForcingSquareInverseVec H I21` satisfies `H *ᵥ (H⁻¹ *ᵥ I21) = I21`. -/
theorem mulVec_zeroForcingSquareInverseVec
    (H : Matrix (Fin 2) (Fin 2) ℂ) (I21 : Fin 2 → ℂ) (hDet : IsUnit H.det) :
    H *ᵥ zeroForcingSquareInverseVec H I21 = I21 := by
  rw [zeroForcingSquareInverseVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hDet,
    Matrix.one_mulVec]

/-! ### Co-phased signal enhancement at RIS1 -/

/-- Effective BS1-RIS1-CCU1 reflection channel vector `l ↦ h1 l * rc l`. -/
def effectiveReflectionVec {L : ℕ} (h1 rc : Fin L → ℂ) : Fin L → ℂ :=
  fun l ↦ h1 l * rc l

/-- Definitional unfolding of `effectiveReflectionVec`. -/
theorem effectiveReflectionVec_def {L : ℕ} (h1 rc : Fin L → ℂ) :
    effectiveReflectionVec h1 rc = fun l ↦ h1 l * rc l := by
  rfl

/-- Coordinatewise evaluation of `effectiveReflectionVec`. -/
@[simp, grind =]
theorem effectiveReflectionVec_apply {L : ℕ} (h1 rc : Fin L → ℂ) (l : Fin L) :
    effectiveReflectionVec h1 rc l = h1 l * rc l := by
  rfl

/-- Effective composite desired channel at CCU1 combining the direct link `√εDirect * w` with the
RIS1-reflected sum `√εRefl * ∑ l, h1 l * rc l * β l * exp (I * θ l)`. -/
noncomputable def compositeReflectionChannel {L : ℕ} (εDirect : ℝ) (w : ℂ) (εRefl : ℝ)
    (h1 rc : Fin L → ℂ) (β θ : Fin L → ℝ) : ℂ :=
  (Real.sqrt εDirect : ℂ) * w +
    (Real.sqrt εRefl : ℂ) * ∑ l : Fin L, h1 l * rc l * (β l : ℂ) * risPhaseFactor (θ l)

/-- Definitional unfolding of `compositeReflectionChannel`. -/
theorem compositeReflectionChannel_def {L : ℕ} (εDirect : ℝ) (w : ℂ) (εRefl : ℝ)
    (h1 rc : Fin L → ℂ) (β θ : Fin L → ℝ) :
    compositeReflectionChannel εDirect w εRefl h1 rc β θ =
      (Real.sqrt εDirect : ℂ) * w +
        (Real.sqrt εRefl : ℂ) * ∑ l : Fin L, h1 l * rc l * (β l : ℂ) * risPhaseFactor (θ l) := by
  rfl

/-- The desired received signal with diagonal RIS reflection matrix `risCoeffVec β θ` factors as
`compositeReflectionChannel εDirect w εRefl h1 rc β θ * p`. -/
theorem desiredReceivedSignal_eq_compositeReflectionChannel_mul {L : ℕ} (εDirect : ℝ) (w : ℂ)
    (εRefl : ℝ) (h1 rc : Fin L → ℂ) (β θ : Fin L → ℝ) (p : ℂ) :
    desiredReceivedSignal εDirect w εRefl rc (Matrix.diagonal (risCoeffVec β θ)) h1 p =
      compositeReflectionChannel εDirect w εRefl h1 rc β θ * p := by
  rw [desiredReceivedSignal_def, risCascadedForm_diagonal, compositeReflectionChannel_def]
  have hsum :
      (∑ l : Fin L, h1 l * rc l * risCoeffVec β θ l) =
        ∑ l : Fin L, h1 l * rc l * (β l : ℂ) * risPhaseFactor (θ l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [risCoeffVec_apply]
    ring
  rw [hsum]
  ring

/-- Coherently boosted time-domain effective channel gain
`|h|_{1,1,c} = √εRefl * ∑ l, ‖h1 l * rc l * β l‖ + √εDirect * ‖w‖` at CCU1. -/
noncomputable def coherentCcuChannelGain {L : ℕ} (εDirect : ℝ) (w : ℂ) (εRefl : ℝ)
    (h1 rc : Fin L → ℂ) (β : Fin L → ℝ) : ℝ :=
  Real.sqrt εRefl * (∑ l : Fin L, ‖h1 l * rc l * (β l : ℂ)‖) + Real.sqrt εDirect * ‖w‖

/-- Definitional unfolding of `coherentCcuChannelGain`. -/
theorem coherentCcuChannelGain_def {L : ℕ} (εDirect : ℝ) (w : ℂ) (εRefl : ℝ)
    (h1 rc : Fin L → ℂ) (β : Fin L → ℝ) :
    coherentCcuChannelGain εDirect w εRefl h1 rc β =
      Real.sqrt εRefl * (∑ l : Fin L, ‖h1 l * rc l * (β l : ℂ)‖) + Real.sqrt εDirect * ‖w‖ := by
  rfl

/-- For every phase-shift vector `θ`, the magnitude of the composite reflection channel is bounded
above by the coherent CCU channel gain `coherentCcuChannelGain`. -/
theorem norm_compositeReflectionChannel_le_coherentCcuChannelGain {L : ℕ}
    (εDirect : ℝ) (w : ℂ) (εRefl : ℝ) (h1 rc : Fin L → ℂ) (β θ : Fin L → ℝ) :
    ‖compositeReflectionChannel εDirect w εRefl h1 rc β θ‖ ≤
      coherentCcuChannelGain εDirect w εRefl h1 rc β := by
  rw [compositeReflectionChannel_def, coherentCcuChannelGain_def, add_comm (Real.sqrt εRefl * _)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg εDirect)]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg εRefl)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg εRefl)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [norm_mul, norm_risPhaseFactor, mul_one]

/-- Reflection phase-shift formula `l ↦ arg(h1 l * rc l) - arg(w)` as printed in the source
text. -/
noncomputable def paperReflectionPhaseShift {L : ℕ} (h1 rc : Fin L → ℂ) (w : ℂ) : Fin L → ℝ :=
  fun l ↦ Complex.arg (effectiveReflectionVec h1 rc l) - Complex.arg w

/-- Definitional unfolding of `paperReflectionPhaseShift`. -/
theorem paperReflectionPhaseShift_def {L : ℕ} (h1 rc : Fin L → ℂ) (w : ℂ) :
    paperReflectionPhaseShift h1 rc w =
      fun l ↦ Complex.arg (effectiveReflectionVec h1 rc l) - Complex.arg w := by
  rfl

/-- Coordinatewise evaluation of `paperReflectionPhaseShift`. -/
@[simp, grind =]
theorem paperReflectionPhaseShift_apply {L : ℕ} (h1 rc : Fin L → ℂ) (w : ℂ) (l : Fin L) :
    paperReflectionPhaseShift h1 rc w l =
      Complex.arg (effectiveReflectionVec h1 rc l) - Complex.arg w := by
  rfl

/-- Co-phasing reflection phase-shift vector `l ↦ arg(w) - arg(h1 l * rc l)` aligning each
reflected path with the direct channel `w`. -/
noncomputable def cophasedReflectionPhaseShift {L : ℕ} (h1 rc : Fin L → ℂ) (w : ℂ) : Fin L → ℝ :=
  fun l ↦ Complex.arg w - Complex.arg (effectiveReflectionVec h1 rc l)

/-- Definitional unfolding of `cophasedReflectionPhaseShift`. -/
theorem cophasedReflectionPhaseShift_def {L : ℕ} (h1 rc : Fin L → ℂ) (w : ℂ) :
    cophasedReflectionPhaseShift h1 rc w =
      fun l ↦ Complex.arg w - Complex.arg (effectiveReflectionVec h1 rc l) := by
  rfl

/-- Coordinatewise evaluation of `cophasedReflectionPhaseShift`. -/
@[simp, grind =]
theorem cophasedReflectionPhaseShift_apply {L : ℕ} (h1 rc : Fin L → ℂ) (w : ℂ) (l : Fin L) :
    cophasedReflectionPhaseShift h1 rc w l =
      Complex.arg w - Complex.arg (effectiveReflectionVec h1 rc l) := by
  rfl

/-- The co-phasing reflection phase shift is the exact negation of `paperReflectionPhaseShift`. -/
theorem cophasedReflectionPhaseShift_eq_neg_paperReflectionPhaseShift {L : ℕ}
    (h1 rc : Fin L → ℂ) (w : ℂ) (l : Fin L) :
    cophasedReflectionPhaseShift h1 rc w l = -paperReflectionPhaseShift h1 rc w l := by
  simp [cophasedReflectionPhaseShift_apply, paperReflectionPhaseShift_apply]

/-- Helper identity: multiplying any complex number `z` by `risPhaseFactor (-Complex.arg z)` yields
its real norm `(‖z‖ : ℂ)`. -/
private theorem mul_risPhaseFactor_neg_arg (z : ℂ) :
    z * risPhaseFactor (-Complex.arg z) = (‖z‖ : ℂ) := by
  have hpolar : (‖z‖ : ℂ) * risPhaseFactor (Complex.arg z) = z := by
    rw [risPhaseFactor_def, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z
  calc
    z * risPhaseFactor (-Complex.arg z)
      = ((‖z‖ : ℂ) * risPhaseFactor (Complex.arg z)) * risPhaseFactor (-Complex.arg z) := by
        rw [hpolar]
    _ = (‖z‖ : ℂ) * risPhaseFactor (Complex.arg z + -Complex.arg z) := by
        rw [risPhaseFactor_add, mul_assoc]
    _ = (‖z‖ : ℂ) := by
        simp

/-- Under the co-phasing reflection phase shift `cophasedReflectionPhaseShift` and nonnegative
amplitudes `0 ≤ β l`, the composite reflection channel attains the coherent upper bound
`coherentCcuChannelGain`. -/
theorem norm_compositeReflectionChannel_cophased_eq {L : ℕ}
    (εDirect : ℝ) (w : ℂ) (εRefl : ℝ) (h1 rc : Fin L → ℂ) {β : Fin L → ℝ}
    (hβ : ∀ l, 0 ≤ β l) :
    ‖compositeReflectionChannel εDirect w εRefl h1 rc β (cophasedReflectionPhaseShift h1 rc w)‖ =
      coherentCcuChannelGain εDirect w εRefl h1 rc β := by
  have hw : w = (‖w‖ : ℂ) * risPhaseFactor (Complex.arg w) := by
    rw [risPhaseFactor_def, mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  have hterm : ∀ l : Fin L,
      h1 l * rc l * (β l : ℂ) * risPhaseFactor (cophasedReflectionPhaseShift h1 rc w l) =
        (‖h1 l * rc l * (β l : ℂ)‖ : ℂ) * risPhaseFactor (Complex.arg w) := by
    intro l
    rw [cophasedReflectionPhaseShift_apply, effectiveReflectionVec_apply, sub_eq_add_neg,
      risPhaseFactor_add]
    have h1rc : h1 l * rc l * risPhaseFactor (-Complex.arg (h1 l * rc l)) = (‖h1 l * rc l‖ : ℂ) :=
      mul_risPhaseFactor_neg_arg (h1 l * rc l)
    have hnormβ : (‖h1 l * rc l * (β l : ℂ)‖ : ℂ) = (‖h1 l * rc l‖ : ℂ) * (β l : ℂ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ l), Complex.ofReal_mul]
    calc
      h1 l * rc l * (β l : ℂ) *
          (risPhaseFactor (Complex.arg w) * risPhaseFactor (-Complex.arg (h1 l * rc l)))
        = (h1 l * rc l * risPhaseFactor (-Complex.arg (h1 l * rc l))) * (β l : ℂ) *
            risPhaseFactor (Complex.arg w) := by ring
      _ = (‖h1 l * rc l‖ : ℂ) * (β l : ℂ) * risPhaseFactor (Complex.arg w) := by rw [h1rc]
      _ = (‖h1 l * rc l * (β l : ℂ)‖ : ℂ) * risPhaseFactor (Complex.arg w) := by rw [hnormβ]
  have hfactor :
      compositeReflectionChannel εDirect w εRefl h1 rc β (cophasedReflectionPhaseShift h1 rc w) =
        ((coherentCcuChannelGain εDirect w εRefl h1 rc β : ℝ) : ℂ) *
          risPhaseFactor (Complex.arg w) := by
    rw [compositeReflectionChannel_def, coherentCcuChannelGain_def]
    have hsum :
        (∑ l : Fin L,
            h1 l * rc l * (β l : ℂ) * risPhaseFactor (cophasedReflectionPhaseShift h1 rc w l)) =
          (∑ l : Fin L, (‖h1 l * rc l * (β l : ℂ)‖ : ℂ)) * risPhaseFactor (Complex.arg w) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ hterm l
    nth_rw 1 [hw]
    rw [hsum]
    push_cast
    ring
  have hgain_nonneg : 0 ≤ coherentCcuChannelGain εDirect w εRefl h1 rc β := by
    rw [coherentCcuChannelGain_def]
    exact add_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [hfactor, norm_mul, norm_risPhaseFactor, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hgain_nonneg]

/-- For nonnegative amplitudes `0 ≤ β l`, `cophasedReflectionPhaseShift` maximizes the composite
reflection channel magnitude across all phase-shift vectors `θ` (Eq. (19)). -/
theorem norm_compositeReflectionChannel_le_cophased {L : ℕ}
    (εDirect : ℝ) (w : ℂ) (εRefl : ℝ) (h1 rc : Fin L → ℂ) {β : Fin L → ℝ}
    (hβ : ∀ l, 0 ≤ β l) (θ : Fin L → ℝ) :
    ‖compositeReflectionChannel εDirect w εRefl h1 rc β θ‖ ≤
      ‖compositeReflectionChannel εDirect w εRefl h1 rc β
        (cophasedReflectionPhaseShift h1 rc w)‖ :=
  (norm_compositeReflectionChannel_le_coherentCcuChannelGain εDirect w εRefl h1 rc β θ).trans_eq
    (norm_compositeReflectionChannel_cophased_eq εDirect w εRefl h1 rc hβ).symm

/-- Counterexample demonstrating that the printed phase-shift sign in `paperReflectionPhaseShift`
(`arg(h1 l * rc l) - arg(w)`) can cause destructive interference instead of achieving
`coherentCcuChannelGain`. -/
theorem paperReflectionPhaseShift_counterexample :
    ∃ (εDirect εRefl : ℝ) (w : ℂ) (h1 rc : Fin 1 → ℂ) (β : Fin 1 → ℝ),
      0 < εDirect ∧ 0 < εRefl ∧ ‖w‖ = 1 ∧
        (∀ l, ‖h1 l‖ = 1 ∧ ‖rc l‖ = 1 ∧ 0 < β l ∧ β l ≤ 1) ∧
        ‖compositeReflectionChannel εDirect w εRefl h1 rc β
            (paperReflectionPhaseShift h1 rc w)‖ ≠
          coherentCcuChannelGain εDirect w εRefl h1 rc β := by
  refine ⟨1, 1, 1, fun _ ↦ Complex.I, fun _ ↦ 1, fun _ ↦ 1,
    zero_lt_one, zero_lt_one, norm_one, ?_, ?_⟩
  · intro _
    exact ⟨Complex.norm_I, norm_one, zero_lt_one, le_rfl⟩
  · have hexp : risPhaseFactor (Real.pi / 2) = Complex.I := by
      rw [risPhaseFactor_def, mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.exp_pi_div_two_mul_I]
    have hcomp :
        compositeReflectionChannel 1 1 1 (fun _ : Fin 1 ↦ Complex.I) (fun _ : Fin 1 ↦ 1)
            (fun _ : Fin 1 ↦ 1)
            (paperReflectionPhaseShift (fun _ : Fin 1 ↦ Complex.I) (fun _ : Fin 1 ↦ 1) 1) = 0 := by
      simp [compositeReflectionChannel_def, paperReflectionPhaseShift_apply,
        effectiveReflectionVec_apply, hexp]
    have hgain :
        coherentCcuChannelGain 1 1 1 (fun _ : Fin 1 ↦ Complex.I) (fun _ : Fin 1 ↦ 1)
            (fun _ : Fin 1 ↦ 1) = 2 := by
      simp [coherentCcuChannelGain_def]
      norm_num
    rw [hcomp, hgain, norm_zero]
    norm_num

/-- Multi-element (`L ≥ 1`) counterexample demonstrating that the printed phase-shift sign in
`paperReflectionPhaseShift` (`arg(h1 l * rc l) - arg(w)`) fails Eq. (22) for every `0 < L`. -/
theorem paperReflectionPhaseShift_counterexample_of_pos {L : ℕ} (hL : 0 < L) :
    ∃ (εDirect εRefl : ℝ) (w : ℂ) (h1 rc : Fin L → ℂ) (β : Fin L → ℝ),
      0 < εDirect ∧ 0 < εRefl ∧ ‖w‖ = 1 ∧
        (∀ l, ‖h1 l‖ = 1 ∧ ‖rc l‖ = 1 ∧ 0 < β l ∧ β l ≤ 1) ∧
        ‖compositeReflectionChannel εDirect w εRefl h1 rc β
            (paperReflectionPhaseShift h1 rc w)‖ ≠
          coherentCcuChannelGain εDirect w εRefl h1 rc β := by
  refine ⟨1, 1, 1, fun _ ↦ Complex.I, fun _ ↦ 1, fun _ ↦ 1,
    zero_lt_one, zero_lt_one, norm_one, fun _ ↦ ⟨Complex.norm_I, norm_one, zero_lt_one, le_rfl⟩,
    ?_⟩
  have hexp : risPhaseFactor (Real.pi / 2) = Complex.I := by
    rw [risPhaseFactor_def, mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  have hcomp :
      compositeReflectionChannel 1 1 1 (fun _ : Fin L ↦ Complex.I) (fun _ : Fin L ↦ 1)
          (fun _ : Fin L ↦ 1)
          (paperReflectionPhaseShift (fun _ : Fin L ↦ Complex.I) (fun _ : Fin L ↦ 1) 1) =
        ((1 - (L : ℝ) : ℝ) : ℂ) := by
    simp [compositeReflectionChannel_def, paperReflectionPhaseShift_apply,
      effectiveReflectionVec_apply, hexp]
    ring
  have hgain :
      coherentCcuChannelGain 1 1 1 (fun _ : Fin L ↦ Complex.I) (fun _ : Fin L ↦ 1)
          (fun _ : Fin L ↦ 1) = 1 + (L : ℝ) := by
    simp [coherentCcuChannelGain_def]
    ring
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [hcomp, hgain, Complex.norm_real, Real.norm_eq_abs]
  exact ne_of_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-! ### Strong-LoS element-count feasibility analysis -/

/-- Strong-LoS minimum RIS element-count threshold
`max (√(εIntC / εTransC)) (√(εIntE / εTransE))`. -/
noncomputable def minElementsThreshold (εIntC εTransC εIntE εTransE : ℝ) : ℝ :=
  max (pathLossRatioSqrt εIntC εTransC) (pathLossRatioSqrt εIntE εTransE)

/-- Definitional unfolding of `minElementsThreshold`. -/
theorem minElementsThreshold_def (εIntC εTransC εIntE εTransE : ℝ) :
    minElementsThreshold εIntC εTransC εIntE εTransE =
      max (pathLossRatioSqrt εIntC εTransC) (pathLossRatioSqrt εIntE εTransE) := by
  rfl

/-- Unpacks the two-user zero-forcing vector equation into the row-`0` (CCU1) and row-`1` (CEU1)
scalar sum equations. -/
private theorem zeroForcing_rows_of_mulVec_eq {L : ℕ}
    {εIntC εTransC εIntE εTransE : ℝ} {wIntC wIntE : ℂ} {h2 tc te Φ : Fin L → ℂ}
    (hZF :
      effectiveTransmissionMatrix h2 tc te *ᵥ Φ =
        interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE) :
    (∑ l : Fin L, h2 l * tc l * Φ l) = -(pathLossRatioSqrt εIntC εTransC : ℂ) * wIntC ∧
      (∑ l : Fin L, h2 l * te l * Φ l) = -(pathLossRatioSqrt εIntE εTransE : ℂ) * wIntE := by
  have hrow0 := congr_fun hZF 0
  have hrow1 := congr_fun hZF 1
  rw [effectiveTransmissionMatrix_mulVec_zero, interferenceCancellationTarget_zero,
    risCascadedForm_diagonal] at hrow0
  rw [effectiveTransmissionMatrix_mulVec_one, interferenceCancellationTarget_one,
    risCascadedForm_diagonal] at hrow1
  exact ⟨hrow0, hrow1⟩

/-- In the unit-gain regime (`‖wInt‖ = ‖h2 l‖ = ‖t l‖ = 1`), any vector `Φ` satisfying a single
row's zero-forcing equation has `pathLossRatioSqrt εInt εTrans ≤ ∑ l, ‖Φ l‖`. -/
private theorem pathLossRatioSqrt_le_sum_norm_of_unitGain_row {L : ℕ}
    {εInt εTrans : ℝ} {wInt : ℂ} (hw : ‖wInt‖ = 1) {h2 t Φ : Fin L → ℂ}
    (hh2 : ∀ l, ‖h2 l‖ = 1) (ht : ∀ l, ‖t l‖ = 1)
    (hrow : (∑ l : Fin L, h2 l * t l * Φ l) = -(pathLossRatioSqrt εInt εTrans : ℂ) * wInt) :
    pathLossRatioSqrt εInt εTrans ≤ ∑ l : Fin L, ‖Φ l‖ := by
  have hnorm_rhs :
      ‖-(pathLossRatioSqrt εInt εTrans : ℂ) * wInt‖ = pathLossRatioSqrt εInt εTrans := by
    rw [norm_mul, norm_neg, hw, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (pathLossRatioSqrt_nonneg εInt εTrans)]
  calc
    pathLossRatioSqrt εInt εTrans
      = ‖∑ l : Fin L, h2 l * t l * Φ l‖ := by rw [hrow, hnorm_rhs]
    _ ≤ ∑ l : Fin L, ‖h2 l * t l * Φ l‖ := norm_sum_le _ _
    _ = ∑ l : Fin L, ‖Φ l‖ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [norm_mul, norm_mul, hh2 l, ht l, mul_one, one_mul]

/-- In the unit-gain strong-LoS regime (`‖wInt‖ = ‖h2 l‖ = ‖tc l‖ = ‖te l‖ = 1`), any passive
transmission vector `Φ` with `‖Φ l‖ ≤ 1` satisfying the two-user zero-forcing equation requires at
least `minElementsThreshold` RIS elements (`minElementsThreshold ≤ L`). -/
theorem minElementsThreshold_le_card_of_unitGain_zeroForcing {L : ℕ}
    {εIntC εTransC εIntE εTransE : ℝ} {wIntC wIntE : ℂ}
    (hwC : ‖wIntC‖ = 1) (hwE : ‖wIntE‖ = 1)
    {h2 tc te Φ : Fin L → ℂ}
    (hh2 : ∀ l, ‖h2 l‖ = 1) (htc : ∀ l, ‖tc l‖ = 1) (hte : ∀ l, ‖te l‖ = 1)
    (hΦ : ∀ l, ‖Φ l‖ ≤ 1)
    (hZF :
      effectiveTransmissionMatrix h2 tc te *ᵥ Φ =
        interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE) :
    minElementsThreshold εIntC εTransC εIntE εTransE ≤ (L : ℝ) := by
  rcases zeroForcing_rows_of_mulVec_eq hZF with ⟨hrow0, hrow1⟩
  have hsum_le : (∑ l : Fin L, ‖Φ l‖) ≤ (L : ℝ) := by
    calc
      (∑ l : Fin L, ‖Φ l‖) ≤ ∑ _l : Fin L, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ hΦ l
      _ = (L : ℝ) := by simp
  rw [minElementsThreshold_def, max_le_iff]
  exact ⟨(pathLossRatioSqrt_le_sum_norm_of_unitGain_row hwC hh2 htc hrow0).trans hsum_le,
    (pathLossRatioSqrt_le_sum_norm_of_unitGain_row hwE hh2 hte hrow1).trans hsum_le⟩

/-- In the unit-gain strong-LoS regime, any lossless STAR-RIS SSECB design that simultaneously
cancels inter-cell interference at CCU1 and CEU1 while allocating strictly positive reflection
amplitude `0 < βR l₀` at some RIS element `l₀` satisfies the strict element-count bound
`minElementsThreshold < L`. -/
theorem minElementsThreshold_lt_card_of_unitGain_ssecb {L : ℕ}
    {εIntC εTransC εIntE εTransE : ℝ} {wIntC wIntE : ℂ}
    (hwC : ‖wIntC‖ = 1) (hwE : ‖wIntE‖ = 1)
    {h2 tc te : Fin L → ℂ}
    (hh2 : ∀ l, ‖h2 l‖ = 1) (htc : ∀ l, ‖tc l‖ = 1) (hte : ∀ l, ‖te l‖ = 1)
    {βR βT θT : Fin L → ℝ}
    (hLossless : ∀ l, IsLosslessAmplitudePair (βR l) (βT l))
    (hReflPos : ∃ l, 0 < βR l)
    (hZF :
      effectiveTransmissionMatrix h2 tc te *ᵥ risCoeffVec βT θT =
        interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE) :
    minElementsThreshold εIntC εTransC εIntE εTransE < (L : ℝ) := by
  rcases hReflPos with ⟨l₀, hl₀⟩
  rcases zeroForcing_rows_of_mulVec_eq hZF with ⟨hrow0, hrow1⟩
  have hβT_le : ∀ l, βT l ≤ 1 := fun l ↦ (hLossless l).isPassiveAmplitudePair.right_le_one
  have hβT_lt : βT l₀ < 1 := by
    have hsq := (hLossless l₀).2.2
    have hβT_nonneg := (hLossless l₀).2.1
    nlinarith [sq_pos_of_pos hl₀]
  have hsum_lt : (∑ l : Fin L, ‖risCoeffVec βT θT l‖) < (L : ℝ) := by
    have hnorm_eq : (∑ l : Fin L, ‖risCoeffVec βT θT l‖) = ∑ l : Fin L, βT l :=
      Finset.sum_congr rfl fun l _ ↦ norm_risCoeffVec_apply θT l (hLossless l).2.1
    rw [hnorm_eq]
    calc
      (∑ l : Fin L, βT l) < ∑ _l : Fin L, (1 : ℝ) :=
        Finset.sum_lt_sum (fun l _ ↦ hβT_le l) ⟨l₀, Finset.mem_univ l₀, hβT_lt⟩
      _ = (L : ℝ) := by simp
  rw [minElementsThreshold_def, max_lt_iff]
  exact ⟨(pathLossRatioSqrt_le_sum_norm_of_unitGain_row hwC hh2 htc hrow0).trans_lt hsum_lt,
    (pathLossRatioSqrt_le_sum_norm_of_unitGain_row hwE hh2 hte hrow1).trans_lt hsum_lt⟩

/-- Contrapositive form of Remark 1 (`STAR_RIS_CoMP_SSEC_letter.tex:297–303`): in the
unit-gain strong-LoS regime, when `L ≤ minElementsThreshold`, no lossless SSECB design with
strictly positive reflection amplitude can cancel inter-cell interference at both CCU1 and
CEU1. -/
theorem not_exists_unitGain_ssecb_of_card_le_minElementsThreshold {L : ℕ}
    {εIntC εTransC εIntE εTransE : ℝ} {wIntC wIntE : ℂ}
    (hwC : ‖wIntC‖ = 1) (hwE : ‖wIntE‖ = 1)
    {h2 tc te : Fin L → ℂ}
    (hh2 : ∀ l, ‖h2 l‖ = 1) (htc : ∀ l, ‖tc l‖ = 1) (hte : ∀ l, ‖te l‖ = 1)
    (hL : (L : ℝ) ≤ minElementsThreshold εIntC εTransC εIntE εTransE) :
    ¬ ∃ (βR βT θT : Fin L → ℝ),
        (∀ l, IsLosslessAmplitudePair (βR l) (βT l)) ∧
        (∃ l, 0 < βR l) ∧
        effectiveTransmissionMatrix h2 tc te *ᵥ risCoeffVec βT θT =
          interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE := by
  rintro ⟨βR, βT, θT, hLossless, hReflPos, hZF⟩
  exact not_lt_of_ge hL
    (minElementsThreshold_lt_card_of_unitGain_ssecb hwC hwE hh2 htc hte hLossless hReflPos hZF)

/-- Rank-1 observation for literally identical all-ones channels (`h2 = tc = te = 1`,
`wIntC = wIntE = 1`): because rows `0` and `1` of `effectiveTransmissionMatrix` coincide, any
solution to the two-user zero-forcing system requires the CCU1 and CEU1 path-loss ratios to be
equal. -/
theorem allOnes_zeroForcing_requires_equal_targets {L : ℕ}
    {εIntC εTransC εIntE εTransE : ℝ} (Φ : Fin L → ℂ)
    (hZF :
      effectiveTransmissionMatrix (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) *ᵥ Φ =
        interferenceCancellationTarget εIntC εTransC 1 εIntE εTransE 1) :
    pathLossRatioSqrt εIntC εTransC = pathLossRatioSqrt εIntE εTransE := by
  rcases zeroForcing_rows_of_mulVec_eq hZF with ⟨hrow0, hrow1⟩
  have heq :
      -(pathLossRatioSqrt εIntC εTransC : ℂ) * 1 =
        -(pathLossRatioSqrt εIntE εTransE : ℂ) * 1 :=
    hrow0.symm.trans hrow1
  rw [mul_one, mul_one, neg_inj, Complex.ofReal_inj] at heq
  exact heq

/-- Constructive necessity and sufficiency for single-user unit-gain strong-LoS SSECB feasibility:
for `0 < L` and positive path losses `0 < εInt`, `0 < εTrans`, there exist lossless STAR-RIS
amplitudes `βR, βT` with strictly positive reflection and transmission on every element and phase
shifts `θT` cancelling the unit-gain inter-cell interference if and only if
`pathLossRatioSqrt εInt εTrans < L`. -/
theorem exists_singleUser_unitGain_ssecb_iff {L : ℕ} (hL : 0 < L)
    {εInt εTrans : ℝ} (hInt : 0 < εInt) (hTrans : 0 < εTrans) :
    (∃ (βR βT θT : Fin L → ℝ),
      (∀ l, IsLosslessAmplitudePair (βR l) (βT l) ∧ 0 < βR l ∧ 0 < βT l) ∧
        (∑ l : Fin L, risCoeffVec βT θT l) = -(pathLossRatioSqrt εInt εTrans : ℂ)) ↔
      pathLossRatioSqrt εInt εTrans < (L : ℝ) := by
  constructor
  · rintro ⟨βR, βT, θT, hAmp, hSum⟩
    let l₀ : Fin L := ⟨0, hL⟩
    have h₀ : 0 < βR l₀ := (hAmp l₀).2.1
    have hZF :
        effectiveTransmissionMatrix (fun _ : Fin L ↦ 1) (fun _ : Fin L ↦ 1) (fun _ : Fin L ↦ 1) *ᵥ
            risCoeffVec βT θT =
          interferenceCancellationTarget εInt εTrans 1 εInt εTrans 1 := by
      rw [funext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [effectiveTransmissionMatrix_mulVec_zero, interferenceCancellationTarget_zero,
          risCascadedForm_diagonal]
        simpa using hSum
      · rw [effectiveTransmissionMatrix_mulVec_one, interferenceCancellationTarget_one,
          risCascadedForm_diagonal]
        simpa using hSum
    have hlt :=
      minElementsThreshold_lt_card_of_unitGain_ssecb norm_one norm_one
        (fun _ ↦ norm_one) (fun _ ↦ norm_one) (fun _ ↦ norm_one)
        (fun l ↦ (hAmp l).1) ⟨l₀, h₀⟩ hZF
    simpa [minElementsThreshold_def] using hlt
  · intro hlt
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hratio_pos : 0 < pathLossRatioSqrt εInt εTrans := pathLossRatioSqrt_pos hInt hTrans
    let b : ℝ := pathLossRatioSqrt εInt εTrans / (L : ℝ)
    have hb_pos : 0 < b := div_pos hratio_pos hL_pos
    have hb_lt_one : b < 1 := (div_lt_one hL_pos).mpr hlt
    refine ⟨fun _ ↦ losslessReflectionAmplitude b, fun _ ↦ b, fun _ ↦ Real.pi, ?_, ?_⟩
    · intro _
      refine ⟨isLosslessAmplitudePair_losslessReflectionAmplitude hb_pos.le hb_lt_one.le, ?_,
        hb_pos⟩
      exact (losslessReflectionAmplitude_pos_iff hb_pos.le hb_lt_one.le).mpr hb_lt_one
    · simp only [risCoeffVec_apply, risPhaseFactor_pi, mul_neg, mul_one, Finset.sum_neg_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, neg_inj]
      dsimp [b]
      push_cast
      exact mul_div_cancel₀ (pathLossRatioSqrt εInt εTrans : ℂ) (by exact_mod_cast hL_pos.ne')

/-- Non-degenerate two-user joint-hypothesis witness (`L = 2`, distinct path-loss ratios
`1 / 2 ≠ 1 / 3`) showing that all hypotheses of `minElementsThreshold_lt_card_of_unitGain_ssecb`
hold simultaneously under unit-modulus strong-LoS channels and lossless SSECB amplitudes. -/
theorem exists_twoUser_unitGain_ssecb_witness :
    ∃ (εIntC εTransC εIntE εTransE : ℝ) (wIntC wIntE : ℂ)
      (h2 tc te : Fin 2 → ℂ) (βR βT θT : Fin 2 → ℝ),
      0 < εIntC ∧ 0 < εTransC ∧ 0 < εIntE ∧ 0 < εTransE ∧
        pathLossRatioSqrt εIntC εTransC ≠ pathLossRatioSqrt εIntE εTransE ∧
        ‖wIntC‖ = 1 ∧ ‖wIntE‖ = 1 ∧
        (∀ l, ‖h2 l‖ = 1) ∧ (∀ l, ‖tc l‖ = 1) ∧ (∀ l, ‖te l‖ = 1) ∧
        (∀ l, IsLosslessAmplitudePair (βR l) (βT l) ∧ 0 < βR l ∧ 0 < βT l) ∧
        effectiveTransmissionMatrix h2 tc te *ᵥ risCoeffVec βT θT =
          interferenceCancellationTarget εIntC εTransC wIntC εIntE εTransE wIntE := by
  let βT : Fin 2 → ℝ := ![5 / 12, 1 / 12]
  refine ⟨1, 4, 1, 9, 1, 1, fun _ ↦ 1, ![1, 1], ![1, -1],
    fun l ↦ losslessReflectionAmplitude (βT l), βT, fun _ ↦ Real.pi, ?_⟩
  have hRatioC : pathLossRatioSqrt 1 4 = 1 / 2 := by
    rw [pathLossRatioSqrt_def, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hRatioE : pathLossRatioSqrt 1 9 = 1 / 3 := by
    rw [pathLossRatioSqrt_def, show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, norm_one, norm_one,
    fun _ ↦ norm_one, ?_, ?_, ?_, ?_⟩
  · rw [hRatioC, hRatioE]
    norm_num
  · intro l
    fin_cases l <;> simp
  · intro l
    fin_cases l <;> simp
  · intro l
    fin_cases l
    · refine ⟨isLosslessAmplitudePair_losslessReflectionAmplitude
        (by norm_num [βT]) (by norm_num [βT]),
        (losslessReflectionAmplitude_pos_iff (by norm_num [βT]) (by norm_num [βT])).mpr
          (by norm_num [βT]), by norm_num [βT]⟩
    · refine ⟨isLosslessAmplitudePair_losslessReflectionAmplitude
        (by norm_num [βT]) (by norm_num [βT]),
        (losslessReflectionAmplitude_pos_iff (by norm_num [βT]) (by norm_num [βT])).mpr
          (by norm_num [βT]), by norm_num [βT]⟩
  · rw [funext_iff, Fin.forall_fin_two]
    constructor
    · rw [effectiveTransmissionMatrix_mulVec_zero, interferenceCancellationTarget_zero,
        risCascadedForm_diagonal, hRatioC]
      simp [βT, Fin.sum_univ_two]
      norm_num
    · rw [effectiveTransmissionMatrix_mulVec_one, interferenceCancellationTarget_one,
        risCascadedForm_diagonal, hRatioE]
      simp [βT, Fin.sum_univ_two]
      norm_num

attribute [nolint defsWithUnderscore]
  risDiagMatrix
  risCascadedForm
  desiredReceivedSignal
  interCellInterferenceSignal
  receivedUserSignal
  IsPassiveAmplitudePair
  IsLosslessAmplitudePair
  losslessReflectionAmplitude
  effectiveTransmissionMatrix
  interferenceCancellationTarget
  zeroForcingRightInverseVec
  zeroForcingPseudoinverse
  zeroForcingSquareInverseVec
  effectiveReflectionVec
  compositeReflectionChannel
  coherentCcuChannelGain
  paperReflectionPhaseShift
  cophasedReflectionPhaseShift
  minElementsThreshold

end Papers.arxiv_2105_00404
