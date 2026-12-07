module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Volodymyr Shyianov, Faouzi
   Bellili, Amine Mezghani, Robert W. Heath, "Achievable Rate of Near-Field Communications Based
   on Physically Consistent Models", arXiv:2111.08928 (v2), https://arxiv.org/abs/2111.08928.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08928.ChuAntennaCircuit

/-!
# Circuit-Theoretic Noisy SISO Communication System Model

This module formalizes Section III of Akrout et al. (`arXiv:2111.08928v2`), including the Nyquist
thermal noise power spectral densities and covariance matrix, the receive low-noise amplifier
(LNA) model, the affine noisy two-port relation, and Kirchhoff's voltage law (KVL) derivation of
the effective SISO channel transfer function $H(f)$ and output noise $W(f)$ across both the
reciprocal near-field and unilateral far-field regimes, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08928.thermalNoisePSD`, `thermalNoiseCovarianceMatrix`, `lnaVoltage`,
  `lnaIntrinsicNoisePSD`, `noisyTwoPortVoltage`: Nyquist thermal noise power spectral densities,
  low-noise amplifier (LNA) gain and intrinsic noise PSD, and affine noisy two-port relation.
* `Papers.arxiv_2111_08928.sisoDeterminant`, `sisoChannelTransfer`, `sisoOutputNoise`,
  `sisoOutputVoltage`, `sisoOutputVoltageLiteralEq10`,
  `sisoOutputVoltage_eq_input_output_relationship`, `kvl_siso_output_voltage`,
  `kvl_siso_output_voltage_of_noisyTwoPortVoltage`,
  `kvl_siso_output_voltage_literal_eq9_ne`, `sisoOutputVoltageLiteralEq10_eq_of_reciprocal`,
  `sisoOutputVoltageLiteralEq10_unilateral_ne_sisoOutputVoltage`: channel transfer function $H(f)$,
  output noise $W(f)$, exact algebraic derivation of the output voltage
  $V_{\mathrm{R}}(f) = H(f) V_{\mathrm{T}}(f) + W(f)$ from the noisy two-port KVL equations in both
  the reciprocal near-field ($Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$) and unilateral far-field
  ($Z_{\mathrm{TR}} = 0$) regimes, and errata counterexamples for literal Eqs. (9)–(10).

## Source correspondence

* Section III.A–B (``, ``,
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``, ``,
  ``, ``,
  ``, Fig. 3, Eqs. (5)–(12b), Figs. 4–5,
  lines 322–473): `thermalNoisePSD`, `thermalNoiseCovarianceMatrix`,
  `thermalNoiseCovarianceMatrix_zero_one_eq_zero_of_unilateral`, `lnaVoltage`,
  `lnaIntrinsicNoisePSD`, `noisyTwoPortVoltage`, `sisoDeterminant`, `sisoChannelTransfer`,
  `sisoOutputNoise`, `sisoOutputVoltage`, `sisoOutputVoltageLiteralEq10`,
  `sisoOutputVoltage_eq_input_output_relationship`, `kvl_siso_output_voltage`,
  `kvl_siso_output_voltage_of_noisyTwoPortVoltage`.

## Formalization Notes

* In Section III.A, Eq. (9) (``, line 409) writes the affine noisy
  two-port relation with $+\widetilde{V}_{\mathrm{N,T}}$ in the first component, whereas the
  circuit diagram Fig. 3 (`figures/siso-system.tex`, line 6) places the transmit extrinsic noise
  source with series polarity such that $V_1' = V_1 - \widetilde{V}_{\mathrm{N,T}}$; moreover, the
  intermediate display Eq. (10) (``, line 427) prints
  $Z_{\mathrm{TR}}(f)(V_{\mathrm{T}}(f) + \widetilde{V}_{\mathrm{N,T}}(f))$ in the numerator in
  place of $Z_{\mathrm{RT}}(f)(V_{\mathrm{T}}(f) + \widetilde{V}_{\mathrm{N,T}}(f))$ as in Eqs.
  (12a)–(12b) (``, ``, lines 436–437). Using literal
  $+\widetilde{V}_{\mathrm{N,T}}$ flips the sign of $\widetilde{V}_{\mathrm{N,T}}$ in Eqs. (10) and
  (12b) (`kvl_siso_output_voltage_literal_eq9_ne`), while using $Z_{\mathrm{TR}}$ in the numerator
  of Eq. (10) causes the signal term to vanish identically under the unilateral far-field
  approximation $Z_{\mathrm{TR}} = 0$
  (`sisoOutputVoltageLiteralEq10_unilateral_ne_sisoOutputVoltage`). We connect
  `noisyTwoPortVoltage` with noise vector $![-\widetilde{V}_{\mathrm{N,T}},
  \widetilde{V}_{\mathrm{N,R}}]$ directly to `kvl_siso_output_voltage` in
  `kvl_siso_output_voltage_of_noisyTwoPortVoltage` and prove agreement of Eq. (10) with Eqs.
  (11)–(12b) in the reciprocal regime (`sisoOutputVoltageLiteralEq10_eq_of_reciprocal`).
-/

public section

namespace Papers.arxiv_2111_08928

/-! ### Section III: Noisy SISO Circuit Model and KVL Input-Output Derivation -/

/-- Nyquist thermal noise power spectral density $S(f) = 4 k_{\mathrm{b}} T \Re[Z(f)]$ associated
with a passive impedance $Z$ at absolute temperature $T$ with Boltzmann constant $k_{\mathrm{b}}$.
-/
def thermalNoisePSD (k_b T : ℝ) (Z : ℂ) : ℝ :=
  4 * k_b * T * Z.re

/-- Unfolding lemma for `thermalNoisePSD`. -/
theorem thermalNoisePSD_def (k_b T : ℝ) (Z : ℂ) :
    thermalNoisePSD k_b T Z = 4 * k_b * T * Z.re := by
  rfl

/-- The $2 \times 2$ Nyquist thermal noise power spectral density covariance matrix
$4 k_{\mathrm{b}} T \Re[\mathbf{Z}_{\mathrm{SISO}}]$ of the transmit and receive extrinsic antenna
noise voltages. -/
def thermalNoiseCovarianceMatrix (k_b T : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => thermalNoisePSD k_b T Z_T
    | 0, 1 => thermalNoisePSD k_b T Z_TR
    | 1, 0 => thermalNoisePSD k_b T Z_RT
    | 1, 1 => thermalNoisePSD k_b T Z_R

/-- Unfolding lemma for `thermalNoiseCovarianceMatrix`. -/
theorem thermalNoiseCovarianceMatrix_def (k_b T : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    thermalNoiseCovarianceMatrix k_b T Z_T Z_TR Z_RT Z_R =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => thermalNoisePSD k_b T Z_T
        | 0, 1 => thermalNoisePSD k_b T Z_TR
        | 1, 0 => thermalNoisePSD k_b T Z_RT
        | 1, 1 => thermalNoisePSD k_b T Z_R := by
  rfl

/-- Entry $(0, 0)$ of `thermalNoiseCovarianceMatrix` is the transmit thermal noise PSD. -/
@[simp, grind =]
theorem thermalNoiseCovarianceMatrix_zero_zero (k_b T : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    thermalNoiseCovarianceMatrix k_b T Z_T Z_TR Z_RT Z_R 0 0 = thermalNoisePSD k_b T Z_T := by
  rfl

/-- Entry $(0, 1)$ of `thermalNoiseCovarianceMatrix` is the transmit-receive cross-PSD. -/
@[simp, grind =]
theorem thermalNoiseCovarianceMatrix_zero_one (k_b T : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    thermalNoiseCovarianceMatrix k_b T Z_T Z_TR Z_RT Z_R 0 1 = thermalNoisePSD k_b T Z_TR := by
  rfl

/-- Entry $(1, 0)$ of `thermalNoiseCovarianceMatrix` is the receive-transmit cross-PSD. -/
@[simp, grind =]
theorem thermalNoiseCovarianceMatrix_one_zero (k_b T : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    thermalNoiseCovarianceMatrix k_b T Z_T Z_TR Z_RT Z_R 1 0 = thermalNoisePSD k_b T Z_RT := by
  rfl

/-- Entry $(1, 1)$ of `thermalNoiseCovarianceMatrix` is the receive thermal noise PSD. -/
@[simp, grind =]
theorem thermalNoiseCovarianceMatrix_one_one (k_b T : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    thermalNoiseCovarianceMatrix k_b T Z_T Z_TR Z_RT Z_R 1 1 = thermalNoisePSD k_b T Z_R := by
  rfl

/-- Under the unilateral (far-field) approximation $Z_{\mathrm{TR}} = 0$, the transmit-receive
thermal noise cross-correlation vanishes. -/
theorem thermalNoiseCovarianceMatrix_zero_one_eq_zero_of_unilateral
    (k_b T : ℝ) (Z_T Z_RT Z_R : ℂ) :
    thermalNoiseCovarianceMatrix k_b T Z_T 0 Z_RT Z_R 0 1 = 0 := by
  simp [thermalNoiseCovarianceMatrix, thermalNoisePSD]

/-- Receive low-noise amplifier (LNA) output voltage $V_{\mathrm{LNA}}(f) = \beta V_2'(f)$ with
frequency-flat voltage gain $\beta$. -/
def lnaVoltage (β : ℝ) (V₂' : ℂ) : ℂ :=
  (β : ℂ) * V₂'

/-- Unfolding lemma for `lnaVoltage`. -/
theorem lnaVoltage_def (β : ℝ) (V₂' : ℂ) : lnaVoltage β V₂' = (β : ℂ) * V₂' := by
  rfl

/-- Intrinsic noise power spectral density $4 k_{\mathrm{b}} T R_{\mathrm{in}} (N_{\mathrm{f}} - 1)$
of a receive LNA with input resistance $R_{\mathrm{in}}$ and noise figure $N_{\mathrm{f}}$. -/
def lnaIntrinsicNoisePSD (k_b T R_in N_f : ℝ) : ℝ :=
  4 * k_b * T * R_in * (N_f - 1)

/-- Unfolding lemma for `lnaIntrinsicNoisePSD`. -/
theorem lnaIntrinsicNoisePSD_def (k_b T R_in N_f : ℝ) :
    lnaIntrinsicNoisePSD k_b T R_in N_f = 4 * k_b * T * R_in * (N_f - 1) := by
  rfl

/-- Affine noisy two-port voltage vector $\mathbf{V}' = \mathbf{Z} \mathbf{I} +
\widetilde{\mathbf{V}}_{\mathrm{N}}$ incorporating additive extrinsic port noise voltages. -/
def noisyTwoPortVoltage (Z : Matrix (Fin 2) (Fin 2) ℂ) (I V_N : Fin 2 → ℂ) : Fin 2 → ℂ :=
  Z.mulVec I + V_N

/-- Unfolding lemma for `noisyTwoPortVoltage`. -/
theorem noisyTwoPortVoltage_def (Z : Matrix (Fin 2) (Fin 2) ℂ) (I V_N : Fin 2 → ℂ) :
    noisyTwoPortVoltage Z I V_N = Z.mulVec I + V_N := by
  rfl

/-- Transmit port voltage equation of a noisy two-port SISO network. -/
@[simp, grind =]
theorem noisyTwoPortVoltage_zero (Z_T Z_TR Z_RT Z_R : ℂ) (I V_N : Fin 2 → ℂ) :
    noisyTwoPortVoltage (twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R) I V_N 0 =
      Z_T * I 0 + Z_TR * I 1 + V_N 0 := by
  simp [noisyTwoPortVoltage, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Receive port voltage equation of a noisy two-port SISO network. -/
@[simp, grind =]
theorem noisyTwoPortVoltage_one (Z_T Z_TR Z_RT Z_R : ℂ) (I V_N : Fin 2 → ℂ) :
    noisyTwoPortVoltage (twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R) I V_N 1 =
      Z_RT * I 0 + Z_R * I 1 + V_N 1 := by
  simp [noisyTwoPortVoltage, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Characteristic denominator $\Delta(f) = (R_{\mathrm{in}} + Z_{\mathrm{R}}(f))
(R + Z_{\mathrm{T}}(f)) - Z_{\mathrm{TR}}^2(f)$ of the terminated two-port SISO communication
circuit. -/
def sisoDeterminant (R R_in : ℝ) (Z_T Z_TR Z_R : ℂ) : ℂ :=
  ((R_in : ℂ) + Z_R) * ((R : ℂ) + Z_T) - Z_TR ^ 2

/-- Unfolding lemma for `sisoDeterminant`. -/
theorem sisoDeterminant_def (R R_in : ℝ) (Z_T Z_TR Z_R : ℂ) :
    sisoDeterminant R R_in Z_T Z_TR Z_R =
      ((R_in : ℂ) + Z_R) * ((R : ℂ) + Z_T) - Z_TR ^ 2 := by
  rfl

/-- Effective SISO wireless channel transfer function
$$H(f) = \frac{\beta R_{\mathrm{in}} Z_{\mathrm{RT}}(f)}{(R_{\mathrm{in}} + Z_{\mathrm{R}}(f))
(R + Z_{\mathrm{T}}(f)) - Z_{\mathrm{TR}}^2(f)}.$$ -/
noncomputable def sisoChannelTransfer (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) : ℂ :=
  (β * R_in : ℂ) * Z_RT / sisoDeterminant R R_in Z_T Z_TR Z_R

/-- Unfolding lemma for `sisoChannelTransfer`. -/
theorem sisoChannelTransfer_def (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R : ℂ) :
    sisoChannelTransfer β R R_in Z_T Z_TR Z_RT Z_R =
      (β * R_in : ℂ) * Z_RT / sisoDeterminant R R_in Z_T Z_TR Z_R := by
  rfl

/-- Effective SISO output noise voltage in the frequency domain:
$$W(f) = \widetilde{V}_{\mathrm{N,LNA}}(f) + \beta R_{\mathrm{in}}
\frac{Z_{\mathrm{RT}}(f) \widetilde{V}_{\mathrm{N,T}}(f) +
(R + Z_{\mathrm{T}}(f)) \widetilde{V}_{\mathrm{N,R}}(f)}{(R_{\mathrm{in}} + Z_{\mathrm{R}}(f))
(R + Z_{\mathrm{T}}(f)) - Z_{\mathrm{TR}}^2(f)}.$$ -/
noncomputable def sisoOutputNoise
    (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R V_NT V_NR V_NLNA : ℂ) : ℂ :=
  V_NLNA +
    (β * R_in : ℂ) * (Z_RT * V_NT + ((R : ℂ) + Z_T) * V_NR) /
      sisoDeterminant R R_in Z_T Z_TR Z_R

/-- Unfolding lemma for `sisoOutputNoise`. -/
theorem sisoOutputNoise_def
    (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R V_NT V_NR V_NLNA : ℂ) :
    sisoOutputNoise β R R_in Z_T Z_TR Z_RT Z_R V_NT V_NR V_NLNA =
      V_NLNA +
        (β * R_in : ℂ) * (Z_RT * V_NT + ((R : ℂ) + Z_T) * V_NR) /
          sisoDeterminant R R_in Z_T Z_TR Z_R := by
  rfl

/-- SISO receiver output voltage $V_{\mathrm{R}}(f) = H(f) V_{\mathrm{T}}(f) + W(f)$ expressed in
conventional wireless channel input-output form. -/
noncomputable def sisoOutputVoltage
    (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA : ℂ) : ℂ :=
  sisoChannelTransfer β R R_in Z_T Z_TR Z_RT Z_R * V_T +
    sisoOutputNoise β R R_in Z_T Z_TR Z_RT Z_R V_NT V_NR V_NLNA

/-- Unfolding lemma for `sisoOutputVoltage`. -/
theorem sisoOutputVoltage_def
    (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA : ℂ) :
    sisoOutputVoltage β R R_in Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA =
      sisoChannelTransfer β R R_in Z_T Z_TR Z_RT Z_R * V_T +
        sisoOutputNoise β R R_in Z_T Z_TR Z_RT Z_R V_NT V_NR V_NLNA := by
  rfl

/-- Algebraic equivalence between the conventional wireless channel decomposition
$V_{\mathrm{R}}(f) = H(f) V_{\mathrm{T}}(f) + W(f)$ and the combined fraction form of the circuit
input-output relationship. -/
theorem sisoOutputVoltage_eq_input_output_relationship
    (β R R_in : ℝ) (Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA : ℂ) :
    sisoOutputVoltage β R R_in Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA =
      V_NLNA +
        (β * R_in : ℂ) * (Z_RT * (V_T + V_NT) + ((R : ℂ) + Z_T) * V_NR) /
          sisoDeterminant R R_in Z_T Z_TR Z_R := by
  unfold sisoOutputVoltage sisoChannelTransfer sisoOutputNoise
  ring

/-- Kirchhoff's voltage law (KVL) derivation of the SISO input-output relationship: if the port
voltages $(V_1', V_2')$ and port currents $(I_1, I_2)$ satisfy the noisy two-port equations with
generator internal resistance $R$, receiver load resistance $R_{\mathrm{in}}$, and LNA output
relation $V_{\mathrm{R}} = \widetilde{V}_{\mathrm{N,LNA}} + \beta V_2'$, and if the network is
either reciprocal ($Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$, near-field) or unilateral
($Z_{\mathrm{TR}} = 0$, far-field) with nonzero circuit determinant, then
$V_{\mathrm{R}} = H(f) V_{\mathrm{T}}(f) + W(f)$. -/
theorem kvl_siso_output_voltage
    {β R R_in : ℝ} {Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA V₁' V₂' I₁ I₂ V_R : ℂ}
    (hV₁ : V₁' = Z_T * I₁ + Z_TR * I₂ - V_NT)
    (hV₂ : V₂' = Z_RT * I₁ + Z_R * I₂ + V_NR)
    (hGen : V₁' = V_T - (R : ℂ) * I₁)
    (hLoad : V₂' = -(R_in : ℂ) * I₂)
    (hLNA : V_R = V_NLNA + lnaVoltage β V₂')
    (hRecipOrUnilat : Z_TR = Z_RT ∨ Z_TR = 0)
    (hDet : sisoDeterminant R R_in Z_T Z_TR Z_R ≠ 0) :
    V_R = sisoOutputVoltage β R R_in Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA := by
  have hprod : Z_RT * Z_TR = Z_TR ^ 2 := by
    rcases hRecipOrUnilat with hsym | hzero
    · rw [hsym, sq]
    · rw [hzero, mul_zero, sq, mul_zero]
  have hI₂ :
      sisoDeterminant R R_in Z_T Z_TR Z_R * (-I₂) =
        Z_RT * (V_T + V_NT) + ((R : ℂ) + Z_T) * V_NR := by
    unfold sisoDeterminant
    linear_combination
      -Z_RT * hV₁ + ((R : ℂ) + Z_T) * hV₂ + Z_RT * hGen - ((R : ℂ) + Z_T) * hLoad - I₂ * hprod
  have hV₂' :
      V₂' =
        (R_in : ℂ) * (Z_RT * (V_T + V_NT) + ((R : ℂ) + Z_T) * V_NR) /
          sisoDeterminant R R_in Z_T Z_TR Z_R := by
    rw [eq_div_iff hDet]
    have hLoad' : V₂' = (R_in : ℂ) * (-I₂) := by linear_combination hLoad
    rw [hLoad']
    linear_combination (R_in : ℂ) * hI₂
  rw [sisoOutputVoltage_eq_input_output_relationship, hLNA, lnaVoltage, hV₂']
  ring

/-- Kirchhoff's voltage law (KVL) derivation of the SISO input-output relationship directly in
terms of the affine noisy two-port voltage vector `noisyTwoPortVoltage` with transmit noise series
polarity $-\widetilde{V}_{\mathrm{N,T}}$ and receive noise $+\widetilde{V}_{\mathrm{N,R}}$. -/
theorem kvl_siso_output_voltage_of_noisyTwoPortVoltage
    {β R R_in : ℝ} {Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA V₁' V₂' I₁ I₂ V_R : ℂ}
    (hPort :
      ![V₁', V₂'] =
        noisyTwoPortVoltage (twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R) ![I₁, I₂] ![-V_NT, V_NR])
    (hGen : V₁' = V_T - (R : ℂ) * I₁)
    (hLoad : V₂' = -(R_in : ℂ) * I₂)
    (hLNA : V_R = V_NLNA + lnaVoltage β V₂')
    (hRecipOrUnilat : Z_TR = Z_RT ∨ Z_TR = 0)
    (hDet : sisoDeterminant R R_in Z_T Z_TR Z_R ≠ 0) :
    V_R = sisoOutputVoltage β R R_in Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA := by
  have h0 : V₁' = Z_T * I₁ + Z_TR * I₂ - V_NT := by
    have h := congr_fun hPort 0
    simpa [sub_eq_add_neg] using h
  have h1 : V₂' = Z_RT * I₁ + Z_R * I₂ + V_NR := by
    have h := congr_fun hPort 1
    simpa using h
  exact kvl_siso_output_voltage h0 h1 hGen hLoad hLNA hRecipOrUnilat hDet

/-- Counterexample on positive physical parameters ($\beta = 1$, $R = 1$, $R_{\mathrm{in}} = 1$,
$Z_{\mathrm{T}} = Z_{\mathrm{TR}} = Z_{\mathrm{RT}} = Z_{\mathrm{R}} = 1$, $V_{\mathrm{T}} = 0$,
$V_{\mathrm{N,T}} = 1$, $V_{\mathrm{N,R}} = 0$, $V_{\mathrm{N,LNA}} = 0$): the unique KVL solution
$(V_1', V_2', I_1, I_2, V_{\mathrm{R}}) = (2/3, -1/3, -2/3, 1/3, -1/3)$ of the affine two-port
equation `noisyTwoPortVoltage` with literal $+\widetilde{V}_{\mathrm{N,T}}$ gives output voltage
$V_{\mathrm{R}} = -1 / 3$, whereas `sisoOutputVoltage` equals $1 / 3 \neq -1 / 3$. -/
theorem kvl_siso_output_voltage_literal_eq9_ne :
    ![(2 / 3 : ℂ), -1 / 3] =
        noisyTwoPortVoltage (twoPortImpedanceMatrix 1 1 1 1) ![-2 / 3, 1 / 3] ![1, 0] ∧
      (2 / 3 : ℂ) = 0 - (1 : ℂ) * (-2 / 3 : ℂ) ∧
      (-1 / 3 : ℂ) = -(1 : ℂ) * (1 / 3 : ℂ) ∧
      (-1 / 3 : ℂ) = 0 + lnaVoltage 1 (-1 / 3 : ℂ) ∧
      sisoOutputVoltage 1 1 1 1 1 1 1 0 (-1) 0 0 = -1 / 3 ∧
      sisoOutputVoltage 1 1 1 1 1 1 1 0 1 0 0 = 1 / 3 ∧
      (-1 / 3 : ℂ) ≠ sisoOutputVoltage 1 1 1 1 1 1 1 0 1 0 0 := by
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp <;> norm_num
  · unfold lnaVoltage
    norm_num
  · unfold sisoOutputVoltage sisoChannelTransfer sisoOutputNoise sisoDeterminant
    norm_num
  · unfold sisoOutputVoltage sisoChannelTransfer sisoOutputNoise sisoDeterminant
    norm_num
  · unfold sisoOutputVoltage sisoChannelTransfer sisoOutputNoise sisoDeterminant
    norm_num

/-- Literal combined fraction expression for the SISO receiver output voltage with
$Z_{\mathrm{TR}}$ in the numerator in place of $Z_{\mathrm{RT}}$:
$$V_{\mathrm{R}}^{\mathrm{lit}}(f) = \widetilde{V}_{\mathrm{N,LNA}}(f) + \beta R_{\mathrm{in}}
\frac{Z_{\mathrm{TR}}(f)(V_{\mathrm{T}}(f) + \widetilde{V}_{\mathrm{N,T}}(f)) +
(R + Z_{\mathrm{T}}(f)) \widetilde{V}_{\mathrm{N,R}}(f)}{(R_{\mathrm{in}} + Z_{\mathrm{R}}(f))
(R + Z_{\mathrm{T}}(f)) - Z_{\mathrm{TR}}^2(f)}.$$ -/
noncomputable def sisoOutputVoltageLiteralEq10
    (β R R_in : ℝ) (Z_T Z_TR Z_R V_T V_NT V_NR V_NLNA : ℂ) : ℂ :=
  V_NLNA +
    (β * R_in : ℂ) * (Z_TR * (V_T + V_NT) + ((R : ℂ) + Z_T) * V_NR) /
      sisoDeterminant R R_in Z_T Z_TR Z_R

/-- Unfolding lemma for `sisoOutputVoltageLiteralEq10`. -/
theorem sisoOutputVoltageLiteralEq10_def
    (β R R_in : ℝ) (Z_T Z_TR Z_R V_T V_NT V_NR V_NLNA : ℂ) :
    sisoOutputVoltageLiteralEq10 β R R_in Z_T Z_TR Z_R V_T V_NT V_NR V_NLNA =
      V_NLNA +
        (β * R_in : ℂ) * (Z_TR * (V_T + V_NT) + ((R : ℂ) + Z_T) * V_NR) /
          sisoDeterminant R R_in Z_T Z_TR Z_R := by
  rfl

/-- In the reciprocal regime $Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$, the literal fraction
`sisoOutputVoltageLiteralEq10` coincides with `sisoOutputVoltage`. -/
theorem sisoOutputVoltageLiteralEq10_eq_of_reciprocal
    (β R R_in : ℝ) {Z_T Z_TR Z_RT Z_R : ℂ} (V_T V_NT V_NR V_NLNA : ℂ)
    (hRecip : Z_TR = Z_RT) :
    sisoOutputVoltageLiteralEq10 β R R_in Z_T Z_TR Z_R V_T V_NT V_NR V_NLNA =
      sisoOutputVoltage β R R_in Z_T Z_TR Z_RT Z_R V_T V_NT V_NR V_NLNA := by
  rw [sisoOutputVoltage_eq_input_output_relationship, sisoOutputVoltageLiteralEq10, hRecip]

/-- In the unilateral far-field regime ($Z_{\mathrm{TR}} = 0$, $Z_{\mathrm{RT}} = 1$) on positive
physical parameters ($\beta = 1$, $R = 1$, $R_{\mathrm{in}} = 1$, $Z_{\mathrm{T}} = 1$,
$Z_{\mathrm{R}} = 1$, $V_{\mathrm{T}} = 1$, $V_{\mathrm{N,T}} = 0$, $V_{\mathrm{N,R}} = 0$,
$V_{\mathrm{N,LNA}} = 0$), `sisoOutputVoltageLiteralEq10` evaluates to $0$ whereas
`sisoOutputVoltage` evaluates to $1 / 4 \neq 0$. -/
theorem sisoOutputVoltageLiteralEq10_unilateral_ne_sisoOutputVoltage :
    sisoOutputVoltageLiteralEq10 1 1 1 1 0 1 1 0 0 0 = 0 ∧
      sisoOutputVoltage 1 1 1 1 0 1 1 1 0 0 0 = 1 / 4 ∧
      sisoOutputVoltageLiteralEq10 1 1 1 1 0 1 1 0 0 0 ≠
        sisoOutputVoltage 1 1 1 1 0 1 1 1 0 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sisoOutputVoltageLiteralEq10 sisoDeterminant
    norm_num
  · unfold sisoOutputVoltage sisoChannelTransfer sisoOutputNoise sisoDeterminant
    norm_num
  · unfold sisoOutputVoltageLiteralEq10 sisoOutputVoltage sisoChannelTransfer sisoOutputNoise
      sisoDeterminant
    norm_num

end Papers.arxiv_2111_08928
