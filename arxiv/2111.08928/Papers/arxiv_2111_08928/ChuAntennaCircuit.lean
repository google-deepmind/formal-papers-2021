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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Wave Parameters, Two-Port SISO Network, and Chu's $\mathrm{TM}_1$ Electric Antenna Circuit

This module formalizes the electromagnetic wave parameters, circuit-theoretic two-port SISO
network model, continuous-time frequency-domain achievable rate, and Chu's $\mathrm{TM}_1$
electric antenna equivalent RLC circuit from Sections I and II of Akrout et al.
(`arXiv:2111.08928v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08928.speedOfLight`, `wavelength`, `angularFrequency`, `wavenumber`,
  `waveImpedance`: electromagnetic wave and medium parameters and their basic identities.
* `Papers.arxiv_2111_08928.twoPortImpedanceMatrix`, `twoPortVoltage`: two-port SISO impedance
  matrix $\mathbf{Z}_{\mathrm{SISO}}$ and port voltage-current relation $\mathbf{V} = \mathbf{Z}
  \mathbf{I}$, together with symmetry (`isSymm_twoPortImpedanceMatrix_iff`) and diagonal
  (`isDiag_twoPortImpedanceMatrix_iff`) characterizations.
* `Papers.arxiv_2111_08928.sisoSpectralSNR`, `sisoAchievableRate`, `passband`,
  `sisoBandAchievableRate`, `sisoBandAchievableRate_eq_awgn`: continuous-time frequency-domain
  achievable rate of an additive Gaussian noise SISO channel and its reduction to the classical
  band-limited Shannon AWGN capacity formula.
* `Papers.arxiv_2111_08928.chuCapacitance`, `chuInductance`, `chuCapacitorImpedance`,
  `chuInductorImpedance`, `chuParallelLRImpedance`, `chuImpedance`, `chuImpedanceRational`:
  Chu's $\mathrm{TM}_1$ electric antenna equivalent RLC circuit components and input impedance.
* `Papers.arxiv_2111_08928.chuImpedance_eq_chuImpedanceRational`,
  `chuImpedance_eq_of_wavenumber`, `re_chuImpedance`, `im_chuImpedance`, `re_chuImpedance_pos`,
  `chuImpedance_eq_iff_eq`: rational and wavenumber representations of Chu's antenna input
  impedance, radiation resistance $R (ka)^2 / (1 + (ka)^2)$, reactance
  $-R / (ka (1 + (ka)^2))$, strict bounds $0 < \Re[Z] < R$, and injectivity in the sphere radius
  $a > 0$.
* `Papers.arxiv_2111_08928.chuModeVoltageLiteral`, `chuModeVoltage`, `chuModeCurrent`,
  `chuModeVoltage_div_neg_chuModeCurrent_eq_chuImpedance`,
  `chuModeVoltageLiteral_div_chuModeCurrent_ne_chuImpedance`: $\mathrm{TM}_1$ mode port voltage and
  current, repaired impedance ratio identity, and concrete errata counterexample for the literal
  printed expression.

## Source correspondence

* Section I (``, line 224): `speedOfLight`, `wavelength`, `angularFrequency`,
  `wavenumber`, `waveImpedance`, `wavenumber_eq_two_pi_div_wavelength`,
  `wavenumber_eq_angularFrequency_mul_sqrt`.
* Section II.A (``, ``,
  ``, Fig. 1, Eq. (1), lines 230–263): `twoPortImpedanceMatrix`,
  `twoPortVoltage`, `twoPortVoltage_zero`, `twoPortVoltage_one`,
  `isSymm_twoPortImpedanceMatrix_iff`, `isDiag_twoPortImpedanceMatrix_iff`.
* Section II.B (``, Eq. (2), lines 264–275): `sisoSpectralSNR`,
  `sisoAchievableRate`, `passband`, `sisoBandAchievableRate`, `sisoBandAchievableRate_eq_awgn`.
* Section II.C (``, ``, ``,
  Eqs. (3a)–(3b), Fig. 2, Eq. (4), lines 276–321): `chuCapacitance`, `chuInductance`,
  `chuCapacitorImpedance`, `chuInductorImpedance`, `chuParallelLRImpedance`, `chuImpedance`,
  `chuImpedanceRational`, `chuImpedance_eq_chuImpedanceRational`, `chuImpedance_eq_of_wavenumber`,
  `re_chuImpedance`, `im_chuImpedance`, `re_chuImpedance_pos`, `chuImpedance_eq_iff_eq`,
  `chuModeVoltageLiteral`, `chuModeVoltage`, `chuModeCurrent`,
  `chuModeVoltage_div_neg_chuModeCurrent_eq_chuImpedance`,
  `chuModeVoltageLiteral_div_chuModeCurrent_ne_chuImpedance`.

## Formalization Notes

* In Section II.C, Eq. (3a) (``, line 284 of `arXiv:2111.08928v2`),
  the third term inside the parenthetical factor of $V_1(f)$ is printed with an extra factor of $j$
  in the denominator as $1 + \frac{1}{jka} - \frac{1}{j(ka)^2}$ instead of $1 + \frac{1}{jka} -
  \frac{1}{(ka)^2}$ (compare Appendix A, Eq. (32b), line 961, where the corresponding transverse
  electric field factor is $1 + \frac{1}{jkr} - \frac{1}{(kr)^2}$), and $I_1(f)$ in Eq. (3b) carries
  an outgoing-current minus sign relative to the input impedance ratio in Eq. (4)
  (``). We formalize both the literal printed expression `chuModeVoltageLiteral`
  and the repaired expression `chuModeVoltage`, prove the repaired impedance ratio identity
  `chuModeVoltage_div_neg_chuModeCurrent_eq_chuImpedance`, and provide the concrete counterexample
  `chuModeVoltageLiteral_div_chuModeCurrent_ne_chuImpedance` on positive physical parameters.
-/

public section

namespace Papers.arxiv_2111_08928

open MeasureTheory

/-! ### Section I: Electromagnetic Wave and Medium Parameters -/

/-- Speed of light $c = 1 / \sqrt{\epsilon \mu}$ in a homogeneous medium with permittivity
$\epsilon$ and permeability $\mu$. -/
noncomputable def speedOfLight (ε μ : ℝ) : ℝ :=
  1 / Real.sqrt (ε * μ)

/-- Unfolding lemma for `speedOfLight`. -/
theorem speedOfLight_def (ε μ : ℝ) : speedOfLight ε μ = 1 / Real.sqrt (ε * μ) := by
  rfl

/-- Wavelength $\lambda = c / f$ of an electromagnetic wave with propagation speed $c$ and
frequency $f$. -/
noncomputable def wavelength (c f : ℝ) : ℝ :=
  c / f

/-- Unfolding lemma for `wavelength`. -/
theorem wavelength_def (c f : ℝ) : wavelength c f = c / f := by
  rfl

/-- Angular frequency $\omega = 2 \pi f$ corresponding to linear frequency $f$. -/
noncomputable def angularFrequency (f : ℝ) : ℝ :=
  2 * Real.pi * f

/-- Unfolding lemma for `angularFrequency`. -/
theorem angularFrequency_def (f : ℝ) : angularFrequency f = 2 * Real.pi * f := by
  rfl

/-- Wavenumber $k = 2 \pi f / c$ of an electromagnetic wave with propagation speed $c$ and
frequency $f$. -/
noncomputable def wavenumber (c f : ℝ) : ℝ :=
  2 * Real.pi * f / c

/-- Unfolding lemma for `wavenumber`. -/
theorem wavenumber_def (c f : ℝ) : wavenumber c f = 2 * Real.pi * f / c := by
  rfl

/-- Wave impedance $\eta = \sqrt{\mu / \epsilon}$ of a plane wave in a medium with permittivity
$\epsilon$ and permeability $\mu$. -/
noncomputable def waveImpedance (ε μ : ℝ) : ℝ :=
  Real.sqrt (μ / ε)

/-- Unfolding lemma for `waveImpedance`. -/
theorem waveImpedance_def (ε μ : ℝ) : waveImpedance ε μ = Real.sqrt (μ / ε) := by
  rfl

/-- The wavenumber equals $2 \pi / \lambda$ where $\lambda = c / f$ is the wavelength. -/
theorem wavenumber_eq_two_pi_div_wavelength (c f : ℝ) :
    wavenumber c f = 2 * Real.pi / wavelength c f := by
  simp [wavenumber, wavelength, div_div_eq_mul_div]

/-- The product of wavelength and wavenumber is $2 \pi$ for nonzero propagation speed and
frequency. -/
theorem wavelength_mul_wavenumber {c f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) :
    wavelength c f * wavenumber c f = 2 * Real.pi := by
  unfold wavelength wavenumber
  field_simp

/-- With $c = 1 / \sqrt{\epsilon \mu}$, the wavenumber satisfies
$k = \omega \sqrt{\epsilon \mu}$. -/
theorem wavenumber_eq_angularFrequency_mul_sqrt (ε μ f : ℝ) :
    wavenumber (speedOfLight ε μ) f = angularFrequency f * Real.sqrt (ε * μ) := by
  simp [wavenumber, speedOfLight, angularFrequency]

/-- The speed of light $c = 1 / \sqrt{\epsilon \mu}$ is strictly positive for positive permittivity
and permeability. -/
theorem speedOfLight_pos {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) : 0 < speedOfLight ε μ := by
  unfold speedOfLight
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hε hμ))

/-- The wave impedance $\eta = \sqrt{\mu / \epsilon}$ is strictly positive for positive permittivity
and permeability. -/
theorem waveImpedance_pos {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) : 0 < waveImpedance ε μ := by
  unfold waveImpedance
  exact Real.sqrt_pos.mpr (div_pos hμ hε)

/-- The angular frequency $\omega = 2 \pi f$ is strictly positive for positive frequency $f$. -/
theorem angularFrequency_pos {f : ℝ} (hf : 0 < f) : 0 < angularFrequency f := by
  unfold angularFrequency
  positivity

/-- The wavenumber $k = 2 \pi f / c$ is strictly positive for positive propagation speed and
frequency. -/
theorem wavenumber_pos {c f : ℝ} (hc : 0 < c) (hf : 0 < f) : 0 < wavenumber c f := by
  unfold wavenumber
  positivity

/-- The wavelength $\lambda = c / f$ is strictly positive for positive propagation speed and
frequency. -/
theorem wavelength_pos {c f : ℝ} (hc : 0 < c) (hf : 0 < f) : 0 < wavelength c f := by
  unfold wavelength
  exact div_pos hc hf

/-! ### Section II.A: Two-Port SISO Network -/

/-- The $2 \times 2$ SISO two-port impedance matrix
$$\mathbf{Z}_{\mathrm{SISO}} = \begin{bmatrix} Z_{\mathrm{T}} & Z_{\mathrm{TR}} \\
Z_{\mathrm{RT}} & Z_{\mathrm{R}} \end{bmatrix}$$
with transmit and receive self-impedances $Z_{\mathrm{T}}, Z_{\mathrm{R}}$ and mutual impedances
$Z_{\mathrm{TR}}, Z_{\mathrm{RT}}$. -/
def twoPortImpedanceMatrix (Z_T Z_TR Z_RT Z_R : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Z_T
    | 0, 1 => Z_TR
    | 1, 0 => Z_RT
    | 1, 1 => Z_R

/-- Unfolding lemma for `twoPortImpedanceMatrix`. -/
theorem twoPortImpedanceMatrix_def (Z_T Z_TR Z_RT Z_R : ℂ) :
    twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Z_T
        | 0, 1 => Z_TR
        | 1, 0 => Z_RT
        | 1, 1 => Z_R := by
  rfl

/-- Top-left entry $(0, 0)$ of `twoPortImpedanceMatrix` is the transmit self-impedance
$Z_{\mathrm{T}}$. -/
@[simp, grind =]
theorem twoPortImpedanceMatrix_zero_zero (Z_T Z_TR Z_RT Z_R : ℂ) :
    twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R 0 0 = Z_T := by
  rfl

/-- Top-right entry $(0, 1)$ of `twoPortImpedanceMatrix` is the receive-to-transmit mutual
impedance $Z_{\mathrm{TR}}$. -/
@[simp, grind =]
theorem twoPortImpedanceMatrix_zero_one (Z_T Z_TR Z_RT Z_R : ℂ) :
    twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R 0 1 = Z_TR := by
  rfl

/-- Bottom-left entry $(1, 0)$ of `twoPortImpedanceMatrix` is the transmit-to-receive mutual
impedance $Z_{\mathrm{RT}}$. -/
@[simp, grind =]
theorem twoPortImpedanceMatrix_one_zero (Z_T Z_TR Z_RT Z_R : ℂ) :
    twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R 1 0 = Z_RT := by
  rfl

/-- Bottom-right entry $(1, 1)$ of `twoPortImpedanceMatrix` is the receive self-impedance
$Z_{\mathrm{R}}$. -/
@[simp, grind =]
theorem twoPortImpedanceMatrix_one_one (Z_T Z_TR Z_RT Z_R : ℂ) :
    twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R 1 1 = Z_R := by
  rfl

/-- The port voltage vector $\mathbf{V} = \mathbf{Z} \mathbf{I}$ of a linear two-port network with
impedance matrix $\mathbf{Z}$ and port current vector $\mathbf{I}$. -/
def twoPortVoltage (Z : Matrix (Fin 2) (Fin 2) ℂ) (I : Fin 2 → ℂ) : Fin 2 → ℂ :=
  Z.mulVec I

/-- Unfolding lemma for `twoPortVoltage`. -/
theorem twoPortVoltage_def (Z : Matrix (Fin 2) (Fin 2) ℂ) (I : Fin 2 → ℂ) :
    twoPortVoltage Z I = Z.mulVec I := by
  rfl

/-- Transmit port voltage equation $V_{\mathrm{T}} = Z_{\mathrm{T}} I_{\mathrm{T}} +
Z_{\mathrm{TR}} I_{\mathrm{R}}$ of a two-port SISO network. -/
@[simp, grind =]
theorem twoPortVoltage_zero (Z_T Z_TR Z_RT Z_R : ℂ) (I : Fin 2 → ℂ) :
    twoPortVoltage (twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R) I 0 =
      Z_T * I 0 + Z_TR * I 1 := by
  simp [twoPortVoltage, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Receive port voltage equation $V_{\mathrm{R}} = Z_{\mathrm{RT}} I_{\mathrm{T}} +
Z_{\mathrm{R}} I_{\mathrm{R}}$ of a two-port SISO network. -/
@[simp, grind =]
theorem twoPortVoltage_one (Z_T Z_TR Z_RT Z_R : ℂ) (I : Fin 2 → ℂ) :
    twoPortVoltage (twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R) I 1 =
      Z_RT * I 0 + Z_R * I 1 := by
  simp [twoPortVoltage, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A two-port impedance matrix is symmetric (reciprocal) if and only if the off-diagonal mutual
impedances satisfy $Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$. -/
theorem isSymm_twoPortImpedanceMatrix_iff (Z_T Z_TR Z_RT Z_R : ℂ) :
    (twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R).IsSymm ↔ Z_TR = Z_RT := by
  constructor
  · intro h
    have h01 := congr_fun (congr_fun h 1) 0
    simpa [Matrix.transpose_apply] using h01
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

/-- A two-port impedance matrix is diagonal (decoupled ports) if and only if both mutual impedances
vanish ($Z_{\mathrm{TR}} = 0$ and $Z_{\mathrm{RT}} = 0$). -/
theorem isDiag_twoPortImpedanceMatrix_iff (Z_T Z_TR Z_RT Z_R : ℂ) :
    (twoPortImpedanceMatrix Z_T Z_TR Z_RT Z_R).IsDiag ↔ Z_TR = 0 ∧ Z_RT = 0 := by
  constructor
  · intro h
    exact ⟨h (by decide : (0 : Fin 2) ≠ 1), h (by decide : (1 : Fin 2) ≠ 0)⟩
  · rintro ⟨hTR, hRT⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-! ### Section II.B: Achievable Rate of Continuous-Time SISO Channels -/

/-- Frequency-dependent signal-to-noise ratio $\mathrm{SNR}(f) = P_{\mathrm{t}}(f) |H(f)|^2 / N(f)$
of a SISO channel with transmit power spectral density $P_{\mathrm{t}}$, channel frequency response
$H$, and noise power spectral density $N$. -/
noncomputable def sisoSpectralSNR (P_t : ℝ → ℝ) (H : ℝ → ℂ) (N : ℝ → ℝ) (f : ℝ) : ℝ :=
  P_t f * ‖H f‖ ^ 2 / N f

/-- Unfolding lemma for `sisoSpectralSNR`. -/
theorem sisoSpectralSNR_def (P_t : ℝ → ℝ) (H : ℝ → ℂ) (N : ℝ → ℝ) (f : ℝ) :
    sisoSpectralSNR P_t H N f = P_t f * ‖H f‖ ^ 2 / N f := by
  rfl

/-- The spectral signal-to-noise ratio is non-negative whenever the transmit power spectral density
is non-negative and the noise power spectral density is positive. -/
theorem sisoSpectralSNR_nonneg {P_t : ℝ → ℝ} {H : ℝ → ℂ} {N : ℝ → ℝ} {f : ℝ}
    (hP : 0 ≤ P_t f) (hN : 0 < N f) :
    0 ≤ sisoSpectralSNR P_t H N f := by
  unfold sisoSpectralSNR
  exact div_nonneg (mul_nonneg hP (sq_nonneg ‖H f‖)) hN.le

/-- Continuous-time SISO achievable rate
$$C = \int_0^\infty \log_2\!\left(1 + \frac{P_{\mathrm{t}}(f) |H(f)|^2}{N(f)}\right) \mathrm{d}f$$
over positive frequencies $(0, \infty)$. -/
noncomputable def sisoAchievableRate (P_t : ℝ → ℝ) (H : ℝ → ℂ) (N : ℝ → ℝ) : ℝ :=
  ∫ f in Set.Ioi (0 : ℝ), Real.logb 2 (1 + sisoSpectralSNR P_t H N f)

/-- Unfolding lemma for `sisoAchievableRate`. -/
theorem sisoAchievableRate_def (P_t : ℝ → ℝ) (H : ℝ → ℂ) (N : ℝ → ℝ) :
    sisoAchievableRate P_t H N =
      ∫ f in Set.Ioi (0 : ℝ), Real.logb 2 (1 + sisoSpectralSNR P_t H N f) := by
  rfl

/-- Passband frequency interval $[f_{\mathrm{c}} - W / 2, f_{\mathrm{c}} + W / 2]$ centered at
carrier frequency $f_{\mathrm{c}}$ with bandwidth $W$. -/
noncomputable def passband (f_c W : ℝ) : Set ℝ :=
  Set.Icc (f_c - W / 2) (f_c + W / 2)

/-- Unfolding lemma for `passband`. -/
theorem passband_def (f_c W : ℝ) :
    passband f_c W = Set.Icc (f_c - W / 2) (f_c + W / 2) := by
  rfl

/-- Band-limited SISO achievable rate over the passband $[f_{\mathrm{c}} - W / 2,
f_{\mathrm{c}} + W / 2]$. -/
noncomputable def sisoBandAchievableRate
    (f_c W : ℝ) (P_t : ℝ → ℝ) (H : ℝ → ℂ) (N : ℝ → ℝ) : ℝ :=
  ∫ f in passband f_c W, Real.logb 2 (1 + sisoSpectralSNR P_t H N f)

/-- Unfolding lemma for `sisoBandAchievableRate`. -/
theorem sisoBandAchievableRate_def
    (f_c W : ℝ) (P_t : ℝ → ℝ) (H : ℝ → ℂ) (N : ℝ → ℝ) :
    sisoBandAchievableRate f_c W P_t H N =
      ∫ f in passband f_c W, Real.logb 2 (1 + sisoSpectralSNR P_t H N f) := by
  rfl

/-- When the channel has unit gain $|H(f)|^2 = 1$, positive white noise $N(f) = N_0 > 0$, and
non-negative uniform transmit power spectral density $P_{\mathrm{t}}(f) = P_{\max} / W \ge 0$
across a passband of bandwidth $W > 0$, the band-limited SISO achievable rate reduces to the
non-negative classical Shannon AWGN capacity formula
$W \log_2(1 + P_{\max} / (W N_0))$. -/
theorem sisoBandAchievableRate_eq_awgn {f_c W P_max N₀ : ℝ}
    {P_t : ℝ → ℝ} {H : ℝ → ℂ} {N : ℝ → ℝ}
    (hW : 0 < W) (hPmax : 0 ≤ P_max) (hN₀ : 0 < N₀)
    (hP : ∀ f ∈ passband f_c W, P_t f = P_max / W)
    (hH : ∀ f ∈ passband f_c W, ‖H f‖ ^ 2 = 1)
    (hN : ∀ f ∈ passband f_c W, N f = N₀) :
    sisoBandAchievableRate f_c W P_t H N = W * Real.logb 2 (1 + P_max / (W * N₀)) ∧
      0 ≤ sisoBandAchievableRate f_c W P_t H N := by
  have heq : sisoBandAchievableRate f_c W P_t H N = W * Real.logb 2 (1 + P_max / (W * N₀)) := by
    unfold sisoBandAchievableRate
    have hcongr :
        ∫ f in passband f_c W, Real.logb 2 (1 + sisoSpectralSNR P_t H N f) =
          ∫ _ in passband f_c W, Real.logb 2 (1 + P_max / (W * N₀)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun f hf ↦ ?_
      simp only [sisoSpectralSNR, hP f hf, hH f hf, hN f hf, mul_one, div_div]
    rw [hcongr, setIntegral_const, smul_eq_mul, passband, Measure.real_def, Real.volume_Icc]
    have hsub : f_c + W / 2 - (f_c - W / 2) = W := by ring
    rw [hsub, ENNReal.toReal_ofReal hW.le]
  refine ⟨heq, ?_⟩
  rw [heq]
  refine mul_nonneg hW.le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ?_)
  linarith [div_nonneg hPmax (mul_pos hW hN₀).le]

/-! ### Section II.C: Chu's $\mathrm{TM}_1$ Electric Antenna Circuit -/

/-- Equivalent series capacitance $C = a / (c R)$ of Chu's $\mathrm{TM}_1$ electric antenna
enclosed in a sphere of radius $a$ with propagation speed $c$ and radiation resistance $R$. -/
noncomputable def chuCapacitance (a c R : ℝ) : ℝ :=
  a / (c * R)

/-- Unfolding lemma for `chuCapacitance`. -/
theorem chuCapacitance_def (a c R : ℝ) : chuCapacitance a c R = a / (c * R) := by
  rfl

/-- Equivalent parallel inductance $L = a R / c$ of Chu's $\mathrm{TM}_1$ electric antenna
enclosed in a sphere of radius $a$ with propagation speed $c$ and radiation resistance $R$. -/
noncomputable def chuInductance (a c R : ℝ) : ℝ :=
  a * R / c

/-- Unfolding lemma for `chuInductance`. -/
theorem chuInductance_def (a c R : ℝ) : chuInductance a c R = a * R / c := by
  rfl

/-- Impedance $Z_C(f) = 1 / (j 2 \pi f C)$ of the series capacitor in Chu's $\mathrm{TM}_1$
equivalent circuit. -/
noncomputable def chuCapacitorImpedance (a c R f : ℝ) : ℂ :=
  1 / (Complex.I * (2 * Real.pi * f) * (chuCapacitance a c R : ℂ))

/-- Unfolding lemma for `chuCapacitorImpedance`. -/
theorem chuCapacitorImpedance_def (a c R f : ℝ) :
    chuCapacitorImpedance a c R f =
      1 / (Complex.I * (2 * Real.pi * f) * (chuCapacitance a c R : ℂ)) := by
  rfl

/-- Impedance $Z_L(f) = j 2 \pi f L$ of the parallel inductor in Chu's $\mathrm{TM}_1$ equivalent
circuit. -/
noncomputable def chuInductorImpedance (a c R f : ℝ) : ℂ :=
  Complex.I * (2 * Real.pi * f) * (chuInductance a c R : ℂ)

/-- Unfolding lemma for `chuInductorImpedance`. -/
theorem chuInductorImpedance_def (a c R f : ℝ) :
    chuInductorImpedance a c R f =
      Complex.I * (2 * Real.pi * f) * (chuInductance a c R : ℂ) := by
  rfl

/-- Parallel combination impedance $Z_L(f) \parallel R = 1 / (1 / Z_L(f) + 1 / R)$ of the inductor
and radiation resistor in Chu's $\mathrm{TM}_1$ equivalent circuit. -/
noncomputable def chuParallelLRImpedance (a c R f : ℝ) : ℂ :=
  1 / (1 / chuInductorImpedance a c R f + 1 / (R : ℂ))

/-- Unfolding lemma for `chuParallelLRImpedance`. -/
theorem chuParallelLRImpedance_def (a c R f : ℝ) :
    chuParallelLRImpedance a c R f =
      1 / (1 / chuInductorImpedance a c R f + 1 / (R : ℂ)) := by
  rfl

/-- Input impedance $Z_{\mathrm{Chu}}(f) = Z_C(f) + (Z_L(f) \parallel R)$ of Chu's $\mathrm{TM}_1$
electric antenna equivalent circuit. -/
noncomputable def chuImpedance (a c R f : ℝ) : ℂ :=
  chuCapacitorImpedance a c R f + chuParallelLRImpedance a c R f

/-- Unfolding lemma for `chuImpedance`. -/
theorem chuImpedance_def (a c R f : ℝ) :
    chuImpedance a c R f = chuCapacitorImpedance a c R f + chuParallelLRImpedance a c R f := by
  rfl

/-- Expanded rational expression
$$Z_{\mathrm{Chu}}(f) = \frac{c^2 R + j 2 \pi f c a R - (2 \pi f a)^2 R}{j 2 \pi f c a -
(2 \pi f a)^2}$$
for the input impedance of Chu's $\mathrm{TM}_1$ electric antenna. -/
noncomputable def chuImpedanceRational (a c R f : ℝ) : ℂ :=
  ((c : ℂ) ^ 2 * (R : ℂ) + Complex.I * (2 * Real.pi * f * c * a * R) -
      ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2 * (R : ℂ)) /
    (Complex.I * (2 * Real.pi * f * c * a) - ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2)

/-- Unfolding lemma for `chuImpedanceRational`. -/
theorem chuImpedanceRational_def (a c R f : ℝ) :
    chuImpedanceRational a c R f =
      ((c : ℂ) ^ 2 * (R : ℂ) + Complex.I * (2 * Real.pi * f * c * a * R) -
          ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2 * (R : ℂ)) /
        (Complex.I * (2 * Real.pi * f * c * a) - ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2) := by
  rfl

private theorem complex_ofReal_add_I_mul_ne_zero {x y : ℝ} (hx : x ≠ 0) :
    (x : ℂ) + Complex.I * (y : ℂ) ≠ 0 := by
  intro h
  have hre : x = 0 := by simpa using congr_arg Complex.re h
  exact hx hre

private theorem one_add_inv_I_mul_ofReal_ne_zero (x : ℝ) :
    (1 : ℂ) + 1 / (Complex.I * (x : ℂ)) ≠ 0 := by
  intro h
  have hre : (1 : ℝ) = 0 := by simpa using congr_arg Complex.re h
  exact one_ne_zero hre

private theorem chuImpedanceRational_denom_ne_zero {a c f : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) :
    Complex.I * (2 * Real.pi * f * c * a) - ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2 ≠ 0 := by
  have hfac :
      Complex.I * (2 * Real.pi * f * c * a) - ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2 =
        Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ)) *
          ((c : ℂ) + Complex.I * ((2 * Real.pi * f * a : ℝ) : ℂ)) := by
    push_cast
    linear_combination -((2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ)) ^ 2) * Complex.I_sq
  rw [hfac]
  refine mul_ne_zero ?_ (complex_ofReal_add_I_mul_ne_zero hc)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf' : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h2pfa : 2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hf') ha'
  exact mul_ne_zero Complex.I_ne_zero h2pfa

/-- Equivalence between the RLC series-parallel circuit impedance `chuImpedance` and the rational
transfer expression `chuImpedanceRational` for nonzero physical parameters. -/
theorem chuImpedance_eq_chuImpedanceRational {a c R f : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0) :
    chuImpedance a c R f = chuImpedanceRational a c R f := by
  unfold chuImpedance chuCapacitorImpedance chuParallelLRImpedance chuInductorImpedance
    chuCapacitance chuInductance chuImpedanceRational
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hf' : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hIw : Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ)) ≠ 0 :=
    mul_ne_zero hI (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hf') ha')
  have hcap :
      1 / (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) * ((a / (c * R) : ℝ) : ℂ)) =
        (c : ℂ) * (R : ℂ) / (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ))) := by
    push_cast
    have hd1 : Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) * ((a : ℂ) / ((c : ℂ) * (R : ℂ))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hI (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hf'))
        (div_ne_zero ha' (mul_ne_zero hc' hR'))
    rw [div_eq_div_iff hd1 hIw]
    field_simp
  have hcI : (c : ℂ) + Complex.I * ((2 * Real.pi * f * a : ℝ) : ℂ) ≠ 0 :=
    complex_ofReal_add_I_mul_ne_zero hc
  have hpar_inv :
      1 / (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) * ((a * R / c : ℝ) : ℂ)) + 1 / (R : ℂ) =
        ((c : ℂ) + Complex.I * ((2 * Real.pi * f * a : ℝ) : ℂ)) /
          (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ) * (R : ℂ))) := by
    push_cast
    field_simp
  have hpar :
      1 / (1 / (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) * ((a * R / c : ℝ) : ℂ)) +
          1 / (R : ℂ)) =
        (Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ) * (R : ℂ))) /
          ((c : ℂ) + Complex.I * ((2 * Real.pi * f * a : ℝ) : ℂ)) := by
    rw [hpar_inv, one_div_div]
  rw [hcap, hpar]
  have hdenom :
      Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (c : ℂ) * (a : ℂ)) -
        ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2 ≠ 0 :=
    chuImpedanceRational_denom_ne_zero ha hc hf
  rw [div_add_div _ _ hIw hcI, div_eq_div_iff (mul_ne_zero hIw hcI) hdenom]
  push_cast
  linear_combination
    -(c : ℂ) ^ 2 * (R : ℂ) * (2 * (Real.pi : ℂ) * (f : ℂ) * (a : ℂ)) ^ 2 * Complex.I_sq

/-- Wavenumber representation of Chu's $\mathrm{TM}_1$ antenna input impedance:
$$Z_{\mathrm{Chu}}(f) = R \frac{1 + \frac{1}{j k a} - \frac{1}{(k a)^2}}{1 + \frac{1}{j k a}}$$
where $k = 2 \pi f / c$ is the wavenumber. -/
theorem chuImpedance_eq_of_wavenumber {a c R f : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0) :
    chuImpedance a c R f =
      (R : ℂ) *
        (1 + 1 / (Complex.I * (wavenumber c f * a)) -
          1 / ((wavenumber c f * a : ℝ) : ℂ) ^ 2) /
        (1 + 1 / (Complex.I * (wavenumber c f * a))) := by
  rw [chuImpedance_eq_chuImpedanceRational ha hc hR hf, ← Complex.ofReal_mul (wavenumber c f) a]
  unfold chuImpedanceRational wavenumber
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hf' : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hdenom :
      Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ) * (c : ℂ) * (a : ℂ)) -
        ((2 * Real.pi * f * a : ℝ) : ℂ) ^ 2 ≠ 0 :=
    chuImpedanceRational_denom_ne_zero ha hc hf
  have hdenom2 : (1 : ℂ) + 1 / (Complex.I * ((2 * Real.pi * f / c * a : ℝ) : ℂ)) ≠ 0 :=
    one_add_inv_I_mul_ofReal_ne_zero (2 * Real.pi * f / c * a)
  rw [div_eq_div_iff hdenom hdenom2]
  push_cast
  field_simp
  linear_combination (R : ℂ) * (c : ℂ) ^ 3 * Complex.I_sq

private theorem chuImpedance_eq_re_add_I_im {a c R f : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0) :
    chuImpedance a c R f =
      ((R * (wavenumber c f * a) ^ 2 / (1 + (wavenumber c f * a) ^ 2) : ℝ) : ℂ) +
        Complex.I *
          ((-R / (wavenumber c f * a * (1 + (wavenumber c f * a) ^ 2)) : ℝ) : ℂ) := by
  rw [chuImpedance_eq_of_wavenumber ha hc hR hf, ← Complex.ofReal_mul (wavenumber c f) a]
  set x : ℝ := wavenumber c f * a
  have hka : x ≠ 0 := by
    dsimp [x, wavenumber]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hf) hc) ha
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hka
  have h1x : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  have h1x' : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1x
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hdenom : (1 : ℂ) + 1 / (Complex.I * (x : ℂ)) ≠ 0 :=
    one_add_inv_I_mul_ofReal_ne_zero x
  rw [div_eq_iff hdenom]
  push_cast
  field_simp
  linear_combination (R : ℂ) * (x : ℂ) * Complex.I_sq

/-- The radiation resistance (real part of the input impedance) of Chu's $\mathrm{TM}_1$ electric
antenna is
$$\Re[Z_{\mathrm{Chu}}(f)] = \frac{R (k a)^2}{1 + (k a)^2}.$$ -/
theorem re_chuImpedance {a c R f : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0) :
    (chuImpedance a c R f).re =
      R * (wavenumber c f * a) ^ 2 / (1 + (wavenumber c f * a) ^ 2) := by
  rw [chuImpedance_eq_re_add_I_im ha hc hR hf, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The reactance (imaginary part of the input impedance) of Chu's $\mathrm{TM}_1$ electric antenna
is
$$\Im[Z_{\mathrm{Chu}}(f)] = -\frac{R}{k a (1 + (k a)^2)}.$$ -/
theorem im_chuImpedance {a c R f : ℝ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0) :
    (chuImpedance a c R f).im =
      -R / (wavenumber c f * a * (1 + (wavenumber c f * a) ^ 2)) := by
  rw [chuImpedance_eq_re_add_I_im ha hc hR hf, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For positive antenna radius $a$, propagation speed $c$, resistance $R$, and frequency $f$,
the radiation resistance $\Re[Z_{\mathrm{Chu}}(f)]$ is strictly positive and strictly bounded above
by $R$. -/
theorem re_chuImpedance_pos {a c R f : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) (hf : 0 < f) :
    0 < (chuImpedance a c R f).re ∧ (chuImpedance a c R f).re < R := by
  rw [re_chuImpedance ha.ne' hc.ne' hR.ne' hf.ne']
  have hka : 0 < wavenumber c f * a := mul_pos (wavenumber_pos hc hf) ha
  have hdenom : 0 < 1 + (wavenumber c f * a) ^ 2 := by positivity
  constructor
  · positivity
  · rw [div_lt_iff₀ hdenom]
    linarith

/-- Two Chu $\mathrm{TM}_1$ electric antennas sharing the same positive resistance $R > 0$,
propagation speed $c > 0$, and frequency $f > 0$ have equal self-impedances at positive sphere
radii $a_{\mathrm{T}}, a_{\mathrm{R}} > 0$ if and only if $a_{\mathrm{T}} = a_{\mathrm{R}}$. -/
theorem chuImpedance_eq_iff_eq {a_T a_R c R f : ℝ}
    (ha_T : 0 < a_T) (ha_R : 0 < a_R) (hc : 0 < c) (hR : 0 < R) (hf : 0 < f) :
    chuImpedance a_T c R f = chuImpedance a_R c R f ↔ a_T = a_R := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hre := congr_arg Complex.re h
  rw [re_chuImpedance ha_T.ne' hc.ne' hR.ne' hf.ne',
    re_chuImpedance ha_R.ne' hc.ne' hR.ne' hf.ne'] at hre
  set k : ℝ := wavenumber c f
  have hk : 0 < k := wavenumber_pos hc hf
  have hd1 : (1 : ℝ) + (k * a_T) ^ 2 ≠ 0 := by positivity
  have hd2 : (1 : ℝ) + (k * a_R) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2] at hre
  have hsq : (k * a_T) ^ 2 = (k * a_R) ^ 2 := by
    have hdiff : R * ((k * a_T) ^ 2 - (k * a_R) ^ 2) = 0 := by linear_combination hre
    rcases mul_eq_zero.mp hdiff with hR0 | hsub
    · exact absurd hR0 hR.ne'
    · exact sub_eq_zero.mp hsub
  have hfac : k ^ 2 * (a_T + a_R) * (a_T - a_R) = 0 := by linear_combination hsq
  have hk_sum : k ^ 2 * (a_T + a_R) ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hk_sum)

/-- Literal printed port voltage expression for the $\mathrm{TM}_1$ mode of Chu's electric antenna,
containing the typographical denominator $j (k a)^2$ in the third term inside the parentheses:
$$V_1^{\mathrm{lit}}(f) = \sqrt{\frac{8 \pi \eta}{3}} \frac{\sqrt{R} A_1}{k}
\left(1 + \frac{1}{j k a} - \frac{1}{j (k a)^2}\right) e^{-j k a}.$$ -/
noncomputable def chuModeVoltageLiteral (η R a c f : ℝ) (A₁ : ℂ) : ℂ :=
  (Real.sqrt (8 * Real.pi * η / 3) * Real.sqrt R / wavenumber c f : ℝ) * A₁ *
    (1 + 1 / (Complex.I * (wavenumber c f * a)) -
      1 / (Complex.I * ((wavenumber c f * a : ℝ) : ℂ) ^ 2)) *
    Complex.exp (-Complex.I * (wavenumber c f * a))

/-- Unfolding lemma for `chuModeVoltageLiteral`. -/
theorem chuModeVoltageLiteral_def (η R a c f : ℝ) (A₁ : ℂ) :
    chuModeVoltageLiteral η R a c f A₁ =
      (Real.sqrt (8 * Real.pi * η / 3) * Real.sqrt R / wavenumber c f : ℝ) * A₁ *
        (1 + 1 / (Complex.I * (wavenumber c f * a)) -
           1 / (Complex.I * ((wavenumber c f * a : ℝ) : ℂ) ^ 2)) *
        Complex.exp (-Complex.I * (wavenumber c f * a)) := by
  rfl

/-- Repaired port voltage expression for the $\mathrm{TM}_1$ mode of Chu's electric antenna:
$$V_1(f) = \sqrt{\frac{8 \pi \eta}{3}} \frac{\sqrt{R} A_1}{k}
\left(1 + \frac{1}{j k a} - \frac{1}{(k a)^2}\right) e^{-j k a}.$$ -/
noncomputable def chuModeVoltage (η R a c f : ℝ) (A₁ : ℂ) : ℂ :=
  (Real.sqrt (8 * Real.pi * η / 3) * Real.sqrt R / wavenumber c f : ℝ) * A₁ *
    (1 + 1 / (Complex.I * (wavenumber c f * a)) -
      1 / ((wavenumber c f * a : ℝ) : ℂ) ^ 2) *
    Complex.exp (-Complex.I * (wavenumber c f * a))

/-- Unfolding lemma for `chuModeVoltage`. -/
theorem chuModeVoltage_def (η R a c f : ℝ) (A₁ : ℂ) :
    chuModeVoltage η R a c f A₁ =
      (Real.sqrt (8 * Real.pi * η / 3) * Real.sqrt R / wavenumber c f : ℝ) * A₁ *
        (1 + 1 / (Complex.I * (wavenumber c f * a)) -
          1 / ((wavenumber c f * a : ℝ) : ℂ) ^ 2) *
        Complex.exp (-Complex.I * (wavenumber c f * a)) := by
  rfl

/-- Port current expression for the $\mathrm{TM}_1$ mode of Chu's electric antenna:
$$I_1(f) = -\sqrt{\frac{8 \pi \eta}{3}} \frac{A_1}{\sqrt{R} k}
\left(1 + \frac{1}{j k a}\right) e^{-j k a}.$$ -/
noncomputable def chuModeCurrent (η R a c f : ℝ) (A₁ : ℂ) : ℂ :=
  -(Real.sqrt (8 * Real.pi * η / 3) / (Real.sqrt R * wavenumber c f) : ℝ) * A₁ *
    (1 + 1 / (Complex.I * (wavenumber c f * a))) *
    Complex.exp (-Complex.I * (wavenumber c f * a))

/-- Unfolding lemma for `chuModeCurrent`. -/
theorem chuModeCurrent_def (η R a c f : ℝ) (A₁ : ℂ) :
    chuModeCurrent η R a c f A₁ =
      -(Real.sqrt (8 * Real.pi * η / 3) / (Real.sqrt R * wavenumber c f) : ℝ) * A₁ *
        (1 + 1 / (Complex.I * (wavenumber c f * a))) *
        Complex.exp (-Complex.I * (wavenumber c f * a)) := by
  rfl

/-- The ratio of the repaired $\mathrm{TM}_1$ mode voltage `chuModeVoltage` to the incoming mode
current `-chuModeCurrent` equals the circuit input impedance `chuImpedance`. -/
theorem chuModeVoltage_div_neg_chuModeCurrent_eq_chuImpedance
    {η R a c f : ℝ} {A₁ : ℂ}
    (hη : 0 < η) (hR : 0 < R) (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hA₁ : A₁ ≠ 0) :
    chuModeVoltage η R a c f A₁ / (-chuModeCurrent η R a c f A₁) =
      chuImpedance a c R f := by
  rw [chuImpedance_eq_of_wavenumber ha hc hR.ne' hf]
  have hk : wavenumber c f ≠ 0 := by
    unfold wavenumber
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hf) hc
  have hsqrtη : Real.sqrt (8 * Real.pi * η / 3) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrtR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hexp : Complex.exp (-Complex.I * (wavenumber c f * a)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hsq : (Real.sqrt R : ℂ) * (Real.sqrt R : ℂ) = (R : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hR.le
  have hsqrtη' : ((Real.sqrt (8 * Real.pi * η / 3) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrtη
  have hsqrtR' : ((Real.sqrt R : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrtR
  have hk' : ((wavenumber c f : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hk
  set C : ℂ :=
    ((Real.sqrt (8 * Real.pi * η / 3) / wavenumber c f : ℝ) : ℂ) * A₁ *
      Complex.exp (-Complex.I * (wavenumber c f * a))
  have hC : C ≠ 0 := by
    dsimp [C]
    push_cast
    exact mul_ne_zero (mul_ne_zero (div_ne_zero hsqrtη' hk') hA₁) hexp
  have hV :
      chuModeVoltage η R a c f A₁ =
        C * ((Real.sqrt R : ℂ) *
          (1 + 1 / (Complex.I * (wavenumber c f * a)) -
            1 / ((wavenumber c f * a : ℝ) : ℂ) ^ 2)) := by
    dsimp [chuModeVoltage, C]
    push_cast
    ring
  have hI_cur :
      -chuModeCurrent η R a c f A₁ =
        C * ((1 / (Real.sqrt R : ℂ)) *
          (1 + 1 / (Complex.I * (wavenumber c f * a)))) := by
    dsimp [chuModeCurrent, C]
    push_cast
    ring
  rw [hV, hI_cur, mul_div_mul_left _ _ hC]
  set N : ℂ :=
    1 + 1 / (Complex.I * (wavenumber c f * a)) -
      1 / ((wavenumber c f * a : ℝ) : ℂ) ^ 2
  set D : ℂ := 1 + 1 / (Complex.I * (wavenumber c f * a))
  have hstep :
      (Real.sqrt R : ℂ) * N / (1 / (Real.sqrt R : ℂ) * D) =
        ((Real.sqrt R : ℂ) * (Real.sqrt R : ℂ)) * N / D := by
    rw [one_div_mul_eq_div, div_div_eq_mul_div]
    ring
  rw [hstep, hsq]

/-- Counterexample on positive physical parameters ($\eta = 1$, $R = 1$, $a = 1$,
$c = 2 \pi$, $f = 1$, $A_1 = 1$, so that $k a = 1$): neither the unsigned literal ratio
`chuModeVoltageLiteral / chuModeCurrent` nor the sign-adjusted literal ratio
`chuModeVoltageLiteral / (-chuModeCurrent)` equals `chuImpedance`. -/
theorem chuModeVoltageLiteral_div_chuModeCurrent_ne_chuImpedance :
    chuModeVoltageLiteral 1 1 1 (2 * Real.pi) 1 1 /
        chuModeCurrent 1 1 1 (2 * Real.pi) 1 1 ≠
      chuImpedance 1 (2 * Real.pi) 1 1 ∧
    chuModeVoltageLiteral 1 1 1 (2 * Real.pi) 1 1 /
        (-chuModeCurrent 1 1 1 (2 * Real.pi) 1 1) ≠
      chuImpedance 1 (2 * Real.pi) 1 1 := by
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hk : wavenumber (2 * Real.pi) 1 = 1 := by
    unfold wavenumber
    field_simp
  have hre : (chuImpedance 1 (2 * Real.pi) 1 1).re = 1 / 2 := by
    rw [re_chuImpedance one_ne_zero hpi one_ne_zero one_ne_zero, hk]
    norm_num
  have him : (chuImpedance 1 (2 * Real.pi) 1 1).im = -1 / 2 := by
    rw [im_chuImpedance one_ne_zero hpi one_ne_zero one_ne_zero, hk]
    norm_num
  have hsqrt : ((Real.sqrt (8 * Real.pi * 1 / 3) : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ?_).ne'
    positivity
  have hratio_neg :
      chuModeVoltageLiteral 1 1 1 (2 * Real.pi) 1 1 /
          (-chuModeCurrent 1 1 1 (2 * Real.pi) 1 1) =
        (1 + Complex.I) / 2 := by
    set C : ℂ :=
      ((Real.sqrt (8 * Real.pi * 1 / 3) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((1 : ℂ) * (1 : ℂ)))
    have hC : C ≠ 0 := mul_ne_zero hsqrt (Complex.exp_ne_zero _)
    have hV : chuModeVoltageLiteral 1 1 1 (2 * Real.pi) 1 1 = C * 1 := by
      unfold chuModeVoltageLiteral
      rw [hk, Real.sqrt_one]
      dsimp [C]
      push_cast
      ring
    have hI_cur : -chuModeCurrent 1 1 1 (2 * Real.pi) 1 1 = C * (1 + 1 / Complex.I) := by
      unfold chuModeCurrent
      rw [hk, Real.sqrt_one]
      dsimp [C]
      push_cast
      ring
    rw [hV, hI_cur, mul_div_mul_left _ _ hC]
    have hdenom : (1 : ℂ) + 1 / Complex.I ≠ 0 := by
      simpa using one_add_inv_I_mul_ofReal_ne_zero 1
    rw [div_eq_div_iff hdenom two_ne_zero]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    linear_combination -(1 : ℂ) * Complex.I_sq
  constructor
  · intro h
    have h1 :
        chuModeVoltageLiteral 1 1 1 (2 * Real.pi) 1 1 /
            chuModeCurrent 1 1 1 (2 * Real.pi) 1 1 =
          -((1 + Complex.I) / 2) := by
      have hneg :
          chuModeVoltageLiteral 1 1 1 (2 * Real.pi) 1 1 /
              chuModeCurrent 1 1 1 (2 * Real.pi) 1 1 =
            -(chuModeVoltageLiteral 1 1 1 (2 * Real.pi) 1 1 /
                (-chuModeCurrent 1 1 1 (2 * Real.pi) 1 1)) := by
        rw [div_neg, neg_neg]
      rw [hneg, hratio_neg]
    rw [h1] at h
    have hre_eq := congr_arg Complex.re h
    rw [hre] at hre_eq
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.add_re, Complex.one_re,
      Complex.I_re] at hre_eq
    norm_num at hre_eq
  · intro h
    rw [hratio_neg] at h
    have him_eq := congr_arg Complex.im h
    rw [him] at him_eq
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, Complex.I_im] at him_eq
    norm_num at him_eq

end Papers.arxiv_2111_08928
