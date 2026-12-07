module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingli Jiao, Mingxi Yin, Yuli Yang,
   "Application of Opportunistic Bit to Multilevel Codes", arXiv:2105.11273 (v2),
   https://arxiv.org/abs/2105.11273. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2105_11273.OneDimOBMLC
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Two-Dimensional Complex AWGN OB-MLC and QPSK Multilevel Code Comparison

This module formalizes Section II-B (Equations `(2-1)` through `(2-7)`) of Bingli Jiao,
Mingxi Yin, and Yuli Yang, *"Application of Opportunistic Bit to Multilevel Codes"*
(`arXiv:2105.11273v2`):

* Quadrature BPSK conventional-bit modulation $\xi_{m_c} = A(1 - 2 p^c_{m_c})$ (Equation `(2-1)`),
  quadrature opportunistic-bit switched transmit signal $x^q_{m_o}$ (Equation `(2-2)`), and
  quadrature AWGN channel $z^q = x^q + n^q$ (Equation `(2-3)`).
* Total 2D mutual information $I(\mathbf{X}; \mathbf{Z}) = 2 I_o(\bar{E}^i/(\sigma^i)^2) +
  I_B(2\bar{E}^i/(\sigma^i)^2)$ (Equation `(2-4)`) and its 2D SNR representation
  $I(\mathbf{X}; \mathbf{Z}) = 2 I_o(\bar{E}/\sigma^2) + I_B(2\bar{E}/\sigma^2)$ with
  $\sigma^2 = (\sigma^i)^2 + (\sigma^q)^2$ and $\bar{E} = 2\bar{E}^i$ (Equation `(2-5)`).
* Standard circularly symmetric complex Gaussian distribution $W_2 \sim \mathcal{CN}(0, 1)$,
  complex Gaussian kernel $f_{\mathbb{C}}(w, a) = e^{-\|w - a\|^2}$, and the low-level mutual
  information $I_{LQ}(\gamma)$ of conventional QPSK multilevel coding (Equation `(eq_QMI_L)`),
  including its exact factorization into 1D OB ratios and fourfold symmetry reduction.
* The 2D mutual information difference $D_T(\bar{E}/\sigma^2) = 2 I_o(\bar{E}/\sigma^2) -
  I_{LQ}(\bar{E}/\sigma^2)$ between 2D OB-MLC and QPSK MLC (Equation `(2-7)`).

## Main declarations

* `Papers.arxiv_2105_11273.quadBpskSymbol`: Quadrature CB BPSK symbol $\xi_{m_c}$
  (Equation `(2-1)`).
* `Papers.arxiv_2105_11273.quadTxSignal`, `Papers.arxiv_2105_11273.seqQuadTxSignal`,
  `Papers.arxiv_2105_11273.sum_seqQuadTxSignal_sq`: Memoryless and sequential quadrature
  OB-MLC transmit signals and block energy sum (Equation `(2-2)`).
* `Papers.arxiv_2105_11273.quadAwgnChannel`: Quadrature AWGN channel $z^q = x^q + n^q$
  (Equation `(2-3)`).
* `Papers.arxiv_2105_11273.condPDF2D`, `Papers.arxiv_2105_11273.marginalPDF2D`,
  `Papers.arxiv_2105_11273.totalMutualInfo2DIntegral`,
  `Papers.arxiv_2105_11273.totalMutualInfo2DIntegral_eq_add`,
  `Papers.arxiv_2105_11273.totalMutualInfo2DIntegral_eq_inPhase_snr`,
  `Papers.arxiv_2105_11273.totalMutualInfo2DIntegral_eq_2D_snr`,
  `Papers.arxiv_2105_11273.totalMutualInfo2DIntegral_eq_inPhase_snr_of_sq`,
  `Papers.arxiv_2105_11273.totalMutualInfo2DIntegral_eq_2D_snr_of_sq`: 2D conditional and
  marginal densities, genuine 2D Shannon mutual information integral, Fubini additivity, and
  in-phase/2D SNR representations (Equations `(2-4)` and `(2-5)`).
* `Papers.arxiv_2105_11273.complexGaussianKernel`,
  `Papers.arxiv_2105_11273.complexGaussianKernel_eq_exp_neg_norm_sq`: Complex Gaussian kernel
  $f_{\mathbb{C}}(w, a) = e^{-\|w - a\|^2}$.
* `Papers.arxiv_2105_11273.stdComplexGaussian`,
  `Papers.arxiv_2105_11273.stdComplexGaussian_map_re_im`,
  `Papers.arxiv_2105_11273.expectComplexGaussian`,
  `Papers.arxiv_2105_11273.expectComplexGaussian_eq_integral_prod`: Canonical circularly symmetric
  complex Gaussian law $\mathcal{CN}(0, 1)$ on $\mathbb{C}$ and its product decomposition.
* `Papers.arxiv_2105_11273.qpskLowMutualInfo`: Low-level mutual information $I_{LQ}(\gamma)$
  of QPSK multilevel coding (Equation `(eq_QMI_L)`).
* `Papers.arxiv_2105_11273.mutualInfoDiff2D`: Mutual information gain
  $D_T(\gamma) = 2 I_o(\gamma) - I_{LQ}(\gamma)$ of 2D OB-MLC over QPSK MLC (Equation `(2-7)`).
-/

@[expose] public section

namespace Papers.arxiv_2105_11273

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ComplexOrder

/-! ### Section II-B: Quadrature Signal Mapping and Channel Model (Equations 2-1 to 2-3) -/

/-- Quadrature conventional-bit BPSK modulation $\xi_{m_c} = A(1 - 2 p^c_{m_c})$
(Equation `(2-1)`). -/
def quadBpskSymbol (A : ℝ) (pc : Fin 2) : ℝ :=
  A * (1 - 2 * (pc.val : ℝ))

theorem quadBpskSymbol_def (A : ℝ) (pc : Fin 2) :
    quadBpskSymbol A pc = A * (1 - 2 * (pc.val : ℝ)) := rfl

@[simp]
theorem quadBpskSymbol_eq_bpskSymbol (A : ℝ) (pc : Fin 2) :
    quadBpskSymbol A pc = bpskSymbol A pc := rfl

theorem quadBpskSymbol_zero (A : ℝ) : quadBpskSymbol A 0 = A :=
  bpskSymbol_zero A

theorem quadBpskSymbol_one (A : ℝ) : quadBpskSymbol A 1 = -A :=
  bpskSymbol_one A

theorem quadBpskSymbol_sq (A : ℝ) (pc : Fin 2) : (quadBpskSymbol A pc) ^ 2 = A ^ 2 :=
  bpskSymbol_sq A pc

/-- Memoryless quadrature OB-MLC transmit signal $x^q$ (Equation `(2-2)`): transmits $\xi_{m_c}$
when the quadrature opportunistic bit $q^o = 1$ and $0$ when $q^o = 0$. -/
def quadTxSignal (A : ℝ) (qo pc : Fin 2) : ℝ :=
  if qo = 1 then quadBpskSymbol A pc else 0

theorem quadTxSignal_def (A : ℝ) (qo pc : Fin 2) :
    quadTxSignal A qo pc = if qo = 1 then quadBpskSymbol A pc else 0 := rfl

@[simp]
theorem quadTxSignal_eq_txSignal1D (A : ℝ) (qo pc : Fin 2) :
    quadTxSignal A qo pc = txSignal1D A qo pc := rfl

/-- Sequential quadrature OB-MLC transmit signal $x^q_{m_o}$ (Equation `(2-2)`), where
$m_c = \sum_{k \le m_o} q^o_k$. -/
def seqQuadTxSignal {Mo : ℕ} (A : ℝ) (qo : Fin Mo → Fin 2) (pc : ℕ → Fin 2) (mo : Fin Mo) : ℝ :=
  if qo mo = 1 then quadBpskSymbol A (pc (cumulativeCBIndex qo mo)) else 0

theorem seqQuadTxSignal_def {Mo : ℕ} (A : ℝ) (qo : Fin Mo → Fin 2) (pc : ℕ → Fin 2)
    (mo : Fin Mo) :
    seqQuadTxSignal A qo pc mo =
      if qo mo = 1 then quadBpskSymbol A (pc (cumulativeCBIndex qo mo)) else 0 := rfl

@[simp]
theorem seqQuadTxSignal_eq_seqTxSignal1D {Mo : ℕ} (A : ℝ) (qo : Fin Mo → Fin 2)
    (pc : ℕ → Fin 2) (mo : Fin Mo) :
    seqQuadTxSignal A qo pc mo = seqTxSignal1D A qo pc mo := rfl

/-- Total block energy of the sequential quadrature OB-MLC transmit signal (Equation `(2-2)`):
$\sum_{m_o} (x^q_{m_o})^2 = \left(\sum_{m_o} q^o_{m_o}\right) A^2$. -/
theorem sum_seqQuadTxSignal_sq {Mo : ℕ} (A : ℝ) (qo : Fin Mo → Fin 2) (pc : ℕ → Fin 2) :
    ∑ mo : Fin Mo, (seqQuadTxSignal A qo pc mo) ^ 2 =
      (∑ mo : Fin Mo, ((qo mo).val : ℝ)) * A ^ 2 := by
  simp_rw [seqQuadTxSignal_eq_seqTxSignal1D]
  exact sum_seqTxSignal1D_sq A qo pc

/-- Two-dimensional complex OB-MLC transmit symbol $\mathbf{x} = x^i + j x^q \in \mathbb{C}$
combining the orthogonal in-phase and quadrature transmit signals (Equations `(1-1)`, `(1-3)`,
and `(2-2)`). -/
def txSignal2D (A : ℝ) (vo vc qo pc : Fin 2) : ℂ :=
  ⟨txSignal1D A vo vc, quadTxSignal A qo pc⟩

@[simp]
theorem txSignal2D_re (A : ℝ) (vo vc qo pc : Fin 2) :
    (txSignal2D A vo vc qo pc).re = txSignal1D A vo vc := rfl

@[simp]
theorem txSignal2D_im (A : ℝ) (vo vc qo pc : Fin 2) :
    (txSignal2D A vo vc qo pc).im = quadTxSignal A qo pc := rfl

/-- Quadrature AWGN channel output $z^q = x^q + n^q$ (Equation `(2-3)`). -/
def quadAwgnChannel (xq nq : ℝ) : ℝ :=
  xq + nq

theorem quadAwgnChannel_def (xq nq : ℝ) : quadAwgnChannel xq nq = xq + nq := rfl

theorem awgnChannel2D_im_eq_quadAwgnChannel (x n : ℂ) :
    (awgnChannel2D x n).im = quadAwgnChannel x.im n.im := rfl

/-! ### Section II-B: 2D Energy, Noise Variance, and Mutual Information (Equations 2-4, 2-5) -/

/-- Average two-dimensional symbol energy $\bar{E} = \mathbb{E}[(x^i)^2 + (x^q)^2]$ averaged over
all $16$ equiprobable 2D bit tuples $(v^o, v^c, q^o, p^c) \in \{0, 1\}^4$ (Equation `(2-5)`,
line 241). -/
noncomputable def avgSymbolEnergy2D (A : ℝ) : ℝ :=
  (1 / 16 : ℝ) *
    ∑ vo : Fin 2, ∑ vc : Fin 2, ∑ qo : Fin 2, ∑ pc : Fin 2,
      ((txSignal2D A vo vc qo pc).re ^ 2 + (txSignal2D A vo vc qo pc).im ^ 2)

/-- The 2D average symbol energy satisfies $\bar{E} = 2\bar{E}^i = A^2$ (Equation `(2-5)`,
line 241). -/
theorem avgSymbolEnergy2D_eq_two_mul_avgSymbolEnergy1D (A : ℝ) :
    avgSymbolEnergy2D A = 2 * avgSymbolEnergy1D A := by
  simp only [avgSymbolEnergy2D, avgSymbolEnergy1D_eq, Fin.sum_univ_two, Fin.isValue,
    txSignal2D_re, txSignal2D_im, quadTxSignal_eq_txSignal1D, txSignal1D_zero,
    txSignal1D_one_zero, txSignal1D_one_one]
  ring

theorem avgSymbolEnergy2D_eq_sq (A : ℝ) : avgSymbolEnergy2D A = A ^ 2 := by
  rw [avgSymbolEnergy2D_eq_two_mul_avgSymbolEnergy1D, avgSymbolEnergy1D_eq]
  ring

/-- Total two-dimensional complex Gaussian noise variance $\sigma^2 = (\sigma^i)^2 + (\sigma^q)^2$
(Equation `(2-5)`, line 241). -/
def totalNoiseVar2D (σi σq : ℝ) : ℝ :=
  σi ^ 2 + σq ^ 2

theorem totalNoiseVar2D_def (σi σq : ℝ) : totalNoiseVar2D σi σq = σi ^ 2 + σq ^ 2 := rfl

@[simp]
theorem totalNoiseVar2D_same (σi : ℝ) : totalNoiseVar2D σi σi = 2 * σi ^ 2 := by
  rw [totalNoiseVar2D, two_mul]

/-- Two-dimensional average SNR $\gamma = \bar{E} / \sigma^2$ with $\bar{E} = 2\bar{E}^i$ and
$\sigma^2 = (\sigma^i)^2 + (\sigma^q)^2$ (Equation `(2-5)`). -/
noncomputable def snr2D (A σi σq : ℝ) : ℝ :=
  avgSymbolEnergy2D A / totalNoiseVar2D σi σq

theorem snr2D_def (A σi σq : ℝ) :
    snr2D A σi σq = avgSymbolEnergy2D A / totalNoiseVar2D σi σq := rfl

/-- When the in-phase and quadrature noise powers are equal ($(\sigma^i)^2 = (\sigma^q)^2$), the
2D SNR $\bar{E}/\sigma^2 = 2\bar{E}^i / ((\sigma^i)^2 + (\sigma^q)^2)$ coincides with the 1D
in-phase SNR $\bar{E}^i / (\sigma^i)^2$ (Equations `(2-4)` and `(2-5)`). -/
theorem snr2D_eq_snr1D (A : ℝ) {σi σq : ℝ} (hσ : σi ^ 2 = σq ^ 2) :
    snr2D A σi σq = snr1D A σi := by
  rw [snr2D, avgSymbolEnergy2D_eq_two_mul_avgSymbolEnergy1D, totalNoiseVar2D, ← hσ,
    ← two_mul, snr1D_def]
  by_cases h0 : σi ^ 2 = 0
  · simp [h0]
  · exact mul_div_mul_left (avgSymbolEnergy1D A) (σi ^ 2) two_ne_zero

/-- Overall mutual information integral of the quadrature signal $I(X^q; Z^q)$ (Section II-B,
line 229). -/
noncomputable def quadMutualInfoIntegral (A σq : ℝ) : ℝ :=
  totalMutualInfo1DIntegral A σq

/-- Because the quadrature channel (Equation `(2-3)`) has the same signal constellation and noise
distribution as the in-phase channel (Equation `(1-4)`), their mutual informations are identical
when $\sigma_q = \sigma_i$ (Section II-B, line 229). -/
theorem quadMutualInfoIntegral_eq_inPhase (A σi : ℝ) :
    quadMutualInfoIntegral A σi = totalMutualInfo1DIntegral A σi := rfl

/-- Conditional 2D channel output density $p(z^i, z^q \mid v^o, v^c, q^o, p^c) =
p(z^i \mid v^o, v^c)\, p(z^q \mid q^o, p^c)$ for independent in-phase and quadrature AWGN
channels with noise standard deviations $\sigma_i$ and $\sigma_q$ (Equations `(1-1)`, `(1-4)`,
and `(2-3)`). -/
noncomputable def condPDF2D (A σi σq : ℝ) (vo vc qo pc : Fin 2) (z : ℝ × ℝ) : ℝ :=
  condPDF1D A σi vo vc z.1 * condPDF1D A σq qo pc z.2

theorem condPDF2D_def (A σi σq : ℝ) (vo vc qo pc : Fin 2) (z : ℝ × ℝ) :
    condPDF2D A σi σq vo vc qo pc z = condPDF1D A σi vo vc z.1 * condPDF1D A σq qo pc z.2 := rfl

theorem condPDF2D_pos (A : ℝ) {σi σq : ℝ} (hσi : σi ≠ 0) (hσq : σq ≠ 0)
    (vo vc qo pc : Fin 2) (z : ℝ × ℝ) :
    0 < condPDF2D A σi σq vo vc qo pc z :=
  mul_pos (condPDF1D_pos A hσi vo vc z.1) (condPDF1D_pos A hσq qo pc z.2)

/-- Marginal 2D channel output density
$p(z^i, z^q) = \frac{1}{16}\sum_{v^o, v^c, q^o, p^c} p(z^i, z^q \mid v^o, v^c, q^o, p^c)$
under equiprobable 2D bit tuples $(v^o, v^c, q^o, p^c) \in \{0, 1\}^4$ (Section II-B). -/
noncomputable def marginalPDF2D (A σi σq : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / 16 : ℝ) *
    ∑ vo : Fin 2, ∑ vc : Fin 2, ∑ qo : Fin 2, ∑ pc : Fin 2,
      condPDF2D A σi σq vo vc qo pc z

theorem marginalPDF2D_def (A σi σq : ℝ) (z : ℝ × ℝ) :
    marginalPDF2D A σi σq z =
      (1 / 16 : ℝ) *
        ∑ vo : Fin 2, ∑ vc : Fin 2, ∑ qo : Fin 2, ∑ pc : Fin 2,
          condPDF2D A σi σq vo vc qo pc z := rfl

/-- Independence factorization of the 2D marginal output density:
$p(z^i, z^q) = p(z^i)\, p(z^q)$. -/
theorem marginalPDF2D_eq_mul (A σi σq : ℝ) (z : ℝ × ℝ) :
    marginalPDF2D A σi σq z = marginalPDF1D A σi z.1 * marginalPDF1D A σq z.2 := by
  simp only [marginalPDF2D, condPDF2D, marginalPDF1D_def, Fin.sum_univ_two, Fin.isValue]
  ring

theorem marginalPDF2D_pos (A : ℝ) {σi σq : ℝ} (hσi : σi ≠ 0) (hσq : σq ≠ 0) (z : ℝ × ℝ) :
    0 < marginalPDF2D A σi σq z := by
  rw [marginalPDF2D_eq_mul]
  exact mul_pos (marginalPDF1D_pos A hσi z.1) (marginalPDF1D_pos A hσq z.2)

/-- Total 2D Shannon mutual information double integral $I(\mathbf{X}; \mathbf{Z})$ of the
complex AWGN OB-MLC channel over $\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}$ (Section II-B,
Equations `(2-4)` and `(2-5)`):
$$I(\mathbf{X}; \mathbf{Z}) = \frac{1}{16} \sum_{v^o, v^c, q^o, p^c \in \{0, 1\}}
  \iint_{\mathbb{R}^2} p(z^i, z^q \mid v^o, v^c, q^o, p^c)
    \log_2 \frac{p(z^i, z^q \mid v^o, v^c, q^o, p^c)}{p(z^i, z^q)} \, dz^i \, dz^q.$$ -/
noncomputable def totalMutualInfo2DIntegral (A σi σq : ℝ) : ℝ :=
  (1 / 16 : ℝ) *
    ∑ vo : Fin 2, ∑ vc : Fin 2, ∑ qo : Fin 2, ∑ pc : Fin 2,
      ∫ z : ℝ × ℝ,
        condPDF2D A σi σq vo vc qo pc z *
          logb 2 (condPDF2D A σi σq vo vc qo pc z / marginalPDF2D A σi σq z)

theorem totalMutualInfo2DIntegral_def (A σi σq : ℝ) :
    totalMutualInfo2DIntegral A σi σq =
      (1 / 16 : ℝ) *
        ∑ vo : Fin 2, ∑ vc : Fin 2, ∑ qo : Fin 2, ∑ pc : Fin 2,
          ∫ z : ℝ × ℝ,
            condPDF2D A σi σq vo vc qo pc z *
              logb 2 (condPDF2D A σi σq vo vc qo pc z / marginalPDF2D A σi σq z) := rfl

/-- **Fubini Additivity for Independent Orthogonal 2D Channels (Equations `(2-4)` and `(2-5)`)**:
For any amplitude $A \ge 0$ and noise standard deviations $\sigma_i, \sigma_q > 0$, the 2D Shannon
mutual information double integral splits via Fubini's theorem into the sum of the in-phase and
quadrature 1D Shannon mutual information integrals:
$$I(\mathbf{X}; \mathbf{Z}) = I(X^i; Z^i) + I(X^q; Z^q).$$ -/
theorem totalMutualInfo2DIntegral_eq_add {A σi σq : ℝ} (hA : 0 ≤ A)
    (hσi : 0 < σi) (hσq : 0 < σq) :
    totalMutualInfo2DIntegral A σi σq =
      totalMutualInfo1DIntegral A σi + quadMutualInfoIntegral A σq := by
  rw [totalMutualInfo2DIntegral_def]
  have hterm : ∀ vo vc qo pc : Fin 2,
      (∫ z : ℝ × ℝ, condPDF2D A σi σq vo vc qo pc z *
          logb 2 (condPDF2D A σi σq vo vc qo pc z / marginalPDF2D A σi σq z)) =
        (∫ z₁ : ℝ, condPDF1D A σi vo vc z₁ *
            logb 2 (condPDF1D A σi vo vc z₁ / marginalPDF1D A σi z₁)) +
          ∫ z₂ : ℝ, condPDF1D A σq qo pc z₂ *
            logb 2 (condPDF1D A σq qo pc z₂ / marginalPDF1D A σq z₂) := by
    intro vo vc qo pc
    let fi : ℝ → ℝ := fun z₁ ↦
      condPDF1D A σi vo vc z₁ * logb 2 (condPDF1D A σi vo vc z₁ / marginalPDF1D A σi z₁)
    let fq : ℝ → ℝ := fun z₂ ↦
      condPDF1D A σq qo pc z₂ * logb 2 (condPDF1D A σq qo pc z₂ / marginalPDF1D A σq z₂)
    have hfun :
        (fun z : ℝ × ℝ ↦ condPDF2D A σi σq vo vc qo pc z *
            logb 2 (condPDF2D A σi σq vo vc qo pc z / marginalPDF2D A σi σq z)) =
          fun z : ℝ × ℝ ↦
            fi z.1 * condPDF1D A σq qo pc z.2 + condPDF1D A σi vo vc z.1 * fq z.2 := by
      ext z
      rw [condPDF2D_def, marginalPDF2D_eq_mul, mul_div_mul_comm]
      have h1 : 0 < condPDF1D A σi vo vc z.1 / marginalPDF1D A σi z.1 :=
        div_pos (condPDF1D_pos A hσi.ne' vo vc z.1) (marginalPDF1D_pos A hσi.ne' z.1)
      have h2 : 0 < condPDF1D A σq qo pc z.2 / marginalPDF1D A σq z.2 :=
        div_pos (condPDF1D_pos A hσq.ne' qo pc z.2) (marginalPDF1D_pos A hσq.ne' z.2)
      rw [logb_mul h1.ne' h2.ne']
      simp only [fi, fq]
      ring
    have hint1 : Integrable (fun z : ℝ × ℝ ↦ fi z.1 * condPDF1D A σq qo pc z.2)
        (volume.prod volume) :=
      (integrable_condPDF1D_mul_log_marginal hA hσi vo vc).mul_prod
        (integrable_condPDF1D A σq qo pc)
    have hint2 : Integrable (fun z : ℝ × ℝ ↦ condPDF1D A σi vo vc z.1 * fq z.2)
        (volume.prod volume) :=
      (integrable_condPDF1D A σi vo vc).mul_prod
        (integrable_condPDF1D_mul_log_marginal hA hσq qo pc)
    rw [hfun, Measure.volume_eq_prod ℝ ℝ, integral_add hint1 hint2,
      integral_prod_mul fi (condPDF1D A σq qo pc),
      integral_prod_mul (condPDF1D A σi vo vc) fq,
      integral_condPDF1D A hσq qo pc, integral_condPDF1D A hσi vo vc, mul_one, one_mul]
  simp_rw [hterm]
  rw [quadMutualInfoIntegral, totalMutualInfo1DIntegral_def, totalMutualInfo1DIntegral_def]
  simp only [Fin.sum_univ_two, Fin.isValue]
  ring

/-- Total 2D mutual information $I(\mathbf{X}; \mathbf{Z}) = 2 I_o(\gamma) + I_B(2\gamma)$ as a
function of SNR $\gamma$ (Equations `(2-4)` and `(2-5)`). -/
noncomputable def totalMutualInfo2D (γ : ℝ) : ℝ :=
  2 * obMutualInfo γ + bpskMutualInfo (2 * γ)

theorem totalMutualInfo2D_def (γ : ℝ) :
    totalMutualInfo2D γ = 2 * obMutualInfo γ + bpskMutualInfo (2 * γ) := rfl

theorem totalMutualInfo2D_eq_two_mul_totalMutualInfo1D (γ : ℝ) :
    totalMutualInfo2D γ = 2 * totalMutualInfo1D γ := by
  rw [totalMutualInfo2D, totalMutualInfo1D_def]
  ring

/-- **Equation `(2-4)` (Total 2D OB-MLC Mutual Information in Terms of In-Phase SNR)**:
For $A \ge 0$ and equal in-phase and quadrature noise standard deviations $\sigma_i = \sigma_q > 0$,
$$I(\mathbf{X}; \mathbf{Z}) = 2 I_o(\bar{E}^i / \sigma_i^2) + I_B(2\bar{E}^i / \sigma_i^2).$$ -/
theorem totalMutualInfo2DIntegral_eq_inPhase_snr {A σi σq : ℝ} (hA : 0 ≤ A) (hσi : 0 < σi)
    (hσ : σq = σi) :
    totalMutualInfo2DIntegral A σi σq =
      2 * obMutualInfo (avgSymbolEnergy1D A / σi ^ 2) +
        bpskMutualInfo (2 * avgSymbolEnergy1D A / σi ^ 2) := by
  rw [totalMutualInfo2DIntegral_eq_add hA hσi (by rwa [hσ]), hσ, quadMutualInfoIntegral_eq_inPhase,
    totalMutualInfo1D_chain_rule hA hσi, totalMutualInfo1D_def, snr1D_def, mul_div_assoc]
  ring

/-- **Equation `(2-5)` (Total 2D OB-MLC Mutual Information in Terms of 2D Energy and Noise)**:
With $\sigma^2 = (\sigma^i)^2 + (\sigma^q)^2$ and $\bar{E} = 2\bar{E}^i$ under equal noise
standard deviations $\sigma_i = \sigma_q > 0$,
$$I(\mathbf{X}; \mathbf{Z}) = 2 I_o(\bar{E} / \sigma^2) + I_B(2\bar{E} / \sigma^2).$$ -/
theorem totalMutualInfo2DIntegral_eq_2D_snr {A σi σq : ℝ} (hA : 0 ≤ A) (hσi : 0 < σi)
    (hσ : σq = σi) :
    totalMutualInfo2DIntegral A σi σq =
      2 * obMutualInfo (avgSymbolEnergy2D A / totalNoiseVar2D σi σq) +
        bpskMutualInfo (2 * avgSymbolEnergy2D A / totalNoiseVar2D σi σq) := by
  rw [totalMutualInfo2DIntegral_eq_inPhase_snr hA hσi hσ]
  have hsnr : avgSymbolEnergy2D A / totalNoiseVar2D σi σq = avgSymbolEnergy1D A / σi ^ 2 := by
    have := snr2D_eq_snr1D A (σi := σi) (σq := σq) (by rw [hσ])
    simpa [snr2D, snr1D_def] using this
  rw [mul_div_assoc 2 (avgSymbolEnergy2D A), hsnr, ← mul_div_assoc]

/-- **Equation `(2-4)` (In-Phase SNR Form under Equal Noise Powers)**:
For $A \ge 0$ and $\sigma_i, \sigma_q > 0$ satisfying $(\sigma^i)^2 = (\sigma^q)^2$ (Section II-B,
line 229),
$$I(\mathbf{X}; \mathbf{Z}) = 2 I_o(\bar{E}^i / \sigma_i^2) + I_B(2\bar{E}^i / \sigma_i^2).$$ -/
theorem totalMutualInfo2DIntegral_eq_inPhase_snr_of_sq {A σi σq : ℝ} (hA : 0 ≤ A)
    (hσi : 0 < σi) (hσq : 0 < σq) (hσ : σi ^ 2 = σq ^ 2) :
    totalMutualInfo2DIntegral A σi σq =
      2 * obMutualInfo (avgSymbolEnergy1D A / σi ^ 2) +
        bpskMutualInfo (2 * avgSymbolEnergy1D A / σi ^ 2) :=
  totalMutualInfo2DIntegral_eq_inPhase_snr hA hσi ((sq_eq_sq₀ hσi.le hσq.le).mp hσ).symm

/-- **Equation `(2-5)` (2D SNR Form under Equal Noise Powers)**:
With $\sigma^2 = (\sigma^i)^2 + (\sigma^q)^2$ and $\bar{E} = 2\bar{E}^i$ for $A \ge 0$ and
$\sigma_i, \sigma_q > 0$ satisfying $(\sigma^i)^2 = (\sigma^q)^2$ (Section II-B, line 229),
$$I(\mathbf{X}; \mathbf{Z}) = 2 I_o(\bar{E} / \sigma^2) + I_B(2\bar{E} / \sigma^2).$$ -/
theorem totalMutualInfo2DIntegral_eq_2D_snr_of_sq {A σi σq : ℝ} (hA : 0 ≤ A)
    (hσi : 0 < σi) (hσq : 0 < σq) (hσ : σi ^ 2 = σq ^ 2) :
    totalMutualInfo2DIntegral A σi σq =
      2 * obMutualInfo (avgSymbolEnergy2D A / totalNoiseVar2D σi σq) +
        bpskMutualInfo (2 * avgSymbolEnergy2D A / totalNoiseVar2D σi σq) :=
  totalMutualInfo2DIntegral_eq_2D_snr hA hσi ((sq_eq_sq₀ hσi.le hσq.le).mp hσ).symm

/-! ### Section II-B: Low-Level QPSK MLC Mutual Information $I_{LQ}(\gamma)$ and Gain $D_T$ -/

/-- The complex 2D Gaussian kernel $f_{\mathbb{C}}(W_2, a) = e^{-\|W_2 - a\|^2}$ extending
Equation `(1-11)` to complex arguments $W_2, a \in \mathbb{C}$ (Equation `(eq_QMI_L)`, line 272). -/
noncomputable def complexGaussianKernel (w a : ℂ) : ℝ :=
  exp (-((w.re - a.re) ^ 2 + (w.im - a.im) ^ 2))

theorem complexGaussianKernel_def (w a : ℂ) :
    complexGaussianKernel w a = exp (-((w.re - a.re) ^ 2 + (w.im - a.im) ^ 2)) := rfl

/-- Norm-squared characterization of the complex Gaussian kernel
$f_{\mathbb{C}}(w, a) = e^{-\|w - a\|^2}$ (extending Equation `(1-11)` to $w, a \in \mathbb{C}$). -/
theorem complexGaussianKernel_eq_exp_neg_norm_sq (w a : ℂ) :
    complexGaussianKernel w a = exp (-‖w - a‖ ^ 2) := by
  rw [complexGaussianKernel_def, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im]
  congr 2
  ring

/-- The complex 2D Gaussian kernel factors into the product of the in-phase and quadrature 1D
Gaussian kernels: $f_{\mathbb{C}}(w, a) = f(\mathrm{Re}(w), \mathrm{Re}(a)) \cdot
f(\mathrm{Im}(w), \mathrm{Im}(a))$. -/
theorem complexGaussianKernel_eq_mul (w a : ℂ) :
    complexGaussianKernel w a = gaussianKernel w.re a.re * gaussianKernel w.im a.im := by
  rw [complexGaussianKernel, gaussianKernel_def, gaussianKernel_def, ← exp_add]
  congr 1
  ring

theorem complexGaussianKernel_pos (w a : ℂ) : 0 < complexGaussianKernel w a :=
  exp_pos _

theorem complexGaussianKernel_nonneg (w a : ℂ) : 0 ≤ complexGaussianKernel w a :=
  (exp_pos _).le

/-- The standard circularly symmetric complex Gaussian distribution $\mathcal{CN}(0, 1)$ on
$\mathbb{C}$, defined from the canonical shared `TauCeti.Probability.properComplexGaussianMeasure`
(Equation `(eq_QMI_L)`, line 272). -/
noncomputable def stdComplexGaussian : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)

theorem stdComplexGaussian_def :
    stdComplexGaussian =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
        (fun w ↦ w 0) := rfl

instance instIsProbabilityMeasureStdComplexGaussian :
    IsProbabilityMeasure stdComplexGaussian := by
  rw [stdComplexGaussian_def]
  infer_instance

/-- Pushing `stdComplexGaussian` forward along `(z.re, z.im)` yields the product of two
independent $\mathcal{N}(0, 1/2)$ marginals on $\mathbb{R} \times \mathbb{R}$. -/
theorem stdComplexGaussian_map_re_im :
    stdComplexGaussian.map (fun z : ℂ ↦ (z.re, z.im)) =
      stdHalfGaussian.prod stdHalfGaussian := by
  rw [stdComplexGaussian_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hval : (2⁻¹ : ℝ).toNNReal = (2⁻¹ : ℝ≥0) := by ext; norm_num
  have h := TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one 0
  simpa only [Function.comp_def, Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero,
    Matrix.one_apply_eq, Complex.one_re, one_div, hval, stdHalfGaussian_def] using h

/-- Expectation operator $\mathbb{E}_{W_2}[g(W_2)]$ with respect to $W_2 \sim \mathcal{CN}(0, 1)$
on $\mathbb{C}$ (Equation `(eq_QMI_L)`). -/
noncomputable def expectComplexGaussian (g : ℂ → ℝ) : ℝ :=
  ∫ w : ℂ, g w ∂stdComplexGaussian

theorem expectComplexGaussian_def (g : ℂ → ℝ) :
    expectComplexGaussian g = ∫ w : ℂ, g w ∂stdComplexGaussian := rfl

/-- Equivalence between `expectComplexGaussian g` on $\mathbb{C}$ and the product integral
against `stdHalfGaussian.prod stdHalfGaussian` on $\mathbb{R} \times \mathbb{R}$. -/
theorem expectComplexGaussian_eq_integral_prod (g : ℂ → ℝ) :
    expectComplexGaussian g =
      ∫ p : ℝ × ℝ, g ⟨p.1, p.2⟩ ∂(stdHalfGaussian.prod stdHalfGaussian) := by
  have hfn : (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) = fun z : ℂ ↦ (z.re, z.im) := by
    funext z
    exact Complex.measurableEquivRealProd_apply z
  have hmp :
      MeasurePreserving Complex.measurableEquivRealProd stdComplexGaussian
        (stdHalfGaussian.prod stdHalfGaussian) :=
    ⟨Complex.measurableEquivRealProd.measurable, by
      rw [hfn]
      exact stdComplexGaussian_map_re_im⟩
  have hint := hmp.integral_comp' (fun p : ℝ × ℝ ↦ g ⟨p.1, p.2⟩)
  rw [expectComplexGaussian_def, ← hint]
  rfl

/-- First expectation integrand of $I_{LQ}(\gamma)$ (line 266 of Equation `(eq_QMI_L)`). -/
noncomputable def qpskLowIntegrand1 (γ : ℝ) (w : ℂ) : ℝ :=
  logb 2 (1 +
    (complexGaussianKernel w ⟨-√γ, √γ⟩ + complexGaussianKernel w ⟨-√γ, -√γ⟩) /
      (complexGaussianKernel w 0 + complexGaussianKernel w ⟨-2 * √γ, 0⟩))

theorem qpskLowIntegrand1_def (γ : ℝ) (w : ℂ) :
    qpskLowIntegrand1 γ w =
      logb 2 (1 +
        (complexGaussianKernel w ⟨-√γ, √γ⟩ + complexGaussianKernel w ⟨-√γ, -√γ⟩) /
          (complexGaussianKernel w 0 + complexGaussianKernel w ⟨-2 * √γ, 0⟩)) := rfl

/-- Second expectation integrand of $I_{LQ}(\gamma)$ (line 267 of Equation `(eq_QMI_L)`). -/
noncomputable def qpskLowIntegrand2 (γ : ℝ) (w : ℂ) : ℝ :=
  logb 2 (1 +
    (complexGaussianKernel w ⟨√γ, √γ⟩ + complexGaussianKernel w ⟨√γ, -√γ⟩) /
      (complexGaussianKernel w ⟨2 * √γ, 0⟩ + complexGaussianKernel w 0))

theorem qpskLowIntegrand2_def (γ : ℝ) (w : ℂ) :
    qpskLowIntegrand2 γ w =
      logb 2 (1 +
        (complexGaussianKernel w ⟨√γ, √γ⟩ + complexGaussianKernel w ⟨√γ, -√γ⟩) /
          (complexGaussianKernel w ⟨2 * √γ, 0⟩ + complexGaussianKernel w 0)) := rfl

/-- Third expectation integrand of $I_{LQ}(\gamma)$ (line 268 of Equation `(eq_QMI_L)`). -/
noncomputable def qpskLowIntegrand3 (γ : ℝ) (w : ℂ) : ℝ :=
  logb 2 (1 +
    (complexGaussianKernel w ⟨√γ, -√γ⟩ + complexGaussianKernel w ⟨-√γ, -√γ⟩) /
      (complexGaussianKernel w 0 + complexGaussianKernel w ⟨0, -2 * √γ⟩))

theorem qpskLowIntegrand3_def (γ : ℝ) (w : ℂ) :
    qpskLowIntegrand3 γ w =
      logb 2 (1 +
        (complexGaussianKernel w ⟨√γ, -√γ⟩ + complexGaussianKernel w ⟨-√γ, -√γ⟩) /
          (complexGaussianKernel w 0 + complexGaussianKernel w ⟨0, -2 * √γ⟩)) := rfl

/-- Fourth expectation integrand of $I_{LQ}(\gamma)$ (line 269 of Equation `(eq_QMI_L)`). -/
noncomputable def qpskLowIntegrand4 (γ : ℝ) (w : ℂ) : ℝ :=
  logb 2 (1 +
    (complexGaussianKernel w ⟨√γ, √γ⟩ + complexGaussianKernel w ⟨-√γ, √γ⟩) /
      (complexGaussianKernel w ⟨0, 2 * √γ⟩ + complexGaussianKernel w 0))

theorem qpskLowIntegrand4_def (γ : ℝ) (w : ℂ) :
    qpskLowIntegrand4 γ w =
      logb 2 (1 +
        (complexGaussianKernel w ⟨√γ, √γ⟩ + complexGaussianKernel w ⟨-√γ, √γ⟩) /
          (complexGaussianKernel w ⟨0, 2 * √γ⟩ + complexGaussianKernel w 0)) := rfl

/-- Low-level mutual information $I_{LQ}(\gamma)$ of conventional QPSK multilevel coding from
Equation `(eq_QMI_L)` (lines 263-271). -/
noncomputable def qpskLowMutualInfo (γ : ℝ) : ℝ :=
  1 -
    (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand1 γ) -
    (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand2 γ) -
    (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand3 γ) -
    (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand4 γ)

theorem qpskLowMutualInfo_def (γ : ℝ) :
    qpskLowMutualInfo γ =
      1 -
        (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand1 γ) -
        (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand2 γ) -
        (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand3 γ) -
        (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand4 γ) := rfl

/-- The 1D OB likelihood ratio $\alpha_+(\gamma, u) = 2 f(u, -\sqrt{\gamma}) /
(f(u, 0) + f(u, -2\sqrt{\gamma}))$ for $+A$ transmission. -/
noncomputable def obRatioPos (γ u : ℝ) : ℝ :=
  2 * gaussianKernel u (-√γ) / (gaussianKernel u 0 + gaussianKernel u (-2 * √γ))

theorem obRatioPos_def (γ u : ℝ) :
    obRatioPos γ u =
      2 * gaussianKernel u (-√γ) / (gaussianKernel u 0 + gaussianKernel u (-2 * √γ)) := rfl

/-- The 1D OB likelihood ratio $\alpha_-(\gamma, u) = 2 f(u, \sqrt{\gamma}) /
(f(u, 0) + f(u, 2\sqrt{\gamma}))$ for $-A$ transmission. -/
noncomputable def obRatioNeg (γ u : ℝ) : ℝ :=
  2 * gaussianKernel u (√γ) / (gaussianKernel u 0 + gaussianKernel u (2 * √γ))

theorem obRatioNeg_def (γ u : ℝ) :
    obRatioNeg γ u =
      2 * gaussianKernel u (√γ) / (gaussianKernel u 0 + gaussianKernel u (2 * √γ)) := rfl

/-- The 1D OB likelihood ratio $\beta(\gamma, v) = (f(v, \sqrt{\gamma}) + f(v, -\sqrt{\gamma})) /
(2 f(v, 0))$ for vacant symbol transmission. -/
noncomputable def obRatioZero (γ v : ℝ) : ℝ :=
  (gaussianKernel v (√γ) + gaussianKernel v (-√γ)) / (2 * gaussianKernel v 0)

theorem obRatioZero_def (γ v : ℝ) :
    obRatioZero γ v =
      (gaussianKernel v (√γ) + gaussianKernel v (-√γ)) / (2 * gaussianKernel v 0) := rfl

theorem obRatioPos_nonneg (γ u : ℝ) : 0 ≤ obRatioPos γ u :=
  div_nonneg (mul_nonneg zero_le_two (gaussianKernel_nonneg _ _))
    (add_nonneg (gaussianKernel_nonneg _ _) (gaussianKernel_nonneg _ _))

theorem obRatioNeg_nonneg (γ u : ℝ) : 0 ≤ obRatioNeg γ u :=
  div_nonneg (mul_nonneg zero_le_two (gaussianKernel_nonneg _ _))
    (add_nonneg (gaussianKernel_nonneg _ _) (gaussianKernel_nonneg _ _))

theorem obRatioZero_nonneg (γ v : ℝ) : 0 ≤ obRatioZero γ v :=
  div_nonneg (add_nonneg (gaussianKernel_nonneg _ _) (gaussianKernel_nonneg _ _))
    (mul_nonneg zero_le_two (gaussianKernel_nonneg _ _))

theorem obRatioPos_le (γ u : ℝ) : obRatioPos γ u ≤ 2 * exp (u ^ 2) := by
  unfold obRatioPos
  have h1 := gaussianKernel_le_one u (-√γ)
  have h2 := gaussianKernel_pos u 0
  have h3 := gaussianKernel_nonneg u (-2 * √γ)
  calc
    2 * gaussianKernel u (-√γ) / (gaussianKernel u 0 + gaussianKernel u (-2 * √γ)) ≤
      (2 * 1) / gaussianKernel u 0 :=
      div_le_div₀ (by positivity) (by linarith) h2 (by linarith)
    _ = 2 * exp (u ^ 2) := by
      rw [gaussianKernel_zero_right, exp_neg]
      field_simp

theorem obRatioNeg_le (γ u : ℝ) : obRatioNeg γ u ≤ 2 * exp (u ^ 2) := by
  unfold obRatioNeg
  have h1 := gaussianKernel_le_one u (√γ)
  have h2 := gaussianKernel_pos u 0
  have h3 := gaussianKernel_nonneg u (2 * √γ)
  calc
    2 * gaussianKernel u (√γ) / (gaussianKernel u 0 + gaussianKernel u (2 * √γ)) ≤
      (2 * 1) / gaussianKernel u 0 :=
      div_le_div₀ (by positivity) (by linarith) h2 (by linarith)
    _ = 2 * exp (u ^ 2) := by
      rw [gaussianKernel_zero_right, exp_neg]
      field_simp

theorem obRatioZero_le (γ v : ℝ) : obRatioZero γ v ≤ exp (v ^ 2) := by
  unfold obRatioZero
  have h1 := gaussianKernel_le_one v (√γ)
  have h2 := gaussianKernel_le_one v (-√γ)
  rw [gaussianKernel_zero_right]
  calc
    (gaussianKernel v (√γ) + gaussianKernel v (-√γ)) / (2 * exp (-v ^ 2)) ≤
      (1 + 1) / (2 * exp (-v ^ 2)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = exp (v ^ 2) := by
      rw [exp_neg]
      field_simp
      ring

/-- Exact factorization of the four QPSK low-level integrands in Equation `(eq_QMI_L)` into
products of the 1D OB likelihood ratios `obRatioPos`, `obRatioNeg`, and `obRatioZero`. -/
theorem qpskLowIntegrand1_eq_obRatio (γ : ℝ) (w : ℂ) :
    qpskLowIntegrand1 γ w = logb 2 (1 + obRatioPos γ w.re * obRatioZero γ w.im) := by
  unfold qpskLowIntegrand1 obRatioPos obRatioZero
  simp only [complexGaussianKernel_eq_mul, Complex.zero_re, Complex.zero_im]
  congr 2
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  calc
    (gaussianKernel w.re (-√γ) * gaussianKernel w.im (√γ) +
        gaussianKernel w.re (-√γ) * gaussianKernel w.im (-√γ)) /
      (gaussianKernel w.re 0 * gaussianKernel w.im 0 +
        gaussianKernel w.re (-2 * √γ) * gaussianKernel w.im 0) =
      (2 * (gaussianKernel w.re (-√γ) *
        (gaussianKernel w.im (√γ) + gaussianKernel w.im (-√γ)))) /
      (2 * ((gaussianKernel w.re 0 + gaussianKernel w.re (-2 * √γ)) *
        gaussianKernel w.im 0)) := by
      rw [mul_div_mul_left _ _ h2]
      congr 1 <;> ring
    _ = 2 * gaussianKernel w.re (-√γ) /
        (gaussianKernel w.re 0 + gaussianKernel w.re (-2 * √γ)) *
        ((gaussianKernel w.im (√γ) + gaussianKernel w.im (-√γ)) /
          (2 * gaussianKernel w.im 0)) := by
      rw [div_mul_div_comm]
      congr 1 <;> ring

theorem qpskLowIntegrand2_eq_obRatio (γ : ℝ) (w : ℂ) :
    qpskLowIntegrand2 γ w = logb 2 (1 + obRatioNeg γ w.re * obRatioZero γ w.im) := by
  unfold qpskLowIntegrand2 obRatioNeg obRatioZero
  simp only [complexGaussianKernel_eq_mul, Complex.zero_re, Complex.zero_im]
  congr 2
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  calc
    (gaussianKernel w.re (√γ) * gaussianKernel w.im (√γ) +
        gaussianKernel w.re (√γ) * gaussianKernel w.im (-√γ)) /
      (gaussianKernel w.re (2 * √γ) * gaussianKernel w.im 0 +
        gaussianKernel w.re 0 * gaussianKernel w.im 0) =
      (2 * (gaussianKernel w.re (√γ) *
        (gaussianKernel w.im (√γ) + gaussianKernel w.im (-√γ)))) /
      (2 * ((gaussianKernel w.re 0 + gaussianKernel w.re (2 * √γ)) *
        gaussianKernel w.im 0)) := by
      rw [mul_div_mul_left _ _ h2]
      congr 1 <;> ring
    _ = 2 * gaussianKernel w.re (√γ) /
        (gaussianKernel w.re 0 + gaussianKernel w.re (2 * √γ)) *
        ((gaussianKernel w.im (√γ) + gaussianKernel w.im (-√γ)) /
          (2 * gaussianKernel w.im 0)) := by
      rw [div_mul_div_comm]
      congr 1 <;> ring

theorem qpskLowIntegrand3_eq_obRatio (γ : ℝ) (w : ℂ) :
    qpskLowIntegrand3 γ w = logb 2 (1 + obRatioZero γ w.re * obRatioPos γ w.im) := by
  unfold qpskLowIntegrand3 obRatioPos obRatioZero
  simp only [complexGaussianKernel_eq_mul, Complex.zero_re, Complex.zero_im]
  congr 2
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  calc
    (gaussianKernel w.re (√γ) * gaussianKernel w.im (-√γ) +
        gaussianKernel w.re (-√γ) * gaussianKernel w.im (-√γ)) /
      (gaussianKernel w.re 0 * gaussianKernel w.im 0 +
        gaussianKernel w.re 0 * gaussianKernel w.im (-2 * √γ)) =
      (2 * ((gaussianKernel w.re (√γ) + gaussianKernel w.re (-√γ)) *
        gaussianKernel w.im (-√γ))) /
      (2 * (gaussianKernel w.re 0 *
        (gaussianKernel w.im 0 + gaussianKernel w.im (-2 * √γ)))) := by
      rw [mul_div_mul_left _ _ h2]
      congr 1 <;> ring
    _ = (gaussianKernel w.re (√γ) + gaussianKernel w.re (-√γ)) /
        (2 * gaussianKernel w.re 0) *
        (2 * gaussianKernel w.im (-√γ) /
          (gaussianKernel w.im 0 + gaussianKernel w.im (-2 * √γ))) := by
      rw [div_mul_div_comm]
      congr 1 <;> ring

theorem qpskLowIntegrand4_eq_obRatio (γ : ℝ) (w : ℂ) :
    qpskLowIntegrand4 γ w = logb 2 (1 + obRatioZero γ w.re * obRatioNeg γ w.im) := by
  unfold qpskLowIntegrand4 obRatioNeg obRatioZero
  simp only [complexGaussianKernel_eq_mul, Complex.zero_re, Complex.zero_im]
  congr 2
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  calc
    (gaussianKernel w.re (√γ) * gaussianKernel w.im (√γ) +
        gaussianKernel w.re (-√γ) * gaussianKernel w.im (√γ)) /
      (gaussianKernel w.re 0 * gaussianKernel w.im (2 * √γ) +
        gaussianKernel w.re 0 * gaussianKernel w.im 0) =
      (2 * ((gaussianKernel w.re (√γ) + gaussianKernel w.re (-√γ)) *
        gaussianKernel w.im (√γ))) /
      (2 * (gaussianKernel w.re 0 *
        (gaussianKernel w.im 0 + gaussianKernel w.im (2 * √γ)))) := by
      rw [mul_div_mul_left _ _ h2]
      congr 1 <;> ring
    _ = (gaussianKernel w.re (√γ) + gaussianKernel w.re (-√γ)) /
        (2 * gaussianKernel w.re 0) *
        (2 * gaussianKernel w.im (√γ) /
          (gaussianKernel w.im 0 + gaussianKernel w.im (2 * √γ))) := by
      rw [div_mul_div_comm]
      congr 1 <;> ring

/-- Symmetry of $\mathbb{E}_{W_2}[\cdot]$ under swapping the in-phase and quadrature components of
$W_2 \sim \mathcal{CN}(0, 1)$. -/
theorem expectComplexGaussian_swap (g : ℂ → ℝ) :
    expectComplexGaussian (fun w ↦ g ⟨w.im, w.re⟩) = expectComplexGaussian g := by
  rw [expectComplexGaussian_eq_integral_prod, expectComplexGaussian_eq_integral_prod]
  exact integral_prod_swap (fun p : ℝ × ℝ ↦ g ⟨p.1, p.2⟩)

/-- By coordinate swap symmetry of $W_2 \sim \mathcal{CN}(0, 1)$, the third expectation in
Equation `(eq_QMI_L)` equals the first expectation. -/
theorem expectComplexGaussian_qpskLowIntegrand3_eq_1 (γ : ℝ) :
    expectComplexGaussian (qpskLowIntegrand3 γ) =
      expectComplexGaussian (qpskLowIntegrand1 γ) := by
  rw [← expectComplexGaussian_swap (qpskLowIntegrand1 γ)]
  congr 1 with w
  rw [qpskLowIntegrand3_eq_obRatio, qpskLowIntegrand1_eq_obRatio]
  simp [mul_comm]

/-- By coordinate swap symmetry of $W_2 \sim \mathcal{CN}(0, 1)$, the fourth expectation in
Equation `(eq_QMI_L)` equals the second expectation. -/
theorem expectComplexGaussian_qpskLowIntegrand4_eq_2 (γ : ℝ) :
    expectComplexGaussian (qpskLowIntegrand4 γ) =
      expectComplexGaussian (qpskLowIntegrand2 γ) := by
  rw [← expectComplexGaussian_swap (qpskLowIntegrand2 γ)]
  congr 1 with w
  rw [qpskLowIntegrand4_eq_obRatio, qpskLowIntegrand2_eq_obRatio]
  simp [mul_comm]

/-- Mutual information difference $D_T(\bar{E}/\sigma^2) = 2 I_o(\bar{E}/\sigma^2) -
I_{LQ}(\bar{E}/\sigma^2)$ between 2D OB-MLC and conventional QPSK MLC (Equation `(2-7)`). -/
noncomputable def mutualInfoDiff2D (γ : ℝ) : ℝ :=
  2 * obMutualInfo γ - qpskLowMutualInfo γ

theorem mutualInfoDiff2D_def (γ : ℝ) :
    mutualInfoDiff2D γ = 2 * obMutualInfo γ - qpskLowMutualInfo γ := rfl

/-- Because the high-level conditional mutual information of both 2D OB-MLC and QPSK MLC equals
$I_B(2\bar{E}/\sigma^2)$, the difference between their total mutual informations reduces to the
low-level difference $D_T(\bar{E}/\sigma^2) = 2 I_o(\bar{E}/\sigma^2) - I_{LQ}(\bar{E}/\sigma^2)$
(Section II-B, lines 274-278, Equation `(2-7)`). -/
theorem totalMutualInfo2D_sub_qpskMLC (γ : ℝ) :
    totalMutualInfo2D γ - (qpskLowMutualInfo γ + bpskMutualInfo (2 * γ)) =
      mutualInfoDiff2D γ := by
  rw [totalMutualInfo2D, mutualInfoDiff2D]
  ring

end Papers.arxiv_2105_11273
