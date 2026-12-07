module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. S. Shahriyer, A. S. M. Badrudduza, S.
   Shabab, M. K. Kundu, H. Yu, "Opportunistic Relay in Multicast Channels with Generalized
   Shadowed Fading Effects: A Physical Layer Security Perspective", arXiv:2106.08810 (v2),
   https://arxiv.org/abs/2106.08810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.SpecialFunctions.LogarithmicGammaIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# System Model, Channel Distributions, and Secrecy Metrics for Dual-Hop Opportunistic Multicasting

This module defines the physical-layer security (PLS) model of a dual-hop wireless multicast
network over independent $\kappa$-$\mu$ shadowed fading channels with $P$ amplify-and-forward
relays, $Q$ multi-antenna destination receivers ($G_Q$ antennas each), and $W$ multi-antenna
eavesdroppers ($G_W$ antennas each).

## Main declarations

* `relayReceivedSignal`, `receiverEffectiveChannel`, `receiverEffectiveNoise`,
  `receiverReceivedSignal`, `receiverReceivedSignal_eq`, `eavesdropperEffectiveChannel`,
  `eavesdropperEffectiveNoise`, `eavesdropperReceivedSignal`, `eavesdropperReceivedSignal_eq`,
  `hopLinkSNR`: baseband signal equations and instantaneous link SNRs.
* `kappaMuAlpha1`, `kappaMuRate`, `kappaMuAlpha3`, `kappaMuSeriesCoeff`,
  `kappaMuShadowedPDFHypergeom`, `kappaMuShadowedPDF`, `sourceRelayPDF`, `relayReceiverPDF`,
  `relayEavesdropperPDF`, `nakagamiSnrPDF`, `rayleighSnrPDF`, `oneSidedGaussianSnrPDF`,
  `ricianSnrPDF`: single-hop $\kappa$-$\mu$ shadowed fading PDFs and classical special cases.
* `kappaMuCCDFSeries`, `dualHopCDF`, `dualHopPDF`, `bestRelayCDF`, `bestRelayPDF`:
  dual-hop minimum-SNR and opportunistic best-relay order-statistic distributions.
* `OrderStatTupleIndex`, `multinomialPartitionSet`, `minReceiverPDFOrderStat`,
  `maxEavesdropperPDFOrderStat`, `minReceiverPDFSeries`, `maxEavesdropperPDFSeries`:
  multicast minimum and eavesdropper maximum order-statistic PDFs and multinomial series.
* `sopmThreshold`, `sopmIntegral`, `sopmClosedForm`, `sopmClosedFormRaw`, `pnsmcIntegral`,
  `pnsmcClosedForm`, `esmcIntegral`, `esmcClosedForm`, `esmcClosedFormRaw`:
  integral definitions and closed-form series expressions for SOPM, PNSMC, and ESMC.

## Source correspondence

* `main.tex` (`arXiv:2106.08810v2`, Section II and Section III):
  - Eqs. (1)–(3) and Section II-A: baseband signal model and link SNRs.
  - Table 1 and Eqs. (4)–(7): single-hop PDFs.
  - Eqs. (8)–(18): dual-hop SNR CDFs and PDFs.
  - Eqs. (19)–(27): best-relay selection CDFs and PDFs.
  - Eqs. (28)–(41): multicast and eavesdropper order-statistic PDFs.
  - Eqs. (42)–(48): SOPM, PNSMC, and ESMC definitions and closed forms.

## Formalization notes

* In `main.tex` (`arXiv:2106.08810v2`), Eq. (31)
  (line 397) writes $\Gamma(e_5 + \mu_a)$ instead of $\Gamma(s_3 + \mu_a)$ in $\lambda_{e_{11}}$;
  Eq. (44) (line 588) writes a minus sign instead of a plus sign before the second
  inner series ($\mathcal{J}_2 / \omega_6$ branch) inside $1 - [\cdots]$; and Eq. (48)
  (line 703) writes a minus sign instead of a plus sign before the second inner series
  ($\mathcal{J}_7 / D_8$ branch) inside $-\sum [\cdots]$. Both repaired (`sopmClosedForm`,
  `esmcClosedForm`) and un-repaired (`sopmClosedFormRaw`, `esmcClosedFormRaw`) forms are defined.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_08810

/-! ### Baseband Signal Equations and Instantaneous Link SNRs -/

/-- Received signal $y_{s,a} = f_{s,a} x + z_a$ at the $a$-th single-antenna relay during the
first hop. -/
def relayReceivedSignal (f_sa x z_a : ℂ) : ℂ :=
  f_sa * x + z_a

/-- Evaluation lemma for `relayReceivedSignal`. -/
@[simp, grind =]
theorem relayReceivedSignal_apply (f_sa x z_a : ℂ) :
    relayReceivedSignal f_sa x z_a = f_sa * x + z_a := by
  unfold relayReceivedSignal; rfl

/-- Effective cascaded channel vector $\mathbf{d}_{a,b} = f_{s,a} \mathbf{g}_{a,b}$ from the
source through the $a$-th relay to the $b$-th $G_Q$-antenna destination receiver. -/
def receiverEffectiveChannel {G_Q : ℕ} (g_ab : EuclideanSpace ℂ (Fin G_Q)) (f_sa : ℂ) :
    EuclideanSpace ℂ (Fin G_Q) :=
  f_sa • g_ab

/-- Evaluation lemma for `receiverEffectiveChannel`. -/
@[simp, grind =]
theorem receiverEffectiveChannel_apply {G_Q : ℕ} (g_ab : EuclideanSpace ℂ (Fin G_Q)) (f_sa : ℂ) :
    receiverEffectiveChannel g_ab f_sa = f_sa • g_ab := by
  unfold receiverEffectiveChannel; rfl

/-- Effective noise vector $\mathbf{u}_b = z_a \mathbf{g}_{a,b} + \mathbf{j}_b$ at the $b$-th
$G_Q$-antenna destination receiver. -/
def receiverEffectiveNoise {G_Q : ℕ} (g_ab j_b : EuclideanSpace ℂ (Fin G_Q)) (z_a : ℂ) :
    EuclideanSpace ℂ (Fin G_Q) :=
  z_a • g_ab + j_b

/-- Evaluation lemma for `receiverEffectiveNoise`. -/
@[simp, grind =]
theorem receiverEffectiveNoise_apply {G_Q : ℕ} (g_ab j_b : EuclideanSpace ℂ (Fin G_Q)) (z_a : ℂ) :
    receiverEffectiveNoise g_ab j_b z_a = z_a • g_ab + j_b := by
  unfold receiverEffectiveNoise; rfl

/-- Received signal $\mathbf{y}_{a,b} = y_{s,a} \mathbf{g}_{a,b} + \mathbf{j}_b$ at the $b$-th
destination receiver during the second hop. -/
def receiverReceivedSignal {G_Q : ℕ} (g_ab : EuclideanSpace ℂ (Fin G_Q)) (f_sa x z_a : ℂ)
    (j_b : EuclideanSpace ℂ (Fin G_Q)) : EuclideanSpace ℂ (Fin G_Q) :=
  relayReceivedSignal f_sa x z_a • g_ab + j_b

/-- Evaluation lemma for `receiverReceivedSignal`. -/
@[simp, grind =]
theorem receiverReceivedSignal_apply {G_Q : ℕ} (g_ab : EuclideanSpace ℂ (Fin G_Q)) (f_sa x z_a : ℂ)
    (j_b : EuclideanSpace ℂ (Fin G_Q)) :
    receiverReceivedSignal g_ab f_sa x z_a j_b = relayReceivedSignal f_sa x z_a • g_ab + j_b := by
  unfold receiverReceivedSignal; rfl

/-- Equivalence $\mathbf{y}_{a,b} = x \mathbf{d}_{a,b} + \mathbf{u}_b$ for the destination
receiver signal. -/
theorem receiverReceivedSignal_eq {G_Q : ℕ} (g_ab : EuclideanSpace ℂ (Fin G_Q)) (f_sa x z_a : ℂ)
    (j_b : EuclideanSpace ℂ (Fin G_Q)) :
    receiverReceivedSignal g_ab f_sa x z_a j_b =
      x • receiverEffectiveChannel g_ab f_sa + receiverEffectiveNoise g_ab j_b z_a := by
  simp only [receiverReceivedSignal_apply, relayReceivedSignal_apply,
    receiverEffectiveChannel_apply, receiverEffectiveNoise_apply, add_smul, mul_smul]
  rw [smul_comm f_sa x g_ab, add_assoc]

/-- Effective cascaded channel vector $\mathbf{d}_{a,c} = f_{s,a} \mathbf{h}_{a,c}$ to the $c$-th
$G_W$-antenna eavesdropper. -/
def eavesdropperEffectiveChannel {G_W : ℕ} (h_ac : EuclideanSpace ℂ (Fin G_W)) (f_sa : ℂ) :
    EuclideanSpace ℂ (Fin G_W) :=
  f_sa • h_ac

/-- Evaluation lemma for `eavesdropperEffectiveChannel`. -/
@[simp, grind =]
theorem eavesdropperEffectiveChannel_apply {G_W : ℕ} (h_ac : EuclideanSpace ℂ (Fin G_W))
    (f_sa : ℂ) :
    eavesdropperEffectiveChannel h_ac f_sa = f_sa • h_ac := by
  unfold eavesdropperEffectiveChannel; rfl

/-- Effective noise vector $\mathbf{v}_c = z_a \mathbf{h}_{a,c} + \mathbf{k}_c$ at the $c$-th
$G_W$-antenna eavesdropper. -/
def eavesdropperEffectiveNoise {G_W : ℕ} (h_ac k_c : EuclideanSpace ℂ (Fin G_W)) (z_a : ℂ) :
    EuclideanSpace ℂ (Fin G_W) :=
  z_a • h_ac + k_c

/-- Evaluation lemma for `eavesdropperEffectiveNoise`. -/
@[simp, grind =]
theorem eavesdropperEffectiveNoise_apply {G_W : ℕ} (h_ac k_c : EuclideanSpace ℂ (Fin G_W))
    (z_a : ℂ) :
    eavesdropperEffectiveNoise h_ac k_c z_a = z_a • h_ac + k_c := by
  unfold eavesdropperEffectiveNoise; rfl

/-- Received signal $\mathbf{y}_{a,c} = y_{s,a} \mathbf{h}_{a,c} + \mathbf{k}_c$ at the $c$-th
eavesdropper during the second hop. -/
def eavesdropperReceivedSignal {G_W : ℕ} (h_ac : EuclideanSpace ℂ (Fin G_W)) (f_sa x z_a : ℂ)
    (k_c : EuclideanSpace ℂ (Fin G_W)) : EuclideanSpace ℂ (Fin G_W) :=
  relayReceivedSignal f_sa x z_a • h_ac + k_c

/-- Evaluation lemma for `eavesdropperReceivedSignal`. -/
@[simp, grind =]
theorem eavesdropperReceivedSignal_apply {G_W : ℕ} (h_ac : EuclideanSpace ℂ (Fin G_W))
    (f_sa x z_a : ℂ) (k_c : EuclideanSpace ℂ (Fin G_W)) :
    eavesdropperReceivedSignal h_ac f_sa x z_a k_c =
      relayReceivedSignal f_sa x z_a • h_ac + k_c := by
  unfold eavesdropperReceivedSignal; rfl

/-- Equivalence $\mathbf{y}_{a,c} = x \mathbf{d}_{a,c} + \mathbf{v}_c$ for the eavesdropper
received signal. -/
theorem eavesdropperReceivedSignal_eq {G_W : ℕ} (h_ac : EuclideanSpace ℂ (Fin G_W))
    (f_sa x z_a : ℂ) (k_c : EuclideanSpace ℂ (Fin G_W)) :
    eavesdropperReceivedSignal h_ac f_sa x z_a k_c =
      x • eavesdropperEffectiveChannel h_ac f_sa + eavesdropperEffectiveNoise h_ac k_c z_a := by
  simp only [eavesdropperReceivedSignal_apply, relayReceivedSignal_apply,
    eavesdropperEffectiveChannel_apply, eavesdropperEffectiveNoise_apply, add_smul, mul_smul]
  rw [smul_comm f_sa x h_ac, add_assoc]

/-- Instantaneous link SNR $(T / N) \|h\|^2$ on a $G$-antenna wireless link. -/
def hopLinkSNR {G : ℕ} (txPower noisePower : ℝ) (h : EuclideanSpace ℂ (Fin G)) : ℝ :=
  (txPower / noisePower) * ‖h‖ ^ 2

/-- Evaluation lemma for `hopLinkSNR`. -/
@[simp, grind =]
theorem hopLinkSNR_apply {G : ℕ} (txPower noisePower : ℝ) (h : EuclideanSpace ℂ (Fin G)) :
    hopLinkSNR txPower noisePower h = (txPower / noisePower) * ‖h‖ ^ 2 := by
  unfold hopLinkSNR; rfl

/-! ### Single-Hop $\kappa$-$\mu$ Shadowed Fading PDFs and Classical Special Cases -/

/-- Leading normalization constant $\alpha_1$ of the $\kappa$-$\mu$ shadowed fading PDF. -/
def kappaMuAlpha1 (κ μ m avgSnr : ℝ) : ℝ :=
  μ ^ μ * m ^ m * (1 + κ) ^ μ / (Real.Gamma μ * avgSnr ^ μ * (μ * κ + m) ^ m)

/-- Evaluation lemma for `kappaMuAlpha1`. -/
@[simp, grind =]
theorem kappaMuAlpha1_apply (κ μ m avgSnr : ℝ) :
    kappaMuAlpha1 κ μ m avgSnr =
      μ ^ μ * m ^ m * (1 + κ) ^ μ / (Real.Gamma μ * avgSnr ^ μ * (μ * κ + m) ^ m) := by
  unfold kappaMuAlpha1; rfl

/-- Exponential decay rate $\mathcal{A}_2 = \mu (1 + \kappa) / \bar{\lambda}$ of the
$\kappa$-$\mu$ shadowed fading PDF. -/
def kappaMuRate (κ μ avgSnr : ℝ) : ℝ :=
  μ * (1 + κ) / avgSnr

/-- Evaluation lemma for `kappaMuRate`. -/
@[simp, grind =]
theorem kappaMuRate_apply (κ μ avgSnr : ℝ) :
    kappaMuRate κ μ avgSnr = μ * (1 + κ) / avgSnr := by
  unfold kappaMuRate; rfl

/-- Confluent hypergeometric argument scale $\alpha_3 = \mu^2 \kappa (1 + \kappa) /
((\mu \kappa + m) \bar{\lambda})$ of the $\kappa$-$\mu$ shadowed fading PDF. -/
def kappaMuAlpha3 (κ μ m avgSnr : ℝ) : ℝ :=
  μ ^ 2 * κ * (1 + κ) / ((μ * κ + m) * avgSnr)

/-- Evaluation lemma for `kappaMuAlpha3`. -/
@[simp, grind =]
theorem kappaMuAlpha3_apply (κ μ m avgSnr : ℝ) :
    kappaMuAlpha3 κ μ m avgSnr = μ ^ 2 * κ * (1 + κ) / ((μ * κ + m) * avgSnr) := by
  unfold kappaMuAlpha3; rfl

/-- $n$-th Gamma-exponential series weight $\mathcal{A}_1(n)$ of the $\kappa$-$\mu$ shadowed
fading PDF. -/
def kappaMuSeriesCoeff (κ μ m avgSnr : ℝ) (n : ℕ) : ℝ :=
  kappaMuAlpha1 κ μ m avgSnr *
    (Real.Gamma μ * Real.Gamma (m + n) * kappaMuAlpha3 κ μ m avgSnr ^ n /
      (Real.Gamma m * Real.Gamma (μ + n) * (n.factorial : ℝ)))

/-- Evaluation lemma for `kappaMuSeriesCoeff`. -/
@[simp, grind =]
theorem kappaMuSeriesCoeff_apply (κ μ m avgSnr : ℝ) (n : ℕ) :
    kappaMuSeriesCoeff κ μ m avgSnr n =
      kappaMuAlpha1 κ μ m avgSnr *
        (Real.Gamma μ * Real.Gamma (m + n) * kappaMuAlpha3 κ μ m avgSnr ^ n /
          (Real.Gamma m * Real.Gamma (μ + n) * (n.factorial : ℝ))) := by
  unfold kappaMuSeriesCoeff; rfl

/-- Confluent hypergeometric representation of the $\kappa$-$\mu$ shadowed fading SNR PDF on
$(0, \infty)$, extended by `0` on $(-\infty, 0]$. -/
def kappaMuShadowedPDFHypergeom (κ μ m avgSnr lam : ℝ) : ℝ :=
  if 0 < lam then
    kappaMuAlpha1 κ μ m avgSnr * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) *
      lam ^ (μ - 1) *
        SpecialFunctions.confluentHypergeometric m μ (kappaMuAlpha3 κ μ m avgSnr * lam)
  else 0

/-- Evaluation lemma for `kappaMuShadowedPDFHypergeom` on `(0, ∞)`. -/
@[simp, grind =]
theorem kappaMuShadowedPDFHypergeom_of_pos {κ μ m avgSnr lam : ℝ} (hlam : 0 < lam) :
    kappaMuShadowedPDFHypergeom κ μ m avgSnr lam =
      kappaMuAlpha1 κ μ m avgSnr * Real.exp (-(kappaMuRate κ μ avgSnr * lam)) *
        lam ^ (μ - 1) *
          SpecialFunctions.confluentHypergeometric m μ (kappaMuAlpha3 κ μ m avgSnr * lam) := by
  unfold kappaMuShadowedPDFHypergeom; exact ite_eq_left hlam

/-- Evaluation lemma for `kappaMuShadowedPDFHypergeom` on `(-∞, 0]`. -/
@[simp, grind =]
theorem kappaMuShadowedPDFHypergeom_of_nonpos {κ μ m avgSnr lam : ℝ} (hlam : lam ≤ 0) :
    kappaMuShadowedPDFHypergeom κ μ m avgSnr lam = 0 := by
  unfold kappaMuShadowedPDFHypergeom; exact ite_eq_right (not_lt.2 hlam)

/-- Infinite Gamma-exponential series representation of the $\kappa$-$\mu$ shadowed fading SNR PDF
on $(0, \infty)$, extended by `0` on $(-\infty, 0]$. -/
def kappaMuShadowedPDF (κ μ m avgSnr lam : ℝ) : ℝ :=
  if 0 < lam then
    ∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
      Real.exp (-(kappaMuRate κ μ avgSnr * lam)) * lam ^ (μ - 1 + (n : ℝ))
  else 0

/-- Evaluation lemma for `kappaMuShadowedPDF` on `(0, ∞)`. -/
@[simp, grind =]
theorem kappaMuShadowedPDF_of_pos {κ μ m avgSnr lam : ℝ} (hlam : 0 < lam) :
    kappaMuShadowedPDF κ μ m avgSnr lam =
      ∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
        Real.exp (-(kappaMuRate κ μ avgSnr * lam)) * lam ^ (μ - 1 + (n : ℝ)) := by
  unfold kappaMuShadowedPDF; exact ite_eq_left hlam

/-- Evaluation lemma for `kappaMuShadowedPDF` on `(-∞, 0]`. -/
@[simp, grind =]
theorem kappaMuShadowedPDF_of_nonpos {κ μ m avgSnr lam : ℝ} (hlam : lam ≤ 0) :
    kappaMuShadowedPDF κ μ m avgSnr lam = 0 := by
  unfold kappaMuShadowedPDF; exact ite_eq_right (not_lt.2 hlam)

/-- First-hop $S \to a$ instantaneous SNR PDF $f_{s,a}(\lambda)$. -/
def sourceRelayPDF (κ_a μ_a m_a avgSnr_sa lam : ℝ) : ℝ :=
  kappaMuShadowedPDF κ_a μ_a m_a avgSnr_sa lam

/-- Evaluation lemma for `sourceRelayPDF`. -/
@[simp, grind =]
theorem sourceRelayPDF_apply (κ_a μ_a m_a avgSnr_sa lam : ℝ) :
    sourceRelayPDF κ_a μ_a m_a avgSnr_sa lam = kappaMuShadowedPDF κ_a μ_a m_a avgSnr_sa lam := by
  unfold sourceRelayPDF; rfl

/-- Second-hop $a \to b$ instantaneous SNR PDF $f_{a,b}(\lambda)$ for a $G_Q$-antenna receiver. -/
def relayReceiverPDF (G_Q : ℕ) (κ_b μ_b m_b avgSnr_ab lam : ℝ) : ℝ :=
  kappaMuShadowedPDF κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam

/-- Evaluation lemma for `relayReceiverPDF`. -/
@[simp, grind =]
theorem relayReceiverPDF_apply (G_Q : ℕ) (κ_b μ_b m_b avgSnr_ab lam : ℝ) :
    relayReceiverPDF G_Q κ_b μ_b m_b avgSnr_ab lam =
      kappaMuShadowedPDF κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam := by
  unfold relayReceiverPDF; rfl

/-- Second-hop $a \to c$ instantaneous SNR PDF $f_{a,c}(\lambda)$ for a $G_W$-antenna
eavesdropper. -/
def relayEavesdropperPDF (G_W : ℕ) (κ_c μ_c m_c avgSnr_ac lam : ℝ) : ℝ :=
  kappaMuShadowedPDF κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam

/-- Evaluation lemma for `relayEavesdropperPDF`. -/
@[simp, grind =]
theorem relayEavesdropperPDF_apply (G_W : ℕ) (κ_c μ_c m_c avgSnr_ac lam : ℝ) :
    relayEavesdropperPDF G_W κ_c μ_c m_c avgSnr_ac lam =
      kappaMuShadowedPDF κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam := by
  unfold relayEavesdropperPDF; rfl

/-- Classical Nakagami-$m$ instantaneous SNR PDF on `(0, ∞)`. -/
def nakagamiSnrPDF (m avgSnr lam : ℝ) : ℝ :=
  if 0 < lam then
    m ^ m / (Real.Gamma m * avgSnr ^ m) * lam ^ (m - 1) * Real.exp (-(m * lam / avgSnr))
  else 0

/-- Evaluation lemma for `nakagamiSnrPDF` on `(0, ∞)`. -/
@[simp, grind =]
theorem nakagamiSnrPDF_of_pos {m avgSnr lam : ℝ} (hlam : 0 < lam) :
    nakagamiSnrPDF m avgSnr lam =
      m ^ m / (Real.Gamma m * avgSnr ^ m) * lam ^ (m - 1) * Real.exp (-(m * lam / avgSnr)) := by
  unfold nakagamiSnrPDF; exact ite_eq_left hlam

/-- Evaluation lemma for `nakagamiSnrPDF` on `(-∞, 0]`. -/
@[simp, grind =]
theorem nakagamiSnrPDF_of_nonpos {m avgSnr lam : ℝ} (hlam : lam ≤ 0) :
    nakagamiSnrPDF m avgSnr lam = 0 := by
  unfold nakagamiSnrPDF; exact ite_eq_right (not_lt.2 hlam)

/-- Classical Rayleigh instantaneous SNR PDF on `(0, ∞)`. -/
def rayleighSnrPDF (avgSnr lam : ℝ) : ℝ :=
  if 0 < lam then (1 / avgSnr) * Real.exp (-(lam / avgSnr)) else 0

/-- Evaluation lemma for `rayleighSnrPDF` on `(0, ∞)`. -/
@[simp, grind =]
theorem rayleighSnrPDF_of_pos {avgSnr lam : ℝ} (hlam : 0 < lam) :
    rayleighSnrPDF avgSnr lam = (1 / avgSnr) * Real.exp (-(lam / avgSnr)) := by
  unfold rayleighSnrPDF; exact ite_eq_left hlam

/-- Evaluation lemma for `rayleighSnrPDF` on `(-∞, 0]`. -/
@[simp, grind =]
theorem rayleighSnrPDF_of_nonpos {avgSnr lam : ℝ} (hlam : lam ≤ 0) :
    rayleighSnrPDF avgSnr lam = 0 := by
  unfold rayleighSnrPDF; exact ite_eq_right (not_lt.2 hlam)

/-- Classical one-sided Gaussian instantaneous SNR PDF on `(0, ∞)`. -/
def oneSidedGaussianSnrPDF (avgSnr lam : ℝ) : ℝ :=
  if 0 < lam then
    (1 / Real.sqrt (2 * Real.pi * avgSnr * lam)) * Real.exp (-(lam / (2 * avgSnr)))
  else 0

/-- Evaluation lemma for `oneSidedGaussianSnrPDF` on `(0, ∞)`. -/
@[simp, grind =]
theorem oneSidedGaussianSnrPDF_of_pos {avgSnr lam : ℝ} (hlam : 0 < lam) :
    oneSidedGaussianSnrPDF avgSnr lam =
      (1 / Real.sqrt (2 * Real.pi * avgSnr * lam)) * Real.exp (-(lam / (2 * avgSnr))) := by
  unfold oneSidedGaussianSnrPDF; exact ite_eq_left hlam

/-- Evaluation lemma for `oneSidedGaussianSnrPDF` on `(-∞, 0]`. -/
@[simp, grind =]
theorem oneSidedGaussianSnrPDF_of_nonpos {avgSnr lam : ℝ} (hlam : lam ≤ 0) :
    oneSidedGaussianSnrPDF avgSnr lam = 0 := by
  unfold oneSidedGaussianSnrPDF; exact ite_eq_right (not_lt.2 hlam)

/-- Classical Rician-$K$ instantaneous SNR PDF on `(0, ∞)` with modified Bessel factor
$I_0(2\sqrt{K(1+K)\lambda/\bar{\lambda}}) =
\sum_{n=0}^{\infty} (n!)^{-2} (K(1+K)\lambda/\bar{\lambda})^n$. -/
def ricianSnrPDF (K avgSnr lam : ℝ) : ℝ :=
  if 0 < lam then
    ((1 + K) / avgSnr) * Real.exp (-K - (1 + K) * lam / avgSnr) *
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ ^ 2) * (K * (1 + K) * lam / avgSnr) ^ n
  else 0

/-- Evaluation lemma for `ricianSnrPDF` on `(0, ∞)`. -/
@[simp, grind =]
theorem ricianSnrPDF_of_pos {K avgSnr lam : ℝ} (hlam : 0 < lam) :
    ricianSnrPDF K avgSnr lam =
      ((1 + K) / avgSnr) * Real.exp (-K - (1 + K) * lam / avgSnr) *
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ ^ 2) * (K * (1 + K) * lam / avgSnr) ^ n := by
  unfold ricianSnrPDF; exact ite_eq_left hlam

/-- Evaluation lemma for `ricianSnrPDF` on `(-∞, 0]`. -/
@[simp, grind =]
theorem ricianSnrPDF_of_nonpos {K avgSnr lam : ℝ} (hlam : lam ≤ 0) :
    ricianSnrPDF K avgSnr lam = 0 := by
  unfold ricianSnrPDF; exact ite_eq_right (not_lt.2 hlam)

/-! ### Dual-Hop and Best-Relay Selection CCDFs, CDFs, and PDFs -/

/-- Complementary CDF series $\Pr(\Lambda > \lambda)$ for a $\kappa$-$\mu$ shadowed fading SNR
with parameters $(\kappa, \mu, m, \bar{\lambda})$ at threshold $\lambda \ge 0$. -/
def kappaMuCCDFSeries (κ μ m avgSnr lam : ℝ) : ℝ :=
  ∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
    kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
    Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam)

/-- Evaluation lemma for `kappaMuCCDFSeries`. -/
@[simp, grind =]
theorem kappaMuCCDFSeries_apply (κ μ m avgSnr lam : ℝ) :
    kappaMuCCDFSeries κ μ m avgSnr lam =
      ∑' n : ℕ, kappaMuSeriesCoeff κ μ m avgSnr n *
        kappaMuRate κ μ avgSnr ^ (-(μ + (n : ℝ))) *
        Real.upperIncompleteGamma (μ + (n : ℝ)) (kappaMuRate κ μ avgSnr * lam) := by
  unfold kappaMuCCDFSeries; rfl

/-- Dual-hop minimum-SNR cumulative distribution function $F_{s,\bullet}(\lambda) =
1 - \Pr(\lambda_{s,a} > \lambda) \Pr(\lambda_{a,\bullet} > \lambda)$. -/
def dualHopCDF (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) : ℝ :=
  1 - kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam * kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam

/-- Evaluation lemma for `dualHopCDF`. -/
@[simp, grind =]
theorem dualHopCDF_apply (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) :
    dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam =
      1 - kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam *
        kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam := by
  unfold dualHopCDF; rfl

/-- Dual-hop minimum-SNR probability density function $f_{s,\bullet}(\lambda)$ for
$\lambda > 0$. -/
def dualHopPDF (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) : ℝ :=
  kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1 lam * kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam +
    kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2 lam * kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam

/-- Evaluation lemma for `dualHopPDF`. -/
@[simp, grind =]
theorem dualHopPDF_apply (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) :
    dualHopPDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam =
      kappaMuShadowedPDF κ_1 μ_1 m_1 avgSnr_1 lam * kappaMuCCDFSeries κ_2 μ_2 m_2 avgSnr_2 lam +
        kappaMuShadowedPDF κ_2 μ_2 m_2 avgSnr_2 lam *
          kappaMuCCDFSeries κ_1 μ_1 m_1 avgSnr_1 lam := by
  unfold dualHopPDF; rfl

/-- Best-relay selection cumulative distribution function $F_{*,\bullet}(\lambda) =
[F_{s,\bullet}(\lambda)]^P$ over $P$ relays. -/
def bestRelayCDF (P : ℕ) (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) : ℝ :=
  dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ^ P

/-- Evaluation lemma for `bestRelayCDF`. -/
@[simp, grind =]
theorem bestRelayCDF_apply (P : ℕ) (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) :
    bestRelayCDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam =
      dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ^ P := by
  unfold bestRelayCDF; rfl

/-- Best-relay selection probability density function $f_{*,\bullet}(\lambda) =
P f_{s,\bullet}(\lambda) [F_{s,\bullet}(\lambda)]^{P - 1}$ over $P$ relays. -/
def bestRelayPDF (P : ℕ) (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) : ℝ :=
  (P : ℝ) * dualHopPDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam *
    dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ^ (P - 1)

/-- Evaluation lemma for `bestRelayPDF`. -/
@[simp, grind =]
theorem bestRelayPDF_apply (P : ℕ) (κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam : ℝ) :
    bestRelayPDF P κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam =
      (P : ℝ) * dualHopPDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam *
        dualHopCDF κ_1 μ_1 m_1 avgSnr_1 κ_2 μ_2 m_2 avgSnr_2 lam ^ (P - 1) := by
  unfold bestRelayPDF; rfl

/-! ### Multicast Minimum and Eavesdropper Maximum Order-Statistic PDFs -/

/-- Worst-case multicast receiver SNR order-statistic PDF
$f_{\lambda_{\min}}(\lambda) = Q f_{*,b}(\lambda) [1 - F_{*,b}(\lambda)]^{Q - 1}$. -/
def minReceiverPDFOrderStat (P Q G_Q : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam : ℝ) : ℝ :=
  (Q : ℝ) *
    bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam *
    (1 - bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam) ^ (Q - 1)

/-- Evaluation lemma for `minReceiverPDFOrderStat`. -/
@[simp, grind =]
theorem minReceiverPDFOrderStat_apply (P Q G_Q : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam : ℝ) :
    minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam =
      (Q : ℝ) *
        bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam *
        (1 - bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_b (G_Q * μ_b) (G_Q * m_b) avgSnr_ab lam) ^
          (Q - 1) := by
  unfold minReceiverPDFOrderStat; rfl

/-- Best-case eavesdropper SNR order-statistic PDF
$f_{\lambda_{\max}}(\lambda) = W f_{*,c}(\lambda) [F_{*,c}(\lambda)]^{W - 1}$. -/
def maxEavesdropperPDFOrderStat (P W G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam : ℝ) : ℝ :=
  (W : ℝ) *
    bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam *
    bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam ^ (W - 1)

/-- Evaluation lemma for `maxEavesdropperPDFOrderStat`. -/
@[simp, grind =]
theorem maxEavesdropperPDFOrderStat_apply (P W G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam : ℝ) :
    maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam =
      (W : ℝ) *
        bestRelayPDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam *
        bestRelayCDF P κ_a μ_a m_a avgSnr_sa κ_c (G_W * μ_c) (G_W * m_c) avgSnr_ac lam ^
          (W - 1) := by
  unfold maxEavesdropperPDFOrderStat; rfl

/-- Four-index set $\{(e_1, e_2, r_1, r_2) \in \mathbb{N}^4 : r_1 < \mu_1 + e_1,\;
r_2 < \mu_2 + e_2\}$ indexing the Erlang polynomial expansion of the product of upper
incomplete Gamma functions. -/
abbrev OrderStatTupleIndex (μ_1 μ_2 : ℕ) : Type :=
  { idx : ℕ × ℕ × ℕ × ℕ // idx.2.2.1 < μ_1 + idx.1 ∧ idx.2.2.2 < μ_2 + idx.2.1 }

/-- Multinomial partition set $\varpi_k = \{ g : I \to_0 \mathbb{N} \mid \sum_{i \in I} g(i) = k \}$
of finitely supported non-negative integer multiplicities summing to $k$. -/
def multinomialPartitionSet (μ_1 μ_2 k : ℕ) : Set (OrderStatTupleIndex μ_1 μ_2 →₀ ℕ) :=
  { g | g.sum (fun _ v ↦ v) = k }

/-- Membership characterization for `multinomialPartitionSet`. -/
@[simp, grind =]
theorem mem_multinomialPartitionSet_iff {μ_1 μ_2 k : ℕ}
    {g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ} :
    g ∈ multinomialPartitionSet μ_1 μ_2 k ↔ g.sum (fun _ v ↦ v) = k := by
  unfold multinomialPartitionSet; rfl

/-- Binomial coefficient $\lambda_{e_9} = (-1)^{e_8 + e_9} \binom{Q - 1}{e_8}
\binom{P + P e_8 - 1}{e_9}$ in the expansion of $f_{\lambda_{\min}}$. -/
def multicastBinomCoeff (P Q e_8 e_9 : ℕ) : ℝ :=
  (-1 : ℝ) ^ (e_8 + e_9) * ((Q - 1).choose e_8 : ℝ) * ((P + P * e_8 - 1).choose e_9 : ℝ)

/-- Evaluation lemma for `multicastBinomCoeff`. -/
@[simp, grind =]
theorem multicastBinomCoeff_apply (P Q e_8 e_9 : ℕ) :
    multicastBinomCoeff P Q e_8 e_9 =
      (-1 : ℝ) ^ (e_8 + e_9) * ((Q - 1).choose e_8 : ℝ) *
        ((P + P * e_8 - 1).choose e_9 : ℝ) := by
  unfold multicastBinomCoeff; rfl

/-- Binomial coefficient $\lambda_{e_{14}} = (-1)^{e_{14}} \binom{P W - 1}{e_{14}}$ in the
expansion of $f_{\lambda_{\max}}$. -/
def eavesdropperBinomCoeff (P W e_14 : ℕ) : ℝ :=
  (-1 : ℝ) ^ e_14 * ((P * W - 1).choose e_14 : ℝ)

/-- Evaluation lemma for `eavesdropperBinomCoeff`. -/
@[simp, grind =]
theorem eavesdropperBinomCoeff_apply (P W e_14 : ℕ) :
    eavesdropperBinomCoeff P W e_14 = (-1 : ℝ) ^ e_14 * ((P * W - 1).choose e_14 : ℝ) := by
  unfold eavesdropperBinomCoeff; rfl

/-- Four-index Erlang expansion weight $\lambda_{e_{13}}(e_1, e_2, r_1, r_2)$ for two $\kappa$-$\mu$
shadowed links with positive integer cluster parameters $\mu_1, \mu_2$. -/
def tupleErlangCoeff (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (idx : OrderStatTupleIndex μ_1 μ_2) : ℝ :=
  let e_1 := idx.1.1
  let e_2 := idx.1.2.1
  let r_1 := idx.1.2.2.1
  let r_2 := idx.1.2.2.2
  let rA := kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1
  let rB := kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2
  kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 e_1 *
    kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 e_2 *
    (((μ_1 + e_1 - 1).factorial : ℝ) * ((μ_2 + e_2 - 1).factorial : ℝ)) /
    ((r_1.factorial : ℝ) * (r_2.factorial : ℝ) *
      rA ^ (μ_1 + e_1 - r_1) * rB ^ (μ_2 + e_2 - r_2))

/-- Evaluation lemma for `tupleErlangCoeff`. -/
@[simp, grind =]
theorem tupleErlangCoeff_apply (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (idx : OrderStatTupleIndex μ_1 μ_2) :
    tupleErlangCoeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 idx =
      kappaMuSeriesCoeff κ_1 (μ_1 : ℝ) m_1 avgSnr_1 idx.1.1 *
        kappaMuSeriesCoeff κ_2 (μ_2 : ℝ) m_2 avgSnr_2 idx.1.2.1 *
        (((μ_1 + idx.1.1 - 1).factorial : ℝ) * ((μ_2 + idx.1.2.1 - 1).factorial : ℝ)) /
        ((idx.1.2.2.1.factorial : ℝ) * (idx.1.2.2.2.factorial : ℝ) *
          kappaMuRate κ_1 (μ_1 : ℝ) avgSnr_1 ^ (μ_1 + idx.1.1 - idx.1.2.2.1) *
          kappaMuRate κ_2 (μ_2 : ℝ) avgSnr_2 ^ (μ_2 + idx.1.2.1 - idx.1.2.2.2)) := by
  unfold tupleErlangCoeff; rfl

/-- Multinomial partition weight $\lambda_{\varpi} = \mathrm{multinomial}(g) \prod_{i}
\lambda_{e_{13}}(i)^{g(i)}$ for a finitely supported multiplicity tuple $g$. -/
def multinomialTupleWeight (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ) : ℝ :=
  (Finsupp.multinomial g : ℝ) *
    g.prod (fun idx v ↦ tupleErlangCoeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 idx ^ v)

/-- Evaluation lemma for `multinomialTupleWeight`. -/
@[simp, grind =]
theorem multinomialTupleWeight_apply (μ_1 μ_2 : ℕ) (κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 : ℝ)
    (g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ) :
    multinomialTupleWeight μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 g =
      (Finsupp.multinomial g : ℝ) *
        g.prod (fun idx v ↦
          tupleErlangCoeff μ_1 μ_2 κ_1 m_1 avgSnr_1 κ_2 m_2 avgSnr_2 idx ^ v) := by
  simp only [multinomialTupleWeight]

/-- Cumulative power exponent $\Psi_{\varpi}(g) = \sum_{i} (r_1(i) + r_2(i)) g(i)$. -/
def multinomialPowerSum {μ_1 μ_2 : ℕ} (g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ) : ℕ :=
  g.sum (fun idx v ↦ (idx.1.2.2.1 + idx.1.2.2.2) * v)

/-- Evaluation lemma for `multinomialPowerSum`. -/
@[simp, grind =]
theorem multinomialPowerSum_apply {μ_1 μ_2 : ℕ} (g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ) :
    multinomialPowerSum g = g.sum (fun idx v ↦ (idx.1.2.2.1 + idx.1.2.2.2) * v) := by
  simp only [multinomialPowerSum]

/-- Cumulative exponential decay rate $\Lambda_{\varpi}(g) = \sum_{i} (r_A + r_B) g(i)$. -/
def multinomialRateSum {μ_1 μ_2 : ℕ} (rA rB : ℝ) (g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ) : ℝ :=
  g.sum (fun _ v ↦ (rA + rB) * (v : ℝ))

/-- Evaluation lemma for `multinomialRateSum`. -/
@[simp, grind =]
theorem multinomialRateSum_apply {μ_1 μ_2 : ℕ} (rA rB : ℝ)
    (g : OrderStatTupleIndex μ_1 μ_2 →₀ ℕ) :
    multinomialRateSum rA rB g = g.sum (fun _ v ↦ (rA + rB) * (v : ℝ)) := by
  simp only [multinomialRateSum]

/-- First-branch coefficient $\lambda_{e_{10}}(s_2, e_4, e_{10})$ in the Erlang expansion of
$f_{s,b}(\lambda)$ (for integer $\mu_a, G_Q \mu_b \ge 1$). -/
def receiverBranch1Coeff (μ_a μ_b_tot : ℕ) (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ)
    (s_2 e_4 e_10 : ℕ) : ℝ :=
  let rB := kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab
  kappaMuSeriesCoeff κ_a (μ_a : ℝ) m_a avgSnr_sa s_2 *
    kappaMuSeriesCoeff κ_b (μ_b_tot : ℝ) m_b avgSnr_ab e_4 *
    ((μ_b_tot + e_4 - 1).factorial : ℝ) * rB ^ e_10 /
    ((e_10.factorial : ℝ) * rB ^ (μ_b_tot + e_4))

/-- Evaluation lemma for `receiverBranch1Coeff`. -/
@[simp, grind =]
theorem receiverBranch1Coeff_apply (μ_a μ_b_tot : ℕ) (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ)
    (s_2 e_4 e_10 : ℕ) :
    receiverBranch1Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab s_2 e_4 e_10 =
      kappaMuSeriesCoeff κ_a (μ_a : ℝ) m_a avgSnr_sa s_2 *
        kappaMuSeriesCoeff κ_b (μ_b_tot : ℝ) m_b avgSnr_ab e_4 *
        ((μ_b_tot + e_4 - 1).factorial : ℝ) *
        kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab ^ e_10 /
        ((e_10.factorial : ℝ) *
          kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab ^ (μ_b_tot + e_4)) := by
  simp only [receiverBranch1Coeff]

/-- Second-branch coefficient $\lambda_{e_{11}}(s_3, e_5, e_{11})$ in the Erlang expansion of
$f_{s,b}(\lambda)$ (with corrected $\Gamma(\mu_a + s_3) = (\mu_a + s_3 - 1)!$). -/
def receiverBranch2Coeff (μ_a μ_b_tot : ℕ) (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ)
    (s_3 e_5 e_11 : ℕ) : ℝ :=
  let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
  kappaMuSeriesCoeff κ_a (μ_a : ℝ) m_a avgSnr_sa s_3 *
    kappaMuSeriesCoeff κ_b (μ_b_tot : ℝ) m_b avgSnr_ab e_5 *
    ((μ_a + s_3 - 1).factorial : ℝ) * rA ^ e_11 /
    ((e_11.factorial : ℝ) * rA ^ (μ_a + s_3))

/-- Evaluation lemma for `receiverBranch2Coeff`. -/
@[simp, grind =]
theorem receiverBranch2Coeff_apply (μ_a μ_b_tot : ℕ) (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ)
    (s_3 e_5 e_11 : ℕ) :
    receiverBranch2Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab s_3 e_5 e_11 =
      kappaMuSeriesCoeff κ_a (μ_a : ℝ) m_a avgSnr_sa s_3 *
        kappaMuSeriesCoeff κ_b (μ_b_tot : ℝ) m_b avgSnr_ab e_5 *
        ((μ_a + s_3 - 1).factorial : ℝ) *
        kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa ^ e_11 /
        ((e_11.factorial : ℝ) *
          kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa ^ (μ_a + s_3)) := by
  simp only [receiverBranch2Coeff]

/-- Un-repaired second-branch coefficient $\lambda_{e_{11}}^{\mathrm{raw}}$ using
$\Gamma(e_5 + \mu_a)$ as printed in line 397 of `main.tex`. -/
def receiverBranch2CoeffRaw (μ_a μ_b_tot : ℕ) (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ)
    (s_3 e_5 e_11 : ℕ) : ℝ :=
  let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
  kappaMuSeriesCoeff κ_a (μ_a : ℝ) m_a avgSnr_sa s_3 *
    kappaMuSeriesCoeff κ_b (μ_b_tot : ℝ) m_b avgSnr_ab e_5 *
    ((μ_a + e_5 - 1).factorial : ℝ) * rA ^ e_11 /
    ((e_11.factorial : ℝ) * rA ^ (μ_a + s_3))

/-- Evaluation lemma for `receiverBranch2CoeffRaw`. -/
@[simp, grind =]
theorem receiverBranch2CoeffRaw_apply (μ_a μ_b_tot : ℕ) (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ)
    (s_3 e_5 e_11 : ℕ) :
    receiverBranch2CoeffRaw μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab s_3 e_5 e_11 =
      kappaMuSeriesCoeff κ_a (μ_a : ℝ) m_a avgSnr_sa s_3 *
        kappaMuSeriesCoeff κ_b (μ_b_tot : ℝ) m_b avgSnr_ab e_5 *
        ((μ_a + e_5 - 1).factorial : ℝ) *
        kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa ^ e_11 /
        ((e_11.factorial : ℝ) *
          kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa ^ (μ_a + s_3)) := by
  simp only [receiverBranch2CoeffRaw]

/-- Closed-form multinomial series representation of $f_{\lambda_{\min}}(\lambda)$ for positive
integer cluster parameters $\mu_a, G_Q \mu_b \ge 1$ and $\lambda > 0$. -/
def minReceiverPDFSeries (P Q G_Q μ_a μ_b : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam : ℝ) : ℝ :=
  let μ_b_tot := G_Q * μ_b
  let m_b_tot := (G_Q : ℝ) * m_b
  let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
  let rB := kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab
  if 0 < lam then
    ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
      ∑' g : multinomialPartitionSet μ_a μ_b_tot e_9,
        let w := (P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9 *
          multinomialTupleWeight μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab g.1
        let rate := rA + rB + multinomialRateSum rA rB g.1
        let branch1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_b_tot + e_4),
          w *
            receiverBranch1Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab s_2 e_4 e_10 *
            lam ^ (μ_a + multinomialPowerSum g.1 + s_2 + e_10 - 1)
        let branch2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_a + s_3),
          w *
            receiverBranch2Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab s_3 e_5 e_11 *
            lam ^ (μ_b_tot + multinomialPowerSum g.1 + e_5 + e_11 - 1)
        (branch1 + branch2) * Real.exp (-(rate * lam))
  else 0

/-- Evaluation lemma for `minReceiverPDFSeries` on `(0, ∞)`. -/
@[simp, grind =]
theorem minReceiverPDFSeries_of_pos (P Q G_Q μ_a μ_b : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam =
      let μ_b_tot := G_Q * μ_b
      let m_b_tot := (G_Q : ℝ) * m_b
      let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
      let rB := kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab
      ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
        ∑' g : multinomialPartitionSet μ_a μ_b_tot e_9,
          let w := (P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9 *
            multinomialTupleWeight μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab g.1
          let rate := rA + rB + multinomialRateSum rA rB g.1
          let branch1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_b_tot + e_4),
            w *
              receiverBranch1Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab
                s_2 e_4 e_10 *
              lam ^ (μ_a + multinomialPowerSum g.1 + s_2 + e_10 - 1)
          let branch2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_a + s_3),
            w *
              receiverBranch2Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab
                s_3 e_5 e_11 *
              lam ^ (μ_b_tot + multinomialPowerSum g.1 + e_5 + e_11 - 1)
          (branch1 + branch2) * Real.exp (-(rate * lam)) := by
  rw [minReceiverPDFSeries]; exact ite_eq_left hlam

/-- Evaluation lemma for `minReceiverPDFSeries` on `(-∞, 0]`. -/
@[simp, grind =]
theorem minReceiverPDFSeries_of_nonpos (P Q G_Q μ_a μ_b : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    minReceiverPDFSeries P Q G_Q μ_a μ_b κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab lam = 0 := by
  rw [minReceiverPDFSeries]; exact ite_eq_right (not_lt.2 hlam)

/-- Closed-form multinomial series representation of $f_{\lambda_{\max}}(\lambda)$ for positive
integer cluster parameters $\mu_a, G_W \mu_c \ge 1$ and $\lambda > 0$. -/
def maxEavesdropperPDFSeries (P W G_W μ_a μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam : ℝ) : ℝ :=
  let μ_c_tot := G_W * μ_c
  let m_c_tot := (G_W : ℝ) * m_c
  let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
  let rC := kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac
  if 0 < lam then
    ∑ e_14 ∈ Finset.range (P * W),
      ∑' h : multinomialPartitionSet μ_a μ_c_tot e_14,
        let w := (P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14 *
          multinomialTupleWeight μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac h.1
        let rate := rA + rC + multinomialRateSum rA rC h.1
        let branch1 := ∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
          w *
            receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac s_4 e_6 e_15 *
            lam ^ (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1)
        let branch2 := ∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
          w *
            receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac s_5 e_7 e_16 *
            lam ^ (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1)
        (branch1 + branch2) * Real.exp (-(rate * lam))
  else 0

/-- Evaluation lemma for `maxEavesdropperPDFSeries` on `(0, ∞)`. -/
@[simp, grind =]
theorem maxEavesdropperPDFSeries_of_pos (P W G_W μ_a μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam =
      let μ_c_tot := G_W * μ_c
      let m_c_tot := (G_W : ℝ) * m_c
      let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
      let rC := kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac
      ∑ e_14 ∈ Finset.range (P * W),
        ∑' h : multinomialPartitionSet μ_a μ_c_tot e_14,
          let w := (P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14 *
            multinomialTupleWeight μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac h.1
          let rate := rA + rC + multinomialRateSum rA rC h.1
          let branch1 := ∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
            w *
              receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                s_4 e_6 e_15 *
              lam ^ (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1)
          let branch2 := ∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
            w *
              receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                s_5 e_7 e_16 *
              lam ^ (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1)
          (branch1 + branch2) * Real.exp (-(rate * lam)) := by
  rw [maxEavesdropperPDFSeries]; exact ite_eq_left hlam

/-- Evaluation lemma for `maxEavesdropperPDFSeries` on `(-∞, 0]`. -/
@[simp, grind =]
theorem maxEavesdropperPDFSeries_of_nonpos (P W G_W μ_a μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    maxEavesdropperPDFSeries P W G_W μ_a μ_c κ_a m_a avgSnr_sa κ_c m_c avgSnr_ac lam = 0 := by
  rw [maxEavesdropperPDFSeries]; exact ite_eq_right (not_lt.2 hlam)

/-! ### Physical-Layer Secrecy Performance Metrics: SOPM, PNSMC, and ESMC -/

/-- Target secrecy rate SNR threshold $\psi_s(\xi_s, \lambda_c^*) =
2^{\xi_s}(1 + \lambda_c^*) - 1$. -/
def sopmThreshold (ξ_s lam_c : ℝ) : ℝ :=
  (2 : ℝ) ^ ξ_s * (1 + lam_c) - 1

/-- Evaluation lemma for `sopmThreshold`. -/
@[simp, grind =]
theorem sopmThreshold_apply (ξ_s lam_c : ℝ) :
    sopmThreshold ξ_s lam_c = (2 : ℝ) ^ ξ_s * (1 + lam_c) - 1 := by
  simp only [sopmThreshold]

/-- Double-integral definition of the secure outage probability for multicasting (SOPM),
$P_{\mathrm{out}}(\xi_s) = 1 - \int_0^\infty \int_{\psi_s}^\infty f_{\lambda_{\min}}(\lambda_b^*)
f_{\lambda_{\max}}(\lambda_c^*)\,d\lambda_b^*\,d\lambda_c^*$. -/
def sopmIntegral (P Q W G_Q G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac ξ_s : ℝ) : ℝ :=
  1 - ∫ lam_c in Ioi (0 : ℝ),
    maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam_c *
      ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
        minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam_b

/-- Unfolding lemma for `sopmIntegral`. -/
theorem sopmIntegral_def (P Q W G_Q G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac ξ_s : ℝ) :
    sopmIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac ξ_s =
      1 - ∫ lam_c in Ioi (0 : ℝ),
        maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam_c *
          ∫ lam_b in Ioi (sopmThreshold ξ_s lam_c),
            minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam_b := by
  simp only [sopmIntegral]

/-- Double-integral definition of the probability of non-zero secrecy multicast capacity (PNSMC),
$\Pr(\mathcal{C}_{s,m} > 0) = \int_0^\infty \int_0^{\lambda_b^*} f_{\lambda_{\min}}(\lambda_b^*)
f_{\lambda_{\max}}(\lambda_c^*)\,d\lambda_c^*\,d\lambda_b^*$. -/
def pnsmcIntegral (P Q W G_Q G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac : ℝ) : ℝ :=
  ∫ lam_b in Ioi (0 : ℝ),
    minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam_b *
      ∫ lam_c in Ioc (0 : ℝ) lam_b,
        maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam_c

/-- Unfolding lemma for `pnsmcIntegral`. -/
theorem pnsmcIntegral_def (P Q W G_Q G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac : ℝ) :
    pnsmcIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac =
      ∫ lam_b in Ioi (0 : ℝ),
        minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam_b *
          ∫ lam_c in Ioc (0 : ℝ) lam_b,
            maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa
              κ_c μ_c m_c avgSnr_ac lam_c := by
  simp only [pnsmcIntegral]

/-- Integral definition of the ergodic secrecy multicast capacity (ESMC),
$\langle \mathcal{C}_{s,m} \rangle = \int_0^\infty \log_2(1 + \lambda_b^*)
f_{\lambda_{\min}}(\lambda_b^*)\,d\lambda_b^* - \int_0^\infty \log_2(1 + \lambda_c^*)
f_{\lambda_{\max}}(\lambda_c^*)\,d\lambda_c^*$. -/
def esmcIntegral (P Q W G_Q G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac : ℝ) : ℝ :=
  (∫ lam_b in Ioi (0 : ℝ), Real.logb 2 (1 + lam_b) *
    minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam_b) -
  (∫ lam_c in Ioi (0 : ℝ), Real.logb 2 (1 + lam_c) *
    maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam_c)

/-- Unfolding lemma for `esmcIntegral`. -/
theorem esmcIntegral_def (P Q W G_Q G_W : ℕ)
    (κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab κ_c μ_c m_c avgSnr_ac : ℝ) :
    esmcIntegral P Q W G_Q G_W κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab
        κ_c μ_c m_c avgSnr_ac =
      (∫ lam_b in Ioi (0 : ℝ), Real.logb 2 (1 + lam_b) *
        minReceiverPDFOrderStat P Q G_Q κ_a μ_a m_a avgSnr_sa κ_b μ_b m_b avgSnr_ab lam_b) -
      (∫ lam_c in Ioi (0 : ℝ), Real.logb 2 (1 + lam_c) *
        maxEavesdropperPDFOrderStat P W G_W κ_a μ_a m_a avgSnr_sa κ_c μ_c m_c avgSnr_ac lam_c) := by
  simp only [esmcIntegral]

/-- Single monomial term contribution to the closed-form SOPM series. -/
def sopmTermPair (J_1 J_6 : ℝ) (J_3 J_8 : ℕ) (J_5 J_10 ξ_s : ℝ) : ℝ :=
  let p := (2 : ℝ) ^ ξ_s - 1
  let q := (2 : ℝ) ^ ξ_s
  ∑ f_2 ∈ Finset.range (J_3 + 1), ∑ f_4 ∈ Finset.range (f_2 + 1),
    let omega := J_1 * (J_3.factorial : ℝ) * (f_2.choose f_4 : ℝ) * p ^ (f_2 - f_4) /
      ((f_2.factorial : ℝ) * J_5 ^ (J_3 - f_2 + 1) * q ^ (-(f_4 : ℤ)) * Real.exp (J_5 * p))
    J_6 * omega * ((J_8 + f_4).factorial : ℝ) /
      (J_10 + J_5 * q) ^ (J_8 + f_4 + 1)

/-- Evaluation lemma for `sopmTermPair`. -/
@[simp, grind =]
theorem sopmTermPair_apply (J_1 J_6 : ℝ) (J_3 J_8 : ℕ) (J_5 J_10 ξ_s : ℝ) :
    sopmTermPair J_1 J_6 J_3 J_8 J_5 J_10 ξ_s =
      let p := (2 : ℝ) ^ ξ_s - 1
      let q := (2 : ℝ) ^ ξ_s
      ∑ f_2 ∈ Finset.range (J_3 + 1), ∑ f_4 ∈ Finset.range (f_2 + 1),
        let omega := J_1 * (J_3.factorial : ℝ) * (f_2.choose f_4 : ℝ) * p ^ (f_2 - f_4) /
          ((f_2.factorial : ℝ) * J_5 ^ (J_3 - f_2 + 1) * q ^ (-(f_4 : ℤ)) * Real.exp (J_5 * p))
        J_6 * omega * ((J_8 + f_4).factorial : ℝ) /
          (J_10 + J_5 * q) ^ (J_8 + f_4 + 1) := by
  simp only [sopmTermPair]

/-- Parameterized closed-form series expression for SOPM with branch sign `sign ∈ {1, -1}`
(`sign = 1` gives the repaired formula; `sign = -1` reproduces the printed Eq. (44)). -/
def sopmClosedFormSigned (sign : ℝ) (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) : ℝ :=
  let μ_b_tot := G_Q * μ_b
  let μ_c_tot := G_W * μ_c
  let m_b_tot := (G_Q : ℝ) * m_b
  let m_c_tot := (G_W : ℝ) * m_c
  let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
  let rB := kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab
  let rC := kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac
  1 - ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
    ∑' g : multinomialPartitionSet μ_a μ_b_tot e_9,
      ∑ e_14 ∈ Finset.range (P * W),
        ∑' h : multinomialPartitionSet μ_a μ_c_tot e_14,
          let w_b := (P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9 *
            multinomialTupleWeight μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab g.1
          let w_c := (P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14 *
            multinomialTupleWeight μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac h.1
          let J_5 := rA + rB + multinomialRateSum rA rB g.1
          let J_10 := rA + rC + multinomialRateSum rA rC h.1
          let part1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_b_tot + e_4),
            let J_1 := w_b *
              receiverBranch1Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab s_2 e_4 e_10
            let J_3 := μ_a + multinomialPowerSum g.1 + s_2 + e_10 - 1
            (∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
              sopmTermPair J_1
                (w_c * receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                  s_4 e_6 e_15)
                J_3 (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1) J_5 J_10 ξ_s) +
            (∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
              sopmTermPair J_1
                (w_c * receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                  s_5 e_7 e_16)
                J_3 (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1) J_5 J_10 ξ_s)
          let part2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_a + s_3),
            let J_2 := w_b *
              receiverBranch2Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab s_3 e_5 e_11
            let J_4 := μ_b_tot + multinomialPowerSum g.1 + e_5 + e_11 - 1
            (∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
              sopmTermPair J_2
                (w_c * receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                  s_4 e_6 e_15)
                J_4 (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1) J_5 J_10 ξ_s) +
            (∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
              sopmTermPair J_2
                (w_c * receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                  s_5 e_7 e_16)
                J_4 (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1) J_5 J_10 ξ_s)
          part1 + sign * part2

/-- Unfolding lemma for `sopmClosedFormSigned`. -/
theorem sopmClosedFormSigned_def (sign : ℝ) (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) :
    sopmClosedFormSigned sign P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s =
      let μ_b_tot := G_Q * μ_b
      let μ_c_tot := G_W * μ_c
      let m_b_tot := (G_Q : ℝ) * m_b
      let m_c_tot := (G_W : ℝ) * m_c
      let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
      let rB := kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab
      let rC := kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac
      1 - ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
        ∑' g : multinomialPartitionSet μ_a μ_b_tot e_9,
          ∑ e_14 ∈ Finset.range (P * W),
            ∑' h : multinomialPartitionSet μ_a μ_c_tot e_14,
              let w_b := (P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9 *
                multinomialTupleWeight μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab g.1
              let w_c := (P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14 *
                multinomialTupleWeight μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac h.1
              let J_5 := rA + rB + multinomialRateSum rA rB g.1
              let J_10 := rA + rC + multinomialRateSum rA rC h.1
              let part1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_b_tot + e_4),
                let J_1 := w_b *
                  receiverBranch1Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab
                    s_2 e_4 e_10
                let J_3 := μ_a + multinomialPowerSum g.1 + s_2 + e_10 - 1
                (∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
                  sopmTermPair J_1
                    (w_c * receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                      s_4 e_6 e_15)
                    J_3 (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1) J_5 J_10 ξ_s) +
                (∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
                  sopmTermPair J_1
                    (w_c * receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                      s_5 e_7 e_16)
                    J_3 (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1) J_5 J_10 ξ_s)
              let part2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_a + s_3),
                let J_2 := w_b *
                  receiverBranch2Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab
                    s_3 e_5 e_11
                let J_4 := μ_b_tot + multinomialPowerSum g.1 + e_5 + e_11 - 1
                (∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
                  sopmTermPair J_2
                    (w_c * receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                      s_4 e_6 e_15)
                    J_4 (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1) J_5 J_10 ξ_s) +
                (∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
                  sopmTermPair J_2
                    (w_c * receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                      s_5 e_7 e_16)
                    J_4 (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1) J_5 J_10 ξ_s)
              part1 + sign * part2 := by
  simp only [sopmClosedFormSigned]

/-- Closed-form series expression for SOPM (repaired `+` sign on the second branch of
`f_{\lambda_{\min}}`). -/
def sopmClosedForm (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) : ℝ :=
  sopmClosedFormSigned 1 P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
    κ_c m_c avgSnr_ac ξ_s

/-- Evaluation lemma for `sopmClosedForm`. -/
@[simp, grind =]
theorem sopmClosedForm_apply (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) :
    sopmClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s =
      sopmClosedFormSigned 1 P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s := by
  simp only [sopmClosedForm]

/-- Un-repaired closed-form SOPM expression as printed in Eq. (44) (line 588 of `main.tex`),
which has `part1 - part2` inside `1 - [...]`. -/
def sopmClosedFormRaw (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) : ℝ :=
  sopmClosedFormSigned (-1) P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
    κ_c m_c avgSnr_ac ξ_s

/-- Evaluation lemma for `sopmClosedFormRaw`. -/
@[simp, grind =]
theorem sopmClosedFormRaw_apply (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac ξ_s : ℝ) :
    sopmClosedFormRaw P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s =
      sopmClosedFormSigned (-1) P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac ξ_s := by
  simp only [sopmClosedFormRaw]

/-- Closed-form PNSMC expression $\Pr(\mathcal{C}_{s,m} > 0) = 1 - P_{\mathrm{out}}(0)$. -/
def pnsmcClosedForm (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) : ℝ :=
  1 - sopmClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
    κ_c m_c avgSnr_ac 0

/-- Evaluation lemma for `pnsmcClosedForm`. -/
@[simp, grind =]
theorem pnsmcClosedForm_apply (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) :
    pnsmcClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac =
      1 - sopmClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac 0 := by
  simp only [pnsmcClosedForm]

/-- Single monomial term contribution to the closed-form ESMC series (using
$\mathrm{Ei}(-\mu) = -E_1(\mu)$). -/
def esmcSingleTerm (coeff : ℝ) (deg : ℕ) (rate : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (deg + 1),
    let D := deg - d
    let scale := coeff * (deg.factorial : ℝ) / ((D.factorial : ℝ) * rate ^ (deg + 1))
    (scale / Real.log 2) *
      ((-1 : ℝ) ^ (D - 1 : ℤ) * (-Real.expIntegralE1 rate) /
          ((1 / rate) ^ D * Real.exp (-rate)) +
        ∑ j ∈ Finset.Icc 1 D,
          ((j - 1).factorial : ℝ) / ((-1 / rate) ^ (D - j)))

/-- Evaluation lemma for `esmcSingleTerm`. -/
@[simp, grind =]
theorem esmcSingleTerm_apply (coeff : ℝ) (deg : ℕ) (rate : ℝ) :
    esmcSingleTerm coeff deg rate =
      ∑ d ∈ Finset.range (deg + 1),
        let D := deg - d
        let scale := coeff * (deg.factorial : ℝ) / ((D.factorial : ℝ) * rate ^ (deg + 1))
        (scale / Real.log 2) *
          ((-1 : ℝ) ^ (D - 1 : ℤ) * (-Real.expIntegralE1 rate) /
              ((1 / rate) ^ D * Real.exp (-rate)) +
            ∑ j ∈ Finset.Icc 1 D,
              ((j - 1).factorial : ℝ) / ((-1 / rate) ^ (D - j))) := by
  simp only [esmcSingleTerm]

/-- Parameterized closed-form series expression for ESMC with eavesdropper branch sign
`sign ∈ {1, -1}` (`sign = 1` gives the repaired formula; `sign = -1` reproduces the printed
Eq. (48)). -/
def esmcClosedFormSigned (sign : ℝ) (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) : ℝ :=
  let μ_b_tot := G_Q * μ_b
  let μ_c_tot := G_W * μ_c
  let m_b_tot := (G_Q : ℝ) * m_b
  let m_c_tot := (G_W : ℝ) * m_c
  let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
  let rB := kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab
  let rC := kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac
  let mainCap := ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
    ∑' g : multinomialPartitionSet μ_a μ_b_tot e_9,
      let w_b := (P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9 *
        multinomialTupleWeight μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab g.1
      let J_5 := rA + rB + multinomialRateSum rA rB g.1
      let b1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_b_tot + e_4),
        esmcSingleTerm
          (w_b *
            receiverBranch1Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab s_2 e_4 e_10)
          (μ_a + multinomialPowerSum g.1 + s_2 + e_10 - 1) J_5
      let b2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_a + s_3),
        esmcSingleTerm
          (w_b *
            receiverBranch2Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab s_3 e_5 e_11)
          (μ_b_tot + multinomialPowerSum g.1 + e_5 + e_11 - 1) J_5
      b1 + b2
  let eveCap := ∑ e_14 ∈ Finset.range (P * W),
    ∑' h : multinomialPartitionSet μ_a μ_c_tot e_14,
      let w_c := (P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14 *
        multinomialTupleWeight μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac h.1
      let J_10 := rA + rC + multinomialRateSum rA rC h.1
      let e1 := ∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
        esmcSingleTerm
          (w_c *
            receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac s_4 e_6 e_15)
          (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1) J_10
      let e2 := ∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
        esmcSingleTerm
          (w_c *
            receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac s_5 e_7 e_16)
          (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1) J_10
      e1 + sign * e2
  mainCap - eveCap

/-- Unfolding lemma for `esmcClosedFormSigned`. -/
theorem esmcClosedFormSigned_def (sign : ℝ) (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) :
    esmcClosedFormSigned sign P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac =
      let μ_b_tot := G_Q * μ_b
      let μ_c_tot := G_W * μ_c
      let m_b_tot := (G_Q : ℝ) * m_b
      let m_c_tot := (G_W : ℝ) * m_c
      let rA := kappaMuRate κ_a (μ_a : ℝ) avgSnr_sa
      let rB := kappaMuRate κ_b (μ_b_tot : ℝ) avgSnr_ab
      let rC := kappaMuRate κ_c (μ_c_tot : ℝ) avgSnr_ac
      let mainCap := ∑ e_8 ∈ Finset.range Q, ∑ e_9 ∈ Finset.range (P + P * e_8),
        ∑' g : multinomialPartitionSet μ_a μ_b_tot e_9,
          let w_b := (P : ℝ) * (Q : ℝ) * multicastBinomCoeff P Q e_8 e_9 *
            multinomialTupleWeight μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab g.1
          let J_5 := rA + rB + multinomialRateSum rA rB g.1
          let b1 := ∑' s_2 : ℕ, ∑' e_4 : ℕ, ∑ e_10 ∈ Finset.range (μ_b_tot + e_4),
            esmcSingleTerm
              (w_b *
                receiverBranch1Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab
                  s_2 e_4 e_10)
              (μ_a + multinomialPowerSum g.1 + s_2 + e_10 - 1) J_5
          let b2 := ∑' s_3 : ℕ, ∑' e_5 : ℕ, ∑ e_11 ∈ Finset.range (μ_a + s_3),
            esmcSingleTerm
              (w_b *
                receiverBranch2Coeff μ_a μ_b_tot κ_a m_a avgSnr_sa κ_b m_b_tot avgSnr_ab
                  s_3 e_5 e_11)
              (μ_b_tot + multinomialPowerSum g.1 + e_5 + e_11 - 1) J_5
          b1 + b2
      let eveCap := ∑ e_14 ∈ Finset.range (P * W),
        ∑' h : multinomialPartitionSet μ_a μ_c_tot e_14,
          let w_c := (P : ℝ) * (W : ℝ) * eavesdropperBinomCoeff P W e_14 *
            multinomialTupleWeight μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac h.1
          let J_10 := rA + rC + multinomialRateSum rA rC h.1
          let e1 := ∑' s_4 : ℕ, ∑' e_6 : ℕ, ∑ e_15 ∈ Finset.range (μ_c_tot + e_6),
            esmcSingleTerm
              (w_c *
                receiverBranch1Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                  s_4 e_6 e_15)
              (μ_a + multinomialPowerSum h.1 + s_4 + e_15 - 1) J_10
          let e2 := ∑' s_5 : ℕ, ∑' e_7 : ℕ, ∑ e_16 ∈ Finset.range (μ_a + s_5),
            esmcSingleTerm
              (w_c *
                receiverBranch2Coeff μ_a μ_c_tot κ_a m_a avgSnr_sa κ_c m_c_tot avgSnr_ac
                  s_5 e_7 e_16)
              (μ_c_tot + multinomialPowerSum h.1 + e_7 + e_16 - 1) J_10
          e1 + sign * e2
      mainCap - eveCap := by
  simp only [esmcClosedFormSigned]

/-- Closed-form series expression for ESMC (repaired `+` sign on the second branch of
$f_{\lambda_{\max}}$). -/
def esmcClosedForm (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) : ℝ :=
  esmcClosedFormSigned 1 P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
    κ_c m_c avgSnr_ac

/-- Evaluation lemma for `esmcClosedForm`. -/
@[simp, grind =]
theorem esmcClosedForm_apply (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) :
    esmcClosedForm P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac =
      esmcClosedFormSigned 1 P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac := by
  simp only [esmcClosedForm]

/-- Un-repaired closed-form ESMC expression as printed in Eq. (48) (line 703 of `main.tex`),
which has `e1 - e2` inside `-∑ [\cdots]`. -/
def esmcClosedFormRaw (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) : ℝ :=
  esmcClosedFormSigned (-1) P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
    κ_c m_c avgSnr_ac

/-- Evaluation lemma for `esmcClosedFormRaw`. -/
@[simp, grind =]
theorem esmcClosedFormRaw_apply (P Q W G_Q G_W μ_a μ_b μ_c : ℕ)
    (κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab κ_c m_c avgSnr_ac : ℝ) :
    esmcClosedFormRaw P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac =
      esmcClosedFormSigned (-1) P Q W G_Q G_W μ_a μ_b μ_c κ_a m_a avgSnr_sa κ_b m_b avgSnr_ab
        κ_c m_c avgSnr_ac := by
  simp only [esmcClosedFormRaw]

end Papers.arxiv_2106_08810
