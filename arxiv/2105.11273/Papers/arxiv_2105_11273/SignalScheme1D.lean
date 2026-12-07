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

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# One-Dimensional OB-MLC Signal Scheme, LLRs, Energy, and Gaussian Kernel

This module formalizes Section I and the signal model, log-likelihood ratio (LLR) detection,
symbol energy doubling, bandwidth efficiency gain, and Gaussian kernel expectation change of
variables of Section II-A in Bingli Jiao, Mingxi Yin, and Yuli Yang,
*"Application of Opportunistic Bit to Multilevel Codes"* (`arXiv:2105.11273v2`):

* Packet-level spectral/energy efficiency gain factor $\eta = (K_c + K_o)/K_c$ (Section I)
  and the two-dimensional complex AWGN channel relation $\mathbf{z} = \mathbf{x} + \mathbf{n}$
  (Equation `(1-1)`).
* High-level BPSK modulation $\zeta_{m_c} = A(1 - 2 v^c_{m_c})$ of conventional bits (CB)
  (Equation `(1-2)`), sequential cumulative indexing $m_c = \sum_{k \le m_o} v^o_k$, and the
  opportunistic-bit (OB) switched transmit signal $x^i_{m_o}$ (Equation `(1-3)`, Figure 1(a)-(c))
  over the one-dimensional AWGN channel $z^i = x^i + n^i$ (Equation `(1-4)`).
* Exact log-likelihood ratio (LLR) derivations for low-level OB detection $\mathrm{LLR}_o^i$
  (Equation `(1-5)`) and high-level CB demodulation $\mathrm{LLR}_c^i$ (Equation `(1-6)`).
* Average symbol energy $\bar{E}^i = A^2 / 2$, CB symbol energy doubling $E^c = 2\bar{E}^i$
  (Equation `(1-7)`), and bandwidth efficiency gain factor $\alpha = (1 + 1/2)/1 = 1.5$
  (Equation `(1-8)`).
* The Gaussian kernel $f(W, a) = e^{-(W - a)^2}$ (Equation `(1-11)`), reference Gaussian law
  $W \sim \mathcal{N}(0, 1/2)$, and affine Gaussian change-of-variables theorems.

## Main declarations

* `Papers.arxiv_2105_11273.obGainFactor`: Packet-level gain factor $\eta = (K_c + K_o)/K_c$.
* `Papers.arxiv_2105_11273.awgnChannel2D`: Complex AWGN channel
  $\mathbf{z} = \mathbf{x} + \mathbf{n}$ (Equation `(1-1)`).
* `Papers.arxiv_2105_11273.bpskSymbol`: High-level BPSK modulation $\zeta = A(1 - 2 v^c)$
  (Equation `(1-2)`).
* `Papers.arxiv_2105_11273.seqTxSignal1D`, `Papers.arxiv_2105_11273.txSignal1D`: Sequential
  and memoryless 1D OB-MLC transmit signal mappings (Equation `(1-3)`, Figure 1).
* `Papers.arxiv_2105_11273.llrOB1D`, `Papers.arxiv_2105_11273.llrOB1D_eq_closed`: Low-level
  OB log-likelihood ratio and its two-form equivalence (Equation `(1-5)`).
* `Papers.arxiv_2105_11273.llrCB1D`, `Papers.arxiv_2105_11273.llrCB1D_eq_linear`: High-level
  CB log-likelihood ratio and its exact linear form $2 A z^i / \sigma_i^2$ (Equation `(1-6)`).
* `Papers.arxiv_2105_11273.cbSymbolEnergy_eq_two_mul_avgSymbolEnergy1D`: Symbol energy doubling
  $E^c = 2\bar{E}^i$ (Equation `(1-7)`).
* `Papers.arxiv_2105_11273.bandwidthGainFactor1D`: Bandwidth efficiency gain $\alpha = 1.5$
  (Equation `(1-8)`).
* `Papers.arxiv_2105_11273.gaussianKernel`: Kernel $f(w, a) = e^{-(w - a)^2}$ (Equation `(1-11)`).
* `Papers.arxiv_2105_11273.integral_gaussianPDFReal_eq_expectHalfGaussian`: Universal affine
  Gaussian change-of-variables identity to $\mathcal{N}(0, 1/2)$.
-/

@[expose] public section

namespace Papers.arxiv_2105_11273

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Section I & Channel Model: Packet Gain Factor and Complex AWGN Channel (Equation 1-1) -/

/-- Packet-level spectral/energy efficiency gain factor $\eta = (K_c + K_o) / K_c$ from Section I,
where $K_c$ and $K_o$ denote the numbers of conventional and opportunistic bits in a data unit. -/
noncomputable def obGainFactor (Kc Ko : ℝ) : ℝ :=
  (Kc + Ko) / Kc

theorem obGainFactor_def (Kc Ko : ℝ) : obGainFactor Kc Ko = (Kc + Ko) / Kc := rfl

@[simp]
theorem obGainFactor_eq_one_add_div {Kc : ℝ} (hKc : Kc ≠ 0) (Ko : ℝ) :
    obGainFactor Kc Ko = 1 + Ko / Kc := by
  rw [obGainFactor, add_div, div_self hKc]

/-- When $K_o = K_c / 2$ (half as many opportunistic bits as conventional bits), the gain factor
$\eta = (K_c + K_o)/K_c$ evaluates to $3/2 = 1.5$. -/
theorem obGainFactor_half {Kc : ℝ} (hKc : Kc ≠ 0) :
    obGainFactor Kc (Kc / 2) = (3 : ℝ) / 2 := by
  rw [obGainFactor]
  field_simp
  ring

/-- Sensitivity of the packet-level gain factor $\eta = (K_c + K_o)/K_c$ around $K_o = K_c / 2$
(Section II-B, line 290): $\eta(K_c, K_o) - 3/2 = (K_o - K_c / 2) / K_c$. -/
theorem obGainFactor_sub_three_halves {Kc : ℝ} (hKc : Kc ≠ 0) (Ko : ℝ) :
    obGainFactor Kc Ko - (3 : ℝ) / 2 = (Ko - Kc / 2) / Kc := by
  rw [obGainFactor]
  field_simp
  ring

/-- Complex two-dimensional AWGN channel output $\mathbf{z} = \mathbf{x} + \mathbf{n}$
(Equation `(1-1)`), where $\mathbf{x} = x^i + j x^q$ is the complex channel input and
$\mathbf{n} = n^i + j n^q$ is the complex Gaussian noise. -/
def awgnChannel2D (x n : ℂ) : ℂ :=
  x + n

theorem awgnChannel2D_def (x n : ℂ) : awgnChannel2D x n = x + n := rfl

@[simp]
theorem awgnChannel2D_re (x n : ℂ) : (awgnChannel2D x n).re = x.re + n.re :=
  Complex.add_re x n

@[simp]
theorem awgnChannel2D_im (x n : ℂ) : (awgnChannel2D x n).im = x.im + n.im :=
  Complex.add_im x n

/-- Decomposition of the complex AWGN channel output $\mathbf{z} = z^i + j z^q$ into its in-phase
component $z^i = x^i + n^i$ and quadrature component $z^q = x^q + n^q$ (Equation `(1-1)`). -/
theorem awgnChannel2D_of_re_im (xi xq ni nq : ℝ) :
    awgnChannel2D (⟨xi, xq⟩ : ℂ) (⟨ni, nq⟩ : ℂ) = (⟨xi + ni, xq + nq⟩ : ℂ) :=
  Complex.ext rfl rfl

/-- One-dimensional (in-phase) AWGN channel output $z^i = x^i + n^i$ (Equation `(1-4)`). -/
def awgnChannel1D (x n : ℝ) : ℝ :=
  x + n

theorem awgnChannel1D_def (x n : ℝ) : awgnChannel1D x n = x + n := rfl

theorem awgnChannel2D_re_eq_awgnChannel1D (x n : ℂ) :
    (awgnChannel2D x n).re = awgnChannel1D x.re n.re := rfl

/-! ### Section II-A: 1D Signal Mapping and Constellation (Equations 1-2 and 1-3, Figure 1) -/

/-- High-level BPSK modulation $\zeta_{m_c} = A(1 - 2 v^c_{m_c})$ mapping a binary conventional
bit $v^c \in \{0, 1\}$ (`Fin 2`) to $+A$ (for $v^c = 0$) or $-A$ (for $v^c = 1$) in Euclidean
space (Equation `(1-2)`, Figure 1(a)). -/
def bpskSymbol (A : ℝ) (vc : Fin 2) : ℝ :=
  A * (1 - 2 * (vc.val : ℝ))

theorem bpskSymbol_def (A : ℝ) (vc : Fin 2) :
    bpskSymbol A vc = A * (1 - 2 * (vc.val : ℝ)) := rfl

@[simp]
theorem bpskSymbol_zero (A : ℝ) : bpskSymbol A 0 = A := by
  simp [bpskSymbol]

@[simp]
theorem bpskSymbol_one (A : ℝ) : bpskSymbol A 1 = -A := by
  simp [bpskSymbol]
  ring

@[simp]
theorem bpskSymbol_sq (A : ℝ) (vc : Fin 2) : (bpskSymbol A vc) ^ 2 = A ^ 2 := by
  fin_cases vc <;> simp

/-- Sequential cumulative CB index $m_c = \sum_{k \le m_o} v^o_k$ counting the number of unit
opportunistic bits transmitted up to time slot $m_o$ (Equation `(1-3)`). -/
def cumulativeCBIndex {Mo : ℕ} (vo : Fin Mo → Fin 2) (mo : Fin Mo) : ℕ :=
  ∑ k ∈ Finset.Iic mo, (vo k).val

theorem cumulativeCBIndex_def {Mo : ℕ} (vo : Fin Mo → Fin 2) (mo : Fin Mo) :
    cumulativeCBIndex vo mo = ∑ k ∈ Finset.Iic mo, (vo k).val := rfl

/-- Memoryless one-dimensional OB-MLC transmit signal mapping (Equation `(1-3)` and Figure 1):
when the opportunistic bit $v^o = 1$, the BPSK-modulated CB symbol $\zeta = A(1 - 2 v^c)$ is
transmitted (Figure 1(a)); when $v^o = 0$, the vacant symbol $0$ is transmitted (Figure 1(b)). -/
def txSignal1D (A : ℝ) (vo vc : Fin 2) : ℝ :=
  if vo = 1 then bpskSymbol A vc else 0

theorem txSignal1D_def (A : ℝ) (vo vc : Fin 2) :
    txSignal1D A vo vc = if vo = 1 then bpskSymbol A vc else 0 := rfl

@[simp]
theorem txSignal1D_zero (A : ℝ) (vc : Fin 2) : txSignal1D A 0 vc = 0 := rfl

@[simp]
theorem txSignal1D_one (A : ℝ) (vc : Fin 2) : txSignal1D A 1 vc = bpskSymbol A vc := rfl

theorem txSignal1D_one_zero (A : ℝ) : txSignal1D A 1 0 = A := by
  simp

theorem txSignal1D_one_one (A : ℝ) : txSignal1D A 1 1 = -A := by
  simp

/-- Sequential one-dimensional OB-MLC transmit signal vector $x^i_{m_o}$ (Equation `(1-3)`),
switching between the $m_c$-th CB BPSK symbol $\zeta_{m_c}$ (when $v^o_{m_o} = 1$) and the vacant
symbol $0$ (when $v^o_{m_o} = 0$), where $m_c = \sum_{k \le m_o} v^o_k$. -/
def seqTxSignal1D {Mo : ℕ} (A : ℝ) (vo : Fin Mo → Fin 2) (vc : ℕ → Fin 2) (mo : Fin Mo) : ℝ :=
  txSignal1D A (vo mo) (vc (cumulativeCBIndex vo mo))

theorem seqTxSignal1D_def {Mo : ℕ} (A : ℝ) (vo : Fin Mo → Fin 2) (vc : ℕ → Fin 2) (mo : Fin Mo) :
    seqTxSignal1D A vo vc mo =
      if vo mo = 1 then bpskSymbol A (vc (cumulativeCBIndex vo mo)) else 0 := rfl

/-- When the opportunistic bit at slot $m_o$ equals $1$, the sequential cumulative CB index
$m_c = \sum_{k \le m_o} v^o_k$ is at least $1$ (Equation `(1-3)`). -/
theorem cumulativeCBIndex_pos_of_eq_one {Mo : ℕ} (vo : Fin Mo → Fin 2) {mo : Fin Mo}
    (hmo : vo mo = 1) : 1 ≤ cumulativeCBIndex vo mo := by
  rw [cumulativeCBIndex]
  have hmem : mo ∈ Finset.Iic mo := Finset.mem_Iic.mpr le_rfl
  calc
    1 = (vo mo).val := by simp [hmo]
    _ ≤ ∑ k ∈ Finset.Iic mo, (vo k).val :=
      Finset.single_le_sum (f := fun k ↦ (vo k).val) (fun k _ ↦ Nat.zero_le _) hmem

/-- The sequential cumulative CB index $m_c = \sum_{k \le m_o} v^o_k$ is bounded above by the
total number of unit opportunistic bits $\sum_{k} v^o_k$ across the block (Equation `(1-3)`). -/
theorem cumulativeCBIndex_le_sum {Mo : ℕ} (vo : Fin Mo → Fin 2) (mo : Fin Mo) :
    cumulativeCBIndex vo mo ≤ ∑ k : Fin Mo, (vo k).val := by
  rw [cumulativeCBIndex]
  exact Finset.sum_le_univ_sum_of_nonneg (fun k ↦ Nat.zero_le _)

/-- Strict monotonicity of the sequential cumulative CB index $m_c = \sum_{k \le m_o} v^o_k$ across
active slots: if $i < j$ and $v^o_j = 1$, then $m_c(i) < m_c(j)$ (Equation `(1-3)`). -/
theorem cumulativeCBIndex_lt_of_lt_of_eq_one {Mo : ℕ} (vo : Fin Mo → Fin 2) {i j : Fin Mo}
    (hij : i < j) (hj : vo j = 1) : cumulativeCBIndex vo i < cumulativeCBIndex vo j := by
  rw [cumulativeCBIndex, cumulativeCBIndex]
  have hsub : Finset.Iic i ⊆ Finset.Iic j := Finset.Iic_subset_Iic.mpr hij.le
  have hjmem : j ∈ Finset.Iic j \ Finset.Iic i :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl, fun h ↦ not_le_of_gt hij (Finset.mem_Iic.mp h)⟩
  have hsplit := Finset.sum_sdiff hsub (f := fun k ↦ (vo k).val)
  have h1 : 1 ≤ ∑ k ∈ Finset.Iic j \ Finset.Iic i, (vo k).val :=
    calc
      1 = (vo j).val := by simp [hj]
      _ ≤ ∑ k ∈ Finset.Iic j \ Finset.Iic i, (vo k).val :=
        Finset.single_le_sum (f := fun k ↦ (vo k).val) (fun k _ ↦ Nat.zero_le _) hjmem
  omega

/-- Total block energy of the sequential 1D OB-MLC transmit signal (Equation `(1-3)`):
$\sum_{m_o} (x^i_{m_o})^2 = \left(\sum_{m_o} v^o_{m_o}\right) A^2$. -/
theorem sum_seqTxSignal1D_sq {Mo : ℕ} (A : ℝ) (vo : Fin Mo → Fin 2) (vc : ℕ → Fin 2) :
    ∑ mo : Fin Mo, (seqTxSignal1D A vo vc mo) ^ 2 =
      (∑ mo : Fin Mo, ((vo mo).val : ℝ)) * A ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun mo _ ↦ ?_
  rw [seqTxSignal1D_def]
  by_cases h : vo mo = 1
  · simp [h]
  · have hval : (vo mo).val = 0 := by
      have hne : (vo mo).val ≠ 1 := fun h1 ↦ h (Fin.ext h1)
      omega
    simp [h, hval]

/-- For an active slot $m_o$ ($v^o_{m_o} = 1$) in an OB block with $\sum_k v^o_k \le M_c$,
the cumulative CB index $m_c = \sum_{k \le m_o} v^o_k$ satisfies $1 \le m_c \le M_c$
(Section II-A, Equation `(1-3)`). -/
theorem seqTxSignal1D_cbIndex_mem {Mo Mc : ℕ} (vo : Fin Mo → Fin 2)
    (hsum : ∑ k : Fin Mo, (vo k).val ≤ Mc) {mo : Fin Mo} (hmo : vo mo = 1) :
    1 ≤ cumulativeCBIndex vo mo ∧ cumulativeCBIndex vo mo ≤ Mc :=
  ⟨cumulativeCBIndex_pos_of_eq_one vo hmo, (cumulativeCBIndex_le_sum vo mo).trans hsum⟩

/-- In a balanced OB block where $2 \sum_k v^o_k = M_o$ (so $M_c = M_o / 2$), any active slot
$m_o$ with $v^o_{m_o} = 1$ has cumulative CB index $1 \le m_c \le M_o / 2$
(Section II-A, Equation `(1-3)`). -/
theorem seqTxSignal1D_cbIndex_mem_of_balanced {Mo : ℕ} (vo : Fin Mo → Fin 2)
    (hbal : 2 * ∑ k : Fin Mo, (vo k).val = Mo) {mo : Fin Mo} (hmo : vo mo = 1) :
    1 ≤ cumulativeCBIndex vo mo ∧ cumulativeCBIndex vo mo ≤ Mo / 2 :=
  seqTxSignal1D_cbIndex_mem vo (by omega) hmo

/-- Sensitivity of sequential CB indexing to a single OB decoding error (Section II-B):
if two OB sequences $v^o$ and $\hat{v}^o$ agree at all slots $j \ne k_0$ and differ at $k_0$,
then their cumulative CB indices $m_c = \sum_{k \le m_o} v^o_k$ differ for every $m_o \ge k_0$. -/
theorem cumulativeCBIndex_ne_of_single_flip {Mo : ℕ} (vo vo' : Fin Mo → Fin 2) {k₀ : Fin Mo}
    (hbefore : ∀ j : Fin Mo, j < k₀ → vo j = vo' j) (hflip : vo k₀ ≠ vo' k₀)
    (hafter : ∀ j : Fin Mo, k₀ < j → vo j = vo' j) {mo : Fin Mo} (hle : k₀ ≤ mo) :
    cumulativeCBIndex vo mo ≠ cumulativeCBIndex vo' mo := by
  rw [cumulativeCBIndex, cumulativeCBIndex]
  have hk₀ : k₀ ∈ Finset.Iic mo := Finset.mem_Iic.mpr hle
  have htail :
      ∑ k ∈ (Finset.Iic mo).erase k₀, (vo k).val =
        ∑ k ∈ (Finset.Iic mo).erase k₀, (vo' k).val := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ k₀ := (Finset.mem_erase.mp hj).1
    rcases lt_trichotomy j k₀ with hlt | heq | hgt
    · rw [hbefore j hlt]
    · exact False.elim (hjne heq)
    · rw [hafter j hgt]
  intro heq
  have hsplit := Finset.add_sum_erase (Finset.Iic mo) (fun k ↦ (vo k).val) hk₀
  have hsplit' := Finset.add_sum_erase (Finset.Iic mo) (fun k ↦ (vo' k).val) hk₀
  have hval : (vo k₀).val = (vo' k₀).val := by omega
  exact hflip (Fin.ext hval)

/-! ### Section II-A: Conditional Densities and Log-Likelihood Ratios (Equations 1-5 and 1-6) -/

/-- Variance parameter $\sigma^2$ packaged as a nonnegative real `ℝ≥0` for
`ProbabilityTheory.gaussianPDFReal` and `ProbabilityTheory.gaussianReal`. -/
def noiseVarNNReal (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

@[simp]
theorem coe_noiseVarNNReal (σ : ℝ) : (noiseVarNNReal σ : ℝ) = σ ^ 2 := rfl

theorem noiseVarNNReal_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : noiseVarNNReal σ ≠ 0 := by
  intro h
  have h1 : (noiseVarNNReal σ : ℝ) = 0 := by rw [h, NNReal.coe_zero]
  exact pow_ne_zero 2 hσ h1

/-- Conditional channel output density $p(z^i \mid v^o, v^c)$ of $z^i = x^i + n^i$ with
$n^i \sim \mathcal{N}(0, \sigma_i^2)$ (Equation `(1-4)`). -/
noncomputable def condPDF1D (A σ : ℝ) (vo vc : Fin 2) (z : ℝ) : ℝ :=
  gaussianPDFReal (txSignal1D A vo vc) (noiseVarNNReal σ) z

theorem condPDF1D_def (A σ : ℝ) (vo vc : Fin 2) (z : ℝ) :
    condPDF1D A σ vo vc z = gaussianPDFReal (txSignal1D A vo vc) (noiseVarNNReal σ) z := rfl

/-- Conditional channel output density $p(z^i \mid v^o)$ given the low-level opportunistic bit
$v^o \in \{0, 1\}$, averaging over uniform conventional bits $v^c \in \{0, 1\}$ (Figure 1(c),
Equations `(1-5)` and `(1-10)`). -/
noncomputable def obCondPDF1D (A σ : ℝ) (vo : Fin 2) (z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ vc : Fin 2, condPDF1D A σ vo vc z

theorem obCondPDF1D_def (A σ : ℝ) (vo : Fin 2) (z : ℝ) :
    obCondPDF1D A σ vo z = (1 / 2 : ℝ) * ∑ vc : Fin 2, condPDF1D A σ vo vc z := rfl

@[simp]
theorem obCondPDF1D_zero (A σ z : ℝ) :
    obCondPDF1D A σ 0 z = gaussianPDFReal 0 (noiseVarNNReal σ) z := by
  simp only [obCondPDF1D, Fin.sum_univ_two, Fin.isValue, condPDF1D, txSignal1D_zero]
  ring

@[simp]
theorem obCondPDF1D_one (A σ z : ℝ) :
    obCondPDF1D A σ 1 z =
      (gaussianPDFReal A (noiseVarNNReal σ) z + gaussianPDFReal (-A) (noiseVarNNReal σ) z) / 2 := by
  simp only [obCondPDF1D, Fin.sum_univ_two, Fin.isValue, condPDF1D, txSignal1D_one,
    bpskSymbol_zero, bpskSymbol_one]
  ring

theorem obCondPDF1D_pos (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (vo : Fin 2) (z : ℝ) :
    0 < obCondPDF1D A σ vo z := by
  have hv := noiseVarNNReal_ne_zero hσ
  fin_cases vo
  · change 0 < obCondPDF1D A σ 0 z
    rw [obCondPDF1D_zero]
    exact gaussianPDFReal_pos 0 (noiseVarNNReal σ) z hv
  · change 0 < obCondPDF1D A σ 1 z
    rw [obCondPDF1D_one]
    have h1 := gaussianPDFReal_pos A (noiseVarNNReal σ) z hv
    have h2 := gaussianPDFReal_pos (-A) (noiseVarNNReal σ) z hv
    linarith

/-- Unnormalized conditional likelihood sum
$\sum_{v^c \in \{0, 1\}} \exp(-(z^i - x^i)^2/(2\sigma_i^2))$ appearing in the numerator ($v^o = 0$)
and denominator ($v^o = 1$) of Equation `(1-5)`. -/
noncomputable def obLikelihoodSum1D (A σ : ℝ) (vo : Fin 2) (z : ℝ) : ℝ :=
  ∑ vc : Fin 2, exp (-(z - txSignal1D A vo vc) ^ 2 / (2 * σ ^ 2))

theorem obLikelihoodSum1D_zero (A σ z : ℝ) :
    obLikelihoodSum1D A σ 0 z = 2 * exp (-(z - 0) ^ 2 / (2 * σ ^ 2)) := by
  simp only [obLikelihoodSum1D, Fin.sum_univ_two, Fin.isValue, txSignal1D_zero]
  ring

theorem obLikelihoodSum1D_one (A σ z : ℝ) :
    obLikelihoodSum1D A σ 1 z =
      exp (-(z - A) ^ 2 / (2 * σ ^ 2)) + exp (-(z + A) ^ 2 / (2 * σ ^ 2)) := by
  simp only [obLikelihoodSum1D, Fin.sum_univ_two, Fin.isValue, txSignal1D_one, bpskSymbol_zero,
    bpskSymbol_one, sub_neg_eq_add]

/-- Low-level opportunistic-bit log-likelihood ratio $\mathrm{LLR}_o^i$ defined from the ratio of
unnormalized conditional likelihood sums over $v^o = 0$ and $v^o = 1$ (first line of
Equation `(1-5)`). -/
noncomputable def llrOB1D (A σ z : ℝ) : ℝ :=
  log (obLikelihoodSum1D A σ 0 z / obLikelihoodSum1D A σ 1 z)

theorem llrOB1D_def (A σ z : ℝ) :
    llrOB1D A σ z = log (obLikelihoodSum1D A σ 0 z / obLikelihoodSum1D A σ 1 z) := rfl

/-- Closed-form expression for the low-level OB log-likelihood ratio $\mathrm{LLR}_o^i$ (second
line of Equation `(1-5)`):
$$\mathrm{LLR}_o^i = \ln \frac{2 \exp(-(z^i - 0)^2 / (2\sigma_i^2))}
  {\exp(-(z^i - A)^2 / (2\sigma_i^2)) + \exp(-(z^i + A)^2 / (2\sigma_i^2))}.$$ -/
theorem llrOB1D_eq_closed (A σ z : ℝ) :
    llrOB1D A σ z =
      log ((2 * exp (-(z - 0) ^ 2 / (2 * σ ^ 2))) /
        (exp (-(z - A) ^ 2 / (2 * σ ^ 2)) + exp (-(z + A) ^ 2 / (2 * σ ^ 2)))) := by
  rw [llrOB1D, obLikelihoodSum1D_zero, obLikelihoodSum1D_one]

/-- The low-level OB log-likelihood ratio $\mathrm{LLR}_o^i$ in Equation `(1-5)` coincides with the
exact log-ratio of the normalized conditional probability densities $\ln(p(z^i \mid v^o = 0) /
p(z^i \mid v^o = 1))$. -/
theorem llrOB1D_eq_log_obCondPDF1D_ratio (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (z : ℝ) :
    llrOB1D A σ z = log (obCondPDF1D A σ 0 z / obCondPDF1D A σ 1 z) := by
  rw [llrOB1D_eq_closed, obCondPDF1D_zero, obCondPDF1D_one]
  simp only [gaussianPDFReal, coe_noiseVarNNReal, sub_neg_eq_add]
  have hc : (√(2 * π * σ ^ 2))⁻¹ ≠ 0 := by
    have : 0 < 2 * π * σ ^ 2 := by positivity
    positivity
  congr 1
  rw [div_div_eq_mul_div]
  calc
    2 * exp (-(z - 0) ^ 2 / (2 * σ ^ 2)) /
        (exp (-(z - A) ^ 2 / (2 * σ ^ 2)) + exp (-(z + A) ^ 2 / (2 * σ ^ 2))) =
      ((√(2 * π * σ ^ 2))⁻¹ * (2 * exp (-(z - 0) ^ 2 / (2 * σ ^ 2)))) /
        ((√(2 * π * σ ^ 2))⁻¹ *
          (exp (-(z - A) ^ 2 / (2 * σ ^ 2)) + exp (-(z + A) ^ 2 / (2 * σ ^ 2)))) := by
      rw [mul_div_mul_left _ _ hc]
    _ = (√(2 * π * σ ^ 2))⁻¹ * exp (-(z - 0) ^ 2 / (2 * σ ^ 2)) * 2 /
        ((√(2 * π * σ ^ 2))⁻¹ * exp (-(z - A) ^ 2 / (2 * σ ^ 2)) +
          (√(2 * π * σ ^ 2))⁻¹ * exp (-(z + A) ^ 2 / (2 * σ ^ 2))) := by
      ring

/-- High-level conventional-bit log-likelihood ratio $\mathrm{LLR}_c^i$ for BPSK demodulation when
$v^o = 1$ (Equation `(1-6)`):
$$\mathrm{LLR}_c^i = \ln \frac{\exp(-(z^i - A)^2 / (2\sigma_i^2))}
  {\exp(-(z^i + A)^2 / (2\sigma_i^2))}.$$ -/
noncomputable def llrCB1D (A σ z : ℝ) : ℝ :=
  log (exp (-(z - A) ^ 2 / (2 * σ ^ 2)) / exp (-(z + A) ^ 2 / (2 * σ ^ 2)))

theorem llrCB1D_def (A σ z : ℝ) :
    llrCB1D A σ z =
      log (exp (-(z - A) ^ 2 / (2 * σ ^ 2)) / exp (-(z + A) ^ 2 / (2 * σ ^ 2))) := rfl

/-- The high-level CB log-likelihood ratio $\mathrm{LLR}_c^i$ coincides with the log-ratio of
conditional Gaussian densities
$\ln(p(z^i \mid v^o = 1, v^c = 0) / p(z^i \mid v^o = 1, v^c = 1))$. -/
theorem llrCB1D_eq_log_condPDF1D_ratio (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (z : ℝ) :
    llrCB1D A σ z = log (condPDF1D A σ 1 0 z / condPDF1D A σ 1 1 z) := by
  rw [llrCB1D, condPDF1D, condPDF1D, txSignal1D_one_zero, txSignal1D_one_one]
  simp only [gaussianPDFReal, coe_noiseVarNNReal, sub_neg_eq_add]
  have hc : (√(2 * π * σ ^ 2))⁻¹ ≠ 0 := by
    have : 0 < 2 * π * σ ^ 2 := by positivity
    positivity
  rw [mul_div_mul_left _ _ hc]

/-- Closed-form simplification of the high-level CB log-likelihood ratio (Equation `(1-6)`):
$\mathrm{LLR}_c^i = \frac{2 A z^i}{\sigma_i^2}$. -/
theorem llrCB1D_eq_linear (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (z : ℝ) :
    llrCB1D A σ z = 2 * A * z / σ ^ 2 := by
  rw [llrCB1D, ← exp_sub, log_exp]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp
  ring

/-! ### Section II-A: Symbol Energy and Bandwidth Efficiency Gain (Equations 1-7 and 1-8) -/

/-- Average symbol energy $\bar{E}^i = \frac{1}{4}(-A)^2 + \frac{1}{2}\cdot 0^2 + \frac{1}{4} A^2$
of the 1D OB-MLC signal under equiprobable bit transmission $(v^o, v^c) \in \{0, 1\}^2$
(Section II-A, Equation `(1-7)` and line 157). -/
noncomputable def avgSymbolEnergy1D (A : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ vo : Fin 2, ∑ vc : Fin 2, (txSignal1D A vo vc) ^ 2

theorem avgSymbolEnergy1D_def (A : ℝ) :
    avgSymbolEnergy1D A =
      (1 / 4 : ℝ) * ∑ vo : Fin 2, ∑ vc : Fin 2, (txSignal1D A vo vc) ^ 2 := rfl

/-- Explicit expansion $\bar{E}^i = A^2 / 2$ from Section II-A (line 157). -/
@[simp]
theorem avgSymbolEnergy1D_eq (A : ℝ) : avgSymbolEnergy1D A = A ^ 2 / 2 := by
  simp only [avgSymbolEnergy1D, Fin.sum_univ_two, Fin.isValue, txSignal1D_zero,
    txSignal1D_one_zero, txSignal1D_one_one]
  ring

/-- Average symbol energy over a balanced OB block where $\sum_{m_o} v^o_{m_o} = M_o / 2$ equals
$\bar{E}^i = A^2 / 2$ (Equations `(1-3)` and `(1-7)`). -/
theorem avg_sum_seqTxSignal1D_sq_eq {Mo : ℕ} (hMo : Mo ≠ 0) (A : ℝ) (vo : Fin Mo → Fin 2)
    (vc : ℕ → Fin 2) (hbal : 2 * ∑ mo : Fin Mo, (vo mo).val = Mo) :
    (∑ mo : Fin Mo, (seqTxSignal1D A vo vc mo) ^ 2) / (Mo : ℝ) = avgSymbolEnergy1D A := by
  rw [sum_seqTxSignal1D_sq, avgSymbolEnergy1D_eq]
  have hbalR : (∑ mo : Fin Mo, ((vo mo).val : ℝ)) = (Mo : ℝ) / 2 := by
    have hcast : (2 : ℝ) * ∑ mo : Fin Mo, ((vo mo).val : ℝ) = (Mo : ℝ) := by
      exact_mod_cast hbal
    linarith
  have hMoR : (Mo : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMo
  rw [hbalR]
  field_simp

theorem avgSymbolEnergy1D_decomp (A : ℝ) :
    avgSymbolEnergy1D A =
      (1 / 4 : ℝ) * (-A) ^ 2 + (1 / 2 : ℝ) * 0 ^ 2 + (1 / 4 : ℝ) * A ^ 2 := by
  rw [avgSymbolEnergy1D_eq]
  ring

/-- Energy $E^c = A^2$ of a single BPSK-modulated conventional-bit symbol
$\zeta_{m_c} \in \{\pm A\}$ (Equation `(1-7)`). -/
def cbSymbolEnergy (A : ℝ) : ℝ :=
  A ^ 2

theorem cbSymbolEnergy_def (A : ℝ) : cbSymbolEnergy A = A ^ 2 := rfl

theorem bpskSymbol_sq_eq_cbSymbolEnergy (A : ℝ) (vc : Fin 2) :
    (bpskSymbol A vc) ^ 2 = cbSymbolEnergy A :=
  bpskSymbol_sq A vc

/-- Symbol energy doubling in 1D OB-MLC (Equation `(1-7)`): $E^c = 2\bar{E}^i$, because half of
the transmitted symbols are vacant symbols with zero energy. -/
theorem cbSymbolEnergy_eq_two_mul_avgSymbolEnergy1D (A : ℝ) :
    cbSymbolEnergy A = 2 * avgSymbolEnergy1D A := by
  rw [cbSymbolEnergy, avgSymbolEnergy1D_eq]
  ring

/-- Average in-phase signal-to-noise ratio $\gamma^i = \bar{E}^i / \sigma_i^2$ (Section II-A,
line 157). -/
noncomputable def snr1D (A σ : ℝ) : ℝ :=
  avgSymbolEnergy1D A / σ ^ 2

theorem snr1D_def (A σ : ℝ) : snr1D A σ = avgSymbolEnergy1D A / σ ^ 2 := rfl

theorem snr1D_eq (A σ : ℝ) : snr1D A σ = A ^ 2 / (2 * σ ^ 2) := by
  rw [snr1D, avgSymbolEnergy1D_eq, div_div]

theorem sqrt_snr1D {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    √(snr1D A σ) = A / (√2 * σ) := by
  rw [snr1D_eq, Real.sqrt_div (sq_nonneg A), Real.sqrt_sq hA,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]

/-- Square root of the in-phase average SNR $\sqrt{\gamma^i} = |A| / (\sqrt{2}\sigma_i)$ for an
arbitrary BPSK amplitude $A \in \mathbb{R}$ and noise standard deviation $\sigma_i > 0$
(Section II-A, line 157). -/
theorem sqrt_snr1D_abs (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    √(snr1D A σ) = |A| / (√2 * σ) := by
  rw [snr1D_eq, Real.sqrt_div (sq_nonneg A), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]

theorem cbSymbolEnergy_div_noise_eq_two_mul_snr1D (A σ : ℝ) :
    cbSymbolEnergy A / σ ^ 2 = 2 * snr1D A σ := by
  rw [cbSymbolEnergy_eq_two_mul_avgSymbolEnergy1D, snr1D, mul_div_assoc]

/-- Bandwidth efficiency gain factor $\alpha = (1 + 1/2)/1 = 1.5$ bits per symbol of 1D OB-MLC
over conventional BPSK (Equation `(1-8)`). -/
noncomputable def bandwidthGainFactor1D : ℝ :=
  (1 + (1 : ℝ) / 2) / 1

@[simp]
theorem bandwidthGainFactor1D_eq : bandwidthGainFactor1D = (3 : ℝ) / 2 := by
  unfold bandwidthGainFactor1D
  ring

/-- Bit-count bandwidth efficiency gain factor $(K_o + K_c) / K_o$ of 1D OB-MLC (Equation `(1-8)`
and Section II-B, line 290), where $K_o$ is the number of opportunistic bits and $K_c$ is the
number of conventional bits. -/
noncomputable def bandwidthGainFactor1D_counts (Ko Kc : ℝ) : ℝ :=
  (Ko + Kc) / Ko

theorem bandwidthGainFactor1D_counts_def (Ko Kc : ℝ) :
    bandwidthGainFactor1D_counts Ko Kc = (Ko + Kc) / Ko := rfl

/-- When $K_c = K_o / 2$, the bit-count bandwidth efficiency gain factor $(K_o + K_c)/K_o$ equals
$3/2 = 1.5$ (Equation `(1-8)`). -/
theorem bandwidthGainFactor1D_counts_half {Ko : ℝ} (hKo : Ko ≠ 0) :
    bandwidthGainFactor1D_counts Ko (Ko / 2) = (3 : ℝ) / 2 := by
  rw [bandwidthGainFactor1D_counts]
  field_simp
  ring

/-- Deviation of the bit-count bandwidth efficiency gain factor $(K_o + K_c)/K_o$ from $3/2$:
$(K_o + K_c)/K_o - 3/2 = (K_c - K_o / 2) / K_o$ (Section II-B, line 290). -/
theorem bandwidthGainFactor1D_counts_sub_three_halves {Ko : ℝ} (hKo : Ko ≠ 0) (Kc : ℝ) :
    bandwidthGainFactor1D_counts Ko Kc - (3 : ℝ) / 2 = (Kc - Ko / 2) / Ko := by
  rw [bandwidthGainFactor1D_counts]
  field_simp
  ring

/-- Sensitivity bound on the bit-count bandwidth efficiency gain factor around $K_c = K_o / 2$
(Section II-B, line 290): if $K_o > 0$ and $|K_c - K_o / 2| \le \varepsilon K_o$, then
$|(K_o + K_c)/K_o - 3/2| \le \varepsilon$. -/
theorem abs_bandwidthGainFactor1D_counts_sub_three_halves {Ko : ℝ} (hKo : 0 < Ko) {Kc ε : ℝ}
    (hε : |Kc - Ko / 2| ≤ ε * Ko) :
    |bandwidthGainFactor1D_counts Ko Kc - (3 : ℝ) / 2| ≤ ε := by
  rw [bandwidthGainFactor1D_counts_sub_three_halves hKo.ne', abs_div, abs_of_pos hKo]
  exact (div_le_iff₀ hKo).mpr hε

/-- Energy conservation per active CB symbol in a sequential 1D OB-MLC block (Section II-A,
lines 127--128): whenever the block contains at least one active opportunistic bit
($\sum_{m_o} v^o_{m_o} \ne 0$), dividing the total transmitted block energy by the number of
active CB symbols yields $E^c = A^2$. -/
theorem sum_seqTxSignal1D_sq_div_active_eq_cbSymbolEnergy (A : ℝ) {Mo : ℕ}
    (vo : Fin Mo → Fin 2) (vc : ℕ → Fin 2)
    (hact : (∑ mo : Fin Mo, (vo mo).val) ≠ 0) :
    (∑ mo : Fin Mo, (seqTxSignal1D A vo vc mo) ^ 2) /
        (∑ mo : Fin Mo, (vo mo).val : ℝ) =
      cbSymbolEnergy A := by
  rw [sum_seqTxSignal1D_sq, cbSymbolEnergy]
  have hactR : (∑ mo : Fin Mo, ((vo mo).val : ℝ)) ≠ 0 := by
    exact_mod_cast hact
  exact mul_div_cancel_left₀ (A ^ 2) hactR

/-- In a non-empty balanced OB block ($2 \sum_{m_o} v^o_{m_o} = M_o$ with $M_o \ne 0$), the half
number of CB symbols ($M_o / 2$) uses the total block energy, so the energy per active CB symbol
equals $E^c = A^2 = 2 \bar{E}^i$ (Section II-A, lines 127--128). -/
theorem balanced_block_cb_energy_per_active (A : ℝ) {Mo : ℕ} (hMo : Mo ≠ 0)
    (vo : Fin Mo → Fin 2) (vc : ℕ → Fin 2)
    (hbal : 2 * ∑ mo : Fin Mo, (vo mo).val = Mo) :
    (∑ mo : Fin Mo, (seqTxSignal1D A vo vc mo) ^ 2) /
        (∑ mo : Fin Mo, (vo mo).val : ℝ) =
      cbSymbolEnergy A :=
  sum_seqTxSignal1D_sq_div_active_eq_cbSymbolEnergy A vo vc (by omega)

/-- Bandwidth efficiency rate of a balanced 1D OB-MLC block (Section II-A, line 87): when
$2 \sum_{m_o} v^o_{m_o} = M_o$ and $M_o \ne 0$, the total number of transmitted bits
($M_o$ opportunistic bits plus $\sum_{m_o} v^o_{m_o}$ conventional bits) divided by the block
duration $M_o$ equals $3 / 2 = 1.5$ bits per symbol duration. -/
theorem balanced_block_total_bits_div_symbols {Mo : ℕ} (hMo : Mo ≠ 0)
    (vo : Fin Mo → Fin 2) (hbal : 2 * ∑ mo : Fin Mo, (vo mo).val = Mo) :
    ((Mo + ∑ mo : Fin Mo, (vo mo).val : ℕ) : ℝ) / (Mo : ℝ) = (3 : ℝ) / 2 := by
  have hbalR : (∑ mo : Fin Mo, ((vo mo).val : ℝ)) = (Mo : ℝ) / 2 := by
    have hcast : (2 : ℝ) * ∑ mo : Fin Mo, ((vo mo).val : ℝ) = (Mo : ℝ) := by
      exact_mod_cast hbal
    linarith
  have hMoR : (Mo : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMo
  push_cast
  rw [hbalR]
  field_simp
  ring

/-- Non-vacuity witness for a balanced OB block on `Fin 2`: the sequence $v^o = (1, 0)$ satisfies
$2 \sum_{m_o} v^o_{m_o} = 2$ with $M_o = 2 \ne 0$, achieving $3 / 2$ bits per symbol duration and
energy $E^c = A^2$ per active CB symbol. -/
theorem exists_balanced_block_witness :
    ∃ vo : Fin 2 → Fin 2,
      2 * ∑ mo : Fin 2, (vo mo).val = 2 ∧
        ((2 + ∑ mo : Fin 2, (vo mo).val : ℕ) : ℝ) / (2 : ℝ) = (3 : ℝ) / 2 ∧
        ∀ (A : ℝ) (vc : ℕ → Fin 2),
          (∑ mo : Fin 2, (seqTxSignal1D A vo vc mo) ^ 2) /
              (∑ mo : Fin 2, (vo mo).val : ℝ) =
            cbSymbolEnergy A := by
  refine ⟨![1, 0], ?_, ?_, ?_⟩
  · decide
  · exact balanced_block_total_bits_div_symbols (by decide) ![1, 0] (by decide)
  · intro A vc
    exact balanced_block_cb_energy_per_active A (by decide) ![1, 0] vc (by decide)

/-! ### Gaussian Kernel and Reference Gaussian Distribution (Equation 1-11) -/

/-- The Gaussian kernel function $f(W, a) = e^{-(W - a)^2}$ (Equation `(1-11)`). -/
noncomputable def gaussianKernel (w a : ℝ) : ℝ :=
  exp (-(w - a) ^ 2)

theorem gaussianKernel_def (w a : ℝ) : gaussianKernel w a = exp (-(w - a) ^ 2) := rfl

theorem gaussianKernel_pos (w a : ℝ) : 0 < gaussianKernel w a :=
  exp_pos _

theorem gaussianKernel_nonneg (w a : ℝ) : 0 ≤ gaussianKernel w a :=
  (exp_pos _).le

theorem gaussianKernel_le_one (w a : ℝ) : gaussianKernel w a ≤ 1 := by
  rw [gaussianKernel, exp_le_one_iff, neg_nonpos]
  exact sq_nonneg (w - a)

@[simp]
theorem gaussianKernel_zero_right (w : ℝ) : gaussianKernel w 0 = exp (-w ^ 2) := by
  simp [gaussianKernel]

theorem gaussianKernel_neg_both (w a : ℝ) :
    gaussianKernel (-w) (-a) = gaussianKernel w a := by
  simp only [gaussianKernel]
  congr 1
  ring

/-- The standard 1D reference Gaussian distribution $\mathcal{N}(0, 1/2)$ of the random variable
$W \sim \mathcal{N}(0, 1/2)$ in Equation `(1-10)` (line 161). -/
noncomputable def stdHalfGaussian : Measure ℝ :=
  gaussianReal 0 (1 / 2 : ℝ≥0)

theorem stdHalfGaussian_def : stdHalfGaussian = gaussianReal 0 (1 / 2 : ℝ≥0) := rfl

instance instIsProbabilityMeasureStdHalfGaussian : IsProbabilityMeasure stdHalfGaussian := by
  unfold stdHalfGaussian
  infer_instance

/-- Expectation operator $\mathbb{E}_W[g(W)]$ with respect to $W \sim \mathcal{N}(0, 1/2)$
(Equation `(1-10)`). -/
noncomputable def expectHalfGaussian (g : ℝ → ℝ) : ℝ :=
  ∫ w, g w ∂stdHalfGaussian

theorem expectHalfGaussian_def (g : ℝ → ℝ) :
    expectHalfGaussian g = ∫ w, g w ∂stdHalfGaussian := rfl

theorem half_nnreal_ne_zero : (1 / 2 : ℝ≥0) ≠ 0 := by
  norm_num

/-- Explicit Lebesgue integral formula for $\mathbb{E}_W[g(W)]$:
$\mathbb{E}_W[g(W)] = \int_{\mathbb{R}} \mathrm{gaussianPDFReal}(0, 1/2)(w) g(w)\,dw$. -/
theorem expectHalfGaussian_eq_integral_pdf (g : ℝ → ℝ) :
    expectHalfGaussian g = ∫ w, gaussianPDFReal 0 (1 / 2 : ℝ≥0) w * g w := by
  rw [expectHalfGaussian, stdHalfGaussian,
    integral_gaussianReal_eq_integral_smul half_nnreal_ne_zero]
  simp only [smul_eq_mul]

/-- The PDF of $W \sim \mathcal{N}(0, 1/2)$ is $\frac{1}{\sqrt{\pi}} e^{-w^2}$. -/
theorem gaussianPDFReal_zero_half (w : ℝ) :
    gaussianPDFReal 0 (1 / 2 : ℝ≥0) w = (√π)⁻¹ * exp (-w ^ 2) := by
  rw [gaussianPDFReal]
  have h1 : (2 : ℝ) * π * ((1 / 2 : ℝ≥0) : ℝ) = π := by
    push_cast
    ring
  have h2 : (2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = 1 := by
    push_cast
    ring
  rw [h1, h2, sub_zero, div_one]

/-- Symmetry of $\mathbb{E}_W[\cdot]$ under negation $W \mapsto -W$ for
$W \sim \mathcal{N}(0, 1/2)$. -/
theorem expectHalfGaussian_neg (g : ℝ → ℝ) :
    expectHalfGaussian (fun w ↦ g (-w)) = expectHalfGaussian g := by
  rw [expectHalfGaussian_eq_integral_pdf, expectHalfGaussian_eq_integral_pdf]
  have hpdf : ∀ w : ℝ,
      gaussianPDFReal 0 (2⁻¹ : ℝ≥0) (-w) = gaussianPDFReal 0 (2⁻¹ : ℝ≥0) w := by
    intro w
    rw [← one_div, gaussianPDFReal_zero_half, gaussianPDFReal_zero_half, neg_sq]
  have hcomp :=
    Measure.integral_comp_mul_left (fun w ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) w * g w) (-1)
  simpa [hpdf] using hcomp

/-- Pointwise change-of-variables scaling identity relating `gaussianPDFReal μ (noiseVarNNReal σ)`
at $\mu + \sqrt{2}\sigma w$ to `gaussianPDFReal 0 (1/2) w`. -/
theorem mul_gaussianPDFReal_shift_scale (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (w : ℝ) :
    (√2 * σ) * gaussianPDFReal μ (noiseVarNNReal σ) (μ + √2 * σ * w) =
      gaussianPDFReal 0 (1 / 2 : ℝ≥0) w := by
  rw [gaussianPDFReal, gaussianPDFReal_zero_half, coe_noiseVarNNReal]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hsqrt : √(2 * π * σ ^ 2) = √2 * √π * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
  have hexp : -((μ + √2 * σ * w - μ) ^ 2) / (2 * σ ^ 2) = -w ^ 2 := by
    have : (μ + √2 * σ * w - μ) ^ 2 = 2 * σ ^ 2 * w ^ 2 := by
      calc
        (μ + √2 * σ * w - μ) ^ 2 = (√2 * σ * w) ^ 2 := by ring
        _ = (√2) ^ 2 * σ ^ 2 * w ^ 2 := by ring
        _ = 2 * σ ^ 2 * w ^ 2 := by rw [Real.sq_sqrt zero_le_two]
    rw [this]
    field_simp
  rw [hsqrt, hexp]
  have h2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-- Universal Gaussian affine change-of-variables theorem on $\mathbb{R}$: for any mean
$\mu \in \mathbb{R}$, standard deviation $\sigma > 0$, and function $h : \mathbb{R} \to \mathbb{R}$,
integrating $h(z)$ against $\mathcal{N}(\mu, \sigma^2)$ equals
$\mathbb{E}_W[h(\mu + \sqrt{2}\sigma W)]$ where $W \sim \mathcal{N}(0, 1/2)$. -/
theorem integral_gaussianPDFReal_eq_expectHalfGaussian (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (h : ℝ → ℝ) :
    (∫ z, gaussianPDFReal μ (noiseVarNNReal σ) z * h z) =
      expectHalfGaussian (fun w ↦ h (μ + √2 * σ * w)) := by
  rw [expectHalfGaussian_eq_integral_pdf]
  have hpos : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  have hcomp :=
    Measure.integral_comp_mul_left
      (fun u ↦ gaussianPDFReal μ (noiseVarNNReal σ) (μ + u) * h (μ + u)) (√2 * σ)
  rw [smul_eq_mul, abs_inv, abs_of_pos hpos,
    integral_add_left_eq_self
      (fun z ↦ gaussianPDFReal μ (noiseVarNNReal σ) z * h z) μ] at hcomp
  have hmul :
      (∫ z, gaussianPDFReal μ (noiseVarNNReal σ) z * h z) =
        (√2 * σ) *
          ∫ w, gaussianPDFReal μ (noiseVarNNReal σ) (μ + √2 * σ * w) * h (μ + √2 * σ * w) := by
    rw [hcomp, mul_inv_cancel_left₀ hpos.ne']
  rw [hmul, ← integral_const_mul]
  congr 1 with w
  rw [← mul_assoc, mul_gaussianPDFReal_shift_scale μ hσ w]

/-- Gaussian PDF evaluated at $\sqrt{2}\sigma w$ expressed in terms of the Gaussian kernel
$f(w, a) = e^{-(w - a)^2}$. -/
theorem gaussianPDFReal_scale_eq_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (μ₁ w : ℝ) :
    gaussianPDFReal μ₁ (noiseVarNNReal σ) (√2 * σ * w) =
      (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w (μ₁ / (√2 * σ)) := by
  rw [gaussianPDFReal, gaussianKernel, coe_noiseVarNNReal]
  congr 2
  have hpos : √2 * σ ≠ 0 := (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ).ne'
  have h2 : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have : (√2 * σ * w - μ₁) ^ 2 = 2 * σ ^ 2 * (w - μ₁ / (√2 * σ)) ^ 2 := by
    calc
      (√2 * σ * w - μ₁) ^ 2 = ((√2 * σ) * (w - μ₁ / (√2 * σ))) ^ 2 := by
        congr 1
        field_simp
      _ = (√2) ^ 2 * σ ^ 2 * (w - μ₁ / (√2 * σ)) ^ 2 := by ring
      _ = 2 * σ ^ 2 * (w - μ₁ / (√2 * σ)) ^ 2 := by rw [h2]
  rw [this]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  field_simp

end Papers.arxiv_2105_11273
