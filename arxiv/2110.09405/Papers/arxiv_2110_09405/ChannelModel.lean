module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Region Bounds for the K user Dispersive Nonlinear
   Optical WDM Channel with Peak Power Constraints", arXiv:2110.09405 (v3),
   https://arxiv.org/abs/2110.09405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Dispersive Nonlinear Optical WDM Interference Channel Model

Formalization of the discrete-time first-order regular perturbative $K$-user wavelength-division
multiplexed (WDM) optical fiber interference channel model from Section II (`\label{sec:model}`,
and Example 1 `\label{ex:1}`) and the quadrature decomposition
(`\label{eq:Kvar1}`–`\label{eq:Kvar2}`) of Ramachandran, Liga, Barreiro, and Alvarado
(`arXiv:2110.09405v3`), in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_09405.perturbativeCoeff`,
  `Papers.arxiv_2110_09405.perturbativeCoeff_twoPulse_nonneg`,
  `Papers.arxiv_2110_09405.twoPulseCoeff`,
  `Papers.arxiv_2110_09405.twoPulseCoeff_nonneg`:
  First-order regular perturbative nonlinear coupling integral $S_{k,w}^{p,l,m}$ and
  nonnegativity of two-pulse collision coefficients $c_{k,w}^m = \gamma S_{k,w}^{0,m,m} \ge 0$
  for $\gamma \ge 0$.
- `Papers.arxiv_2110_09405.interfererSet`,
  `Papers.arxiv_2110_09405.memoryWindow`,
  `Papers.arxiv_2110_09405.zeroPadSymbol`,
  `Papers.arxiv_2110_09405.SatisfiesPeakPower`:
  Interferer index set $\mathcal{W}_k = \{1,\ldots,K\} \setminus \{k\}$, symmetric memory window
  $\mathcal{M} = \{-M,\ldots,M\}$, zero-padded out-of-block symbol convention, and per-symbol
  peak input power constraints $|x_k[i]|^2 \le P_k$.
- `Papers.arxiv_2110_09405.WDMChannelParams`,
  `Papers.arxiv_2110_09405.physicalWDMChannelParams`,
  `Papers.arxiv_2110_09405.nliPhaseShift`,
  `Papers.arxiv_2110_09405.wdmSignalOutput`,
  `Papers.arxiv_2110_09405.wdmSignalOutput_re`,
  `Papers.arxiv_2110_09405.wdmSignalOutput_im`,
  `Papers.arxiv_2110_09405.normSq_wdmSignalOutput`:
  Channel parameters, cross-phase modulation (XPM) nonlinear phase shift
  $\sum_{m \in \mathcal{M}} \sum_{w \in \mathcal{W}_k} c_{k,w}^m |X_w[i-m]|^2$, noiseless signal
  output, quadrature real/imaginary components, and amplitude amplification identity.
- `Papers.arxiv_2110_09405.wdmNoiseMeasure`,
  `Papers.arxiv_2110_09405.wdmOutputMeasure`,
  `Papers.arxiv_2110_09405.wdmOutputMeasure_eq_map_add`,
  `Papers.arxiv_2110_09405.wdmBlockOutputMeasure`:
  Circularly symmetric complex Gaussian amplified spontaneous emission (ASE) noise law
  $\mathcal{CN}(0, 2\sigma_k^2)$, single-symbol output conditional measure, and $n$-block
  multi-user product channel law.
- `Papers.arxiv_2110_09405.example1Params`,
  `Papers.arxiv_2110_09405.example1_wdmSignalOutput_eq`,
  `Papers.arxiv_2110_09405.example1_wdmSignalOutput_interior_eq`:
  Three-user WDM channel instantiation with memory $M = 2$ and symmetric coupling for user $2$.

## Source correspondence

From `arxiv.tex` (`arXiv:2110.09405v3`, Section II):
- Eq. (4) and Eqs. (8)–(9):
  `perturbativeCoeff`, `perturbativeCoeff_twoPulse_nonneg`, `twoPulseCoeff`, `twoPulseCoeff_nonneg`.
- Eq. (3), Eq. (6), Footnote 2, Eq. (5): `interfererSet`, `memoryWindow`, `zeroPadSymbol`,
  `SatisfiesPeakPower`.
- Eq. (7) and Appendix B eqs. (`\label{eq:Kvar1}`–`\label{eq:Kvar2}`):
  `WDMChannelParams`, `nliPhaseShift`, `wdmSignalOutput`, `wdmSignalOutput_re`,
  `wdmSignalOutput_im`, `normSq_wdmSignalOutput`, `wdmNoiseMeasure`, `wdmOutputMeasure`,
  `wdmBlockOutputMeasure`.
- Example 1 (`\label{ex:1}`, Eq. (10), Fig. 2):
  `example1Params`, `example1_wdmSignalOutput_eq`, `example1_wdmSignalOutput_interior_eq`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2110_09405

/-! ### Perturbative nonlinear coupling coefficients -/

section PerturbativeCoeff

/-- First-order regular perturbative nonlinear coupling coefficient `S_{k,w}^{p,l,m}` for fiber
length `L`, symbol period `T`, dispersion `β₂`, channel spacing `Ω`, attenuation `α`, user
indices `k, w`, integer symbol lags `p, l, m`, and pulse envelope `g z t`. -/
def perturbativeCoeff (g : ℝ → ℝ → ℂ) (L T β₂ Ω α : ℝ) (k w : ℕ) (p l m : ℤ) : ℂ :=
  ∫ z in Set.Ioc 0 L, ((Real.exp (-α * z) : ℝ) : ℂ) *
    ∫ t : ℝ, star (g z t) * g z (t - (p : ℝ) * T) *
      star (g z (t - (m : ℝ) * T - β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) *
      g z (t - (l : ℝ) * T - β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)

/-- Definitional unfolding of `perturbativeCoeff`. -/
theorem perturbativeCoeff_def (g : ℝ → ℝ → ℂ) (L T β₂ Ω α : ℝ) (k w : ℕ) (p l m : ℤ) :
    perturbativeCoeff g L T β₂ Ω α k w p l m =
      ∫ z in Set.Ioc 0 L, ((Real.exp (-α * z) : ℝ) : ℂ) *
        ∫ t : ℝ, star (g z t) * g z (t - (p : ℝ) * T) *
          star (g z (t - (m : ℝ) * T - β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) *
          g z (t - (l : ℝ) * T - β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z) := rfl

private lemma conj_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  simpa [mul_comm] using Complex.mul_conj z

/-- For two-pulse collisions (`p = 0` and `l = m`), `perturbativeCoeff` equals the complex cast of
a nonnegative real double integral. -/
theorem perturbativeCoeff_twoPulse_eq_ofReal (g : ℝ → ℝ → ℂ) (L T β₂ Ω α : ℝ)
    (k w : ℕ) (m : ℤ) :
    perturbativeCoeff g L T β₂ Ω α k w 0 m m =
      ((∫ z in Set.Ioc 0 L, Real.exp (-α * z) *
        ∫ t : ℝ, Complex.normSq (g z t) *
          Complex.normSq (g z (t - (m : ℝ) * T -
            β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) : ℝ) : ℂ) := by
  rw [perturbativeCoeff_def]
  have hinner : ∀ z : ℝ,
      (∫ t : ℝ, star (g z t) * g z (t - ((0 : ℤ) : ℝ) * T) *
        star (g z (t - (m : ℝ) * T - β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) *
        g z (t - (m : ℝ) * T - β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) =
      ((∫ t : ℝ, Complex.normSq (g z t) *
        Complex.normSq (g z (t - (m : ℝ) * T -
          β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) : ℝ) : ℂ) := by
    intro z
    simp only [Int.cast_zero, zero_mul, sub_zero]
    have hfun : (fun t : ℝ ↦
        star (g z t) * g z t *
          star (g z (t - (m : ℝ) * T - β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) *
          g z (t - (m : ℝ) * T - β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) =
        fun t : ℝ ↦
          ((Complex.normSq (g z t) *
            Complex.normSq (g z (t - (m : ℝ) * T -
              β₂ * Ω * |(k : ℝ) - (w : ℝ)| * z)) : ℝ) : ℂ) := by
      ext t
      rw [mul_assoc (star (g z t) * g z t), conj_mul_self_eq_normSq, conj_mul_self_eq_normSq,
        Complex.ofReal_mul]
    rw [hfun, integral_complex_ofReal]
  simp_rw [hinner, ← Complex.ofReal_mul, integral_complex_ofReal]

/-- Two-pulse collision coupling coefficients `γ * S_{k,w}^{0,m,m}` are real and nonnegative
whenever `0 ≤ γ`. -/
theorem perturbativeCoeff_twoPulse_nonneg (g : ℝ → ℝ → ℂ) (L T β₂ Ω α γ : ℝ)
    (hγ : 0 ≤ γ) (k w : ℕ) (m : ℤ) :
    ((γ : ℂ) * perturbativeCoeff g L T β₂ Ω α k w 0 m m).im = 0 ∧
      0 ≤ ((γ : ℂ) * perturbativeCoeff g L T β₂ Ω α k w 0 m m).re := by
  rw [perturbativeCoeff_twoPulse_eq_ofReal, ← Complex.ofReal_mul]
  refine ⟨Complex.ofReal_im _, mul_nonneg hγ ?_⟩
  refine MeasureTheory.integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le ?_
  exact MeasureTheory.integral_nonneg fun t ↦
    mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- Real two-pulse cross-phase modulation coupling coefficient `c_{k,w}^m = γ * S_{k,w}^{0,m,m}`. -/
def twoPulseCoeff (g : ℝ → ℝ → ℂ) (L T β₂ Ω α γ : ℝ) (k w : ℕ) (m : ℤ) : ℝ :=
  ((γ : ℂ) * perturbativeCoeff g L T β₂ Ω α k w 0 m m).re

/-- Definitional unfolding of `twoPulseCoeff`. -/
theorem twoPulseCoeff_def (g : ℝ → ℝ → ℂ) (L T β₂ Ω α γ : ℝ) (k w : ℕ) (m : ℤ) :
    twoPulseCoeff g L T β₂ Ω α γ k w m =
      ((γ : ℂ) * perturbativeCoeff g L T β₂ Ω α k w 0 m m).re := rfl

/-- Nonnegativity of `twoPulseCoeff` for `0 ≤ γ`. -/
theorem twoPulseCoeff_nonneg (g : ℝ → ℝ → ℂ) (L T β₂ Ω α γ : ℝ)
    (hγ : 0 ≤ γ) (k w : ℕ) (m : ℤ) :
    0 ≤ twoPulseCoeff g L T β₂ Ω α γ k w m :=
  (perturbativeCoeff_twoPulse_nonneg g L T β₂ Ω α γ hγ k w m).2

end PerturbativeCoeff

/-! ### Interferer sets, memory window, zero padding, and peak power constraints -/

section IndexSetsAndPower

/-- Set of interfering users `Finset.univ.erase k` for user `k` among `K` users. -/
def interfererSet (K : ℕ) (k : Fin K) : Finset (Fin K) :=
  Finset.univ.erase k

/-- Definitional unfolding of `interfererSet`. -/
theorem interfererSet_def (K : ℕ) (k : Fin K) :
    interfererSet K k = Finset.univ.erase k := rfl

/-- Membership characterization for `interfererSet`: `w ∈ interfererSet K k ↔ w ≠ k`. -/
@[simp, grind =]
theorem mem_interfererSet_iff (K : ℕ) (k w : Fin K) :
    w ∈ interfererSet K k ↔ w ≠ k := by
  simp [interfererSet]

/-- Cardinality of `interfererSet K k` is `K - 1`. -/
theorem card_interfererSet (K : ℕ) (k : Fin K) :
    (interfererSet K k).card = K - 1 := by
  rw [interfererSet, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]

/-- Symmetric integer memory window `{-M, ..., M}` for single-sided memory length `M`. -/
def memoryWindow (M : ℕ) : Finset ℤ :=
  Finset.Icc (-(M : ℤ)) (M : ℤ)

/-- Definitional unfolding of `memoryWindow`. -/
theorem memoryWindow_def (M : ℕ) :
    memoryWindow M = Finset.Icc (-(M : ℤ)) (M : ℤ) := rfl

/-- Membership characterization for `memoryWindow`: `m ∈ memoryWindow M ↔ -M ≤ m ∧ m ≤ M`. -/
@[simp, grind =]
theorem mem_memoryWindow_iff (M : ℕ) (m : ℤ) :
    m ∈ memoryWindow M ↔ -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) := by
  simp [memoryWindow]

/-- Cardinality of `memoryWindow M` is `2 * M + 1`. -/
theorem card_memoryWindow (M : ℕ) :
    (memoryWindow M).card = 2 * M + 1 := by
  rw [memoryWindow, Int.card_Icc]
  omega

/-- Zero lag always belongs to `memoryWindow M`. -/
theorem zero_mem_memoryWindow (M : ℕ) : (0 : ℤ) ∈ memoryWindow M := by
  rw [mem_memoryWindow_iff]
  omega

/-- Zero-padded indexing of a length-`n` symbol block `x : Fin n → ℂ` at an integer index `idx`,
returning `0` outside `0 ≤ idx < n`. -/
def zeroPadSymbol {n : ℕ} (x : Fin n → ℂ) (idx : ℤ) : ℂ :=
  if h : 0 ≤ idx ∧ idx < n then x ⟨idx.toNat, (Int.toNat_lt h.1).mpr h.2⟩ else 0

/-- Definitional unfolding of `zeroPadSymbol`. -/
theorem zeroPadSymbol_def {n : ℕ} (x : Fin n → ℂ) (idx : ℤ) :
    zeroPadSymbol x idx =
      if h : 0 ≤ idx ∧ idx < n then x ⟨idx.toNat, (Int.toNat_lt h.1).mpr h.2⟩ else 0 := rfl

/-- On valid nonnegative indices `i < n`, `zeroPadSymbol x i` agrees with `x ⟨i, hi⟩`. -/
@[simp, grind =]
theorem zeroPadSymbol_nat {n : ℕ} (x : Fin n → ℂ) (i : ℕ) (hi : i < n) :
    zeroPadSymbol x (i : ℤ) = x ⟨i, hi⟩ := by
  rw [zeroPadSymbol_def]
  split_ifs with h
  · simp
  · exact False.elim (h ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr hi⟩)

/-- Negative indices map to `0` under `zeroPadSymbol`. -/
theorem zeroPadSymbol_of_neg {n : ℕ} (x : Fin n → ℂ) {idx : ℤ} (h : idx < 0) :
    zeroPadSymbol x idx = 0 := by
  rw [zeroPadSymbol_def]
  split_ifs
  · omega
  · rfl

/-- Indices `idx ≥ n` map to `0` under `zeroPadSymbol`. -/
theorem zeroPadSymbol_of_ge {n : ℕ} (x : Fin n → ℂ) {idx : ℤ} (h : (n : ℤ) ≤ idx) :
    zeroPadSymbol x idx = 0 := by
  rw [zeroPadSymbol_def]
  split_ifs
  · omega
  · rfl

/-- For interior time indices `M ≤ j` and `j + M < n` and any lag `m ∈ memoryWindow M`, the
shifted index `(j : ℤ) - m` lies inside `[0, n)` so `zeroPadSymbol` reads directly from `x`. -/
theorem zeroPadSymbol_sub_of_mem {n M j : ℕ} (x : Fin n → ℂ)
    (hMj : M ≤ j) (hjM : j + M < n) {m : ℤ} (hm : m ∈ memoryWindow M) :
    zeroPadSymbol x ((j : ℤ) - m) =
      x ⟨((j : ℤ) - m).toNat,
        (Int.toNat_lt (by rw [mem_memoryWindow_iff] at hm; omega)).mpr
          (by rw [mem_memoryWindow_iff] at hm; omega)⟩ := by
  rw [mem_memoryWindow_iff] at hm
  rw [zeroPadSymbol_def]
  split_ifs
  · rfl
  · omega

/-- Zero-padding the identically zero symbol block produces `0` at every index. -/
@[simp]
theorem zeroPadSymbol_zero {n : ℕ} (idx : ℤ) :
    zeroPadSymbol (0 : Fin n → ℂ) idx = 0 := by
  rw [zeroPadSymbol_def]
  split_ifs <;> rfl

/-- Per-symbol peak input power constraint `|x[i]|^2 ≤ P` across all block indices `i : Fin n`. -/
def SatisfiesPeakPower {n : ℕ} (P : ℝ) (x : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, Complex.normSq (x i) ≤ P

/-- Definitional unfolding of `SatisfiesPeakPower`. -/
theorem satisfiesPeakPower_def {n : ℕ} (P : ℝ) (x : Fin n → ℂ) :
    SatisfiesPeakPower P x = ∀ i : Fin n, Complex.normSq (x i) ≤ P := rfl

/-- Equivalence characterization of `SatisfiesPeakPower`. -/
@[simp, grind =]
theorem satisfiesPeakPower_iff {n : ℕ} {P : ℝ} {x : Fin n → ℂ} :
    SatisfiesPeakPower P x ↔ ∀ i : Fin n, Complex.normSq (x i) ≤ P := Iff.rfl

/-- Norm-squared characterization `‖x i‖ ^ 2 ≤ P` of `SatisfiesPeakPower`. -/
theorem satisfiesPeakPower_iff_norm_sq {n : ℕ} {P : ℝ} {x : Fin n → ℂ} :
    SatisfiesPeakPower P x ↔ ∀ i : Fin n, ‖x i‖ ^ 2 ≤ P := by
  simp only [satisfiesPeakPower_iff, Complex.normSq_eq_norm_sq]

/-- The zero symbol block satisfies any nonnegative peak power constraint `0 ≤ P`. -/
theorem satisfiesPeakPower_zero {n : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    SatisfiesPeakPower P (0 : Fin n → ℂ) := by
  intro i
  simpa using hP

/-- A constant-amplitude symbol block with `Complex.normSq c ≤ P` satisfies
`SatisfiesPeakPower P`. -/
theorem satisfiesPeakPower_const {n : ℕ} {P : ℝ} {c : ℂ} (hc : Complex.normSq c ≤ P) :
    SatisfiesPeakPower P (fun _ : Fin n ↦ c) :=
  fun _ ↦ hc

end IndexSetsAndPower

/-! ### WDM interference channel model, quadrature decomposition, and output measures -/

section WDMChannel

/-- Parameters defining a $K$-user discrete-time perturbative WDM optical interference channel
with finite memory length `memoryLength`, nonnegative two-pulse XPM coefficients `coeff`,
nonnegative peak input power bounds `peakPower`, and positive per-dimension ASE noise variances
`noiseVar`. -/
@[ext]
structure WDMChannelParams where
  /-- Number of WDM users `K`. -/
  numUsers : ℕ
  /-- Single-sided channel memory length `M`. -/
  memoryLength : ℕ
  /-- Nonnegative two-pulse XPM coupling coefficients `c_{k,w}^m`. -/
  coeff : Fin numUsers → Fin numUsers → ℤ → ℝ
  /-- Nonnegativity of XPM coupling coefficients. -/
  coeff_nonneg : ∀ k w m, 0 ≤ coeff k w m
  /-- Per-user peak input power constraint `P_k`. -/
  peakPower : Fin numUsers → ℝ
  /-- Nonnegativity of peak power constraints. -/
  peakPower_nonneg : ∀ k, 0 ≤ peakPower k
  /-- Per-dimension ASE Gaussian noise variance `σ_k^2`. -/
  noiseVar : Fin numUsers → ℝ
  /-- Strict positivity of ASE noise variance for every user. -/
  noiseVar_pos : ∀ k, 0 < noiseVar k

/-- Instantiation of `WDMChannelParams` directly from physical optical link parameters and a pulse
waveform `g` via `twoPulseCoeff`. -/
@[reducible]
def physicalWDMChannelParams (g : ℝ → ℝ → ℂ) (L T β₂ Ω α γ : ℝ) (hγ : 0 ≤ γ)
    (K M : ℕ) (P : Fin K → ℝ) (hP : ∀ k, 0 ≤ P k)
    (σsq : Fin K → ℝ) (hσ : ∀ k, 0 < σsq k) : WDMChannelParams where
  numUsers := K
  memoryLength := M
  coeff := fun k w m ↦ twoPulseCoeff g L T β₂ Ω α γ k.val w.val m
  coeff_nonneg := fun k w m ↦ twoPulseCoeff_nonneg g L T β₂ Ω α γ hγ k.val w.val m
  peakPower := P
  peakPower_nonneg := hP
  noiseVar := σsq
  noiseVar_pos := hσ

/-- Total nonlinear XPM phase-shift factor
`∑ m ∈ memoryWindow M, ∑ w ∈ interfererSet K k, c_{k,w}^m * |x_w[i - m]|^2`
experienced by user `k` at time index `i`. -/
def nliPhaseShift (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) : ℝ :=
  ∑ m ∈ memoryWindow params.memoryLength,
    ∑ w ∈ interfererSet params.numUsers k,
      params.coeff k w m * Complex.normSq (zeroPadSymbol (x w) ((i : ℤ) - m))

/-- Definitional unfolding of `nliPhaseShift`. -/
theorem nliPhaseShift_def (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    nliPhaseShift params x k i =
      ∑ m ∈ memoryWindow params.memoryLength,
        ∑ w ∈ interfererSet params.numUsers k,
          params.coeff k w m * Complex.normSq (zeroPadSymbol (x w) ((i : ℤ) - m)) := rfl

/-- Nonnegativity of `nliPhaseShift`. -/
theorem nliPhaseShift_nonneg (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    0 ≤ nliPhaseShift params x k i := by
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun w _ ↦ ?_
  exact mul_nonneg (params.coeff_nonneg k w m) (Complex.normSq_nonneg _)

/-- `nliPhaseShift params x k i` depends only on the interfering users `w ∈ interfererSet K k`. -/
theorem nliPhaseShift_congr_interferers (params : WDMChannelParams) {n : ℕ}
    {x y : Fin params.numUsers → Fin n → ℂ} (k : Fin params.numUsers) (i : Fin n)
    (h : ∀ w ∈ interfererSet params.numUsers k, x w = y w) :
    nliPhaseShift params x k i = nliPhaseShift params y k i := by
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun w hw ↦ ?_
  rw [h w hw]

/-- `nliPhaseShift params x k i` depends only on the symbol powers `Complex.normSq (x w j)` of
interfering users `w ∈ interfererSet K k`. -/
theorem nliPhaseShift_congr_normSq (params : WDMChannelParams) {n : ℕ}
    {x y : Fin params.numUsers → Fin n → ℂ} (k : Fin params.numUsers) (i : Fin n)
    (h : ∀ w ∈ interfererSet params.numUsers k, ∀ j : Fin n,
      Complex.normSq (x w j) = Complex.normSq (y w j)) :
    nliPhaseShift params x k i = nliPhaseShift params y k i := by
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun w hw ↦ ?_
  congr 1
  rw [zeroPadSymbol_def, zeroPadSymbol_def]
  split_ifs
  · exact h w hw _
  · rfl

/-- When all interfering users transmit zero symbols, `nliPhaseShift params x k i` vanishes. -/
theorem nliPhaseShift_zero_interferers (params : WDMChannelParams) {n : ℕ}
    {x : Fin params.numUsers → Fin n → ℂ} (k : Fin params.numUsers) (i : Fin n)
    (h : ∀ w ∈ interfererSet params.numUsers k, x w = 0) :
    nliPhaseShift params x k i = 0 := by
  rw [nliPhaseShift_def]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun w hw ↦ ?_
  simp [h w hw]

/-- Noiseless perturbative signal output `x_k[i] * (1 + j * nliPhaseShift params x k i)` for user
`k` at symbol index `i`. -/
def wdmSignalOutput (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) : ℂ :=
  x k i * (1 + Complex.I * ((nliPhaseShift params x k i : ℝ) : ℂ))

/-- Definitional unfolding of `wdmSignalOutput`. -/
theorem wdmSignalOutput_def (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    wdmSignalOutput params x k i =
      x k i * (1 + Complex.I * ((nliPhaseShift params x k i : ℝ) : ℂ)) := rfl

/-- Real (in-phase) component of `wdmSignalOutput`:
`Re(Y_k[i] - N_k[i]) = Re(x_k[i]) - nliPhaseShift * Im(x_k[i])`. -/
theorem wdmSignalOutput_re (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    (wdmSignalOutput params x k i).re =
      (x k i).re - nliPhaseShift params x k i * (x k i).im := by
  rw [wdmSignalOutput_def]
  simp [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im]
  ring

/-- Imaginary (quadrature) component of `wdmSignalOutput`:
`Im(Y_k[i] - N_k[i]) = Im(x_k[i]) + nliPhaseShift * Re(x_k[i])`. -/
theorem wdmSignalOutput_im (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    (wdmSignalOutput params x k i).im =
      (x k i).im + nliPhaseShift params x k i * (x k i).re := by
  rw [wdmSignalOutput_def]
  simp [Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im]
  ring

/-- Squared magnitude of `wdmSignalOutput`, showing the perturbative amplitude gain factor
`1 + (nliPhaseShift params x k i) ^ 2`. -/
theorem normSq_wdmSignalOutput (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    Complex.normSq (wdmSignalOutput params x k i) =
      Complex.normSq (x k i) * (1 + (nliPhaseShift params x k i) ^ 2) := by
  rw [wdmSignalOutput_def, Complex.normSq_mul]
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- Circularly symmetric complex Gaussian ASE noise distribution `CN(0, 2 * σ_k^2)` for user `k`,
constructed as the product of two independent centered real Gaussians of variance `σ_k^2`. -/
def wdmNoiseMeasure (params : WDMChannelParams) (k : Fin params.numUsers) : Measure ℂ :=
  ((ProbabilityTheory.gaussianReal 0 ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩).prod
    (ProbabilityTheory.gaussianReal 0 ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩)).map
    Complex.measurableEquivRealProd.symm

/-- Definitional unfolding of `wdmNoiseMeasure`. -/
theorem wdmNoiseMeasure_def (params : WDMChannelParams) (k : Fin params.numUsers) :
    wdmNoiseMeasure params k =
      ((ProbabilityTheory.gaussianReal 0 ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩).prod
        (ProbabilityTheory.gaussianReal 0 ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩)).map
        Complex.measurableEquivRealProd.symm := rfl

instance instIsProbabilityMeasureWdmNoiseMeasure (params : WDMChannelParams)
    (k : Fin params.numUsers) : IsProbabilityMeasure (wdmNoiseMeasure params k) := by
  let v : NNReal := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  refine ⟨?_⟩
  change (((gaussianReal 0 v).prod (gaussianReal 0 v)).map
    Complex.measurableEquivRealProd.symm) Set.univ = 1
  rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, mul_one]

/-- Quarter-turn rotational invariance of `wdmNoiseMeasure` under multiplication by `Complex.I`. -/
theorem wdmNoiseMeasure_map_mul_I (params : WDMChannelParams) (k : Fin params.numUsers) :
    (wdmNoiseMeasure params k).map (· * Complex.I) = wdmNoiseMeasure params k := by
  let v : NNReal := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  change (((gaussianReal 0 v).prod (gaussianReal 0 v)).map
    Complex.measurableEquivRealProd.symm).map (· * Complex.I) =
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map Complex.measurableEquivRealProd.symm
  rw [Measure.map_map (by fun_prop) Complex.measurableEquivRealProd.symm.measurable]
  have hcomp : ((fun z : ℂ ↦ z * Complex.I) ∘ Complex.measurableEquivRealProd.symm) =
      Complex.measurableEquivRealProd.symm ∘ (Prod.map Neg.neg id ∘ Prod.swap) := by
    funext ⟨a, b⟩
    apply Complex.ext <;> simp
  rw [hcomp, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable (by fun_prop),
    ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ measurable_neg measurable_id,
    gaussianReal_map_neg, neg_zero, Measure.map_id]

/-- Conditional single-symbol output distribution on `ℂ` for user `k` at time index `i` given
multi-user input block `x`. -/
def wdmOutputMeasure (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) : Measure ℂ :=
  ((ProbabilityTheory.gaussianReal (wdmSignalOutput params x k i).re
      ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩).prod
    (ProbabilityTheory.gaussianReal (wdmSignalOutput params x k i).im
      ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩)).map
    Complex.measurableEquivRealProd.symm

/-- Definitional unfolding of `wdmOutputMeasure`. -/
theorem wdmOutputMeasure_def (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    wdmOutputMeasure params x k i =
      ((ProbabilityTheory.gaussianReal (wdmSignalOutput params x k i).re
          ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩).prod
        (ProbabilityTheory.gaussianReal (wdmSignalOutput params x k i).im
          ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩)).map
        Complex.measurableEquivRealProd.symm := rfl

instance instIsProbabilityMeasureWdmOutputMeasure (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    IsProbabilityMeasure (wdmOutputMeasure params x k i) := by
  let v : NNReal := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  set z₀ := wdmSignalOutput params x k i
  refine ⟨?_⟩
  change (((gaussianReal z₀.re v).prod (gaussianReal z₀.im v)).map
    Complex.measurableEquivRealProd.symm) Set.univ = 1
  rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ,
    mul_one]

/-- `wdmOutputMeasure` is the pushforward of `wdmNoiseMeasure` by translation by
`wdmSignalOutput params x k i`. -/
theorem wdmOutputMeasure_eq_map_add (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) (k : Fin params.numUsers) (i : Fin n) :
    wdmOutputMeasure params x k i =
      (wdmNoiseMeasure params k).map (wdmSignalOutput params x k i + ·) := by
  let v : NNReal := ⟨params.noiseVar k, (params.noiseVar_pos k).le⟩
  set z₀ := wdmSignalOutput params x k i
  change ((gaussianReal z₀.re v).prod (gaussianReal z₀.im v)).map
      Complex.measurableEquivRealProd.symm =
    (((gaussianReal 0 v).prod (gaussianReal 0 v)).map
      Complex.measurableEquivRealProd.symm).map (z₀ + ·)
  rw [Measure.map_map (by fun_prop) Complex.measurableEquivRealProd.symm.measurable]
  have hcomp : ((z₀ + ·) ∘ Complex.measurableEquivRealProd.symm) =
      Complex.measurableEquivRealProd.symm ∘ Prod.map (z₀.re + ·) (z₀.im + ·) := by
    funext ⟨a, b⟩
    apply Complex.ext <;> simp
  rw [hcomp, ← Measure.map_map Complex.measurableEquivRealProd.symm.measurable (by fun_prop),
    ← Measure.map_prod_map _ _ (measurable_const_add z₀.re) (measurable_const_add z₀.im),
    gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]

/-- Multi-user length-`n` block channel transition law `p(Y_1^n, ..., Y_K^n | X_1^n, ..., X_K^n)`
formed as the independent product across users and symbol slots. -/
def wdmBlockOutputMeasure (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) : Measure (Fin params.numUsers → Fin n → ℂ) :=
  Measure.pi fun k : Fin params.numUsers ↦
    Measure.pi fun i : Fin n ↦ wdmOutputMeasure params x k i

/-- Definitional unfolding of `wdmBlockOutputMeasure`. -/
theorem wdmBlockOutputMeasure_def (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) :
    wdmBlockOutputMeasure params x =
      Measure.pi fun k : Fin params.numUsers ↦
        Measure.pi fun i : Fin n ↦ wdmOutputMeasure params x k i := rfl

instance instIsProbabilityMeasureWdmBlockOutputMeasure (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ) :
    IsProbabilityMeasure (wdmBlockOutputMeasure params x) := by
  rw [wdmBlockOutputMeasure_def]
  infer_instance

/-- Rectangle factorization of `wdmBlockOutputMeasure` across users and symbol indices. -/
theorem wdmBlockOutputMeasure_pi (params : WDMChannelParams) {n : ℕ}
    (x : Fin params.numUsers → Fin n → ℂ)
    (S : Fin params.numUsers → Fin n → Set ℂ) :
    wdmBlockOutputMeasure params x (Set.univ.pi fun k ↦ Set.univ.pi (S k)) =
      ∏ k : Fin params.numUsers, ∏ i : Fin n, wdmOutputMeasure params x k i (S k i) := by
  rw [wdmBlockOutputMeasure_def, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ Measure.pi_pi _ _

end WDMChannel

/-! ### Three-user WDM example -/

section Example1

/-- Channel parameters for the three-user WDM system (`K = 3`, memory `M = 2`) where user `1`
(corresponding to 1-based user `k = 2`) experiences symmetric coupling `c m` from users `0` and `2`.
-/
@[reducible]
def example1Params (c : ℤ → ℝ) (hc : ∀ m, 0 ≤ c m) (P : Fin 3 → ℝ) (hP : ∀ k, 0 ≤ P k)
    (σsq : Fin 3 → ℝ) (hσ : ∀ k, 0 < σsq k) : WDMChannelParams where
  numUsers := 3
  memoryLength := 2
  coeff := fun k w m ↦ if k = 1 ∧ (w = 0 ∨ w = 2) then c m else 0
  coeff_nonneg := fun k w m ↦ by split_ifs <;> [exact hc m; exact le_rfl]
  peakPower := P
  peakPower_nonneg := hP
  noiseVar := σsq
  noiseVar_pos := hσ

@[simp]
theorem example1Params_numUsers (c : ℤ → ℝ) (hc : ∀ m, 0 ≤ c m) (P : Fin 3 → ℝ) (hP : ∀ k, 0 ≤ P k)
    (σsq : Fin 3 → ℝ) (hσ : ∀ k, 0 < σsq k) :
    (example1Params c hc P hP σsq hσ).numUsers = 3 := rfl

@[simp]
theorem example1Params_memoryLength (c : ℤ → ℝ) (hc : ∀ m, 0 ≤ c m) (P : Fin 3 → ℝ)
    (hP : ∀ k, 0 ≤ P k) (σsq : Fin 3 → ℝ) (hσ : ∀ k, 0 < σsq k) :
    (example1Params c hc P hP σsq hσ).memoryLength = 2 := rfl

theorem example1Params_coeff_zero (c : ℤ → ℝ) (hc : ∀ m, 0 ≤ c m) (P : Fin 3 → ℝ)
    (hP : ∀ k, 0 ≤ P k) (σsq : Fin 3 → ℝ) (hσ : ∀ k, 0 < σsq k) (m : ℤ) :
    (example1Params c hc P hP σsq hσ).coeff 1 0 m = c m := by
  simp

theorem example1Params_coeff_two (c : ℤ → ℝ) (hc : ∀ m, 0 ≤ c m) (P : Fin 3 → ℝ)
    (hP : ∀ k, 0 ≤ P k) (σsq : Fin 3 → ℝ) (hσ : ∀ k, 0 < σsq k) (m : ℤ) :
    (example1Params c hc P hP σsq hσ).coeff 1 2 m = c m := by
  simp

private lemma interfererSet_three_one :
    interfererSet 3 1 = ({0, 2} : Finset (Fin 3)) := by
  decide

/-- Signal output formula for user `1` (1-based user `k = 2`) in `example1Params`:
`Y_2[i] - N_2[i] = X_2[i] + j * X_2[i] * ∑ m ∈ Icc (-2) 2, c m * (|X_1[i-m]|^2 + |X_3[i-m]|^2)`. -/
theorem example1_wdmSignalOutput_eq (c : ℤ → ℝ) (hc : ∀ m, 0 ≤ c m)
    (P : Fin 3 → ℝ) (hP : ∀ k, 0 ≤ P k) (σsq : Fin 3 → ℝ) (hσ : ∀ k, 0 < σsq k)
    {n : ℕ} (x : Fin 3 → Fin n → ℂ) (i : Fin n) :
    wdmSignalOutput (example1Params c hc P hP σsq hσ) x 1 i =
      x 1 i + Complex.I * x 1 i *
        ((∑ m ∈ Finset.Icc (-2 : ℤ) 2,
          c m * (Complex.normSq (zeroPadSymbol (x 0) ((i : ℤ) - m)) +
            Complex.normSq (zeroPadSymbol (x 2) ((i : ℤ) - m))) : ℝ) : ℂ) := by
  let p := example1Params c hc P hP σsq hσ
  change wdmSignalOutput p x 1 i = _
  rw [wdmSignalOutput_def, nliPhaseShift_def]
  have hmem : memoryWindow p.memoryLength = Finset.Icc (-2 : ℤ) 2 := rfl
  have hinterf : interfererSet p.numUsers 1 = ({0, 2} : Finset (Fin 3)) := interfererSet_three_one
  rw [hmem, hinterf]
  have hsum :
      (∑ m ∈ Finset.Icc (-2 : ℤ) 2,
        ∑ w ∈ ({0, 2} : Finset (Fin 3)),
          p.coeff 1 w m * Complex.normSq (zeroPadSymbol (x w) ((i : ℤ) - m))) =
      ∑ m ∈ Finset.Icc (-2 : ℤ) 2,
        c m * (Complex.normSq (zeroPadSymbol (x 0) ((i : ℤ) - m)) +
          Complex.normSq (zeroPadSymbol (x 2) ((i : ℤ) - m))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_pair (by decide)]
    have hc0 : p.coeff 1 0 m = c m := example1Params_coeff_zero c hc P hP σsq hσ m
    have hc2 : p.coeff 1 2 m = c m := example1Params_coeff_two c hc P hP σsq hσ m
    rw [hc0, hc2, mul_add]
  rw [hsum]
  ring

/-- Interior specialization of `example1_wdmSignalOutput_eq` when `2 ≤ i` and `i + 2 < n`,
eliminating zero-padding across the 5-symbol window `{i - 2, ..., i + 2}`. -/
theorem example1_wdmSignalOutput_interior_eq (c : ℤ → ℝ) (hc : ∀ m, 0 ≤ c m)
    (P : Fin 3 → ℝ) (hP : ∀ k, 0 ≤ P k) (σsq : Fin 3 → ℝ) (hσ : ∀ k, 0 < σsq k)
    {n : ℕ} (x : Fin 3 → Fin n → ℂ) (i : Fin n) (hi₁ : 2 ≤ (i : ℕ)) (hi₂ : (i : ℕ) + 2 < n) :
    wdmSignalOutput (example1Params c hc P hP σsq hσ) x 1 i =
      x 1 i + Complex.I * x 1 i *
        ((∑ m ∈ (Finset.Icc (-2 : ℤ) 2).attach,
          c m.1 * (Complex.normSq (x 0 ⟨((i : ℤ) - m.1).toNat,
              (Int.toNat_lt (by have := Finset.mem_Icc.mp m.2; omega)).mpr
                (by have := Finset.mem_Icc.mp m.2; omega)⟩) +
            Complex.normSq (x 2 ⟨((i : ℤ) - m.1).toNat,
              (Int.toNat_lt (by have := Finset.mem_Icc.mp m.2; omega)).mpr
                (by have := Finset.mem_Icc.mp m.2; omega)⟩)) : ℝ) : ℂ) := by
  rw [example1_wdmSignalOutput_eq, ← Finset.sum_attach (Finset.Icc (-2 : ℤ) 2)]
  congr 2
  refine congrArg Complex.ofReal (Finset.sum_congr rfl fun m _ ↦ ?_)
  have hm : m.1 ∈ memoryWindow 2 := by simp [memoryWindow_def]
  rw [zeroPadSymbol_sub_of_mem (x 0) hi₁ hi₂ hm, zeroPadSymbol_sub_of_mem (x 2) hi₁ hi₂ hm]

/-- Full conditional output distribution for user `1` (1-based user `k = 2`) in `example1Params`,
expressing `Y_2[i]` as the sum of the perturbative signal output and circular Gaussian ASE noise
`N_2[i]`. -/
theorem example1_wdmOutputMeasure_eq (c : ℤ → ℝ) (hc : ∀ m, 0 ≤ c m)
    (P : Fin 3 → ℝ) (hP : ∀ k, 0 ≤ P k) (σsq : Fin 3 → ℝ) (hσ : ∀ k, 0 < σsq k)
    {n : ℕ} (x : Fin 3 → Fin n → ℂ) (i : Fin n) :
    wdmOutputMeasure (example1Params c hc P hP σsq hσ) x 1 i =
      (wdmNoiseMeasure (example1Params c hc P hP σsq hσ) 1).map
        ((x 1 i + Complex.I * x 1 i *
          ((∑ m ∈ Finset.Icc (-2 : ℤ) 2,
            c m * (Complex.normSq (zeroPadSymbol (x 0) ((i : ℤ) - m)) +
              Complex.normSq (zeroPadSymbol (x 2) ((i : ℤ) - m))) : ℝ) : ℂ)) + ·) := by
  rw [wdmOutputMeasure_eq_map_add, example1_wdmSignalOutput_eq]

end Example1

end Papers.arxiv_2110_09405
