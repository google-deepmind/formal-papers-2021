module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.BergmanPrescription
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Flat-Dispersion Tight-Binding Hamiltonian and Range-`R` Hopping Truncation

Formalization of Section 6.A (real-space tight-binding realization and range-`R` hopping
truncation) of Mera and Ozawa (*Engineering geometrically flat Chern bands with Fubini–Study Kähler
structure*, `arXiv:2107.09039v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Flat-dispersion tight-binding Hamiltonian & normalized Bloch state**: `tbHamiltonian P k`,
   Hermiticity, involution `H(k)^2 = I` (eigenvalues `±1`), and unit-normalized Bloch eigenstate
   `normalizedBlochState a τ k` with `P(k) |Ψ(k)⟩ = |Ψ(k)⟩` and `H(k) |Ψ(k)⟩ = -|Ψ(k)⟩`.
2. **Real-space hopping & range-`R` truncation**: `realSpaceHopping`, square hopping box
   `hoppingBox R`, indicator `truncationIndicator R`, Fourier kernel `truncationKernel R`,
   truncated Hamiltonian `truncatedHamiltonian H R k`, exact finite-range Fourier identity,
   Hermiticity preservation, `R → ∞` convergence `tendsto_truncatedHamiltonian_atTop`, and discrete
   Riemann-sum approximation `discreteTruncatedHamiltonian N₁ N₂ H R k` with convergence
   `tendsto_discreteTruncatedHamiltonian`.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_09039

open Finset Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology UpperHalfPlane

/-! ### 1. Flat-Dispersion Tight-Binding Hamiltonian and Normalized Bloch State -/

/-- Flat-dispersion momentum-space tight-binding Hamiltonian `H(k) = I_n - 2 P(k)`
(`main.tex:513, 540`). -/
def tbHamiltonian {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (k : Fin 2 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 : Matrix (Fin n) (Fin n) ℂ) - (2 : ℂ) • P k

theorem tbHamiltonian_def {n : ℕ} :
    tbHamiltonian (n := n) = fun P k ↦ (1 : Matrix (Fin n) (Fin n) ℂ) - (2 : ℂ) • P k := by
  unfold tbHamiltonian; rfl

@[simp] theorem tbHamiltonian_apply {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) :
    tbHamiltonian P k = (1 : Matrix (Fin n) (Fin n) ℂ) - (2 : ℂ) • P k := by
  unfold tbHamiltonian; rfl

/-- Hermiticity of `tbHamiltonian P k` whenever `P k` is Hermitian. -/
theorem tbHamiltonian_isHermitian {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hP : (P k).IsHermitian) :
    (tbHamiltonian P k).IsHermitian := by
  rw [tbHamiltonian_apply, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hP.eq]
  norm_num

/-- Involution identity `H(k) * H(k) = 1` whenever `P(k)` is idempotent. -/
theorem tbHamiltonian_mul_self {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hP : P k * P k = P k) :
    tbHamiltonian P k * tbHamiltonian P k = 1 := by
  rw [tbHamiltonian_apply, sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, hP]
  module

/-- Every eigenvalue of `tbHamiltonian P k` is `1` or `-1`. -/
theorem tbHamiltonian_eigenvalue_eq_one_or_neg_one {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ} (hP : P k * P k = P k)
    {v : Fin n → ℂ} (hv : v ≠ 0) {μ : ℂ} (heig : tbHamiltonian P k *ᵥ v = μ • v) :
    μ = 1 ∨ μ = -1 := by
  have h1 : (tbHamiltonian P k * tbHamiltonian P k) *ᵥ v = v := by
    rw [tbHamiltonian_mul_self hP, Matrix.one_mulVec]
  have h2 : (tbHamiltonian P k * tbHamiltonian P k) *ᵥ v = (μ * μ) • v := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul]
  have hsub : (μ * μ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h2, h1, sub_self]
  have hsq : μ * μ - 1 = 0 := (smul_eq_zero.mp hsub).resolve_right hv
  have hfac : (μ - 1) * (μ + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- Unit-normalized Bloch state `|Ψ(k)⟩ = (a₀(z), …, a_{n-1}(z)) / √(∑_j |a_j(z)|²)`
(`main.tex:667`). -/
def normalizedBlochState {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ) (k : Fin 2 → ℝ) : Fin n → ℂ :=
  fun j ↦ a j (toComplexCoord τ k) / (Real.sqrt (sumSqNorm a (toComplexCoord τ k)) : ℂ)

theorem normalizedBlochState_def {n : ℕ} :
    normalizedBlochState (n := n) = fun a τ k j ↦
      a j (toComplexCoord τ k) / (Real.sqrt (sumSqNorm a (toComplexCoord τ k)) : ℂ) := by
  unfold normalizedBlochState; rfl

@[simp] theorem normalizedBlochState_apply {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ)
    (k : Fin 2 → ℝ) (j : Fin n) :
    normalizedBlochState a τ k j =
      a j (toComplexCoord τ k) / (Real.sqrt (sumSqNorm a (toComplexCoord τ k)) : ℂ) := by
  unfold normalizedBlochState; rfl

/-- Unit normalization `∑_j |Ψ_j(k)|² = 1` when `a(z) ≠ 0`. -/
theorem sum_normSq_normalizedBlochState {n : ℕ} {a : Fin n → ℂ → ℂ} {τ : ℍ} {k : Fin 2 → ℝ}
    (ha : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    ∑ j : Fin n, Complex.normSq (normalizedBlochState a τ k j) = 1 := by
  set S := sumSqNorm a (toComplexCoord τ k)
  have hS_pos : 0 < S := sumSqNorm_pos ha
  have hS_eq : S = ∑ j : Fin n, Complex.normSq (a j (toComplexCoord τ k)) := sumSqNorm_apply a _
  have hsq : Complex.normSq (Real.sqrt S : ℂ) = S := by
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt hS_pos.le]
  calc ∑ j : Fin n, Complex.normSq (normalizedBlochState a τ k j)
      = ∑ j : Fin n, Complex.normSq (a j (toComplexCoord τ k)) / S :=
        Finset.sum_congr rfl fun j _ ↦ by rw [normalizedBlochState_apply, Complex.normSq_div, hsq]
    _ = S / S := by rw [← Finset.sum_div, ← hS_eq]
    _ = 1 := div_self hS_pos.ne'

/-- Complex unit normalization `∑_j \overline{Ψ_j(k)} Ψ_j(k) = 1` when `a(z) ≠ 0`. -/
theorem sum_star_mul_normalizedBlochState {n : ℕ} {a : Fin n → ℂ → ℂ} {τ : ℍ} {k : Fin 2 → ℝ}
    (ha : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    ∑ j : Fin n, star (normalizedBlochState a τ k j) * normalizedBlochState a τ k j = 1 := by
  have hterm (j : Fin n) :
      star (normalizedBlochState a τ k j) * normalizedBlochState a τ k j =
        (Complex.normSq (normalizedBlochState a τ k j) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp_rw [hterm, ← Complex.ofReal_sum, sum_normSq_normalizedBlochState ha, Complex.ofReal_one]

/-- The rank-one projector of `normalizedBlochState a τ k` equals `holoBandProjector a τ k`. -/
theorem rankOneHermitianProjector_normalizedBlochState {n : ℕ} (a : Fin n → ℂ → ℂ) (τ : ℍ)
    (k : Fin 2 → ℝ) (ha : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    TauCeti.rankOneHermitianProjector (normalizedBlochState a τ k) = holoBandProjector a τ k := by
  have hc : ((Real.sqrt (sumSqNorm a (toComplexCoord τ k)) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sumSqNorm_pos ha)).ne')
  have hvec : normalizedBlochState a τ k =
      ((Real.sqrt (sumSqNorm a (toComplexCoord τ k)) : ℝ) : ℂ)⁻¹ •
        fun j ↦ a j (toComplexCoord τ k) := by
    ext j; simp [normalizedBlochState_apply, div_eq_inv_mul]
  rw [hvec, TauCeti.rankOneHermitianProjector_smul hc, holoBandProjector_apply]

/-- `normalizedBlochState a τ k` lies in the range of `holoBandProjector a τ k`. -/
theorem holoBandProjector_mulVec_normalizedBlochState {n : ℕ} {a : Fin n → ℂ → ℂ} {τ : ℍ}
    {k : Fin 2 → ℝ} (ha : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    holoBandProjector a τ k *ᵥ normalizedBlochState a τ k = normalizedBlochState a τ k := by
  rw [← rankOneHermitianProjector_normalizedBlochState a τ k ha]
  refine TauCeti.rankOneHermitianProjector_mulVec_self ?_
  rw [dotProduct]
  exact sum_star_mul_normalizedBlochState ha ▸ one_ne_zero

/-- `normalizedBlochState a τ k` is the `-1` ground-state eigenvector of
`tbHamiltonian (holoBandProjector a τ) k`. -/
theorem tbHamiltonian_mulVec_normalizedBlochState {n : ℕ} {a : Fin n → ℂ → ℂ} {τ : ℍ}
    {k : Fin 2 → ℝ} (ha : ∃ j, a j (toComplexCoord τ k) ≠ 0) :
    tbHamiltonian (holoBandProjector a τ) k *ᵥ normalizedBlochState a τ k =
      -normalizedBlochState a τ k := by
  rw [tbHamiltonian_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    holoBandProjector_mulVec_normalizedBlochState ha]
  module

/-! ### 2. Real-Space Tight-Binding Hopping and Range-`R` Truncation -/

/-- Real-space tight-binding hopping matrix
`H(rᵢ, rⱼ) = ∫_{BZ²} d²k/(2π)² e^{i k·(rᵢ - rⱼ)} H(k)` (`main.tex:542`). -/
def realSpaceHopping {n : ℕ} (H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (rᵢ rⱼ : ℤ × ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) •
    ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((k₁ : ℂ) * ((rᵢ.1 - rⱼ.1 : ℤ) : ℂ) +
        (k₂ : ℂ) * ((rᵢ.2 - rⱼ.2 : ℤ) : ℂ))) • H ![k₁, k₂]

theorem realSpaceHopping_def {n : ℕ} :
    realSpaceHopping (n := n) = fun H rᵢ rⱼ ↦
      ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) •
        ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((k₁ : ℂ) * ((rᵢ.1 - rⱼ.1 : ℤ) : ℂ) +
            (k₂ : ℂ) * ((rᵢ.2 - rⱼ.2 : ℤ) : ℂ))) • H ![k₁, k₂] := by
  unfold realSpaceHopping; rfl

@[simp] theorem realSpaceHopping_apply {n : ℕ} (H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (rᵢ rⱼ : ℤ × ℤ) :
    realSpaceHopping H rᵢ rⱼ =
      ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) •
        ∫ k₁ in (0 : ℝ)..(2 * Real.pi), ∫ k₂ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((k₁ : ℂ) * ((rᵢ.1 - rⱼ.1 : ℤ) : ℂ) +
            (k₂ : ℂ) * ((rᵢ.2 - rⱼ.2 : ℤ) : ℂ))) • H ![k₁, k₂] := by
  unfold realSpaceHopping; rfl

/-- Range-`R` square hopping box `B_R = {r ∈ ℤ² | -⌊R⌋ ≤ r₁, r₂ ≤ ⌊R⌋}` (`main.tex:546–551`). -/
def hoppingBox (R : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-⌊R⌋) ⌊R⌋ ×ˢ Finset.Icc (-⌊R⌋) ⌊R⌋

theorem hoppingBox_def :
    hoppingBox = fun R ↦ Finset.Icc (-⌊R⌋) ⌊R⌋ ×ˢ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
  unfold hoppingBox; rfl

@[simp] theorem mem_hoppingBox_iff (R : ℝ) (r : ℤ × ℤ) :
    r ∈ hoppingBox R ↔ -⌊R⌋ ≤ r.1 ∧ r.1 ≤ ⌊R⌋ ∧ -⌊R⌋ ≤ r.2 ∧ r.2 ≤ ⌊R⌋ := by
  simp only [hoppingBox, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Real-space hopping truncation indicator `f_R(r) = 1_{B_R}(r)` (`main.tex:546–550`). -/
def truncationIndicator (R : ℝ) (r : ℤ × ℤ) : ℝ :=
  if r ∈ hoppingBox R then 1 else 0

theorem truncationIndicator_def :
    truncationIndicator = fun R r ↦ if r ∈ hoppingBox R then 1 else 0 := by
  unfold truncationIndicator; rfl

@[simp] theorem truncationIndicator_apply (R : ℝ) (r : ℤ × ℤ) :
    truncationIndicator R r = if r ∈ hoppingBox R then 1 else 0 := by
  unfold truncationIndicator; rfl

theorem truncationIndicator_eq_one_iff (R : ℝ) (r : ℤ × ℤ) :
    truncationIndicator R r = 1 ↔ r ∈ hoppingBox R := by simp

theorem truncationIndicator_eq_zero_iff (R : ℝ) (r : ℤ × ℤ) :
    truncationIndicator R r = 0 ↔ r ∉ hoppingBox R := by simp

/-- Fourier truncation kernel `\widetilde{f}_R(k) = ∑_{r ∈ B_R} e^{-i k·r}` (`main.tex:553`). -/
def truncationKernel (R : ℝ) (k : Fin 2 → ℝ) : ℂ :=
  ∑ r ∈ hoppingBox R,
    Complex.exp (-Complex.I * ((k 0 : ℂ) * (r.1 : ℂ) + (k 1 : ℂ) * (r.2 : ℂ)))

theorem truncationKernel_def :
    truncationKernel = fun R k ↦
      ∑ r ∈ hoppingBox R,
        Complex.exp (-Complex.I * ((k 0 : ℂ) * (r.1 : ℂ) + (k 1 : ℂ) * (r.2 : ℂ))) := by
  unfold truncationKernel; rfl

@[simp] theorem truncationKernel_apply (R : ℝ) (k : Fin 2 → ℝ) :
    truncationKernel R k =
      ∑ r ∈ hoppingBox R,
        Complex.exp (-Complex.I * ((k 0 : ℂ) * (r.1 : ℂ) + (k 1 : ℂ) * (r.2 : ℂ))) := by
  unfold truncationKernel; rfl

/-- Reality (self-conjugacy) of `truncationKernel R k` by reflection symmetry `r ↦ -r` of `B_R`. -/
theorem star_truncationKernel (R : ℝ) (k : Fin 2 → ℝ) :
    star (truncationKernel R k) = truncationKernel R k := by
  rw [truncationKernel_apply, star_sum]
  refine Finset.sum_bij (fun (r : ℤ × ℤ) _ ↦ (-r.1, -r.2)) ?_ ?_ ?_ ?_
  · intro r hr; rw [mem_hoppingBox_iff] at hr ⊢
    exact ⟨neg_le_neg hr.2.1, neg_le.mp hr.1, neg_le_neg hr.2.2.2, neg_le.mp hr.2.2.1⟩
  · intro r₁ _ r₂ _ h
    exact Prod.ext (neg_injective (Prod.mk.inj h).1) (neg_injective (Prod.mk.inj h).2)
  · intro r hr
    refine ⟨(-r.1, -r.2), ?_, by simp⟩
    rw [mem_hoppingBox_iff] at hr ⊢
    exact ⟨neg_le_neg hr.2.1, neg_le.mp hr.1, neg_le_neg hr.2.2.2, neg_le.mp hr.2.2.1⟩
  · intro r _
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_add, Complex.conj_ofReal,
      map_intCast, Int.cast_neg]; ring

/-- Range-`R` truncated momentum-space Bloch Hamiltonian
`H_R(k) = ∫_{BZ²} d²k'/(2π)² \widetilde{f}_R(k') H(k - k')` (`main.tex:557–558`). -/
def truncatedHamiltonian {n : ℕ} (H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (R : ℝ) (k : Fin 2 → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) •
    ∫ k₁' in (0 : ℝ)..(2 * Real.pi), ∫ k₂' in (0 : ℝ)..(2 * Real.pi),
      truncationKernel R ![k₁', k₂'] • H (fun i ↦ k i - ![k₁', k₂'] i)

theorem truncatedHamiltonian_def {n : ℕ} :
    truncatedHamiltonian (n := n) = fun H R k ↦
      ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) •
        ∫ k₁' in (0 : ℝ)..(2 * Real.pi), ∫ k₂' in (0 : ℝ)..(2 * Real.pi),
          truncationKernel R ![k₁', k₂'] • H (fun i ↦ k i - ![k₁', k₂'] i) := by
  unfold truncatedHamiltonian; rfl

@[simp] theorem truncatedHamiltonian_apply {n : ℕ} (H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (R : ℝ) (k : Fin 2 → ℝ) :
    truncatedHamiltonian H R k =
      ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) •
        ∫ k₁' in (0 : ℝ)..(2 * Real.pi), ∫ k₂' in (0 : ℝ)..(2 * Real.pi),
          truncationKernel R ![k₁', k₂'] • H (fun i ↦ k i - ![k₁', k₂'] i) := by
  unfold truncatedHamiltonian; rfl

private def conjTransposeLI (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗᵢ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' r M := by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
  norm_map' M := by
    have hle (A : Matrix (Fin n) (Fin n) ℂ) : ‖Aᴴ‖ ≤ ‖A‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun j ↦ by
          rw [Matrix.conjTranspose_apply, norm_star]
          exact le_trans (norm_le_pi_norm (A j) i) (norm_le_pi_norm A j)
    refine le_antisymm (hle M) ?_
    calc ‖M‖ = ‖(Mᴴ)ᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
      _ ≤ ‖Mᴴ‖ := hle Mᴴ

/-- `truncatedHamiltonian H R k` is Hermitian whenever `H` is pointwise Hermitian. -/
theorem truncatedHamiltonian_isHermitian {n : ℕ}
    {H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ q, (H q).IsHermitian)
    (R : ℝ) (k : Fin 2 → ℝ) :
    (truncatedHamiltonian H R k).IsHermitian := by
  rw [truncatedHamiltonian_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 1
  change conjTransposeLI n _ = _
  rw [← (conjTransposeLI n).intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun k₁' _ ↦ ?_
  change conjTransposeLI n _ = _
  rw [← (conjTransposeLI n).intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun k₂' _ ↦ ?_
  change (truncationKernel R ![k₁', k₂'] • H (fun i ↦ k i - ![k₁', k₂'] i))ᴴ = _
  rw [Matrix.conjTranspose_smul, (hH _).eq, star_truncationKernel]

/-- Exact finite-range Fourier identity (`main.tex:558`): for continuous `2π`-periodic `H`,
`H_R(k) = ∑_{r ∈ B_R} e^{-i k·r} H(r, 0)`. -/
theorem truncatedHamiltonian_eq_sum_realSpaceHopping {n : ℕ}
    {H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hH_cont : Continuous H)
    (hH_per : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      H (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = H q)
    (R : ℝ) (k : Fin 2 → ℝ) :
    truncatedHamiltonian H R k =
      ∑ r ∈ hoppingBox R,
        Complex.exp (-Complex.I * ((k 0 : ℂ) * (r.1 : ℂ) + (k 1 : ℂ) * (r.2 : ℂ))) •
          realSpaceHopping H (r.1, r.2) (0, 0) := by
  let g (r : ℤ × ℤ) (u₁ u₂ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
    Complex.exp (Complex.I * ((u₁ : ℂ) * (r.1 : ℂ) + (u₂ : ℂ) * (r.2 : ℂ))) • H ![u₁, u₂]
  have hshift_cont (r : ℤ × ℤ) :
      Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * ((p.1 : ℂ) * (r.1 : ℂ) + (p.2 : ℂ) * (r.2 : ℂ))) •
          H (fun i ↦ k i - ![p.1, p.2] i)) :=
    (Complex.continuous_exp.comp (by fun_prop)).smul
      (hH_cont.comp (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop))
  have hg_per2 (r : ℤ × ℤ) (u₁ : ℝ) :
      Function.Periodic (fun u₂ ↦ g r u₁ u₂) (2 * Real.pi) := fun u₂ ↦ by
    simp only [g, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hexp :
        Complex.I * ((u₁ : ℂ) * (r.1 : ℂ) + ((u₂ : ℂ) + 2 * (Real.pi : ℂ)) * (r.2 : ℂ)) =
          Complex.I * ((u₁ : ℂ) * (r.1 : ℂ) + (u₂ : ℂ) * (r.2 : ℂ)) +
            (r.2 : ℂ) * (2 * Real.pi * Complex.I) := by ring
    have hH2 : H ![u₁, u₂ + 2 * Real.pi] = H ![u₁, u₂] := by
      convert hH_per ![u₁, u₂] 0 1 using 2; ext i; fin_cases i <;> simp
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hH2]
  have hg_per1 (r : ℤ × ℤ) :
      Function.Periodic (fun u₁ ↦ ∫ u₂ in (0 : ℝ)..(2 * Real.pi), g r u₁ u₂) (2 * Real.pi) :=
    fun u₁ ↦ intervalIntegral.integral_congr fun u₂ _ ↦ by
      simp only [g, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hexp :
          Complex.I * (((u₁ : ℂ) + 2 * (Real.pi : ℂ)) * (r.1 : ℂ) + (u₂ : ℂ) * (r.2 : ℂ)) =
            Complex.I * ((u₁ : ℂ) * (r.1 : ℂ) + (u₂ : ℂ) * (r.2 : ℂ)) +
              (r.1 : ℂ) * (2 * Real.pi * Complex.I) := by ring
      have hH1 : H ![u₁ + 2 * Real.pi, u₂] = H ![u₁, u₂] := by
        convert hH_per ![u₁, u₂] 1 0 using 2; ext i; fin_cases i <;> simp
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hH1]
  rw [truncatedHamiltonian_apply]
  have hsum_int :
      (∫ k₁' in (0 : ℝ)..(2 * Real.pi), ∫ k₂' in (0 : ℝ)..(2 * Real.pi),
        truncationKernel R ![k₁', k₂'] • H (fun i ↦ k i - ![k₁', k₂'] i)) =
      ∑ r ∈ hoppingBox R,
        Complex.exp (-Complex.I * ((k 0 : ℂ) * (r.1 : ℂ) + (k 1 : ℂ) * (r.2 : ℂ))) •
          ∫ u₁ in (0 : ℝ)..(2 * Real.pi), ∫ u₂ in (0 : ℝ)..(2 * Real.pi), g r u₁ u₂ := by
    have hinner (k₁' : ℝ) :
        (∫ k₂' in (0 : ℝ)..(2 * Real.pi),
          truncationKernel R ![k₁', k₂'] • H (fun i ↦ k i - ![k₁', k₂'] i)) =
        ∑ r ∈ hoppingBox R,
          ∫ k₂' in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * ((k₁' : ℂ) * (r.1 : ℂ) + (k₂' : ℂ) * (r.2 : ℂ))) •
              H (fun i ↦ k i - ![k₁', k₂'] i) := by
      simp_rw [truncationKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_smul]
      exact intervalIntegral.integral_finsetSum fun r _ ↦
        ((hshift_cont r).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfac (k₁' k₂' : ℝ) :
          Complex.exp (-Complex.I * ((k₁' : ℂ) * (r.1 : ℂ) + (k₂' : ℂ) * (r.2 : ℂ))) •
              H (fun i ↦ k i - ![k₁', k₂'] i) =
            Complex.exp (-Complex.I * ((k 0 : ℂ) * (r.1 : ℂ) + (k 1 : ℂ) * (r.2 : ℂ))) •
              g r (k 0 - k₁') (k 1 - k₂') := by
        have hvec : (fun i : Fin 2 ↦ k i - ![k₁', k₂'] i) = ![k 0 - k₁', k 1 - k₂'] := by
          ext i; fin_cases i <;> rfl
        rw [hvec, smul_smul, ← Complex.exp_add]; congr 2; simp only [Complex.ofReal_sub]; ring
      simp_rw [hfac, intervalIntegral.integral_smul]; congr 1
      have hsub1 :
          (∫ k₁' in (0 : ℝ)..(2 * Real.pi),
            ∫ k₂' in (0 : ℝ)..(2 * Real.pi), g r (k 0 - k₁') (k 1 - k₂')) =
          ∫ u₁ in (k 0 - 2 * Real.pi)..(k 0),
            ∫ u₂ in (0 : ℝ)..(2 * Real.pi), g r u₁ u₂ := by
        have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
          (fun u₁ ↦ ∫ k₂' in (0 : ℝ)..(2 * Real.pi), g r u₁ (k 1 - k₂')) (k 0)
        rw [sub_zero] at h1
        rw [h1]; refine intervalIntegral.integral_congr fun u₁ _ ↦ ?_
        have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
          (fun u₂ ↦ g r u₁ u₂) (k 1)
        rw [sub_zero] at h2
        have hp2 := (hg_per2 r u₁).intervalIntegral_add_eq (k 1 - 2 * Real.pi) 0
        rw [zero_add, show k 1 - 2 * Real.pi + 2 * Real.pi = k 1 by ring] at hp2
        rw [h2, hp2]
      have hp1 := (hg_per1 r).intervalIntegral_add_eq (k 0 - 2 * Real.pi) 0
      rw [zero_add, show k 0 - 2 * Real.pi + 2 * Real.pi = k 0 by ring] at hp1
      rw [hsub1, hp1]
    · intro r _
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hshift_cont r) 0 (2 * Real.pi)).intervalIntegrable _ _
  rw [hsum_int, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [realSpaceHopping_apply, smul_comm]; simp [g]

/-- Discrete `N₁ × N₂` Brillouin-zone Riemann sum approximating `H_R(k)` (`main.tex:563`). -/
def discreteTruncatedHamiltonian {n : ℕ} (N₁ N₂ : ℕ)
    (H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (R : ℝ) (k : Fin 2 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((1 / ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) •
    ∑ m : Fin N₁ × Fin N₂, ∑ r ∈ hoppingBox R,
      Complex.exp (-Complex.I *
        (((2 * Real.pi * (m.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ) * (r.1 : ℂ) +
          ((2 * Real.pi * (m.2 : ℝ) / (N₂ : ℝ) : ℝ) : ℂ) * (r.2 : ℂ))) •
        H ![k 0 - 2 * Real.pi * (m.1 : ℝ) / (N₁ : ℝ),
            k 1 - 2 * Real.pi * (m.2 : ℝ) / (N₂ : ℝ)]

theorem discreteTruncatedHamiltonian_def {n N₁ N₂ : ℕ} :
    discreteTruncatedHamiltonian (n := n) N₁ N₂ = fun H R k ↦
      ((1 / ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) •
        ∑ m : Fin N₁ × Fin N₂, ∑ r ∈ hoppingBox R,
          Complex.exp (-Complex.I *
            (((2 * Real.pi * (m.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ) * (r.1 : ℂ) +
              ((2 * Real.pi * (m.2 : ℝ) / (N₂ : ℝ) : ℝ) : ℂ) * (r.2 : ℂ))) •
            H ![k 0 - 2 * Real.pi * (m.1 : ℝ) / (N₁ : ℝ),
                k 1 - 2 * Real.pi * (m.2 : ℝ) / (N₂ : ℝ)] := by
  unfold discreteTruncatedHamiltonian; rfl

@[simp] theorem discreteTruncatedHamiltonian_apply {n : ℕ} (N₁ N₂ : ℕ)
    (H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (R : ℝ) (k : Fin 2 → ℝ) :
    discreteTruncatedHamiltonian N₁ N₂ H R k =
      ((1 / ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) •
        ∑ m : Fin N₁ × Fin N₂, ∑ r ∈ hoppingBox R,
          Complex.exp (-Complex.I *
            (((2 * Real.pi * (m.1 : ℝ) / (N₁ : ℝ) : ℝ) : ℂ) * (r.1 : ℂ) +
              ((2 * Real.pi * (m.2 : ℝ) / (N₂ : ℝ) : ℝ) : ℂ) * (r.2 : ℂ))) •
            H ![k 0 - 2 * Real.pi * (m.1 : ℝ) / (N₁ : ℝ),
                k 1 - 2 * Real.pi * (m.2 : ℝ) / (N₂ : ℝ)] := by
  unfold discreteTruncatedHamiltonian; rfl

/-- Kernel form of `discreteTruncatedHamiltonian N₁ N₂ H R k`. -/
theorem discreteTruncatedHamiltonian_eq_sum_truncationKernel {n : ℕ} (N₁ N₂ : ℕ)
    (H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (R : ℝ) (k : Fin 2 → ℝ) :
    discreteTruncatedHamiltonian N₁ N₂ H R k =
      ((1 / ((N₁ : ℝ) * (N₂ : ℝ)) : ℝ) : ℂ) •
        ∑ m : Fin N₁ × Fin N₂,
          truncationKernel R
            ![2 * Real.pi * (m.1 : ℝ) / (N₁ : ℝ), 2 * Real.pi * (m.2 : ℝ) / (N₂ : ℝ)] •
            H ![k 0 - 2 * Real.pi * (m.1 : ℝ) / (N₁ : ℝ),
                k 1 - 2 * Real.pi * (m.2 : ℝ) / (N₂ : ℝ)] := by
  rw [discreteTruncatedHamiltonian_apply]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [truncationKernel_apply, Finset.sum_smul]; simp

/-- `discreteTruncatedHamiltonian N₁ N₂ H R k` is Hermitian whenever `H` is pointwise Hermitian. -/
theorem discreteTruncatedHamiltonian_isHermitian {n : ℕ} (N₁ N₂ : ℕ)
    {H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hH : ∀ q, (H q).IsHermitian)
    (R : ℝ) (k : Fin 2 → ℝ) :
    (discreteTruncatedHamiltonian N₁ N₂ H R k).IsHermitian := by
  rw [discreteTruncatedHamiltonian_eq_sum_truncationKernel, Matrix.IsHermitian,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.conjTranspose_smul, (hH _).eq, star_truncationKernel]

/-! ### 3. Convergence of the Range-`R` Truncated Hamiltonian as `R → ∞` -/

private def matEntryCLM (n : ℕ) (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun M ↦ by
      rw [one_mul]
      exact le_trans (norm_le_pi_norm (M a) b) (norm_le_pi_norm M a))

private lemma h2pi_pos : (0 : ℝ) < 0 + 2 * Real.pi :=
  lt_add_of_pos_right 0 Real.two_pi_pos

private def partial1 (f : (Fin 2 → ℝ) → ℂ) (q : Fin 2 → ℝ) : ℂ :=
  fderiv ℝ f q ![1, 0]

private def partial2 (f : (Fin 2 → ℝ) → ℂ) (q : Fin 2 → ℝ) : ℂ :=
  fderiv ℝ f q ![0, 1]

private lemma cont_vec2 : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) :=
  continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

private lemma cont_vec2_const_fst (x : ℝ) : Continuous (fun y : ℝ ↦ (![x, y] : Fin 2 → ℝ)) :=
  cont_vec2.comp (continuous_const.prodMk continuous_id)

private lemma cont_vec2_const_snd (y : ℝ) : Continuous (fun x : ℝ ↦ (![x, y] : Fin 2 → ℝ)) :=
  cont_vec2.comp (continuous_id.prodMk continuous_const)

private lemma hasDerivAt_comp_fst {f : (Fin 2 → ℝ) → ℂ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t ↦ f ![t, y]) (partial1 f ![x, y]) x := by
  have hvec : HasDerivAt (fun t : ℝ ↦ (![t, y] : Fin 2 → ℝ)) ![1, 0] x := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · convert hasDerivAt_id' x <;> rfl
    · convert hasDerivAt_const x y <;> rfl
  exact (hf ![x, y]).hasFDerivAt.comp_hasDerivAt x hvec

private lemma hasDerivAt_comp_snd {f : (Fin 2 → ℝ) → ℂ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t ↦ f ![x, t]) (partial2 f ![x, y]) y := by
  have hvec : HasDerivAt (fun t : ℝ ↦ (![x, t] : Fin 2 → ℝ)) ![0, 1] y := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · convert hasDerivAt_const y x <;> rfl
    · convert hasDerivAt_id' y <;> rfl
  exact (hf ![x, y]).hasFDerivAt.comp_hasDerivAt y hvec

private lemma contDiff_partial {f : (Fin 2 → ℝ) → ℂ} {k : ℕ}
    (hf : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f) (v : Fin 2 → ℝ) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun q ↦ fderiv ℝ f q v) :=
  (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma periodic_partial {f : (Fin 2 → ℝ) → ℂ}
    (hf : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = f q)
    (v : Fin 2 → ℝ) :
    ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      fderiv ℝ f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) v =
        fderiv ℝ f q v := by
  intro q m₁ m₂
  let c : Fin 2 → ℝ := fun i ↦ 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)
  have hshift : (fun p ↦ f (p + c)) = f := funext fun p ↦ hf p m₁ m₂
  have hfd : fderiv ℝ f (q + c) = fderiv ℝ f q := by
    rw [← fderiv_comp_add_right c, hshift]
  exact congrArg (fun L ↦ L v) hfd

private lemma fourier_two_pi_coe (m : ℤ) (x : ℝ) :
    fourier m (x : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * ((x : ℂ) * (m : ℂ))) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

private lemma fourierCoeffOn_two_pi_eq (g : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn h2pi_pos g m =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((x : ℂ) * (m : ℂ))) * g x := by
  rw [fourierCoeffOn_eq_integral]
  simp only [zero_add, sub_zero, Complex.real_smul, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply]
  congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  simp only [zero_add, sub_zero, Int.cast_neg]
  push_cast
  field_simp [hpi]

private lemma fourierCoeffOn_two_pi_deriv {g g' : ℝ → ℂ} {m : ℤ} (hm : m ≠ 0)
    (hg_per : g (0 + 2 * Real.pi) = g 0) (hg_deriv : ∀ x, HasDerivAt g (g' x) x)
    (hg'_cont : Continuous g') :
    fourierCoeffOn h2pi_pos g m =
      (1 / (Complex.I * (m : ℂ))) * fourierCoeffOn h2pi_pos g' m := by
  have h := fourierCoeffOn_of_hasDerivAt h2pi_pos hm (fun x _ ↦ hg_deriv x)
    (hg'_cont.intervalIntegrable _ _)
  rw [hg_per, sub_self, mul_zero, zero_sub] at h
  rw [h]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  simp only [zero_add]
  push_cast
  simp only [sub_zero]
  field_simp [hpi, hmC, hI]

private lemma norm_fourierCoeffOn_two_pi_le {g : ℝ → ℂ} {M : ℝ}
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖g x‖ ≤ M) (m : ℤ) :
    ‖fourierCoeffOn h2pi_pos g m‖ ≤ M := by
  rw [fourierCoeffOn_two_pi_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle : ‖∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * ((x : ℂ) * (m : ℂ))) * g x‖ ≤ M * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hx
    rw [norm_mul]
    have hexp : ‖Complex.exp (-Complex.I * ((x : ℂ) * (m : ℂ)))‖ = 1 := by
      have harg : -Complex.I * ((x : ℂ) * (m : ℂ)) = ((-(x * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
    exact hg x ⟨hx.1.le, hx.2⟩
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
  calc (1 / (2 * Real.pi)) * ‖∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((x : ℂ) * (m : ℂ))) * g x‖
      ≤ (1 / (2 * Real.pi)) * (M * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = M := by field_simp [Real.two_pi_pos.ne']

private def coeff2D (f : (Fin 2 → ℝ) → ℂ) (m₁ m₂ : ℤ) : ℂ :=
  fourierCoeffOn h2pi_pos (fun x ↦ fourierCoeffOn h2pi_pos (fun y ↦ f ![x, y]) m₂) m₁

private lemma coeff2D_eq_integral (f : (Fin 2 → ℝ) → ℂ) (m₁ m₂ : ℤ) :
    coeff2D f m₁ m₂ =
      ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((x : ℂ) * (m₁ : ℂ) + (y : ℂ) * (m₂ : ℂ))) * f ![x, y] := by
  rw [coeff2D, fourierCoeffOn_two_pi_eq]
  simp_rw [fourierCoeffOn_two_pi_eq]
  have hpull (x : ℝ) :
      Complex.exp (-Complex.I * ((x : ℂ) * (m₁ : ℂ))) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * ((y : ℂ) * (m₂ : ℂ))) * f ![x, y]) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * ((x : ℂ) * (m₁ : ℂ) + (y : ℂ) * (m₂ : ℂ))) * f ![x, y] := by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [hpull, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1; push_cast; ring

private lemma cont_exp_linear (c : ℂ) (m₁ m₂ : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦
      Complex.exp (c * ((p.1 : ℂ) * (m₁ : ℂ) + (p.2 : ℂ) * (m₂ : ℂ)))) :=
  Complex.continuous_exp.comp
    (continuous_const.mul
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))

private lemma coeff2D_swap {f : (Fin 2 → ℝ) → ℂ} (hf : Continuous f) (m₁ m₂ : ℤ) :
    coeff2D f m₁ m₂ =
      fourierCoeffOn h2pi_pos (fun y ↦ fourierCoeffOn h2pi_pos (fun x ↦ f ![x, y]) m₁) m₂ := by
  let g (x y : ℝ) : ℂ :=
    Complex.exp (-Complex.I * ((x : ℂ) * (m₁ : ℂ) + (y : ℂ) * (m₂ : ℂ))) * f ![x, y]
  have hg_cont : Continuous (Function.uncurry g) :=
    (cont_exp_linear (-Complex.I) m₁ m₂).mul (hf.comp cont_vec2)
  have hμ : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hg_int : MeasureTheory.Integrable (Function.uncurry g)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
    refine MeasureTheory.Integrable.of_bound hg_cont.aestronglyMeasurable C ?_
    rw [MeasureTheory.Measure.prod_restrict]
    refine (MeasureTheory.ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp ↦ ?_
    exact hC p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
  have hswap :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), g x y) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), g x y := by
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact MeasureTheory.integral_integral_swap hg_int
  rw [coeff2D_eq_integral, hswap, fourierCoeffOn_two_pi_eq]
  simp_rw [fourierCoeffOn_two_pi_eq]
  have hpull (y : ℝ) :
      Complex.exp (-Complex.I * ((y : ℂ) * (m₂ : ℂ))) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * ((x : ℂ) * (m₁ : ℂ))) * f ![x, y]) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), g x y := by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [g, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [hpull, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1; push_cast; ring

private lemma norm_coeff2D_le {f : (Fin 2 → ℝ) → ℂ} {M : ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖f ![x, y]‖ ≤ M) (m₁ m₂ : ℤ) :
    ‖coeff2D f m₁ m₂‖ ≤ M :=
  norm_fourierCoeffOn_two_pi_le
    (fun x hx ↦ norm_fourierCoeffOn_two_pi_le (fun y hy ↦ hf x hx y hy) m₂) m₁

private lemma coeff2D_partial2 {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ (1 : WithTop ℕ∞) f)
    (hf_per : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = f q)
    (m₁ : ℤ) {m₂ : ℤ} (hm₂ : m₂ ≠ 0) :
    coeff2D f m₁ m₂ = (1 / (Complex.I * (m₂ : ℂ))) * coeff2D (partial2 f) m₁ m₂ := by
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
  have hp2_cont : Continuous (partial2 f) :=
    (contDiff_partial (k := 0) (hf_cd.of_le (by norm_num)) ![0, 1]).continuous
  have hinner (x : ℝ) :
      fourierCoeffOn h2pi_pos (fun y ↦ f ![x, y]) m₂ =
        (1 / (Complex.I * (m₂ : ℂ))) * fourierCoeffOn h2pi_pos (fun y ↦ partial2 f ![x, y]) m₂ := by
    refine fourierCoeffOn_two_pi_deriv hm₂ ?_ (fun y ↦ hasDerivAt_comp_snd hf_diff x y)
      (hp2_cont.comp (cont_vec2_const_fst x))
    convert hf_per ![x, 0] 0 1 using 2; ext i; fin_cases i <;> simp
  unfold coeff2D
  simp_rw [hinner]
  exact fourierCoeffOn.const_mul _ _ m₁ h2pi_pos

private lemma coeff2D_partial1 {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ (1 : WithTop ℕ∞) f)
    (hf_per : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = f q)
    {m₁ : ℤ} (hm₁ : m₁ ≠ 0) (m₂ : ℤ) :
    coeff2D f m₁ m₂ = (1 / (Complex.I * (m₁ : ℂ))) * coeff2D (partial1 f) m₁ m₂ := by
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
  have hp1_cont : Continuous (partial1 f) :=
    (contDiff_partial (k := 0) (hf_cd.of_le (by norm_num)) ![1, 0]).continuous
  rw [coeff2D_swap hf_cd.continuous, coeff2D_swap hp1_cont]
  have hinner (y : ℝ) :
      fourierCoeffOn h2pi_pos (fun x ↦ f ![x, y]) m₁ =
        (1 / (Complex.I * (m₁ : ℂ))) * fourierCoeffOn h2pi_pos (fun x ↦ partial1 f ![x, y]) m₁ := by
    refine fourierCoeffOn_two_pi_deriv hm₁ ?_ (fun x ↦ hasDerivAt_comp_fst hf_diff x y)
      (hp1_cont.comp (cont_vec2_const_snd y))
    convert hf_per ![0, y] 1 0 using 2; ext i; fin_cases i <;> simp
  simp_rw [hinner]
  exact fourierCoeffOn.const_mul _ _ m₂ h2pi_pos

private def invSqWeight (m : ℤ) : ℝ :=
  if m = 0 then 1 else 1 / (m : ℝ) ^ 2

private lemma invSqWeight_nonneg (m : ℤ) : 0 ≤ invSqWeight m := by
  unfold invSqWeight; split_ifs <;> positivity

private lemma summable_invSqWeight : Summable invSqWeight := by
  have h1 : Summable (fun m : ℤ ↦ 1 / (m : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  refine h1.congr_cofinite ?_
  have hne : ∀ᶠ m : ℤ in Filter.cofinite, m ≠ 0 :=
    Filter.eventually_cofinite.mpr (by simp)
  filter_upwards [hne] with m hm0
  simp [invSqWeight, hm0]

private lemma liftIco_periodic {T : ℝ} [hT : Fact (0 < T)] {g : ℝ → ℂ}
    (hg : Function.Periodic g T) (x : ℝ) :
    AddCircle.liftIco T 0 g (x : AddCircle T) = g x := by
  let k : ℤ := ⌊x / T⌋
  let x' : ℝ := x - (k : ℝ) * T
  have hx'_mem : x' ∈ Set.Ico (0 : ℝ) (0 + T) := by
    rw [zero_add]
    have h1 : (k : ℝ) ≤ x / T := Int.floor_le _
    have h2 : x / T < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hpos : (0 : ℝ) < T := hT.out
    constructor
    · have := (le_div_iff₀ hpos).mp h1; linarith
    · have := (div_lt_iff₀ hpos).mp h2; linarith
  have hcoe : (x : AddCircle T) = (x' : AddCircle T) := by
    have hsub : x = x' + k • T := by simp only [x', zsmul_eq_mul]; ring
    have hzero : ((k • T : ℝ) : AddCircle T) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨k, rfl⟩
    conv_lhs => rw [hsub]
    rw [QuotientAddGroup.mk_add, hzero, add_zero]
  have hval : g x' = g x := by
    have hsub : x = x' + (k : ℝ) * T := by simp only [x']; ring
    conv_rhs => rw [hsub]
    exact (hg.int_mul k x').symm
  rw [hcoe, AddCircle.liftIco_coe_apply hx'_mem, hval]

private lemma hasSum_fourier_periodic {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hsum : Summable (fun m : ℤ ↦ fourierCoeffOn h2pi_pos g m)) (x : ℝ) :
    HasSum (fun m : ℤ ↦ fourierCoeffOn h2pi_pos g m * fourier m (x : AddCircle (2 * Real.pi)))
      (g x) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) 0 g,
      AddCircle.liftIco_continuous (by simpa using (hg_per 0).symm) hg_cont.continuousOn⟩
  have hcoeff : ∀ m, fourierCoeff G m = fourierCoeffOn h2pi_pos g m :=
    fun m ↦ fourierCoeff_liftIco_eq g m
  have hpt := has_pointwise_sum_fourier_series_of_summable (f := G)
    (by simpa only [show fourierCoeff G = _ from funext hcoeff] using hsum)
    (x : AddCircle (2 * Real.pi))
  have hpt' : HasSum
      (fun m : ℤ ↦ fourierCoeff G m * fourier m (x : AddCircle (2 * Real.pi)))
      (G (x : AddCircle (2 * Real.pi))) := by
    simpa only [smul_eq_mul] using hpt
  have hGx : G (x : AddCircle (2 * Real.pi)) = g x := liftIco_periodic hg_per x
  simpa only [hcoeff, hGx] using hpt'

private lemma exists_bound_on_box {f : (Fin 2 → ℝ) → ℂ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖f ![x, y]‖ ≤ M := by
  have hK : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.comp cont_vec2).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx y hy ↦ (hC (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)⟩

private lemma norm_inv_I_mul_int (m : ℤ) :
    ‖(1 : ℂ) / (Complex.I * (m : ℂ))‖ = 1 / |(m : ℝ)| := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]

private lemma norm_coeff2D_decay_of_contDiff4 {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ 4 f)
    (hf_per : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = f q) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ m₁ m₂ : ℤ, ‖coeff2D f m₁ m₂‖ ≤ M * (invSqWeight m₁ * invSqWeight m₂)) ∧
      (∀ (x : ℝ) (m₂ : ℤ),
        ‖fourierCoeffOn h2pi_pos (fun y ↦ f ![x, y]) m₂‖ ≤ M * invSqWeight m₂) := by
  have hcd3_1 : ContDiff ℝ (3 : WithTop ℕ∞) (partial1 f) :=
    contDiff_partial (k := 3) (hf_cd.of_le (by norm_num)) ![1, 0]
  have hcd2_11 : ContDiff ℝ (2 : WithTop ℕ∞) (partial1 (partial1 f)) :=
    contDiff_partial (k := 2) (hcd3_1.of_le (by norm_num)) ![1, 0]
  have hcd3_2 : ContDiff ℝ (3 : WithTop ℕ∞) (partial2 f) :=
    contDiff_partial (k := 3) (hf_cd.of_le (by norm_num)) ![0, 1]
  have hcd2_22 : ContDiff ℝ (2 : WithTop ℕ∞) (partial2 (partial2 f)) :=
    contDiff_partial (k := 2) (hcd3_2.of_le (by norm_num)) ![0, 1]
  have hcd1_122 : ContDiff ℝ (1 : WithTop ℕ∞) (partial1 (partial2 (partial2 f))) :=
    contDiff_partial (k := 1) (hcd2_22.of_le (by norm_num)) ![1, 0]
  have hcd0_1122 : ContDiff ℝ (0 : WithTop ℕ∞) (partial1 (partial1 (partial2 (partial2 f)))) :=
    contDiff_partial (k := 0) (hcd1_122.of_le (by norm_num)) ![1, 0]
  have hper1 : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      partial1 f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) =
        partial1 f q := periodic_partial hf_per ![1, 0]
  have hper2 : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      partial2 f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) =
        partial2 f q := periodic_partial hf_per ![0, 1]
  have hper22 : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      partial2 (partial2 f) (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) =
        partial2 (partial2 f) q := periodic_partial hper2 ![0, 1]
  have hper122 : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      partial1 (partial2 (partial2 f))
        (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) =
        partial1 (partial2 (partial2 f)) q := periodic_partial hper22 ![1, 0]
  obtain ⟨M₀, hM₀, hb₀⟩ := exists_bound_on_box hf_cd.continuous
  obtain ⟨M₁, _, hb₁⟩ := exists_bound_on_box hcd2_11.continuous
  obtain ⟨M₂, _, hb₂⟩ := exists_bound_on_box hcd2_22.continuous
  obtain ⟨M₁₂, _, hb₁₂⟩ := exists_bound_on_box hcd0_1122.continuous
  let M : ℝ := max M₀ (max M₁ (max M₂ M₁₂))
  have hM : 0 ≤ M := le_trans hM₀ (le_max_left _ _)
  have hb₀' : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖f ![x, y]‖ ≤ M := fun x hx y hy ↦ (hb₀ x hx y hy).trans (le_max_left _ _)
  have hb₁' : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖partial1 (partial1 f) ![x, y]‖ ≤ M :=
    fun x hx y hy ↦ (hb₁ x hx y hy).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hb₂' : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖partial2 (partial2 f) ![x, y]‖ ≤ M :=
    fun x hx y hy ↦ (hb₂ x hx y hy).trans
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hb₁₂' : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖partial1 (partial1 (partial2 (partial2 f))) ![x, y]‖ ≤ M :=
    fun x hx y hy ↦ (hb₁₂ x hx y hy).trans
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  refine ⟨M, hM, ?_, ?_⟩
  · intro m₁ m₂
    by_cases hm₁ : m₁ = 0 <;> by_cases hm₂ : m₂ = 0
    · simp only [invSqWeight, hm₁, hm₂, ↓reduceIte, mul_one]
      exact norm_coeff2D_le hb₀' 0 0
    · simp only [invSqWeight, hm₁, hm₂, ↓reduceIte, one_mul]
      rw [coeff2D_partial2 (hf_cd.of_le (by norm_num)) hf_per 0 hm₂,
        coeff2D_partial2 (hcd3_2.of_le (by norm_num)) hper2 0 hm₂,
        norm_mul, norm_mul, norm_inv_I_mul_int, ← mul_assoc, one_div_mul_one_div, ← sq, sq_abs]
      calc (1 / (m₂ : ℝ) ^ 2) * ‖coeff2D (partial2 (partial2 f)) 0 m₂‖
          ≤ (1 / (m₂ : ℝ) ^ 2) * M :=
            mul_le_mul_of_nonneg_left (norm_coeff2D_le hb₂' 0 m₂) (by positivity)
        _ = M * (1 / (m₂ : ℝ) ^ 2) := mul_comm _ _
    · simp only [invSqWeight, hm₁, hm₂, ↓reduceIte, mul_one]
      rw [coeff2D_partial1 (hf_cd.of_le (by norm_num)) hf_per hm₁ 0,
        coeff2D_partial1 (hcd3_1.of_le (by norm_num)) hper1 hm₁ 0,
        norm_mul, norm_mul, norm_inv_I_mul_int, ← mul_assoc, one_div_mul_one_div, ← sq, sq_abs]
      calc (1 / (m₁ : ℝ) ^ 2) * ‖coeff2D (partial1 (partial1 f)) m₁ 0‖
          ≤ (1 / (m₁ : ℝ) ^ 2) * M :=
            mul_le_mul_of_nonneg_left (norm_coeff2D_le hb₁' m₁ 0) (by positivity)
        _ = M * (1 / (m₁ : ℝ) ^ 2) := mul_comm _ _
    · simp only [invSqWeight, hm₁, hm₂, ↓reduceIte]
      rw [coeff2D_partial2 (hf_cd.of_le (by norm_num)) hf_per m₁ hm₂,
        coeff2D_partial2 (hcd3_2.of_le (by norm_num)) hper2 m₁ hm₂,
        coeff2D_partial1 (hcd2_22.of_le (by norm_num)) hper22 hm₁ m₂,
        coeff2D_partial1 hcd1_122 hper122 hm₁ m₂]
      simp only [norm_mul, norm_inv_I_mul_int]
      have hsq1 : (1 / |(m₁ : ℝ)|) * (1 / |(m₁ : ℝ)|) = 1 / (m₁ : ℝ) ^ 2 := by
        rw [one_div_mul_one_div, ← sq, sq_abs]
      have hsq2 : (1 / |(m₂ : ℝ)|) * (1 / |(m₂ : ℝ)|) = 1 / (m₂ : ℝ) ^ 2 := by
        rw [one_div_mul_one_div, ← sq, sq_abs]
      have hre : (1 / |(m₂ : ℝ)|) * ((1 / |(m₂ : ℝ)|) * ((1 / |(m₁ : ℝ)|) *
            ((1 / |(m₁ : ℝ)|) * ‖coeff2D (partial1 (partial1 (partial2 (partial2 f)))) m₁ m₂‖))) =
          (1 / (m₁ : ℝ) ^ 2 * (1 / (m₂ : ℝ) ^ 2)) *
            ‖coeff2D (partial1 (partial1 (partial2 (partial2 f)))) m₁ m₂‖ := by
        calc _ = ((1 / |(m₁ : ℝ)|) * (1 / |(m₁ : ℝ)|)) *
              ((1 / |(m₂ : ℝ)|) * (1 / |(m₂ : ℝ)|)) *
              ‖coeff2D (partial1 (partial1 (partial2 (partial2 f)))) m₁ m₂‖ := by ring
          _ = _ := by rw [hsq1, hsq2]
      rw [hre]
      calc (1 / (m₁ : ℝ) ^ 2 * (1 / (m₂ : ℝ) ^ 2)) *
              ‖coeff2D (partial1 (partial1 (partial2 (partial2 f)))) m₁ m₂‖
          ≤ (1 / (m₁ : ℝ) ^ 2 * (1 / (m₂ : ℝ) ^ 2)) * M :=
            mul_le_mul_of_nonneg_left (norm_coeff2D_le hb₁₂' m₁ m₂) (by positivity)
        _ = M * (1 / (m₁ : ℝ) ^ 2 * (1 / (m₂ : ℝ) ^ 2)) := mul_comm _ _
  · intro x m₂
    let x₀ : ℝ := x - (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
    have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (⌊x / (2 * Real.pi)⌋ : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
      have h2 : x / (2 * Real.pi) < (⌊x / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      constructor
      · have := (le_div_iff₀ hpos).mp h1; linarith
      · have := (div_lt_iff₀ hpos).mp h2; linarith
    have hshift_eq (g : (Fin 2 → ℝ) → ℂ)
        (hg_per : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
          g (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = g q)
        (y : ℝ) : g ![x, y] = g ![x₀, y] := by
      convert hg_per ![x₀, y] ⌊x / (2 * Real.pi)⌋ 0 using 2
      ext i; fin_cases i
      · simp [x₀]; ring
      · simp
    by_cases hm₂ : m₂ = 0
    · simp only [invSqWeight, hm₂, ↓reduceIte, mul_one]
      refine norm_fourierCoeffOn_two_pi_le (fun y hy ↦ ?_) 0
      rw [hshift_eq f hf_per y]; exact hb₀' x₀ hx₀_mem y hy
    · simp only [invSqWeight, hm₂, ↓reduceIte]
      have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
      have hp2_diff : Differentiable ℝ (partial2 f) := hcd3_2.differentiable (by norm_num)
      have h1 := fourierCoeffOn_two_pi_deriv (g := fun y ↦ f ![x, y]) hm₂
        (by convert hf_per ![x, 0] 0 1 using 2; ext i; fin_cases i <;> simp)
        (fun y ↦ hasDerivAt_comp_snd hf_diff x y)
        (hcd3_2.continuous.comp (cont_vec2_const_fst x))
      have h2 := fourierCoeffOn_two_pi_deriv (g := fun y ↦ partial2 f ![x, y]) hm₂
        (by convert hper2 ![x, 0] 0 1 using 2; ext i; fin_cases i <;> simp)
        (fun y ↦ hasDerivAt_comp_snd hp2_diff x y)
        (hcd2_22.continuous.comp (cont_vec2_const_fst x))
      rw [h1, h2, norm_mul, norm_mul, norm_inv_I_mul_int, ← mul_assoc, one_div_mul_one_div,
        ← sq, sq_abs]
      have hbd : ‖fourierCoeffOn h2pi_pos (fun y ↦ partial2 (partial2 f) ![x, y]) m₂‖ ≤ M :=
        norm_fourierCoeffOn_two_pi_le (fun y hy ↦ by
          rw [hshift_eq (partial2 (partial2 f)) hper22 y]; exact hb₂' x₀ hx₀_mem y hy) m₂
      calc (1 / (m₂ : ℝ) ^ 2) *
              ‖fourierCoeffOn h2pi_pos (fun y ↦ partial2 (partial2 f) ![x, y]) m₂‖
          ≤ (1 / (m₂ : ℝ) ^ 2) * M := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = M * (1 / (m₂ : ℝ) ^ 2) := mul_comm _ _

private lemma hasSum_coeff2D_of_contDiff4 {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ 4 f)
    (hf_per : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = f q)
    (k : Fin 2 → ℝ) :
    HasSum
      (fun m : ℤ × ℤ ↦
        coeff2D f m.1 m.2 * fourier m.1 (k 0 : AddCircle (2 * Real.pi)) *
          fourier m.2 (k 1 : AddCircle (2 * Real.pi)))
      (f k) := by
  obtain ⟨M, _, hbound, hbound2⟩ := norm_coeff2D_decay_of_contDiff4 hf_cd hf_per
  let F : ℤ × ℤ → ℂ := fun m ↦
    coeff2D f m.1 m.2 * fourier m.1 (k 0 : AddCircle (2 * Real.pi)) *
      fourier m.2 (k 1 : AddCircle (2 * Real.pi))
  have hnorm_fourier (m : ℤ) (t : ℝ) : ‖fourier m (t : AddCircle (2 * Real.pi))‖ = 1 := by
    rw [fourier_two_pi_coe]
    have harg : Complex.I * ((t : ℂ) * (m : ℂ)) = ((t * (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded
      ((summable_invSqWeight.mul_of_nonneg summable_invSqWeight invSqWeight_nonneg
        invSqWeight_nonneg).mul_left M) fun m ↦ ?_
    simp only [F, norm_mul, hnorm_fourier, mul_one]
    exact hbound m.1 m.2
  have htsum_eq : ∑' m : ℤ × ℤ, F m = f k := by
    have hF_swap : Summable (fun m : ℤ × ℤ ↦ F m.swap) := hF_sum.prod_symm
    have hswap : (∑' m : ℤ × ℤ, F m) = ∑' m₂ : ℤ, ∑' m₁ : ℤ, F (m₁, m₂) := by
      rw [← (Equiv.prodComm ℤ ℤ).tsum_eq F]
      exact hF_swap.tsum_prod
    rw [hswap]
    have hinner (m₂ : ℤ) :
        (∑' m₁ : ℤ, F (m₁, m₂)) =
          fourierCoeffOn h2pi_pos (fun y ↦ f ![k 0, y]) m₂ *
            fourier m₂ (k 1 : AddCircle (2 * Real.pi)) := by
      simp only [F, tsum_mul_right]
      congr 1
      have hg_cont : Continuous (fun x ↦ fourierCoeffOn h2pi_pos (fun y ↦ f ![x, y]) m₂) := by
        simp_rw [fourierCoeffOn_two_pi_eq]
        refine continuous_const.mul ?_
        refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0
          (2 * Real.pi)
        have hexp : Continuous (fun p : ℝ × ℝ ↦
            Complex.exp (-Complex.I * ((p.2 : ℂ) * (m₂ : ℂ)))) :=
          Complex.continuous_exp.comp
            (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_snd).mul
              continuous_const))
        exact hexp.mul (hf_cd.continuous.comp cont_vec2)
      have hg_per : Function.Periodic
          (fun x ↦ fourierCoeffOn h2pi_pos (fun y ↦ f ![x, y]) m₂) (2 * Real.pi) := fun x ↦ by
        simp_rw [fourierCoeffOn_two_pi_eq]
        congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
        congr 1; convert hf_per ![x, y] 1 0 using 2; ext i; fin_cases i <;> simp
      have hsum1 : Summable (fun m₁ : ℤ ↦ coeff2D f m₁ m₂) :=
        Summable.of_norm_bounded (summable_invSqWeight.mul_left (M * invSqWeight m₂)) fun m₁ ↦ by
          calc ‖coeff2D f m₁ m₂‖ ≤ M * (invSqWeight m₁ * invSqWeight m₂) := hbound m₁ m₂
            _ = M * invSqWeight m₂ * invSqWeight m₁ := by ring
      exact (hasSum_fourier_periodic hg_cont hg_per hsum1 (k 0)).tsum_eq
    simp_rw [hinner]
    have hkx_cont : Continuous (fun y ↦ f ![k 0, y]) :=
      hf_cd.continuous.comp (cont_vec2_const_fst (k 0))
    have hkx_per : Function.Periodic (fun y ↦ f ![k 0, y]) (2 * Real.pi) := fun y ↦ by
      convert hf_per ![k 0, y] 0 1 using 2; ext i; fin_cases i <;> simp
    have hsum2 : Summable (fun m₂ : ℤ ↦ fourierCoeffOn h2pi_pos (fun y ↦ f ![k 0, y]) m₂) :=
      Summable.of_norm_bounded (summable_invSqWeight.mul_left M) (hbound2 (k 0))
    have hfk := (hasSum_fourier_periodic hkx_cont hkx_per hsum2 (k 1)).tsum_eq
    have hvec : ![k 0, k 1] = k := by ext i; fin_cases i <;> rfl
    rwa [hvec] at hfk
  rw [← htsum_eq]
  exact hF_sum.hasSum

private lemma tendsto_hoppingBox_atTop :
    Filter.Tendsto hoppingBox Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro s
  let B : ℕ := s.sup (fun r : ℤ × ℤ ↦ max r.1.natAbs r.2.natAbs)
  refine Filter.eventually_atTop.mpr ⟨(B : ℝ), fun R hR r hr ↦ ?_⟩
  have hBR : (B : ℤ) ≤ ⌊R⌋ := Int.le_floor.mpr (by exact_mod_cast hR)
  have hrmax : max r.1.natAbs r.2.natAbs ≤ B :=
    Finset.le_sup (f := fun r : ℤ × ℤ ↦ max r.1.natAbs r.2.natAbs) hr
  have hr1 : |r.1| ≤ ⌊R⌋ := by
    have h1 : (r.1.natAbs : ℤ) ≤ (B : ℤ) :=
      Int.ofNat_le.mpr ((le_max_left _ _).trans hrmax)
    simpa only [Int.natCast_natAbs] using h1.trans hBR
  have hr2 : |r.2| ≤ ⌊R⌋ := by
    have h2 : (r.2.natAbs : ℤ) ≤ (B : ℤ) :=
      Int.ofNat_le.mpr ((le_max_right _ _).trans hrmax)
    simpa only [Int.natCast_natAbs] using h2.trans hBR
  rw [mem_hoppingBox_iff]
  exact ⟨(abs_le.mp hr1).1, (abs_le.mp hr1).2, (abs_le.mp hr2).1, (abs_le.mp hr2).2⟩

private lemma intervalIntegral_double_matrix_apply {n : ℕ}
    (F : ℝ → ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hF : Continuous (Function.uncurry F)) (a b : Fin n) (x y : ℝ) :
    (∫ u in x..y, ∫ v in x..y, F u v) a b = ∫ u in x..y, ∫ v in x..y, F u v a b := by
  have houter := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hF x y).intervalIntegrable (μ := MeasureTheory.volume) x y
  calc (∫ u in x..y, ∫ v in x..y, F u v) a b
      = matEntryCLM n a b (∫ u in x..y, ∫ v in x..y, F u v) := rfl
    _ = ∫ u in x..y, matEntryCLM n a b (∫ v in x..y, F u v) :=
        ((matEntryCLM n a b).intervalIntegral_comp_comm houter).symm
    _ = ∫ u in x..y, ∫ v in x..y, F u v a b := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hinner : Continuous (fun v ↦ F u v) := hF.comp (continuous_const.prodMk continuous_id)
        exact ((matEntryCLM n a b).intervalIntegral_comp_comm
          (hinner.intervalIntegrable (μ := MeasureTheory.volume) x y)).symm

/-- Range-`R` Fourier convergence (`main.tex:561`): for a `C⁴` `2π`-periodic Bloch Hamiltonian `H`,
the truncated Hamiltonian `H_R(k)` converges to `H(k)` as `R → ∞`. -/
theorem tendsto_truncatedHamiltonian_atTop {n : ℕ}
    {H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hH_cd : ContDiff ℝ 4 H)
    (hH_per : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      H (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = H q)
    (k : Fin 2 → ℝ) :
    Filter.Tendsto (fun R : ℝ ↦ truncatedHamiltonian H R k) Filter.atTop (𝓝 (H k)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  let f : (Fin 2 → ℝ) → ℂ := fun q ↦ H q a b
  have hf_cd : ContDiff ℝ 4 f := (matEntryCLM n a b).contDiff.comp hH_cd
  have hf_per : ∀ (q : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      f (fun i ↦ q i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = f q :=
    fun q m₁ m₂ ↦ congrArg (fun M ↦ M a b) (hH_per q m₁ m₂)
  have hsum := hasSum_coeff2D_of_contDiff4 hf_cd hf_per k
  have hconv : Filter.Tendsto
      (fun R : ℝ ↦ ∑ m ∈ hoppingBox R,
        coeff2D f m.1 m.2 * fourier m.1 (k 0 : AddCircle (2 * Real.pi)) *
          fourier m.2 (k 1 : AddCircle (2 * Real.pi)))
      Filter.atTop (𝓝 (f k)) :=
    hsum.comp tendsto_hoppingBox_atTop
  have hHop_entry (r : ℤ × ℤ) :
      realSpaceHopping H (r.1, r.2) (0, 0) a b = coeff2D f (-r.1) (-r.2) := by
    rw [realSpaceHopping_apply, coeff2D_eq_integral]
    simp only [sub_zero, Matrix.smul_apply, smul_eq_mul]
    congr 1
    let F : ℝ → ℝ → Matrix (Fin n) (Fin n) ℂ := fun k₁ k₂ ↦
      Complex.exp (Complex.I * ((k₁ : ℂ) * (r.1 : ℂ) + (k₂ : ℂ) * (r.2 : ℂ))) • H ![k₁, k₂]
    have hF : Continuous (Function.uncurry F) :=
      (cont_exp_linear Complex.I r.1 r.2).smul (hH_cd.continuous.comp cont_vec2)
    rw [intervalIntegral_double_matrix_apply F hF a b 0 (2 * Real.pi)]
    refine intervalIntegral.integral_congr fun k₁ _ ↦ intervalIntegral.integral_congr fun k₂ _ ↦ ?_
    simp only [F, Matrix.smul_apply, smul_eq_mul, f, Int.cast_neg]
    congr 2; ring
  have heq (R : ℝ) :
      (truncatedHamiltonian H R k) a b =
        ∑ m ∈ hoppingBox R,
          coeff2D f m.1 m.2 * fourier m.1 (k 0 : AddCircle (2 * Real.pi)) *
            fourier m.2 (k 1 : AddCircle (2 * Real.pi)) := by
    rw [truncatedHamiltonian_eq_sum_realSpaceHopping hH_cd.continuous hH_per R k]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_bij (fun (r : ℤ × ℤ) _ ↦ (-r.1, -r.2)) ?_ ?_ ?_ ?_
    · intro r hr; rw [mem_hoppingBox_iff] at hr ⊢
      exact ⟨neg_le_neg hr.2.1, neg_le.mp hr.1, neg_le_neg hr.2.2.2, neg_le.mp hr.2.2.1⟩
    · intro r₁ _ r₂ _ h
      exact Prod.ext (neg_injective (Prod.mk.inj h).1) (neg_injective (Prod.mk.inj h).2)
    · intro r hr
      refine ⟨(-r.1, -r.2), ?_, by simp⟩
      rw [mem_hoppingBox_iff] at hr ⊢
      exact ⟨neg_le_neg hr.2.1, neg_le.mp hr.1, neg_le_neg hr.2.2.2, neg_le.mp hr.2.2.1⟩
    · intro r _
      rw [hHop_entry r, fourier_two_pi_coe, fourier_two_pi_coe]
      calc Complex.exp (-Complex.I * ((k 0 : ℂ) * (r.1 : ℂ) + (k 1 : ℂ) * (r.2 : ℂ))) *
              coeff2D f (-r.1) (-r.2)
          = coeff2D f (-r.1) (-r.2) *
              (Complex.exp (Complex.I * ((k 0 : ℂ) * ((-r.1 : ℤ) : ℂ))) *
                Complex.exp (Complex.I * ((k 1 : ℂ) * ((-r.2 : ℤ) : ℂ)))) := by
            rw [mul_comm, ← Complex.exp_add]; congr 2; simp only [Int.cast_neg]; ring
        _ = _ := by ring
  simpa only [heq] using hconv

/-! ### 4. Riemann-Sum Convergence of the Discrete Truncated Hamiltonian -/

private lemma integral_rect_split {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G))
    {L : ℝ} {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, G x y) =
      ∑ i : Fin N₁, ∑ j : Fin N₂,
        ∫ x in (L * (i : ℝ) / (N₁ : ℝ))..(L * ((i : ℕ) + 1 : ℝ) / (N₁ : ℝ)),
          ∫ y in (L * (j : ℝ) / (N₂ : ℝ))..(L * ((j : ℕ) + 1 : ℝ) / (N₂ : ℝ)),
            G x y := by
  let a₁ (m : ℕ) : ℝ := L * (m : ℝ) / (N₁ : ℝ)
  let a₂ (m : ℕ) : ℝ := L * (m : ℝ) / (N₂ : ℝ)
  have ha₁_0 : a₁ 0 = 0 := by simp [a₁]
  have ha₁_N : a₁ N₁ = L := by
    have hN : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁.ne'
    simp [a₁, mul_div_cancel_right₀ L hN]
  have ha₂_0 : a₂ 0 = 0 := by simp [a₂]
  have ha₂_N : a₂ N₂ = L := by
    have hN : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
    simp [a₂, mul_div_cancel_right₀ L hN]
  have houter_split :
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, G x y) =
        ∑ i ∈ Finset.range N₁, ∫ x in a₁ i..a₁ (i + 1), ∫ y in (0 : ℝ)..L, G x y := by
    have h := (intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := a₁) (n := N₁) (f := fun x ↦ ∫ y in (0 : ℝ)..L, G x y) fun i _ ↦
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := MeasureTheory.volume) hG 0 L).intervalIntegrable
          (μ := MeasureTheory.volume) _ _).symm
    rwa [ha₁_0, ha₁_N] at h
  rw [houter_split, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner_split (x : ℝ) :
      (∫ y in (0 : ℝ)..L, G x y) =
        ∑ j : Fin N₂, ∫ y in a₂ j..a₂ (j + 1), G x y := by
    rw [← ha₂_0, ← ha₂_N, Fin.sum_univ_eq_sum_range (fun j ↦ ∫ y in a₂ j..a₂ (j + 1), G x y)]
    have hGx : Continuous (fun y : ℝ ↦ G x y) := hG.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) fun j _ ↦
      hGx.intervalIntegrable (μ := MeasureTheory.volume) _ _).symm
  simp_rw [hinner_split]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [a₁, a₂, Nat.cast_add, Nat.cast_one]
  · intro j _
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hG (a₂ j) (a₂ (j + 1))).intervalIntegrable _ _

private lemma cell_riemann_error_le {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G))
    {L δ η : ℝ} (hL : 0 < L)
    (huc : ∀ p ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L,
      ∀ q ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L,
        dist p q < δ → dist (G p.1 p.2) (G q.1 q.2) < η)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hh₁ : L / (N₁ : ℝ) < δ) (hh₂ : L / (N₂ : ℝ) < δ) (i : Fin N₁) (j : Fin N₂) :
    ‖(∫ _ in (L * (i : ℝ) / (N₁ : ℝ))..(L * ((i : ℕ) + 1 : ℝ) / (N₁ : ℝ)),
        ∫ _ in (L * (j : ℝ) / (N₂ : ℝ))..(L * ((j : ℕ) + 1 : ℝ) / (N₂ : ℝ)),
          G (L * (i : ℝ) / (N₁ : ℝ)) (L * (j : ℝ) / (N₂ : ℝ))) -
      (∫ x in (L * (i : ℝ) / (N₁ : ℝ))..(L * ((i : ℕ) + 1 : ℝ) / (N₁ : ℝ)),
        ∫ y in (L * (j : ℝ) / (N₂ : ℝ))..(L * ((j : ℕ) + 1 : ℝ) / (N₂ : ℝ)),
          G x y)‖ ≤ η * (L / (N₁ : ℝ)) * (L / (N₂ : ℝ)) := by
  have hN₁R : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN₂R : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  let x₀ : ℝ := L * (i : ℝ) / (N₁ : ℝ)
  let x₁ : ℝ := L * ((i : ℕ) + 1 : ℝ) / (N₁ : ℝ)
  let y₀ : ℝ := L * (j : ℝ) / (N₂ : ℝ)
  let y₁ : ℝ := L * ((j : ℕ) + 1 : ℝ) / (N₂ : ℝ)
  have hx₀₁ : x₀ ≤ x₁ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hL.le) hN₁R.le
  have hy₀₁ : y₀ ≤ y₁ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hL.le) hN₂R.le
  have hx₁_le : x₁ ≤ L :=
    (div_le_iff₀ hN₁R).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) hL.le)
  have hy₁_le : y₁ ≤ L :=
    (div_le_iff₀ hN₂R).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt) hL.le)
  have hx₀_nonneg : 0 ≤ x₀ := by positivity
  have hy₀_nonneg : 0 ≤ y₀ := by positivity
  have hsub :
      (∫ _ in x₀..x₁, ∫ _ in y₀..y₁, G x₀ y₀) - (∫ x in x₀..x₁, ∫ y in y₀..y₁, G x y) =
        ∫ x in x₀..x₁, ∫ y in y₀..y₁, (G x₀ y₀ - G x y) := by
    rw [← intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hG y₀ y₁).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hGx : Continuous (fun y : ℝ ↦ G x y) := hG.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hGx.intervalIntegrable _ _)]
  change ‖(∫ _ in x₀..x₁, ∫ _ in y₀..y₁, G x₀ y₀) - (∫ x in x₀..x₁, ∫ y in y₀..y₁, G x y)‖ ≤ _
  rw [hsub]
  have hbd_outer :
      ‖∫ x in x₀..x₁, ∫ y in y₀..y₁, (G x₀ y₀ - G x y)‖ ≤
        (η * (L / (N₂ : ℝ))) * |x₁ - x₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le hx₀₁] at hx
    have hbd_inner : ‖∫ y in y₀..y₁, (G x₀ y₀ - G x y)‖ ≤ η * |y₁ - y₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [Set.uIoc_of_le hy₀₁] at hy
      have hmem1 : (x₀, y₀) ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L :=
        ⟨⟨hx₀_nonneg, hx₀₁.trans hx₁_le⟩, ⟨hy₀_nonneg, hy₀₁.trans hy₁_le⟩⟩
      have hmem2 : (x, y) ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L :=
        ⟨⟨hx₀_nonneg.trans hx.1.le, hx.2.trans hx₁_le⟩,
          ⟨hy₀_nonneg.trans hy.1.le, hy.2.trans hy₁_le⟩⟩
      have hdist : dist (x₀, y₀) (x, y) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.le), neg_sub]
          have hdx : x₁ - x₀ = L / (N₁ : ℝ) := by simp only [x₀, x₁]; ring
          linarith [hx.2]
        · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1.le), neg_sub]
          have hdy : y₁ - y₀ = L / (N₂ : ℝ) := by simp only [y₀, y₁]; ring
          linarith [hy.2]
      exact le_of_lt (by simpa only [dist_eq_norm] using huc (x₀, y₀) hmem1 (x, y) hmem2 hdist)
    have hdy : |y₁ - y₀| = L / (N₂ : ℝ) := by
      have : y₁ - y₀ = L / (N₂ : ℝ) := by simp only [y₀, y₁]; ring
      rw [this, abs_of_pos (div_pos hL hN₂R)]
    rwa [hdy] at hbd_inner
  have hdx : |x₁ - x₀| = L / (N₁ : ℝ) := by
    have : x₁ - x₀ = L / (N₁ : ℝ) := by simp only [x₀, x₁]; ring
    rw [this, abs_of_pos (div_pos hL hN₁R)]
  rw [hdx] at hbd_outer
  exact hbd_outer.trans_eq (by ring)

private lemma cont_truncationKernel (R : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ truncationKernel R ![p.1, p.2]) := by
  have heq : (fun p : ℝ × ℝ ↦ truncationKernel R ![p.1, p.2]) =
      fun p ↦ ∑ r ∈ hoppingBox R,
        Complex.exp (-Complex.I * ((p.1 : ℂ) * (r.1 : ℂ) + (p.2 : ℂ) * (r.2 : ℂ))) := by
    ext p; simp only [truncationKernel_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  classical
  induction hoppingBox R using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert r s hr ih =>
    simp_rw [Finset.sum_insert hr]
    exact (cont_exp_linear (-Complex.I) r.1 r.2).add ih

/-- Brillouin-zone Riemann-sum convergence (`main.tex:566`): for a continuous Bloch Hamiltonian
`H`, fixed truncation range `R`, and quasimomentum `k`, the discrete `N₁ × N₂` approximation
converges to `truncatedHamiltonian H R k` as `N₁, N₂ → ∞`. -/
theorem tendsto_discreteTruncatedHamiltonian {n : ℕ}
    {H : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hH_cont : Continuous H)
    (R : ℝ) (k : Fin 2 → ℝ) :
    Filter.Tendsto (fun N : ℕ × ℕ ↦ discreteTruncatedHamiltonian N.1 N.2 H R k)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (truncatedHamiltonian H R k)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := Real.two_pi_pos
  have harg : Continuous (fun p : ℝ × ℝ ↦ (![k 0 - p.1, k 1 - p.2] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.sub continuous_fst
      · exact continuous_const.sub continuous_snd
  let Fmat : ℝ → ℝ → Matrix (Fin n) (Fin n) ℂ := fun x y ↦
    truncationKernel R ![x, y] • H (fun i ↦ k i - ![x, y] i)
  have hFmat_cont : Continuous (Function.uncurry Fmat) := by
    have hmat_cont : Continuous (fun p : ℝ × ℝ ↦
        truncationKernel R ![p.1, p.2] • H ![k 0 - p.1, k 1 - p.2]) :=
      (cont_truncationKernel R).smul (hH_cont.comp harg)
    refine hmat_cont.congr fun p ↦ ?_
    simp only [Function.uncurry, Fmat]
    congr 2; ext i; fin_cases i <;> rfl
  let G : ℝ → ℝ → ℂ := fun x y ↦ truncationKernel R ![x, y] * H ![k 0 - x, k 1 - y] a b
  have hG_cont : Continuous (Function.uncurry G) :=
    (cont_truncationKernel R).mul ((matEntryCLM n a b).continuous.comp (hH_cont.comp harg))
  have hK : IsCompact (Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hG_cont.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / δ)
  let M₀ : ℕ := max 1 N₀
  have hmem : Set.Ici M₀ ×ˢ Set.Ici M₀ ∈ (Filter.atTop ×ˢ Filter.atTop : Filter (ℕ × ℕ)) :=
    Filter.prod_mem_prod (Filter.mem_atTop M₀) (Filter.mem_atTop M₀)
  refine Filter.mem_of_superset hmem fun ⟨N₁, N₂⟩ hN ↦ ?_
  change dist ((discreteTruncatedHamiltonian N₁ N₂ H R k) a b)
    ((truncatedHamiltonian H R k) a b) < ε
  have hN₁_pos : 0 < N₁ := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N₀).trans hN.1)
  have hN₂_pos : 0 < N₂ := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N₀).trans hN.2)
  have hN₁R : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁_pos
  have hN₂R : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂_pos
  have hh₁_lt : L / (N₁ : ℝ) < δ :=
    (div_lt_iff₀ hN₁R).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp
        (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN.1))))
  have hh₂_lt : L / (N₂ : ℝ) < δ :=
    (div_lt_iff₀ hN₂R).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp
        (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN.2))))
  have htrunc_eq :
      (truncatedHamiltonian H R k) a b =
        (1 / L ^ 2 : ℝ) • ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, G x y := by
    rw [truncatedHamiltonian_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    congr 1
    rw [intervalIntegral_double_matrix_apply Fmat hFmat_cont a b 0 (2 * Real.pi)]
    refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
    have hvec : (fun i : Fin 2 ↦ k i - ![x, y] i) = ![k 0 - x, k 1 - y] := by
      ext i; fin_cases i <;> rfl
    simp only [Fmat, G, hvec, Matrix.smul_apply, smul_eq_mul]
  let cellConst (i : Fin N₁) (j : Fin N₂) : ℂ :=
    ∫ _ in (L * (i : ℝ) / (N₁ : ℝ))..(L * ((i : ℕ) + 1 : ℝ) / (N₁ : ℝ)),
      ∫ _ in (L * (j : ℝ) / (N₂ : ℝ))..(L * ((j : ℕ) + 1 : ℝ) / (N₂ : ℝ)),
        G (L * (i : ℝ) / (N₁ : ℝ)) (L * (j : ℝ) / (N₂ : ℝ))
  let cellInt (i : Fin N₁) (j : Fin N₂) : ℂ :=
    ∫ x in (L * (i : ℝ) / (N₁ : ℝ))..(L * ((i : ℕ) + 1 : ℝ) / (N₁ : ℝ)),
      ∫ y in (L * (j : ℝ) / (N₂ : ℝ))..(L * ((j : ℕ) + 1 : ℝ) / (N₂ : ℝ)),
        G x y
  have hdisc_eq :
      (discreteTruncatedHamiltonian N₁ N₂ H R k) a b =
        (1 / L ^ 2 : ℝ) • ∑ i : Fin N₁, ∑ j : Fin N₂, cellConst i j := by
    have hdisc1 :
        (discreteTruncatedHamiltonian N₁ N₂ H R k) a b =
          (1 / ((N₁ : ℝ) * (N₂ : ℝ))) •
            ∑ i : Fin N₁, ∑ j : Fin N₂,
              G (L * (i : ℝ) / (N₁ : ℝ)) (L * (j : ℝ) / (N₂ : ℝ)) := by
      rw [discreteTruncatedHamiltonian_eq_sum_truncationKernel, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul, Matrix.sum_apply, Fintype.sum_prod_type]
      congr 1
    rw [hdisc1]
    have hcell (i : Fin N₁) (j : Fin N₂) :
        cellConst i j =
          ((L / (N₁ : ℝ)) * (L / (N₂ : ℝ))) •
            G (L * (i : ℝ) / (N₁ : ℝ)) (L * (j : ℝ) / (N₂ : ℝ)) := by
      simp only [cellConst, intervalIntegral.integral_const, smul_smul]
      congr 1
      have h1 : L * ((i : ℕ) + 1 : ℝ) / (N₁ : ℝ) - L * (i : ℝ) / (N₁ : ℝ) = L / (N₁ : ℝ) := by
        ring
      have h2 : L * ((j : ℕ) + 1 : ℝ) / (N₂ : ℝ) - L * (j : ℝ) / (N₂ : ℝ) = L / (N₂ : ℝ) := by
        ring
      rw [h1, h2]
    simp_rw [hcell, ← Finset.smul_sum, smul_smul]
    congr 1
    field_simp [hL.ne', hN₁R.ne', hN₂R.ne']
  rw [dist_eq_norm, hdisc_eq, htrunc_eq, integral_rect_split hG_cont hN₁_pos hN₂_pos,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum_norm :
      ‖(∑ i : Fin N₁, ∑ j : Fin N₂, cellConst i j) -
        ∑ i : Fin N₁, ∑ j : Fin N₂, cellInt i j‖ ≤ (ε / 2) * L ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i : Fin N₁, ‖(∑ j : Fin N₂, cellConst i j) - ∑ j : Fin N₂, cellInt i j‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i : Fin N₁, ∑ j : Fin N₂, ((ε / 2) * (L / (N₁ : ℝ)) * (L / (N₂ : ℝ))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          cell_riemann_error_le hG_cont hL hδ_uc hN₁_pos hN₂_pos hh₁_lt hh₂_lt i j)
      _ = (ε / 2) * L ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN₁R.ne', hN₂R.ne']
  calc (1 / L ^ 2) * _ ≤ (1 / L ^ 2) * ((ε / 2) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = ε / 2 := by field_simp [hL.ne']
    _ < ε := half_lt_self hε

end Papers.arxiv_2107_09039
