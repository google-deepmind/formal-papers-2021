module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Michael Perlmutter, Nada
   Sissouno, Aditya Viswanathan, "Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably
   Accurate and Noise Robust Numerical Inversion of Spectrogram Measurements", arXiv:2106.02517,
   https://arxiv.org/abs/2106.02517, DOI: https://doi.org/10.1007/s00041-022-09988-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02517.DoubleAliasing
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Vandermonde
import Papers.arxiv_2106_02517.SharpWignerBound

/-!
# Wigner Deconvolution Under Compactly Supported Masks

Formalization of Section 3.2 and Appendix B (Proposition 2) of *Phase Retrieval for
$L^2([-\pi,\pi])$ via the Provably Accurate and Noise Robust Numerical Inversion of Spectrogram
Measurements* (`arXiv:2106.02517`).

## Main declarations

* `Papers.arxiv_2106_02517.vecZ_mul_circShift_conj_eq_zero_of_ne_zero`,
  `Papers.arxiv_2106_02517.wignerTransform_subsampleMatrix_measTPrime_single_aliasing_space`,
  `Papers.arxiv_2106_02517.wignerTransform_subsampleMatrix_measTPrime_single_aliasing_fourier`,
  `Papers.arxiv_2106_02517.wignerTransform_subsampleMatrix_single_aliasing_fourier_add_error`:
  single-aliasing collapse (Eqs. (27), (28)).
* `Papers.arxiv_2106_02517.mu2`, `Papers.arxiv_2106_02517.mu2_ge_of_decreasing_block`,
  `Papers.arxiv_2106_02517.exists_smooth_compact_mask_mu2_pos`: mask constant `μ₂`
  (Eq. (29)) and Proposition 2.
* `Papers.arxiv_2106_02517.compactMatB`, `Papers.arxiv_2106_02517.compactMatC`,
  `Papers.arxiv_2106_02517.compactMatD`, `Papers.arxiv_2106_02517.compactMatV`,
  `Papers.arxiv_2106_02517.partialFourierMatrix`,
  `Papers.arxiv_2106_02517.partialFourierMatrix_injective`,
  `Papers.arxiv_2106_02517.sigmaMinPartialFourier`,
  `Papers.arxiv_2106_02517.partialFourierPinv`,
  `Papers.arxiv_2106_02517.liftBand`, `Papers.arxiv_2106_02517.compactApproxMatrix`,
  `Papers.arxiv_2106_02517.compactNoiseMatrix`,
  `Papers.arxiv_2106_02517.bandRestrict_dftAutocorr_eq_compactApprox_add_compactNoise`,
  `Papers.arxiv_2106_02517.frobNorm_compactNoiseMatrix_le`,
  `Papers.arxiv_2106_02517.frobNorm_compactNoiseMatrix_le_sharp`: partial Fourier linear system,
  pseudoinverse, band lifting `Λ`, and Frobenius error bounds
  (Eqs. (32)–(36) plus the sharp order-`k` refinement).

## Source correspondence

* `arXiv_main.tex`: Sec 3.2 (Eqs. (27), (28), (29), Proposition 2, Eqs. (32)–(36)); App B.

## Formalization notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2106_02517

/-! ### 1. Single-Aliasing Collapse Under Compactly Supported Masks -/

section SingleAliasing

private lemma odd_of_dvd' {d K : ℕ} (hd : Odd d) (hK : K ∣ d) : Odd K := by
  obtain ⟨m, rfl⟩ := hK; exact (Nat.odd_mul.mp hd).1

private lemma norm_cexp_neg_two_pi_I_mul_div' (a b : ℤ) (d : ℕ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / d)‖ = 1 := by
  rw [show (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / d : ℂ) =
      ((-2 * Real.pi * (a : ℝ) * (b : ℝ) / d : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma eq_zero_of_dvd_of_abs_lt' {d : ℕ} {x : ℤ} (hdiv : (d : ℤ) ∣ x)
    (hlt : |x| < (d : ℤ)) : x = 0 := by
  obtain ⟨q, hq⟩ := hdiv
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [hq]
  · have hge : (d : ℤ) ≤ |(d : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
      exact le_mul_of_one_le_right (Int.natCast_nonneg d) (Int.one_le_abs hq0)
    rw [← hq] at hge; linarith

/-- Under `supp(m_tilde) ⊆ (-b, b)`, `K = ⌊b d / π⌋ + κ` with `K ∣ d` and `κ ≥ 2`, all nonzero
alias terms `p ∈ [d / K]_c \ {0}` vanish in the space-domain autocorrelation product for
`ω ∈ [2κ - 1]_c`. -/
theorem vecZ_mul_circShift_conj_eq_zero_of_ne_zero {m_tilde : ℝ → ℂ} {b : ℝ}
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) {d K κ : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hK_eq : K = Nat.floor (b * (d : ℝ) / Real.pi) + κ) (hκ2 : 2 ≤ κ)
    {ω : ℤ} (hω : ω ∈ centeredRange (2 * κ - 1)) {p : ℤ}
    (hp_mem : p ∈ centeredRange (d / K)) (hp0 : p ≠ 0) {r : ℤ} (_hr : r ∈ centeredRange d) :
    vecZ m_tilde d r * circShift d (ω - p * (K : ℤ)) (fun u ↦ star (vecZ m_tilde d u)) r = 0 := by
  by_contra hne
  have hzr : vecZ m_tilde d r ≠ 0 := left_ne_zero_of_mul hne
  set r' : ℤ := modCentered d (r + (ω - p * (K : ℤ)))
  have hzr' : vecZ m_tilde d r' ≠ 0 := by
    have hs : star (vecZ m_tilde d r') ≠ 0 := right_ne_zero_of_mul hne
    simpa [star_eq_zero] using hs
  set δ : ℕ := Nat.floor (b * (d : ℝ) / Real.pi)
  have hr_δ := (vecZ_mem_centeredRange_of_ne_zero hm_supp hd.pos hzr).1
  have hr'_δ := (vecZ_mem_centeredRange_of_ne_zero hm_supp hd.pos hzr').1
  rw [mem_centeredRange_iff] at hr_δ hr'_δ hω
  have h2r : |2 * r| ≤ (δ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have h2r' : |2 * r'| ≤ (δ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have h2ω : |2 * ω| ≤ 2 * (κ : ℤ) - 2 := by
    have hdiv : (2 * κ - 1) / 2 = κ - 1 := by omega
    rw [hdiv] at hω; exact abs_le.mpr ⟨by omega, by omega⟩
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (modCentered_modeq d (r + (ω - p * (K : ℤ))))
  set M : ℕ := d / K
  have hM_odd : Odd M := odd_of_dvd' hd (Nat.div_dvd_of_dvd hK)
  have hd_eq : (d : ℤ) = (K : ℤ) * (M : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hK).symm
  set N : ℤ := -(M : ℤ) * q - p
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hp_eq : p = (M : ℤ) * (-q) := by dsimp [N] at hN0; linarith
    have hq0 : -q ≠ 0 := fun hq_zero ↦ hp0 (by simp [hp_eq, hq_zero])
    have hp_abs := (mem_centeredRange_iff_abs_of_odd hM_odd).mp hp_mem
    have hM_pos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM_odd.pos
    have hge : 2 * (M : ℤ) ≤ |2 * p| := by
      rw [hp_eq, show 2 * ((M : ℤ) * (-q)) = 2 * (M : ℤ) * (-q) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (M : ℤ))]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
    omega
  have hdiff_eq : r' - r - ω = (K : ℤ) * N := by
    have h1 : r + (ω - p * (K : ℤ)) - r' = (d : ℤ) * q := hq
    rw [hd_eq] at h1; dsimp [N]; linear_combination -h1
  have hK_pos : (0 : ℤ) < (K : ℤ) := by omega
  have hlower : 2 * (K : ℤ) ≤ |2 * (r' - r - ω)| := by
    rw [hdiff_eq, show 2 * ((K : ℤ) * N) = 2 * (K : ℤ) * N by ring, abs_mul,
      abs_of_pos (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hN_ne)
  have hupper : |2 * (r' - r - ω)| ≤ 2 * (δ : ℤ) + 2 * (κ : ℤ) - 2 := by
    rw [show 2 * (r' - r - ω) = (2 * r' - 2 * r) - 2 * ω by ring]
    linarith [abs_sub (2 * r' - 2 * r) (2 * ω), abs_sub (2 * r') (2 * r)]
  omega

/-- Space-domain single-aliasing identity (Eq. (27)) when `L = d`,
`K = δ + κ` divides `d`, and `ω ∈ [2κ - 1]_c`. -/
theorem wignerTransform_subsampleMatrix_measTPrime_single_aliasing_space {m_tilde : ℝ → ℂ} {b : ℝ}
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) {d K κ : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hK_eq : K = Nat.floor (b * (d : ℝ) / Real.pi) + κ) (hκ2 : 2 ≤ κ)
    (x : ℤ → ℂ) (ℓ : centeredRange d) (ω : centeredRange K)
    (hω : ω.1 ∈ centeredRange (2 * κ - 1)) :
    wignerTransform K d (subsampleMatrix hK dvd_rfl (measTPrime x (vecZ m_tilde d) d)) ℓ ω =
      (4 * (Real.pi : ℂ) ^ 2 / d) *
        dftVec d (fun r ↦ x r * circShift d ω.1 (fun u ↦ star (x u)) r) ℓ.1 *
        dftVec d (fun r ↦ vecZ m_tilde d r *
          circShift d ω.1 (fun u ↦ star (vecZ m_tilde d u)) r) (-ℓ.1) := by
  rw [wignerTransform_subsampleMatrix_measTPrime_eq_space hd hK dvd_rfl x (vecZ m_tilde d) ℓ ω]
  have hdd : centeredRange (d / d) = {0} := by
    rw [Nat.div_self hd.pos]; ext k; simp; omega
  rw [hdd, Finset.sum_singleton, zero_mul, sub_zero, zero_sub]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp [mul_assoc]
  · intro p hp hp0
    have hdft0 : dftVec d (fun r ↦ vecZ m_tilde d r *
        circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (vecZ m_tilde d u)) r) (-ℓ.1) = 0 := by
      rw [dftVec_apply, Finset.sum_eq_zero fun r hr ↦ by
        rw [vecZ_mul_circShift_conj_eq_zero_of_ne_zero hm_supp hd hK hK_eq hκ2 hω hp hp0 hr,
          zero_mul], mul_zero]
    rw [hdft0, mul_zero]
  · intro h0; exact absurd (zero_mem_centeredRange (d / K)) h0

/-- Fourier-domain single-aliasing identity (Eq. (28)) obtained by
applying the switchback lemma to Eq. (27). -/
theorem wignerTransform_subsampleMatrix_measTPrime_single_aliasing_fourier {m_tilde : ℝ → ℂ} {b : ℝ}
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) {d K κ : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hK_eq : K = Nat.floor (b * (d : ℝ) / Real.pi) + κ) (hκ2 : 2 ≤ κ)
    (x : ℤ → ℂ) (ℓ : centeredRange d) (ω : centeredRange K)
    (hω : ω.1 ∈ centeredRange (2 * κ - 1)) :
    wignerTransform K d (subsampleMatrix hK dvd_rfl (measTPrime x (vecZ m_tilde d) d)) ℓ ω =
      4 * (Real.pi : ℂ) ^ 2 * d *
        dftVec d (fun r ↦ dftVec d x r * circShift d (-ℓ.1) (fun u ↦ star (dftVec d x u)) r) ω.1 *
        dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
          circShift d ℓ.1 (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  rw [wignerTransform_subsampleMatrix_measTPrime_single_aliasing_space
    hm_supp hd hK hK_eq hκ2 x ℓ ω hω,
    dftVec_mul_circShift_conj hd x ω.1 ℓ.1,
    dftVec_mul_circShift_conj_neg hd (vecZ m_tilde d) ω.1 ℓ.1]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (ω.1 : ℂ) * (ℓ.1 : ℂ) / d) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℂ) * (ℓ.1 : ℂ) / d) = 1 := by
    rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * (ω.1 : ℂ) * (ℓ.1 : ℂ) / d +
        -2 * (Real.pi : ℂ) * Complex.I * (ω.1 : ℂ) * (ℓ.1 : ℂ) / d = 0 by ring, Complex.exp_zero]
  set A : ℂ := dftVec d (fun m ↦ dftVec d x m *
    circShift d (-ℓ.1) (fun r ↦ star (dftVec d x r)) m) ω.1
  set B : ℂ := dftVec d (fun m ↦ dftVec d (vecZ m_tilde d) m *
    circShift d ℓ.1 (fun r ↦ star (dftVec d (vecZ m_tilde d) r)) m) ω.1
  set e₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ω.1 : ℂ) * (ℓ.1 : ℂ) / d)
  set e₂ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℂ) * (ℓ.1 : ℂ) / d)
  calc (4 * (Real.pi : ℂ) ^ 2 / d) * ((d : ℂ) * e₁ * A) * ((d : ℂ) * e₂ * B)
      = (4 * (Real.pi : ℂ) ^ 2 / d * (d : ℂ) * (d : ℂ)) * (e₁ * e₂) * A * B := by ring
    _ = 4 * (Real.pi : ℂ) ^ 2 * d * A * B := by rw [hexp, mul_one]; field_simp [hd_ne]

/-- Noisy measurement decomposition `Y = T' + (Y - T')` under single aliasing (`L = d`,
`K = δ + κ`, `ω ∈ [2κ - 1]_c`). -/
theorem wignerTransform_subsampleMatrix_single_aliasing_fourier_add_error {m_tilde : ℝ → ℂ}
    {b : ℝ} (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) {d K κ : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hK_eq : K = Nat.floor (b * (d : ℝ) / Real.pi) + κ) (hκ2 : 2 ≤ κ)
    (x : ℤ → ℂ) (Y : Matrix (centeredRange d) (centeredRange d) ℂ)
    (ℓ : centeredRange d) (ω : centeredRange K) (hω : ω.1 ∈ centeredRange (2 * κ - 1)) :
    wignerTransform K d (subsampleMatrix hK dvd_rfl Y) ℓ ω =
      4 * (Real.pi : ℂ) ^ 2 * d *
        dftVec d (fun r ↦ dftVec d x r * circShift d (-ℓ.1) (fun u ↦ star (dftVec d x u)) r) ω.1 *
        dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
          circShift d ℓ.1 (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1 +
      wignerTransform K d
        (subsampleMatrix hK dvd_rfl (Y - measTPrime x (vecZ m_tilde d) d)) ℓ ω := by
  have hY : Y = measTPrime x (vecZ m_tilde d) d + (Y - measTPrime x (vecZ m_tilde d) d) := by abel
  conv_lhs => rw [hY, subsampleMatrix_add, wignerTransform_add]
  rw [Matrix.add_apply, wignerTransform_subsampleMatrix_measTPrime_single_aliasing_fourier
    hm_supp hd hK hK_eq hκ2 x ℓ ω hω]

end SingleAliasing

/-! ### 2. Mask Constant `μ₂` (Eq. (29)) -/

section MaskConstantMu2

/-- Mask-dependent stability constant (Eq. (29)):
`μ₂ = min_{ω ∈ [2κ - 1]_c, ℓ ∈ [2s - 1]_c} |(F_d (ẑ ∘ S_ℓ ẑ̄))_ω|`. -/
@[expose] noncomputable def mu2 (m_tilde : ℝ → ℂ) (κ s d : ℕ) : ℝ :=
  (centeredRange (2 * κ - 1) ×ˢ centeredRange (2 * s - 1)).inf'
    ((centeredRange_nonempty _).product (centeredRange_nonempty _))
    fun p ↦ ‖dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
      circShift d p.2 (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) p.1‖

/-- Definitional formula for `mu2`. -/
theorem mu2_def (m_tilde : ℝ → ℂ) (κ s d : ℕ) :
    mu2 m_tilde κ s d =
      (centeredRange (2 * κ - 1) ×ˢ centeredRange (2 * s - 1)).inf'
        ((centeredRange_nonempty _).product (centeredRange_nonempty _))
        fun p ↦ ‖dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
          circShift d p.2 (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) p.1‖ := rfl

/-- Nonnegativity of `mu2`. -/
theorem mu2_nonneg (m_tilde : ℝ → ℂ) (κ s d : ℕ) : 0 ≤ mu2 m_tilde κ s d := by
  rw [mu2_def, Finset.le_inf'_iff]; exact fun _ _ ↦ norm_nonneg _

/-- Universal characterization of lower bounds on `mu2`. -/
theorem le_mu2_iff (m_tilde : ℝ → ℂ) (κ s d : ℕ) (c : ℝ) :
    c ≤ mu2 m_tilde κ s d ↔
      ∀ ω ∈ centeredRange (2 * κ - 1), ∀ ℓ ∈ centeredRange (2 * s - 1),
        c ≤ ‖dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
          circShift d ℓ (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω‖ := by
  rw [mu2_def, Finset.le_inf'_iff]
  exact ⟨fun h ω hω ℓ hℓ ↦ h (ω, ℓ) (Finset.mem_product.mpr ⟨hω, hℓ⟩),
    fun h p hp ↦ h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2⟩

/-- Lower bound of `mu2` on any frequency pair `(ω, ℓ) ∈ [2κ - 1]_c × [2s - 1]_c`. -/
theorem mu2_le_norm_dftVec (m_tilde : ℝ → ℂ) {κ s d : ℕ} {ω ℓ : ℤ}
    (hω : ω ∈ centeredRange (2 * κ - 1)) (hℓ : ℓ ∈ centeredRange (2 * s - 1)) :
    mu2 m_tilde κ s d ≤
      ‖dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
        circShift d ℓ (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω‖ :=
  (le_mu2_iff m_tilde κ s d _).mp le_rfl ω hω ℓ hℓ

end MaskConstantMu2

/-! ### 3. Lower Bound and Existence of Compact Masks (Proposition 2) -/

section PropMu2

private lemma norm_dftVec_mul_circShift_conj_eq {d : ℕ} (hd : Odd d) (z : ℤ → ℂ) (p q : ℤ) :
    ‖dftVec d (fun r ↦ z r * circShift d p (fun u ↦ star (z u)) r) (-q)‖ =
      (d : ℝ) * ‖dftVec d (fun m ↦ dftVec d z m *
        circShift d q (fun r ↦ star (dftVec d z r)) m) p‖ := by
  rw [dftVec_mul_circShift_conj_neg hd z p q, norm_mul, norm_mul, Complex.norm_natCast,
    norm_cexp_neg_two_pi_I_mul_div', mul_one]

private lemma dftVec_block_lower_bound {d κ δ_tilde : ℕ} (hd : Odd d) (hκ2 : 2 ≤ κ)
    (hκ_le : κ ≤ δ_tilde) (hno_wrap : (δ_tilde : ℤ) + (κ : ℤ) ≤ (d : ℤ) + 1)
    {z : ℤ → ℂ} {n : ℤ}
    (hblock_sub : ∀ k : ℤ, n ≤ k → k ≤ n + (δ_tilde : ℤ) - 1 → k ∈ centeredRange d)
    (hsupp_z : ∀ k ∈ centeredRange d, z k ≠ 0 → n ≤ k ∧ k ≤ n + (δ_tilde : ℤ) - 1)
    (hbig : 2 * (δ_tilde : ℝ) * ‖z (n + 1)‖ < ‖z n‖)
    (hantitone : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ δ_tilde - 1 →
      ‖z (n + (j : ℤ))‖ ≤ ‖z (n + (i : ℤ))‖)
    {p : ℤ} (hp : p ∈ centeredRange (2 * κ - 1)) (q : ℤ) :
    ((2 * (d : ℝ))⁻¹) * ‖z n‖ * ‖z (n + (κ : ℤ) - 1)‖ ≤
      ‖dftVec d (fun r ↦ z r * circShift d p (fun u ↦ star (z u)) r) (-q)‖ := by
  have hp_abs : |p| ≤ (κ : ℤ) - 1 := by
    rw [mem_centeredRange_iff] at hp
    have h1 : |p| ≤ (((2 * κ - 1) / 2 : ℕ) : ℤ) := abs_le.mpr hp
    omega
  set m : ℕ := p.natAbs
  have hm_le_κ : m ≤ κ - 1 := by
    have hmz : (m : ℤ) = |p| := Int.natCast_natAbs p
    omega
  have hrem_pos : 1 ≤ δ_tilde - m := by omega
  set offset : ℤ := if 0 ≤ p then 0 else (m : ℤ)
  set idx : ℕ → ℤ := fun j ↦ n + offset + (j : ℤ)
  have hidx_p : ∀ j : ℕ, idx j + p = n + ((m : ℤ) - offset) + (j : ℤ) := fun j ↦ by
    dsimp [idx, offset]; split_ifs with hp0
    · have := (Int.ofNat_natAbs_of_nonneg hp0).symm; omega
    · have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hp0); omega
  have hidx_mem : ∀ j ∈ Finset.range (δ_tilde - m), idx j ∈ centeredRange d := fun j hj ↦ by
    rw [Finset.mem_range] at hj; apply hblock_sub <;> (dsimp [idx, offset]; split_ifs <;> omega)
  have hidx_p_mem : ∀ j ∈ Finset.range (δ_tilde - m), idx j + p ∈ centeredRange d := fun j hj ↦ by
    rw [Finset.mem_range] at hj; rw [hidx_p]
    apply hblock_sub <;> (dsimp [offset]; split_ifs <;> omega)
  let F : ℤ → ℂ := fun r ↦ z r * circShift d p (fun u ↦ star (z u)) r *
    Complex.exp (-2 * Real.pi * Complex.I * ((-q : ℤ) : ℂ) * (r : ℂ) / d)
  have hsum_eq : ∑ r ∈ centeredRange d, F r =
      ∑ j ∈ Finset.range (δ_tilde - m),
        z (idx j) * star (z (idx j + p)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((-q : ℤ) : ℂ) * ((idx j : ℤ) : ℂ) / d) := by
    have hzero_out : ∀ r ∈ centeredRange d,
        r ∉ Finset.image idx (Finset.range (δ_tilde - m)) → F r = 0 := by
      intro r hr hr_not; by_contra hF0
      have hz_prod0 := left_ne_zero_of_mul hF0
      have hzr0 := left_ne_zero_of_mul hz_prod0
      have hzr'0 : z (modCentered d (r + p)) ≠ 0 := by
        have hs := right_ne_zero_of_mul hz_prod0; simpa [star_eq_zero] using hs
      have hr_rng := hsupp_z r hr hzr0
      have hr'_rng := hsupp_z (modCentered d (r + p)) (modCentered_mem hd.pos _) hzr'0
      have hdiv := Int.modEq_iff_dvd.mp (modCentered_modeq d (r + p))
      have hlt : |r + p - modCentered d (r + p)| < (d : ℤ) := by
        have h1 : |modCentered d (r + p) - r| ≤ (δ_tilde : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
        have h2 : |modCentered d (r + p) - (r + p)| ≤ |modCentered d (r + p) - r| + |p| := by
          simpa [sub_sub] using abs_sub (modCentered d (r + p) - r) p
        rw [abs_sub_comm]; rw [abs_lt] at *; omega
      have hrp_eq : modCentered d (r + p) = r + p := by
        linarith [eq_zero_of_dvd_of_abs_lt' hdiv hlt]
      rw [hrp_eq] at hr'_rng
      have hj_bounds : n + offset ≤ r ∧ r < n + offset + ((δ_tilde - m : ℕ) : ℤ) := by
        dsimp [offset]; split_ifs with hp0
        · have := (Int.ofNat_natAbs_of_nonneg hp0).symm; omega
        · have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hp0); omega
      apply hr_not; rw [Finset.mem_image]
      refine ⟨(r - (n + offset)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp [idx]; omega
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hidx_mem) hzero_out,
      Finset.sum_image (fun _ _ _ _ h ↦ by dsimp [idx] at h; omega)]
    exact Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [F]; rw [circShift_apply, modCentered_eq_self hd (hidx_p_mem j hj)]
  let T : ℕ → ℂ := fun j ↦ z (idx j) * star (z (idx j + p)) *
    Complex.exp (-2 * Real.pi * Complex.I * ((-q : ℤ) : ℂ) * ((idx j : ℤ) : ℂ) / d)
  have hT_norm : ∀ j : ℕ, ‖T j‖ = ‖z (n + (j : ℤ))‖ * ‖z (n + ((j + m : ℕ) : ℤ))‖ := fun j ↦ by
    have hmz : (m : ℤ) = |p| := Int.natCast_natAbs p
    dsimp only [T]; rw [norm_mul, norm_mul, norm_cexp_neg_two_pi_I_mul_div', mul_one, norm_star]
    rw [hidx_p]; dsimp [idx, offset]; split_ifs with hp0
    · congr 3 <;> ring
    · rw [mul_comm]; congr 3 <;> ring
  have h0_mem : 0 ∈ Finset.range (δ_tilde - m) := Finset.mem_range.mpr hrem_pos
  have hzn_le : ‖z (n + 1)‖ ≤ ‖z n‖ := by
    have : (1 : ℝ) ≤ (δ_tilde : ℝ) := by exact_mod_cast (by omega : 1 ≤ δ_tilde)
    nlinarith [norm_nonneg (z (n + 1))]
  have hzm_le : ‖z (n + (κ : ℤ) - 1)‖ ≤ ‖z (n + (m : ℤ))‖ := by
    have heq : n + ((κ - 1 : ℕ) : ℤ) = n + (κ : ℤ) - 1 := by
      have : ((κ - 1 : ℕ) : ℤ) = (κ : ℤ) - 1 := Int.ofNat_sub (by omega); omega
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0]; have h1 := hantitone 1 (κ - 1) le_rfl (by omega) (by omega); rw [heq] at h1
      simpa using h1.trans hzn_le
    · have h1 := hantitone m (κ - 1) hm_pos hm_le_κ (by omega); rwa [heq] at h1
  have htail_sum : ‖∑ j ∈ (Finset.range (δ_tilde - m)).erase 0, T j‖ ≤
      (1 / 2 : ℝ) * ‖z n‖ * ‖z (n + (m : ℤ))‖ := by
    have hcard_le : (((Finset.range (δ_tilde - m)).erase 0).card : ℝ) ≤ (δ_tilde : ℝ) := by
      have : ((Finset.range (δ_tilde - m)).erase 0).card ≤ δ_tilde := by
        rw [Finset.card_erase_of_mem h0_mem, Finset.card_range]; omega
      exact_mod_cast this
    have htail_term : ∀ j ∈ (Finset.range (δ_tilde - m)).erase 0,
        ‖T j‖ ≤ ‖z (n + 1)‖ * ‖z (n + (m : ℤ))‖ := fun j hj ↦ by
      rw [Finset.mem_erase, Finset.mem_range] at hj; rw [hT_norm]
      have hj1 : ‖z (n + (j : ℤ))‖ ≤ ‖z (n + 1)‖ := by
        simpa using hantitone 1 j (by omega) (by omega) (by omega)
      have hjm : ‖z (n + ((j + m : ℕ) : ℤ))‖ ≤ ‖z (n + (m : ℤ))‖ := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0]; simpa using hj1.trans hzn_le
        · exact hantitone m (j + m) hm_pos (by omega) (by omega)
      exact mul_le_mul hj1 hjm (norm_nonneg _) (norm_nonneg _)
    calc ‖∑ j ∈ (Finset.range (δ_tilde - m)).erase 0, T j‖
        ≤ ∑ j ∈ (Finset.range (δ_tilde - m)).erase 0, ‖T j‖ := norm_sum_le _ _
      _ ≤ (((Finset.range (δ_tilde - m)).erase 0).card : ℝ) *
            (‖z (n + 1)‖ * ‖z (n + (m : ℤ))‖) := by
          simpa [nsmul_eq_mul] using Finset.sum_le_sum htail_term
      _ ≤ (δ_tilde : ℝ) * (‖z (n + 1)‖ * ‖z (n + (m : ℤ))‖) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ ((1 / 2 : ℝ) * ‖z n‖) * ‖z (n + (m : ℤ))‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖z n‖ * ‖z (n + (m : ℤ))‖ := by ring
  have hT0 : ‖T 0‖ = ‖z n‖ * ‖z (n + (m : ℤ))‖ := by simpa using hT_norm 0
  have hsum_lower : (1 / 2 : ℝ) * ‖z n‖ * ‖z (n + (κ : ℤ) - 1)‖ ≤
      ‖∑ j ∈ Finset.range (δ_tilde - m), T j‖ := by
    have hrev : ‖T 0‖ - ‖∑ j ∈ (Finset.range (δ_tilde - m)).erase 0, T j‖ ≤
        ‖∑ j ∈ Finset.range (δ_tilde - m), T j‖ := by
      rw [← Finset.add_sum_erase _ _ h0_mem]
      simpa using norm_add_le (T 0 + ∑ j ∈ (Finset.range (δ_tilde - m)).erase 0, T j)
        (-(∑ j ∈ (Finset.range (δ_tilde - m)).erase 0, T j))
    calc (1 / 2 : ℝ) * ‖z n‖ * ‖z (n + (κ : ℤ) - 1)‖
        ≤ (1 / 2 : ℝ) * ‖z n‖ * ‖z (n + (m : ℤ))‖ := by gcongr
      _ ≤ ‖T 0‖ - ‖∑ j ∈ (Finset.range (δ_tilde - m)).erase 0, T j‖ := by rw [hT0]; linarith
      _ ≤ ‖∑ j ∈ Finset.range (δ_tilde - m), T j‖ := hrev
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  rw [dftVec_apply, norm_mul, norm_inv, Complex.norm_natCast]
  dsimp only [F] at hsum_eq
  rw [hsum_eq, show ((2 * (d : ℝ))⁻¹) * ‖z n‖ * ‖z (n + (κ : ℤ) - 1)‖ =
    (d : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖z n‖ * ‖z (n + (κ : ℤ) - 1)‖) by ring]
  exact mul_le_mul_of_nonneg_left hsum_lower (by positivity)

/-- Proposition 2: if `z = vecZ m_tilde d` is supported on a contiguous block
`{n, n + 1, ..., n + δ_tilde - 1} ⊆ centeredRange d` with `κ ≤ δ_tilde`, `δ_tilde + κ ≤ d + 1`,
`|z_n| > 2 δ_tilde |z_{n+1}|`, and monotonically nonincreasing positive magnitudes on
`n + 1, ..., n + δ_tilde - 1`, then
`μ₂ ≥ (1 / (2 d²)) |z_n| |z_{n + κ - 1}| > 0`. -/
theorem mu2_ge_of_decreasing_block (m_tilde : ℝ → ℂ) {d κ s δ_tilde : ℕ} (hd : Odd d)
    (hκ2 : 2 ≤ κ) (hκ_le : κ ≤ δ_tilde) (hno_wrap : (δ_tilde : ℤ) + (κ : ℤ) ≤ (d : ℤ) + 1)
    {n : ℤ}
    (hblock_sub : ∀ k : ℤ, n ≤ k → k ≤ n + (δ_tilde : ℤ) - 1 → k ∈ centeredRange d)
    (hsupp_z : ∀ k ∈ centeredRange d, vecZ m_tilde d k ≠ 0 →
      n ≤ k ∧ k ≤ n + (δ_tilde : ℤ) - 1)
    (hbig : 2 * (δ_tilde : ℝ) * ‖vecZ m_tilde d (n + 1)‖ < ‖vecZ m_tilde d n‖)
    (hantitone : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ δ_tilde - 1 →
      ‖vecZ m_tilde d (n + (j : ℤ))‖ ≤ ‖vecZ m_tilde d (n + (i : ℤ))‖)
    (hpos_last : 0 < ‖vecZ m_tilde d (n + ((δ_tilde - 1 : ℕ) : ℤ))‖) :
    ((2 * (d : ℝ) ^ 2)⁻¹) * ‖vecZ m_tilde d n‖ * ‖vecZ m_tilde d (n + (κ : ℤ) - 1)‖ ≤
        mu2 m_tilde κ s d ∧
      0 < mu2 m_tilde κ s d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hbound : ((2 * (d : ℝ) ^ 2)⁻¹) * ‖vecZ m_tilde d n‖ *
      ‖vecZ m_tilde d (n + (κ : ℤ) - 1)‖ ≤ mu2 m_tilde κ s d := by
    rw [le_mu2_iff]; intro ω hω ℓ _
    have hsw := norm_dftVec_mul_circShift_conj_eq hd (vecZ m_tilde d) ω ℓ
    have hlow := dftVec_block_lower_bound hd hκ2 hκ_le hno_wrap hblock_sub hsupp_z hbig
      hantitone hω ℓ
    rw [hsw] at hlow
    have hdiv : ((2 * (d : ℝ))⁻¹ * ‖vecZ m_tilde d n‖ *
        ‖vecZ m_tilde d (n + (κ : ℤ) - 1)‖) / (d : ℝ) ≤
        ‖dftVec d (fun m ↦ dftVec d (vecZ m_tilde d) m *
          circShift d ℓ (fun r ↦ star (dftVec d (vecZ m_tilde d) r)) m) ω‖ :=
      (div_le_iff₀ hd_pos).mpr (by linarith)
    rw [show ((2 * (d : ℝ) ^ 2)⁻¹) * ‖vecZ m_tilde d n‖ * ‖vecZ m_tilde d (n + (κ : ℤ) - 1)‖ =
      ((2 * (d : ℝ))⁻¹ * ‖vecZ m_tilde d n‖ * ‖vecZ m_tilde d (n + (κ : ℤ) - 1)‖) / (d : ℝ) by
      field_simp [hd_pos.ne']]
    exact hdiv
  have hzn_pos : 0 < ‖vecZ m_tilde d n‖ := by
    have : 0 ≤ 2 * (δ_tilde : ℝ) * ‖vecZ m_tilde d (n + 1)‖ := by positivity
    linarith
  have hzk_pos : 0 < ‖vecZ m_tilde d (n + (κ : ℤ) - 1)‖ := by
    have h1 := hantitone (κ - 1) (δ_tilde - 1) (by omega) (by omega) le_rfl
    have heq : n + ((κ - 1 : ℕ) : ℤ) = n + (κ : ℤ) - 1 := by
      have : ((κ - 1 : ℕ) : ℤ) = (κ : ℤ) - 1 := Int.ofNat_sub (by omega); omega
    rw [heq] at h1; linarith
  have hlow_pos : 0 < ((2 * (d : ℝ) ^ 2)⁻¹) * ‖vecZ m_tilde d n‖ *
      ‖vecZ m_tilde d (n + (κ : ℤ) - 1)‖ := by positivity
  exact ⟨hbound, hlow_pos.trans_le hbound⟩

/-- Existence of a smooth (`C^⊤`) compactly supported mask `m_tilde` with `supp(m_tilde) ⊆ (-b, b)`
and strictly positive mask constant `μ₂ > 0`. -/
theorem exists_smooth_compact_mask_mu2_pos {b : ℝ} (hb_pos : 0 < b) (hb : b ≤ Real.pi)
    {d κ s : ℕ} (hd : Odd d) (hκ2 : 2 ≤ κ) (hκd : 2 * κ - 1 ≤ d)
    (hκ_lt : (κ : ℝ) < b * (d : ℝ) / Real.pi) :
    ∃ m_tilde : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m_tilde ∧
      Function.support m_tilde ⊆ Set.Ioo (-b) b ∧ 0 < mu2 m_tilde κ s d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  set M : ℕ := Nat.ceil (b * (d : ℝ) / Real.pi) - 1
  have hM_ge : κ ≤ M := by
    have := Nat.lt_ceil.mpr (by exact_mod_cast hκ_lt : (κ : ℝ) < b * (d : ℝ) / Real.pi); omega
  have hM_lt : (M : ℝ) < b * (d : ℝ) / Real.pi := by
    have hceil_pos : 1 ≤ Nat.ceil (b * (d : ℝ) / Real.pi) := by omega
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ b * (d : ℝ) / Real.pi)
    have hcast : ((M + 1 : ℕ) : ℝ) = (Nat.ceil (b * (d : ℝ) / Real.pi) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hceil_pos
    push_cast at hcast; linarith
  have hM_le_d : M ≤ d := by
    have hle : b * (d : ℝ) / Real.pi ≤ (d : ℝ) := by
      rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos]
    exact_mod_cast (hM_lt.trans_le hle).le
  let n : ℤ := -((M / 2 : ℕ) : ℤ)
  let gridPt : ℤ → ℝ := fun p ↦ 2 * Real.pi * (p : ℝ) / (d : ℝ)
  have hhalf_lt : 2 * Real.pi * ((M / 2 : ℕ) : ℝ) / (d : ℝ) < b := by
    have h1 : 2 * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * (M / 2) ≤ M)
    rw [div_lt_iff₀ hd_pos, lt_div_iff₀ Real.pi_pos] at *; nlinarith [Real.pi_pos]
  let r₀ : ℝ := min (Real.pi / (2 * (d : ℝ)))
    ((b - 2 * Real.pi * ((M / 2 : ℕ) : ℝ) / (d : ℝ)) / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by linarith)
  have hr₀_gap : r₀ < 2 * Real.pi / (d : ℝ) := by
    refine (min_le_left _ _).trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) hd_pos]; nlinarith [Real.pi_pos]
  have hr₀_bdry : 2 * Real.pi * ((M / 2 : ℕ) : ℝ) / (d : ℝ) + r₀ < b := by
    linarith [min_le_right (Real.pi / (2 * (d : ℝ)))
      ((b - 2 * Real.pi * ((M / 2 : ℕ) : ℝ) / (d : ℝ)) / 2)]
  let bump : ℕ → ContDiffBump (0 : ℝ) := fun _ ↦
    { rIn := r₀ / 2, rOut := r₀, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let amp : ℕ → ℝ := fun j ↦ if j = 0 then 1 else ((2 * (κ : ℝ) + 1)⁻¹) ^ j
  let m_tilde : ℝ → ℂ := fun x ↦
    ∑ j ∈ Finset.range κ, ((amp j * (bump j) (x - gridPt (n + (j : ℤ))) : ℝ) : ℂ)
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m_tilde := ContDiff.sum fun j _ ↦ by
    have hb_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ (bump j) (x - gridPt (n + (j : ℤ)))) :=
      (bump j).contDiff.comp (contDiff_fun_id.sub contDiff_const)
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hb_cd)
  have hsupp : Function.support m_tilde ⊆ Set.Ioo (-b) b := by
    intro x hx; rw [Function.mem_support] at hx
    have hex : ∃ j ∈ Finset.range κ,
        ((amp j * (bump j) (x - gridPt (n + (j : ℤ))) : ℝ) : ℂ) ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (Finset.sum_eq_zero hall)
    obtain ⟨j, hj, hj_ne⟩ := hex
    have hmem_ball : x - gridPt (n + (j : ℤ)) ∈ Metric.ball (0 : ℝ) r₀ := by
      rw [← (bump j).support_eq]; exact fun h0 ↦ hj_ne (by simp [h0])
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hmem_ball; rw [Finset.mem_range] at hj
    have hp_abs_z : |n + (j : ℤ)| ≤ ((M / 2 : ℕ) : ℤ) := abs_le.mpr (by dsimp [n]; omega)
    have hp_abs : |((n + (j : ℤ) : ℤ) : ℝ)| ≤ ((M / 2 : ℕ) : ℝ) := by
      rw [← Int.cast_abs, ← Int.cast_natCast]; exact Int.cast_le.mpr hp_abs_z
    have hg_abs : |gridPt (n + (j : ℤ))| ≤ 2 * Real.pi * ((M / 2 : ℕ) : ℝ) / (d : ℝ) := by
      dsimp [gridPt]; rw [abs_div, abs_of_pos hd_pos, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]; gcongr
    have htri := abs_add_le (x - gridPt (n + (j : ℤ))) (gridPt (n + (j : ℤ)))
    simp only [sub_add_cancel] at htri; exact abs_lt.mp (by linarith)
  have hgrid_dist : ∀ p q : ℤ, p ≠ q → 2 * Real.pi / (d : ℝ) ≤ |gridPt p - gridPt q| := by
    intro p q hpq; dsimp [gridPt]
    rw [show 2 * Real.pi * (p : ℝ) / (d : ℝ) - 2 * Real.pi * (q : ℝ) / (d : ℝ) =
        (2 * Real.pi / (d : ℝ)) * ((p - q : ℤ) : ℝ) by push_cast; ring,
      abs_mul, abs_of_pos (by positivity)]
    have : (1 : ℝ) ≤ |((p - q : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hpq)
    nlinarith [show (0 : ℝ) < 2 * Real.pi / (d : ℝ) by positivity]
  have hbump_off : ∀ (j : ℕ) (p : ℤ), p ≠ n + (j : ℤ) →
      (bump j) (gridPt p - gridPt (n + (j : ℤ))) = 0 := fun j p hp_ne ↦ by
    by_contra hne
    have hm : gridPt p - gridPt (n + (j : ℤ)) ∈ Metric.ball (0 : ℝ) r₀ := by
      rw [← (bump j).support_eq]; exact hne
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hm
    linarith [hr₀_gap, hgrid_dist p (n + (j : ℤ)) hp_ne]
  have hvecZ_block : ∀ j : ℕ, j < κ → ‖vecZ m_tilde d (n + (j : ℤ))‖ = amp j := by
    intro j hj; rw [vecZ_apply]; dsimp only [m_tilde]
    change ‖∑ j' ∈ Finset.range κ,
      ((amp j' * (bump j') (gridPt (n + (j : ℤ)) - gridPt (n + (j' : ℤ))) : ℝ) : ℂ)‖ = amp j
    rw [Finset.sum_eq_single j]
    · have h1 : (bump j) 0 = 1 :=
        (bump j).one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [bump]; positivity))
      simp only [sub_self, h1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (by dsimp [amp]; split_ifs <;> positivity)
    · intro j' _ hj'; simp [hbump_off j' (n + (j : ℤ)) (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  have hsupp_z : ∀ k ∈ centeredRange d, vecZ m_tilde d k ≠ 0 →
      n ≤ k ∧ k ≤ n + (κ : ℤ) - 1 := by
    intro k _ hzk; by_contra hnot; apply hzk; rw [vecZ_apply]; dsimp only [m_tilde]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [hbump_off j k (by omega), mul_zero, Complex.ofReal_zero]
  have hamp0 : amp 0 = 1 := rfl
  have hamp_ne : ∀ j : ℕ, j ≠ 0 → amp j = ((2 * (κ : ℝ) + 1)⁻¹) ^ j := fun j hj ↦ by
    dsimp [amp]; simp [hj]
  have hbig : 2 * (κ : ℝ) * ‖vecZ m_tilde d (n + 1)‖ < ‖vecZ m_tilde d n‖ := by
    have h0 := hvecZ_block 0 (by omega); have h1 := hvecZ_block 1 (by omega)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1
    rw [h0, h1, hamp0, hamp_ne 1 (by omega), pow_one]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  have hantitone : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ κ - 1 →
      ‖vecZ m_tilde d (n + (j : ℤ))‖ ≤ ‖vecZ m_tilde d (n + (i : ℤ))‖ := by
    intro i j hi hij hj; rw [hvecZ_block i (by omega), hvecZ_block j (by omega),
      hamp_ne i (by omega), hamp_ne j (by omega)]
    refine pow_le_pow_of_le_one (inv_nonneg.mpr (by positivity)) ?_ hij
    rw [inv_le_one_iff₀]; right; linarith
  have hpos_last : 0 < ‖vecZ m_tilde d (n + ((κ - 1 : ℕ) : ℤ))‖ := by
    rw [hvecZ_block (κ - 1) (by omega), hamp_ne (κ - 1) (by omega)]; positivity
  have hblock_d : ∀ k : ℤ, n ≤ k → k ≤ n + (κ : ℤ) - 1 → k ∈ centeredRange d := fun k hk1 hk2 ↦
    centeredRange_mono hM_le_d (mem_centeredRange_iff.mpr (by dsimp [n] at *; omega))
  exact ⟨m_tilde, hcd, hsupp, (mu2_ge_of_decreasing_block m_tilde hd hκ2 le_rfl (by omega)
    hblock_d hsupp_z hbig hantitone hpos_last).2⟩

end PropMu2

/-! ### 4. Partial Fourier Matrix, Pseudoinverse, Lifting, and Error Bound -/

section PartialFourierAndLifting

/-- Clean target matrix `B_{ω, ℓ} = (F_d (x̂ ∘ S_ℓ x̂̄))_ω` of size `(2κ - 1) × (2s - 1)`
(Eq. (32)). -/
@[expose] noncomputable def compactMatB (x : ℤ → ℂ) (d κ s : ℕ) :
    Matrix (centeredRange (2 * κ - 1)) (centeredRange (2 * s - 1)) ℂ :=
  Matrix.of fun ω ℓ ↦
    dftVec d (fun r ↦ dftVec d x r * circShift d ℓ.1 (fun u ↦ star (dftVec d x u)) r) ω.1

/-- Pointwise entry formula for `compactMatB`. -/
@[simp, grind =]
theorem compactMatB_apply (x : ℤ → ℂ) (d κ s : ℕ)
    (ω : centeredRange (2 * κ - 1)) (ℓ : centeredRange (2 * s - 1)) :
    compactMatB x d κ s ω ℓ =
      dftVec d (fun r ↦ dftVec d x r * circShift d ℓ.1 (fun u ↦ star (dftVec d x u)) r) ω.1 := rfl

/-- Observed data matrix `C_{ω, ℓ} = T̃_{-ℓ, ω} / (4π² d (F_d (ẑ ∘ S_{-ℓ} ẑ̄))_ω)`
(Eq. (32)). -/
@[expose] noncomputable def compactMatC (m_tilde : ℝ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hK : K ∣ d)
    (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ K) :
    Matrix (centeredRange (2 * κ - 1)) (centeredRange (2 * s - 1)) ℂ :=
  Matrix.of fun ω ℓ ↦
    wignerTransform K d (subsampleMatrix hK dvd_rfl Y)
        ⟨-ℓ.1, centeredRange_mono h2s (neg_mem_centeredRange_iff.mpr ℓ.2)⟩
        ⟨ω.1, centeredRange_mono h2κ ω.2⟩ /
      (4 * (Real.pi : ℂ) ^ 2 * d *
        dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
          circShift d (-ℓ.1) (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1)

/-- Pointwise entry formula for `compactMatC`. -/
@[simp, grind =]
theorem compactMatC_apply (m_tilde : ℝ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hK : K ∣ d)
    (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ K)
    (ω : centeredRange (2 * κ - 1)) (ℓ : centeredRange (2 * s - 1)) :
    compactMatC m_tilde Y hK h2s h2κ ω ℓ =
      wignerTransform K d (subsampleMatrix hK dvd_rfl Y)
          ⟨-ℓ.1, centeredRange_mono h2s (neg_mem_centeredRange_iff.mpr ℓ.2)⟩
          ⟨ω.1, centeredRange_mono h2κ ω.2⟩ /
        (4 * (Real.pi : ℂ) ^ 2 * d *
          dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
            circShift d (-ℓ.1) (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1) := rfl

/-- Error matrix `D_{ω, ℓ} = -Ẽ_{-ℓ, ω} / (4π² d (F_d (ẑ ∘ S_{-ℓ} ẑ̄))_ω)`
(Eq. (32)). -/
@[expose] noncomputable def compactMatD (m_tilde : ℝ → ℂ) (x : ℤ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hK : K ∣ d)
    (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ K) :
    Matrix (centeredRange (2 * κ - 1)) (centeredRange (2 * s - 1)) ℂ :=
  Matrix.of fun ω ℓ ↦
    -(wignerTransform K d (subsampleMatrix hK dvd_rfl (Y - measTPrime x (vecZ m_tilde d) d))
          ⟨-ℓ.1, centeredRange_mono h2s (neg_mem_centeredRange_iff.mpr ℓ.2)⟩
          ⟨ω.1, centeredRange_mono h2κ ω.2⟩ /
        (4 * (Real.pi : ℂ) ^ 2 * d *
          dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
            circShift d (-ℓ.1) (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1))

/-- Pointwise entry formula for `compactMatD`. -/
@[simp, grind =]
theorem compactMatD_apply (m_tilde : ℝ → ℂ) (x : ℤ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hK : K ∣ d)
    (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ K)
    (ω : centeredRange (2 * κ - 1)) (ℓ : centeredRange (2 * s - 1)) :
    compactMatD m_tilde x Y hK h2s h2κ ω ℓ =
      -(wignerTransform K d (subsampleMatrix hK dvd_rfl (Y - measTPrime x (vecZ m_tilde d) d))
            ⟨-ℓ.1, centeredRange_mono h2s (neg_mem_centeredRange_iff.mpr ℓ.2)⟩
            ⟨ω.1, centeredRange_mono h2κ ω.2⟩ /
          (4 * (Real.pi : ℂ) ^ 2 * d *
            dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
              circShift d (-ℓ.1) (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1)) := rfl

/-- Matrix decomposition `B = C + D` (Eq. (32)) when `μ₂ > 0`. -/
theorem compactMatB_eq_add_compactMatD {m_tilde : ℝ → ℂ} {b : ℝ}
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (x : ℤ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d) (hK : K ∣ d)
    (hK_eq : K = Nat.floor (b * (d : ℝ) / Real.pi) + κ) (hκ2 : 2 ≤ κ)
    (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ K) (hmu2 : 0 < mu2 m_tilde κ s d) :
    compactMatB x d κ s =
      compactMatC m_tilde Y hK h2s h2κ + compactMatD m_tilde x Y hK h2s h2κ := by
  ext ω ℓ
  rw [Matrix.add_apply, compactMatB_apply, compactMatC_apply, compactMatD_apply]
  have hT := wignerTransform_subsampleMatrix_single_aliasing_fourier_add_error
    hm_supp hd hK hK_eq hκ2 x Y
    ⟨-ℓ.1, centeredRange_mono h2s (neg_mem_centeredRange_iff.mpr ℓ.2)⟩
    ⟨ω.1, centeredRange_mono h2κ ω.2⟩ ω.2
  simp only [neg_neg] at hT
  have hZ_ne : dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
      circShift d (-ℓ.1) (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1 ≠ 0 :=
    norm_pos_iff.mp (hmu2.trans_le
      (@mu2_le_norm_dftVec m_tilde κ s d ω.1 (-ℓ.1) ω.2 (neg_mem_centeredRange_iff.mpr ℓ.2)))
  have h4pi : (4 : ℂ) * (Real.pi : ℂ) ^ 2 * d ≠ 0 := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
    simp [Real.pi_ne_zero, this]
  have hden := mul_ne_zero h4pi hZ_ne
  set Z : ℂ := dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
    circShift d (-ℓ.1) (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1
  set B : ℂ := dftVec d (fun r ↦ dftVec d x r *
    circShift d ℓ.1 (fun u ↦ star (dftVec d x u)) r) ω.1
  set E : ℂ := wignerTransform K d
    (subsampleMatrix hK dvd_rfl (Y - measTPrime x (vecZ m_tilde d) d))
    ⟨-ℓ.1, centeredRange_mono h2s (neg_mem_centeredRange_iff.mpr ℓ.2)⟩
    ⟨ω.1, centeredRange_mono h2κ ω.2⟩
  calc B = (B * (4 * (Real.pi : ℂ) ^ 2 * d * Z)) / (4 * (Real.pi : ℂ) ^ 2 * d * Z) :=
        (mul_div_cancel_right₀ B hden).symm
    _ = (4 * (Real.pi : ℂ) ^ 2 * d * B * Z + E) / (4 * (Real.pi : ℂ) ^ 2 * d * Z) +
          -(E / (4 * (Real.pi : ℂ) ^ 2 * d * Z)) := by ring
    _ = _ := by rw [← hT]

/-- Frobenius bound (Eq. (33)) on `D`: `‖D‖_F ≤ (4π² d μ₂)⁻¹ ‖Ẽ‖_F`. -/
theorem frobNorm_compactMatD_le (m_tilde : ℝ → ℂ) (x : ℤ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d) (hK : K ∣ d)
    (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ K) (hmu2 : 0 < mu2 m_tilde κ s d) :
    frobNorm (compactMatD m_tilde x Y hK h2s h2κ) ≤
      (4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d)⁻¹ *
        frobNorm (wignerTransform K d
          (subsampleMatrix hK dvd_rfl (Y - measTPrime x (vecZ m_tilde d) d))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hc_pos : 0 < 4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d := by positivity
  let Etilde := wignerTransform K d
    (subsampleMatrix hK dvd_rfl (Y - measTPrime x (vecZ m_tilde d) d))
  let emb : centeredRange (2 * κ - 1) × centeredRange (2 * s - 1) →
      centeredRange d × centeredRange K :=
    fun p ↦ (⟨-p.2.1, centeredRange_mono h2s (neg_mem_centeredRange_iff.mpr p.2.2)⟩,
      ⟨p.1.1, centeredRange_mono h2κ p.1.2⟩)
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦
    Prod.ext (Subtype.ext (congrArg (fun q ↦ q.2.1) h))
      (Subtype.ext (neg_inj.mp (congrArg (fun q ↦ q.1.1) h)))
  have hentry_le : ∀ (ω : centeredRange (2 * κ - 1)) (ℓ : centeredRange (2 * s - 1)),
      ‖compactMatD m_tilde x Y hK h2s h2κ ω ℓ‖ ^ 2 ≤
        ((4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d)⁻¹) ^ 2 *
          ‖Etilde (emb (ω, ℓ)).1 (emb (ω, ℓ)).2‖ ^ 2 := by
    intro ω ℓ
    rw [compactMatD_apply, norm_neg, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_natCast]
    have hZ_norm := @mu2_le_norm_dftVec m_tilde κ s d ω.1 (-ℓ.1) ω.2
      (neg_mem_centeredRange_iff.mpr ℓ.2)
    have hle1 : ‖Etilde (emb (ω, ℓ)).1 (emb (ω, ℓ)).2‖ /
        (4 * Real.pi ^ 2 * (d : ℝ) *
          ‖dftVec d (fun r ↦ dftVec d (vecZ m_tilde d) r *
            circShift d (-ℓ.1) (fun u ↦ star (dftVec d (vecZ m_tilde d) u)) r) ω.1‖) ≤
        (4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d)⁻¹ *
          ‖Etilde (emb (ω, ℓ)).1 (emb (ω, ℓ)).2‖ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos (by gcongr)) (norm_nonneg _)
    exact pow_le_pow_left₀ (by positivity) hle1 2 |>.trans_eq (by ring)
  have hsq : frobNorm (compactMatD m_tilde x Y hK h2s h2κ) ^ 2 ≤
      (((4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d)⁻¹) * frobNorm Etilde) ^ 2 := by
    rw [frobNorm_sq, mul_pow, frobNorm_sq, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    calc ∑ p : centeredRange (2 * κ - 1) × centeredRange (2 * s - 1),
            ‖compactMatD m_tilde x Y hK h2s h2κ p.1 p.2‖ ^ 2
        ≤ ((4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d)⁻¹) ^ 2 *
            ∑ q ∈ Finset.image emb Finset.univ, ‖Etilde q.1 q.2‖ ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h), Finset.mul_sum]
          exact Finset.sum_le_sum fun p _ ↦ hentry_le p.1 p.2
      _ ≤ ((4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d)⁻¹) ^ 2 *
            ∑ q : centeredRange d × centeredRange K, ‖Etilde q.1 q.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
            (sq_nonneg _)
  exact (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (inv_nonneg.mpr hc_pos.le)
    (frobNorm_nonneg _))).mp hsq

/-- Autocorrelation matrix `V_{j, k} = (x̂ ∘ S_k x̂̄)_j` of size `s × (2s - 1)`. -/
@[expose] noncomputable def compactMatV (x : ℤ → ℂ) (d s : ℕ) :
    Matrix (centeredRange s) (centeredRange (2 * s - 1)) ℂ :=
  Matrix.of fun j k ↦ dftVec d x j.1 * circShift d k.1 (fun u ↦ star (dftVec d x u)) j.1

/-- Pointwise entry formula for `compactMatV`. -/
@[simp, grind =]
theorem compactMatV_apply (x : ℤ → ℂ) (d s : ℕ)
    (j : centeredRange s) (k : centeredRange (2 * s - 1)) :
    compactMatV x d s j k =
      dftVec d x j.1 * circShift d k.1 (fun u ↦ star (dftVec d x u)) j.1 := rfl

/-- Partial Fourier matrix `W` of size `(2κ - 1) × s` restricting `fourierMatrix d` to rows in
`[2κ - 1]_c` and columns in `[s]_c`. -/
@[expose] noncomputable def partialFourierMatrix (d κ s : ℕ) (h2κ : 2 * κ - 1 ≤ d) (hs : s ≤ d) :
    Matrix (centeredRange (2 * κ - 1)) (centeredRange s) ℂ :=
  Matrix.of fun j k ↦
    fourierMatrix d ⟨j.1, centeredRange_mono h2κ j.2⟩ ⟨k.1, centeredRange_mono hs k.2⟩

/-- Pointwise entry formula for `partialFourierMatrix`. -/
@[simp, grind =]
theorem partialFourierMatrix_apply (d κ s : ℕ) (h2κ : 2 * κ - 1 ≤ d) (hs : s ≤ d)
    (j : centeredRange (2 * κ - 1)) (k : centeredRange s) :
    partialFourierMatrix d κ s h2κ hs j k =
      fourierMatrix d ⟨j.1, centeredRange_mono h2κ j.2⟩ ⟨k.1, centeredRange_mono hs k.2⟩ := rfl

/-- Factorization `B = W V` for bandlimited discrete signals `x = vecX f d s`. -/
theorem partialFourierMatrix_mul_compactMatV {d κ s : ℕ} (hd : Odd d) (hs : Odd s)
    (h2κ : 2 * κ - 1 ≤ d) (hsd : s ≤ d) (f : ℝ → ℂ) :
    partialFourierMatrix d κ s h2κ hsd * compactMatV (vecX f d s) d s =
      compactMatB (vecX f d s) d κ s := by
  ext ω ℓ
  rw [Matrix.mul_apply, compactMatB_apply, dftVec_apply, Finset.mul_sum]
  have hzero_out : ∀ k ∈ centeredRange d, k ∉ centeredRange s →
      (d : ℂ)⁻¹ * (dftVec d (vecX f d s) k *
        circShift d ℓ.1 (fun u ↦ star (dftVec d (vecX f d s) u)) k *
        Complex.exp (-2 * Real.pi * Complex.I * ω.1 * k / d)) = 0 := fun k hk hk_not ↦ by
    rw [dftVec_vecX_eq_fourierCoeffPi hd hs hsd f hk]; simp [hk_not]
  rw [← Finset.sum_subset (centeredRange_mono hsd) hzero_out,
    ← Finset.sum_coe_sort (centeredRange s) fun k ↦
      (d : ℂ)⁻¹ * (dftVec d (vecX f d s) k *
        circShift d ℓ.1 (fun u ↦ star (dftVec d (vecX f d s) u)) k *
        Complex.exp (-2 * Real.pi * Complex.I * ω.1 * k / d))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialFourierMatrix_apply, fourierMatrix_apply, compactMatV_apply]; ring

/-- Injectivity of `W.mulVec` for odd `d`, odd `s` with `1 ≤ s ≤ 2κ - 1 ≤ d`, proved via the
nonvanishing of the Vandermonde determinant on distinct `d`-th roots of unity. -/
theorem partialFourierMatrix_injective {d κ s : ℕ} (hd : Odd d) (hs : Odd s)
    (_hs1 : 1 ≤ s) (hsκ : s ≤ 2 * κ - 1) (h2κ : 2 * κ - 1 ≤ d) :
    Function.Injective (partialFourierMatrix d κ s h2κ (hsκ.trans h2κ)).mulVec := by
  have hsd : s ≤ d := hsκ.trans h2κ
  have hker : ∀ u : centeredRange s → ℂ,
      (partialFourierMatrix d κ s h2κ hsd).mulVec u = 0 → u = 0 := by
    intro u hu
    set h : ℕ := s / 2
    have hs_div : h + h + 1 = s := by obtain ⟨k, rfl⟩ := hs; dsimp [h]; omega
    set a : ℤ := -(h : ℤ)
    have hmem_s : ∀ z : ℤ, z ∈ centeredRange s ↔ a ≤ z ∧ z ≤ (h : ℤ) := fun z ↦ by
      rw [mem_centeredRange_iff]
    let colEquiv : Fin s ≃ centeredRange s :=
      { toFun := fun m ↦ ⟨a + (m : ℤ), (hmem_s _).mpr (by dsimp [a]; omega)⟩
        invFun := fun k ↦
          ⟨(k.1 - a).toNat, by have hk := (hmem_s k.1).mp k.2; dsimp [a] at *; omega⟩
        left_inv := fun m ↦ by ext; dsimp [a]; omega
        right_inv := fun k ↦ by
          ext; have hk := (hmem_s k.1).mp k.2
          have hnn : 0 ≤ k.1 - a := by dsimp [a] at *; omega
          change a + ((k.1 - a).toNat : ℤ) = k.1
          rw [Int.toNat_of_nonneg hnn, add_sub_cancel] }
    let rowIdx : Fin s → ℤ := fun i ↦ a + (i : ℤ)
    have hrow_mem : ∀ i : Fin s, rowIdx i ∈ centeredRange (2 * κ - 1) := fun i ↦
      centeredRange_mono hsκ ((hmem_s _).mpr (by dsimp [rowIdx, a]; omega))
    have hrow_inj : Function.Injective rowIdx := fun i₁ i₂ h ↦
      Fin.ext (by dsimp [rowIdx] at h; omega)
    let v : Fin s → ℂ := fun i ↦
      Complex.exp (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) / d)
    have hv_inj : Function.Injective v := by
      intro i₁ i₂ h; rw [Complex.exp_eq_exp_iff_exists_int] at h; obtain ⟨q, hq⟩ := h
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' := congrArg ((d : ℂ) * ·) hq
      simp only [mul_add, mul_div_cancel₀ _ hd_ne] at hq'
      have hdiff : (rowIdx i₂ - rowIdx i₁ : ℤ) = (d : ℤ) * q := by
        have h1 : ((rowIdx i₂ - rowIdx i₁ : ℤ) : ℂ) = ((d : ℤ) * q : ℤ) := by
          apply mul_left_cancel₀ h2pi; push_cast; linear_combination hq'
        exact_mod_cast h1
      have hmem₁ := centeredRange_mono h2κ (hrow_mem i₁)
      have hmem₂ := centeredRange_mono h2κ (hrow_mem i₂)
      have hlt : |rowIdx i₂ - rowIdx i₁| < (d : ℤ) := by
        rw [mem_centeredRange_iff_of_odd hd] at hmem₁ hmem₂; rw [abs_lt]; omega
      exact hrow_inj (by linarith [eq_zero_of_dvd_of_abs_lt' ⟨q, hdiff⟩ hlt])
    let u' : Fin s → ℂ := fun m ↦ u (colEquiv m)
    have hvdm_mul : (Matrix.vandermonde v).mulVec u' = 0 := by
      ext i
      have hrow0 : ((partialFourierMatrix d κ s h2κ hsd).mulVec u) ⟨rowIdx i, hrow_mem i⟩ = 0 :=
        congrFun hu ⟨rowIdx i, hrow_mem i⟩
      have hpre_ne : (d : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) * (a : ℂ) / d) ≠ 0 := by
        have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
        exact mul_ne_zero (inv_ne_zero this) (Complex.exp_ne_zero _)
      apply mul_left_cancel₀ hpre_ne
      simp only [Pi.zero_apply, mul_zero]
      rw [← hrow0, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum,
        ← Equiv.sum_comp colEquiv]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.vandermonde_apply, partialFourierMatrix_apply, fourierMatrix_apply]
      have hm_val : (colEquiv m).1 = a + (m : ℤ) := rfl
      rw [hm_val, ← Complex.exp_nat_mul]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) * (a : ℂ) / d) *
          Complex.exp ((m : ℕ) * (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) / d)) =
          Complex.exp (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) *
            ((a + (m : ℤ) : ℤ) : ℂ) / d) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp [v, u']
      calc (d : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) * (a : ℂ) / d) *
            (Complex.exp ((m : ℕ) * (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) / d)) *
              u (colEquiv m))
          = (d : ℂ)⁻¹ * (Complex.exp (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) * (a : ℂ) / d) *
              Complex.exp ((m : ℕ) * (-2 * Real.pi * Complex.I * (rowIdx i : ℂ) / d))) *
              u (colEquiv m) := by ring
        _ = _ := by rw [hexp]
    have hu'_zero : u' = 0 :=
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr
        (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj))))
        (hvdm_mul.trans (Matrix.mulVec_zero _).symm)
    ext k; simpa [u'] using congrFun hu'_zero (colEquiv.symm k)
  intro u₁ u₂ hu
  exact sub_eq_zero.mp (hker (u₁ - u₂) (by rw [Matrix.mulVec_sub, hu, sub_self]))

/-- Smallest singular value `σ_min(W)` of the `(2κ - 1) × s` partial Fourier matrix `W`,
evaluated at singular-value index `s - 1`. -/
@[expose]
noncomputable def sigmaMinPartialFourier (d κ s : ℕ) (h2κ : 2 * κ - 1 ≤ d) (hs : s ≤ d) : ℝ :=
  (Matrix.toEuclideanLin (partialFourierMatrix d κ s h2κ hs)).singularValues (s - 1)

/-- Definitional formula for `sigmaMinPartialFourier`. -/
theorem sigmaMinPartialFourier_def (d κ s : ℕ) (h2κ : 2 * κ - 1 ≤ d) (hs : s ≤ d) :
    sigmaMinPartialFourier d κ s h2κ hs =
      (Matrix.toEuclideanLin (partialFourierMatrix d κ s h2κ hs)).singularValues (s - 1) := rfl

/-- Positivity `0 < σ_min(W)` when `Odd d`, `Odd s`, and `1 ≤ s ≤ 2κ - 1 ≤ d`. -/
theorem sigmaMinPartialFourier_pos {d κ s : ℕ} (hd : Odd d) (hs : Odd s)
    (hs1 : 1 ≤ s) (hsκ : s ≤ 2 * κ - 1) (h2κ : 2 * κ - 1 ≤ d) :
    0 < sigmaMinPartialFourier d κ s h2κ (hsκ.trans h2κ) := by
  have hsd : s ≤ d := hsκ.trans h2κ
  let W := partialFourierMatrix d κ s h2κ hsd
  have hinj_lin : Function.Injective (Matrix.toEuclideanLin W) := fun x y hxy ↦
    WithLp.ofLp_injective _
      (partialFourierMatrix_injective hd hs hs1 hsκ h2κ (congrArg WithLp.ofLp hxy))
  have hfinrank_dom : Module.finrank ℂ (EuclideanSpace ℂ (centeredRange s)) = s := by
    rw [finrank_euclideanSpace, Fintype.card_coe, card_centeredRange_of_odd hs]
  have hfinrank_rng : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin W)) = s :=
    (LinearMap.finrank_range_of_inj hinj_lin).trans hfinrank_dom
  have hne : (Matrix.toEuclideanLin W).singularValues (s - 1) ≠ 0 := by
    rw [ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range, hfinrank_rng]; omega
  exact lt_of_le_of_ne ((Matrix.toEuclideanLin W).singularValues_nonneg (s - 1)) hne.symm

/-- Moore–Penrose pseudoinverse `W†` of the `(2κ - 1) × s` partial Fourier matrix `W`. -/
@[expose] noncomputable def partialFourierPinv (d κ s : ℕ) (h2κ : 2 * κ - 1 ≤ d) (hs : s ≤ d) :
    Matrix (centeredRange s) (centeredRange (2 * κ - 1)) ℂ :=
  Matrix.toEuclideanLin.symm
    (Matrix.toEuclideanLin (partialFourierMatrix d κ s h2κ hs)).moorePenroseInverse

/-- Definitional formula for `partialFourierPinv`. -/
theorem partialFourierPinv_def (d κ s : ℕ) (h2κ : 2 * κ - 1 ≤ d) (hs : s ≤ d) :
    partialFourierPinv d κ s h2κ hs =
      Matrix.toEuclideanLin.symm
        (Matrix.toEuclideanLin (partialFourierMatrix d κ s h2κ hs)).moorePenroseInverse := rfl

/-- Left-inverse property `W† W = I` when `W` has full column rank (`1 ≤ s ≤ 2κ - 1 ≤ d`). -/
theorem partialFourierPinv_mul_partialFourierMatrix {d κ s : ℕ} (hd : Odd d) (hs : Odd s)
    (hs1 : 1 ≤ s) (hsκ : s ≤ 2 * κ - 1) (h2κ : 2 * κ - 1 ≤ d) :
    partialFourierPinv d κ s h2κ (hsκ.trans h2κ) *
        partialFourierMatrix d κ s h2κ (hsκ.trans h2κ) = 1 := by
  have hsd : s ≤ d := hsκ.trans h2κ
  let W := partialFourierMatrix d κ s h2κ hsd
  have hinj_lin : Function.Injective (Matrix.toEuclideanLin W) := fun x y hxy ↦
    WithLp.ofLp_injective _
      (partialFourierMatrix_injective hd hs hs1 hsκ h2κ (congrArg WithLp.ofLp hxy))
  have hcomp :
      (Matrix.toEuclideanLin (partialFourierPinv d κ s h2κ hsd)).comp
        (Matrix.toEuclideanLin W) = LinearMap.id := by
    rw [partialFourierPinv_def, LinearEquiv.apply_symm_apply]
    exact (Matrix.toEuclideanLin W).moorePenroseInverse_comp_of_injective hinj_lin
  ext i j
  have hx := congrArg (fun v ↦ v.ofLp i)
    (LinearMap.congr_fun hcomp (WithLp.toLp 2 (Pi.single j (1 : ℂ))))
  dsimp only [W] at hx
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hx

/-- Pseudoinverse Frobenius norm bound `‖W† M‖_F ≤ σ_min(W)⁻¹ ‖M‖_F`. -/
theorem frobNorm_partialFourierPinv_mul_le {d κ s : ℕ} (hd : Odd d) (hs : Odd s)
    (hs1 : 1 ≤ s) (hsκ : s ≤ 2 * κ - 1) (h2κ : 2 * κ - 1 ≤ d) {γ : Type*} [Fintype γ]
    (M : Matrix (centeredRange (2 * κ - 1)) γ ℂ) :
    frobNorm (partialFourierPinv d κ s h2κ (hsκ.trans h2κ) * M) ≤
      (sigmaMinPartialFourier d κ s h2κ (hsκ.trans h2κ))⁻¹ * frobNorm M := by
  have hsd : s ≤ d := hsκ.trans h2κ
  let A := Matrix.toEuclideanLin (partialFourierMatrix d κ s h2κ hsd)
  have hσ_pos : 0 < sigmaMinPartialFourier d κ s h2κ hsd :=
    sigmaMinPartialFourier_pos hd hs hs1 hsκ h2κ
  have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ (centeredRange s)) = s := by
    rw [finrank_euclideanSpace, Fintype.card_coe, card_centeredRange_of_odd hs]
  have hvec_bound : ∀ y : EuclideanSpace ℂ (centeredRange (2 * κ - 1)),
      ‖A.moorePenroseInverse y‖ ≤ (sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ * ‖y‖ := by
    intro y
    let c : Fin (Module.finrank ℂ (EuclideanSpace ℂ (centeredRange s))) → ℂ := fun i ↦
      ((A.singularValues i ^ 2 : ℝ) : ℂ)⁻¹ * inner ℂ (A (A.rightSingularBasis i)) y
    have hmp_eq : A.moorePenroseInverse y = ∑ i, c i • A.rightSingularBasis i := by
      rw [LinearMap.moorePenroseInverse_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; rw [smul_smul]
    have horth : ‖A.moorePenroseInverse y‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
      rw [hmp_eq, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, A.rightSingularBasis.orthonormal.inner_right_fintype,
        Complex.conj_mul']; norm_cast
    have hsq_vec : ‖A.moorePenroseInverse y‖ ^ 2 ≤
        ((sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ * ‖y‖) ^ 2 := by
      rw [horth, mul_pow]
      have hterm : ∀ i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (centeredRange s))),
          ‖c i‖ ^ 2 ≤ (sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ ^ 2 *
            ‖inner ℂ (A.leftSingularVector i) y‖ ^ 2 := by
        intro i
        have hσi_ge : sigmaMinPartialFourier d κ s h2κ hsd ≤ A.singularValues i :=
          A.singularValues_antitone (by omega : i.1 ≤ s - 1)
        have hσi_pos : 0 < A.singularValues i := hσ_pos.trans_le hσi_ge
        dsimp [c]
        rw [A.apply_rightSingularBasis i, inner_smul_left, RCLike.conj_ofReal,
          norm_mul, norm_mul, norm_inv]
        simp only [Complex.norm_real, RCLike.norm_ofReal, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (A.singularValues i)), abs_of_pos hσi_pos]
        have hcancel : (A.singularValues i ^ 2)⁻¹ * (A.singularValues i *
            ‖inner ℂ (A.leftSingularVector i) y‖) =
          (A.singularValues i)⁻¹ * ‖inner ℂ (A.leftSingularVector i) y‖ := by
          field_simp [hσi_pos.ne']
        rw [hcancel, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ hσ_pos hσi_ge) 2) (sq_nonneg _)
      calc ∑ i, ‖c i‖ ^ 2
          ≤ (sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ ^ 2 *
              ∑ i, ‖inner ℂ (A.leftSingularVector i) y‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hterm i
        _ ≤ (sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ ^ 2 * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (A.sum_norm_inner_leftSingularVector_sq_le y) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hσ_pos.le)
      (norm_nonneg _))).mp hsq_vec
  have hcol_norm : ∀ (α : Type _) [Fintype α] (v : α → ℂ),
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 = ∑ i : α, ‖v i‖ ^ 2 := fun α _ v ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hcol_apply : ∀ (k : γ) (i : centeredRange s),
      (partialFourierPinv d κ s h2κ hsd * M) i k =
        (A.moorePenroseInverse (WithLp.toLp 2 fun j ↦ M j k)) i := fun k i ↦ by
    have h1 : (Matrix.toEuclideanLin (partialFourierPinv d κ s h2κ hsd)
        (WithLp.toLp 2 fun j ↦ M j k)).ofLp i =
        (A.moorePenroseInverse (WithLp.toLp 2 fun j ↦ M j k)).ofLp i := by
      rw [partialFourierPinv_def, LinearEquiv.apply_symm_apply]
    dsimp only [A] at h1
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using h1
  have hsq_mat : frobNorm (partialFourierPinv d κ s h2κ hsd * M) ^ 2 ≤
      ((sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ * frobNorm M) ^ 2 := by
    rw [frobNorm_sq, mul_pow, frobNorm_sq]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    have hlhs : ∑ k : γ, ∑ i : centeredRange s, ‖(partialFourierPinv d κ s h2κ hsd * M) i k‖ ^ 2 =
        ∑ k : γ, ‖A.moorePenroseInverse (WithLp.toLp 2 fun j ↦ M j k)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hcol_norm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcol_apply k i]
    have hrhs : ∑ k : γ, ∑ j : centeredRange (2 * κ - 1), ‖M j k‖ ^ 2 =
        ∑ k : γ, ‖(WithLp.toLp 2 fun j ↦ M j k :
          EuclideanSpace ℂ (centeredRange (2 * κ - 1)))‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ (hcol_norm _ _).symm
    rw [hlhs, hrhs]
    calc ∑ k : γ, ‖A.moorePenroseInverse (WithLp.toLp 2 fun j ↦ M j k)‖ ^ 2
        ≤ ∑ k : γ, ((sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ *
            ‖(WithLp.toLp 2 fun j ↦ M j k : EuclideanSpace ℂ (centeredRange (2 * κ - 1)))‖) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hvec_bound _) 2
      _ = (sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ ^ 2 *
            ∑ k : γ, ‖(WithLp.toLp 2 fun j ↦ M j k :
              EuclideanSpace ℂ (centeredRange (2 * κ - 1)))‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
  exact (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (inv_nonneg.mpr hσ_pos.le)
    (frobNorm_nonneg _))).mp hsq_mat

/-- Pseudoinverse decomposition `V = W† C + W† D` for `x = vecX f d s`. -/
theorem compactMatV_eq_partialFourierPinv_mul_add {m_tilde : ℝ → ℂ} {b : ℝ}
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (f : ℝ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d) (hs : Odd s)
    (hs1 : 1 ≤ s) (hK : K ∣ d) (hK_eq : K = Nat.floor (b * (d : ℝ) / Real.pi) + κ)
    (hκ2 : 2 ≤ κ) (h2s : 2 * s - 1 ≤ d) (hsκ : s ≤ 2 * κ - 1) (h2κ : 2 * κ - 1 ≤ d)
    (h2κK : 2 * κ - 1 ≤ K) (hmu2 : 0 < mu2 m_tilde κ s d) :
    compactMatV (vecX f d s) d s =
      partialFourierPinv d κ s h2κ (hsκ.trans h2κ) * compactMatC m_tilde Y hK h2s h2κK +
        partialFourierPinv d κ s h2κ (hsκ.trans h2κ) *
          compactMatD m_tilde (vecX f d s) Y hK h2s h2κK := by
  have hsd : s ≤ d := hsκ.trans h2κ
  calc compactMatV (vecX f d s) d s
      = (partialFourierPinv d κ s h2κ hsd * partialFourierMatrix d κ s h2κ hsd) *
          compactMatV (vecX f d s) d s := by
        rw [partialFourierPinv_mul_partialFourierMatrix hd hs hs1 hsκ h2κ, Matrix.one_mul]
    _ = partialFourierPinv d κ s h2κ hsd * compactMatB (vecX f d s) d κ s := by
        rw [Matrix.mul_assoc, partialFourierMatrix_mul_compactMatV hd hs h2κ hsd f]
    _ = _ := by
        rw [compactMatB_eq_add_compactMatD hm_supp (vecX f d s) Y hd hK hK_eq hκ2 h2s h2κK hmu2,
          Matrix.mul_add]

/-- Band-lifting operator `Λ : ℂ^{s × (2s - 1)} → ℂ^{d × d}` mapping `(Λ M)_{i, j} = M_{i, j - i}`
for `i ∈ [s]_c` and `j - i ∈ [2s - 1]_c`, and `0` otherwise. -/
@[expose] def liftBand (d s : ℕ) (_hd : 0 < d)
    (M : Matrix (centeredRange s) (centeredRange (2 * s - 1)) ℂ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.1 ∈ centeredRange s then
      if hji : j.1 - i.1 ∈ centeredRange (2 * s - 1) then
        M ⟨i.1, hi⟩ ⟨j.1 - i.1, hji⟩
      else 0
    else 0

/-- Pointwise entry formula for `liftBand`. -/
@[simp, grind =]
theorem liftBand_apply (d s : ℕ) (hd : 0 < d)
    (M : Matrix (centeredRange s) (centeredRange (2 * s - 1)) ℂ)
    (i j : centeredRange d) :
    liftBand d s hd M i j =
      if hi : i.1 ∈ centeredRange s then
        if hji : j.1 - i.1 ∈ centeredRange (2 * s - 1) then
          M ⟨i.1, hi⟩ ⟨j.1 - i.1, hji⟩
        else 0
      else 0 := rfl

/-- Additivity of `liftBand`. -/
theorem liftBand_add (d s : ℕ) (hd : 0 < d)
    (M N : Matrix (centeredRange s) (centeredRange (2 * s - 1)) ℂ) :
    liftBand d s hd (M + N) = liftBand d s hd M + liftBand d s hd N := by
  ext i j; simp only [liftBand_apply, Matrix.add_apply]; split_ifs <;> simp

/-- `liftBand` does not increase Frobenius norm. -/
theorem frobNorm_liftBand_le (d s : ℕ) (hd : 0 < d)
    (M : Matrix (centeredRange s) (centeredRange (2 * s - 1)) ℂ) :
    frobNorm (liftBand d s hd M) ≤ frobNorm M := by
  have hrow : ∀ i : centeredRange d,
      ∑ j : centeredRange d, ‖liftBand d s hd M i j‖ ^ 2 ≤
        if hi : i.1 ∈ centeredRange s then
          ∑ k : centeredRange (2 * s - 1), ‖M ⟨i.1, hi⟩ k‖ ^ 2
        else 0 := by
    intro i; by_cases hi : i.1 ∈ centeredRange s
    · simp only [hi, ↓reduceDIte, liftBand_apply]
      have hterm : ∀ j : centeredRange d,
          ‖(if hji : j.1 - i.1 ∈ centeredRange (2 * s - 1) then
            M ⟨i.1, hi⟩ ⟨j.1 - i.1, hji⟩ else 0)‖ ^ 2 ≤
          ∑ k : centeredRange (2 * s - 1),
            if j.1 - i.1 = k.1 then ‖M ⟨i.1, hi⟩ k‖ ^ 2 else 0 := fun j ↦ by
        split_ifs with hji
        · exact (Finset.single_le_sum (f := fun k : centeredRange (2 * s - 1) ↦
              if j.1 - i.1 = k.1 then ‖M ⟨i.1, hi⟩ k‖ ^ 2 else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ⟨j.1 - i.1, hji⟩)).trans_eq'
            (by simp)
        · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      calc ∑ j : centeredRange d, _
          ≤ ∑ j : centeredRange d, ∑ k : centeredRange (2 * s - 1),
              if j.1 - i.1 = k.1 then ‖M ⟨i.1, hi⟩ k‖ ^ 2 else 0 :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ∑ k : centeredRange (2 * s - 1), ∑ j : centeredRange d,
              if j.1 - i.1 = k.1 then ‖M ⟨i.1, hi⟩ k‖ ^ 2 else 0 := Finset.sum_comm
        _ ≤ ∑ k : centeredRange (2 * s - 1), ‖M ⟨i.1, hi⟩ k‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hik : i.1 + k.1 ∈ centeredRange d
            · rw [Finset.sum_eq_single ⟨i.1 + k.1, hik⟩]
              · simp
              · intro j _ hj
                have hne : j.1 - i.1 ≠ k.1 := fun heq ↦ hj (Subtype.ext (by dsimp; omega))
                simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · have h0 : ∀ j ∈ (Finset.univ : Finset (centeredRange d)),
                  (if j.1 - i.1 = k.1 then ‖M ⟨i.1, hi⟩ k‖ ^ 2 else 0) = 0 := fun j _ ↦ by
                have hne : j.1 - i.1 ≠ k.1 := fun heq ↦
                  hik (by have := j.2; rwa [← show j.1 = i.1 + k.1 by omega])
                simp [hne]
              rw [Finset.sum_eq_zero h0]; positivity
    · simp [hi]
  have hsq : frobNorm (liftBand d s hd M) ^ 2 ≤ frobNorm M ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq]
    calc ∑ i : centeredRange d, ∑ j : centeredRange d, ‖liftBand d s hd M i j‖ ^ 2
        ≤ ∑ i : centeredRange d,
            if hi : i.1 ∈ centeredRange s then
              ∑ k : centeredRange (2 * s - 1), ‖M ⟨i.1, hi⟩ k‖ ^ 2
            else 0 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ ≤ ∑ i : centeredRange d, ∑ i' : centeredRange s,
            if i.1 = i'.1 then ∑ k : centeredRange (2 * s - 1), ‖M i' k‖ ^ 2 else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · exact (Finset.single_le_sum (f := fun i' : centeredRange s ↦
                if i.1 = i'.1 then ∑ k : centeredRange (2 * s - 1), ‖M i' k‖ ^ 2 else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ⟨i.1, hi⟩)).trans_eq'
              (by simp)
          · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      _ = ∑ i' : centeredRange s, ∑ i : centeredRange d,
            if i.1 = i'.1 then ∑ k : centeredRange (2 * s - 1), ‖M i' k‖ ^ 2 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ i' : centeredRange s, ∑ k : centeredRange (2 * s - 1), ‖M i' k‖ ^ 2 := by
          refine Finset.sum_le_sum fun i' _ ↦ ?_
          by_cases hi' : i'.1 ∈ centeredRange d
          · rw [Finset.sum_eq_single ⟨i'.1, hi'⟩]
            · simp
            · intro i _ hi; simp [show i.1 ≠ i'.1 from fun heq ↦ hi (Subtype.ext heq)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · have h0 : ∀ i ∈ (Finset.univ : Finset (centeredRange d)),
                (if i.1 = i'.1 then ∑ k : centeredRange (2 * s - 1), ‖M i' k‖ ^ 2 else 0) = 0 :=
              fun i _ ↦ by simp [show i.1 ≠ i'.1 from fun heq ↦ hi' (heq ▸ i.2)]
            rw [Finset.sum_eq_zero h0]; positivity
  exact (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

/-- Exact band-lifting identity `T_{2s - 1}(x̂ x̂*) = Λ(V)` for `x = vecX f d s`. -/
theorem bandRestrict_dftAutocorr_eq_liftBand {d s : ℕ} (hd : Odd d) (hs : Odd s)
    (hs1 : 1 ≤ s) (hsd : s ≤ d) (f : ℝ → ℂ) :
    bandRestrict (2 * s - 1) d
        (Matrix.of fun i j : centeredRange d ↦
          dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) =
      liftBand d s hd.pos (compactMatV (vecX f d s) d s) := by
  ext i j
  rw [bandRestrict_apply, Matrix.of_apply, liftBand_apply]
  by_cases hi : i.1 ∈ centeredRange s
  · by_cases hj : j.1 ∈ centeredRange s
    · have hi' := abs_le.mp ((mem_centeredRange_iff_abs_of_odd hs).mp hi)
      have hj' := abs_le.mp ((mem_centeredRange_iff_abs_of_odd hs).mp hj)
      have h2s_odd : Odd (2 * s - 1) := ⟨s - 1, by omega⟩
      have hband : |i.1 - j.1| ≤ ((2 * s - 1 : ℕ) : ℤ) - 1 := by
        rw [abs_le]; constructor <;> omega
      have hji : j.1 - i.1 ∈ centeredRange (2 * s - 1) := by
        rw [mem_centeredRange_iff_abs_of_odd h2s_odd, abs_le]; constructor <;> omega
      simp [hi, hband, hji, compactMatV_apply, circShift_apply, add_sub_cancel,
        modCentered_eq_self hd j.2]
    · have hzj : dftVec d (vecX f d s) j.1 = 0 := by
        rw [dftVec_vecX_eq_fourierCoeffPi hd hs hsd f j.2]; simp [hj]
      simp [hi, hzj, compactMatV_apply, circShift_apply, add_sub_cancel,
        modCentered_eq_self hd j.2]
  · have hzi : dftVec d (vecX f d s) i.1 = 0 := by
      rw [dftVec_vecX_eq_fourierCoeffPi hd hs hsd f i.2]; simp [hi]
    simp [hi, hzi]

/-- Approximating matrix `A = H(Λ(W† C))` (Eq. (35)). -/
@[expose] noncomputable def compactApproxMatrix (m_tilde : ℝ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d) (hK : K ∣ d)
    (hs : s ≤ d) (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ d) (h2κK : 2 * κ - 1 ≤ K) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  hermitianize (liftBand d s hd.pos
    (partialFourierPinv d κ s h2κ hs * compactMatC m_tilde Y hK h2s h2κK))

/-- Noise matrix `N = H(Λ(W† D))` (Eq. (35)). -/
@[expose] noncomputable def compactNoiseMatrix (m_tilde : ℝ → ℂ) (x : ℤ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d) (hK : K ∣ d)
    (hs : s ≤ d) (h2s : 2 * s - 1 ≤ d) (h2κ : 2 * κ - 1 ≤ d) (h2κK : 2 * κ - 1 ≤ K) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  hermitianize (liftBand d s hd.pos
    (partialFourierPinv d κ s h2κ hs * compactMatD m_tilde x Y hK h2s h2κK))

/-- Exact decomposition `T_{2s - 1}(x̂ x̂*) = A + N` (Eq. (34)) under compactly
supported masks. -/
theorem bandRestrict_dftAutocorr_eq_compactApprox_add_compactNoise {m_tilde : ℝ → ℂ} {b : ℝ}
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (f : ℝ → ℂ) {d K κ s : ℕ}
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d) (hs : Odd s)
    (hs1 : 1 ≤ s) (hK : K ∣ d) (hK_eq : K = Nat.floor (b * (d : ℝ) / Real.pi) + κ)
    (hκ2 : 2 ≤ κ) (h2s : 2 * s - 1 ≤ d) (hsκ : s ≤ 2 * κ - 1) (h2κ : 2 * κ - 1 ≤ d)
    (h2κK : 2 * κ - 1 ≤ K) (hmu2 : 0 < mu2 m_tilde κ s d) :
    bandRestrict (2 * s - 1) d
        (Matrix.of fun i j : centeredRange d ↦
          dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)) =
      compactApproxMatrix m_tilde Y hd hK (hsκ.trans h2κ) h2s h2κ h2κK +
        compactNoiseMatrix m_tilde (vecX f d s) Y hd hK (hsκ.trans h2κ) h2s h2κ h2κK := by
  have hsd : s ≤ d := hsκ.trans h2κ
  let M : Matrix (centeredRange d) (centeredRange d) ℂ :=
    Matrix.of fun i j ↦ dftVec d (vecX f d s) i.1 * star (dftVec d (vecX f d s) j.1)
  have hM_herm : M.IsHermitian := by
    ext i j; simp [M, Matrix.conjTranspose_apply, mul_comm]
  rw [← hermitianize_eq_self_of_isHermitian (bandRestrict_isHermitian hM_herm),
    bandRestrict_dftAutocorr_eq_liftBand hd hs hs1 hsd f,
    compactMatV_eq_partialFourierPinv_mul_add hm_supp f Y hd hs hs1 hK hK_eq hκ2 h2s hsκ h2κ
      h2κK hmu2,
    liftBand_add]
  ext i j; simp [compactApproxMatrix, compactNoiseMatrix]; ring

/-- Bound on `‖N‖_F` in terms of the Wigner-transformed error `‖Ẽ‖_F`. -/
theorem frobNorm_compactNoiseMatrix_le_of_wignerError (m_tilde : ℝ → ℂ) (x : ℤ → ℂ)
    {d K κ s : ℕ} (Y : Matrix (centeredRange d) (centeredRange d) ℂ) (hd : Odd d) (hs : Odd s)
    (hs1 : 1 ≤ s) (hK : K ∣ d) (h2s : 2 * s - 1 ≤ d) (hsκ : s ≤ 2 * κ - 1)
    (h2κ : 2 * κ - 1 ≤ d) (h2κK : 2 * κ - 1 ≤ K) (hmu2 : 0 < mu2 m_tilde κ s d) :
    frobNorm (compactNoiseMatrix m_tilde x Y hd hK (hsκ.trans h2κ) h2s h2κ h2κK) ≤
      (4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d *
          sigmaMinPartialFourier d κ s h2κ (hsκ.trans h2κ))⁻¹ *
        frobNorm (wignerTransform K d
          (subsampleMatrix hK dvd_rfl (Y - measTPrime x (vecZ m_tilde d) d))) := by
  have hsd : s ≤ d := hsκ.trans h2κ
  have hσ_pos : 0 < sigmaMinPartialFourier d κ s h2κ hsd :=
    sigmaMinPartialFourier_pos hd hs hs1 hsκ h2κ
  have h1 := frobNorm_hermitianize_le (liftBand d s hd.pos
    (partialFourierPinv d κ s h2κ hsd * compactMatD m_tilde x Y hK h2s h2κK))
  have h2 := frobNorm_liftBand_le d s hd.pos
    (partialFourierPinv d κ s h2κ hsd * compactMatD m_tilde x Y hK h2s h2κK)
  have h3 := frobNorm_partialFourierPinv_mul_le hd hs hs1 hsκ h2κ
    (compactMatD m_tilde x Y hK h2s h2κK)
  have h4 := frobNorm_compactMatD_le m_tilde x Y hd hK h2s h2κK hmu2
  calc frobNorm (compactNoiseMatrix m_tilde x Y hd hK hsd h2s h2κ h2κK)
      ≤ frobNorm (partialFourierPinv d κ s h2κ hsd * compactMatD m_tilde x Y hK h2s h2κK) :=
        h1.trans h2
    _ ≤ (sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ *
          frobNorm (compactMatD m_tilde x Y hK h2s h2κK) := h3
    _ ≤ (sigmaMinPartialFourier d κ s h2κ hsd)⁻¹ *
          ((4 * Real.pi ^ 2 * (d : ℝ) * mu2 m_tilde κ s d)⁻¹ *
            frobNorm (wignerTransform K d
              (subsampleMatrix hK dvd_rfl (Y - measTPrime x (vecZ m_tilde d) d)))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- Final Frobenius noise bound (Eq. (36)) under Assumption 2:
`‖N‖_F ≤ C_{f,m} / (d μ₂ σ_min(W)) ((1 / s)^{k - 1} + (1 / r)^{k - 1} + ‖η_{K,d}‖_F / √(K d))`.
-/
theorem frobNorm_compactNoiseMatrix_le {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ} {a b : ℝ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hf_a : Function.support f ⊆ Set.Ioo (-a) a) (hm : ContDiff ℝ k m_tilde)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (hb : b ≤ Real.pi)
    (hab : a + b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s K κ : ℕ} (hd : Odd d) (_hr : Odd r) (_hs : Odd s)
      (_hs1 : 1 ≤ s) (_hs2 : 2 ≤ s) (_hr2 : 2 ≤ r) (_hrs : r + s < d) (hK : K ∣ d)
      (h2s : 2 * s - 1 ≤ d) (hsκ : s ≤ 2 * κ - 1) (h2κ : 2 * κ - 1 ≤ d) (h2κK : 2 * κ - 1 ≤ K)
      (_hmu2 : 0 < mu2 m_tilde κ s d) {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f m_tilde d + η →
      frobNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK (hsκ.trans h2κ) h2s
        h2κ h2κK) ≤
        C_fm * ((d : ℝ) * mu2 m_tilde κ s d *
            sigmaMinPartialFourier d κ s h2κ (hsκ.trans h2κ))⁻¹ *
          (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1) +
            (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)) := by
  obtain ⟨C₀, hC₀_pos, hE⟩ :=
    frobNorm_wignerTransform_sub_le_of_compact hk hf hf_supp hf_a hm hm_supp hb hab
  refine ⟨max C₀ 1, by positivity, fun {d r s K κ} hd hr hs hs1 hs2 hr2 hrs hK h2s hsκ h2κ h2κK hmu2
    {Y η} hY ↦ ?_⟩
  have hsd : s ≤ d := hsκ.trans h2κ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hσ_pos : 0 < sigmaMinPartialFourier d κ s h2κ hsd :=
    sigmaMinPartialFourier_pos hd hs hs1 hsκ h2κ
  set α : ℝ := ((d : ℝ) * mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ hsd)⁻¹
  set E₁ : ℝ := ((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1)
  set E₂ : ℝ := (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hE₁_nn : 0 ≤ E₁ :=
    add_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  have hE₂_nn : 0 ≤ E₂ := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (frobNorm_nonneg _)
  have h4pi_le : (4 * Real.pi ^ 2)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; nlinarith [Real.two_le_pi]
  have h1 := frobNorm_compactNoiseMatrix_le_of_wignerError m_tilde (vecX f d s) Y
    hd hs hs1 hK h2s hsκ h2κ h2κK hmu2
  have h2 := hE hd hr hs hrs hs2 hr2 hK dvd_rfl hY
  have hsum_le : C₀ * E₁ + E₂ ≤ (max C₀ 1) * (E₁ + E₂) := by
    have hA : C₀ * E₁ ≤ max C₀ 1 * E₁ := mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hE₁_nn
    have hB : E₂ ≤ max C₀ 1 * E₂ := le_mul_of_one_le_left hE₂_nn (le_max_right C₀ 1)
    linarith [show max C₀ 1 * (E₁ + E₂) = max C₀ 1 * E₁ + max C₀ 1 * E₂ by ring]
  calc frobNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK)
      ≤ ((4 * Real.pi ^ 2)⁻¹ * α) *
          frobNorm (wignerTransform K d (subsampleMatrix hK dvd_rfl
            (Y - measTPrime (vecX f d s) (vecZ m_tilde d) d))) := by
        convert h1 using 2; dsimp [α]; rw [← mul_inv]; congr 1; ring
    _ ≤ ((4 * Real.pi ^ 2)⁻¹ * α) * (C₀ * E₁ + E₂) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (1 * α) * (C₀ * E₁ + E₂) := by gcongr
    _ ≤ α * (max C₀ 1 * (E₁ + E₂)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hsum_le hα_pos.le
    _ = max C₀ 1 * α * (E₁ + E₂) := by ring

/-- Sharp Frobenius noise bound under Assumption 2 improving the discretization error exponent
from `k - 1` to `k`:
`‖N‖_F ≤ C_{f,m} / (d μ₂ σ_min(W)) ((1 / s)^k + (1 / r)^k + ‖η_{K,d}‖_F / √(K d))`. -/
theorem frobNorm_compactNoiseMatrix_le_sharp {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ}
    {a b : ℝ} (hf : ContDiff ℝ k f)
    (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hf_a : Function.support f ⊆ Set.Ioo (-a) a) (hm : ContDiff ℝ k m_tilde)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (hb : b ≤ Real.pi)
    (hab : a + b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s K κ : ℕ} (hd : Odd d) (_hr : Odd r) (_hs : Odd s)
      (_hs1 : 1 ≤ s) (_hs2 : 2 ≤ s) (_hr2 : 2 ≤ r) (_hrs : r + s < d) (hK : K ∣ d)
      (h2s : 2 * s - 1 ≤ d) (hsκ : s ≤ 2 * κ - 1) (h2κ : 2 * κ - 1 ≤ d) (h2κK : 2 * κ - 1 ≤ K)
      (_hmu2 : 0 < mu2 m_tilde κ s d) {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f m_tilde d + η →
      frobNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK (hsκ.trans h2κ) h2s
        h2κ h2κK) ≤
        C_fm * ((d : ℝ) * mu2 m_tilde κ s d *
            sigmaMinPartialFourier d κ s h2κ (hsκ.trans h2κ))⁻¹ *
          (((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k +
            (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)) := by
  obtain ⟨C₀, hC₀_pos, hE⟩ :=
    frobNorm_wignerTransform_sub_le_of_compact_sharp hk hf hf_supp hf_a hm hm_supp hb hab
  refine ⟨max C₀ 1, by positivity, fun {d r s K κ} hd hr hs hs1 hs2 hr2 hrs hK h2s hsκ h2κ
    h2κK hmu2 {Y η} hY ↦ ?_⟩
  have hsd : s ≤ d := hsκ.trans h2κ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hσ_pos : 0 < sigmaMinPartialFourier d κ s h2κ hsd :=
    sigmaMinPartialFourier_pos hd hs hs1 hsκ h2κ
  set α : ℝ := ((d : ℝ) * mu2 m_tilde κ s d * sigmaMinPartialFourier d κ s h2κ hsd)⁻¹
  set E₁ : ℝ := ((s : ℝ)⁻¹) ^ k + ((r : ℝ)⁻¹) ^ k
  set E₂ : ℝ := (Real.sqrt ((K * d : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK dvd_rfl η)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hE₁_nn : 0 ≤ E₁ :=
    add_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  have hE₂_nn : 0 ≤ E₂ := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (frobNorm_nonneg _)
  have h4pi_le : (4 * Real.pi ^ 2)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; nlinarith [Real.two_le_pi]
  have h1 := frobNorm_compactNoiseMatrix_le_of_wignerError m_tilde (vecX f d s) Y
    hd hs hs1 hK h2s hsκ h2κ h2κK hmu2
  have h2 := hE hd hr hs hrs hs2 hr2 hK dvd_rfl hY
  have hsum_le : C₀ * E₁ + E₂ ≤ (max C₀ 1) * (E₁ + E₂) := by
    have hA : C₀ * E₁ ≤ max C₀ 1 * E₁ := mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hE₁_nn
    have hB : E₂ ≤ max C₀ 1 * E₂ := le_mul_of_one_le_left hE₂_nn (le_max_right C₀ 1)
    linarith [show max C₀ 1 * (E₁ + E₂) = max C₀ 1 * E₁ + max C₀ 1 * E₂ by ring]
  calc frobNorm (compactNoiseMatrix m_tilde (vecX f d s) Y hd hK hsd h2s h2κ h2κK)
      ≤ ((4 * Real.pi ^ 2)⁻¹ * α) *
          frobNorm (wignerTransform K d (subsampleMatrix hK dvd_rfl
            (Y - measTPrime (vecX f d s) (vecZ m_tilde d) d))) := by
        convert h1 using 2; dsimp [α]; rw [← mul_inv]; congr 1; ring
    _ ≤ ((4 * Real.pi ^ 2)⁻¹ * α) * (C₀ * E₁ + E₂) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (1 * α) * (C₀ * E₁ + E₂) := by gcongr
    _ ≤ α * (max C₀ 1 * (E₁ + E₂)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hsum_le hα_pos.le
    _ = max C₀ 1 * α * (E₁ + E₂) := by ring

end PartialFourierAndLifting

end Papers.arxiv_2106_02517
