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

/-!
# Wigner Deconvolution Under Trigonometric Polynomial Masks

Formalization of Section 3.1 and Appendix B (Proposition 1) of *Phase Retrieval for
$L^2([-\pi,\pi])$ via the Provably Accurate and Noise Robust Numerical Inversion of Spectrogram
Measurements* (`arXiv:2106.02517`).

## Main declarations

* `Papers.arxiv_2106_02517.dftVec_vecZ_trigPolyMask`,
  `Papers.arxiv_2106_02517.dftVec_vecZ_trigPolyMask_mul_circShift_eq_zero`,
  `Papers.arxiv_2106_02517.wignerTransform_subsampleMatrix_measTPrime_trigPoly_eq`: DFT
  localization of trigonometric polynomial masks and the single-aliasing identity (Eq. (15)).
* `Papers.arxiv_2106_02517.mu1`, `Papers.arxiv_2106_02517.mu1_ge_of_decreasing`,
  `Papers.arxiv_2106_02517.exists_trigPolyMask_coeffs_lower_bound`: mask-dependent constant
  `\mu_1` (Eq. (16)), lower bound under decreasing amplitudes (Proposition 1), and constructive
  mask existence.
* `Papers.arxiv_2106_02517.trigPolyWignerMatrix`,
  `Papers.arxiv_2106_02517.trigPolyNoiseRaw`, `Papers.arxiv_2106_02517.trigPolyApproxMatrix`,
  `Papers.arxiv_2106_02517.trigPolyNoiseMatrix`,
  `Papers.arxiv_2106_02517.bandRestrict_dftAutocorr_eq_trigPolyApprox_add_noise`,
  `Papers.arxiv_2106_02517.frobNorm_trigPolyNoiseMatrix_le`: banded Fourier autocorrelation
  recovery Eq. (24) and Frobenius noise bounds (Eqs. (22), (26)).

## Source correspondence

* `arXiv_main.tex`: Sec 3.1 (Eq. (15), Eq. (16), Proposition 1, Eq. (21), Eq. (22), Eq. (24),
  Eq. (25), Eq. (26)); App B (proof of Proposition 1).

## Formalization notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2106_02517

/-! ### 1. DFT of Trigonometric Polynomial Masks and Single Aliasing -/

section SingleAliasing

private lemma odd_of_dvd' {d K : ℕ} (hd : Odd d) (hK : K ∣ d) : Odd K := by
  obtain ⟨m, rfl⟩ := hK
  exact (Nat.odd_mul.mp hd).1

private lemma eq_zero_of_dvd_of_abs_lt' {d : ℕ} {x : ℤ} (hdiv : (d : ℤ) ∣ x)
    (hlt : |x| < (d : ℤ)) : x = 0 := by
  obtain ⟨q, hq⟩ := hdiv
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [hq]
  · have hge : (d : ℤ) ≤ |(d : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
      nlinarith [Int.natCast_nonneg d, Int.one_le_abs hq0]
    rw [← hq] at hge
    linarith

private lemma modCentered_eq_self_of_abs_sub_lt {d : ℕ} (a : ℤ)
    (hlt : |modCentered d a - a| < (d : ℤ)) : modCentered d a = a := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (modCentered_modeq d a).symm
  linarith [eq_zero_of_dvd_of_abs_lt' (⟨t, ht⟩ : (d : ℤ) ∣ (modCentered d a - a)) hlt]

private lemma norm_cexp_neg_two_pi_I_mul_div' (q u : ℤ) (d : ℕ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * q * u / d)‖ = 1 := by
  rw [show (-2 * Real.pi * Complex.I * (q : ℂ) * (u : ℂ) / (d : ℂ)) =
      ((-2 * Real.pi * (q : ℝ) * (u : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma sum_centeredRange_ite_mem {d : ℕ} {I : Finset ℤ} (hI : I ⊆ centeredRange d)
    (g : ℤ → ℂ) :
    (∑ r ∈ centeredRange d, if r ∈ I then g r else 0) = ∑ r ∈ I, g r := by
  rw [← Finset.sum_subset hI (fun r _ hr ↦ by simp [hr])]
  exact Finset.sum_congr rfl fun r hr ↦ by simp [hr]

/-- For odd `d` and even `ρ` with `ρ + 1 ≤ d`, the DFT of `vecZ (trigPolyMask c ρ) d` on `[d]_c`
coincides with `c` on `[ρ + 1]_c` and vanishes outside `[ρ + 1]_c`. -/
theorem dftVec_vecZ_trigPolyMask {d ρ : ℕ} (hd : Odd d) (hρ : Even ρ) (hρd : ρ + 1 ≤ d)
    (c : ℤ → ℂ) {q : ℤ} (hq : q ∈ centeredRange d) :
    dftVec d (vecZ (trigPolyMask c ρ) d) q = if q ∈ centeredRange (ρ + 1) then c q else 0 := by
  have hxz : vecX (trigPolyMask c ρ) d (ρ + 1) = vecZ (trigPolyMask c ρ) d := by
    ext p
    rw [vecX_apply, vecZ_apply, fourierProj_trigPolyMask_eq_self c le_rfl]
  rw [← hxz, dftVec_vecX_eq_fourierCoeffPi hd hρ.add_one hρd (trigPolyMask c ρ) hq]
  simp only [fourierCoeffPi_trigPolyMask]
  split_ifs <;> rfl

/-- Alias-cancellation property (Eq. (15)): when `L = ρ + κ` divides `d` with
`Even ρ`, `2 ≤ κ ≤ ρ`, `Odd d`, and `ℓ ∈ [2κ - 1]_c`, every nonzero alias `q ∈ [d / L]_c \ {0}`
annihilates `ẑ ∘ S_{ℓ - qL} \overline{ẑ}` on `[d]_c`. -/
theorem dftVec_vecZ_trigPolyMask_mul_circShift_eq_zero {ρ κ d L : ℕ} (hρ : Even ρ)
    (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ) (hd : Odd d) (hL_eq : L = ρ + κ) (hL : L ∣ d)
    (c : ℤ → ℂ) {ℓ : ℤ} (hℓ : ℓ ∈ centeredRange (2 * κ - 1))
    {q : ℤ} (hq : q ∈ centeredRange (d / L)) (hq0 : q ≠ 0)
    {p : ℤ} (hp : p ∈ centeredRange d) :
    dftVec d (vecZ (trigPolyMask c ρ) d) p *
      circShift d (ℓ - q * (L : ℤ))
        (fun u ↦ star (dftVec d (vecZ (trigPolyMask c ρ) d) u)) p = 0 := by
  have hL_odd : Odd L := odd_of_dvd' hd hL
  have hML_odd : Odd (d / L) := odd_of_dvd' hd (Nat.div_dvd_of_dvd hL)
  have hL_le_d : L ≤ d := Nat.le_of_dvd hd.pos hL
  have hρd : ρ + 1 ≤ d := by omega
  let r : ℤ := modCentered d (p + (ℓ - q * (L : ℤ)))
  have hr_mem : r ∈ centeredRange d := modCentered_mem hd.pos _
  rw [circShift_apply]
  change dftVec d (vecZ (trigPolyMask c ρ) d) p *
    star (dftVec d (vecZ (trigPolyMask c ρ) d) r) = 0
  rw [dftVec_vecZ_trigPolyMask hd hρ hρd c hp, dftVec_vecZ_trigPolyMask hd hρ hρd c hr_mem]
  split_ifs with hp_supp hr_supp
  · exfalso
    obtain ⟨m, hm⟩ := hρ; obtain rfl : ρ = 2 * m := by omega
    rw [mem_centeredRange_iff] at hp_supp hr_supp hℓ
    have hdiv2m : (2 * m + 1) / 2 = m := by omega
    have hdiv2k : (2 * κ - 1) / 2 = κ - 1 := by omega
    rw [hdiv2m] at hp_supp hr_supp; rw [hdiv2k] at hℓ
    have hℓ_bound : -((κ : ℤ) - 1) ≤ ℓ ∧ ℓ ≤ (κ : ℤ) - 1 := by omega
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (modCentered_modeq d (p + (ℓ - q * (L : ℤ)))).symm
    have hd_eq : (d : ℤ) = (L : ℤ) * ((d / L : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hL).symm
    have hrel : p - r + ℓ = (L : ℤ) * (q - ((d / L : ℕ) : ℤ) * t) := by
      have h1 : r - (p + (ℓ - q * (L : ℤ))) = (L : ℤ) * ((d / L : ℕ) : ℤ) * t := by
        rw [hd_eq] at ht; exact ht
      linear_combination -h1
    have hL_pos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL_odd.pos
    have hL_cast : (L : ℤ) = 2 * (m : ℤ) + (κ : ℤ) := by exact_mod_cast hL_eq
    have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    have hκ_nonneg : (0 : ℤ) ≤ (κ : ℤ) := Int.natCast_nonneg κ
    have hvanish : q - ((d / L : ℕ) : ℤ) * t = 0 := by nlinarith
    have hdvd_q : ((d / L : ℕ) : ℤ) ∣ q := ⟨t, by linarith⟩
    have hq_lt : |q| < ((d / L : ℕ) : ℤ) := by
      rw [mem_centeredRange_iff_abs_of_odd hML_odd] at hq
      rw [abs_lt]; rw [abs_le] at hq; omega
    exact hq0 (eq_zero_of_dvd_of_abs_lt' hdvd_q hq_lt)
  · simp
  · simp
  · simp

/-- Single-aliasing Fourier identity (Eq. (15) for `T'`): when `K = d` and
`L = ρ + κ` divides `d` (`Even ρ`, `2 ≤ κ ≤ ρ`, `Odd d`), for all `ℓ ∈ [2κ - 1]_c` and
`ω ∈ [d]_c`,
`(F_L (T'_{d,L})ᵀ F_dᵀ)_{ℓ,ω} = 4π² d (F_d(x̂ ∘ S_{-ℓ} x̂̄))_ω (F_d(ẑ ∘ S_ℓ ẑ̄))_ω`. -/
theorem wignerTransform_subsampleMatrix_measTPrime_trigPoly_eq {ρ κ d L : ℕ} (hρ : Even ρ)
    (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ) (hd : Odd d) (hL_eq : L = ρ + κ) (hL : L ∣ d)
    (x : ℤ → ℂ) (c : ℤ → ℂ) (ℓ : centeredRange (2 * κ - 1)) (ω : centeredRange d) :
    wignerTransform d L
        (subsampleMatrix dvd_rfl hL (measTPrime x (vecZ (trigPolyMask c ρ) d) d))
        ⟨ℓ.1, centeredRange_mono (by omega : 2 * κ - 1 ≤ L) ℓ.2⟩ ω =
      (4 * (Real.pi : ℂ) ^ 2 * d) *
        dftVec d (fun r ↦ dftVec d x r * circShift d (-ℓ.1) (fun u ↦ star (dftVec d x u)) r) ω.1 *
        dftVec d (fun r ↦ dftVec d (vecZ (trigPolyMask c ρ) d) r *
          circShift d ℓ.1 (fun u ↦ star (dftVec d (vecZ (trigPolyMask c ρ) d) u)) r) ω.1 := by
  let z := vecZ (trigPolyMask c ρ) d
  let ℓL : centeredRange L := ⟨ℓ.1, centeredRange_mono (by omega : 2 * κ - 1 ≤ L) ℓ.2⟩
  rw [wignerTransform_subsampleMatrix_measTPrime_eq_fourier hd dvd_rfl hL x z ℓL ω]
  have hdd : centeredRange (d / d) = ({0} : Finset ℤ) := by
    rw [Nat.div_self hd.pos, centeredRange_def]
    ext a; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  have hinner : ∀ q ∈ centeredRange (d / L),
      (∑ p ∈ centeredRange (d / d),
        dftVec d (fun r ↦ dftVec d x r *
          circShift d (q * (L : ℤ) - ℓL.1) (fun u ↦ star (dftVec d x u)) r)
          (ω.1 - p * (d : ℤ)) *
        dftVec d (fun r ↦ dftVec d z r *
          circShift d (ℓL.1 - q * (L : ℤ)) (fun u ↦ star (dftVec d z u)) r)
          (ω.1 - p * (d : ℤ))) =
      if q = 0 then
        dftVec d (fun r ↦ dftVec d x r * circShift d (-ℓ.1) (fun u ↦ star (dftVec d x u)) r) ω.1 *
        dftVec d (fun r ↦ dftVec d z r * circShift d ℓ.1 (fun u ↦ star (dftVec d z u)) r) ω.1
      else 0 := fun q hq ↦ by
    rw [hdd, Finset.sum_singleton]; simp only [zero_mul, sub_zero, ℓL]
    split_ifs with hq0
    · subst hq0; simp only [zero_mul, zero_sub, sub_zero]
    · have hz_zero : dftVec d (fun r ↦ dftVec d z r *
          circShift d (ℓ.1 - q * (L : ℤ)) (fun u ↦ star (dftVec d z u)) r) ω.1 = 0 := by
        rw [dftVec_apply, Finset.sum_eq_zero (fun r hr ↦ by
          rw [dftVec_vecZ_trigPolyMask_mul_circShift_eq_zero hρ hκ2 hκρ hd hL_eq hL c ℓ.2 hq
            hq0 hr, zero_mul]), mul_zero]
      rw [hz_zero, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_ite_eq', zero_mem_centeredRange (d / L), ↓reduceIte]; ring

/-- Noisy single-aliasing decomposition (Eq. (15)): splits
`(F_L (Y_{d,L})ᵀ F_dᵀ)_{ℓ,ω}` into the single-aliased product plus the transformed error
`\tilde{E}_{ℓ,ω}` for all `ℓ ∈ [2κ - 1]_c`. -/
theorem wignerTransform_subsampleMatrix_trigPoly_eq_add_error {ρ κ d L : ℕ} (hρ : Even ρ)
    (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ) (hd : Odd d) (hL_eq : L = ρ + κ) (hL : L ∣ d)
    (x : ℤ → ℂ) (c : ℤ → ℂ) (Y : Matrix (centeredRange d) (centeredRange d) ℂ)
    (ℓ : centeredRange (2 * κ - 1)) (ω : centeredRange d) :
    wignerTransform d L (subsampleMatrix dvd_rfl hL Y)
        ⟨ℓ.1, centeredRange_mono (by omega : 2 * κ - 1 ≤ L) ℓ.2⟩ ω =
      (4 * (Real.pi : ℂ) ^ 2 * d) *
        dftVec d (fun r ↦ dftVec d x r * circShift d (-ℓ.1) (fun u ↦ star (dftVec d x u)) r) ω.1 *
        dftVec d (fun r ↦ dftVec d (vecZ (trigPolyMask c ρ) d) r *
          circShift d ℓ.1 (fun u ↦ star (dftVec d (vecZ (trigPolyMask c ρ) d) u)) r) ω.1 +
      wignerTransform d L
        (subsampleMatrix dvd_rfl hL (Y - measTPrime x (vecZ (trigPolyMask c ρ) d) d))
        ⟨ℓ.1, centeredRange_mono (by omega : 2 * κ - 1 ≤ L) ℓ.2⟩ ω := by
  let z := vecZ (trigPolyMask c ρ) d
  have hY : Y = measTPrime x z d + (Y - measTPrime x z d) := by abel
  conv_lhs => rw [hY, subsampleMatrix_add, wignerTransform_add]
  rw [Matrix.add_apply,
    wignerTransform_subsampleMatrix_measTPrime_trigPoly_eq hρ hκ2 hκρ hd hL_eq hL x c ℓ ω]

end SingleAliasing

/-! ### 2. Mask Constant `mu1` and Proposition 1 -/

section MaskConstantMu1

/-- Mask-dependent conditioning constant `\mu_1` (Eq. (16)):
`\min_{|p| \le \kappa - 1,\, q \in [d]_c} |(F_d (ẑ \circ S_p \overline{ẑ}))_q|`. -/
@[expose] noncomputable def mu1 (c : ℤ → ℂ) (ρ κ d : ℕ) : ℝ :=
  (centeredRange (2 * κ - 1) ×ˢ centeredRange d).inf'
    ((centeredRange_nonempty _).product (centeredRange_nonempty _))
    fun pq ↦
      ‖dftVec d (fun r ↦ dftVec d (vecZ (trigPolyMask c ρ) d) r *
        circShift d pq.1 (fun u ↦ star (dftVec d (vecZ (trigPolyMask c ρ) d) u)) r) pq.2‖

/-- Definitional formula for `mu1`. -/
theorem mu1_def (c : ℤ → ℂ) (ρ κ d : ℕ) :
    mu1 c ρ κ d = (centeredRange (2 * κ - 1) ×ˢ centeredRange d).inf'
      ((centeredRange_nonempty _).product (centeredRange_nonempty _))
      fun pq ↦ ‖dftVec d (fun r ↦ dftVec d (vecZ (trigPolyMask c ρ) d) r *
        circShift d pq.1 (fun u ↦ star (dftVec d (vecZ (trigPolyMask c ρ) d) u)) r) pq.2‖ := rfl

/-- Nonnegativity of `mu1`. -/
theorem mu1_nonneg (c : ℤ → ℂ) (ρ κ d : ℕ) : 0 ≤ mu1 c ρ κ d :=
  Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _

/-- Upper bound on `mu1` by any individual shift-frequency norm on `[2κ - 1]_c × [d]_c`. -/
theorem mu1_le_norm_dftVec (c : ℤ → ℂ) {ρ κ d : ℕ} {p q : ℤ}
    (hp : p ∈ centeredRange (2 * κ - 1)) (hq : q ∈ centeredRange d) :
    mu1 c ρ κ d ≤ ‖dftVec d (fun r ↦ dftVec d (vecZ (trigPolyMask c ρ) d) r *
      circShift d p (fun u ↦ star (dftVec d (vecZ (trigPolyMask c ρ) d) u)) r) q‖ := by
  have hle : mu1 c ρ κ d ≤ mu1 c ρ κ d := le_rfl
  rw [mu1_def, Finset.le_inf'_iff] at hle
  exact hle (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)

private lemma norm_dftVec_trigPolyMask_autocorr_ge {c : ℤ → ℂ} {ρ κ d : ℕ} (hρ : Even ρ)
    (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ) (hd : Odd d) (hρκd : ρ + κ ≤ d)
    (ha0 : 2 * (ρ : ℝ) * ‖c (-(ρ / 2 : ℕ) + 1 : ℤ)‖ < ‖c (-(ρ / 2 : ℕ) : ℤ)‖)
    (hdec : ∀ i j : ℤ, -(ρ / 2 : ℕ) + 1 ≤ i → i ≤ j → j ≤ (ρ / 2 : ℕ) → ‖c j‖ ≤ ‖c i‖)
    {p q : ℤ} (hp : p ∈ centeredRange (2 * κ - 1)) :
    ((2 * (d : ℝ))⁻¹) * ‖c (-(ρ / 2 : ℕ) : ℤ)‖ * ‖c (-(ρ / 2 : ℕ) + (κ : ℤ) - 1)‖ ≤
      ‖dftVec d (fun r ↦ dftVec d (vecZ (trigPolyMask c ρ) d) r *
        circShift d p (fun u ↦ star (dftVec d (vecZ (trigPolyMask c ρ) d) u)) r) q‖ := by
  obtain ⟨m, hm⟩ := hρ; obtain rfl : ρ = 2 * m := by omega
  have hdiv2m : (2 * m) / 2 = m := by omega
  have hdiv2m1 : (2 * m + 1) / 2 = m := by omega
  have hdiv2k : (2 * κ - 1) / 2 = κ - 1 := by omega
  rw [hdiv2m] at ha0 hdec ⊢
  have hρd : 2 * m + 1 ≤ d := by omega
  have hm1 : 1 ≤ m := by omega
  rw [mem_centeredRange_iff, hdiv2k] at hp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hc0_nonneg : 0 ≤ ‖c (-(m : ℤ))‖ := norm_nonneg _
  have hc1_nonneg : 0 ≤ ‖c (-(m : ℤ) + 1)‖ := norm_nonneg _
  let Ip : Finset ℤ := Finset.Icc (max (-(m : ℤ)) (-(m : ℤ) - p)) (min (m : ℤ) ((m : ℤ) - p))
  have hsub_I : Ip ⊆ centeredRange d := by
    intro r hr; rw [Finset.mem_Icc] at hr; rw [mem_centeredRange_iff_of_odd hd]; omega
  have hterm_eq : ∀ r ∈ centeredRange d,
      dftVec d (vecZ (trigPolyMask c (2 * m)) d) r *
        circShift d p (fun u ↦ star (dftVec d (vecZ (trigPolyMask c (2 * m)) d) u)) r *
          Complex.exp (-2 * Real.pi * Complex.I * q * r / d) =
      if r ∈ Ip then
        c r * star (c (r + p)) * Complex.exp (-2 * Real.pi * Complex.I * q * r / d)
      else 0 := fun r hr ↦ by
    have hrp_mem : modCentered d (r + p) ∈ centeredRange d := modCentered_mem hd.pos _
    rw [circShift_apply, dftVec_vecZ_trigPolyMask hd ⟨m, by omega⟩ hρd c hr,
      dftVec_vecZ_trigPolyMask hd ⟨m, by omega⟩ hρd c hrp_mem]
    by_cases hr1 : r ∈ centeredRange (2 * m + 1)
    · have hr1' := mem_centeredRange_iff.mp hr1; rw [hdiv2m1] at hr1'
      by_cases hr2 : modCentered d (r + p) ∈ centeredRange (2 * m + 1)
      · have hr2' := mem_centeredRange_iff.mp hr2; rw [hdiv2m1] at hr2'
        have hrp_eq : modCentered d (r + p) = r + p :=
          modCentered_eq_self_of_abs_sub_lt (r + p) (by rw [abs_lt]; omega)
        have hI : r ∈ Ip := by dsimp only [Ip]; rw [Finset.mem_Icc]; omega
        rw [hrp_eq] at hr2 ⊢
        simp only [hr1, hr2, hI, ↓reduceIte]
      · have hI : r ∉ Ip := by
          intro hmem; dsimp only [Ip] at hmem; rw [Finset.mem_Icc] at hmem
          have hrp_in : r + p ∈ centeredRange d := by
            rw [mem_centeredRange_iff_of_odd hd]; omega
          have hrp_in2 : r + p ∈ centeredRange (2 * m + 1) := by
            rw [mem_centeredRange_iff, hdiv2m1]; omega
          rw [modCentered_eq_self hd hrp_in] at hr2; exact hr2 hrp_in2
        simp only [hr1, hr2, hI, ↓reduceIte, star_zero, mul_zero, zero_mul]
    · have hI : r ∉ Ip := by
        intro hmem; dsimp only [Ip] at hmem; rw [Finset.mem_Icc] at hmem
        apply hr1; rw [mem_centeredRange_iff, hdiv2m1]; omega
      simp only [hr1, hI, ↓reduceIte, zero_mul]
  rw [dftVec_apply, Finset.sum_congr rfl hterm_eq, sum_centeredRange_ite_mem hsub_I,
    norm_mul, norm_inv, Complex.norm_natCast]
  have hcore : ∀ (q' a : ℤ), 0 ≤ a → a ≤ (κ : ℤ) - 1 →
      (1 / 2 : ℝ) * ‖c (-(m : ℤ))‖ * ‖c (-(m : ℤ) + a)‖ ≤
        ‖∑ r ∈ Finset.Icc (-(m : ℤ)) ((m : ℤ) - a),
          c r * star (c (r + a)) * Complex.exp (-2 * Real.pi * Complex.I * q' * r / d)‖ := by
    intro q' a ha0 hak
    let T := Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - a)
    have hhead_not_mem : -(m : ℤ) ∉ T := by simp [T]
    have hdecomp : Finset.Icc (-(m : ℤ)) ((m : ℤ) - a) = insert (-(m : ℤ)) T := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, T]; omega
    rw [hdecomp, Finset.sum_insert hhead_not_mem]
    set head : ℂ := c (-(m : ℤ)) * star (c (-(m : ℤ) + a)) *
      Complex.exp (-2 * Real.pi * Complex.I * q' * (-(m : ℤ)) / d)
    set tail : ℂ := ∑ r ∈ T, c r * star (c (r + a)) *
      Complex.exp (-2 * Real.pi * Complex.I * q' * r / d)
    have hhead_norm : ‖head‖ = ‖c (-(m : ℤ))‖ * ‖c (-(m : ℤ) + a)‖ := by
      have hexp0 : ‖Complex.exp (-2 * Real.pi * Complex.I * q' * (-(m : ℤ)) / d)‖ = 1 := by
        simpa using norm_cexp_neg_two_pi_I_mul_div' q' (-(m : ℤ)) d
      dsimp only [head]; rw [norm_mul, norm_mul, norm_star, hexp0, mul_one]
    have hm_ge1 : (1 : ℝ) ≤ 2 * ((2 * m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (2 * m))
    have hca_le : ‖c (-(m : ℤ) + 1)‖ ≤ ‖c (-(m : ℤ))‖ := by nlinarith
    have htail_term : ∀ r ∈ T,
        ‖c r * star (c (r + a)) * Complex.exp (-2 * Real.pi * Complex.I * q' * r / d)‖ ≤
          ‖c (-(m : ℤ) + 1)‖ * ‖c (-(m : ℤ) + a)‖ := fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      simp only [norm_mul, norm_star, norm_cexp_neg_two_pi_I_mul_div', mul_one]
      have hcr : ‖c r‖ ≤ ‖c (-(m : ℤ) + 1)‖ := hdec _ _ le_rfl hr.1 (by omega)
      have hcra : ‖c (r + a)‖ ≤ ‖c (-(m : ℤ) + a)‖ := by
        rcases eq_or_lt_of_le ha0 with rfl | ha_pos
        · simpa using hcr.trans hca_le
        · exact hdec _ _ (by omega) (by omega) (by omega)
      exact mul_le_mul hcr hcra (norm_nonneg _) hc1_nonneg
    have hcard_T : (T.card : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      have hc : T.card ≤ 2 * m := by dsimp only [T]; rw [Int.card_Icc]; omega
      exact_mod_cast hc
    have htail_norm : ‖tail‖ ≤ (1 / 2 : ℝ) * ‖c (-(m : ℤ))‖ * ‖c (-(m : ℤ) + a)‖ := by
      calc ‖tail‖ ≤ ∑ r ∈ T, ‖c r * star (c (r + a)) *
              Complex.exp (-2 * Real.pi * Complex.I * q' * r / d)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ T, (‖c (-(m : ℤ) + 1)‖ * ‖c (-(m : ℤ) + a)‖) := Finset.sum_le_sum htail_term
        _ = (T.card : ℝ) * (‖c (-(m : ℤ) + 1)‖ * ‖c (-(m : ℤ) + a)‖) := by simp [nsmul_eq_mul]
        _ ≤ ((2 * m : ℕ) : ℝ) * (‖c (-(m : ℤ) + 1)‖ * ‖c (-(m : ℤ) + a)‖) := by gcongr
        _ = (((2 * m : ℕ) : ℝ) * ‖c (-(m : ℤ) + 1)‖) * ‖c (-(m : ℤ) + a)‖ := by ring
        _ ≤ ((1 / 2 : ℝ) * ‖c (-(m : ℤ))‖) * ‖c (-(m : ℤ) + a)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖c (-(m : ℤ))‖ * ‖c (-(m : ℤ) + a)‖ := by ring
    have hrev : ‖head‖ - ‖tail‖ ≤ ‖head + tail‖ := by
      have h1 := norm_add_le (head + tail) (-tail)
      simp only [add_neg_cancel_right, norm_neg] at h1; linarith
    rw [hhead_norm] at hrev; dsimp only [head] at hrev; push_cast at hrev ⊢; linarith
  have habs_le : |p| ≤ (κ : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have hmain_abs : (1 / 2 : ℝ) * ‖c (-(m : ℤ))‖ * ‖c (-(m : ℤ) + |p|)‖ ≤
      ‖∑ r ∈ Ip, c r * star (c (r + p)) * Complex.exp (-2 * Real.pi * Complex.I * q * r / d)‖ := by
    dsimp only [Ip]
    rcases le_or_gt 0 p with hp0 | hp_neg
    · rw [abs_of_nonneg hp0, max_eq_left (by omega), min_eq_right (by omega)]
      exact hcore q p hp0 (by omega)
    · rw [abs_of_neg hp_neg, max_eq_right (by omega), min_eq_left (by omega)]
      have hbij : ∑ r ∈ Finset.Icc (-(m : ℤ) - p) (m : ℤ),
            c r * star (c (r + p)) * Complex.exp (-2 * Real.pi * Complex.I * q * r / d) =
          Complex.exp (-2 * Real.pi * Complex.I * q * (-p) / d) *
            ∑ s ∈ Finset.Icc (-(m : ℤ)) ((m : ℤ) - (-p)),
              star (c s * star (c (s + (-p))) *
                Complex.exp (-2 * Real.pi * Complex.I * (-q) * s / d)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij' (fun r _ ↦ r + p) (fun s _ ↦ s - p)
          (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
          (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
          (fun r _ ↦ by ring) (fun s _ ↦ by ring) (fun r _ ↦ ?_)
        have hconj : star (Complex.exp (-2 * Real.pi * Complex.I * (-q) * (r + p) / d)) =
            Complex.exp (2 * Real.pi * Complex.I * (-q) * (r + p) / d) := by
          rw [Complex.star_def, ← Complex.exp_conj]; congr 1
          simp only [map_div₀, map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal,
            Complex.conj_I, map_intCast, map_natCast]; ring
        have hexp : Complex.exp (-2 * Real.pi * Complex.I * q * (-p) / d) *
              Complex.exp (2 * Real.pi * Complex.I * (-q) * (r + p) / d) =
            Complex.exp (-2 * Real.pi * Complex.I * q * r / d) := by
          rw [← Complex.exp_add]; congr 1; ring
        have hstar : star (c (r + p) * star (c (r + p + -p)) *
              Complex.exp (-2 * Real.pi * Complex.I * (-q) * (r + p) / d)) =
            c (r + p + -p) * star (c (r + p)) *
              Complex.exp (2 * Real.pi * Complex.I * (-q) * (r + p) / d) := by
          rw [star_mul', star_mul', star_star, hconj]; ring
        simp only [Int.cast_add] at hstar ⊢
        rw [hstar, show r + p + -p = r by ring, ← hexp]; ring
      have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (q : ℤ) * (-p : ℤ) / d)‖ = 1 :=
        norm_cexp_neg_two_pi_I_mul_div' q (-p) d
      push_cast at hexp1
      rw [hbij, norm_mul, hexp1, one_mul, ← star_sum, norm_star]
      have hcore' := hcore (-q) (-p) (by omega) (by omega); push_cast at hcore'; exact hcore'
  have hmono_k : ‖c (-(m : ℤ) + (κ : ℤ) - 1)‖ ≤ ‖c (-(m : ℤ) + |p|)‖ := by
    rcases eq_or_lt_of_le (abs_nonneg p) with habs0 | habs_pos
    · simp only [← habs0, add_zero]
      have h1 : ‖c (-(m : ℤ) + (κ : ℤ) - 1)‖ ≤ ‖c (-(m : ℤ) + 1)‖ :=
        hdec _ _ le_rfl (by omega) (by omega)
      have hm_ge1 : (1 : ℝ) ≤ 2 * ((2 * m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (2 * m))
      nlinarith
    · exact hdec _ _ (by omega) (by omega) (by omega)
  calc ((2 * (d : ℝ))⁻¹) * ‖c (-(m : ℤ))‖ * ‖c (-(m : ℤ) + (κ : ℤ) - 1)‖
      = (d : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖c (-(m : ℤ))‖ * ‖c (-(m : ℤ) + (κ : ℤ) - 1)‖) := by
          rw [mul_inv]; ring
    _ ≤ (d : ℝ)⁻¹ * ((1 / 2 : ℝ) * ‖c (-(m : ℤ))‖ * ‖c (-(m : ℤ) + |p|)‖) := by gcongr
    _ ≤ (d : ℝ)⁻¹ * ‖∑ r ∈ Ip, c r * star (c (r + p)) *
          Complex.exp (-2 * Real.pi * Complex.I * q * r / d)‖ := by gcongr

/-- Lower bound on `\mu_1` (Proposition 1): under Eq. (17) and antitone
positive amplitudes Eq. (18), `\mu_1 \ge (2d)^{-1} |c(-\rho/2)|
|c(-\rho/2 + \kappa - 1)| > 0`. -/
theorem mu1_ge_of_decreasing {c : ℤ → ℂ} {ρ κ d : ℕ} (hρ : Even ρ) (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ)
    (hd : Odd d) (hρκd : ρ + κ ≤ d)
    (ha0 : 2 * (ρ : ℝ) * ‖c (-(ρ / 2 : ℕ) + 1 : ℤ)‖ < ‖c (-(ρ / 2 : ℕ) : ℤ)‖)
    (hdec : ∀ i j : ℤ, -(ρ / 2 : ℕ) + 1 ≤ i → i ≤ j → j ≤ (ρ / 2 : ℕ) → ‖c j‖ ≤ ‖c i‖)
    (hpos : 0 < ‖c ((ρ / 2 : ℕ) : ℤ)‖) :
    ((2 * (d : ℝ))⁻¹) * ‖c (-(ρ / 2 : ℕ) : ℤ)‖ * ‖c (-(ρ / 2 : ℕ) + (κ : ℤ) - 1)‖ ≤
        mu1 c ρ κ d ∧ 0 < mu1 c ρ κ d := by
  have hge : ((2 * (d : ℝ))⁻¹) * ‖c (-(ρ / 2 : ℕ) : ℤ)‖ * ‖c (-(ρ / 2 : ℕ) + (κ : ℤ) - 1)‖ ≤
      mu1 c ρ κ d := by
    refine Finset.le_inf' _ _ fun pq hpq ↦ ?_
    rw [Finset.mem_product] at hpq
    exact norm_dftVec_trigPolyMask_autocorr_ge hρ hκ2 hκρ hd hρκd ha0 hdec hpq.1
  refine ⟨hge, ?_⟩
  obtain ⟨m, hm⟩ := hρ; obtain rfl : ρ = 2 * m := by omega
  have hdiv2m : (2 * m) / 2 = m := by omega
  rw [hdiv2m] at ha0 hdec hpos hge
  have hm1 : 1 ≤ m := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hc_end : 0 < ‖c (-(m : ℤ) + (κ : ℤ) - 1)‖ :=
    lt_of_lt_of_le hpos (hdec _ _ (by omega) (by omega) le_rfl)
  have hc_one : 0 < ‖c (-(m : ℤ) + 1)‖ :=
    lt_of_lt_of_le hpos (hdec _ _ le_rfl (by omega) le_rfl)
  have hm_pos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hc_zero : 0 < ‖c (-(m : ℤ))‖ := by nlinarith
  exact lt_of_lt_of_le (by positivity) hge

/-- Constructive mask existence: for any even `ρ ≥ 2`, there exist trigonometric polynomial
coefficients `c : ℤ → ℂ` and `C_m > 0` such that `0 < mu1 c ρ κ d` and `(mu1 c ρ κ d)⁻¹ ≤ C_m * d`
for all odd `d` and `2 ≤ κ ≤ ρ` with `ρ + κ ≤ d`. -/
theorem exists_trigPolyMask_coeffs_lower_bound {ρ : ℕ} (hρ : Even ρ) (hρ2 : 2 ≤ ρ) :
    ∃ (c : ℤ → ℂ) (C_m : ℝ), 0 < C_m ∧ ∀ {d κ : ℕ}, Odd d → 2 ≤ κ → κ ≤ ρ → ρ + κ ≤ d →
      0 < mu1 c ρ κ d ∧ (mu1 c ρ κ d)⁻¹ ≤ C_m * (d : ℝ) := by
  obtain ⟨m, hm⟩ := hρ; obtain rfl : ρ = 2 * m := by omega
  have hdiv2m : (2 * m) / 2 = m := by omega
  let B : ℝ := 2 * ((2 * m : ℕ) : ℝ) + 1
  have hB_gt1 : 1 < B := by
    have hm' : (2 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hρ2
    dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  let c : ℤ → ℂ := fun p ↦ ((B ^ (-(p + (m : ℤ))) : ℝ) : ℂ)
  have hnorm_c : ∀ p : ℤ, ‖c p‖ = B ^ (-(p + (m : ℤ))) := fun p ↦ by
    dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hB_pos.le _)]
  have ha0 : 2 * ((2 * m : ℕ) : ℝ) * ‖c (-((2 * m) / 2 : ℕ) + 1 : ℤ)‖ <
      ‖c (-((2 * m) / 2 : ℕ) : ℤ)‖ := by
    rw [hdiv2m, hnorm_c, hnorm_c, show -(-(m : ℤ) + (m : ℤ)) = 0 by ring,
      show -(-(m : ℤ) + 1 + (m : ℤ)) = -1 by ring, zpow_zero, zpow_neg_one]
    have hmul : B * B⁻¹ = 1 := mul_inv_cancel₀ hB_pos.ne'
    have hlt : 2 * ((2 * m : ℕ) : ℝ) * B⁻¹ < B * B⁻¹ := by gcongr; dsimp only [B]; linarith
    linarith
  have hdec : ∀ i j : ℤ, -((2 * m) / 2 : ℕ) + 1 ≤ i → i ≤ j → j ≤ ((2 * m) / 2 : ℕ) →
      ‖c j‖ ≤ ‖c i‖ := fun i j _ hij _ ↦ by
    rw [hnorm_c, hnorm_c]; exact zpow_le_zpow_right₀ hB_gt1.le (by omega)
  have hpos : 0 < ‖c (((2 * m) / 2 : ℕ) : ℤ)‖ := by
    rw [hdiv2m, hnorm_c]; exact zpow_pos hB_pos _
  refine ⟨c, 2 * B ^ (2 * m), by positivity, fun {d κ} hd hκ2 hκρ hρκd ↦ ?_⟩
  obtain ⟨hge, hmu_pos⟩ := mu1_ge_of_decreasing ⟨m, by omega⟩ hκ2 hκρ hd hρκd ha0 hdec hpos
  rw [hdiv2m, hnorm_c, hnorm_c, show -(-(m : ℤ) + (m : ℤ)) = 0 by ring, zpow_zero, mul_one] at hge
  have hzpow_ge : ((B ^ (2 * m))⁻¹) ≤ B ^ (-(-(m : ℤ) + (κ : ℤ) - 1 + (m : ℤ))) := by
    rw [← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ hB_gt1.le (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hlb_pos : 0 < ((2 * (d : ℝ))⁻¹) * ((B ^ (2 * m))⁻¹) := by positivity
  have hlb : ((2 * (d : ℝ))⁻¹) * ((B ^ (2 * m))⁻¹) ≤ mu1 c (2 * m) κ d :=
    (mul_le_mul_of_nonneg_left hzpow_ge (by positivity)).trans hge
  refine ⟨hmu_pos, (inv_anti₀ hlb_pos hlb).trans_eq ?_⟩
  rw [mul_inv, inv_inv, inv_inv]; ring

end MaskConstantMu1

/-! ### 3. Banded Reconstruction Matrix `A_trigPoly` and Noise Bounds -/

section ReconstructionAndNoise

/-- Banded autocorrelation approximation `X` (Eq. (21)) formed by dividing the Wigner
transform of `Y_dL` along bands `|i - j| ≤ κ - 1` by the mask DFT autocorrelation and applying
`F_d⁻¹`. -/
@[expose] noncomputable def trigPolyWignerMatrix (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (Y_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  let Ytilde := wignerTransform d L Y_dL
  let zhat := dftVec d (vecZ (trigPolyMask c ρ) d)
  Matrix.of fun i j ↦
    if h : |i.1 - j.1| ≤ (κ : ℤ) - 1 ∧ i.1 - j.1 ∈ centeredRange L then
      ((4 * (Real.pi : ℂ) ^ 2 * (d : ℂ))⁻¹) *
        idftVec d (fun ω ↦
          if hω : ω ∈ centeredRange d then
            Ytilde ⟨i.1 - j.1, h.2⟩ ⟨ω, hω⟩ /
              dftVec d (fun r ↦ zhat r * circShift d (i.1 - j.1) (fun u ↦ star (zhat u)) r) ω
          else 0) i.1
    else 0

/-- Definitional formula for `trigPolyWignerMatrix`. -/
theorem trigPolyWignerMatrix_def (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (Y_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    trigPolyWignerMatrix c ρ κ d L Y_dL =
      let Ytilde := wignerTransform d L Y_dL
      let zhat := dftVec d (vecZ (trigPolyMask c ρ) d)
      Matrix.of fun i j ↦
        if h : |i.1 - j.1| ≤ (κ : ℤ) - 1 ∧ i.1 - j.1 ∈ centeredRange L then
          ((4 * (Real.pi : ℂ) ^ 2 * (d : ℂ))⁻¹) *
            idftVec d (fun ω ↦
              if hω : ω ∈ centeredRange d then
                Ytilde ⟨i.1 - j.1, h.2⟩ ⟨ω, hω⟩ /
                  dftVec d (fun r ↦ zhat r * circShift d (i.1 - j.1) (fun u ↦ star (zhat u)) r) ω
              else 0) i.1
        else 0 := rfl

/-- Pointwise entry formula for `trigPolyWignerMatrix`. -/
@[simp, grind =]
theorem trigPolyWignerMatrix_apply (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (Y_dL : Matrix (centeredRange d) (centeredRange L) ℂ) (i j : centeredRange d) :
    trigPolyWignerMatrix c ρ κ d L Y_dL i j =
      if h : |i.1 - j.1| ≤ (κ : ℤ) - 1 ∧ i.1 - j.1 ∈ centeredRange L then
        ((4 * (Real.pi : ℂ) ^ 2 * (d : ℂ))⁻¹) *
          idftVec d (fun ω ↦
            if hω : ω ∈ centeredRange d then
              wignerTransform d L Y_dL ⟨i.1 - j.1, h.2⟩ ⟨ω, hω⟩ /
                dftVec d (fun r ↦ dftVec d (vecZ (trigPolyMask c ρ) d) r *
                  circShift d (i.1 - j.1)
                    (fun u ↦ star (dftVec d (vecZ (trigPolyMask c ρ) d) u)) r) ω
            else 0) i.1
      else 0 := rfl

/-- Raw un-Hermitianized noise matrix `\tilde{N}` associated with `E_dL`. -/
@[expose] noncomputable def trigPolyNoiseRaw (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  -trigPolyWignerMatrix c ρ κ d L E_dL

/-- Definitional formula for `trigPolyNoiseRaw`. -/
theorem trigPolyNoiseRaw_def (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    trigPolyNoiseRaw c ρ κ d L E_dL = -trigPolyWignerMatrix c ρ κ d L E_dL := rfl

/-- Pointwise entry formula for `trigPolyNoiseRaw`. -/
@[simp, grind =]
theorem trigPolyNoiseRaw_apply (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) (i j : centeredRange d) :
    trigPolyNoiseRaw c ρ κ d L E_dL i j = -trigPolyWignerMatrix c ρ κ d L E_dL i j := rfl

/-- Hermitianized autocorrelation approximation `A = H(X)` (Eq. (25)). -/
@[expose] noncomputable def trigPolyApproxMatrix (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (Y_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  hermitianize (trigPolyWignerMatrix c ρ κ d L Y_dL)

/-- Definitional formula for `trigPolyApproxMatrix`. -/
theorem trigPolyApproxMatrix_def (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (Y_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    trigPolyApproxMatrix c ρ κ d L Y_dL = hermitianize (trigPolyWignerMatrix c ρ κ d L Y_dL) := rfl

/-- Pointwise entry formula for `trigPolyApproxMatrix`. -/
@[simp, grind =]
theorem trigPolyApproxMatrix_apply (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (Y_dL : Matrix (centeredRange d) (centeredRange L) ℂ) (i j : centeredRange d) :
    trigPolyApproxMatrix c ρ κ d L Y_dL i j =
      hermitianize (trigPolyWignerMatrix c ρ κ d L Y_dL) i j := rfl

/-- `trigPolyApproxMatrix` is always Hermitian. -/
theorem trigPolyApproxMatrix_isHermitian (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (Y_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    (trigPolyApproxMatrix c ρ κ d L Y_dL).IsHermitian := hermitianize_isHermitian _

/-- Hermitianized noise matrix `N = H(\tilde{N})` (Eq. (25)). -/
@[expose] noncomputable def trigPolyNoiseMatrix (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  hermitianize (trigPolyNoiseRaw c ρ κ d L E_dL)

/-- Definitional formula for `trigPolyNoiseMatrix`. -/
theorem trigPolyNoiseMatrix_def (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    trigPolyNoiseMatrix c ρ κ d L E_dL = hermitianize (trigPolyNoiseRaw c ρ κ d L E_dL) := rfl

/-- Pointwise entry formula for `trigPolyNoiseMatrix`. -/
@[simp, grind =]
theorem trigPolyNoiseMatrix_apply (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) (i j : centeredRange d) :
    trigPolyNoiseMatrix c ρ κ d L E_dL i j =
      hermitianize (trigPolyNoiseRaw c ρ κ d L E_dL) i j := rfl

/-- `trigPolyNoiseMatrix` is always Hermitian. -/
theorem trigPolyNoiseMatrix_isHermitian (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    (trigPolyNoiseMatrix c ρ κ d L E_dL).IsHermitian := hermitianize_isHermitian _

private lemma trigPolyWignerMatrix_add (c : ℤ → ℂ) (ρ κ d L : ℕ)
    (M N : Matrix (centeredRange d) (centeredRange L) ℂ) :
    trigPolyWignerMatrix c ρ κ d L (M + N) =
      trigPolyWignerMatrix c ρ κ d L M + trigPolyWignerMatrix c ρ κ d L N := by
  ext i j
  rw [Matrix.add_apply, trigPolyWignerMatrix_apply, trigPolyWignerMatrix_apply,
    trigPolyWignerMatrix_apply]
  by_cases h : |i.1 - j.1| ≤ (κ : ℤ) - 1 ∧ i.1 - j.1 ∈ centeredRange L
  · simp only [h, and_self, ↓reduceDIte]
    rw [← mul_add, idftVec_apply, idftVec_apply, idftVec_apply, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ centeredRange d
    · simp only [hω, ↓reduceDIte, wignerTransform_add, Matrix.add_apply, add_div, add_mul]
    · simp only [hω, ↓reduceDIte, zero_mul, add_zero]
  · simp only [h, ↓reduceDIte, add_zero]

private lemma trigPolyWignerMatrix_measTPrime_eq_bandRestrict {ρ κ d L : ℕ} (hρ : Even ρ)
    (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ) (hd : Odd d) (hL_eq : L = ρ + κ) (hL : L ∣ d)
    (c : ℤ → ℂ) (hmu : 0 < mu1 c ρ κ d) (x : ℤ → ℂ) :
    trigPolyWignerMatrix c ρ κ d L
        (subsampleMatrix dvd_rfl hL (measTPrime x (vecZ (trigPolyMask c ρ) d) d)) =
      bandRestrict κ d (Matrix.of fun i j : centeredRange d ↦
        dftVec d x i.1 * star (dftVec d x j.1)) := by
  let z := vecZ (trigPolyMask c ρ) d; let xhat := dftVec d x; let zhat := dftVec d z
  have hdiv2k : (2 * κ - 1) / 2 = κ - 1 := by omega
  have h4pid_ne : (4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)) ≠ 0 := by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi_ne)) hd_ne
  ext i j
  rw [trigPolyWignerMatrix_apply, bandRestrict_apply, Matrix.of_apply]
  by_cases hband : |i.1 - j.1| ≤ (κ : ℤ) - 1
  · have hmem2k : i.1 - j.1 ∈ centeredRange (2 * κ - 1) := by
      rw [mem_centeredRange_iff, hdiv2k]; have hab := abs_le.mp hband; omega
    have hmemL : i.1 - j.1 ∈ centeredRange L :=
      centeredRange_mono (by omega : 2 * κ - 1 ≤ L) hmem2k
    simp only [hband, hmemL, and_self, ↓reduceDIte, ↓reduceIte]
    have hvec : ∀ ω ∈ centeredRange d,
        (if hω : ω ∈ centeredRange d then
          wignerTransform d L (subsampleMatrix dvd_rfl hL (measTPrime x z d))
              ⟨i.1 - j.1, hmemL⟩ ⟨ω, hω⟩ /
            dftVec d (fun r ↦ zhat r * circShift d (i.1 - j.1) (fun u ↦ star (zhat u)) r) ω
        else 0) =
        (4 * (Real.pi : ℂ) ^ 2 * d) *
          dftVec d (fun r ↦ xhat r * circShift d (j.1 - i.1) (fun u ↦ star (xhat u)) r) ω := by
      intro ω hω; simp only [hω, ↓reduceDIte]
      let denom : ℂ := dftVec d (fun r ↦ zhat r *
        circShift d (i.1 - j.1) (fun u ↦ star (zhat u)) r) ω
      have hdenom_ne : denom ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hmu (mu1_le_norm_dftVec c hmem2k hω))
      have hw := wignerTransform_subsampleMatrix_measTPrime_trigPoly_eq hρ hκ2 hκρ hd hL_eq hL
        x c ⟨i.1 - j.1, hmem2k⟩ ⟨ω, hω⟩
      rw [show -(i.1 - j.1) = j.1 - i.1 by ring] at hw
      rw [hw, mul_div_cancel_right₀ _ hdenom_ne]
    have hidft_eq : idftVec d (fun ω ↦
          if hω : ω ∈ centeredRange d then
            wignerTransform d L (subsampleMatrix dvd_rfl hL (measTPrime x z d))
                ⟨i.1 - j.1, hmemL⟩ ⟨ω, hω⟩ /
              dftVec d (fun r ↦ zhat r * circShift d (i.1 - j.1) (fun u ↦ star (zhat u)) r) ω
          else 0) i.1 =
        (4 * (Real.pi : ℂ) ^ 2 * d) *
          idftVec d (dftVec d (fun r ↦ xhat r *
            circShift d (j.1 - i.1) (fun u ↦ star (xhat u)) r)) i.1 := by
      rw [idftVec_apply, idftVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω hω ↦ by rw [hvec ω hω]; ring
    rw [hidft_eq, idftVec_dftVec hd _ i.2, ← mul_assoc, inv_mul_cancel₀ h4pid_ne, one_mul,
      circShift_apply, show i.1 + (j.1 - i.1) = j.1 by ring, modCentered_eq_self hd j.2]
  · simp only [hband, false_and, ↓reduceDIte, ↓reduceIte]

/-- Banded autocorrelation identity (Eq. (24)): `T_κ(x̂ x̂*) = A + N`. -/
theorem bandRestrict_dftAutocorr_eq_trigPolyApprox_add_noise {ρ κ d L : ℕ} (hρ : Even ρ)
    (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ) (hd : Odd d) (hL_eq : L = ρ + κ) (hL : L ∣ d)
    (c : ℤ → ℂ) (hmu : 0 < mu1 c ρ κ d) (x : ℤ → ℂ)
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ) :
    bandRestrict κ d (Matrix.of fun i j : centeredRange d ↦
        dftVec d x i.1 * star (dftVec d x j.1)) =
      trigPolyApproxMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y) +
        trigPolyNoiseMatrix c ρ κ d L
          (subsampleMatrix dvd_rfl hL (Y - measTPrime x (vecZ (trigPolyMask c ρ) d) d)) := by
  let z := vecZ (trigPolyMask c ρ) d
  let T'_dL := subsampleMatrix dvd_rfl hL (measTPrime x z d)
  let E_dL := subsampleMatrix dvd_rfl hL (Y - measTPrime x z d)
  let M_auto : Matrix (centeredRange d) (centeredRange d) ℂ :=
    Matrix.of fun i j : centeredRange d ↦ dftVec d x i.1 * star (dftVec d x j.1)
  have hM_herm : M_auto.IsHermitian := by
    ext i j
    simp only [M_auto, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star, mul_comm]
  have hY_split : subsampleMatrix dvd_rfl hL Y = T'_dL + E_dL := by
    rw [← subsampleMatrix_add]; congr 1; abel
  have hX_split : trigPolyWignerMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y) +
      trigPolyNoiseRaw c ρ κ d L E_dL = bandRestrict κ d M_auto := by
    rw [hY_split, trigPolyWignerMatrix_add, trigPolyNoiseRaw_def, add_neg_cancel_right,
      trigPolyWignerMatrix_measTPrime_eq_bandRestrict hρ hκ2 hκρ hd hL_eq hL c hmu x]
  calc bandRestrict κ d M_auto
      = hermitianize (bandRestrict κ d M_auto) :=
          (hermitianize_eq_self_of_isHermitian (bandRestrict_isHermitian hM_herm)).symm
    _ = hermitianize (trigPolyWignerMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y) +
          trigPolyNoiseRaw c ρ κ d L E_dL) := by rw [hX_split]
    _ = trigPolyApproxMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL Y) +
          trigPolyNoiseMatrix c ρ κ d L E_dL := by
          ext i j
          simp only [trigPolyApproxMatrix_apply, trigPolyNoiseMatrix_apply, hermitianize_apply,
            Matrix.add_apply, star_add]
          ring

/-- Frobenius norm bound on `\tilde{N}` (Eq. (22)) in terms of the
Wigner-transformed error matrix `\tilde{E}`. -/
theorem frobNorm_trigPolyNoiseRaw_le {ρ κ d L : ℕ} (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ) (hd : Odd d)
    (hL_eq : L = ρ + κ) (hL : L ∣ d) (c : ℤ → ℂ) (hmu : 0 < mu1 c ρ κ d)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    frobNorm (trigPolyNoiseRaw c ρ κ d L E_dL) ≤
      (4 * Real.pi ^ 2)⁻¹ * ((Real.sqrt (d : ℝ) * mu1 c ρ κ d)⁻¹) *
        frobNorm (wignerTransform d L E_dL) := by
  have hL_le_d : L ≤ d := Nat.le_of_dvd hd.pos hL
  have h2k_le_L : 2 * κ - 1 ≤ L := by omega
  have h2k_le_d : 2 * κ - 1 ≤ d := by omega
  have hdiv2k : (2 * κ - 1) / 2 = κ - 1 := by omega
  let Nraw := trigPolyNoiseRaw c ρ κ d L E_dL
  let Etilde := wignerTransform d L E_dL
  let zhat := dftVec d (vecZ (trigPolyMask c ρ) d)
  have hsupp : ∀ i j : centeredRange d, (κ : ℤ) - 1 < |i.1 - j.1| → Nraw i j = 0 := by
    intro i j hij
    have hnot : ¬ (|i.1 - j.1| ≤ (κ : ℤ) - 1 ∧ i.1 - j.1 ∈ centeredRange L) :=
      fun h ↦ not_le.mpr hij h.1
    dsimp only [Nraw]
    simp only [trigPolyNoiseRaw_apply, trigPolyWignerMatrix_apply, hnot, ↓reduceDIte, neg_zero]
  rw [← frobNorm_bandDiag_eq_of_band_supported hd h2k_le_d hsupp]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hsq_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have h4pi_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  let pre : ℝ := (4 * Real.pi ^ 2 * (d : ℝ))⁻¹
  have hpre_eq : ‖((4 * (Real.pi : ℂ) ^ 2 * (d : ℂ))⁻¹)‖ = pre := by
    dsimp only [pre]; rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast]
  have hcol : ∀ ℓ : centeredRange (2 * κ - 1),
      ∑ i : centeredRange d, ‖bandDiag κ d hd.pos Nraw i ℓ‖ ^ 2 ≤
        pre ^ 2 * (d : ℝ) * ((mu1 c ρ κ d)⁻¹ ^ 2 *
          ∑ ω : centeredRange d, ‖Etilde ⟨-ℓ.1, centeredRange_mono h2k_le_L
            (neg_mem_centeredRange_iff.mpr ℓ.2)⟩ ω‖ ^ 2) := by
    intro ℓ
    have hneg_ℓ_2k : -ℓ.1 ∈ centeredRange (2 * κ - 1) := neg_mem_centeredRange_iff.mpr ℓ.2
    have hneg_ℓ_L : -ℓ.1 ∈ centeredRange L := centeredRange_mono h2k_le_L hneg_ℓ_2k
    let v : ℤ → ℂ := fun ω ↦
      if hω : ω ∈ centeredRange d then
        Etilde ⟨-ℓ.1, hneg_ℓ_L⟩ ⟨ω, hω⟩ /
          dftVec d (fun r ↦ zhat r * circShift d (-ℓ.1) (fun u ↦ star (zhat u)) r) ω
      else 0
    have hentry : ∀ i : centeredRange d,
        ‖bandDiag κ d hd.pos Nraw i ℓ‖ ≤ pre * ‖idftVec d v i.1‖ := fun i ↦ by
      rw [bandDiag_apply]; dsimp only [Nraw]
      rw [trigPolyNoiseRaw_apply, norm_neg, trigPolyWignerMatrix_apply]
      split_ifs with h
      · rw [norm_mul, hpre_eq]
        refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
        have hℓ_bound := mem_centeredRange_iff.mp ℓ.2; rw [hdiv2k] at hℓ_bound
        have hmod_mem := (mem_centeredRange_iff_of_odd hd).mp (modCentered_mem hd.pos (i.1 + ℓ.1))
        have hi_mem := (mem_centeredRange_iff_of_odd hd).mp i.2
        have hband_i := abs_le.mp h.1; dsimp only at hband_i
        have hmod_eq : modCentered d (i.1 + ℓ.1) = i.1 + ℓ.1 :=
          modCentered_eq_self_of_abs_sub_lt (i.1 + ℓ.1) (by rw [abs_lt]; omega)
        have hsub_eq : i.1 - modCentered d (i.1 + ℓ.1) = -ℓ.1 := by rw [hmod_eq]; ring
        congr 1; rw [idftVec_apply, idftVec_apply]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        dsimp only [v, zhat]; simp only [hω, ↓reduceDIte]; congr 2
        · have hsub_pair : (⟨i.1 - modCentered d (i.1 + ℓ.1), h.2⟩ : centeredRange L) =
              ⟨-ℓ.1, hneg_ℓ_L⟩ := Subtype.ext hsub_eq
          rw [hsub_pair]
        · simp only [hsub_eq]
      · simp only [norm_zero]; positivity
    have hparseval := sum_norm_sq_idftVec hd v
    have hsum_v : ∑ ω ∈ centeredRange d, ‖v ω‖ ^ 2 ≤
        (mu1 c ρ κ d)⁻¹ ^ 2 * ∑ ω : centeredRange d, ‖Etilde ⟨-ℓ.1, hneg_ℓ_L⟩ ω‖ ^ 2 := by
      rw [← Finset.sum_coe_sort (centeredRange d) (fun ω ↦ ‖v ω‖ ^ 2), Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      dsimp only [v]; simp only [ω.2, ↓reduceDIte, div_eq_inv_mul, norm_mul, norm_inv, mul_pow]
      have hdenom_ge : mu1 c ρ κ d ≤
          ‖dftVec d (fun r ↦ zhat r * circShift d (-ℓ.1) (fun u ↦ star (zhat u)) r) ω.1‖ :=
        mu1_le_norm_dftVec c hneg_ℓ_2k ω.2
      have hinv_sq : (‖dftVec d (fun r ↦ zhat r *
          circShift d (-ℓ.1) (fun u ↦ star (zhat u)) r) ω.1‖⁻¹) ^ 2 ≤ (mu1 c ρ κ d)⁻¹ ^ 2 := by
        gcongr
      exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
    calc ∑ i : centeredRange d, ‖bandDiag κ d hd.pos Nraw i ℓ‖ ^ 2
        ≤ ∑ i : centeredRange d, (pre * ‖idftVec d v i.1‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hentry i) 2
      _ = pre ^ 2 * ((d : ℝ) * ∑ ω ∈ centeredRange d, ‖v ω‖ ^ 2) := by
          simp_rw [mul_pow, ← Finset.mul_sum]
          rw [Finset.sum_coe_sort (centeredRange d) (fun i ↦ ‖idftVec d v i‖ ^ 2), hparseval]
      _ ≤ pre ^ 2 * (d : ℝ) * ((mu1 c ρ κ d)⁻¹ ^ 2 *
            ∑ ω : centeredRange d, ‖Etilde ⟨-ℓ.1, hneg_ℓ_L⟩ ω‖ ^ 2) := by
          rw [← mul_assoc]; gcongr
  let emb : centeredRange (2 * κ - 1) → centeredRange L :=
    fun ℓ ↦ ⟨-ℓ.1, centeredRange_mono h2k_le_L (neg_mem_centeredRange_iff.mpr ℓ.2)⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (neg_inj.mp (congrArg Subtype.val hab))
  have hsq : frobNorm (bandDiag κ d hd.pos Nraw) ^ 2 ≤
      ((4 * Real.pi ^ 2)⁻¹ * ((Real.sqrt (d : ℝ) * mu1 c ρ κ d)⁻¹) * frobNorm Etilde) ^ 2 := by
    rw [frobNorm_sq, Finset.sum_comm]
    calc ∑ ℓ : centeredRange (2 * κ - 1), ∑ i : centeredRange d, ‖bandDiag κ d hd.pos Nraw i ℓ‖ ^ 2
        ≤ ∑ ℓ : centeredRange (2 * κ - 1),
            pre ^ 2 * (d : ℝ) * ((mu1 c ρ κ d)⁻¹ ^ 2 *
              ∑ ω : centeredRange d, ‖Etilde (emb ℓ) ω‖ ^ 2) :=
          Finset.sum_le_sum fun ℓ _ ↦ hcol ℓ
      _ = pre ^ 2 * (d : ℝ) * (mu1 c ρ κ d)⁻¹ ^ 2 *
            ∑ ℓ : centeredRange (2 * κ - 1), ∑ ω : centeredRange d, ‖Etilde (emb ℓ) ω‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ pre ^ 2 * (d : ℝ) * (mu1 c ρ κ d)⁻¹ ^ 2 * frobNorm Etilde ^ 2 := by
          gcongr; rw [frobNorm_sq]
          calc ∑ ℓ : centeredRange (2 * κ - 1), ∑ ω : centeredRange d, ‖Etilde (emb ℓ) ω‖ ^ 2
              = ∑ ℓ' ∈ Finset.image emb (Finset.univ : Finset (centeredRange (2 * κ - 1))),
                  ∑ ω : centeredRange d, ‖Etilde ℓ' ω‖ ^ 2 :=
                (Finset.sum_image (s := (Finset.univ : Finset (centeredRange (2 * κ - 1))))
                  (f := fun ℓ' ↦ ∑ ω : centeredRange d, ‖Etilde ℓ' ω‖ ^ 2)
                  (fun _ _ _ _ h ↦ hemb_inj h)).symm
            _ ≤ ∑ ℓ' : centeredRange L, ∑ ω : centeredRange d, ‖Etilde ℓ' ω‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ((4 * Real.pi ^ 2)⁻¹ * ((Real.sqrt (d : ℝ) * mu1 c ρ κ d)⁻¹) * frobNorm Etilde) ^ 2 := by
          dsimp only [pre]
          have hsq_eq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
          rw [mul_inv (4 * Real.pi ^ 2) (d : ℝ), mul_inv (Real.sqrt (d : ℝ)) (mu1 c ρ κ d),
            mul_pow, mul_pow, mul_pow, mul_pow, inv_pow (Real.sqrt (d : ℝ)) 2, hsq_eq]
          field_simp [h4pi_pos.ne', hd_pos.ne', hmu.ne']
  have hrhs_nonneg : 0 ≤ (4 * Real.pi ^ 2)⁻¹ * ((Real.sqrt (d : ℝ) * mu1 c ρ κ d)⁻¹) *
      frobNorm Etilde := by have := frobNorm_nonneg Etilde; positivity
  nlinarith [frobNorm_nonneg (bandDiag κ d hd.pos Nraw), hrhs_nonneg]

/-- Frobenius norm bound on `N = H(\tilde{N})` (Eq. (26)) in terms of the
Wigner-transformed error matrix `\tilde{E}`. -/
theorem frobNorm_trigPolyNoiseMatrix_le_of_wigner {ρ κ d L : ℕ} (hκ2 : 2 ≤ κ) (hκρ : κ ≤ ρ)
    (hd : Odd d) (hL_eq : L = ρ + κ) (hL : L ∣ d) (c : ℤ → ℂ) (hmu : 0 < mu1 c ρ κ d)
    (E_dL : Matrix (centeredRange d) (centeredRange L) ℂ) :
    frobNorm (trigPolyNoiseMatrix c ρ κ d L E_dL) ≤
      (4 * Real.pi ^ 2)⁻¹ * ((Real.sqrt (d : ℝ) * mu1 c ρ κ d)⁻¹) *
        frobNorm (wignerTransform d L E_dL) :=
  (frobNorm_hermitianize_le _).trans (frobNorm_trigPolyNoiseRaw_le hκ2 hκρ hd hL_eq hL c hmu E_dL)

/-- Combined Frobenius bound (Eq. (26)) on the Hermitianized noise matrix
`N = H(\tilde{N})` under a `C^k` signal (`k ≥ 2`) and trigonometric polynomial mask. -/
theorem frobNorm_trigPolyNoiseMatrix_le {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℂ} (hf : ContDiff ℝ k f)
    (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) (c : ℤ → ℂ) {ρ : ℕ}
    (hρ : Even ρ) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s κ L : ℕ},
      Odd d → Odd r → Odd s → r + s < d → 2 ≤ s → ρ ≤ r →
      2 ≤ κ → κ ≤ ρ → L = ρ + κ → ∀ (hL : L ∣ d),
      0 < mu1 c ρ κ d →
      ∀ {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f (trigPolyMask c ρ) d + η →
      frobNorm (trigPolyNoiseMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL
          (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d))) ≤
        C_fm * ((Real.sqrt (d : ℝ))⁻¹ / mu1 c ρ κ d) *
          (((s : ℝ)⁻¹) ^ (k - 1) +
            (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η)) := by
  obtain ⟨C₀, hC₀_pos, hW⟩ := frobNorm_wignerTransform_sub_le_of_trigPoly hk hf hf_supp c hρ
  let C_fm : ℝ := (4 * Real.pi ^ 2)⁻¹ * max C₀ 1
  have h4pi_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  refine ⟨C_fm, by positivity, ?_⟩
  intro d r s κ L hd hr hs hrs hs2 hρr hκ2 hκρ hL_eq hL hmu Y η hY
  have hN := frobNorm_trigPolyNoiseMatrix_le_of_wigner hκ2 hκρ hd hL_eq hL c hmu
    (subsampleMatrix dvd_rfl hL (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d))
  have hE := hW hd hr hs hrs hs2 hρr dvd_rfl hL hY
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hC₀_le : (4 * Real.pi ^ 2)⁻¹ * C₀ ≤ C_fm := by
    dsimp only [C_fm]; gcongr; exact le_max_left _ _
  have h1_le : (4 * Real.pi ^ 2)⁻¹ ≤ C_fm := by
    calc (4 * Real.pi ^ 2)⁻¹ = (4 * Real.pi ^ 2)⁻¹ * 1 := by ring
      _ ≤ (4 * Real.pi ^ 2)⁻¹ * max C₀ 1 := by gcongr; exact le_max_right _ _
  have hη_nonneg := frobNorm_nonneg (subsampleMatrix dvd_rfl hL η)
  calc frobNorm (trigPolyNoiseMatrix c ρ κ d L (subsampleMatrix dvd_rfl hL
          (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d)))
      ≤ (4 * Real.pi ^ 2)⁻¹ * ((Real.sqrt (d : ℝ) * mu1 c ρ κ d)⁻¹) *
          frobNorm (wignerTransform d L (subsampleMatrix dvd_rfl hL
            (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d))) := hN
    _ ≤ (4 * Real.pi ^ 2)⁻¹ * ((Real.sqrt (d : ℝ) * mu1 c ρ κ d)⁻¹) *
          (C₀ * ((s : ℝ)⁻¹) ^ (k - 1) +
            (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η)) := by gcongr
    _ = ((Real.sqrt (d : ℝ))⁻¹ / mu1 c ρ κ d) *
          (((4 * Real.pi ^ 2)⁻¹ * C₀) * ((s : ℝ)⁻¹) ^ (k - 1) +
            (4 * Real.pi ^ 2)⁻¹ * ((Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ *
              frobNorm (subsampleMatrix dvd_rfl hL η))) := by rw [mul_inv, div_eq_mul_inv]; ring
    _ ≤ ((Real.sqrt (d : ℝ))⁻¹ / mu1 c ρ κ d) * (C_fm * ((s : ℝ)⁻¹) ^ (k - 1) +
          C_fm * ((Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ *
            frobNorm (subsampleMatrix dvd_rfl hL η))) := by gcongr
    _ = C_fm * ((Real.sqrt (d : ℝ))⁻¹ / mu1 c ρ κ d) * (((s : ℝ)⁻¹) ^ (k - 1) +
          (Real.sqrt ((d * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix dvd_rfl hL η)) := by ring

end ReconstructionAndNoise

end Papers.arxiv_2106_02517
