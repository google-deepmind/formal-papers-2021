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

public import Papers.arxiv_2106_02517.Discretization

/-!
# Discrete Wigner Transform, Switchback Identity, and Double Aliasing

Formalization of the Discrete Wigner Transform, initial Frobenius error bounds, Switchback Lemma,
and Double Aliasing Identities from Section 3 and Section 3.2 of *Phase Retrieval for
$L^2([-\pi,\pi])$ via the Provably Accurate and Noise Robust Numerical Inversion of Spectrogram
Measurements* (`arXiv:2106.02517`).

## Main declarations

* `Papers.arxiv_2106_02517.wignerTransform`: discrete Wigner transform `F_L Mᵀ F_Kᵀ` of a
  `K × L` matrix, together with linearity lemmas, entrywise sum formula
  `wignerTransform_entry_eq_sum`, and the Frobenius norm scaling identity
  `frobNorm_wignerTransform_eq`.
* `Papers.arxiv_2106_02517.measZ_sub_measTPrime_trigPoly_le`,
  `Papers.arxiv_2106_02517.frobNorm_wignerTransform_sub_le_of_trigPoly`,
  `Papers.arxiv_2106_02517.frobNorm_wignerTransform_sub_le_of_compact`: Frobenius norm bounds on
  the Wigner-transformed total error matrix under trigonometric polynomial masks (Eq. (11)) and
  compactly supported masks (Eq. (12)).
* `Papers.arxiv_2106_02517.dftVec_mul_circShift_conj`,
  `Papers.arxiv_2106_02517.dftVec_mul_circShift_conj_neg`: discrete Wigner switchback identity
  relating `F_d (x ∘ S_ω x̄)_ℓ` to `F_d (x̂ ∘ S_{-ℓ} x̂̄)_ω`.
* `Papers.arxiv_2106_02517.wignerTransform_subsampleMatrix_measTPrime_eq_space`,
  `Papers.arxiv_2106_02517.wignerTransform_subsampleMatrix_measTPrime_eq_fourier`, and the
  noisy measurement decomposition corollaries
  `wignerTransform_subsampleMatrix_eq_space_add_error` and
  `wignerTransform_subsampleMatrix_eq_fourier_add_error`: double aliasing identities in space and
  Fourier domains (Eqs. (14) and (13)).

## Source correspondence

* `arXiv_main.tex`: Sec 3 (Eqs. (11), (12), (13), (14)); Sec 3.2.

## Formalization notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2106_02517

/-! ### 1. Discrete Wigner Transform and Frobenius Isometry -/

section WignerTransform

/-- Discrete Wigner transform `F_L Mᵀ F_Kᵀ` of a `K × L` complex matrix `M`. -/
@[expose] noncomputable def wignerTransform (K L : ℕ)
    (M : Matrix (centeredRange K) (centeredRange L) ℂ) :
    Matrix (centeredRange L) (centeredRange K) ℂ :=
  fourierMatrix L * Mᵀ * (fourierMatrix K)ᵀ

/-- Definitional formula for `wignerTransform`. -/
theorem wignerTransform_def (K L : ℕ) (M : Matrix (centeredRange K) (centeredRange L) ℂ) :
    wignerTransform K L M = fourierMatrix L * Mᵀ * (fourierMatrix K)ᵀ := rfl

/-- Pointwise entry formula for `wignerTransform`. -/
@[simp, grind =]
theorem wignerTransform_apply (K L : ℕ) (M : Matrix (centeredRange K) (centeredRange L) ℂ)
    (ℓ : centeredRange L) (ω : centeredRange K) :
    wignerTransform K L M ℓ ω = (fourierMatrix L * Mᵀ * (fourierMatrix K)ᵀ) ℓ ω := rfl

/-- Additivity of `wignerTransform`. -/
theorem wignerTransform_add (K L : ℕ)
    (M N : Matrix (centeredRange K) (centeredRange L) ℂ) :
    wignerTransform K L (M + N) = wignerTransform K L M + wignerTransform K L N := by
  rw [wignerTransform_def, wignerTransform_def, wignerTransform_def,
    Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

/-- Subtractivity of `wignerTransform`. -/
theorem wignerTransform_sub (K L : ℕ)
    (M N : Matrix (centeredRange K) (centeredRange L) ℂ) :
    wignerTransform K L (M - N) = wignerTransform K L M - wignerTransform K L N := by
  rw [wignerTransform_def, wignerTransform_def, wignerTransform_def,
    Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- Negation equivariance of `wignerTransform`. -/
theorem wignerTransform_neg (K L : ℕ)
    (M : Matrix (centeredRange K) (centeredRange L) ℂ) :
    wignerTransform K L (-M) = -wignerTransform K L M := by
  rw [wignerTransform_def, wignerTransform_def,
    Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul]

/-- Scalar equivariance of `wignerTransform`. -/
theorem wignerTransform_smul (K L : ℕ) (c : ℂ)
    (M : Matrix (centeredRange K) (centeredRange L) ℂ) :
    wignerTransform K L (c • M) = c • wignerTransform K L M := by
  rw [wignerTransform_def, wignerTransform_def,
    Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Symmetry of the centered discrete Fourier matrix under transposition. -/
theorem fourierMatrix_transpose (d : ℕ) : (fourierMatrix d)ᵀ = fourierMatrix d := by
  ext j k
  rw [Matrix.transpose_apply, fourierMatrix_apply, fourierMatrix_apply]
  congr 3
  ring

/-- Explicit double-sum formula for each entry `(wignerTransform K L M) ℓ ω`. -/
theorem wignerTransform_entry_eq_sum (K L : ℕ)
    (M : Matrix (centeredRange K) (centeredRange L) ℂ)
    (ℓ : centeredRange L) (ω : centeredRange K) :
    wignerTransform K L M ℓ ω =
      ((K : ℂ) * (L : ℂ))⁻¹ * ∑ k : centeredRange K, ∑ m : centeredRange L,
        M k m *
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 : ℤ) * (m.1 : ℤ) / L) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (k.1 : ℤ) / K) := by
  rw [wignerTransform_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, fourierMatrix_apply]
  calc ∑ k : centeredRange K,
        (∑ m : centeredRange L,
          (L : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 : ℤ) * (m.1 : ℤ) / L) *
            M k m) *
          ((K : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (k.1 : ℤ) / K))
      = ∑ k : centeredRange K, ((K : ℂ) * (L : ℂ))⁻¹ *
          ∑ m : centeredRange L, M k m *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 : ℤ) * (m.1 : ℤ) / L) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (k.1 : ℤ) / K) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_inv]
        ring
    _ = ((K : ℂ) * (L : ℂ))⁻¹ * ∑ k : centeredRange K, ∑ m : centeredRange L,
          M k m *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 : ℤ) * (m.1 : ℤ) / L) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (k.1 : ℤ) / K) := by
        rw [← Finset.mul_sum]

/-- Frobenius norm scaling identity for `wignerTransform` when `K` and `L` are odd:
`‖F_L Mᵀ F_Kᵀ‖_F = (√(K * L))⁻¹ * ‖M‖_F`. -/
theorem frobNorm_wignerTransform_eq {K L : ℕ} (hK : Odd K) (hL : Odd L)
    (M : Matrix (centeredRange K) (centeredRange L) ℂ) :
    frobNorm (wignerTransform K L M) = (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm M := by
  let UL : Matrix (centeredRange L) (centeredRange L) ℂ := (Real.sqrt L : ℂ) • fourierMatrix L
  let UK : Matrix (centeredRange K) (centeredRange K) ℂ := (Real.sqrt K : ℂ) • fourierMatrix K
  have hUL : UL ∈ Matrix.unitaryGroup (centeredRange L) ℂ :=
    sqrt_mul_fourierMatrix_mem_unitaryGroup hL
  have hUK : UK ∈ Matrix.unitaryGroup (centeredRange K) ℂ :=
    sqrt_mul_fourierMatrix_mem_unitaryGroup hK
  have hsL : (Real.sqrt L : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL.pos)).ne'
  have hsK : (Real.sqrt K : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK.pos)).ne'
  have hFL : fourierMatrix L = ((Real.sqrt L : ℂ)⁻¹) • UL := by
    dsimp [UL]
    exact (inv_smul_smul₀ hsL _).symm
  have hFK : fourierMatrix K = ((Real.sqrt K : ℂ)⁻¹) • UK := by
    dsimp [UK]
    exact (inv_smul_smul₀ hsK _).symm
  have hW : wignerTransform K L M =
      ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt K : ℂ)⁻¹) • (UL * Mᵀ * UK) := by
    rw [wignerTransform_def, fourierMatrix_transpose, hFL, hFK]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  rw [hW, frobNorm_smul, frobNorm_mul_unitary_right _ hUK,
    frobNorm_mul_unitary_left hUL _, frobNorm_transpose]
  congr 1
  rw [norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← mul_inv, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg K), mul_comm (Real.sqrt K)]

end WignerTransform

/-! ### 2. Discretization and Noise Frobenius Bounds -/

section InitialErrorBounds

/-- Additivity of `subsampleMatrix`. -/
theorem subsampleMatrix_add {d K L : ℕ} (hK : K ∣ d) (hL : L ∣ d)
    (M N : Matrix (centeredRange d) (centeredRange d) ℂ) :
    subsampleMatrix hK hL (M + N) = subsampleMatrix hK hL M + subsampleMatrix hK hL N := by
  ext k ℓ; simp

/-- Subtractivity of `subsampleMatrix`. -/
theorem subsampleMatrix_sub {d K L : ℕ} (hK : K ∣ d) (hL : L ∣ d)
    (M N : Matrix (centeredRange d) (centeredRange d) ℂ) :
    subsampleMatrix hK hL (M - N) = subsampleMatrix hK hL M - subsampleMatrix hK hL N := by
  ext k ℓ; simp

/-- Negation equivariance of `subsampleMatrix`. -/
theorem subsampleMatrix_neg {d K L : ℕ} (hK : K ∣ d) (hL : L ∣ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    subsampleMatrix hK hL (-M) = -subsampleMatrix hK hL M := by
  ext k ℓ; simp

private lemma odd_of_dvd {d K : ℕ} (hd : Odd d) (hK : K ∣ d) : Odd K := by
  obtain ⟨m, rfl⟩ := hK
  exact (Nat.odd_mul.mp hd).1

/-- Combined discretization bound `‖Z - T'‖_∞ ≤ C_{f,m} (1 / s)^(k - 1)` under a trigonometric
polynomial mask. -/
theorem measZ_sub_measTPrime_trigPoly_le {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℂ} (hf : ContDiff ℝ k f)
    (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) (c : ℤ → ℂ) {ρ : ℕ}
    (hρ : Even ρ) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s : ℕ}, Odd d → Odd r → Odd s → r + s < d → 2 ≤ s → ρ ≤ r →
      entrySupNorm (measZ f (trigPolyMask c ρ) d -
        measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d) ≤
          C_fm * ((s : ℝ)⁻¹) ^ (k - 1) := by
  obtain ⟨C_fm, hC_pos, hZT⟩ := measZ_sub_measT_trigPoly_le hk hf hf_supp c hρ
  refine ⟨C_fm, hC_pos, fun {d r s} hd hr hs hrs hs2 hρr ↦ ?_⟩
  have hρr' : (ρ + 1) / 2 ≤ r / 2 := by
    obtain ⟨m, rfl⟩ := hρ
    omega
  have hTT := measT_sub_measTPrime_trigPoly_eq_zero f c hd hr hs hrs hρr'
  have hsplit : measZ f (trigPolyMask c ρ) d -
        measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d =
      (measZ f (trigPolyMask c ρ) d - measT f (trigPolyMask c ρ) d s r) +
        (measT f (trigPolyMask c ρ) d s r -
          measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d) := by abel
  rw [hsplit, hTT, add_zero]
  exact hZT hs2 hρr

/-- General Frobenius bound on the Wigner transform of the subsampled total error matrix
`Y - T' = (Z - T') + η`. -/
theorem frobNorm_wignerTransform_subsampleMatrix_sub_le {d K L : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hL : L ∣ d) (Z T' Y η : Matrix (centeredRange d) (centeredRange d) ℂ)
    (hY : Y = Z + η) :
    frobNorm (wignerTransform K L (subsampleMatrix hK hL (Y - T'))) ≤
      entrySupNorm (Z - T') +
        (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL η) := by
  have hOK : Odd K := odd_of_dvd hd hK
  have hOL : Odd L := odd_of_dvd hd hL
  have hsplit : Y - T' = (Z - T') + η := by rw [hY]; abel
  rw [hsplit, subsampleMatrix_add, wignerTransform_add]
  refine (frobNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [frobNorm_wignerTransform_eq hOK hOL]
    have hle := frobNorm_le_sqrt_card_mul_entrySupNorm (subsampleMatrix hK hL (Z - T'))
    have hcardK : Fintype.card (centeredRange K) = K := by
      simpa using card_centeredRange_of_odd hOK
    have hcardL : Fintype.card (centeredRange L) = L := by
      simpa using card_centeredRange_of_odd hOL
    rw [hcardK, hcardL] at hle
    have hsq_pos : 0 < Real.sqrt ((K * L : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hOK.pos hOL.pos))
    calc (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL (Z - T'))
        ≤ (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ *
            (Real.sqrt ((K * L : ℕ) : ℝ) * entrySupNorm (subsampleMatrix hK hL (Z - T'))) := by
          gcongr
      _ = entrySupNorm (subsampleMatrix hK hL (Z - T')) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
      _ ≤ entrySupNorm (Z - T') := entrySupNorm_subsampleMatrix_le hK hL (Z - T')
  · rw [frobNorm_wignerTransform_eq hOK hOL]

/-- Initial Frobenius bound (Eq. (11)) on the Wigner-transformed error
`Y - T'` under a trigonometric polynomial mask. -/
theorem frobNorm_wignerTransform_sub_le_of_trigPoly {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℂ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (c : ℤ → ℂ) {ρ : ℕ} (hρ : Even ρ) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s K L : ℕ},
      Odd d → Odd r → Odd s → r + s < d → 2 ≤ s → ρ ≤ r →
      ∀ (hK : K ∣ d) (hL : L ∣ d) {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f (trigPolyMask c ρ) d + η →
      frobNorm (wignerTransform K L (subsampleMatrix hK hL
        (Y - measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d))) ≤
        C_fm * ((s : ℝ)⁻¹) ^ (k - 1) +
          (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL η) := by
  obtain ⟨C_fm, hC_pos, hZT'⟩ := measZ_sub_measTPrime_trigPoly_le hk hf hf_supp c hρ
  refine ⟨C_fm, hC_pos, fun {d r s K L} hd hr hs hrs hs2 hρr hK hL {Y η} hY ↦ ?_⟩
  have hgen := frobNorm_wignerTransform_subsampleMatrix_sub_le hd hK hL
    (measZ f (trigPolyMask c ρ) d) (measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d)
    Y η hY
  exact hgen.trans (add_le_add (hZT' hd hr hs hrs hs2 hρr) le_rfl)

/-- Initial Frobenius bound (Eq. (12)) on the Wigner-transformed
error `Y - T'` under a compactly supported mask. -/
theorem frobNorm_wignerTransform_sub_le_of_compact {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ}
    {a b : ℝ} (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hf_a : Function.support f ⊆ Set.Ioo (-a) a) (hm : ContDiff ℝ k m_tilde)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (hb : b ≤ Real.pi)
    (hab : a + b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d r s K L : ℕ},
      Odd d → Odd r → Odd s → r + s < d → 2 ≤ s → 2 ≤ r →
      ∀ (hK : K ∣ d) (hL : L ∣ d) {Y η : Matrix (centeredRange d) (centeredRange d) ℂ},
      Y = measZ f m_tilde d + η →
      frobNorm (wignerTransform K L (subsampleMatrix hK hL
        (Y - measTPrime (vecX f d s) (vecZ m_tilde d) d))) ≤
        C_fm * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1)) +
          (Real.sqrt ((K * L : ℕ) : ℝ))⁻¹ * frobNorm (subsampleMatrix hK hL η) := by
  obtain ⟨C_fm, hC_pos, hZT'⟩ :=
    measZ_sub_measTPrime_compact_le hk hf hf_supp hf_a hm hm_supp hb hab
  refine ⟨C_fm, hC_pos, fun {d r s K L} hd hr hs hrs hs2 hr2 hK hL {Y η} hY ↦ ?_⟩
  have hgen := frobNorm_wignerTransform_subsampleMatrix_sub_le hd hK hL
    (measZ f m_tilde d) (measTPrime (vecX f d s) (vecZ m_tilde d) d) Y η hY
  exact hgen.trans (add_le_add (hZT' hd hr hs hrs hs2 hr2) le_rfl)

end InitialErrorBounds

/-! ### 3. Switchback Identity -/

section Switchback

private lemma star_cexp_two_pi_I_mul_div (d : ℕ) (n a : ℤ) :
    star (Complex.exp (2 * Real.pi * Complex.I * n * a / d)) =
      Complex.exp (-2 * Real.pi * Complex.I * n * a / d) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  ring

private lemma star_cexp_neg_two_pi_I_mul_div' (d : ℕ) (n a : ℤ) :
    star (Complex.exp (-2 * Real.pi * Complex.I * n * a / d)) =
      Complex.exp (2 * Real.pi * Complex.I * n * a / d) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  ring

private lemma dvd_sub_eq_iff_modCentered {d : ℕ} (hd : Odd d) (a : ℤ) {n : ℤ}
    (hn : n ∈ centeredRange d) :
    (d : ℤ) ∣ (a - n) ↔ n = modCentered d a := by
  rw [← Int.modEq_iff_dvd, Int.modEq_comm, ← modCentered_eq_iff_modeq hd hn a, eq_comm]

/-- Discrete Wigner switchback identity: for odd `d` and any
`x : ℤ → ℂ` and `ω, ℓ : ℤ`,
`F_d (x ∘ S_ω x̄)_ℓ = d * exp(2π i ω ℓ / d) * F_d (x̂ ∘ S_{-ℓ} x̂̄)_ω`. -/
theorem dftVec_mul_circShift_conj {d : ℕ} (hd : Odd d) (x : ℤ → ℂ) (ω ℓ : ℤ) :
    dftVec d (fun p ↦ x p * circShift d ω (fun r ↦ star (x r)) p) ℓ =
      (d : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * ℓ / d) *
        dftVec d (fun m ↦ dftVec d x m * circShift d (-ℓ) (fun r ↦ star (dftVec d x r)) m) ω := by
  set xhat : ℤ → ℂ := dftVec d x
  have hx_eq : ∀ {p : ℤ}, p ∈ centeredRange d →
      x p = ∑ m ∈ centeredRange d, xhat m * Complex.exp (2 * Real.pi * Complex.I * m * p / d) :=
    fun hp ↦ by simpa only [idftVec_apply] using (idftVec_dftVec hd x hp).symm
  have hstar_shift : ∀ p : ℤ,
      circShift d ω (fun r ↦ star (x r)) p =
        ∑ n ∈ centeredRange d, star (xhat n) *
          Complex.exp (-2 * Real.pi * Complex.I * n * (p + ω) / d) := fun p ↦ by
    rw [circShift_apply, hx_eq (modCentered_mem hd.pos (p + ω)), star_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul', star_cexp_two_pi_I_mul_div, cexp_neg_two_pi_I_mul_modCentered_div]
    push_cast; ring
  have hexpand : ∀ p ∈ centeredRange d,
      x p * circShift d ω (fun r ↦ star (x r)) p *
          Complex.exp (-2 * Real.pi * Complex.I * ℓ * p / d) =
        ∑ m ∈ centeredRange d, ∑ n ∈ centeredRange d,
          xhat m * star (xhat n) * Complex.exp (-2 * Real.pi * Complex.I * n * ω / d) *
            Complex.exp (2 * Real.pi * Complex.I * (m - n - ℓ : ℤ) * p / d) := fun p hp ↦ by
    rw [hx_eq hp, hstar_shift p, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * m * p / d) *
          Complex.exp (-2 * Real.pi * Complex.I * n * (p + ω) / d) *
          Complex.exp (-2 * Real.pi * Complex.I * ℓ * p / d) =
        Complex.exp (-2 * Real.pi * Complex.I * n * ω / d) *
          Complex.exp (2 * Real.pi * Complex.I * (m - n - ℓ : ℤ) * p / d) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc xhat m * Complex.exp (2 * Real.pi * Complex.I * m * p / d) *
          (star (xhat n) * Complex.exp (-2 * Real.pi * Complex.I * n * (p + ω) / d)) *
          Complex.exp (-2 * Real.pi * Complex.I * ℓ * p / d)
        = xhat m * star (xhat n) *
            (Complex.exp (2 * Real.pi * Complex.I * m * p / d) *
              Complex.exp (-2 * Real.pi * Complex.I * n * (p + ω) / d) *
              Complex.exp (-2 * Real.pi * Complex.I * ℓ * p / d)) := by ring
      _ = _ := by rw [hexp]; ring
  rw [dftVec_apply, Finset.sum_congr rfl hexpand, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  have hinner : ∀ m ∈ centeredRange d,
      ∑ n ∈ centeredRange d, ∑ p ∈ centeredRange d,
        xhat m * star (xhat n) * Complex.exp (-2 * Real.pi * Complex.I * n * ω / d) *
          Complex.exp (2 * Real.pi * Complex.I * (m - n - ℓ : ℤ) * p / d) =
      (d : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * ℓ / d) *
        (xhat m * circShift d (-ℓ) (fun r ↦ star (xhat r)) m *
          Complex.exp (-2 * Real.pi * Complex.I * ω * m / d)) := fun m _ ↦ by
    have hterm_n : ∀ n ∈ centeredRange d,
        ∑ p ∈ centeredRange d,
          xhat m * star (xhat n) * Complex.exp (-2 * Real.pi * Complex.I * n * ω / d) *
            Complex.exp (2 * Real.pi * Complex.I * (m - n - ℓ : ℤ) * p / d) =
        if n = modCentered d (m - ℓ) then
          xhat m * star (xhat (modCentered d (m - ℓ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (modCentered d (m - ℓ)) * ω / d) * (d : ℂ)
        else 0 := fun n hn ↦ by
      rw [← Finset.mul_sum, sum_centeredRange_cexp_eq_ite hd (m - n - ℓ)]
      have heq : (d : ℤ) ∣ (m - n - ℓ) ↔ n = modCentered d (m - ℓ) := by
        simpa only [show m - n - ℓ = (m - ℓ) - n by ring] using
          dvd_sub_eq_iff_modCentered hd (m - ℓ) hn
      simp only [heq]
      split_ifs with hnm <;> simp [hnm]
    rw [Finset.sum_congr rfl hterm_n]
    simp only [Finset.sum_ite_eq', modCentered_mem hd.pos (m - ℓ), ↓reduceIte]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (modCentered d (m - ℓ)) * ω / d) =
        Complex.exp (2 * Real.pi * Complex.I * ω * ℓ / d) *
          Complex.exp (-2 * Real.pi * Complex.I * ω * m / d) := by
      have hcomm : -2 * (Real.pi : ℂ) * Complex.I * (modCentered d (m - ℓ) : ℂ) * (ω : ℂ) / d =
          -2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (modCentered d (m - ℓ) : ℂ) / d := by ring
      rw [hcomm, cexp_neg_two_pi_I_mul_modCentered_div, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp, circShift_apply, show m + -ℓ = m - ℓ by ring]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, dftVec_apply]
  have hcancel : (d : ℂ)⁻¹ * ((d : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * ℓ / d)) =
      (d : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * ℓ / d) * (d : ℂ)⁻¹ := by ring
  rw [← mul_assoc, hcancel, mul_assoc]

/-- Negated-index switchback identity (`ℓ ↦ -ℓ`) for `dftVec`. -/
theorem dftVec_mul_circShift_conj_neg {d : ℕ} (hd : Odd d) (x : ℤ → ℂ) (ω ℓ : ℤ) :
    dftVec d (fun p ↦ x p * circShift d ω (fun r ↦ star (x r)) p) (-ℓ) =
      (d : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ω * ℓ / d) *
        dftVec d (fun m ↦ dftVec d x m * circShift d ℓ (fun r ↦ star (dftVec d x r)) m) ω := by
  have h := dftVec_mul_circShift_conj hd x ω (-ℓ)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * ((-ℓ : ℤ) : ℂ) / d) =
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (ℓ : ℂ) / d) := by
    congr 1; push_cast; ring
  rw [neg_neg, hexp] at h
  exact h

end Switchback

/-! ### 4. Double Aliasing Identities -/

section DoubleAliasing

private lemma sum_centeredRange_div_modCentered_sub {d A : ℕ} (hd : Odd d) (hA : A ∣ d)
    (a : ℤ) (F : ℤ → ℂ) :
    ∑ p ∈ centeredRange (d / A), F (modCentered d (a - p * (A : ℤ))) =
      ∑ r ∈ centeredRange d, if (A : ℤ) ∣ (r - a) then F r else 0 := by
  have hA_odd : Odd A := odd_of_dvd hd hA
  have hM_dvd : (d / A) ∣ d := Nat.div_dvd_of_dvd hA
  have hM_odd : Odd (d / A) := odd_of_dvd hd hM_dvd
  have hA_pos : (0 : ℤ) < (A : ℤ) := Int.natCast_pos.mpr hA_odd.pos
  have hM_pos : 0 < d / A := hM_odd.pos
  have hd_eq : d = (d / A) * A := (Nat.div_mul_cancel hA).symm
  have hd_eq_z : (d : ℤ) = ((d / A : ℕ) : ℤ) * (A : ℤ) := by exact_mod_cast hd_eq
  rw [← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun p _ ↦ modCentered d (a - p * (A : ℤ)))
    (fun r _ ↦ modCentered (d / A) (-((r - a) / (A : ℤ))))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p _
    rw [Finset.mem_filter]
    refine ⟨modCentered_mem hd.pos _, ?_⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (modCentered_modeq d (a - p * (A : ℤ)))
    have hr_sub : modCentered d (a - p * (A : ℤ)) - a =
        (A : ℤ) * (-p - ((d / A : ℕ) : ℤ) * q) := by
      have h1 : a - p * (A : ℤ) - modCentered d (a - p * (A : ℤ)) = (d : ℤ) * q := hq
      rw [hd_eq_z] at h1
      linarith
    exact ⟨-p - ((d / A : ℕ) : ℤ) * q, hr_sub⟩
  · intro r _
    exact modCentered_mem hM_pos _
  · intro p hp
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (modCentered_modeq d (a - p * (A : ℤ)))
    have hdiv : modCentered d (a - p * (A : ℤ)) - a =
        (A : ℤ) * (-p - ((d / A : ℕ) : ℤ) * q) := by
      rw [hd_eq_z] at hq
      linarith
    rw [hdiv, Int.mul_ediv_cancel_left _ hA_pos.ne']
    have hmod : -(-p - ((d / A : ℕ) : ℤ) * q) ≡ p [ZMOD ((d / A : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-q, by ring⟩
    exact (modCentered_eq_iff_modeq hM_odd hp _).mpr hmod
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hr_mem, hdiv⟩ := hr
    have hmul : (A : ℤ) * ((r - a) / (A : ℤ)) = r - a := Int.mul_ediv_cancel' hdiv
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp
      (modCentered_modeq (d / A) (-((r - a) / (A : ℤ)))).symm
    have hmod : a - modCentered (d / A) (-((r - a) / (A : ℤ))) * (A : ℤ) ≡ r [ZMOD (d : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨q, ?_⟩
      have h1 : modCentered (d / A) (-((r - a) / (A : ℤ))) - (-((r - a) / (A : ℤ))) =
          ((d / A : ℕ) : ℤ) * q := hq
      rw [hd_eq_z]
      nlinarith
    exact (modCentered_eq_iff_modeq hd hr_mem _).mpr hmod

private lemma sum_centeredRange_filter_dvd_eq_fourier {d M : ℕ} (hd : Odd d) (hM : M ∣ d)
    (p₁ : ℤ) (H : ℤ → ℂ) :
    (∑ r ∈ centeredRange d, if (M : ℤ) ∣ (r - p₁) then H r else 0) =
      (M : ℂ)⁻¹ * ∑ q ∈ centeredRange M, ∑ r ∈ centeredRange d,
        Complex.exp (-2 * Real.pi * Complex.I * q * (r - p₁) / M) * H r := by
  have hM_odd : Odd M := odd_of_dvd hd hM
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
  have hrewrite : ∀ r ∈ centeredRange d,
      (if (M : ℤ) ∣ (r - p₁) then H r else 0) =
        (M : ℂ)⁻¹ * ∑ q ∈ centeredRange M,
          Complex.exp (-2 * Real.pi * Complex.I * q * (r - p₁) / M) * H r := fun r _ ↦ by
    rw [← Finset.sum_mul]
    have hsum_q : ∑ q ∈ centeredRange M,
          Complex.exp (-2 * Real.pi * Complex.I * q * (r - p₁) / M) =
        if (M : ℤ) ∣ (r - p₁) then (M : ℂ) else 0 := by
      have hcongr : ∑ q ∈ centeredRange M,
            Complex.exp (-2 * Real.pi * Complex.I * q * (r - p₁) / M) =
          ∑ q ∈ centeredRange M,
            Complex.exp (-2 * Real.pi * Complex.I * (r - p₁ : ℤ) * q / M) :=
        Finset.sum_congr rfl fun q _ ↦ by congr 1; push_cast; ring
      rw [hcongr, sum_centeredRange_cexp_neg_eq_ite hM_odd (r - p₁)]
    rw [hsum_q]
    split_ifs <;> simp [hM_ne]
  rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum, Finset.sum_comm]

private lemma cexp_neg_two_pi_I_mul_div_sub {d L : ℕ} (hL : L ∣ d) (hd : Odd d) (ℓ p₁ r : ℤ)
    (m : ℤ) (hr : r = modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) :
    Complex.exp (-2 * Real.pi * Complex.I * ℓ * m / L) =
      Complex.exp (-2 * Real.pi * Complex.I * ℓ * (p₁ - r) / d) := by
  set ML : ℕ := d / L
  have hL_odd : Odd L := odd_of_dvd hd hL
  have hML_odd : Odd ML := odd_of_dvd hd (Nat.div_dvd_of_dvd hL)
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_odd.pos.ne'
  have hML_ne : (ML : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hML_odd.pos.ne'
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hd_eq : (d : ℤ) = (L : ℤ) * (ML : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hL).symm
  have hd_eq_c : (d : ℂ) = (L : ℂ) * (ML : ℂ) := by exact_mod_cast hd_eq
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (modCentered_modeq d (p₁ - m * (ML : ℤ))).symm
  have hpr : p₁ - r = m * (ML : ℤ) + (d : ℤ) * (-t) := by
    rw [hr]; linarith
  have harg : -2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ) * ((p₁ - r : ℤ) : ℂ) / (d : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ) * (m : ℂ) / (L : ℂ) +
        ((-ℓ * -t : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hpr]
    push_cast
    rw [hd_eq_c]
    field_simp [hL_ne, hd_ne, hML_ne]
    ring
  rw [← Int.cast_sub, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma subsampleMatrix_measTPrime_eq_double_sum {d K L : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hL : L ∣ d) (x z : ℤ → ℂ) (k : centeredRange K) (m : centeredRange L) :
    subsampleMatrix hK hL (measTPrime x z d) k m =
      (4 * (Real.pi : ℂ) ^ 2) * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
        ∑ p₁ ∈ centeredRange d, ∑ p₂ ∈ centeredRange d,
          x p₁ * star (x p₂) *
            z (modCentered d (p₁ - m.1 * ((d / L : ℕ) : ℤ))) *
            star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ)))) *
            Complex.exp (-2 * Real.pi * Complex.I * k.1 * p₁ / K) *
            Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K) := by
  have hK_odd : Odd K := odd_of_dvd hd hK
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_odd.pos.ne'
  have hdK_c : (d : ℂ) = (K : ℂ) * ((d / K : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hK).symm
  have hnorm_sq : ∀ u : ℂ, ((‖u‖ : ℂ) ^ 2) = u * star u := fun u ↦ by
    have h := congrArg Complex.ofReal (Complex.normSq_eq_norm_sq u)
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, ← Complex.star_def] at h
    simpa using h.symm
  rw [subsampleMatrix_apply, measTPrime_apply]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  rw [hnorm_sq, dftVec_apply]
  have hstar_dft : star ((d : ℂ)⁻¹ * ∑ p₂ ∈ centeredRange d,
        x p₂ * circShift d (-(m.1 * ((d / L : ℕ) : ℤ))) z p₂ *
          Complex.exp (-2 * Real.pi * Complex.I *
            ((k.1 * ((d / K : ℕ) : ℤ) : ℤ) : ℂ) * p₂ / d)) =
      (d : ℂ)⁻¹ * ∑ p₂ ∈ centeredRange d,
        star (x p₂) * star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ)))) *
          Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K) := by
    have hinv : star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by simp
    rw [star_mul', hinv, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [star_mul', star_mul',
      star_cexp_neg_two_pi_I_mul_div' d (k.1 * ((d / K : ℕ) : ℤ)) p₂, circShift_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k.1 * ((d / K : ℕ) : ℤ) : ℤ) : ℂ) *
          (p₂ : ℂ) / (d : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (p₂ : ℂ) / (K : ℂ) := by
      rw [Int.cast_mul, Int.cast_natCast, hdK_c]; field_simp [hK_ne, hd_ne]
    rw [harg, show p₂ + -(m.1 * ((d / L : ℕ) : ℤ)) = p₂ - m.1 * ((d / L : ℕ) : ℤ) by ring]
  rw [hstar_dft]
  have hmul_sum : (∑ p₁ ∈ centeredRange d,
        x p₁ * circShift d (-(m.1 * ((d / L : ℕ) : ℤ))) z p₁ *
          Complex.exp (-2 * Real.pi * Complex.I *
            ((k.1 * ((d / K : ℕ) : ℤ) : ℤ) : ℂ) * p₁ / d)) *
      (∑ p₂ ∈ centeredRange d,
        star (x p₂) * star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ)))) *
          Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K)) =
      ∑ p₁ ∈ centeredRange d, ∑ p₂ ∈ centeredRange d,
        x p₁ * star (x p₂) *
          z (modCentered d (p₁ - m.1 * ((d / L : ℕ) : ℤ))) *
          star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ)))) *
          Complex.exp (-2 * Real.pi * Complex.I * k.1 * p₁ / K) *
          Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [circShift_apply,
      show p₁ + -(m.1 * ((d / L : ℕ) : ℤ)) = p₁ - m.1 * ((d / L : ℕ) : ℤ) by ring]
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((k.1 * ((d / K : ℕ) : ℤ) : ℤ) : ℂ) *
          (p₁ : ℂ) / (d : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (p₁ : ℂ) / (K : ℂ) := by
      rw [Int.cast_mul, Int.cast_natCast, hdK_c]; field_simp [hK_ne, hd_ne]
    rw [harg]
    ring
  set S₁ : ℂ := ∑ p₁ ∈ centeredRange d,
    x p₁ * circShift d (-(m.1 * ((d / L : ℕ) : ℤ))) z p₁ *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((k.1 * ((d / K : ℕ) : ℤ) : ℤ) : ℂ) * p₁ / d)
  set S₂ : ℂ := ∑ p₂ ∈ centeredRange d,
    star (x p₂) * star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ)))) *
      Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K)
  calc 4 * (Real.pi : ℂ) ^ 2 * (((d : ℂ)⁻¹ * S₁) * ((d : ℂ)⁻¹ * S₂))
      = 4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * (S₁ * S₂) := by ring
    _ = _ := by rw [hmul_sum]

private lemma wignerTransform_subsampleMatrix_measTPrime_step1 {d K L : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hL : L ∣ d) (x z : ℤ → ℂ) (ℓ : centeredRange L) (ω : centeredRange K) :
    wignerTransform K L (subsampleMatrix hK hL (measTPrime x z d)) ℓ ω =
      ((K : ℂ) * (L : ℂ))⁻¹ * (4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * (K : ℂ)) *
        ∑ p ∈ centeredRange (d / K), ∑ p₁ ∈ centeredRange d,
          x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
            ∑ m ∈ centeredRange L,
              z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
                circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u))
                  (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
                Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L) := by
  have hK_odd : Odd K := odd_of_dvd hd hK
  rw [wignerTransform_entry_eq_sum]
  simp_rw [subsampleMatrix_measTPrime_eq_double_sum hd hK hL x z]
  have hfactor : ∀ (k : centeredRange K) (m : centeredRange L),
      (4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
        ∑ p₁ ∈ centeredRange d, ∑ p₂ ∈ centeredRange d,
          x p₁ * star (x p₂) *
            z (modCentered d (p₁ - m.1 * ((d / L : ℕ) : ℤ))) *
            star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ)))) *
            Complex.exp (-2 * Real.pi * Complex.I * k.1 * p₁ / K) *
            Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K)) *
        Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 : ℤ) * (m.1 : ℤ) / L) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (k.1 : ℤ) / K) =
      4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
        ∑ p₁ ∈ centeredRange d, ∑ p₂ ∈ centeredRange d,
          Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m.1 / L) *
            (x p₁ * star (x p₂) *
              z (modCentered d (p₁ - m.1 * ((d / L : ℕ) : ℤ))) *
              star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ))))) *
            Complex.exp (2 * Real.pi * Complex.I * (p₂ - (p₁ + ω.1) : ℤ) * k.1 / K) := by
    intro k m
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * k.1 * p₁ / K) *
          Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (k.1 : ℤ) / K) =
        Complex.exp (2 * Real.pi * Complex.I * (p₂ - (p₁ + ω.1) : ℤ) * k.1 / K) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc 4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
          (x p₁ * star (x p₂) * z (modCentered d (p₁ - m.1 * ((d / L : ℕ) : ℤ))) *
            star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ)))) *
            Complex.exp (-2 * Real.pi * Complex.I * k.1 * p₁ / K) *
            Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K)) *
          Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m.1 / L) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (k.1 : ℤ) / K)
        = 4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
            (Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m.1 / L) *
              (x p₁ * star (x p₂) *
                z (modCentered d (p₁ - m.1 * ((d / L : ℕ) : ℤ))) *
                star (z (modCentered d (p₂ - m.1 * ((d / L : ℕ) : ℤ))))) *
              (Complex.exp (-2 * Real.pi * Complex.I * k.1 * p₁ / K) *
                Complex.exp (2 * Real.pi * Complex.I * k.1 * p₂ / K) *
                Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (k.1 : ℤ) / K))) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hfactor]
  rw [Finset.sum_comm]
  rw [Finset.sum_coe_sort (centeredRange L) (fun m ↦
    ∑ k : centeredRange K, 4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
      ∑ p₁ ∈ centeredRange d, ∑ p₂ ∈ centeredRange d,
        Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L) *
          (x p₁ * star (x p₂) *
            z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
            star (z (modCentered d (p₂ - m * ((d / L : ℕ) : ℤ))))) *
          Complex.exp (2 * Real.pi * Complex.I * (p₂ - (p₁ + ω.1) : ℤ) * k.1 / K))]
  have hk_sum : ∀ m : ℤ,
      (∑ k : centeredRange K, 4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
        ∑ p₁ ∈ centeredRange d, ∑ p₂ ∈ centeredRange d,
          Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L) *
            (x p₁ * star (x p₂) *
              z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
              star (z (modCentered d (p₂ - m * ((d / L : ℕ) : ℤ))))) *
            Complex.exp (2 * Real.pi * Complex.I * (p₂ - (p₁ + ω.1) : ℤ) * k.1 / K)) =
      (4 * (Real.pi : ℂ) ^ 2 * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * (K : ℂ)) *
        ∑ p₁ ∈ centeredRange d,
          Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L) *
            ∑ p₂ ∈ centeredRange d,
              (if (K : ℤ) ∣ (p₂ - (p₁ + ω.1)) then
                x p₁ * star (x p₂) *
                  z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
                  star (z (modCentered d (p₂ - m * ((d / L : ℕ) : ℤ))))
              else 0) := fun m ↦ by
    rw [← Finset.mul_sum]
    rw [Finset.sum_coe_sort (centeredRange K) (fun k ↦
      ∑ p₁ ∈ centeredRange d, ∑ p₂ ∈ centeredRange d,
        Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L) *
          (x p₁ * star (x p₂) *
            z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
            star (z (modCentered d (p₂ - m * ((d / L : ℕ) : ℤ))))) *
          Complex.exp (2 * Real.pi * Complex.I * (p₂ - (p₁ + ω.1) : ℤ) * k / K))]
    rw [Finset.sum_comm]
    have hinner_m :
        (∑ p₁ ∈ centeredRange d, ∑ k ∈ centeredRange K, ∑ p₂ ∈ centeredRange d,
          Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L) *
            (x p₁ * star (x p₂) *
              z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
              star (z (modCentered d (p₂ - m * ((d / L : ℕ) : ℤ))))) *
            Complex.exp (2 * Real.pi * Complex.I * (p₂ - (p₁ + ω.1) : ℤ) * k / K)) =
        (K : ℂ) * ∑ p₁ ∈ centeredRange d,
          Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L) *
            ∑ p₂ ∈ centeredRange d,
              (if (K : ℤ) ∣ (p₂ - (p₁ + ω.1)) then
                x p₁ * star (x p₂) *
                  z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
                  star (z (modCentered d (p₂ - m * ((d / L : ℕ) : ℤ))))
              else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [← Finset.mul_sum, sum_centeredRange_cexp_eq_ite hK_odd (p₂ - (p₁ + ω.1))]
      split_ifs <;> simp [mul_comm, mul_left_comm]
    rw [hinner_m]
    ring
  simp_rw [hk_sum]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hp_bij : ∀ m ∈ centeredRange L, ∀ p₁ ∈ centeredRange d,
      Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L) *
        (∑ p₂ ∈ centeredRange d,
          (if (K : ℤ) ∣ (p₂ - (p₁ + ω.1)) then
            x p₁ * star (x p₂) *
              z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
              star (z (modCentered d (p₂ - m * ((d / L : ℕ) : ℤ))))
          else 0)) =
      ∑ p ∈ centeredRange (d / K),
        x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
          (z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
            circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u))
              (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
            Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L)) := fun m _ p₁ _ ↦ by
    rw [← sum_centeredRange_div_modCentered_sub hd hK (p₁ + ω.1)
      (fun p₂ ↦ x p₁ * star (x p₂) *
        z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
        star (z (modCentered d (p₂ - m * ((d / L : ℕ) : ℤ))))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hz_eq : modCentered d (modCentered d (p₁ + ω.1 - p * (K : ℤ)) - m * ((d / L : ℕ) : ℤ)) =
        modCentered d (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ)) + (ω.1 - p * (K : ℤ))) := by
      rw [sub_eq_add_neg _ (m * ((d / L : ℕ) : ℤ)), modCentered_add_left,
        modCentered_add_left]
      congr 1; ring
    have hp_eq : modCentered d (p₁ + ω.1 - p * (K : ℤ)) =
        modCentered d (p₁ + (ω.1 - p * (K : ℤ))) := by ring_nf
    rw [circShift_apply, circShift_apply, hz_eq, hp_eq]
    ring
  rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun p₁ hp₁ ↦ hp_bij m hm p₁ hp₁]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [← Finset.mul_sum]

private lemma sum_centeredRange_mul_cexp_eq_fourier_sum {d L : ℕ} (hd : Odd d) (hL : L ∣ d)
    (z : ℤ → ℂ) (ℓ a p₁ : ℤ) :
    (∑ m ∈ centeredRange L,
      z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
        circShift d a (fun u ↦ star (z u)) (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ℓ * m / L)) =
      ((d / L : ℕ) : ℂ)⁻¹ * ∑ q ∈ centeredRange (d / L),
        Complex.exp (-2 * Real.pi * Complex.I * (ℓ - q * (L : ℤ)) * p₁ / d) *
          ∑ r ∈ centeredRange d,
            z r * circShift d a (fun u ↦ star (z u)) r *
              Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ) * r / d) := by
  set ML : ℕ := d / L
  have hML_dvd : ML ∣ d := Nat.div_dvd_of_dvd hL
  have hL_odd : Odd L := odd_of_dvd hd hL
  have hML_odd : Odd ML := odd_of_dvd hd hML_dvd
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_odd.pos.ne'
  have hML_ne : (ML : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hML_odd.pos.ne'
  have hdL_c : (d : ℂ) = (L : ℂ) * (ML : ℂ) := by exact_mod_cast (Nat.mul_div_cancel' hL).symm
  let F : ℤ → ℂ := fun r ↦ z r * circShift d a (fun u ↦ star (z u)) r
  let H : ℤ → ℂ := fun r ↦ F r * Complex.exp (-2 * Real.pi * Complex.I * ℓ * (p₁ - r) / d)
  have hcongr_m : ∀ m ∈ centeredRange L,
      F (modCentered d (p₁ - m * (ML : ℤ))) *
        Complex.exp (-2 * Real.pi * Complex.I * ℓ * m / L) =
      H (modCentered d (p₁ - m * (ML : ℤ))) := fun m _ ↦ by
    dsimp only [H]
    rw [cexp_neg_two_pi_I_mul_div_sub hL hd ℓ p₁ _ m rfl]
  rw [Finset.sum_congr rfl hcongr_m]
  have hL_eq : L = d / ML := (Nat.div_div_self hL hd.pos.ne').symm
  calc ∑ m ∈ centeredRange L, H (modCentered d (p₁ - m * (ML : ℤ)))
      = ∑ m ∈ centeredRange (d / ML), H (modCentered d (p₁ - m * (ML : ℤ))) := by rw [← hL_eq]
    _ = ∑ r ∈ centeredRange d, if (ML : ℤ) ∣ (r - p₁) then H r else 0 :=
        sum_centeredRange_div_modCentered_sub hd hML_dvd p₁ H
    _ = (ML : ℂ)⁻¹ * ∑ q ∈ centeredRange ML, ∑ r ∈ centeredRange d,
          Complex.exp (-2 * Real.pi * Complex.I * q * (r - p₁) / ML) * H r :=
        sum_centeredRange_filter_dvd_eq_fourier hd hML_dvd p₁ H
    _ = (ML : ℂ)⁻¹ * ∑ q ∈ centeredRange ML,
          Complex.exp (-2 * Real.pi * Complex.I * (ℓ - q * (L : ℤ)) * p₁ / d) *
            ∑ r ∈ centeredRange d,
              F r * Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ) * r / d) := by
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [H]
        have hexp : Complex.exp (-2 * Real.pi * Complex.I * (q : ℂ) * (r - p₁) / ML) *
              Complex.exp (-2 * Real.pi * Complex.I * ℓ * (p₁ - r) / d) =
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ - q * (L : ℤ)) * p₁ / d) *
              Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ) * r / d) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          rw [hdL_c]
          push_cast
          field_simp [hL_ne, hML_ne]
          ring
        calc Complex.exp (-2 * Real.pi * Complex.I * (q : ℂ) * (r - p₁) / ML) *
              (F r * Complex.exp (-2 * Real.pi * Complex.I * ℓ * (p₁ - r) / d))
            = F r * (Complex.exp (-2 * Real.pi * Complex.I * (q : ℂ) * (r - p₁) / ML) *
                Complex.exp (-2 * Real.pi * Complex.I * ℓ * (p₁ - r) / d)) := by ring
          _ = _ := by rw [hexp]; ring

/-- Space-domain double aliasing identity (Eq. (14)): for odd `d` with
`K ∣ d` and `L ∣ d`, the discrete Wigner transform of `(T'_{K,L})` splits into `(d/L) × (d/K)`
aliased products of DFTs of spatial autocorrelations of `x` and `z`. -/
theorem wignerTransform_subsampleMatrix_measTPrime_eq_space {d K L : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hL : L ∣ d) (x z : ℤ → ℂ) (ℓ : centeredRange L) (ω : centeredRange K) :
    wignerTransform K L (subsampleMatrix hK hL (measTPrime x z d)) ℓ ω =
      (4 * (Real.pi : ℂ) ^ 2 / d) *
        ∑ q ∈ centeredRange (d / L), ∑ p ∈ centeredRange (d / K),
          dftVec d (fun r ↦ x r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) r)
            (ℓ.1 - q * (L : ℤ)) *
          dftVec d (fun r ↦ z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r)
            (q * (L : ℤ) - ℓ.1) := by
  set ML : ℕ := d / L
  have hK_odd : Odd K := odd_of_dvd hd hK
  have hL_odd : Odd L := odd_of_dvd hd hL
  have hML_odd : Odd ML := odd_of_dvd hd (Nat.div_dvd_of_dvd hL)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_odd.pos.ne'
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_odd.pos.ne'
  have hML_ne : (ML : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hML_odd.pos.ne'
  have hdL_c : (d : ℂ) = (L : ℂ) * (ML : ℂ) := by exact_mod_cast (Nat.mul_div_cancel' hL).symm
  rw [wignerTransform_subsampleMatrix_measTPrime_step1 hd hK hL x z ℓ ω]
  have hsub :
      (∑ p ∈ centeredRange (d / K), ∑ p₁ ∈ centeredRange d,
        x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
          ∑ m ∈ centeredRange L,
            z (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
              circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u))
                (modCentered d (p₁ - m * ((d / L : ℕ) : ℤ))) *
              Complex.exp (-2 * Real.pi * Complex.I * ℓ.1 * m / L)) =
      (ML : ℂ)⁻¹ *
        ∑ q ∈ centeredRange ML, ∑ p ∈ centeredRange (d / K),
          (∑ p₁ ∈ centeredRange d,
            x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
              Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 - q * (L : ℤ)) * p₁ / d)) *
          (∑ r ∈ centeredRange d,
            z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r *
              Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ.1) * r / d)) := by
    simp_rw [sum_centeredRange_mul_cexp_eq_fourier_sum hd hL z ℓ.1 _]
    have hterm : ∀ p ∈ centeredRange (d / K), ∀ p₁ ∈ centeredRange d,
        x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
          ((ML : ℂ)⁻¹ * ∑ q ∈ centeredRange ML,
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 - q * (L : ℤ)) * p₁ / d) *
              ∑ r ∈ centeredRange d,
                z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r *
                  Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ.1) * r / d)) =
        (ML : ℂ)⁻¹ * ∑ q ∈ centeredRange ML,
          (x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
            Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 - q * (L : ℤ)) * p₁ / d)) *
          (∑ r ∈ centeredRange d,
            z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r *
              Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ.1) * r / d)) := by
      intro p _ p₁ _
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun p₁ hp₁ ↦ hterm p hp p₁ hp₁]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_mul]
  rw [hsub]
  have hRHS_dft :
      (4 * (Real.pi : ℂ) ^ 2 / d) *
        ∑ q ∈ centeredRange ML, ∑ p ∈ centeredRange (d / K),
          dftVec d (fun r ↦ x r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) r)
            (ℓ.1 - q * (L : ℤ)) *
          dftVec d (fun r ↦ z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r)
            (q * (L : ℤ) - ℓ.1) =
      (4 * (Real.pi : ℂ) ^ 2 / d) * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
        ∑ q ∈ centeredRange ML, ∑ p ∈ centeredRange (d / K),
          (∑ p₁ ∈ centeredRange d,
            x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
              Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 - q * (L : ℤ)) * p₁ / d)) *
          (∑ r ∈ centeredRange d,
            z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r *
              Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ.1) * r / d)) := by
    simp_rw [dftVec_apply, Int.cast_sub, Int.cast_mul]
    have hpull : ∀ q ∈ centeredRange ML,
        (∑ p ∈ centeredRange (d / K),
          ((d : ℂ)⁻¹ * ∑ p₁ ∈ centeredRange d,
            x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
              Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 - q * (L : ℤ)) * p₁ / d)) *
          ((d : ℂ)⁻¹ * ∑ r ∈ centeredRange d,
            z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r *
              Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ.1) * r / d))) =
        ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) * ∑ p ∈ centeredRange (d / K),
          (∑ p₁ ∈ centeredRange d,
            x p₁ * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) p₁ *
              Complex.exp (-2 * Real.pi * Complex.I * (ℓ.1 - q * (L : ℤ)) * p₁ / d)) *
          (∑ r ∈ centeredRange d,
            z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r *
              Complex.exp (-2 * Real.pi * Complex.I * (q * (L : ℤ) - ℓ.1) * r / d)) := by
      intro q _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
    ring
  rw [hRHS_dft, ← mul_assoc _ (ML : ℂ)⁻¹, ← mul_assoc]
  congr 1
  rw [hdL_c]
  field_simp [hK_ne, hL_ne, hML_ne, hd_ne]

/-- Fourier-domain double aliasing identity (Eq. (13)): for odd `d` with
`K ∣ d` and `L ∣ d`, the discrete Wigner transform of `(T'_{K,L})` equals `4π² d` times the
`(d/L) × (d/K)` aliased sum of DFTs of frequency-domain autocorrelations of `x̂` and `ẑ`. -/
theorem wignerTransform_subsampleMatrix_measTPrime_eq_fourier {d K L : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hL : L ∣ d) (x z : ℤ → ℂ) (ℓ : centeredRange L) (ω : centeredRange K) :
    wignerTransform K L (subsampleMatrix hK hL (measTPrime x z d)) ℓ ω =
      (4 * (Real.pi : ℂ) ^ 2 * d) *
        ∑ q ∈ centeredRange (d / L), ∑ p ∈ centeredRange (d / K),
          dftVec d (fun r ↦ dftVec d x r *
            circShift d (q * (L : ℤ) - ℓ.1) (fun u ↦ star (dftVec d x u)) r)
            (ω.1 - p * (K : ℤ)) *
          dftVec d (fun r ↦ dftVec d z r *
            circShift d (ℓ.1 - q * (L : ℤ)) (fun u ↦ star (dftVec d z u)) r)
            (ω.1 - p * (K : ℤ)) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  rw [wignerTransform_subsampleMatrix_measTPrime_eq_space hd hK hL x z ℓ ω]
  have hterm : ∀ q ∈ centeredRange (d / L), ∀ p ∈ centeredRange (d / K),
      dftVec d (fun r ↦ x r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) r)
        (ℓ.1 - q * (L : ℤ)) *
      dftVec d (fun r ↦ z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r)
        (q * (L : ℤ) - ℓ.1) =
      (d : ℂ) * (d : ℂ) *
        (dftVec d (fun r ↦ dftVec d x r *
          circShift d (q * (L : ℤ) - ℓ.1) (fun u ↦ star (dftVec d x u)) r)
          (ω.1 - p * (K : ℤ)) *
        dftVec d (fun r ↦ dftVec d z r *
          circShift d (ℓ.1 - q * (L : ℤ)) (fun u ↦ star (dftVec d z u)) r)
          (ω.1 - p * (K : ℤ))) := fun q _ p _ ↦ by
    let a : ℤ := ω.1 - p * (K : ℤ)
    let b : ℤ := ℓ.1 - q * (L : ℤ)
    have h1 := dftVec_mul_circShift_conj hd x a b
    have h2 := dftVec_mul_circShift_conj hd z a (-b)
    have hb : -b = q * (L : ℤ) - ℓ.1 := by dsimp [b]; ring
    have hnegb : -(-b) = b := neg_neg b
    rw [hnegb, hb] at h2
    change dftVec d (fun r ↦ x r * circShift d a (fun u ↦ star (x u)) r) b *
        dftVec d (fun r ↦ z r * circShift d a (fun u ↦ star (z u)) r) (q * (L : ℤ) - ℓ.1) =
      (d : ℂ) * (d : ℂ) *
        (dftVec d (fun r ↦ dftVec d x r *
          circShift d (q * (L : ℤ) - ℓ.1) (fun u ↦ star (dftVec d x u)) r) a *
        dftVec d (fun r ↦ dftVec d z r * circShift d b (fun u ↦ star (dftVec d z u)) r) a)
    rw [h1, h2, hb]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (d : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((q * (L : ℤ) - ℓ.1 : ℤ) : ℂ) / (d : ℂ)) =
        1 := by
      rw [← Complex.exp_add]
      have hzero : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) / (d : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) *
            ((q * (L : ℤ) - ℓ.1 : ℤ) : ℂ) / (d : ℂ) = 0 := by
        dsimp [b]; push_cast; ring
      rw [hzero, Complex.exp_zero]
    set A : ℂ := dftVec d (fun m ↦ dftVec d x m *
      circShift d (q * (L : ℤ) - ℓ.1) (fun r ↦ star (dftVec d x r)) m) a
    set B : ℂ := dftVec d (fun m ↦ dftVec d z m *
      circShift d b (fun r ↦ star (dftVec d z r)) m) a
    set e₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (d : ℂ))
    set e₂ : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((q * (L : ℤ) - ℓ.1 : ℤ) : ℂ) / (d : ℂ))
    calc ((d : ℂ) * e₁ * A) * ((d : ℂ) * e₂ * B)
        = (d : ℂ) * (d : ℂ) * (e₁ * e₂) * (A * B) := by ring
      _ = (d : ℂ) * (d : ℂ) * (A * B) := by rw [hexp, mul_one]
  rw [Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun p hp ↦ hterm q hq p hp]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  field_simp [hd_ne]

/-- Decomposition of the Wigner-transformed subsampled measurements `Y_{K,L}` into the space-domain
double aliasing formula (Eq. (14)) plus the transformed error `E = Y - T'`.
-/
theorem wignerTransform_subsampleMatrix_eq_space_add_error {d K L : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hL : L ∣ d) (x z : ℤ → ℂ)
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ)
    (ℓ : centeredRange L) (ω : centeredRange K) :
    wignerTransform K L (subsampleMatrix hK hL Y) ℓ ω =
      (4 * (Real.pi : ℂ) ^ 2 / d) *
        ∑ q ∈ centeredRange (d / L), ∑ p ∈ centeredRange (d / K),
          dftVec d (fun r ↦ x r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (x u)) r)
            (ℓ.1 - q * (L : ℤ)) *
          dftVec d (fun r ↦ z r * circShift d (ω.1 - p * (K : ℤ)) (fun u ↦ star (z u)) r)
            (q * (L : ℤ) - ℓ.1) +
        wignerTransform K L (subsampleMatrix hK hL (Y - measTPrime x z d)) ℓ ω := by
  have hY : Y = measTPrime x z d + (Y - measTPrime x z d) := by abel
  conv_lhs => rw [hY, subsampleMatrix_add, wignerTransform_add]
  rw [Matrix.add_apply, wignerTransform_subsampleMatrix_measTPrime_eq_space hd hK hL x z ℓ ω]

/-- Decomposition of the Wigner-transformed subsampled measurements `Y_{K,L}` into the
Fourier-domain double aliasing formula (Eq. (13)) plus the transformed
error `E = Y - T'`. -/
theorem wignerTransform_subsampleMatrix_eq_fourier_add_error {d K L : ℕ} (hd : Odd d)
    (hK : K ∣ d) (hL : L ∣ d) (x z : ℤ → ℂ)
    (Y : Matrix (centeredRange d) (centeredRange d) ℂ)
    (ℓ : centeredRange L) (ω : centeredRange K) :
    wignerTransform K L (subsampleMatrix hK hL Y) ℓ ω =
      (4 * (Real.pi : ℂ) ^ 2 * d) *
        ∑ q ∈ centeredRange (d / L), ∑ p ∈ centeredRange (d / K),
          dftVec d (fun r ↦ dftVec d x r *
            circShift d (q * (L : ℤ) - ℓ.1) (fun u ↦ star (dftVec d x u)) r)
            (ω.1 - p * (K : ℤ)) *
          dftVec d (fun r ↦ dftVec d z r *
            circShift d (ℓ.1 - q * (L : ℤ)) (fun u ↦ star (dftVec d z u)) r)
            (ω.1 - p * (K : ℤ)) +
        wignerTransform K L (subsampleMatrix hK hL (Y - measTPrime x z d)) ℓ ω := by
  have hY : Y = measTPrime x z d + (Y - measTPrime x z d) := by abel
  conv_lhs => rw [hY, subsampleMatrix_add, wignerTransform_add]
  rw [Matrix.add_apply, wignerTransform_subsampleMatrix_measTPrime_eq_fourier hd hK hL x z ℓ ω]

end DoubleAliasing

end Papers.arxiv_2106_02517
