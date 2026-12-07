module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.JordanWigner

import Mathlib.Algebra.Field.GeomSum

/-!
# Sector Fourier Transforms and Spin-Chain Parity Projectors

This module formalizes the unitary positive- and negative-parity momentum Fourier transforms,
momentum-space CAR fermion operators, real-space Fourier inversion, and spin-chain parity
projections from Section 2 (``, lines 138–192) of Białończyk, Gómez-Ruiz, and
del Campo, *Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.posFourierMatrix`,
  `Papers.arxiv_2105_05055.negFourierMatrix`,
  `Papers.arxiv_2105_05055.posFourierMatrix_unitary`,
  `Papers.arxiv_2105_05055.negFourierMatrix_unitary`: unitary Fourier transforms on the
  positive- and negative-parity momentum grids $\mathbf{K}^+$ and $\mathbf{K}^-$ for even chain
  length $N = 2m$.
* `Papers.arxiv_2105_05055.posMomentumFermion`,
  `Papers.arxiv_2105_05055.negMomentumFermion`,
  `Papers.arxiv_2105_05055.isCARFamily_posMomentumFermion`,
  `Papers.arxiv_2105_05055.isCARFamily_negMomentumFermion`,
  `Papers.arxiv_2105_05055.carTotalParity_posMomentumFermion`,
  `Papers.arxiv_2105_05055.carTotalParity_negMomentumFermion`: momentum-space CAR fermion
  operators, total parity preservation, and real-space Fourier inversion
  (`jwFermion_eq_fourier_posMomentumFermion`, `jwFermion_eq_fourier_negMomentumFermion`).
* `Papers.arxiv_2105_05055.posSpinParityProj`,
  `Papers.arxiv_2105_05055.negSpinParityProj`: orthogonal spin-chain parity projections
  $P_\pm = \frac{1}{2}(I \pm P)$ and commutation with `xySpinHamiltonian`.

## Source correspondence

* Section 2 (``, lines 138–192): `posFourierMatrix`, `negFourierMatrix`,
  `posFourierMatrix_unitary`, `negFourierMatrix_unitary`, `posMomentumFermion`,
  `negMomentumFermion`, `isCARFamily_posMomentumFermion`, `isCARFamily_negMomentumFermion`,
  `carTotalParity_posMomentumFermion`, `carTotalParity_negMomentumFermion`,
  `jwFermion_eq_fourier_posMomentumFermion`, `jwFermion_eq_fourier_negMomentumFermion`,
  `posSpinParityProj`, `negSpinParityProj`.

## Formalization Notes

None in this module (see `JordanWigner` and `SectorHamiltonians` for Section 2 pairing errata).
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.arxiv_2105_05055

/-! ### 1. Sector Momentum Grid Properties and Discrete Fourier Orthogonality -/

section SectorFourierOperators

private lemma exp_neg_pi_div_four_mul_conj :
    Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) *
        star (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have harg : -Complex.I * (Real.pi : ℂ) / 4 +
      (starRingEnd ℂ) (-Complex.I * (Real.pi : ℂ) / 4) = 0 := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [harg, Complex.exp_zero]

private lemma fourier_entry_mul_conj (m : ℕ) (hm : 0 < m) (θ₁ θ₂ : ℝ) (j : ℕ) :
    ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ₁ : ℂ) * (j : ℂ))) *
      star ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ₂ : ℂ) * (j : ℂ))) =
      ((2 * m : ℂ)⁻¹) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ))) ^ j := by
  have hsqrt : (((Real.sqrt (2 * m) : ℝ) : ℂ) * ((Real.sqrt (2 * m) : ℝ) : ℂ)) = (2 * m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have hstar : star (Complex.exp (Complex.I * (θ₂ : ℂ) * (j : ℂ))) =
      Complex.exp (-Complex.I * (θ₂ : ℂ) * (j : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  have hpow : Complex.exp (Complex.I * (θ₁ : ℂ) * (j : ℂ)) *
      Complex.exp (-Complex.I * (θ₂ : ℂ) * (j : ℂ)) =
      (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ))) ^ j := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ₁ : ℂ) * (j : ℂ))) *
      star ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ₂ : ℂ) * (j : ℂ)))
      = ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) *
            star (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4))) /
          (((Real.sqrt (2 * m) : ℝ) : ℂ) * ((Real.sqrt (2 * m) : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * (θ₁ : ℂ) * (j : ℂ)) *
            star (Complex.exp (Complex.I * (θ₂ : ℂ) * (j : ℂ)))) := by
          simp only [star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
          ring
    _ = ((2 * m : ℂ)⁻¹) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ))) ^ j := by
          rw [exp_neg_pi_div_four_mul_conj, hsqrt, hstar, hpow, one_div]

private lemma sum_exp_mul_I_sub_eq_zero {N : ℕ} (_hN : 0 < N) {α : ℝ}
    (hperiod : ∃ z : ℤ, (N : ℝ) * α = 2 * z * Real.pi)
    (hne : ∀ z : ℤ, α ≠ 2 * z * Real.pi) :
    ∑ j : Fin N, (Complex.exp (Complex.I * (α : ℂ))) ^ j.1 = 0 := by
  let r : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hr1 : r ≠ 1 := by
    intro h
    obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h
    have him := congrArg Complex.im hz
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero] at him
    exact hne z (by linarith)
  have hrN : r ^ N = 1 := by
    obtain ⟨z, hz⟩ := hperiod
    dsimp only [r]
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨z, ?_⟩
    have hcz : (N : ℂ) * (α : ℂ) = 2 * (z : ℂ) * (Real.pi : ℂ) := by exact_mod_cast hz
    calc (N : ℂ) * (Complex.I * (α : ℂ)) = Complex.I * ((N : ℂ) * (α : ℂ)) := by ring
      _ = Complex.I * (2 * (z : ℂ) * (Real.pi : ℂ)) := by rw [hcz]
      _ = (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ r ^ j), geom_sum_eq hr1, hrN, sub_self, zero_div]

private lemma eq_of_sub_eq_int_mul_two_pi {a b : ℝ}
    (ha : a ∈ Set.Ioc (-Real.pi) Real.pi) (hb : b ∈ Set.Ioc (-Real.pi) Real.pi)
    {z : ℤ} (hz : a - b = 2 * z * Real.pi) : a = b := by
  have hlt : -(2 * Real.pi) < 2 * (z : ℝ) * Real.pi := by linarith [ha.1, hb.2]
  have hgt : 2 * (z : ℝ) * Real.pi < 2 * Real.pi := by linarith [ha.2, hb.1]
  have hz1 : (-1 : ℝ) < z := by nlinarith [Real.pi_pos]
  have hz2 : (z : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hz_gt : (-1 : ℤ) < z := by exact_mod_cast hz1
  have hz_lt : z < 1 := by exact_mod_cast hz2
  have hz0 : z = 0 := by omega
  subst hz0
  simp only [Int.cast_zero, mul_zero, zero_mul] at hz
  exact sub_eq_zero.mp hz

private lemma sum_fourier_orthog {m : ℕ} (hm : 0 < m) {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Set.Ioc (-Real.pi) Real.pi) (h2 : θ₂ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hperiod : ∃ z : ℤ, (2 * m : ℝ) * (θ₁ - θ₂) = 2 * z * Real.pi) :
    ∑ j : Fin (2 * m),
        star ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ₁ : ℂ) * (j.1 : ℂ))) *
        ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ₂ : ℂ) * (j.1 : ℂ))) =
      if θ₁ = θ₂ then 1 else 0 := by
  have hm_ne : (2 * m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hterm : (∑ j : Fin (2 * m),
      star ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ₁ : ℂ) * (j.1 : ℂ))) *
      ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ₂ : ℂ) * (j.1 : ℂ)))) =
      (2 * m : ℂ)⁻¹ * ∑ j : Fin (2 * m),
        (Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ))) ^ j.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (star _), fourier_entry_mul_conj m hm θ₂ θ₁ j.1]
  rw [hterm]
  by_cases h12 : θ₁ = θ₂
  · subst h12
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast
    exact inv_mul_cancel₀ hm_ne
  · rw [ite_eq_right_iff.mpr fun h ↦ (h12 h).elim]
    have hper' : ∃ z : ℤ, ((2 * m : ℕ) : ℝ) * (θ₂ - θ₁) = 2 * z * Real.pi := by
      obtain ⟨z, hz⟩ := hperiod
      refine ⟨-z, ?_⟩
      push_cast at hz ⊢
      linarith
    have hne' : ∀ z : ℤ, θ₂ - θ₁ ≠ 2 * z * Real.pi := fun z hz ↦
      h12 (eq_of_sub_eq_int_mul_two_pi h2 h1 hz).symm
    rw [sum_exp_mul_I_sub_eq_zero (by omega : 0 < 2 * m) hper' hne', mul_zero]

private lemma unitary_right_of_left_eq_one {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    {U : Matrix α β ℂ} (hU : Uᴴ * U = 1) : U * Uᴴ = 1 := by
  let e : α ≃ β := Fintype.equivOfCardEq hcard
  let A : Matrix β β ℂ := U.submatrix e.symm id
  let B : Matrix β β ℂ := Uᴴ.submatrix id e.symm
  have hBA : B * A = 1 := by
    ext a b
    have h := congr_fun₂ hU a b
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply, Equiv.sum_comp e.symm] using
      (by
        calc (B * A) a b = ∑ x : β, Uᴴ a (e.symm x) * U (e.symm x) b := by
              simp [B, A, Matrix.mul_apply]
          _ = ∑ p : α, Uᴴ a p * U p b := Equiv.sum_comp e.symm (fun p ↦ Uᴴ a p * U p b)
          _ = if a = b then 1 else 0 := by simpa [Matrix.mul_apply, Matrix.one_apply] using h)
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  ext x y
  have h := congr_fun₂ hAB (e x) (e y)
  simpa [A, B, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h

/-- Positive-parity momentum quantization `(2m) * fullPosMomentum m p = (2z + 1)π`. -/
theorem two_mul_m_mul_fullPosMomentum (m : ℕ) (hm : 0 < m) (p : FullPosMomentumIdx m) :
    ∃ z : ℤ, (2 * m : ℝ) * fullPosMomentum m p = (2 * z + 1) * Real.pi := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rcases p with j | j
  · refine ⟨j.1, ?_⟩
    rw [fullPosMomentum_apply_inl, posMomentum_def]
    push_cast
    field_simp
  · refine ⟨-(j.1 : ℤ) - 1, ?_⟩
    rw [fullPosMomentum_apply_inr, posMomentum_def]
    push_cast
    field_simp
    ring

/-- Injectivity of `fullPosMomentum m` for `0 < m`. -/
theorem fullPosMomentum_inj (m : ℕ) (hm : 0 < m) :
    Function.Injective (fullPosMomentum m) := by
  intro p q hpq
  rcases p with i | i <;> rcases q with j | j
  · have := congrArg (fun x ↦ x * (2 * (m : ℝ)) / Real.pi) hpq
    simp only [fullPosMomentum_apply_inl, posMomentum_def] at this
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at this
    have hij : (i : ℕ) = j := by exact_mod_cast (by linarith : (i : ℝ) = j)
    exact congrArg Sum.inl (Fin.ext hij)
  · have hi := posMomentum_pos m i
    have hj := posMomentum_pos m j
    simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr] at hpq
    linarith
  · have hi := posMomentum_pos m i
    have hj := posMomentum_pos m j
    simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr] at hpq
    linarith
  · have := congrArg (fun x ↦ (-x) * (2 * (m : ℝ)) / Real.pi) hpq
    simp only [fullPosMomentum_apply_inr, posMomentum_def] at this
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at this
    have hij : (i : ℕ) = j := by exact_mod_cast (by linarith : (i : ℝ) = j)
    exact congrArg Sum.inr (Fin.ext hij)

/-- Every positive-parity momentum lies strictly inside `(-π, π)`. -/
theorem fullPosMomentum_mem_Ioo_neg_pi_pi (m : ℕ) (p : FullPosMomentumIdx m) :
    fullPosMomentum m p ∈ Set.Ioo (-Real.pi) Real.pi := by
  rcases p with j | j <;>
    simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr]
  · have h := posMomentum_mem_Ioo m j
    exact ⟨by linarith [h.1, Real.pi_pos], h.2⟩
  · have h := posMomentum_mem_Ioo m j
    exact ⟨by linarith [h.2], by linarith [h.1, Real.pi_pos]⟩

/-- Negative-parity momentum quantization `(2m) * fullNegMomentum m p = 2zπ`. -/
theorem two_mul_m_mul_fullNegMomentum (m : ℕ) (hm : 0 < m) (p : FullNegMomentumIdx m) :
    ∃ z : ℤ, (2 * m : ℝ) * fullNegMomentum m p = 2 * z * Real.pi := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rcases p with (j | j) | (_ | _)
  · refine ⟨(j.1 : ℤ) + 1, ?_⟩
    rw [fullNegMomentum_apply_inl_inl, negMomentum_def]
    push_cast
    field_simp
  · refine ⟨-((j.1 : ℤ) + 1), ?_⟩
    rw [fullNegMomentum_apply_inl_inr, negMomentum_def]
    push_cast
    field_simp
  · exact ⟨0, by simp⟩
  · exact ⟨m, by simp⟩

/-- Injectivity of `fullNegMomentum m` for `0 < m`. -/
theorem fullNegMomentum_inj (m : ℕ) (hm : 0 < m) :
    Function.Injective (fullNegMomentum m) := by
  intro p q hpq
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases p with (i | i) | (_ | _) <;> rcases q with (j | j) | (_ | _)
  · have := congrArg (fun x ↦ x * (2 * (m : ℝ)) / Real.pi) hpq
    simp only [fullNegMomentum_apply_inl_inl, negMomentum_def] at this
    field_simp at this
    have hij : (i : ℕ) = j := by exact_mod_cast (by linarith : (i : ℝ) = j)
    exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext hij)
  · have hi := negMomentum_pos m i; have hj := negMomentum_pos m j
    simp only [fullNegMomentum_apply_inl_inl, fullNegMomentum_apply_inl_inr] at hpq; linarith
  · have hi := negMomentum_pos m i
    simp only [fullNegMomentum_apply_inl_inl, fullNegMomentum_apply_inr_false] at hpq; linarith
  · have hi := negMomentum_lt_pi m i
    simp only [fullNegMomentum_apply_inl_inl, fullNegMomentum_apply_inr_true] at hpq; linarith
  · have hi := negMomentum_pos m i; have hj := negMomentum_pos m j
    simp only [fullNegMomentum_apply_inl_inr, fullNegMomentum_apply_inl_inl] at hpq; linarith
  · have := congrArg (fun x ↦ (-x) * (2 * (m : ℝ)) / Real.pi) hpq
    simp only [fullNegMomentum_apply_inl_inr, negMomentum_def] at this
    field_simp at this
    have hij : (i : ℕ) = j := by exact_mod_cast (by linarith : (i : ℝ) = j)
    exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext hij)
  · have hi := negMomentum_pos m i
    simp only [fullNegMomentum_apply_inl_inr, fullNegMomentum_apply_inr_false] at hpq; linarith
  · have hi := negMomentum_lt_pi m i
    have h0 := negMomentum_pos m i
    simp only [fullNegMomentum_apply_inl_inr, fullNegMomentum_apply_inr_true] at hpq; linarith
  · have hj := negMomentum_pos m j
    simp only [fullNegMomentum_apply_inr_false, fullNegMomentum_apply_inl_inl] at hpq; linarith
  · have hj := negMomentum_pos m j
    simp only [fullNegMomentum_apply_inr_false, fullNegMomentum_apply_inl_inr] at hpq; linarith
  · rfl
  · simp only [fullNegMomentum_apply_inr_false, fullNegMomentum_apply_inr_true] at hpq
    linarith [Real.pi_pos]
  · have hj := negMomentum_lt_pi m j
    simp only [fullNegMomentum_apply_inr_true, fullNegMomentum_apply_inl_inl] at hpq; linarith
  · have hj := negMomentum_lt_pi m j; have h0 := negMomentum_pos m j
    simp only [fullNegMomentum_apply_inr_true, fullNegMomentum_apply_inl_inr] at hpq; linarith
  · simp only [fullNegMomentum_apply_inr_true, fullNegMomentum_apply_inr_false] at hpq
    linarith [Real.pi_pos]
  · rfl

/-- Every negative-parity momentum lies in `(-π, π]`. -/
theorem fullNegMomentum_mem_Ioc (m : ℕ) (p : FullNegMomentumIdx m) :
    fullNegMomentum m p ∈ Set.Ioc (-Real.pi) Real.pi := by
  rcases p with (j | j) | (_ | _) <;>
    simp only [fullNegMomentum_apply_inl_inl, fullNegMomentum_apply_inl_inr,
      fullNegMomentum_apply_inr_false, fullNegMomentum_apply_inr_true]
  · have h := negMomentum_mem_Ioo m j
    exact ⟨by linarith [h.1, Real.pi_pos], h.2.le⟩
  · have h := negMomentum_mem_Ioo m j
    exact ⟨by linarith [h.2], by linarith [h.1, Real.pi_pos]⟩
  · exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  · exact ⟨by linarith [Real.pi_pos], le_rfl⟩

/-- Positive-parity sector unitary Fourier transform matrix
$U^+_{j, k} = \frac{e^{-\mathrm{i}\pi / 4}}{\sqrt{2m}} e^{\mathrm{i} k j}$ for
$j \in \mathrm{Fin}(2m)$ and $k \in \mathbf{K}^+$. -/
def posFourierMatrix (m : ℕ) : Matrix (Fin (2 * m)) (FullPosMomentumIdx m) ℂ :=
  Matrix.of fun j p ↦
    (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) * (j.1 : ℂ))

/-- Definitional expansion of `posFourierMatrix`. -/
theorem posFourierMatrix_def (m : ℕ) :
    posFourierMatrix m = Matrix.of fun j p ↦
      (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) * (j.1 : ℂ)) := by rfl

@[simp, grind =]
theorem posFourierMatrix_apply (m : ℕ) (j : Fin (2 * m)) (p : FullPosMomentumIdx m) :
    posFourierMatrix m j p =
      (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) * (j.1 : ℂ)) := by rfl

/-- Unitarity (`U * Uᴴ = 1 ∧ Uᴴ * U = 1`) of `posFourierMatrix m` for `0 < m`. -/
theorem posFourierMatrix_unitary (m : ℕ) (hm : 0 < m) :
    posFourierMatrix m * (posFourierMatrix m)ᴴ = 1 ∧
      (posFourierMatrix m)ᴴ * posFourierMatrix m = 1 := by
  have hleft : (posFourierMatrix m)ᴴ * posFourierMatrix m = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, posFourierMatrix_apply,
      Matrix.one_apply]
    obtain ⟨zp, hzp⟩ := two_mul_m_mul_fullPosMomentum m hm p
    obtain ⟨zq, hzq⟩ := two_mul_m_mul_fullPosMomentum m hm q
    have hper : ∃ z : ℤ, (2 * m : ℝ) * (fullPosMomentum m p - fullPosMomentum m q) =
        2 * z * Real.pi := ⟨zp - zq, by push_cast; linarith⟩
    have hp := fullPosMomentum_mem_Ioo_neg_pi_pi m p
    have hq := fullPosMomentum_mem_Ioo_neg_pi_pi m q
    rw [sum_fourier_orthog hm ⟨hp.1, hp.2.le⟩ ⟨hq.1, hq.2.le⟩ hper]
    simp only [(fullPosMomentum_inj m hm).eq_iff]
  refine ⟨unitary_right_of_left_eq_one ?_ hleft, hleft⟩
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- Negative-parity sector unitary Fourier transform matrix
$U^-_{j, k} = \frac{e^{-\mathrm{i}\pi / 4}}{\sqrt{2m}} e^{\mathrm{i} k j}$ for
$j \in \mathrm{Fin}(2m)$ and $k \in \mathbf{K}^-$. -/
def negFourierMatrix (m : ℕ) : Matrix (Fin (2 * m)) (FullNegMomentumIdx m) ℂ :=
  Matrix.of fun j p ↦
    (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) * (j.1 : ℂ))

/-- Definitional expansion of `negFourierMatrix`. -/
theorem negFourierMatrix_def (m : ℕ) :
    negFourierMatrix m = Matrix.of fun j p ↦
      (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) * (j.1 : ℂ)) := by rfl

@[simp, grind =]
theorem negFourierMatrix_apply (m : ℕ) (j : Fin (2 * m)) (p : FullNegMomentumIdx m) :
    negFourierMatrix m j p =
      (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) * (j.1 : ℂ)) := by rfl

/-- Unitarity (`U * Uᴴ = 1 ∧ Uᴴ * U = 1`) of `negFourierMatrix m` for `0 < m`. -/
theorem negFourierMatrix_unitary (m : ℕ) (hm : 0 < m) :
    negFourierMatrix m * (negFourierMatrix m)ᴴ = 1 ∧
      (negFourierMatrix m)ᴴ * negFourierMatrix m = 1 := by
  have hleft : (negFourierMatrix m)ᴴ * negFourierMatrix m = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, negFourierMatrix_apply,
      Matrix.one_apply]
    obtain ⟨zp, hzp⟩ := two_mul_m_mul_fullNegMomentum m hm p
    obtain ⟨zq, hzq⟩ := two_mul_m_mul_fullNegMomentum m hm q
    have hper : ∃ z : ℤ, (2 * m : ℝ) * (fullNegMomentum m p - fullNegMomentum m q) =
        2 * z * Real.pi := ⟨zp - zq, by push_cast; linarith⟩
    rw [sum_fourier_orthog hm (fullNegMomentum_mem_Ioc m p) (fullNegMomentum_mem_Ioc m q) hper]
    simp only [(fullNegMomentum_inj m hm).eq_iff]
  refine ⟨unitary_right_of_left_eq_one ?_ hleft, hleft⟩
  rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Positive-parity momentum fermion operators $c_k = \sum_j (U^+)^\dagger_{k, j} c_j$ for
$k \in \mathbf{K}^+$. -/
def posMomentumFermion (m : ℕ) (k : FullPosMomentumIdx m) :
    Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ :=
  carTransform (posFourierMatrix m)ᴴ (jwFermion (2 * m)) k

/-- Definitional expansion of `posMomentumFermion`. -/
theorem posMomentumFermion_def (m : ℕ) :
    posMomentumFermion m = carTransform (posFourierMatrix m)ᴴ (jwFermion (2 * m)) := by rfl

/-- Negative-parity momentum fermion operators $c_k = \sum_j (U^-)^\dagger_{k, j} c_j$ for
$k \in \mathbf{K}^-$. -/
def negMomentumFermion (m : ℕ) (k : FullNegMomentumIdx m) :
    Matrix (Fin (2 * m) → Fin 2) (Fin (2 * m) → Fin 2) ℂ :=
  carTransform (negFourierMatrix m)ᴴ (jwFermion (2 * m)) k

/-- Definitional expansion of `negMomentumFermion`. -/
theorem negMomentumFermion_def (m : ℕ) :
    negMomentumFermion m = carTransform (negFourierMatrix m)ᴴ (jwFermion (2 * m)) := by rfl

/-- The positive-parity momentum fermion operators form an `IsCARFamily`. -/
theorem isCARFamily_posMomentumFermion (m : ℕ) (hm : 0 < m) :
    IsCARFamily (posMomentumFermion m) := by
  have hu := posFourierMatrix_unitary m hm
  rw [posMomentumFermion_def]
  exact isCARFamily_carTransform (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
    (isCARFamily_jwFermion (2 * m))

/-- The negative-parity momentum fermion operators form an `IsCARFamily`. -/
theorem isCARFamily_negMomentumFermion (m : ℕ) (hm : 0 < m) :
    IsCARFamily (negMomentumFermion m) := by
  have hu := negFourierMatrix_unitary m hm
  rw [negMomentumFermion_def]
  exact isCARFamily_carTransform (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
    (isCARFamily_jwFermion (2 * m))

/-- Total parity of `posMomentumFermion m` equals `spinChainParity (2 * m)`. -/
theorem carTotalParity_posMomentumFermion (m : ℕ) (hm : 0 < m) :
    carTotalParity (isCARFamily_posMomentumFermion m hm) = spinChainParity (2 * m) := by
  have hu := posFourierMatrix_unitary m hm
  have hcar : carTotalParity (isCARFamily_posMomentumFermion m hm) =
      carTotalParity (isCARFamily_jwFermion (2 * m)) :=
    carTotalParity_carTransform
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.1)
      (isCARFamily_jwFermion (2 * m))
  exact hcar.trans (carTotalParity_jwFermion (2 * m))

/-- Total parity of `negMomentumFermion m` equals `spinChainParity (2 * m)`. -/
theorem carTotalParity_negMomentumFermion (m : ℕ) (hm : 0 < m) :
    carTotalParity (isCARFamily_negMomentumFermion m hm) = spinChainParity (2 * m) := by
  have hu := negFourierMatrix_unitary m hm
  have hcar : carTotalParity (isCARFamily_negMomentumFermion m hm) =
      carTotalParity (isCARFamily_jwFermion (2 * m)) :=
    carTotalParity_carTransform
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.2)
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hu.1)
      (isCARFamily_jwFermion (2 * m))
  exact hcar.trans (carTotalParity_jwFermion (2 * m))

/-- Fourier inversion on the positive-parity momentum grid:
$c_j = \frac{e^{-\mathrm{i}\pi / 4}}{\sqrt{2m}}
\sum_{k \in \mathbf{K}^+} c_k e^{\mathrm{i} k j}$. -/
theorem jwFermion_eq_fourier_posMomentumFermion (m : ℕ) (hm : 0 < m) (j : Fin (2 * m)) :
    jwFermion (2 * m) j =
      ∑ p : FullPosMomentumIdx m,
        ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (fullPosMomentum m p : ℂ) * (j.1 : ℂ))) •
          posMomentumFermion m p := by
  have hu := (posFourierMatrix_unitary m hm).1
  have htr : carTransform (posFourierMatrix m) (posMomentumFermion m) = jwFermion (2 * m) := by
    rw [posMomentumFermion_def, carTransform_carTransform, hu, carTransform_one]
  simpa only [carTransform_apply, posFourierMatrix_apply] using (congrFun htr j).symm

/-- Fourier inversion on the negative-parity momentum grid:
$c_j = \frac{e^{-\mathrm{i}\pi / 4}}{\sqrt{2m}}
\sum_{k \in \mathbf{K}^-} c_k e^{\mathrm{i} k j}$. -/
theorem jwFermion_eq_fourier_negMomentumFermion (m : ℕ) (hm : 0 < m) (j : Fin (2 * m)) :
    jwFermion (2 * m) j =
      ∑ p : FullNegMomentumIdx m,
        ((Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) / ((Real.sqrt (2 * m) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (fullNegMomentum m p : ℂ) * (j.1 : ℂ))) •
          negMomentumFermion m p := by
  have hu := (negFourierMatrix_unitary m hm).1
  have htr : carTransform (negFourierMatrix m) (negMomentumFermion m) = jwFermion (2 * m) := by
    rw [negMomentumFermion_def, carTransform_carTransform, hu, carTransform_one]
  simpa only [carTransform_apply, negFourierMatrix_apply] using (congrFun htr j).symm

end SectorFourierOperators

/-! ### 2. Spin-Chain Parity Projectors -/

section SpinParityProjectors

/-- Positive-parity projection operator $P_+ = \frac{1}{2}(I + P)$ on `Fin N → Fin 2`. -/
def posSpinParityProj (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + spinChainParity N)

/-- Definitional expansion of `posSpinParityProj`. -/
theorem posSpinParityProj_def (N : ℕ) :
    posSpinParityProj N = ((1 / 2 : ℝ) : ℂ) • (1 + spinChainParity N) := by rfl

/-- Negative-parity projection operator $P_- = \frac{1}{2}(I - P)$ on `Fin N → Fin 2`. -/
def negSpinParityProj (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 - spinChainParity N)

/-- Definitional expansion of `negSpinParityProj`. -/
theorem negSpinParityProj_def (N : ℕ) :
    negSpinParityProj N = ((1 / 2 : ℝ) : ℂ) • (1 - spinChainParity N) := by rfl

@[simp]
theorem posSpinParityProj_conjTranspose (N : ℕ) :
    (posSpinParityProj N)ᴴ = posSpinParityProj N := by
  rw [posSpinParityProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, (isHermitian_spinChainParity N).eq, Complex.star_def,
    Complex.conj_ofReal]

@[simp]
theorem negSpinParityProj_conjTranspose (N : ℕ) :
    (negSpinParityProj N)ᴴ = negSpinParityProj N := by
  rw [negSpinParityProj_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, (isHermitian_spinChainParity N).eq, Complex.star_def,
    Complex.conj_ofReal]

@[simp]
theorem posSpinParityProj_mul_self (N : ℕ) :
    posSpinParityProj N * posSpinParityProj N = posSpinParityProj N := by
  rw [posSpinParityProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one, spinChainParity_mul_self]
  have hsum : 1 + spinChainParity N + (spinChainParity N + 1) =
      (2 : ℂ) • (1 + spinChainParity N) := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

@[simp]
theorem negSpinParityProj_mul_self (N : ℕ) :
    negSpinParityProj N * negSpinParityProj N = negSpinParityProj N := by
  rw [negSpinParityProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, spinChainParity_mul_self]
  have hsum : 1 - spinChainParity N - (spinChainParity N - 1) =
      (2 : ℂ) • (1 - spinChainParity N) := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

@[simp]
theorem posSpinParityProj_mul_negSpinParityProj (N : ℕ) :
    posSpinParityProj N * negSpinParityProj N = 0 := by
  rw [posSpinParityProj_def, negSpinParityProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, spinChainParity_mul_self]
  have hzero : 1 - spinChainParity N + (spinChainParity N - 1) = 0 := by abel
  rw [hzero, smul_zero]

@[simp]
theorem negSpinParityProj_mul_posSpinParityProj (N : ℕ) :
    negSpinParityProj N * posSpinParityProj N = 0 := by
  rw [posSpinParityProj_def, negSpinParityProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one, spinChainParity_mul_self]
  have hzero : 1 + spinChainParity N - (spinChainParity N + 1) = 0 := by abel
  rw [hzero, smul_zero]

@[simp]
theorem posSpinParityProj_add_negSpinParityProj (N : ℕ) :
    posSpinParityProj N + negSpinParityProj N = 1 := by
  rw [posSpinParityProj_def, negSpinParityProj_def, ← smul_add]
  have hsum : (1 + spinChainParity N) + (1 - spinChainParity N) = (2 : ℂ) • 1 := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

@[simp]
theorem posSpinParityProj_mul_spinChainParity (N : ℕ) :
    posSpinParityProj N * spinChainParity N = posSpinParityProj N := by
  rw [posSpinParityProj_def, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    spinChainParity_mul_self, add_comm]

@[simp]
theorem spinChainParity_mul_posSpinParityProj (N : ℕ) :
    spinChainParity N * posSpinParityProj N = posSpinParityProj N := by
  rw [posSpinParityProj_def, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    spinChainParity_mul_self, add_comm]

@[simp]
theorem negSpinParityProj_mul_spinChainParity (N : ℕ) :
    negSpinParityProj N * spinChainParity N = -negSpinParityProj N := by
  rw [negSpinParityProj_def, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
    spinChainParity_mul_self, ← smul_neg]
  congr 1; abel

@[simp]
theorem spinChainParity_mul_negSpinParityProj (N : ℕ) :
    spinChainParity N * negSpinParityProj N = -negSpinParityProj N := by
  rw [negSpinParityProj_def, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
    spinChainParity_mul_self, ← smul_neg]
  congr 1; abel

/-- `xySpinHamiltonian N γ g` commutes with `posSpinParityProj N`. -/
theorem commute_xySpinHamiltonian_posSpinParityProj (N : ℕ) [NeZero N] (γ g : ℝ) :
    Commute (xySpinHamiltonian N γ g) (posSpinParityProj N) := by
  rw [posSpinParityProj_def]
  exact ((Commute.one_right _).add_right
    (commute_xySpinHamiltonian_spinChainParity N γ g)).smul_right _

/-- `xySpinHamiltonian N γ g` commutes with `negSpinParityProj N`. -/
theorem commute_xySpinHamiltonian_negSpinParityProj (N : ℕ) [NeZero N] (γ g : ℝ) :
    Commute (xySpinHamiltonian N γ g) (negSpinParityProj N) := by
  rw [negSpinParityProj_def]
  exact ((Commute.one_right _).sub_right
    (commute_xySpinHamiltonian_spinChainParity N γ g)).smul_right _

end SpinParityProjectors

end Papers.arxiv_2105_05055
