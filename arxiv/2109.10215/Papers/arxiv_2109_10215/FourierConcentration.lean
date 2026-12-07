module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Average-Case
   Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation",
   arXiv:2109.10215, https://arxiv.org/abs/2109.10215, DOI:
   https://doi.org/10.22331/q-2022-12-07-872. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10215.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Basis Concentration of Phase-Estimation States

This module formalizes Proposition 2 (`prop:fewQFTstates`, `main.tex:242-254`) and its Appendix
proof (`main.tex:527-628`) from Noah Linden and Ronald de Wolf, *Average-Case Verification of the
Quantum Fourier Transform Enables Worst-Case Phase Estimation* (`arXiv:2109.10215`).

## Main definitions

* `Papers.arxiv_2109_10215.fourierAmp`: Fourier-basis amplitude
  `α_k = ⟨k̂ | phaseState n θ⟩` in the expansion
  `phaseState n θ = ∑_k α_k |k̂⟩`.
* `Papers.arxiv_2109_10215.goodWindow`: the window
  `S = {k* - K + 1, …, k* + K} mod 2^n` of at most `2K` residues around `k* = ⌊2^n θ⌋`.

## Main results

* `phaseState_eq_sum_fourierBasis`, `fourierAmp_unique`: expansion and uniqueness of the
  Fourier-basis coefficients `α_k`, with `∑_k |α_k|² = 1` (`sum_norm_sq_fourierAmp`).
* `norm_sq_fourierAmp_eq_sin`: exact closed form
  `|α_{k* + m}|² = N⁻² sin²(π x) / sin²(π (x - m) / N)` for non-integer `2^n θ = k* + x`
  (`main.tex:540`).
* `circleDist_le_of_mem_goodWindow`: every `k ∈ S` satisfies `|θ - k/N| ≤ K/N (mod 1)`.
* `fewQFTstates` (`prop:fewQFTstates`, `main.tex:242-254`): for every `K ≥ 2` and `θ ∈ [0, 1)`,
  `∑_{k ∉ S} |α_k|² ≤ (1 / 4) (1 / K + 1 / (K - 1))`.
* `goodWindow_prob_symm`, `goodWindow_prob_half_ge`: Appendix symmetry `x ↦ 1 - x` and Eq. (9)
  (`eq:PLB`), proving `P(1/2) ≥ 1 - 4 / (π² (2K - 1))` unconditionally at `x = 1/2`.
-/

public section

namespace Papers.arxiv_2109_10215

open Finset Cslib.Quantum
open scoped Real

/-! ### Fourier amplitudes of `phaseState n θ` -/

/-- The `k`-th Fourier-basis amplitude `α_k = ⟨k̂ | phaseState n θ⟩` (`main.tex:245-246`). -/
noncomputable def fourierAmp (n : ℕ) (θ : ℝ) (k : ZMod (2 ^ n)) : ℂ :=
  inner ℂ (fourierBasis n k) (phaseState n θ)

/-- Any expansion `phaseState n θ = ∑ k, α k • |k̂⟩` has unique coefficients
`α = fourierAmp n θ`. -/
theorem fourierAmp_unique (n : ℕ) (θ : ℝ) (α : ZMod (2 ^ n) → ℂ)
    (hα : phaseState n θ = ∑ k, α k • fourierBasis n k) (k : ZMod (2 ^ n)) :
    α k = fourierAmp n θ k := by
  rw [fourierAmp, hα, inner_sum]
  have hterm : ∀ j : ZMod (2 ^ n),
      inner ℂ (fourierBasis n k) (α j • fourierBasis n j) = if k = j then α j else 0 := by
    intro j
    rw [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_fourierBasis n) k j]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `phaseState n θ` expands in the Fourier basis with coefficients `fourierAmp n θ`. -/
theorem phaseState_eq_sum_fourierBasis (n : ℕ) (θ : ℝ) :
    phaseState n θ = ∑ k : ZMod (2 ^ n), fourierAmp n θ k • fourierBasis n k := by
  let v : EuclideanSpace ℂ (ZMod (2 ^ n)) := unitaryEquiv (qft (2 ^ n))⁻¹ (phaseState n θ)
  have hv : phaseState n θ = ∑ k : ZMod (2 ^ n), v.ofLp k • fourierBasis n k := by
    have h1 : unitaryEquiv (qft (2 ^ n)) v = phaseState n θ := qft_invQft_apply n (phaseState n θ)
    conv_lhs => rw [← h1, ← sum_smul_ket v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ← fourierBasis_eq_qft_ket]
  have hcoeff : ∀ k, v.ofLp k = fourierAmp n θ k := fourierAmp_unique n θ v.ofLp hv
  rw [hv]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]

/-- Parseval identity: `∑_k |α_k|² = 1`. -/
theorem sum_norm_sq_fourierAmp (n : ℕ) (θ : ℝ) :
    ∑ k : ZMod (2 ^ n), ‖fourierAmp n θ k‖ ^ 2 = 1 := by
  let v : EuclideanSpace ℂ (ZMod (2 ^ n)) := unitaryEquiv (qft (2 ^ n))⁻¹ (phaseState n θ)
  have hv_norm : ‖v‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_phaseState]
  have hv_eq : ∀ k, v.ofLp k = fourierAmp n θ k := by
    intro k
    have h1 : unitaryEquiv (qft (2 ^ n)) v = phaseState n θ := qft_invQft_apply n (phaseState n θ)
    refine fourierAmp_unique n θ v.ofLp ?_ k
    conv_lhs => rw [← h1, ← sum_smul_ket v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, ← fourierBasis_eq_qft_ket]
  have hsq := EuclideanSpace.norm_sq_eq v
  rw [hv_norm, one_pow] at hsq
  simpa only [hv_eq] using hsq.symm

/-- `‖exp(2πi r) - 1‖ = 2 |sin(π r)|` for any real `r`. -/
theorem norm_exp_two_pi_I_sub_one (r : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * r) - 1‖ = 2 * |Real.sin (π * r)| := by
  have hfac :
      Complex.exp (2 * π * Complex.I * r) - 1 =
        Complex.exp (((π * r : ℝ) : ℂ) * Complex.I) *
          (2 * Complex.I * Complex.sin ((π * r : ℝ) : ℂ)) := by
    rw [Complex.sin]
    have hsin :
        2 * Complex.I *
            ((Complex.exp (-((π * r : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((π * r : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
          Complex.exp (((π * r : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-((π * r : ℝ) : ℂ) * Complex.I) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have hzero : ((π * r : ℝ) : ℂ) * Complex.I + -((π * r : ℝ) : ℂ) * Complex.I = 0 := by ring
    rw [hzero, Complex.exp_zero]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]

/-- `fourierAmp n θ k` as a finite geometric sum over `j = 0, …, 2^n - 1`. -/
theorem fourierAmp_eq_geom_sum (n : ℕ) (θ : ℝ) (k : ZMod (2 ^ n)) :
    fourierAmp n θ k =
      ((2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n),
          Complex.exp (2 * π * Complex.I * (θ - (k.val : ℝ) / (2 ^ n : ℕ))) ^ j := by
  rw [fourierAmp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hterm : ∀ j : ZMod (2 ^ n),
      (phaseState n θ).ofLp j * star ((fourierBasis n k).ofLp j) =
        ((2 ^ n : ℕ) : ℂ)⁻¹ *
          Complex.exp (2 * π * Complex.I * (θ - (k.val : ℝ) / (2 ^ n : ℕ))) ^ j.val := by
    intro j
    rw [fourierBasis_apply, phaseState_apply, Complex.star_def, map_div₀,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        (starRingEnd ℂ) (2 * ↑π * Complex.I * ↑j.val * ↑k.val / ((2 ^ n : ℕ) : ℂ)) =
          -(2 * ↑π * Complex.I * ↑j.val * ↑k.val / ((2 ^ n : ℕ) : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast]
      ring
    rw [hconj, div_mul_div_comm, ← Complex.exp_add, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, div_eq_inv_mul,
      ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hsum :
      (∑ j : ZMod (2 ^ n), (phaseState n θ).ofLp j * star (fourierBasis n k).ofLp j) =
        ∑ j : ZMod (2 ^ n),
          ((2 ^ n : ℕ) : ℂ)⁻¹ *
            Complex.exp (2 * π * Complex.I * (θ - (k.val : ℝ) / (2 ^ n : ℕ))) ^ j.val :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij' (fun j : ZMod (2 ^ n) ↦ j.val) (fun m : ℕ ↦ (m : ZMod (2 ^ n)))
    (fun j _ ↦ Finset.mem_range.mpr j.val_lt) (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ ZMod.natCast_zmod_val j)
    (fun m hm ↦ by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)])
    (fun _ _ ↦ rfl)

/-- **Appendix formula (`main.tex:540`)**: when `2^n θ = k* + x` with `x ∈ (0, 1)`, the squared
amplitude of the residue `k* + m (mod 2^n)` equals `N⁻² sin²(π x) / sin²(π (x - m) / N)`. -/
theorem norm_sq_fourierAmp_eq_sin (n : ℕ) {θ : ℝ}
    (hx : 0 < (2 ^ n : ℝ) * θ - (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ)) (m : ℤ) :
    let kStar : ℕ := ⌊(2 ^ n : ℝ) * θ⌋₊
    let x : ℝ := (2 ^ n : ℝ) * θ - (kStar : ℝ)
    ‖fourierAmp n θ (((kStar : ℤ) + m : ℤ) : ZMod (2 ^ n))‖ ^ 2 =
      ((2 ^ n : ℕ) : ℝ)⁻¹ ^ 2 *
        (Real.sin (π * x) ^ 2 / Real.sin (π * (x - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2) := by
  intro kStar x
  let N : ℕ := 2 ^ n
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hx1 : x < 1 := by
    have hlt := Nat.lt_floor_add_one ((2 ^ n : ℝ) * θ)
    change (2 ^ n : ℝ) * θ - (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) < 1
    linarith
  let k : ZMod (2 ^ n) := (((kStar : ℤ) + m : ℤ) : ZMod (2 ^ n))
  have hexp_eq :
      Complex.exp (2 * π * Complex.I * (θ - (k.val : ℝ) / (2 ^ n : ℕ))) =
        Complex.exp (2 * π * Complex.I * ((x - (m : ℝ)) / (2 ^ n : ℕ))) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ (kStar : ℤ) + m - (k.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hkval : ((k.val : ℤ) : ZMod (2 ^ n)) = k := by simp
      rw [Int.cast_sub, hkval]
      exact sub_self k
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    have hqR : (kStar : ℝ) + (m : ℝ) - (k.val : ℝ) = (N : ℝ) * (q : ℝ) := by
      have : ((kStar : ℤ) + m - (k.val : ℤ) : ℝ) = (((2 ^ n : ℕ) : ℤ) * q : ℝ) := by
        exact_mod_cast hq
      simpa [N] using this
    have hreal : θ - (k.val : ℝ) / (N : ℝ) = (x - (m : ℝ)) / (N : ℝ) + (q : ℝ) := by
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp [hNne]
      have hxdef : (N : ℝ) * θ = (kStar : ℝ) + x := by
        dsimp only [N, x, kStar]
        push_cast
        ring
      linarith
    have hrealC :
        (θ : ℂ) - ((k.val : ℝ) : ℂ) / ((2 ^ n : ℕ) : ℂ) =
          ((x : ℂ) - ((m : ℝ) : ℂ)) / ((2 ^ n : ℕ) : ℂ) + (q : ℂ) := by
      exact_mod_cast hreal
    rw [hrealC]
    ring
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * ((x - (m : ℝ)) / (2 ^ n : ℕ)))
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
      Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨q, hq⟩ := h1
    have h2piI : (2 : ℂ) * π * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq' : (((x - (m : ℝ)) / (2 ^ n : ℕ) : ℝ) : ℂ) = (q : ℂ) := by
      apply mul_left_cancel₀ h2piI
      push_cast at hq ⊢
      linear_combination hq
    have hqR : (x - (m : ℝ)) / (N : ℝ) = (q : ℝ) := by
      exact_mod_cast hq'
    have hxint : x = ((m + q * (N : ℤ) : ℤ) : ℝ) := by
      have h1 : x - (m : ℝ) = (q : ℝ) * (N : ℝ) := (div_eq_iff hNpos.ne').mp hqR
      push_cast
      linarith
    have hx' : 0 < x := hx
    have h0lt : (0 : ℤ) < m + q * (N : ℤ) := by
      rw [hxint] at hx'
      exact_mod_cast hx'
    have hlt1 : m + q * (N : ℤ) < 1 := by
      rw [hxint] at hx1
      exact_mod_cast hx1
    omega
  have hζ_pow : ζ ^ (2 ^ n) = Complex.exp (2 * π * Complex.I * x) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
    field_simp [hNne]
    simp only [Complex.ofReal_intCast, Int.cast_neg]
    ring
  rw [fourierAmp_eq_geom_sum, hexp_eq]
  change ‖((2 ^ n : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 ^ n), ζ ^ j‖ ^ 2 = _
  rw [geom_sum_eq hζ_ne, hζ_pow, norm_mul, norm_div, norm_inv, Complex.norm_natCast,
    norm_exp_two_pi_I_sub_one x]
  have hζ_norm : ‖ζ - 1‖ = 2 * |Real.sin (π * ((x - (m : ℝ)) / (2 ^ n : ℕ)))| := by
    dsimp only [ζ]
    have harg :
        2 * ↑π * Complex.I * ((↑x - ((m : ℝ) : ℂ)) / ((2 ^ n : ℕ) : ℂ)) =
          2 * ↑π * Complex.I * (((x - (m : ℝ)) / (2 ^ n : ℕ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [harg]
    exact norm_exp_two_pi_I_sub_one ((x - (m : ℝ)) / (2 ^ n : ℕ))
  rw [hζ_norm]
  have harg : π * ((x - (m : ℝ)) / (2 ^ n : ℕ)) = π * (x - (m : ℝ)) / (2 ^ n : ℕ) := by ring
  rw [harg, mul_div_mul_left _ _ two_ne_zero, mul_pow, div_pow, sq_abs, sq_abs]

/-! ### The good window `S = {k* - K + 1, …, k* + K} mod 2^n` -/

/-- The window `S = {k* - K + 1, …, k* + K} mod 2^n` of Proposition 2 (`main.tex:248`). -/
noncomputable def goodWindow (n K : ℕ) (θ : ℝ) : Finset (ZMod (2 ^ n)) :=
  (Finset.Icc (-(K : ℤ) + 1) (K : ℤ)).image fun m : ℤ ↦
    (((⌊(2 ^ n : ℝ) * θ⌋₊ : ℤ) + m : ℤ) : ZMod (2 ^ n))

/-- The window `goodWindow n K θ` has at most `2K` elements. -/
theorem card_goodWindow_le (n K : ℕ) (θ : ℝ) : #(goodWindow n K θ) ≤ 2 * K := by
  calc #(goodWindow n K θ)
      ≤ #(Finset.Icc (-(K : ℤ) + 1) (K : ℤ)) := Finset.card_image_le
    _ = ((K : ℤ) + 1 - (-(K : ℤ) + 1)).toNat := Int.card_Icc _ _
    _ = 2 * K := by omega

/-- Any interval `[-K + 1, K]` of width `2K ≤ 2^n` maps injectively into `ZMod (2^n)` under
integer translation by `a`. -/
private lemma intCast_add_injOn_Icc (n K : ℕ) (a : ℤ) (hK : 2 * K ≤ 2 ^ n) :
    Set.InjOn (fun m : ℤ ↦ ((a + m : ℤ) : ZMod (2 ^ n)))
      (Finset.Icc (-(K : ℤ) + 1) (K : ℤ)) := by
  intro m₁ hm₁ m₂ hm₂ heq
  simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
  have hzero : ((m₁ - m₂ : ℤ) : ZMod (2 ^ n)) = 0 := by
    push_cast
    have h1 : (a : ZMod (2 ^ n)) + (m₁ : ZMod (2 ^ n)) =
        (a : ZMod (2 ^ n)) + (m₂ : ZMod (2 ^ n)) := by
      simpa using heq
    linear_combination h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  obtain ⟨q, hq⟩ := hzero
  have hq0 : q = 0 := by
    by_contra hne
    have habs : ((2 ^ n : ℕ) : ℤ) ≤ |m₁ - m₂| := by
      rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
      nlinarith
    have hbound : |m₁ - m₂| ≤ 2 * (K : ℤ) - 1 := by
      rw [abs_le]
      omega
    have hKN : 2 * (K : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hK
    linarith
  rw [hq0, mul_zero] at hq
  omega

/-- When `2K ≤ 2^n`, the window `goodWindow n K θ` has exactly `2K` elements. -/
theorem card_goodWindow_of_le (n K : ℕ) (θ : ℝ) (hK : 2 * K ≤ 2 ^ n) :
    #(goodWindow n K θ) = 2 * K := by
  unfold goodWindow
  rw [Finset.card_image_of_injOn (intCast_add_injOn_Icc n K (⌊(2 ^ n : ℝ) * θ⌋₊ : ℤ) hK),
    Int.card_Icc]
  omega

/-- When `2^n ≤ 2K`, the window `goodWindow n K θ` covers all of `ZMod (2^n)`. -/
theorem goodWindow_eq_univ_of_le (n K : ℕ) (θ : ℝ) (hK : 2 ^ n ≤ 2 * K) :
    goodWindow n K θ = Finset.univ := by
  ext k
  simp only [Finset.mem_univ, iff_true, goodWindow, Finset.mem_image, Finset.mem_Icc]
  let kStar : ℕ := ⌊(2 ^ n : ℝ) * θ⌋₊
  let d : ℕ := (k - (kStar : ZMod (2 ^ n))).val
  have hd_lt : d < 2 ^ n := ZMod.val_lt _
  by_cases hd : d ≤ K
  · refine ⟨(d : ℤ), ⟨by omega, by omega⟩, ?_⟩
    push_cast
    change (kStar : ZMod (2 ^ n)) + ((k - (kStar : ZMod (2 ^ n))).val : ZMod (2 ^ n)) = k
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · refine ⟨(d : ℤ) - ((2 ^ n : ℕ) : ℤ), ⟨?_, ?_⟩, ?_⟩
    · have h1 : (K : ℤ) + 1 ≤ (d : ℤ) := by omega
      have h2 : ((2 ^ n : ℕ) : ℤ) ≤ 2 * (K : ℤ) := by exact_mod_cast hK
      linarith
    · have h1 : (d : ℤ) < ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hd_lt
      linarith
    · rw [Int.cast_add, Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_self, sub_zero, ZMod.natCast_zmod_val, add_sub_cancel]

/-- Every `k ∈ goodWindow n K θ` approximates `θ` modulo `1` within `K / 2^n`
(`main.tex:256, 398`). -/
theorem circleDist_le_of_mem_goodWindow (n K : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ)
    {k : ZMod (2 ^ n)} (hk : k ∈ goodWindow n K θ) :
    circleDist θ ((k.val : ℝ) / (2 ^ n : ℕ)) ≤ (K : ℝ) / (2 ^ n : ℕ) := by
  simp only [goodWindow, Finset.mem_image, Finset.mem_Icc] at hk
  obtain ⟨m, ⟨hm1, hm2⟩, hkeq⟩ := hk
  let kStar : ℕ := ⌊(2 ^ n : ℝ) * θ⌋₊
  let x : ℝ := (2 ^ n : ℝ) * θ - (kStar : ℝ)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hx1 : x < 1 := by
    have hlt := Nat.lt_floor_add_one ((2 ^ n : ℝ) * θ)
    dsimp only [x, kStar]
    linarith
  have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ (kStar : ℤ) + m - (k.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val,
      hkeq, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hdiff : θ - (k.val : ℝ) / (2 ^ n : ℕ) - (q : ℝ) = (x - (m : ℝ)) / (2 ^ n : ℕ) := by
    have hqR : (kStar : ℝ) + (m : ℝ) - (k.val : ℝ) = ((2 ^ n : ℕ) : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    field_simp [hNpos.ne']
    have hxdef : ((2 ^ n : ℕ) : ℝ) * θ = (kStar : ℝ) + x := by
      dsimp only [x, kStar]
      push_cast
      ring
    linarith
  calc circleDist θ ((k.val : ℝ) / (2 ^ n : ℕ))
      ≤ |θ - (k.val : ℝ) / (2 ^ n : ℕ) - (q : ℝ)| := circleDist_le_abs_sub_int _ _ q
    _ = |(x - (m : ℝ)) / (2 ^ n : ℕ)| := by rw [hdiff]
    _ = |x - (m : ℝ)| / (2 ^ n : ℕ) := by rw [abs_div, abs_of_pos hNpos]
    _ ≤ (K : ℝ) / (2 ^ n : ℕ) := by
        gcongr
        rw [abs_le]
        have hm1R : -(K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm2R : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm2
        constructor <;> linarith

/-! ### Telescoping tail estimate and proof of Proposition 2 (`prop:fewQFTstates`) -/

private theorem sum_inv_sq_sub_le (K M : ℕ) (hKM : K ≤ M) {a : ℝ} (ha : a < (K : ℝ)) :
    ∑ j ∈ Finset.Icc (K + 1) M, ((j : ℝ) - a)⁻¹ ^ 2 ≤ ((K : ℝ) - a)⁻¹ - ((M : ℝ) - a)⁻¹ := by
  induction M, hKM using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (K + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, sub_self]
  | succ m hm ih =>
    have hnotmem : m + 1 ∉ Finset.Icc (K + 1) m := by
      simp only [Finset.mem_Icc]
      omega
    have hinsert : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hinsert, Finset.sum_insert hnotmem]
    have hu : 0 < (m : ℝ) - a := by
      have hmR : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hu1 : 0 < ((m + 1 : ℕ) : ℝ) - a := by push_cast; linarith
    have hstep : (((m + 1 : ℕ) : ℝ) - a)⁻¹ ^ 2 ≤ ((m : ℝ) - a)⁻¹ - (((m + 1 : ℕ) : ℝ) - a)⁻¹ := by
      have hdiff : ((m : ℝ) - a)⁻¹ - (((m + 1 : ℕ) : ℝ) - a)⁻¹ =
          (((m : ℝ) - a) * (((m + 1 : ℕ) : ℝ) - a))⁻¹ := by
        have hu1' : (m : ℝ) + 1 - a ≠ 0 := by push_cast at hu1; exact hu1.ne'
        push_cast
        field_simp [hu.ne', hu1']
        ring
      rw [hdiff, sq, ← mul_inv]
      refine inv_anti₀ (mul_pos hu hu1) ?_
      have hle : (m : ℝ) - a ≤ ((m + 1 : ℕ) : ℝ) - a := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right hle hu1.le
    linarith

/-- **Proposition 2 (`prop:fewQFTstates`, `main.tex:242-254`)**: for `N = 2^n`, `θ ∈ [0, 1)`, any
`K ≥ 2`, and the Fourier-basis coefficients `α_k` of `phaseState n θ`, the total squared weight
outside the `2K`-element window `goodWindow n K θ` satisfies
`∑_{k ∉ S} |α_k|² ≤ (1 / 4) (1 / K + 1 / (K - 1))`. -/
theorem fewQFTstates (n K : ℕ) (hK : 2 ≤ K) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (α : ZMod (2 ^ n) → ℂ) (hα : phaseState n θ = ∑ k, α k • fourierBasis n k) :
    ∑ k ∈ (goodWindow n K θ)ᶜ, ‖α k‖ ^ 2 ≤
      (1 / 4 : ℝ) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by
  have hα_eq : ∀ k, α k = fourierAmp n θ k := fourierAmp_unique n θ α hα
  simp_rw [hα_eq]
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK1pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hrhs_nonneg : 0 ≤ (1 / 4 : ℝ) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by positivity
  -- Case 1: `2^n ≤ 2K`, so the window is all of `ZMod (2^n)` and the complement sum is `0`.
  by_cases hcov : 2 ^ n ≤ 2 * K
  · rw [goodWindow_eq_univ_of_le n K θ hcov, compl_univ, Finset.sum_empty]
    exact hrhs_nonneg
  push Not at hcov
  let kStar : ℕ := ⌊(2 ^ n : ℝ) * θ⌋₊
  let x : ℝ := (2 ^ n : ℝ) * θ - (kStar : ℝ)
  have hx0 : 0 ≤ x := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hx1 : x < 1 := by
    have hlt := Nat.lt_floor_add_one ((2 ^ n : ℝ) * θ)
    dsimp only [x, kStar]
    linarith
  -- Case 2: `x = 0`, so `phaseState n θ = |k*̂⟩` and all weight lies at `k* ∈ goodWindow`.
  rcases eq_or_lt_of_le hx0 with hxzero | hxpos
  · have hθ_eq : θ = (kStar : ℝ) / (2 ^ n : ℕ) := by
      have hNne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
      have hmul : ((2 ^ n : ℕ) : ℝ) * θ = (kStar : ℝ) := by
        dsimp only [x] at hxzero
        push_cast
        linarith
      field_simp [hNne]
      linarith
    have hkStar_lt : kStar < 2 ^ n := by
      have hlt : (2 ^ n : ℝ) * θ < (2 ^ n : ℝ) := by
        have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        nlinarith
      exact (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt)
    have hval : ((kStar : ZMod (2 ^ n))).val = kStar := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkStar_lt]
    have hps : phaseState n θ = fourierBasis n (kStar : ZMod (2 ^ n)) := by
      conv_lhs => rw [hθ_eq, ← hval]
      exact phaseState_eq_fourierBasis n (kStar : ZMod (2 ^ n))
    have hkStar_mem : (kStar : ZMod (2 ^ n)) ∈ goodWindow n K θ := by
      simp only [goodWindow, Finset.mem_image, Finset.mem_Icc]
      refine ⟨0, ⟨by omega, by omega⟩, ?_⟩
      simp [kStar]
    have hsum0 : ∑ k ∈ (goodWindow n K θ)ᶜ, ‖fourierAmp n θ k‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : k ≠ (kStar : ZMod (2 ^ n)) := by
        intro heq
        subst heq
        exact (Finset.mem_compl.mp hk) hkStar_mem
      rw [fourierAmp, hps, orthonormal_iff_ite.mp (orthonormal_fourierBasis n) k kStar,
        ite_eq_right hne, norm_zero, zero_pow two_ne_zero]
    rw [hsum0]
    exact hrhs_nonneg
  -- Case 3: `0 < x < 1` and `2K < 2^n`, so `N = 2M` with `K < M`.
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this
    omega
  let M : ℕ := 2 ^ (n - 1)
  have h2M : 2 * M = 2 ^ n := by
    dsimp only [M]
    rw [← pow_succ', Nat.sub_add_cancel hn1]
  have hKM : K ≤ M := by omega
  let φ : ℤ → ZMod (2 ^ n) := fun m ↦ (((kStar : ℤ) + m : ℤ) : ZMod (2 ^ n))
  have hφ_inj : Set.InjOn φ (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)) :=
    intCast_add_injOn_Icc n M (kStar : ℤ) h2M.le
  have himg_univ : (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)).image φ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hφ_inj, Int.card_Icc, ZMod.card]
    omega
  let Ileft : Finset ℤ := Finset.Icc (-(M : ℤ) + 1) (-(K : ℤ))
  let Iright : Finset ℤ := Finset.Icc ((K : ℤ) + 1) (M : ℤ)
  have hdisj : Disjoint Ileft Iright := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Ileft, Iright, Finset.mem_Icc] at hm1 hm2
    omega
  have hcompl_eq : (goodWindow n K θ)ᶜ = (Ileft ∪ Iright).image φ := by
    ext k
    have hk_univ : k ∈ (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)).image φ := by
      rw [himg_univ]
      exact Finset.mem_univ k
    simp only [Finset.mem_compl, goodWindow, Finset.mem_image, Finset.mem_union, Ileft, Iright,
      Finset.mem_Icc] at hk_univ ⊢
    obtain ⟨m, ⟨hm1, hm2⟩, rfl⟩ := hk_univ
    constructor
    · intro hnot
      refine ⟨m, ?_, rfl⟩
      by_cases hle : m ≤ -(K : ℤ)
      · exact Or.inl ⟨hm1, hle⟩
      · by_cases hge : (K : ℤ) + 1 ≤ m
        · exact Or.inr ⟨hge, hm2⟩
        · exact absurd ⟨m, ⟨by omega, by omega⟩, rfl⟩ hnot
    · rintro ⟨m', hm', heq⟩ ⟨m'', hm'', heq'⟩
      have hm'_mem : m' ∈ (Finset.Icc (-(M : ℤ) + 1) (M : ℤ) : Set ℤ) := by
        simp only [Finset.mem_coe, Finset.mem_Icc]
        rcases hm' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hm''_mem : m'' ∈ (Finset.Icc (-(M : ℤ) + 1) (M : ℤ) : Set ℤ) := by
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      have heq_m : m' = m'' := hφ_inj hm'_mem hm''_mem (heq.trans heq'.symm)
      subst heq_m
      rcases hm' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hsub : (Ileft ∪ Iright : Finset ℤ) ⊆ Finset.Icc (-(M : ℤ) + 1) (M : ℤ) := by
    intro m hm
    simp only [Finset.mem_union, Ileft, Iright, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rw [hcompl_eq, Finset.sum_image (fun a ha b hb ↦ hφ_inj (hsub ha) (hsub hb)),
    Finset.sum_union hdisj]
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hterm_bound : ∀ m ∈ Ileft ∪ Iright,
      ‖fourierAmp n θ (φ m)‖ ^ 2 ≤ Real.sin (π * x) ^ 2 / 4 * ((x - (m : ℝ)) ^ 2)⁻¹ := by
    intro m hm
    rw [norm_sq_fourierAmp_eq_sin n hxpos m]
    have habs_pos : 0 < |x - (m : ℝ)| := by
      simp only [Finset.mem_union, Ileft, Iright, Finset.mem_Icc] at hm
      rcases hm with ⟨_, hm2⟩ | ⟨hm1, _⟩
      · have : (m : ℝ) ≤ -(K : ℝ) := by exact_mod_cast hm2
        exact abs_pos.mpr (by linarith)
      · have : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
        exact abs_pos.mpr (by linarith)
    have habs_le : |x - (m : ℝ)| ≤ (M : ℝ) := by
      simp only [Finset.mem_union, Ileft, Iright, Finset.mem_Icc] at hm
      rw [abs_le]
      rcases hm with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
      · have h1 : -(M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2 : (m : ℝ) ≤ -(K : ℝ) := by exact_mod_cast hm2
        constructor <;> linarith
      · have h1 : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm2
        constructor <;> linarith
    have hu0 : 0 ≤ π * |x - (m : ℝ)| / (2 ^ n : ℕ) := by positivity
    have hu_le : π * |x - (m : ℝ)| / (2 ^ n : ℕ) ≤ π / 2 := by
      have h2MR : (2 : ℝ) * (M : ℝ) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2M
      rw [div_le_div_iff₀ hNpos (by positivity)]
      nlinarith [Real.pi_pos]
    have hjordan :
        2 * |x - (m : ℝ)| / (2 ^ n : ℕ) ≤ Real.sin (π * |x - (m : ℝ)| / (2 ^ n : ℕ)) := by
      have h := Real.mul_le_sin hu0 hu_le
      have heq : 2 / π * (π * |x - (m : ℝ)| / (2 ^ n : ℕ)) = 2 * |x - (m : ℝ)| / (2 ^ n : ℕ) := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hsin_sq :
        4 * (x - (m : ℝ)) ^ 2 / ((2 ^ n : ℕ) : ℝ) ^ 2 ≤
          Real.sin (π * (x - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2 := by
      have hsin_abs :
          Real.sin (π * |x - (m : ℝ)| / (2 ^ n : ℕ)) ^ 2 =
            Real.sin (π * (x - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2 := by
        rcases le_or_gt 0 (x - (m : ℝ)) with hge | hlt
        · rw [abs_of_nonneg hge]
        · rw [abs_of_neg hlt, mul_neg, neg_div, Real.sin_neg, neg_sq]
      rw [← hsin_abs]
      have hsq :
          (2 * |x - (m : ℝ)| / (2 ^ n : ℕ)) ^ 2 ≤
            Real.sin (π * |x - (m : ℝ)| / (2 ^ n : ℕ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hjordan 2
      have hlhs :
          (2 * |x - (m : ℝ)| / (2 ^ n : ℕ)) ^ 2 =
            4 * (x - (m : ℝ)) ^ 2 / ((2 ^ n : ℕ) : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, sq_abs]
        ring
      linarith
    have hden_pos : 0 < 4 * (x - (m : ℝ)) ^ 2 / ((2 ^ n : ℕ) : ℝ) ^ 2 := by
      have : 0 < (x - (m : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_pos habs_pos 2
      positivity
    have hinv :
        (Real.sin (π * (x - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2)⁻¹ ≤
          ((2 ^ n : ℕ) : ℝ) ^ 2 / (4 * (x - (m : ℝ)) ^ 2) := by
      have h1 := inv_anti₀ hden_pos hsin_sq
      rwa [inv_div] at h1
    have hstep :
        ((2 ^ n : ℕ) : ℝ)⁻¹ ^ 2 *
            (Real.sin (π * x) ^ 2 / Real.sin (π * (x - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2) ≤
          ((2 ^ n : ℕ) : ℝ)⁻¹ ^ 2 *
            (Real.sin (π * x) ^ 2 * (((2 ^ n : ℕ) : ℝ) ^ 2 / (4 * (x - (m : ℝ)) ^ 2))) := by
      rw [div_eq_mul_inv]
      gcongr
    have hsimp :
        ((2 ^ n : ℕ) : ℝ)⁻¹ ^ 2 *
            (Real.sin (π * x) ^ 2 * (((2 ^ n : ℕ) : ℝ) ^ 2 / (4 * (x - (m : ℝ)) ^ 2))) =
          Real.sin (π * x) ^ 2 / 4 * ((x - (m : ℝ)) ^ 2)⁻¹ := by
      have hNne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := hNpos.ne'
      field_simp [hNne]
    linarith
  have hsum_left :
      ∑ m ∈ Ileft, ‖fourierAmp n θ (φ m)‖ ^ 2 ≤
        Real.sin (π * x) ^ 2 / 4 * ∑ j ∈ Finset.Icc (K + 1) M, ((j : ℝ) - (1 - x))⁻¹ ^ 2 := by
    calc ∑ m ∈ Ileft, ‖fourierAmp n θ (φ m)‖ ^ 2
        ≤ ∑ m ∈ Ileft, Real.sin (π * x) ^ 2 / 4 * ((x - (m : ℝ)) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun m hm ↦ hterm_bound m (Finset.mem_union_left _ hm)
      _ = Real.sin (π * x) ^ 2 / 4 * ∑ m ∈ Ileft, ((x - (m : ℝ)) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ = Real.sin (π * x) ^ 2 / 4 * ∑ j ∈ Finset.Icc (K + 1) M, ((j : ℝ) - (1 - x))⁻¹ ^ 2 := by
          congr 1
          refine Finset.sum_nbij' (fun m : ℤ ↦ (1 - m).toNat) (fun j : ℕ ↦ 1 - (j : ℤ))
            (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_)
          · simp only [Ileft, Finset.mem_Icc] at hm ⊢
            omega
          · simp only [Ileft, Finset.mem_Icc] at hj ⊢
            omega
          · simp only [Ileft, Finset.mem_Icc] at hm
            omega
          · simp only [Finset.mem_Icc] at hj
            omega
          · simp only [Ileft, Finset.mem_Icc] at hm
            have hcast : (((1 - m).toNat : ℕ) : ℝ) = 1 - (m : ℝ) := by
              have hnn : (0 : ℤ) ≤ 1 - m := by omega
              have h1 : (((1 - m).toNat : ℕ) : ℤ) = 1 - m := Int.toNat_of_nonneg hnn
              exact_mod_cast h1
            rw [hcast, inv_pow]
            congr 2
            ring
  have hsum_right :
      ∑ m ∈ Iright, ‖fourierAmp n θ (φ m)‖ ^ 2 ≤
        Real.sin (π * x) ^ 2 / 4 * ∑ j ∈ Finset.Icc (K + 1) M, ((j : ℝ) - x)⁻¹ ^ 2 := by
    calc ∑ m ∈ Iright, ‖fourierAmp n θ (φ m)‖ ^ 2
        ≤ ∑ m ∈ Iright, Real.sin (π * x) ^ 2 / 4 * ((x - (m : ℝ)) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun m hm ↦ hterm_bound m (Finset.mem_union_right _ hm)
      _ = Real.sin (π * x) ^ 2 / 4 * ∑ m ∈ Iright, ((x - (m : ℝ)) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ = Real.sin (π * x) ^ 2 / 4 * ∑ j ∈ Finset.Icc (K + 1) M, ((j : ℝ) - x)⁻¹ ^ 2 := by
          congr 1
          refine Finset.sum_nbij' (fun m : ℤ ↦ m.toNat) (fun j : ℕ ↦ (j : ℤ))
            (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_)
          · simp only [Iright, Finset.mem_Icc] at hm ⊢
            omega
          · simp only [Iright, Finset.mem_Icc] at hj ⊢
            omega
          · simp only [Iright, Finset.mem_Icc] at hm
            omega
          · simp only [Finset.mem_Icc] at hj
            omega
          · simp only [Iright, Finset.mem_Icc] at hm
            have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
              have hnn : (0 : ℤ) ≤ m := by omega
              have h1 : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hnn
              exact_mod_cast h1
            rw [hcast, inv_pow]
            congr 1
            ring
  have htel1 : ∑ j ∈ Finset.Icc (K + 1) M, ((j : ℝ) - (1 - x))⁻¹ ^ 2 ≤ ((K : ℝ) - (1 - x))⁻¹ := by
    have h1 := sum_inv_sq_sub_le K M hKM (a := 1 - x) (by linarith)
    have hM : 0 ≤ ((M : ℝ) - (1 - x))⁻¹ := by
      have hmR : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM
      have : 0 < (M : ℝ) - (1 - x) := by linarith
      positivity
    linarith
  have htel2 : ∑ j ∈ Finset.Icc (K + 1) M, ((j : ℝ) - x)⁻¹ ^ 2 ≤ ((K : ℝ) - x)⁻¹ := by
    have h1 := sum_inv_sq_sub_le K M hKM (a := x) (by linarith)
    have hM : 0 ≤ ((M : ℝ) - x)⁻¹ := by
      have hmR : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM
      have : 0 < (M : ℝ) - x := by linarith
      positivity
    linarith
  have hsin_le1 : Real.sin (π * x) ^ 2 ≤ 1 := by
    have h := Real.abs_sin_le_one (π * x)
    nlinarith [abs_le.mp h]
  have hcomb :
      ((K : ℝ) - (1 - x))⁻¹ + ((K : ℝ) - x)⁻¹ ≤ 1 / (K : ℝ) + 1 / ((K : ℝ) - 1) := by
    have hd1 : 0 < (K : ℝ) - (1 - x) := by linarith
    have hd2 : 0 < (K : ℝ) - x := by linarith
    have hprod : (K : ℝ) * ((K : ℝ) - 1) ≤ ((K : ℝ) - (1 - x)) * ((K : ℝ) - x) := by
      nlinarith
    have hsum1 :
        ((K : ℝ) - (1 - x))⁻¹ + ((K : ℝ) - x)⁻¹ =
          (2 * (K : ℝ) - 1) / (((K : ℝ) - (1 - x)) * ((K : ℝ) - x)) := by
      field_simp [hd1.ne', hd2.ne']
      ring
    have hsum2 :
        1 / (K : ℝ) + 1 / ((K : ℝ) - 1) = (2 * (K : ℝ) - 1) / ((K : ℝ) * ((K : ℝ) - 1)) := by
      field_simp [hKpos.ne', hK1pos.ne']
      ring
    rw [hsum1, hsum2]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos hKpos hK1pos) hprod
  have hcoeff_nonneg : 0 ≤ Real.sin (π * x) ^ 2 / 4 := by positivity
  calc ∑ m ∈ Ileft, ‖fourierAmp n θ (φ m)‖ ^ 2 + ∑ m ∈ Iright, ‖fourierAmp n θ (φ m)‖ ^ 2
      ≤ Real.sin (π * x) ^ 2 / 4 * ((K : ℝ) - (1 - x))⁻¹ +
          Real.sin (π * x) ^ 2 / 4 * ((K : ℝ) - x)⁻¹ := by
        linarith [mul_le_mul_of_nonneg_left htel1 hcoeff_nonneg,
          mul_le_mul_of_nonneg_left htel2 hcoeff_nonneg]
    _ = Real.sin (π * x) ^ 2 / 4 * (((K : ℝ) - (1 - x))⁻¹ + ((K : ℝ) - x)⁻¹) := by ring
    _ ≤ (1 / 4 : ℝ) * (((K : ℝ) - (1 - x))⁻¹ + ((K : ℝ) - x)⁻¹) := by
        have hpos_sum : 0 ≤ ((K : ℝ) - (1 - x))⁻¹ + ((K : ℝ) - x)⁻¹ := by
          have : 0 < (K : ℝ) - (1 - x) := by linarith
          have : 0 < (K : ℝ) - x := by linarith
          positivity
        nlinarith
    _ ≤ (1 / 4 : ℝ) * (1 / (K : ℝ) + 1 / ((K : ℝ) - 1)) := by linarith

/-! ### Appendix symmetry and Eq. (9) (`eq:PLB`) at `x = 1/2` -/

/-- Appendix symmetry (`main.tex:601`): the exact window probability `P(x)` is symmetric under
`x ↦ 1 - x` (interchanging `m` and `1 - m`). -/
theorem goodWindow_prob_symm (n K : ℕ) {x : ℝ} :
    (∑ m ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ),
        Real.sin (π * (1 - x)) ^ 2 / Real.sin (π * ((1 - x) - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2) =
      ∑ m ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ),
        Real.sin (π * x) ^ 2 / Real.sin (π * (x - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2 := by
  refine Finset.sum_nbij' (fun m : ℤ ↦ 1 - m) (fun m : ℤ ↦ 1 - m)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
    (fun m _ ↦ by omega) (fun m _ ↦ by omega) (fun m _ ↦ ?_)
  have hnum : Real.sin (π * (1 - x)) ^ 2 = Real.sin (π * x) ^ 2 := by
    rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub]
  have hden :
      Real.sin (π * ((1 - x) - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2 =
        Real.sin (π * (x - ((1 - m : ℤ) : ℝ)) / (2 ^ n : ℕ)) ^ 2 := by
    have harg : π * ((1 - x) - (m : ℝ)) / (2 ^ n : ℕ) =
        -(π * (x - ((1 - m : ℤ) : ℝ)) / (2 ^ n : ℕ)) := by
      push_cast
      ring
    rw [harg, Real.sin_neg, neg_sq]
  rw [hnum, hden]

private theorem hasSum_odd_inv_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hzeta : HasSum f (π ^ 2 / 6) := hasSum_zeta_two
  have heven : HasSum (fun k : ℕ ↦ f (2 * k)) (π ^ 2 / 24) := by
    have h1 := hzeta.mul_left (1 / 4 : ℝ)
    have hfn : (fun k : ℕ ↦ (1 / 4 : ℝ) * f k) = fun k : ℕ ↦ f (2 * k) := by
      funext k
      dsimp only [f]
      push_cast
      ring
    have hval : (1 / 4 : ℝ) * (π ^ 2 / 6) = π ^ 2 / 24 := by ring
    rwa [hfn, hval] at h1
  have hodd_summ : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hzeta.summable.comp_injective (fun a b hab ↦ by omega)
  have hsplit := HasSum.even_add_odd heven hodd_summ.hasSum
  have htot : π ^ 2 / 24 + ∑' k : ℕ, f (2 * k + 1) = π ^ 2 / 6 := hsplit.unique hzeta
  have hval : ∑' k : ℕ, f (2 * k + 1) = π ^ 2 / 8 := by linarith
  have hfn : (fun k : ℕ ↦ f (2 * k + 1)) = fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := by
    funext k
    dsimp only [f]
    push_cast
    rfl
  have hres := hodd_summ.hasSum
  rwa [hval, hfn] at hres

private theorem sum_odd_inv_sq_tail_le (K L : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.range L, (1 : ℝ) / (2 * ((j + K : ℕ) : ℝ) + 1) ^ 2 ≤
      1 / (2 * (2 * (K : ℝ) - 1)) - 1 / (2 * (2 * ((L + K : ℕ) : ℝ) - 1)) := by
  induction L with
  | zero =>
    simp
  | succ l ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < 2 * ((l + K : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((l + K : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l + K by omega)
      linarith
    have hpos2 : (0 : ℝ) < 2 * ((l + K : ℕ) : ℝ) + 1 := by linarith
    have hstep :
        (1 : ℝ) / (2 * ((l + K : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / (2 * (2 * ((l + K : ℕ) : ℝ) - 1)) -
            1 / (2 * (2 * ((l + 1 + K : ℕ) : ℝ) - 1)) := by
      have heq : 2 * ((l + 1 + K : ℕ) : ℝ) - 1 = 2 * ((l + K : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [heq]
      have hdiff :
          1 / (2 * (2 * ((l + K : ℕ) : ℝ) - 1)) - 1 / (2 * (2 * ((l + K : ℕ) : ℝ) + 1)) =
            1 / ((2 * ((l + K : ℕ) : ℝ) - 1) * (2 * ((l + K : ℕ) : ℝ) + 1)) := by
        field_simp [hpos1.ne', hpos2.ne']
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hpos1 hpos2) ?_
      nlinarith
    linarith

/-- **Appendix Eq. (9) (`eq:PLB`, `main.tex:603-628`)**: at `x = 1/2` (`θ = (k* + 1/2) / 2^n`),
for every `K ≥ 1` with `2K ≤ 2^n`, the probability `P` of the `2K`-element window satisfies
`P ≥ 1 - 4 / (π² (2K - 1))`. -/
theorem goodWindow_prob_half_ge (n K kStar : ℕ) (hK : 1 ≤ K) (hKN : 2 * K ≤ 2 ^ n)
    (hkStar : kStar < 2 ^ n) :
    let θ : ℝ := ((kStar : ℝ) + 1 / 2) / (2 ^ n : ℕ)
    1 - 4 / (π ^ 2 * (2 * (K : ℝ) - 1)) ≤
      ∑ k ∈ goodWindow n K θ, ‖fourierAmp n θ k‖ ^ 2 := by
  intro θ
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    rw [div_lt_one hNpos]
    have hkR : (kStar : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hkStar
    linarith
  have hNθ : (2 ^ n : ℝ) * θ = (kStar : ℝ) + 1 / 2 := by
    dsimp only [θ]
    have h1 : (2 ^ n : ℝ) = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
    rw [h1, mul_div_cancel₀ _ hNpos.ne']
  have hfl : ⌊(2 ^ n : ℝ) * θ⌋₊ = kStar := by
    rw [hNθ, Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  have hx : (2 ^ n : ℝ) * θ - (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) = 1 / 2 := by
    rw [hfl, hNθ]
    ring
  have hxpos : 0 < (2 ^ n : ℝ) * θ - (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) := by linarith
  let φ : ℤ → ZMod (2 ^ n) := fun m ↦ (((kStar : ℤ) + m : ℤ) : ZMod (2 ^ n))
  have hgw : goodWindow n K θ = (Finset.Icc (-(K : ℤ) + 1) (K : ℤ)).image φ := by
    unfold goodWindow
    simp only [hfl, φ]
  have hinj : Set.InjOn φ (Finset.Icc (-(K : ℤ) + 1) (K : ℤ)) :=
    intCast_add_injOn_Icc n K (kStar : ℤ) hKN
  rw [hgw, Finset.sum_image hinj]
  have hterm_ge : ∀ m ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ),
      4 / π ^ 2 * ((1 - 2 * (m : ℝ)) ^ 2)⁻¹ ≤ ‖fourierAmp n θ (φ m)‖ ^ 2 := by
    intro m hm
    have hsin_eq := norm_sq_fourierAmp_eq_sin n hxpos m
    have hx' : (2 ^ n : ℝ) * θ - (kStar : ℝ) = 1 / 2 := by rw [← hfl]; exact hx
    simp only [hfl, hx'] at hsin_eq
    change _ ≤ ‖fourierAmp n θ (((kStar : ℤ) + m : ℤ) : ZMod (2 ^ n))‖ ^ 2
    rw [hsin_eq]
    have hsin_half : Real.sin (π * (1 / 2)) ^ 2 = 1 := by
      rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two, one_pow]
    rw [hsin_half]
    have hne0 : (1 - 2 * (m : ℝ)) ≠ 0 := by
      intro h0
      have h2m : (2 * m : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
      omega
    have harg_ne0 : Real.sin (π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2 > 0 := by
      have hlt : |π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)| < π / 2 := by
        simp only [Finset.mem_Icc] at hm
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos,
          div_lt_div_iff₀ hNpos (by positivity)]
        have habs : |1 / 2 - (m : ℝ)| ≤ (K : ℝ) - 1 / 2 := by
          rw [abs_le]
          have hm1 : -(K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
          have hm2 : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hm.2
          constructor <;> linarith
        have hKNR : 2 * (K : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hKN
        nlinarith [Real.pi_pos]
      have hne : Real.sin (π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)) ≠ 0 := by
        intro hzero
        rw [Real.sin_eq_zero_iff] at hzero
        obtain ⟨z, hz⟩ := hzero
        have hzabs : |π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)| = |(z : ℝ)| * π := by
          rw [← hz, abs_mul, abs_of_pos Real.pi_pos]
        have hz0 : z = 0 := by
          by_contra hzne
          have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hzne
          nlinarith [Real.pi_pos]
        rw [hz0, Int.cast_zero, zero_mul] at hz
        have h1 : 1 / 2 - (m : ℝ) = 0 := by
          have : π * (1 / 2 - (m : ℝ)) = 0 := by
            have := (div_eq_zero_iff.mp hz.symm).resolve_right hNpos.ne'
            exact this
          exact (mul_eq_zero.mp this).resolve_left Real.pi_ne_zero
        exact hne0 (by linarith)
      exact pow_pos (abs_pos.mpr hne) 2 |> fun h ↦ by rwa [sq_abs] at h
    have hsin_le :
        Real.sin (π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2 ≤
          (π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs] using hsq
    have hinv :
        ((π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2)⁻¹ ≤
          (Real.sin (π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2)⁻¹ :=
      inv_anti₀ harg_ne0 hsin_le
    have hlhs :
        4 / π ^ 2 * ((1 - 2 * (m : ℝ)) ^ 2)⁻¹ =
          ((2 ^ n : ℕ) : ℝ)⁻¹ ^ 2 * ((π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2)⁻¹ := by
      have hNne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := hNpos.ne'
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp [hNne, hpi, hne0]
      ring
    rw [hlhs, one_div (Real.sin (π * (1 / 2 - (m : ℝ)) / (2 ^ n : ℕ)) ^ 2)]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hpair :
      (∑ m ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ), 4 / π ^ 2 * ((1 - 2 * (m : ℝ)) ^ 2)⁻¹) =
        8 / π ^ 2 * ∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by
    have hsplit : Finset.Icc (-(K : ℤ) + 1) (K : ℤ) =
        Finset.Icc (-(K : ℤ) + 1) 0 ∪ Finset.Icc 1 (K : ℤ) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc (-(K : ℤ) + 1) 0) (Finset.Icc 1 (K : ℤ)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1 :
        (∑ m ∈ Finset.Icc (-(K : ℤ) + 1) 0, 4 / π ^ 2 * ((1 - 2 * (m : ℝ)) ^ 2)⁻¹) =
          4 / π ^ 2 * ∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij' (fun m : ℤ ↦ (-m).toNat) (fun j : ℕ ↦ -(j : ℤ))
        (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega)
        (fun j _ ↦ by omega)
        (fun m hm ↦ ?_)
      simp only [Finset.mem_Icc] at hm
      have hcast : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
        have hnn : (0 : ℤ) ≤ -m := by omega
        have : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hcast, one_div]
      congr 1
      ring
    have h2 :
        (∑ m ∈ Finset.Icc 1 (K : ℤ), 4 / π ^ 2 * ((1 - 2 * (m : ℝ)) ^ 2)⁻¹) =
          4 / π ^ 2 * ∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij' (fun m : ℤ ↦ (m - 1).toNat) (fun j : ℕ ↦ (j : ℤ) + 1)
        (fun m hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega)
        (fun j _ ↦ by omega)
        (fun m hm ↦ ?_)
      simp only [Finset.mem_Icc] at hm
      have hcast : (((m - 1).toNat : ℕ) : ℝ) = (m : ℝ) - 1 := by
        have hnn : (0 : ℤ) ≤ m - 1 := by omega
        have : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hcast, one_div]
      congr 1
      ring
    rw [h1, h2]
    ring
  have htail :
      ∑' j : ℕ, (1 : ℝ) / (2 * ((j + K : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / (2 * (2 * (K : ℝ) - 1)) := by
    have hsumm : Summable (fun j : ℕ ↦ (1 : ℝ) / (2 * ((j + K : ℕ) : ℝ) + 1) ^ 2) :=
      hasSum_odd_inv_sq.summable.comp_injective (fun a b hab ↦ by omega)
    refine hsumm.tsum_le_of_sum_range_le fun L ↦ ?_
    have h1 := sum_odd_inv_sq_tail_le K L hK
    have hpos : (0 : ℝ) ≤ 1 / (2 * (2 * ((L + K : ℕ) : ℝ) - 1)) := by
      have hge1 : (1 : ℝ) ≤ ((L + K : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L + K by omega)
      have hden : (0 : ℝ) < 2 * ((L + K : ℕ) : ℝ) - 1 := by linarith
      positivity
    linarith
  have hpart :
      π ^ 2 / 8 - 1 / (2 * (2 * (K : ℝ) - 1)) ≤
        ∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by
    have hadd := hasSum_odd_inv_sq.summable.sum_add_tsum_nat_add K
    rw [hasSum_odd_inv_sq.tsum_eq] at hadd
    linarith
  have hfinal :
      1 - 4 / (π ^ 2 * (2 * (K : ℝ) - 1)) ≤
        8 / π ^ 2 * ∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have h2K : 2 * (K : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have heq :
        8 / π ^ 2 * (π ^ 2 / 8 - 1 / (2 * (2 * (K : ℝ) - 1))) =
          1 - 4 / (π ^ 2 * (2 * (K : ℝ) - 1)) := by
      field_simp [hpi, h2K]
      ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hpart (by positivity)
  calc 1 - 4 / (π ^ 2 * (2 * (K : ℝ) - 1))
      ≤ 8 / π ^ 2 * ∑ j ∈ Finset.range K, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 2 := hfinal
    _ = ∑ m ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ), 4 / π ^ 2 * ((1 - 2 * (m : ℝ)) ^ 2)⁻¹ :=
        hpair.symm
    _ ≤ ∑ m ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ), ‖fourierAmp n θ (φ m)‖ ^ 2 :=
        Finset.sum_le_sum hterm_ge

end Papers.arxiv_2109_10215
