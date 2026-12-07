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


public import Papers.arxiv_2109_10215.PhaseEstimation
import Papers.arxiv_2109_10215.PeriodFindingBound
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Period-Finding from an Average-Case-Correct Inverse QFT

This module formalizes Section 4.1 of Noah Linden and Ronald de Wolf, *Average-Case Verification of
the Quantum Fourier Transform Enables Worst-Case Phase Estimation* (`arXiv:2109.10215`).

## Main definitions

* `Papers.arxiv_2109_10215.shiftUnitary`: the `+1 mod 2^n` unitary `U |x⟩ = |x + 1 mod N⟩`
  (`main.tex:428`).
* `Papers.arxiv_2109_10215.invQftBasis`: the eigenbasis `F_N⁻¹ |j⟩` of `shiftUnitary`.
* `Papers.arxiv_2109_10215.periodicCount`, `periodicState`: the periodic state
  `|π_s⟩ = p^{-1/2} ∑_{z=0}^{p-1} |s + z r⟩` (`main.tex:420`).
* `Papers.arxiv_2109_10215.periodGoodSet`: good period-finding outcomes `j` within `< 1 / 2^n`
  of some `c / r` (`main.tex:453-454`).

## Main results

* `shiftUnitary_invQftBasis`: `U (F_N⁻¹ |j⟩) = ω_N^j (F_N⁻¹ |j⟩)` (`main.tex:430`).
* `qft_periodicState_apply`: exact Fourier expansion of `|π_s⟩` (`main.tex:435-438`).
* `norm_sq_qft_periodicState_of_dvd`, `norm_sq_qft_periodicState_ge`: squared amplitudes in the
  exact (`r ∣ 2^n`) and general cases (`main.tex:441-450`).
* `mem_periodGoodSet_iff_mod`, `periodFinding_good_prob_ge`: unconditional `8 / π²` total
  probability on `periodGoodSet n r` for all `0 < r < 2^n` and `s < r` (`main.tex:452-454`).
* `periodFinding_imperfectQFT_reduction`, `periodFinding_dvd_imperfectQFT`,
  `periodFinding_imperfectQFT`: period-finding success-probability preservation by factor `1 - η`
  under an average-case-correct inverse QFT (`main.tex:457-459`).
-/

public section

namespace Papers.arxiv_2109_10215

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder ComplexOrder Real

/-! ### Section 4.1: Period-finding -/

section PeriodFinding

/-- The `+1 mod 2^n` shift unitary `U |x⟩ = |x + 1 mod 2^n⟩` (`main.tex:428`). -/
noncomputable def shiftUnitary (n : ℕ) : unitaryGroup (ZMod (2 ^ n)) ℂ :=
  let σ : Equiv.Perm (ZMod (2 ^ n)) := Equiv.addRight (1 : ZMod (2 ^ n))
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]⟩

/-- Action of `shiftUnitary n` on computational basis states: `U |x⟩ = |x + 1⟩`. -/
theorem unitaryEquiv_shiftUnitary_ket (n : ℕ) (x : ZMod (2 ^ n)) :
    unitaryEquiv (shiftUnitary n) (ket x) = ket (x + 1) := by
  ext y
  rw [unitaryEquiv_apply, shiftUnitary, permMatrix_mulVec]
  simp only [Function.comp_apply, ket_apply, Equiv.Perm.inv_eq_iff_eq, Equiv.coe_addRight]

/-- Action of `shiftUnitary n` on an arbitrary state vector: `(U ψ)_y = ψ_{y - 1}`. -/
theorem unitaryEquiv_shiftUnitary_apply (n : ℕ) (ψ : EuclideanSpace ℂ (ZMod (2 ^ n)))
    (y : ZMod (2 ^ n)) :
    (unitaryEquiv (shiftUnitary n) ψ).ofLp y = ψ.ofLp (y - 1) := by
  rw [unitaryEquiv_apply, shiftUnitary, permMatrix_mulVec]
  simp [Function.comp_apply, sub_eq_add_neg]

/-- The inverse-Fourier basis states `F_N⁻¹ |j⟩`, forming the eigenbasis of `shiftUnitary n`. -/
noncomputable def invQftBasis (n : ℕ) (j : ZMod (2 ^ n)) : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
  unitaryEquiv (qft (2 ^ n))⁻¹ (ket j)

/-- Explicit amplitudes of `F_N⁻¹ |j⟩`: `(F_N⁻¹ |j⟩)_x = exp(-2πi x j / 2^n) / √(2^n)`. -/
theorem invQftBasis_apply (n : ℕ) (j x : ZMod (2 ^ n)) :
    (invQftBasis n j).ofLp x =
      Complex.exp (-(2 * π * Complex.I * x.val * j.val / (2 ^ n : ℕ))) / Real.sqrt (2 ^ n : ℕ) := by
  rw [invQftBasis, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single j]
  · simp only [ket_apply, ↓reduceIte, mul_one]
    have hinv : (((qft (2 ^ n))⁻¹ : unitaryGroup (ZMod (2 ^ n)) ℂ) : Matrix _ _ ℂ) x j =
        star ((qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) j x) := rfl
    rw [hinv, qft_apply_eq_exp, Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  · intro y _ hyj
    simp [ket_apply, hyj]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The states `{F_N⁻¹ |j⟩}` form an orthonormal basis. -/
theorem orthonormal_invQftBasis (n : ℕ) : Orthonormal ℂ (invQftBasis n) := by
  have hket : Orthonormal ℂ (fun j : ZMod (2 ^ n) ↦ ket j) := by
    rw [orthonormal_iff_ite]
    intro a b
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, eq_comm]
  rw [orthonormal_iff_ite]
  intro a b
  rw [invQftBasis, invQftBasis, LinearIsometryEquiv.inner_map_map]
  exact orthonormal_iff_ite.mp hket a b

/-- **Eigenstates of the shift operator (`main.tex:430`)**:
`shiftUnitary n (F_N⁻¹ |j⟩) = exp(2πi j / 2^n) • (F_N⁻¹ |j⟩)`. -/
theorem shiftUnitary_invQftBasis (n : ℕ) (j : ZMod (2 ^ n)) :
    unitaryEquiv (shiftUnitary n) (invQftBasis n j) =
      Complex.exp (2 * π * Complex.I * ((j.val : ℝ) / (2 ^ n : ℕ))) • invQftBasis n j := by
  ext x
  rw [unitaryEquiv_shiftUnitary_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    invQftBasis_apply, invQftBasis_apply, mul_div_assoc', ← Complex.exp_add]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ ((x - 1).val : ℤ) - ((x.val : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨-(q * (j.val : ℤ)), ?_⟩
  have hqC : (((x - 1).val : ℂ)) = (x.val : ℂ) - 1 + ((2 ^ n : ℕ) : ℂ) * (q : ℂ) := by
    have : (((x - 1).val : ℤ) : ℂ) = ((x.val : ℤ) - 1 + ((2 ^ n : ℕ) : ℤ) * q : ℂ) := by
      exact_mod_cast (show ((x - 1).val : ℤ) = (x.val : ℤ) - 1 + ((2 ^ n : ℕ) : ℤ) * q by omega)
    simpa using this
  have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
  rw [hqC]
  push_cast
  field_simp [hNne]
  ring

/-- Number `p = |{z : 0 ≤ s + z r < 2^n}|` of computational basis states in `|π_s⟩`
(`main.tex:422`). -/
def periodicCount (n r s : ℕ) : ℕ :=
  (2 ^ n - 1 - s) / r + 1

/-- `periodicCount n r s ≥ 1`. -/
theorem periodicCount_pos (n r s : ℕ) : 0 < periodicCount n r s :=
  Nat.succ_pos _

/-- For `0 < r` and `s < 2^n`, `z < periodicCount n r s ↔ s + z * r < 2^n`. -/
theorem lt_periodicCount_iff {n r s z : ℕ} (hr : 0 < r) (hs : s < 2 ^ n) :
    z < periodicCount n r s ↔ s + z * r < 2 ^ n := by
  unfold periodicCount
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr]
  omega

/-- When `r ∣ 2^n` and `s < r`, `periodicCount n r s = 2^n / r`. -/
theorem periodicCount_of_dvd {n r s : ℕ} (hdvd : r ∣ 2 ^ n) (hs : s < r) :
    periodicCount n r s = 2 ^ n / r := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    subst this
    have := (Nat.two_pow_pos n).ne'
    omega
  unfold periodicCount
  have hsub : 2 ^ n - 1 - s = r * (q - 1) + (r - 1 - s) := by
    have h2 : r * q = r * (q - 1) + r := by
      cases q with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  have hrem : r - 1 - s < r := by omega
  rw [hsub, Nat.mul_add_div hr, Nat.div_eq_of_lt hrem, add_zero, hq, Nat.mul_div_cancel_left q hr]
  omega

/-- The periodic state `|π_s⟩ = p^{-1/2} ∑_{z=0}^{p-1} |s + z r⟩` (`main.tex:420`). -/
noncomputable def periodicState (n r s : ℕ) : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
  ((Real.sqrt (periodicCount n r s))⁻¹ : ℂ) •
    ∑ z ∈ Finset.range (periodicCount n r s), ket ((s + z * r : ℕ) : ZMod (2 ^ n))

/-- The periodic state `|π_s⟩` is normalized whenever `0 < r` and `s < 2^n`. -/
theorem norm_periodicState (n r s : ℕ) (hr : 0 < r) (hs : s < 2 ^ n) :
    ‖periodicState n r s‖ = 1 := by
  have hinj : ∀ z₁ ∈ Finset.range (periodicCount n r s),
      ∀ z₂ ∈ Finset.range (periodicCount n r s),
        ((s + z₁ * r : ℕ) : ZMod (2 ^ n)) = ((s + z₂ * r : ℕ) : ZMod (2 ^ n)) → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : s + z₁ * r < 2 ^ n := (lt_periodicCount_iff hr hs).mp (Finset.mem_range.mp hz₁)
    have h2 : s + z₂ * r < 2 ^ n := (lt_periodicCount_iff hr hs).mp (Finset.mem_range.mp hz₂)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact mul_right_cancel₀ hr.ne' (Nat.add_left_cancel hval)
  have hsum_norm :
      ‖∑ z ∈ Finset.range (periodicCount n r s),
          ket ((s + z * r : ℕ) : ZMod (2 ^ n))‖ ^ 2 = (periodicCount n r s : ℝ) := by
    rw [← @inner_self_eq_norm_sq ℂ, inner_sum]
    have hterm : ∀ z₁ ∈ Finset.range (periodicCount n r s),
        inner ℂ (∑ z₂ ∈ Finset.range (periodicCount n r s),
            ket ((s + z₂ * r : ℕ) : ZMod (2 ^ n)))
          (ket ((s + z₁ * r : ℕ) : ZMod (2 ^ n))) = (1 : ℂ) := by
      intro z₁ hz₁
      rw [sum_inner, Finset.sum_eq_single z₁]
      · simp
      · intro z₂ hz₂ hne
        have hkne : ((s + z₂ * r : ℕ) : ZMod (2 ^ n)) ≠ ((s + z₁ * r : ℕ) : ZMod (2 ^ n)) :=
          fun h ↦ hne (hinj z₂ hz₂ z₁ hz₁ h)
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp only [Pi.star_apply, ket_apply]
        split_ifs with h1 h2
        · exact absurd (h2.symm.trans h1) hkne
        · simp
        · simp
        · simp
      · intro h
        exact absurd hz₁ h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    simp
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [periodicState, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsum_norm]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (periodicCount_pos n r s).ne')

/-- Expansion of `|π_s⟩` in the eigenbasis `F_N⁻¹ |j⟩` of `shiftUnitary n` (`main.tex:433-438`). -/
theorem periodicState_eq_sum_invQftBasis (n r s : ℕ) :
    periodicState n r s =
      ∑ j : ZMod (2 ^ n),
        (unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j • invQftBasis n j := by
  let v := unitaryEquiv (qft (2 ^ n)) (periodicState n r s)
  have hinv : unitaryEquiv (qft (2 ^ n))⁻¹ v = periodicState n r s :=
    invQft_qft_apply n (periodicState n r s)
  conv_lhs => rw [← hinv, ← sum_smul_ket v, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, invQftBasis]

/-- **Exact QFT amplitude of `|π_s⟩` (`main.tex:438`)**:
`(F_N |π_s⟩)_j = (ω_N^{j s} / √(p N)) ∑_{z=0}^{p-1} ω_N^{j z r}`. -/
theorem qft_periodicState_apply (n r s : ℕ) (hr : 0 < r) (hs : s < 2 ^ n) (j : ZMod (2 ^ n)) :
    (unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j =
      Complex.exp (2 * π * Complex.I * j.val * s / (2 ^ n : ℕ)) /
          (Real.sqrt (periodicCount n r s) * Real.sqrt (2 ^ n : ℕ)) *
        ∑ z ∈ Finset.range (periodicCount n r s),
          Complex.exp (2 * π * Complex.I * j.val * z * r / (2 ^ n : ℕ)) := by
  rw [periodicState, map_smul, map_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ z ∈ Finset.range (periodicCount n r s),
      (unitaryEquiv (qft (2 ^ n)) (ket ((s + z * r : ℕ) : ZMod (2 ^ n)))).ofLp j =
        Complex.exp (2 * π * Complex.I * j.val * s / (2 ^ n : ℕ)) *
          Complex.exp (2 * π * Complex.I * j.val * z * r / (2 ^ n : ℕ)) /
            Real.sqrt (2 ^ n : ℕ) := by
    intro z hz
    have hlt : s + z * r < 2 ^ n := (lt_periodicCount_iff hr hs).mp (Finset.mem_range.mp hz)
    have hfb : unitaryEquiv (qft (2 ^ n)) (ket ((s + z * r : ℕ) : ZMod (2 ^ n))) =
        fourierBasis n ((s + z * r : ℕ) : ZMod (2 ^ n)) := by
      ext y
      rw [unitaryEquiv_apply, mulVec, dotProduct,
        Finset.sum_eq_single ((s + z * r : ℕ) : ZMod (2 ^ n))]
      · simp only [ket_apply, ↓reduceIte, mul_one, qft_apply_eq_exp, fourierBasis_apply]
      · intro a _ ha
        simp only [ket_apply, ha, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hfb, fourierBasis_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- **Exact period-dividing case (`main.tex:441`)**: if `r ∣ 2^n` and `s < r`, then
`|(F_N |π_s⟩)_j|² = 1 / r` when `2^n / r ∣ j.val` and `0` otherwise. -/
theorem norm_sq_qft_periodicState_of_dvd (n r s : ℕ) (hdvd : r ∣ 2 ^ n) (hs : s < r)
    (j : ZMod (2 ^ n)) :
    ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 =
      if 2 ^ n / r ∣ j.val then (r : ℝ)⁻¹ else 0 := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hsN : s < 2 ^ n :=
    lt_of_lt_of_le hs (Nat.le_of_dvd (Nat.two_pow_pos n) hdvd)
  have hp : periodicCount n r s = 2 ^ n / r := periodicCount_of_dvd hdvd hs
  rw [qft_periodicState_apply n r s hr hsN j, hp]
  let p : ℕ := 2 ^ n / r
  have hp_mul : p * r = 2 ^ n := Nat.div_mul_cancel hdvd
  have hp_pos : 0 < p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.two_pow_pos n) hdvd) hr
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * j.val * r / (2 ^ n : ℕ))
  have hsum_eq :
      (∑ z ∈ Finset.range p, Complex.exp (2 * π * Complex.I * j.val * z * r / (2 ^ n : ℕ))) =
        ∑ z ∈ Finset.range p, ζ ^ z := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum_eq]
  have hζ_iff : ζ = 1 ↔ p ∣ j.val := by
    constructor
    · intro h1
      rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
        Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 : ℂ) * π * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
      have hq' : ((j.val * r : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) * (q : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have hNne2 : (2 : ℂ) ^ n ≠ 0 := by positivity
        have hq2 :
            2 * ↑π * Complex.I * ↑j.val * ↑r / (2 : ℂ) ^ n =
              (q : ℂ) * (2 * ↑π * Complex.I) := by
          simpa using hq
        have hq3 := (div_eq_iff hNne2).mp hq2
        push_cast
        linear_combination hq3
      have hqZ : ((j.val * r : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) * q := by exact_mod_cast hq'
      have hq0 : (0 : ℤ) ≤ q := by
        have hpos : (0 : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
          exact_mod_cast Nat.two_pow_pos n
        nlinarith
      refine ⟨q.toNat, ?_⟩
      have hqN : j.val * r = p * r * q.toNat := by
        have h1 : ((j.val * r : ℕ) : ℤ) = ((p * r * q.toNat : ℕ) : ℤ) := by
          rw [hqZ, hp_mul]
          push_cast
          rw [Int.toNat_of_nonneg hq0]
        exact_mod_cast h1
      have : j.val * r = p * q.toNat * r := by linarith
      exact mul_right_cancel₀ hr.ne' this
    · rintro ⟨q, hq⟩
      dsimp only [ζ]
      rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(q : ℤ), ?_⟩
      have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
      have hcast : ((j.val : ℂ) * (r : ℂ)) = ((2 ^ n : ℕ) : ℂ) * (q : ℂ) := by
        have : j.val * r = 2 ^ n * q := by
          calc j.val * r = p * q * r := by rw [hq]
            _ = p * r * q := by ring
            _ = 2 ^ n * q := by rw [hp_mul]
        exact_mod_cast this
      field_simp [hNne]
      push_cast at hcast ⊢
      linear_combination 2 * ↑π * Complex.I * hcast
  split_ifs with hdiv
  · have hζ1 : ζ = 1 := hζ_iff.mpr hdiv
    rw [hζ1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, norm_mul,
      norm_div, Complex.norm_natCast]
    have hexp : ‖Complex.exp (2 * π * Complex.I * j.val * s / (2 ^ n : ℕ))‖ = 1 := by
      have harg :
          2 * π * Complex.I * (j.val : ℂ) * (s : ℂ) / ((2 ^ n : ℕ) : ℂ) =
            ((2 * π * (j.val : ℝ) * (s : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
      mul_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hpR : (p : ℝ) * (r : ℝ) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hp_mul
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    field_simp [hpne, hrne, hNpos.ne']
    change (p : ℝ) ^ 2 * (r : ℝ) = (p : ℝ) * ((2 ^ n : ℕ) : ℝ)
    nlinarith [hpR]
  · have hζne : ζ ≠ 1 := fun h ↦ hdiv (hζ_iff.mp h)
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
        Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(j.val : ℤ), ?_⟩
      have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
      have hpC : (p : ℂ) * (r : ℂ) = ((2 ^ n : ℕ) : ℂ) := by exact_mod_cast hp_mul
      field_simp [hNne]
      push_cast at hpC ⊢
      linear_combination 2 * ↑π * Complex.I * (j.val : ℂ) * hpC
    rw [geom_sum_eq hζne, hζp, sub_self, zero_div, mul_zero, norm_zero, zero_pow two_ne_zero]

/-- **General amplitude lower bound (`main.tex:445-450`)**: if `j = c N / r + δ` with `δ ≠ 0` and
`p |δ| r ≤ N / 2`, then `|(F_N |π_s⟩)_j|² ≥ 4 p / (π² N)`. -/
theorem norm_sq_qft_periodicState_ge (n r s c : ℕ) (hr : 0 < r) (hs : s < 2 ^ n)
    (j : ZMod (2 ^ n)) {δ : ℝ} (hδ_eq : (j.val : ℝ) = (c : ℝ) * (2 ^ n : ℕ) / (r : ℝ) + δ)
    (hδ_ne : δ ≠ 0)
    (hsmall : (periodicCount n r s : ℝ) * |δ| * (r : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) / 2) :
    4 * (periodicCount n r s : ℝ) / (π ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤
      ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 := by
  let p : ℕ := periodicCount n r s
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (periodicCount_pos n r s)
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ_ne
  have hsmall_one : |δ| * (r : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) / 2 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast periodicCount_pos n r s
    nlinarith
  rw [qft_periodicState_apply n r s hr hs j]
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * (δ * (r : ℝ) / (2 ^ n : ℕ)))
  have hexp_eq :
      Complex.exp (2 * π * Complex.I * j.val * r / (2 ^ n : ℕ)) = ζ := by
    dsimp only [ζ]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(c : ℤ), ?_⟩
    have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Nat.two_pow_pos n).ne')
    have hrne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hδC : ((j.val : ℝ) : ℂ) = (c : ℂ) * ((2 ^ n : ℕ) : ℂ) / (r : ℂ) + (δ : ℂ) := by
      rw [hδ_eq]
      push_cast
      rfl
    simp only [Complex.ofReal_natCast] at hδC
    rw [hδC]
    push_cast
    field_simp [hNne, hrne]
    ring
  have hsum_eq :
      (∑ z ∈ Finset.range p, Complex.exp (2 * π * Complex.I * j.val * z * r / (2 ^ n : ℕ))) =
        ∑ z ∈ Finset.range p, ζ ^ z := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← hexp_eq, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
      Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨q, hq⟩ := h1
    have h2piI : (2 : ℂ) * π * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq' : ((δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) = (q : ℂ) := by
      apply mul_left_cancel₀ h2piI
      push_cast at hq ⊢
      linear_combination hq
    have hqR : δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hq'
    have hq_abs : |(q : ℝ)| ≤ 1 / 2 := by
      rw [← hqR, abs_div, abs_mul, abs_of_pos hrpos, abs_of_pos hNpos, div_le_iff₀ hNpos]
      linarith
    have hq0 : q = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    rw [hq0, Int.cast_zero, div_eq_zero_iff] at hqR
    have h0 : δ * (r : ℝ) = 0 := hqR.resolve_right hNpos.ne'
    exact hδ_ne ((mul_eq_zero.mp h0).resolve_right hrpos.ne')
  have hζp :
      ζ ^ p = Complex.exp (2 * π * Complex.I *
        (((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hζ_cast :
      ζ = Complex.exp (2 * π * Complex.I * ((δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ)) := by
    dsimp only [ζ]
    congr 1
    push_cast
    ring
  rw [hsum_eq, geom_sum_eq hζ_ne, hζp, hζ_cast, norm_mul, norm_div, norm_div]
  have hexp1 : ‖Complex.exp (2 * π * Complex.I * j.val * s / (2 ^ n : ℕ))‖ = 1 := by
    have harg :
        2 * π * Complex.I * (j.val : ℂ) * (s : ℂ) / ((2 ^ n : ℕ) : ℂ) =
          ((2 * π * (j.val : ℝ) * (s : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
    norm_exp_two_pi_I_sub_one, norm_exp_two_pi_I_sub_one, mul_div_mul_left _ _ two_ne_zero,
    mul_pow, div_pow, div_pow, mul_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), sq_abs, sq_abs]
  -- Apply `(2 / π) x ≤ sin x` to numerator and `|sin y| ≤ |y|` to denominator.
  have hnum_arg0 : 0 ≤ π * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by positivity
  have hnum_arg_le : π * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤ π / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hNpos (by positivity)]
    nlinarith [Real.pi_pos]
  have hnum_ge :
      (2 * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 ≤
        Real.sin (π * ((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
    have h1 := Real.mul_le_sin hnum_arg0 hnum_arg_le
    have h2 : 2 / π * (π * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
        2 * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
      field_simp [Real.pi_ne_zero]
    have h3 :
        Real.sin (π * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 =
          Real.sin (π * ((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
      rcases le_or_gt 0 δ with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt]
        have harg :
            π * ((p : ℝ) * -δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)) =
              -(π * ((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by ring
        rw [harg, Real.sin_neg, neg_sq]
    rw [← h3]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hden_le :
      Real.sin (π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 ≤
        (π * (|δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
    have h1 := Real.abs_sin_le_abs (x := π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ)))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    have hrhs :
        |π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))| ^ 2 =
          (π * (|δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hrpos, abs_of_pos hNpos]
    linarith
  have hden_pos : 0 < Real.sin (π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 := by
    have hsin_ne : Real.sin (π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ≠ 0 := by
      intro hzero
      have harg_ne : δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      have harg_lt : |π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))| < π := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hrpos, abs_of_pos hNpos,
          ← mul_div_assoc, div_lt_iff₀ hNpos]
        nlinarith [Real.pi_pos]
      rw [Real.sin_eq_zero_iff] at hzero
      obtain ⟨z, hz⟩ := hzero
      have hz0 : z = 0 := by
        by_contra hzne
        have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hzne
        have : |π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))| = |(z : ℝ)| * π := by
          rw [← hz, abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      rw [hz0, Int.cast_zero, zero_mul] at hz
      exact harg_ne ((mul_eq_zero.mp hz.symm).resolve_left Real.pi_ne_zero)
    exact sq_pos_of_ne_zero hsin_ne
  have hfrac :
      (2 * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 /
          (π * (|δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 ≤
        Real.sin (π * ((p : ℝ) * δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 /
          Real.sin (π * (δ * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 :=
    div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
  have hsimp :
      1 / ((p : ℝ) * ((2 ^ n : ℕ) : ℝ)) *
          ((2 * ((p : ℝ) * |δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2 /
            (π * (|δ| * (r : ℝ) / ((2 ^ n : ℕ) : ℝ))) ^ 2) =
        4 * (p : ℝ) / (π ^ 2 * ((2 ^ n : ℕ) : ℝ)) := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hp_pos.ne', hNpos.ne', hrpos.ne', hδ_pos.ne', hpi]
    norm_num
  rw [← hsimp]
  exact mul_le_mul_of_nonneg_left hfrac (by positivity)

/-- **Period-finding with an average-case-correct inverse QFT (`main.tex:457-459`)**:
for any set `G` of good outcomes, if ideal phase estimation on `|π_s⟩` with `shiftUnitary n`
succeeds with probability `q = ∑_{j ∈ G} |(F_N |π_s⟩)_j|²`, then randomized phase estimation
using a channel `C` with average infidelity `≤ η` succeeds with probability at least
`q (1 - η)`. -/
theorem periodFinding_imperfectQFT_reduction (n r s : ℕ) (hr : 0 < r) (hs : s < 2 ^ n)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η)
    (G : Finset (ZMod (2 ^ n))) :
    (∑ j ∈ G, ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2) * (1 - η) ≤
      ((randomizedPhaseEstCircuitPMF n C (shiftUnitary n) (periodicState n r s)
          (norm_periodicState n r s hr hs)).toOuterMeasure (G : Set (ZMod (2 ^ n)))).toReal := by
  have hexp := periodicState_eq_sum_invQftBasis n r s
  have hsup := bound_nbits_superposition n C hη (shiftUnitary n) (invQftBasis n)
    (orthonormal_invQftBasis n) (fun j ↦ (unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j)
    id (shiftUnitary_invQftBasis n) (by rw [← hexp]; exact norm_periodicState n r s hr hs) G
  simpa only [← hexp, id_eq, Finset.filter_mem_eq_inter, Finset.univ_inter] using hsup

/-- **Exact period-finding (`r ∣ 2^n`) with an average-case-correct inverse QFT**:
randomized phase estimation on `|π_s⟩` with `C` (average infidelity `≤ η`) outputs a multiple of
`2^n / r` with probability at least `1 - η`. -/
theorem periodFinding_dvd_imperfectQFT (n r s : ℕ) (hdvd : r ∣ 2 ^ n) (hs : s < r)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η) :
    let hr : 0 < r := Nat.pos_of_ne_zero (by omega)
    let hsN : s < 2 ^ n :=
      lt_of_lt_of_le hs (Nat.le_of_dvd (Nat.two_pow_pos n) hdvd)
    1 - η ≤
      ((randomizedPhaseEstCircuitPMF n C (shiftUnitary n) (periodicState n r s)
          (norm_periodicState n r s hr hsN)).toOuterMeasure
        {j : ZMod (2 ^ n) | 2 ^ n / r ∣ j.val}).toReal := by
  intro hr hsN
  let G : Finset (ZMod (2 ^ n)) := Finset.univ.filter (fun j : ZMod (2 ^ n) ↦ 2 ^ n / r ∣ j.val)
  have hGset : (G : Set (ZMod (2 ^ n))) = {j : ZMod (2 ^ n) | 2 ^ n / r ∣ j.val} := by
    ext j; simp [G]
  have hsumG :
      ∑ j ∈ G, ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 = 1 := by
    have htot :
        ∑ j : ZMod (2 ^ n),
          ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map,
        norm_periodicState n r s hr hsN, one_pow]
    rw [← htot]
    refine Finset.sum_subset (Finset.subset_univ G) fun j _ hj ↦ ?_
    rw [norm_sq_qft_periodicState_of_dvd n r s hdvd hs j, ite_eq_right]
    simpa [G] using hj
  have hred := periodFinding_imperfectQFT_reduction n r s hr hsN C hη G
  rw [hsumG, one_mul, hGset] at hred
  exact hred

/-- Good period-finding outcomes `j ∈ ZMod (2^n)` satisfying `|j / 2^n - c / r| < 1 / 2^n` for
some integer `c ∈ {0, …, r - 1}` (`main.tex:453-454`). -/
noncomputable def periodGoodSet (n r : ℕ) : Finset (ZMod (2 ^ n)) :=
  Finset.univ.filter fun j : ZMod (2 ^ n) ↦
    ∃ c < r, |(j.val : ℝ) / (2 ^ n : ℕ) - (c : ℝ) / (r : ℝ)| < ((2 ^ n : ℕ) : ℝ)⁻¹

/-- Equivalence characterizing `periodGoodSet n r` via modular residue `(j.val * r) % 2^n`. -/
theorem mem_periodGoodSet_iff_mod {n r : ℕ} (hr : 0 < r) (hrN : r < 2 ^ n) (j : ZMod (2 ^ n)) :
    j ∈ periodGoodSet n r ↔
      (j.val * r) % 2 ^ n < r ∨ 2 ^ n - r < (j.val * r) % 2 ^ n := by
  simp only [periodGoodSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hN_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hNR : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
  have hiff : ∀ c : ℕ,
      |(j.val : ℝ) / (2 ^ n : ℕ) - (c : ℝ) / (r : ℝ)| < ((2 ^ n : ℕ) : ℝ)⁻¹ ↔
        |(j.val : ℝ) * (r : ℝ) - (c : ℝ) * ((2 ^ n : ℕ) : ℝ)| < (r : ℝ) := fun c ↦ by
    rw [show (j.val : ℝ) / (2 ^ n : ℕ) - (c : ℝ) / (r : ℝ) =
        ((j.val : ℝ) * (r : ℝ) - (c : ℝ) * ((2 ^ n : ℕ) : ℝ)) /
          (((2 ^ n : ℕ) : ℝ) * (r : ℝ)) by field_simp [hNR.ne', hrR.ne'],
      abs_div, abs_of_pos (mul_pos hNR hrR), div_lt_iff₀ (mul_pos hNR hrR), inv_mul_eq_div,
      mul_div_cancel_left₀ _ hNR.ne']
  set q := (j.val * r) / 2 ^ n
  set rem := (j.val * r) % 2 ^ n
  have hdm : 2 ^ n * q + rem = j.val * r := Nat.div_add_mod (j.val * r) (2 ^ n)
  have hdmR : ((2 ^ n : ℕ) : ℝ) * (q : ℝ) + (rem : ℝ) = (j.val : ℝ) * (r : ℝ) := by
    exact_mod_cast hdm
  have hrem_lt : rem < 2 ^ n := Nat.mod_lt _ hN_pos
  have hmul_le : j.val * r ≤ (2 ^ n - 1) * r := Nat.mul_le_mul_right r (by have := j.val_lt; omega)
  have hpred : (2 ^ n - 1) * r + r = 2 ^ n * r := by
    have : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel hN_pos).symm
    conv_rhs => rw [this, add_mul, one_mul]
  constructor
  · rintro ⟨c, _, hlt⟩
    rw [hiff c, ← hdmR] at hlt
    by_cases hcq : c = q
    · rw [hcq, show ((2 ^ n : ℕ) : ℝ) * (q : ℝ) + (rem : ℝ) - (q : ℝ) * ((2 ^ n : ℕ) : ℝ) =
          (rem : ℝ) by ring, abs_of_nonneg (Nat.cast_nonneg _)] at hlt
      exact Or.inl (by exact_mod_cast hlt)
    · rcases lt_or_gt_of_ne hcq with hltc | hgtc
      · exfalso
        have h1 : (c : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hltc
        have h2 : (r : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hrN
        nlinarith [(abs_lt.mp hlt).2]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgtc) with heqc | hge2
        · rw [← heqc, Nat.cast_succ,
            show ((2 ^ n : ℕ) : ℝ) * (q : ℝ) + (rem : ℝ) - ((q : ℝ) + 1) * ((2 ^ n : ℕ) : ℝ) =
              (rem : ℝ) - ((2 ^ n : ℕ) : ℝ) by ring,
            abs_of_neg (by
              have : (rem : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hrem_lt
              linarith)] at hlt
          have hltN : 2 ^ n < rem + r := by
            exact_mod_cast (by linarith : ((2 ^ n : ℕ) : ℝ) < (rem : ℝ) + (r : ℝ))
          exact Or.inr (by omega)
        · exfalso
          have h1 : (q : ℝ) + 2 ≤ (c : ℝ) := by exact_mod_cast hge2
          have h2 : (r : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hrN
          have h3 : (rem : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hrem_lt
          nlinarith [(abs_lt.mp hlt).1]
  · rintro (hrem | hrem)
    · refine ⟨q, Nat.lt_of_mul_lt_mul_left (by omega : 2 ^ n * q < 2 ^ n * r), ?_⟩
      rw [hiff, ← hdmR,
        show ((2 ^ n : ℕ) : ℝ) * (q : ℝ) + (rem : ℝ) - (q : ℝ) * ((2 ^ n : ℕ) : ℝ) =
          (rem : ℝ) by ring, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hrem
    · refine ⟨q + 1, Nat.lt_of_mul_lt_mul_left
        (by rw [mul_add, mul_one]; omega : 2 ^ n * (q + 1) < 2 ^ n * r), ?_⟩
      · rw [hiff, ← hdmR, Nat.cast_add, Nat.cast_one,
          show ((2 ^ n : ℕ) : ℝ) * (q : ℝ) + (rem : ℝ) - ((q : ℝ) + 1) * ((2 ^ n : ℕ) : ℝ) =
            (rem : ℝ) - ((2 ^ n : ℕ) : ℝ) by ring, abs_lt]
        have h1 : ((2 ^ n : ℕ) : ℝ) < (rem : ℝ) + (r : ℝ) := by
          exact_mod_cast (by omega : 2 ^ n < rem + r)
        have h2 : (rem : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hrem_lt
        constructor <;> linarith

private def zmodPeriodEquiv {N : ℕ} (d r' N' : ℕ) (hd : 0 < d) (hN' : 0 < N')
    (hN : N = d * N') (hcop : Nat.Coprime r' N') : ZMod N ≃ Fin d × ZMod N' :=
  have : NeZero N := ⟨by rw [hN]; exact Nat.mul_ne_zero hd.ne' hN'.ne'⟩
  have : NeZero N' := ⟨hN'.ne'⟩
  let u : (ZMod N')ˣ := ZMod.unitOfCoprime r' hcop
  { toFun := fun j ↦
      (⟨j.val / N', Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hN]; exact j.val_lt)⟩,
        (u : ZMod N') * (j.val : ZMod N'))
    invFun := fun p ↦ ((p.1.val * N' + (((u⁻¹ : (ZMod N')ˣ) : ZMod N') * p.2).val : ℕ) : ZMod N)
    left_inv := fun j ↦ by
      have ha : (((u⁻¹ : (ZMod N')ˣ) : ZMod N') * ((u : ZMod N') * (j.val : ZMod N'))).val =
          j.val % N' := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, ZMod.val_natCast]
      simp only [ha]
      rw [mul_comm (j.val / N') N', Nat.div_add_mod, ZMod.natCast_zmod_val]
    right_inv := fun ⟨q, k⟩ ↦ by
      have hlt : q.val * N' + (((u⁻¹ : (ZMod N')ˣ) : ZMod N') * k).val < N := by
        rw [hN]
        have h1 : q.val + 1 ≤ d := q.isLt
        have h2 : (((u⁻¹ : (ZMod N')ˣ) : ZMod N') * k).val < N' := ZMod.val_lt _
        nlinarith
      have hval :
          ((q.val * N' + (((u⁻¹ : (ZMod N')ˣ) : ZMod N') * k).val : ℕ) : ZMod N).val =
            q.val * N' + (((u⁻¹ : (ZMod N')ˣ) : ZMod N') * k).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine Prod.ext (Fin.ext ?_) ?_
      · dsimp only
        rw [hval, mul_comm q.val N', Nat.mul_add_div hN', Nat.div_eq_of_lt (ZMod.val_lt _),
          add_zero]
      · dsimp only
        rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
          ZMod.natCast_zmod_val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_mul] }

private theorem norm_sq_geom_sum_exp (p N' a : ℕ) (ha0 : 0 < a) (haN : a < N') :
    ‖∑ z ∈ Finset.range p, Complex.exp (2 * π * Complex.I * (a : ℂ) * (z : ℂ) / (N' : ℂ))‖ ^ 2 =
      Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
        Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2 := by
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * (a : ℂ) / (N' : ℂ))
  have hsum :
      ∑ z ∈ Finset.range p, Complex.exp (2 * π * Complex.I * (a : ℂ) * (z : ℂ) / (N' : ℂ)) =
        ∑ z ∈ Finset.range p, ζ ^ z :=
    Finset.sum_congr rfl fun z _ ↦ by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζne : ζ ≠ 1 := fun h ↦ by
    rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
      Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨q, hq⟩ := h
    have hNne : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2piI : (2 : ℂ) * π * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have haC : (a : ℂ) = (q : ℂ) * (N' : ℂ) := by
      apply mul_left_cancel₀ h2piI
      have hq2 : 2 * ↑π * Complex.I * (a : ℂ) / (N' : ℂ) = (q : ℂ) * (2 * ↑π * Complex.I) := by
        simpa [ζ] using hq
      linear_combination (div_eq_iff hNne).mp hq2
    have haZ : (a : ℤ) = q * (N' : ℤ) := by exact_mod_cast haC
    have hq0 : 0 < q :=
      Int.pos_of_mul_pos_left (by omega : (0 : ℤ) < q * (N' : ℤ))
        (by exact_mod_cast (by omega : 0 < N'))
    have : (N' : ℤ) ≤ q * (N' : ℤ) := le_mul_of_one_le_left (by positivity) hq0
    omega
  rw [hsum, geom_sum_eq hζne, norm_div, div_pow]
  have h1 :
      ζ ^ p - 1 =
        Complex.exp (2 * π * Complex.I * (((p : ℝ) * (a : ℝ) / (N' : ℝ) : ℝ) : ℂ)) - 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 2
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  have h2 :
      ζ - 1 = Complex.exp (2 * π * Complex.I * (((a : ℝ) / (N' : ℝ) : ℝ) : ℂ)) - 1 := by
    dsimp only [ζ]
    congr 2
    simp only [Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [h1, h2, norm_exp_two_pi_I_sub_one, norm_exp_two_pi_I_sub_one, mul_pow, mul_pow, sq_abs,
    sq_abs, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ^ 2 ≠ 0)]
  congr 1 <;> [congr 2; congr 2] <;> ring

/-- **Unconditional Section 4.1 good-outcome probability bound (`main.tex:452-454`)**: for any
period `0 < r < 2^n` and offset `s < r`, the ideal phase-estimation measurement on `|π_s⟩`
outputs a residue `j ∈ periodGoodSet n r` (so `|j / 2^n - c / r| < 1 / 2^n` for some `c < r`)
with probability at least `8 / π²`. -/
theorem periodFinding_good_prob_ge (n r s : ℕ) (hr : 0 < r) (hrN : r < 2 ^ n) (hs : s < r) :
    8 / π ^ 2 ≤
      ∑ j ∈ periodGoodSet n r,
        ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 := by
  have h8pi : 8 / π ^ 2 ≤ 1 := by
    have := Real.pi_gt_d4; rw [div_le_one (by positivity)]; nlinarith
  let d := Nat.gcd r (2 ^ n)
  let r' := r / d
  let N' := 2 ^ n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (2 ^ n) hr
  have hr_eq : r = d * r' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r (2 ^ n))).symm
  have hN_eq : 2 ^ n = d * N' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r (2 ^ n))).symm
  have hcop : Nat.Coprime r' N' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hN'_pos : 0 < N' := Nat.pos_of_ne_zero fun h0 ↦ by
    have := Nat.two_pow_pos n; rw [hN_eq, h0, mul_zero] at this; omega
  have hr'_pos : 0 < r' := Nat.pos_of_ne_zero fun h0 ↦ by rw [hr_eq, h0, mul_zero] at hr; omega
  have hr'N' : r' < N' := by nlinarith [hrN]
  by_cases hr1 : r' ≤ 1
  · have hr'_eq : r' = 1 := by omega
    have hdvd : r ∣ 2 ^ n := by rw [hr_eq, hr'_eq, mul_one]; exact Nat.gcd_dvd_right r (2 ^ n)
    let G := Finset.univ.filter (fun j : ZMod (2 ^ n) ↦ 2 ^ n / r ∣ j.val)
    have hsub : G ⊆ periodGoodSet n r := fun j hj ↦ by
      rw [mem_periodGoodSet_iff_mod hr hrN]
      obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hj).2
      have hmul : j.val * r = q * 2 ^ n := by
        calc j.val * r = (2 ^ n / r * q) * r := by rw [hq]
          _ = q * (2 ^ n / r * r) := by ring
          _ = q * 2 ^ n := by rw [Nat.div_mul_cancel hdvd]
      left; rw [hmul, Nat.mul_mod_left]; exact hr
    have hsumG :
        ∑ j ∈ G, ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 = 1 := by
      have htot :
          ∑ j : ZMod (2 ^ n),
            ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map,
          norm_periodicState n r s hr (lt_trans hs hrN), one_pow]
      rw [← htot]
      refine Finset.sum_subset (Finset.subset_univ G) fun j _ hj ↦ ?_
      rw [norm_sq_qft_periodicState_of_dvd n r s hdvd hs j, ite_eq_right]
      simpa [G] using hj
    have hle :
        ∑ j ∈ G, ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 ≤
          ∑ j ∈ periodGoodSet n r,
            ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    linarith [h8pi, hsumG, hle]
  · have hr2 : 2 ≤ r' := by omega
    by_cases hN2 : N' ≤ 2 * r'
    · have hne : N' ≠ 2 * r' := fun h ↦ by
        have hdvd1 : r' ∣ Nat.gcd r' N' := Nat.dvd_gcd dvd_rfl (h ▸ dvd_mul_left r' 2)
        rw [hcop] at hdvd1
        exact absurd (Nat.le_of_dvd zero_lt_one hdvd1) (by omega)
      have hN_lt : 2 ^ n < 2 * r := by
        rw [hN_eq, hr_eq, mul_left_comm]
        exact mul_lt_mul_of_pos_left (by omega : N' < 2 * r') hd_pos
      have huniv : periodGoodSet n r = Finset.univ := by
        ext j; simp only [Finset.mem_univ, iff_true, mem_periodGoodSet_iff_mod hr hrN]; omega
      rw [huniv, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map,
        norm_periodicState n r s hr (lt_trans hs hrN), one_pow]
      exact h8pi
    · have hN2_lt : 2 * r' < N' := by omega
      have : NeZero N' := ⟨hN'_pos.ne'⟩
      let e := zmodPeriodEquiv d r' N' hd_pos hN'_pos hN_eq hcop
      let p := periodicCount n r s
      let F : ZMod N' → ℝ := fun k ↦
        1 / ((p : ℝ) * ((2 ^ n : ℕ) : ℝ)) *
          ‖∑ z ∈ Finset.range p,
            Complex.exp (2 * π * Complex.I * (k.val : ℂ) * (z : ℂ) / (N' : ℂ))‖ ^ 2
      have hmod_symm : ∀ q : Fin d, ∀ k : ZMod N',
          ((e.symm (q, k)).val * r) % 2 ^ n = d * k.val := by
        intro q k
        let u := ZMod.unitOfCoprime r' hcop
        let a : ZMod N' := ((u⁻¹ : (ZMod N')ˣ) : ZMod N') * k
        have hlt : q.val * N' + a.val < 2 ^ n := by
          rw [hN_eq]; have h1 := q.isLt; have h2 := ZMod.val_lt a; nlinarith
        have hval : (e.symm (q, k)).val = q.val * N' + a.val := by
          change ((q.val * N' + a.val : ℕ) : ZMod (2 ^ n)).val = _
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hval, hr_eq, hN_eq,
          show (q.val * N' + a.val) * (d * r') = d * (a.val * r' + q.val * r' * N') by ring,
          Nat.mul_mod_mul_left, Nat.add_mul_mod_self_right]
        congr 1
        rw [← ZMod.val_natCast (n := N') (a.val * r')]
        congr 1
        push_cast
        rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime r' hcop]
        dsimp only [a]
        rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hnorm_symm : ∀ q : Fin d, ∀ k : ZMod N',
          ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp (e.symm (q, k))‖ ^ 2 = F k := by
        intro q k
        have hsN : s < 2 ^ n := lt_trans hs hrN
        rw [qft_periodicState_apply n r s hr hsN, norm_mul, norm_div, mul_pow, div_pow]
        have hexp :
            ‖Complex.exp (2 * π * Complex.I * ((e.symm (q, k)).val : ℂ) * (s : ℂ) /
                ((2 ^ n : ℕ) : ℂ))‖ = 1 := by
          have harg :
              2 * π * Complex.I * ((e.symm (q, k)).val : ℂ) * (s : ℂ) / ((2 ^ n : ℕ) : ℂ) =
                ((2 * π * ((e.symm (q, k)).val : ℝ) * (s : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) *
                  Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        have hden :
            ‖(Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)‖ ^ 2 =
              (p : ℝ) * ((2 ^ n : ℕ) : ℝ) := by
          rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
        have hsum :
            ∑ z ∈ Finset.range p,
                Complex.exp (2 * π * Complex.I * ((e.symm (q, k)).val : ℂ) * (z : ℂ) * (r : ℂ) /
                  ((2 ^ n : ℕ) : ℂ)) =
              ∑ z ∈ Finset.range p,
                Complex.exp (2 * π * Complex.I * (k.val : ℂ) * (z : ℂ) / (N' : ℂ)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          let qm := ((e.symm (q, k)).val * r) / 2 ^ n
          have hdm := Nat.div_add_mod ((e.symm (q, k)).val * r) (2 ^ n)
          rw [hmod_symm q k] at hdm
          have hdmC :
              ((2 ^ n : ℕ) : ℂ) * (qm : ℂ) + (d : ℂ) * (k.val : ℂ) =
                ((e.symm (q, k)).val : ℂ) * (r : ℂ) := by exact_mod_cast hdm
          have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos n).ne'
          have hN'ne : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN'_pos.ne'
          have hNC : ((2 ^ n : ℕ) : ℂ) = (d : ℂ) * (N' : ℂ) := by exact_mod_cast hN_eq
          have harg :
              2 * π * Complex.I * ((e.symm (q, k)).val : ℂ) * (z : ℂ) * (r : ℂ) /
                  ((2 ^ n : ℕ) : ℂ) =
                (((qm * z : ℕ) : ℤ) : ℂ) * (2 * π * Complex.I) +
                  2 * π * Complex.I * (k.val : ℂ) * (z : ℂ) / (N' : ℂ) := by
            have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            field_simp [hNne, hN'ne, hdne]
            push_cast
            calc ((e.symm (q, k)).val : ℂ) * (z : ℂ) * (r : ℂ) * (N' : ℂ)
                = (((e.symm (q, k)).val : ℂ) * (r : ℂ)) * ((z : ℂ) * (N' : ℂ)) := by ring
              _ = (((2 ^ n : ℕ) : ℂ) * (qm : ℂ) + (d : ℂ) * (k.val : ℂ)) *
                    ((z : ℂ) * (N' : ℂ)) := by rw [← hdmC]
              _ = ((2 ^ n : ℕ) : ℂ) *
                    ((qm : ℂ) * (z : ℂ) * (N' : ℂ) + (z : ℂ) * (k.val : ℂ)) := by
                  rw [hNC]; ring
              _ = (2 : ℂ) ^ n *
                    ((qm : ℂ) * (z : ℂ) * (N' : ℂ) + (z : ℂ) * (k.val : ℂ)) := by
                  push_cast; rfl
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
        rw [hexp, one_pow, hden, hsum, one_div]; dsimp only [F]; ring
      let G' : Finset (ZMod N') := Finset.univ.filter fun k : ZMod N' ↦ k.val < r' ∨ N' - r' < k.val
      have hreindex :
          ∑ j ∈ periodGoodSet n r,
              ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 =
            (d : ℝ) * ∑ k ∈ G', F k := by
        have hbij :
            ∑ j ∈ periodGoodSet n r,
                ‖(unitaryEquiv (qft (2 ^ n)) (periodicState n r s)).ofLp j‖ ^ 2 =
              ∑ p0 ∈ (Finset.univ : Finset (Fin d)) ×ˢ G', F p0.2 := by
          refine Finset.sum_nbij' (fun j ↦ e j) (fun p0 ↦ e.symm p0)
            (fun j hj ↦ ?_) (fun p0 hp0 ↦ ?_) (fun j _ ↦ e.left_inv j)
            (fun p0 _ ↦ e.right_inv p0) (fun j _ ↦ by
              conv_lhs => rw [← e.left_inv j]; exact hnorm_symm (e j).1 (e j).2)
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, G']
            rw [mem_periodGoodSet_iff_mod hr hrN] at hj
            have hsymm_eq : e.symm ((e j).1, (e j).2) = j := by simp
            have hm := hmod_symm (e j).1 (e j).2
            rw [hsymm_eq] at hm
            rw [hm] at hj
            rcases hj with h1 | h2
            · left; rw [hr_eq] at h1; exact Nat.lt_of_mul_lt_mul_left h1
            · right
              have h2' : d * N' - d * r' < d * (e j).2.val := by
                rw [← hN_eq, ← hr_eq]; exact h2
              have : d * N' < d * r' + d * (e j).2.val := by omega
              rw [← mul_add] at this; have := Nat.lt_of_mul_lt_mul_left this; omega
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter, G'] at hp0
            rw [mem_periodGoodSet_iff_mod hr hrN, hmod_symm p0.1 p0.2, hN_eq, hr_eq]
            rcases hp0 with h1 | h2
            · left; exact mul_lt_mul_of_pos_left h1 hd_pos
            · right
              have : d * N' < d * (r' + p0.2.val) := mul_lt_mul_of_pos_left (by omega) hd_pos
              rw [mul_add] at this; omega
        rw [hbij, Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      let posSet : Finset (ZMod N') := (Finset.Ico 1 r').image (fun a : ℕ ↦ (a : ZMod N'))
      let negSet : Finset (ZMod N') :=
        (Finset.Ico 1 r').image (fun a : ℕ ↦ ((N' - a : ℕ) : ZMod N'))
      let S' : Finset (ZMod N') := insert 0 (posSet ∪ negSet)
      have hS'_sub : S' ⊆ G' := fun k hk ↦ by
        simp only [S', G', posSet, negSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rcases hk with rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · left; simpa using hr'_pos
        · left; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact ha.2
        · right; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      have h0_not : (0 : ZMod N') ∉ posSet ∪ negSet := fun h ↦ by
        simp only [posSet, negSet, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at h
        rcases h with ⟨a, ha, ha0⟩ | ⟨a, ha, ha0⟩
        · have := congrArg ZMod.val ha0
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
        · have := congrArg ZMod.val ha0
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
      have hdisj : Disjoint posSet negSet := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [posSet, negSet, Finset.mem_image, Finset.mem_Ico] at hk1 hk2
        obtain ⟨a, ha, rfl⟩ := hk1; obtain ⟨b, hb, hba⟩ := hk2
        have := congrArg ZMod.val hba
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        omega
      have hsum_S' :
          ∑ k ∈ S', F k =
            F 0 + ∑ a ∈ Finset.Ico 1 r', F (a : ZMod N') +
              ∑ a ∈ Finset.Ico 1 r', F ((N' - a : ℕ) : ZMod N') := by
        rw [Finset.sum_insert h0_not, Finset.sum_union hdisj, add_assoc]
        congr 1; congr 1
        · refine Finset.sum_image fun a ha b hb h ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
          have := congrArg ZMod.val h
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
        · refine Finset.sum_image fun a ha b hb h ↦ ?_
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
          have := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
          omega
      have hF0 : (d : ℝ) * F 0 = (p : ℝ) / (N' : ℝ) := by
        dsimp only [F]
        simp only [ZMod.val_zero, CharP.cast_eq_zero, mul_zero, zero_mul, zero_div,
          Complex.exp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          Complex.norm_natCast]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (periodicCount_pos n r s).ne'
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have hN'_ne : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN'_pos.ne'
        have hNR : ((2 ^ n : ℕ) : ℝ) = (d : ℝ) * (N' : ℝ) := by exact_mod_cast hN_eq
        rw [hNR]; field_simp [hp_ne, hd_ne, hN'_ne]
      have hFa : ∀ a ∈ Finset.Ico 1 r',
          (d : ℝ) * F (a : ZMod N') =
            1 / ((p : ℝ) * (N' : ℝ)) *
              (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
                Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2) := fun a ha ↦ by
        rw [Finset.mem_Ico] at ha
        dsimp only [F]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          norm_sq_geom_sum_exp p N' a ha.1 (by omega)]
        have hNR : ((2 ^ n : ℕ) : ℝ) = (d : ℝ) * (N' : ℝ) := by exact_mod_cast hN_eq
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        rw [hNR]; field_simp [hd_ne]
      have hFna : ∀ a ∈ Finset.Ico 1 r',
          (d : ℝ) * F ((N' - a : ℕ) : ZMod N') = (d : ℝ) * F (a : ZMod N') := fun a ha ↦ by
        rw [Finset.mem_Ico] at ha
        dsimp only [F]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          norm_sq_geom_sum_exp p N' (N' - a) (by omega) (by omega),
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          norm_sq_geom_sum_exp p N' a ha.1 (by omega)]
        have hsin1 :
            Real.sin (π * (p : ℝ) * ((N' - a : ℕ) : ℝ) / (N' : ℝ)) ^ 2 =
              Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 := by
          have hN'_ne : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN'_pos.ne'
          rw [Nat.cast_sub (by omega : a ≤ N'),
            show π * (p : ℝ) * ((N' : ℝ) - (a : ℝ)) / (N' : ℝ) =
              (p : ℕ) * π - π * (p : ℝ) * (a : ℝ) / (N' : ℝ) by field_simp [hN'_ne],
            Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, Real.cos_nat_mul_pi, neg_sq,
            mul_pow, show ((-1 : ℝ) ^ p) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq,
              one_pow], one_mul]
        have hsin2 :
            Real.sin (π * ((N' - a : ℕ) : ℝ) / (N' : ℝ)) ^ 2 =
              Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2 := by
          have hN'_ne : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN'_pos.ne'
          rw [Nat.cast_sub (by omega : a ≤ N'),
            show π * ((N' : ℝ) - (a : ℝ)) / (N' : ℝ) = π - π * (a : ℝ) / (N' : ℝ)
              by field_simp [hN'_ne],
            Real.sin_pi_sub]
        rw [hsin1, hsin2]
      have hsum_F_eq :
          (d : ℝ) * ∑ k ∈ S', F k =
            (p : ℝ) / (N' : ℝ) +
              (2 : ℝ) / ((p : ℝ) * (N' : ℝ)) *
                ∑ a ∈ Finset.Ico 1 r',
                  Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
                    Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2 := by
        rw [hsum_S', mul_add, mul_add, hF0, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_congr rfl hFa, Finset.sum_congr rfl hFna, Finset.sum_congr rfl hFa,
          add_assoc, ← two_mul, ← Finset.mul_sum]
        ring
      have hndvd : ¬ (r ∣ 2 ^ n) := fun h ↦ by
        rw [hr_eq, hN_eq, Nat.mul_dvd_mul_iff_left hd_pos] at h
        have hdvd1 : r' ∣ Nat.gcd r' N' := Nat.dvd_gcd dvd_rfl h
        rw [hcop] at hdvd1
        exact absurd (Nat.le_of_dvd zero_lt_one hdvd1) (by omega)
      have hp_lo_nat : 2 ^ n - r < p * r := by
        have hge : ¬ (p < p) := Nat.lt_irrefl p
        rw [lt_periodicCount_iff hr (lt_trans hs hrN), not_lt] at hge
        have hne : p * r ≠ 2 ^ n := fun heq ↦ hndvd ⟨p, heq.symm.trans (mul_comm p r)⟩
        dsimp only [p] at hge ⊢
        omega
      have hp_hi_nat : p * r < 2 ^ n + r := by
        have hlt := (lt_periodicCount_iff hr (lt_trans hs hrN)).mp
          (Nat.sub_lt (periodicCount_pos n r s) zero_lt_one)
        have hpr : p * r = (p - 1) * r + r := by
          have : p = (p - 1) + 1 := (Nat.sub_add_cancel (periodicCount_pos n r s)).symm
          conv_lhs => rw [this, add_mul, one_mul]
        dsimp only [p] at hlt hpr ⊢
        omega
      have hlo : N' - r' < p * r' := by
        have h1 : d * N' < d * (p * r' + r') := by
          calc d * N' = 2 ^ n := hN_eq.symm
            _ < p * r + r := by omega
            _ = d * (p * r' + r') := by rw [hr_eq]; ring
        have := Nat.lt_of_mul_lt_mul_left h1
        omega
      have hhi : p * r' < N' + r' := by
        have h1 : d * (p * r') < d * (N' + r') := by
          calc d * (p * r') = p * r := by rw [hr_eq]; ring
            _ < 2 ^ n + r := hp_hi_nat
            _ = d * (N' + r') := by rw [hN_eq, hr_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left h1
      have hp2 : 2 ≤ p := by
        by_contra hp1
        have hpeq : p = 1 := by have := periodicCount_pos n r s; omega
        rw [hpeq, one_mul] at hlo; omega
      have htrig := periodFinding_trig_sum_ge hr2 hN2_lt hp2 hlo hhi
      have hS'_le : (d : ℝ) * ∑ k ∈ S', F k ≤ (d : ℝ) * ∑ k ∈ G', F k :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hS'_sub fun _ _ _ ↦ by dsimp only [F]; positivity)
          (Nat.cast_nonneg d)
      rw [hreindex]
      exact le_trans htrig (hsum_F_eq ▸ hS'_le)

/-- **Period-finding with an average-case-correct inverse QFT (`main.tex:452-459`)**: for any
period `0 < r < 2^n`, offset `s < r`, and channel `C` with average infidelity `≤ η`, randomized
phase estimation on `|π_s⟩` with `shiftUnitary n` outputs a good residue `j ∈ periodGoodSet n r`
(satisfying `|j / 2^n - c / r| < 1 / 2^n` for some `c < r`) with probability at least
`(8 / π²) * (1 - η)`. -/
theorem periodFinding_imperfectQFT (n r s : ℕ) (hr : 0 < r) (hrN : r < 2 ^ n) (hs : s < r)
    (C : QuantumChannel (ZMod (2 ^ n)) (ZMod (2 ^ n))) {η : ℝ} (hη : avgInfidelity n C ≤ η) :
    let hsN : s < 2 ^ n := lt_trans hs hrN
    8 / π ^ 2 * (1 - η) ≤
      ((randomizedPhaseEstCircuitPMF n C (shiftUnitary n) (periodicState n r s)
          (norm_periodicState n r s hr hsN)).toOuterMeasure
        (periodGoodSet n r : Set (ZMod (2 ^ n)))).toReal := by
  intro hsN
  by_cases hη1 : η ≤ 1
  · have hgood := periodFinding_good_prob_ge n r s hr hrN hs
    have hred := periodFinding_imperfectQFT_reduction n r s hr hsN C hη (periodGoodSet n r)
    exact le_trans (mul_le_mul_of_nonneg_right hgood (sub_nonneg.mpr hη1)) hred
  · push Not at hη1
    have hlhs : 8 / π ^ 2 * (1 - η) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hη1)
    exact le_trans hlhs.le ENNReal.toReal_nonneg

end PeriodFinding

end Papers.arxiv_2109_10215
