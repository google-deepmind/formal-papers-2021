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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Notation, Centered Index Sets, and Discrete Fourier Tools

Core discrete notation for *Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably Accurate and
Noise Robust Numerical Inversion of Spectrogram Measurements* (`arXiv:2106.02517`), matching
Sections 1.2 and 3 of `arXiv_main.tex`: centered integer ranges
`[n]_c`, centered residues modulo `d`, circular shifts, centered discrete Fourier transforms, and
matrix norms, subsampling, Hermitianization, and banding operators.

## Main declarations

* `Papers.arxiv_2106_02517.centeredRange`, `Papers.arxiv_2106_02517.modCentered`,
  `Papers.arxiv_2106_02517.circShift`, `Papers.arxiv_2106_02517.fourierMatrix`,
  `Papers.arxiv_2106_02517.dftVec`, `Papers.arxiv_2106_02517.idftVec`,
  `Papers.arxiv_2106_02517.sqrt_mul_fourierMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2106_02517.dftVec_idftVec`, `Papers.arxiv_2106_02517.idftVec_dftVec`,
  `Papers.arxiv_2106_02517.sum_norm_sq_dftVec`, `Papers.arxiv_2106_02517.dftVec_circShift`,
  `Papers.arxiv_2106_02517.frobNorm`, `Papers.arxiv_2106_02517.entrySupNorm`,
  `Papers.arxiv_2106_02517.subsampleMatrix`, `Papers.arxiv_2106_02517.hermitianize`,
  `Papers.arxiv_2106_02517.bandRestrict`, `Papers.arxiv_2106_02517.bandDiag`.

## Source correspondence

* `arXiv_main.tex`: Sec 1.2 (`centeredRange`, `modCentered`,
  `circShift`, `subsampleMatrix`, `fourierMatrix`, `dftVec`, `idftVec`); Sec 3 (`frobNorm`,
  `entrySupNorm`, `hermitianize`, `bandRestrict`, `bandDiag`).

## Formalization notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2106_02517

/-! ### 1. Centered Integer Ranges -/

section CenteredRange

/-- Centered integer interval `[n]_c` of consecutive integers symmetric around `0`.
For odd `n`, `centeredRange n = [-(n - 1) / 2, (n - 1) / 2] ∩ ℤ` has cardinality `n`;
for even `n`, `centeredRange n = [-n / 2, n / 2] ∩ ℤ = centeredRange (n + 1)`. -/
@[expose] def centeredRange (n : ℕ) : Finset ℤ :=
  Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)

/-- Definitional formula for `centeredRange`. -/
theorem centeredRange_def (n : ℕ) :
    centeredRange n = Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ) := rfl

/-- Membership characterization for `centeredRange`. -/
@[simp, grind =] theorem mem_centeredRange_iff {n : ℕ} {k : ℤ} :
    k ∈ centeredRange n ↔ -((n / 2 : ℕ) : ℤ) ≤ k ∧ k ≤ ((n / 2 : ℕ) : ℤ) := by simp [centeredRange]

/-- Doubled membership characterization for `centeredRange` when `n` is odd. -/
theorem mem_centeredRange_iff_of_odd {n : ℕ} {k : ℤ} (hn : Odd n) :
    k ∈ centeredRange n ↔ -((n : ℤ) - 1) ≤ 2 * k ∧ 2 * k ≤ (n : ℤ) - 1 := by
  rw [mem_centeredRange_iff]; obtain ⟨m, rfl⟩ := hn; omega

/-- Absolute-value membership characterization for `centeredRange` when `n` is
odd. -/
theorem mem_centeredRange_iff_abs_of_odd {n : ℕ} {k : ℤ} (hn : Odd n) :
    k ∈ centeredRange n ↔ |2 * k| ≤ (n : ℤ) - 1 := by rw [mem_centeredRange_iff_of_odd hn, abs_le]

/-- Cardinality of `centeredRange n`. -/
theorem card_centeredRange (n : ℕ) : (centeredRange n).card = 2 * (n / 2) + 1 := by
  rw [centeredRange, Int.card_Icc]; omega

/-- Cardinality of `centeredRange n` when `n` is odd. -/
theorem card_centeredRange_of_odd {n : ℕ} (hn : Odd n) : (centeredRange n).card = n := by
  rw [card_centeredRange]; obtain ⟨m, rfl⟩ := hn; omega

/-- For even `n`, `[n]_c = [n + 1]_c`. -/
theorem centeredRange_even_eq_succ {n : ℕ} (hn : Even n) :
    centeredRange n = centeredRange (n + 1) := by
  obtain ⟨m, rfl⟩ := hn; ext k; simp [centeredRange]; omega

/-- Zero belongs to `centeredRange n` for every `n`. -/
theorem zero_mem_centeredRange (n : ℕ) : (0 : ℤ) ∈ centeredRange n := by
  rw [mem_centeredRange_iff]; omega

/-- Every `centeredRange n` is nonempty. -/
theorem centeredRange_nonempty (n : ℕ) : (centeredRange n).Nonempty := ⟨0, zero_mem_centeredRange n⟩

/-- Symmetry of `centeredRange n` under negation. -/
theorem neg_mem_centeredRange_iff {n : ℕ} {k : ℤ} : -k ∈ centeredRange n ↔ k ∈ centeredRange n := by
  rw [mem_centeredRange_iff, mem_centeredRange_iff]; omega

/-- Monotonicity of `centeredRange` in `n`. -/
theorem centeredRange_mono {m n : ℕ} (hmn : m ≤ n) : centeredRange m ⊆ centeredRange n := by
  intro k hk; rw [mem_centeredRange_iff] at hk ⊢; omega

/-- Sum of elements in `[r]_c` and `[s]_c` lies in `[d]_c` for odd `r, s, d` with `r + s < d`. -/
theorem add_mem_centeredRange_of_odd {r s d : ℕ} {m n : ℤ} (hr : Odd r) (hs : Odd s) (hd : Odd d)
    (hrs : r + s < d) (hm : m ∈ centeredRange r) (hn : n ∈ centeredRange s) :
    m + n ∈ centeredRange d := by
  rw [mem_centeredRange_iff_of_odd hr] at hm; rw [mem_centeredRange_iff_of_odd hs] at hn
  rw [mem_centeredRange_iff_of_odd hd]; omega

/-- Difference of two elements in `[s]_c` lies in `[2 * s - 1]_c` when `s` is odd. -/
theorem sub_mem_centeredRange_of_mem {s : ℕ} {m n : ℤ} (hs : Odd s)
    (hm : m ∈ centeredRange s) (hn : n ∈ centeredRange s) :
    m - n ∈ centeredRange (2 * s - 1) := by
  have h2s : Odd (2 * s - 1) := by obtain ⟨k, rfl⟩ := hs; exact ⟨2 * k, by omega⟩
  rw [mem_centeredRange_iff_of_odd hs] at hm hn; rw [mem_centeredRange_iff_of_odd h2s]; omega

/-- Difference of two elements in `[s]_c` lies in `[2 * s + 1]_c` for any `s`. -/
theorem sub_mem_centeredRange {s : ℕ} {m n : ℤ} (hm : m ∈ centeredRange s)
    (hn : n ∈ centeredRange s) : m - n ∈ centeredRange (2 * s + 1) := by
  rw [mem_centeredRange_iff] at hm hn ⊢; omega

/-- Subsampling index inclusion: if `K ∣ d` and `k ∈ [K]_c`, then `k * (d / K) ∈ [d]_c`. -/
theorem mul_div_mem_centeredRange {d K : ℕ} {k : ℤ} (hK : K ∣ d) (hk : k ∈ centeredRange K) :
    k * ((d / K : ℕ) : ℤ) ∈ centeredRange d := by
  rw [mem_centeredRange_iff] at hk ⊢; set q : ℕ := d / K
  have hmul : K * q = d := Nat.mul_div_cancel' hK
  have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hbound : (K / 2 : ℕ) * q ≤ d / 2 := by
    have h1 : 2 * ((K / 2) * q) ≤ K * q := by nlinarith [show 2 * (K / 2) ≤ K by omega]
    rw [hmul] at h1; omega
  have hbound_z : ((K / 2 : ℕ) : ℤ) * (q : ℤ) ≤ ((d / 2 : ℕ) : ℤ) := by exact_mod_cast hbound
  exact ⟨by nlinarith, by nlinarith⟩

end CenteredRange

/-! ### 2. Centered Residues Modulo `d` -/

section ModCentered

/-- Unique representative of `k mod d` in the centered range `[d]_c` (for odd `d`). -/
@[expose] def modCentered (d : ℕ) (k : ℤ) : ℤ :=
  (k + ((d / 2 : ℕ) : ℤ)) % (d : ℤ) - ((d / 2 : ℕ) : ℤ)

/-- Definitional formula for `modCentered`. -/
theorem modCentered_def (d : ℕ) (k : ℤ) :
    modCentered d k = (k + ((d / 2 : ℕ) : ℤ)) % (d : ℤ) - ((d / 2 : ℕ) : ℤ) := rfl

/-- For `0 < d`, `modCentered d k` belongs to `centeredRange d`. -/
theorem modCentered_mem {d : ℕ} (hd : 0 < d) (k : ℤ) : modCentered d k ∈ centeredRange d := by
  rw [modCentered_def, mem_centeredRange_iff]
  have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have h0 := Int.emod_nonneg (k + ((d / 2 : ℕ) : ℤ)) hd_pos.ne'
  have h1 := Int.emod_lt_of_pos (k + ((d / 2 : ℕ) : ℤ)) hd_pos; omega

/-- `modCentered d k` is congruent to `k` modulo `d`. -/
theorem modCentered_modeq (d : ℕ) (k : ℤ) : modCentered d k ≡ k [ZMOD (d : ℤ)] := by
  rw [modCentered_def, Int.ModEq]
  have h := Int.emod_emod (k + ((d / 2 : ℕ) : ℤ)) (d : ℤ)
  rw [Int.sub_emod, h, ← Int.sub_emod, add_sub_cancel_right]

/-- For odd `d`, `modCentered d` acts as the identity on `centeredRange d`. -/
theorem modCentered_eq_self {d : ℕ} (hd : Odd d) {k : ℤ} (hk : k ∈ centeredRange d) :
    modCentered d k = k := by
  rw [modCentered_def]; rw [mem_centeredRange_iff] at hk; obtain ⟨m, rfl⟩ := hd
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv] at hk ⊢
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private lemma eq_zero_of_dvd_of_abs_lt {d : ℕ} {x : ℤ} (hdiv : (d : ℤ) ∣ x)
    (hlt : |x| < (d : ℤ)) : x = 0 := by
  obtain ⟨q, hq⟩ := hdiv
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [hq]
  · have hge : (d : ℤ) ≤ |(d : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
      nlinarith [Int.natCast_nonneg d, Int.one_le_abs hq0]
    rw [← hq] at hge; linarith

/-- For odd `d` and `a ∈ [d]_c`, `modCentered d k = a` if and only if `k ≡ a [ZMOD d]`. -/
theorem modCentered_eq_iff_modeq {d : ℕ} (hd : Odd d) {a : ℤ} (ha : a ∈ centeredRange d) (k : ℤ) :
    modCentered d k = a ↔ k ≡ a [ZMOD (d : ℤ)] := by
  refine ⟨fun h ↦ h ▸ (modCentered_modeq d k).symm, fun h ↦ ?_⟩
  have hmem := modCentered_mem hd.pos k
  have hmod := Int.modEq_iff_dvd.mp ((modCentered_modeq d k).trans h)
  rw [mem_centeredRange_iff_of_odd hd] at hmem ha
  have hlt : |a - modCentered d k| < (d : ℤ) := by rw [abs_lt]; omega
  linarith [eq_zero_of_dvd_of_abs_lt hmod hlt]

/-- Modular addition invariance on the left for `modCentered`. -/
theorem modCentered_add_left (d : ℕ) (a b : ℤ) :
    modCentered d (modCentered d a + b) = modCentered d (a + b) := by
  simp only [modCentered_def]; rw [sub_add_eq_add_sub, sub_add_cancel]; congr 1
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hmod : (a + ((d / 2 : ℕ) : ℤ)) % (d : ℤ) + b - (a + b + ((d / 2 : ℕ) : ℤ)) =
      (a + ((d / 2 : ℕ) : ℤ)) % (d : ℤ) - (a + ((d / 2 : ℕ) : ℤ)) := by ring
  rw [hmod, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_emod]

/-- Modular addition invariance on the right for `modCentered`. -/
theorem modCentered_add_right (d : ℕ) (a b : ℤ) :
    modCentered d (a + modCentered d b) = modCentered d (a + b) := by
  rw [add_comm a (modCentered d b), modCentered_add_left, add_comm]

/-- Idempotence of `modCentered`. -/
@[simp]
theorem modCentered_modCentered (d : ℕ) (k : ℤ) :
    modCentered d (modCentered d k) = modCentered d k := by simpa using modCentered_add_left d k 0

/-- Negation of `k ∈ [d]_c` is fixed by `modCentered d` for odd `d`. -/
theorem modCentered_neg_eq {d : ℕ} (hd : Odd d) {k : ℤ} (hk : k ∈ centeredRange d) :
    modCentered d (-k) = -k :=
  modCentered_eq_self hd (neg_mem_centeredRange_iff.mpr hk)

/-- For odd `d`, shifting by `ℓ` modulo `d` is a bijection on `centeredRange d`. -/
theorem bijOn_modCentered_add {d : ℕ} (hd : Odd d) (ℓ : ℤ) :
    Set.BijOn (fun p ↦ modCentered d (p + ℓ)) (centeredRange d) (centeredRange d) := by
  refine ⟨fun p _ ↦ modCentered_mem hd.pos _, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ h; dsimp only at h
    have h12 : p₁ + ℓ ≡ p₂ + ℓ [ZMOD (d : ℤ)] :=
      (modCentered_modeq d _).symm.trans (h ▸ modCentered_modeq d _)
    have hp : p₁ ≡ p₂ [ZMOD (d : ℤ)] := by simpa using h12.sub_right ℓ
    exact ((modCentered_eq_iff_modeq hd (by simpa using hp₂) p₁).mpr hp).symm.trans
      (modCentered_eq_self hd (by simpa using hp₁)) |>.symm
  · intro q hq; refine ⟨modCentered d (q - ℓ), modCentered_mem hd.pos _, ?_⟩
    dsimp only; rw [modCentered_add_left, sub_add_cancel]
    exact modCentered_eq_self hd (by simpa using hq)

/-- Reindexing a sum over `centeredRange d` by a modular shift `p ↦ modCentered d (p + ℓ)`. -/
theorem sum_centeredRange_modCentered_add {E : Type*} [AddCommMonoid E] {d : ℕ} (hd : Odd d)
    (ℓ : ℤ) (g : ℤ → E) :
    ∑ p ∈ centeredRange d, g (modCentered d (p + ℓ)) = ∑ p ∈ centeredRange d, g p :=
  Finset.sum_bij' (fun p _ ↦ modCentered d (p + ℓ)) (fun q _ ↦ modCentered d (q - ℓ))
    (fun _ _ ↦ modCentered_mem hd.pos _) (fun _ _ ↦ modCentered_mem hd.pos _)
    (fun p hp ↦ by
      rw [sub_eq_add_neg, modCentered_add_left, ← sub_eq_add_neg, add_sub_cancel_right]
      exact modCentered_eq_self hd hp)
    (fun q hq ↦ by rw [modCentered_add_left, sub_add_cancel]; exact modCentered_eq_self hd hq)
    (fun _ _ ↦ rfl)

/-- Periodicity of `exp (-2π i j k / d)` under `modCentered d`. -/
theorem cexp_neg_two_pi_I_mul_modCentered_div (d : ℕ) (j k : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * j * modCentered d k / d) =
      Complex.exp (-2 * Real.pi * Complex.I * j * k / d) := by
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (modCentered_modeq d k).symm
    have hq' : (modCentered d k : ℂ) = (k : ℂ) + (d : ℂ) * (q : ℂ) := by
      exact_mod_cast (by linarith : modCentered d k = k + (d : ℤ) * q)
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [hq']
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((k : ℂ) + (d : ℂ) * (q : ℂ)) /
        (d : ℂ) = -2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ) +
        ((-j * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity of `exp (2π i j k / d)` under `modCentered d`. -/
theorem cexp_two_pi_I_mul_modCentered_div (d : ℕ) (j k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * j * modCentered d k / d) =
      Complex.exp (2 * Real.pi * Complex.I * j * k / d) := by
  simpa using cexp_neg_two_pi_I_mul_modCentered_div d (-j) k

end ModCentered

/-! ### 3. Circular Shifts and Centered Discrete Fourier Transform -/

section DiscreteFourier

/-- Circular shift operator `(S_ℓ u)_p = u (modCentered d (p + ℓ))` on `ℤ → ℂ`. -/
@[expose] def circShift (d : ℕ) (ℓ : ℤ) (u : ℤ → ℂ) (p : ℤ) : ℂ :=
  u (modCentered d (p + ℓ))

/-- Definitional formula for `circShift`. -/
theorem circShift_def (d : ℕ) (ℓ : ℤ) (u : ℤ → ℂ) :
    circShift d ℓ u = fun p ↦ u (modCentered d (p + ℓ)) := rfl

/-- Pointwise evaluation formula for `circShift`. -/
@[simp, grind =]
theorem circShift_apply (d : ℕ) (ℓ : ℤ) (u : ℤ → ℂ) (p : ℤ) :
    circShift d ℓ u p = u (modCentered d (p + ℓ)) := rfl

/-- Zero circular shift acts as the identity on `[d]_c` for odd `d`. -/
theorem circShift_zero {d : ℕ} (hd : Odd d) (u : ℤ → ℂ) {p : ℤ} (hp : p ∈ centeredRange d) :
    circShift d 0 u p = u p := by simp [modCentered_eq_self hd hp]

/-- Composition law for circular shifts: `S_{ℓ₁} (S_{ℓ₂} u) = S_{ℓ₁ + ℓ₂} u`. -/
theorem circShift_add (d : ℕ) (ℓ₁ ℓ₂ : ℤ) (u : ℤ → ℂ) :
    circShift d ℓ₁ (circShift d ℓ₂ u) = circShift d (ℓ₁ + ℓ₂) u := by
  funext p; simp only [circShift_apply]; rw [modCentered_add_left, add_assoc]

/-- Circular shift preserves the discrete `ℓ²` norm on `[d]_c` for odd `d`. -/
theorem sum_norm_sq_circShift {d : ℕ} (hd : Odd d) (ℓ : ℤ) (u : ℤ → ℂ) :
    ∑ p ∈ centeredRange d, ‖circShift d ℓ u p‖ ^ 2 = ∑ p ∈ centeredRange d, ‖u p‖ ^ 2 := by
  simpa only [circShift_apply] using sum_centeredRange_modCentered_add hd ℓ (fun q ↦ ‖u q‖ ^ 2)

/-- Orthogonality of centered discrete complex exponentials `exp (2π i m k / d)` for odd `d`. -/
theorem sum_centeredRange_cexp_eq_ite {d : ℕ} (hd : Odd d) (m : ℤ) :
    ∑ k ∈ centeredRange d, Complex.exp (2 * Real.pi * Complex.I * m * k / d) =
      if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hterm : ∀ k : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((d : ℂ) * (q : ℂ)) * (k : ℂ) / (d : ℂ)) = 1 := fun k ↦ by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (q : ℂ)) * (k : ℂ) / (d : ℂ) =
          ((q * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    push_cast; simp_rw [hterm]; simp [card_centeredRange_of_odd hd]
  · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / d)
    have hζ_ne_zero : ζ ≠ 0 := Complex.exp_ne_zero _
    have hζ_ne : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨n, hn⟩ := h1
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : (m : ℂ) = (d : ℂ) * (n : ℂ) := by
        have h'' : (m : ℂ) / (d : ℂ) = (n : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hn)
        exact ((div_eq_iff hd_ne).mp h'').trans (mul_comm _ _)
      exact hdiv ⟨n, by exact_mod_cast hm_eq⟩
    obtain ⟨a, ha⟩ := hd
    have hdiv2 : d / 2 = a := by omega
    have hbij : ∑ k ∈ centeredRange d, Complex.exp (2 * Real.pi * Complex.I * m * k / d) =
        ∑ i ∈ Finset.range d, ζ ^ (-(a : ℤ) + (i : ℤ)) := by
      refine Finset.sum_bij' (fun k _ ↦ (k + (a : ℤ)).toNat)
        (fun i _ ↦ -(a : ℤ) + (i : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_centeredRange_iff, hdiv2] at hk; rw [Finset.mem_range]; omega
      · intro i hi; rw [Finset.mem_range] at hi; rw [mem_centeredRange_iff, hdiv2]; omega
      · intro k hk; rw [mem_centeredRange_iff, hdiv2] at hk; omega
      · intro i _; omega
      · intro k hk; rw [mem_centeredRange_iff, hdiv2] at hk
        have hk_eq : (k : ℤ) = -(a : ℤ) + ((k + (a : ℤ)).toNat : ℤ) := by omega
        rw [← hk_eq, ← Complex.exp_int_mul]; congr 1; ring
    have hpow : ∀ i : ℕ, ζ ^ (-(a : ℤ) + (i : ℤ)) = ζ ^ (-(a : ℤ)) * ζ ^ i := fun i ↦ by
      rw [zpow_add₀ hζ_ne_zero, zpow_natCast]
    have hζd : ζ ^ d = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (d : ℂ)) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hbij]
    simp_rw [hpow, ← Finset.mul_sum, geom_sum_eq hζ_ne, hζd, sub_self, zero_div, mul_zero]

/-- Negated orthogonality sum for centered discrete complex exponentials. -/
theorem sum_centeredRange_cexp_neg_eq_ite {d : ℕ} (hd : Odd d) (m : ℤ) :
    ∑ k ∈ centeredRange d, Complex.exp (-2 * Real.pi * Complex.I * m * k / d) =
      if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  simpa [dvd_neg] using sum_centeredRange_cexp_eq_ite hd (-m)

/-- Centered discrete Fourier matrix `(F_d)_{j,k} = (1 / d) exp (-2π i j k / d)`. -/
@[expose] noncomputable def fourierMatrix (d : ℕ) : Matrix (centeredRange d) (centeredRange d) ℂ :=
  Matrix.of fun (j k : centeredRange d) ↦
    (d : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (j.1 : ℤ) * (k.1 : ℤ) / d)

/-- Definitional formula for `fourierMatrix`. -/
theorem fourierMatrix_def (d : ℕ) :
    fourierMatrix d = Matrix.of fun (j k : centeredRange d) ↦
      (d : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (j.1 : ℤ) * (k.1 : ℤ) / d) := rfl

/-- Pointwise entry formula for `fourierMatrix`. -/
@[simp, grind =]
theorem fourierMatrix_apply (d : ℕ) (j k : centeredRange d) :
    fourierMatrix d j k =
      (d : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (j.1 : ℤ) * (k.1 : ℤ) / d) := rfl

private lemma star_cexp_neg_two_pi_I_mul_div (d : ℕ) (j k : ℤ) :
    star (Complex.exp (-2 * Real.pi * Complex.I * j * k / d)) =
      Complex.exp (2 * Real.pi * Complex.I * j * k / d) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]; ring

private lemma dvd_sub_iff_eq_of_mem_centeredRange {d : ℕ} (hd : Odd d) {i j : centeredRange d} :
    (d : ℤ) ∣ ((j : ℤ) - (i : ℤ)) ↔ i = j := by
  have hi := (mem_centeredRange_iff_of_odd hd).mp i.2
  have hj := (mem_centeredRange_iff_of_odd hd).mp j.2
  refine ⟨fun hdiv ↦ Subtype.ext ?_, by rintro rfl; simp⟩
  have hlt : |(j : ℤ) - (i : ℤ)| < (d : ℤ) := by rw [abs_lt]; omega
  linarith [eq_zero_of_dvd_of_abs_lt hdiv hlt]

private lemma dvd_sub_iff_eq_int {d : ℕ} (hd : Odd d) {i j : ℤ}
    (hi : i ∈ centeredRange d) (hj : j ∈ centeredRange d) : (d : ℤ) ∣ (j - i) ↔ j = i := by
  simpa [Subtype.ext_iff, eq_comm] using
    dvd_sub_iff_eq_of_mem_centeredRange hd (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)

/-- For odd `d`, the rescaled Fourier matrix `√d • F_d` is unitary. -/
theorem sqrt_mul_fourierMatrix_mem_unitaryGroup {d : ℕ} (hd : Odd d) :
    ((Real.sqrt d : ℂ) • fourierMatrix d) ∈ Matrix.unitaryGroup (centeredRange d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have hsq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : centeredRange d,
      (((Real.sqrt d : ℂ) • fourierMatrix d) i k) *
        (star ((Real.sqrt d : ℂ) • fourierMatrix d)) k j =
      (d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (j.1 - i.1) * k.1 / d) := fun k ↦ by
    simp only [Matrix.star_apply, Matrix.smul_apply, smul_eq_mul, fourierMatrix_apply]
    rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, map_inv₀, map_natCast,
      ← Complex.star_def, star_cexp_neg_two_pi_I_mul_div]
    calc _ = ((Real.sqrt d : ℂ) * (Real.sqrt d : ℂ)) * (d : ℂ)⁻¹ * (d : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℤ) * (k.1 : ℤ) / d) *
          Complex.exp (-2 * Real.pi * Complex.I * (i.1 : ℤ) * (k.1 : ℤ) / d)) := by ring
      _ = (d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (j.1 - i.1) * k.1 / d) := by
          rw [hsq, mul_inv_cancel₀ hd_ne, one_mul, ← Complex.exp_add]; congr 2; ring
  have hsum : (∑ k : centeredRange d,
      (((Real.sqrt d : ℂ) • fourierMatrix d) i k) *
        (star ((Real.sqrt d : ℂ) • fourierMatrix d)) k j) =
      (d : ℂ)⁻¹ * ∑ k ∈ centeredRange d,
        Complex.exp (2 * Real.pi * Complex.I * (j.1 - i.1) * k / d) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]; congr 1
    exact Finset.sum_coe_sort (centeredRange d)
      (fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (j.1 - i.1) * k / d))
  rw [hsum, ← Int.cast_sub, sum_centeredRange_cexp_eq_ite hd]
  simp only [dvd_sub_iff_eq_of_mem_centeredRange hd]
  split_ifs <;> simp [inv_mul_cancel₀ hd_ne]

private lemma star_sqrt_smul_fourierMatrix (d : ℕ) :
    star ((Real.sqrt d : ℂ) • fourierMatrix d) = (Real.sqrt d : ℂ) • (fourierMatrix d)ᴴ := by
  ext i j; simp [Matrix.star_apply]

/-- Product `(F_d)ᴴ * F_d = d⁻¹ • 1` for odd `d`. -/
theorem fourierMatrix_conjTranspose_mul_self {d : ℕ} (hd : Odd d) :
    (fourierMatrix d)ᴴ * fourierMatrix d =
      ((d : ℂ)⁻¹) • (1 : Matrix (centeredRange d) (centeredRange d) ℂ) := by
  have hU := (Matrix.mem_unitaryGroup_iff').mp (sqrt_mul_fourierMatrix_mem_unitaryGroup hd)
  have hsq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  rw [star_sqrt_smul_fourierMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq] at hU
  calc (fourierMatrix d)ᴴ * fourierMatrix d
      = ((d : ℂ)⁻¹) • ((d : ℂ) • ((fourierMatrix d)ᴴ * fourierMatrix d)) := by
        rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
    _ = ((d : ℂ)⁻¹) • 1 := by rw [hU]

/-- Product `F_d * (F_d)ᴴ = d⁻¹ • 1` for odd `d`. -/
theorem fourierMatrix_mul_conjTranspose {d : ℕ} (hd : Odd d) :
    fourierMatrix d * (fourierMatrix d)ᴴ =
      ((d : ℂ)⁻¹) • (1 : Matrix (centeredRange d) (centeredRange d) ℂ) := by
  have hU := (Matrix.mem_unitaryGroup_iff).mp (sqrt_mul_fourierMatrix_mem_unitaryGroup hd)
  have hsq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  rw [star_sqrt_smul_fourierMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq] at hU
  calc fourierMatrix d * (fourierMatrix d)ᴴ
      = ((d : ℂ)⁻¹) • ((d : ℂ) • (fourierMatrix d * (fourierMatrix d)ᴴ)) := by
        rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
    _ = ((d : ℂ)⁻¹) • 1 := by rw [hU]

/-- Centered discrete Fourier transform
`(F_d u)_j = (1 / d) ∑_{k ∈ [d]_c} u_k exp(-2π i j k / d)`. -/
@[expose] noncomputable def dftVec (d : ℕ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  (d : ℂ)⁻¹ * ∑ k ∈ centeredRange d, u k * Complex.exp (-2 * Real.pi * Complex.I * j * k / d)

/-- Definitional formula for `dftVec`. -/
theorem dftVec_def (d : ℕ) (u : ℤ → ℂ) : dftVec d u = fun (j : ℤ) ↦
    (d : ℂ)⁻¹ * ∑ k ∈ centeredRange d, u k * Complex.exp (-2 * Real.pi * Complex.I * j * k / d) :=
  rfl

/-- Pointwise evaluation formula for `dftVec`. -/
theorem dftVec_apply (d : ℕ) (u : ℤ → ℂ) (j : ℤ) : dftVec d u j =
    (d : ℂ)⁻¹ * ∑ k ∈ centeredRange d, u k * Complex.exp (-2 * Real.pi * Complex.I * j * k / d) :=
  rfl

/-- Matrix-vector multiplication by `fourierMatrix d` agrees with `dftVec d` on `[d]_c`. -/
theorem fourierMatrix_mulVec (d : ℕ) (u : ℤ → ℂ) (j : centeredRange d) :
    (fourierMatrix d *ᵥ fun k : centeredRange d ↦ u k) j = dftVec d u j := by
  rw [Matrix.mulVec, dftVec_apply, Finset.mul_sum]
  rw [← Finset.sum_coe_sort (centeredRange d)
    (fun k ↦ (d : ℂ)⁻¹ * (u k * Complex.exp (-2 * Real.pi * Complex.I * (j : ℤ) * k / d)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [fourierMatrix_apply]; ring

/-- Centered inverse discrete Fourier transform
`(F_d⁻¹ u)_k = ∑_{j ∈ [d]_c} u_j exp(2π i j k / d)`. -/
@[expose] noncomputable def idftVec (d : ℕ) (u : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ j ∈ centeredRange d, u j * Complex.exp (2 * Real.pi * Complex.I * j * k / d)

/-- Definitional formula for `idftVec`. -/
theorem idftVec_def (d : ℕ) (u : ℤ → ℂ) : idftVec d u = fun (k : ℤ) ↦
    ∑ j ∈ centeredRange d, u j * Complex.exp (2 * Real.pi * Complex.I * j * k / d) := rfl

/-- Pointwise evaluation formula for `idftVec`. -/
theorem idftVec_apply (d : ℕ) (u : ℤ → ℂ) (k : ℤ) : idftVec d u k =
    ∑ j ∈ centeredRange d, u j * Complex.exp (2 * Real.pi * Complex.I * j * k / d) := rfl

/-- Left inverse property of `dftVec` and `idftVec` on `[d]_c` for odd `d`. -/
theorem dftVec_idftVec {d : ℕ} (hd : Odd d) (u : ℤ → ℂ) {k : ℤ} (hk : k ∈ centeredRange d) :
    dftVec d (idftVec d u) k = u k := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'; rw [dftVec_apply]
  have hswap : (d : ℂ)⁻¹ * ∑ p ∈ centeredRange d,
      idftVec d u p * Complex.exp (-2 * Real.pi * Complex.I * k * p / d) =
      ∑ j ∈ centeredRange d, (d : ℂ)⁻¹ * (u j * ∑ p ∈ centeredRange d,
        Complex.exp (2 * Real.pi * Complex.I * (j - k : ℤ) * p / d)) := by
    simp_rw [idftVec_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_assoc (u j), ← Complex.exp_add]; congr 3; push_cast; ring
  rw [hswap]
  have hsum : ∀ j ∈ centeredRange d, (d : ℂ)⁻¹ * (u j * ∑ p ∈ centeredRange d,
        Complex.exp (2 * Real.pi * Complex.I * (j - k : ℤ) * p / d)) =
      if j = k then u k else 0 := fun j hj ↦ by
    rw [sum_centeredRange_cexp_eq_ite hd]; simp only [dvd_sub_iff_eq_int hd hk hj]
    split_ifs with hjk
    · rw [hjk, mul_left_comm, inv_mul_cancel₀ hd_ne, mul_one]
    · simp
  rw [Finset.sum_congr rfl hsum]; simp [hk]

/-- Right inverse property of `dftVec` and `idftVec` on `[d]_c` for odd `d`. -/
theorem idftVec_dftVec {d : ℕ} (hd : Odd d) (u : ℤ → ℂ) {k : ℤ} (hk : k ∈ centeredRange d) :
    idftVec d (dftVec d u) k = u k := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'; rw [idftVec_apply]
  have hswap : ∑ j ∈ centeredRange d,
      dftVec d u j * Complex.exp (2 * Real.pi * Complex.I * j * k / d) =
      ∑ p ∈ centeredRange d, u p * (d : ℂ)⁻¹ * ∑ j ∈ centeredRange d,
        Complex.exp (2 * Real.pi * Complex.I * (k - p : ℤ) * j / d) := by
    simp_rw [dftVec_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    calc _ = u p * (d : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * j * k / d) *
          Complex.exp (-2 * Real.pi * Complex.I * j * p / d)) := by ring
      _ = u p * (d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (k - p : ℤ) * j / d) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hswap]
  have hsum : ∀ p ∈ centeredRange d, u p * (d : ℂ)⁻¹ * ∑ j ∈ centeredRange d,
        Complex.exp (2 * Real.pi * Complex.I * (k - p : ℤ) * j / d) =
      if p = k then (d : ℂ) * (d : ℂ)⁻¹ * u k else 0 := fun p hp ↦ by
    rw [sum_centeredRange_cexp_eq_ite hd]; simp only [dvd_sub_iff_eq_int hd hp hk, eq_comm (a := k)]
    split_ifs with hpk <;> simp [hpk]; ring
  rw [Finset.sum_congr rfl hsum]
  simp only [Finset.sum_ite_eq', hk, ↓reduceIte]; rw [mul_inv_cancel₀ hd_ne, one_mul]

/-- Parseval–Plancherel identity for `dftVec`:
`∑_{j ∈ [d]_c} ‖(F_d u)_j‖² = d⁻¹ ∑_{p ∈ [d]_c} ‖u_p‖²`. -/
theorem sum_norm_sq_dftVec {d : ℕ} (hd : Odd d) (u : ℤ → ℂ) :
    ∑ j ∈ centeredRange d, ‖dftVec d u j‖ ^ 2 =
      (d : ℝ)⁻¹ * ∑ p ∈ centeredRange d, ‖u p‖ ^ 2 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  apply Complex.ofReal_injective; push_cast
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
    have h := congrArg Complex.ofReal (Complex.normSq_eq_norm_sq z)
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, ← Complex.star_def] at h; simpa using h.symm
  simp_rw [hnorm, dftVec_apply]
  have hstar : ∀ j : ℤ,
      star ((d : ℂ)⁻¹ * ∑ p ∈ centeredRange d,
        u p * Complex.exp (-2 * Real.pi * Complex.I * j * p / d)) =
      (∑ p ∈ centeredRange d,
        star (u p) * Complex.exp (2 * Real.pi * Complex.I * j * p / d)) * (d : ℂ)⁻¹ := fun j ↦ by
    have hinv : star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by simp
    rw [star_mul, star_sum, hinv]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [star_mul', star_cexp_neg_two_pi_I_mul_div, mul_comm]
  simp_rw [hstar]
  have hterm : ∀ j ∈ centeredRange d,
      (d : ℂ)⁻¹ * (∑ k ∈ centeredRange d,
        u k * Complex.exp (-2 * Real.pi * Complex.I * j * k / d)) *
      ((∑ p ∈ centeredRange d,
        star (u p) * Complex.exp (2 * Real.pi * Complex.I * j * p / d)) * (d : ℂ)⁻¹) =
      (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * ∑ k ∈ centeredRange d, ∑ p ∈ centeredRange d,
        u k * star (u p) * Complex.exp (2 * Real.pi * Complex.I * (p - k) * j / d) := fun j _ ↦ by
    calc _ = (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * ((∑ k ∈ centeredRange d,
            u k * Complex.exp (-2 * Real.pi * Complex.I * j * k / d)) *
          (∑ p ∈ centeredRange d,
            star (u p) * Complex.exp (2 * Real.pi * Complex.I * j * p / d))) := by ring
      _ = (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * ∑ k ∈ centeredRange d, ∑ p ∈ centeredRange d,
            (u k * Complex.exp (-2 * Real.pi * Complex.I * j * k / d)) *
            (star (u p) * Complex.exp (2 * Real.pi * Complex.I * j * p / d)) := by
          rw [Finset.sum_mul_sum]
      _ = _ := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  have hinner : ∀ k ∈ centeredRange d, ∑ p ∈ centeredRange d, ∑ j ∈ centeredRange d,
        u k * star (u p) * Complex.exp (2 * Real.pi * Complex.I * (p - k) * j / d) =
      (d : ℂ) * (u k * star (u k)) := fun k hk ↦ by
    have hp : ∀ p ∈ centeredRange d, ∑ j ∈ centeredRange d,
          u k * star (u p) * Complex.exp (2 * Real.pi * Complex.I * (p - k) * j / d) =
        if p = k then (d : ℂ) * (u k * star (u k)) else 0 := fun p hp ↦ by
      rw [← Finset.mul_sum, ← Int.cast_sub, sum_centeredRange_cexp_eq_ite hd]
      simp only [dvd_sub_iff_eq_int hd hk hp]; split_ifs with hpk <;> simp [hpk, mul_comm]
    rw [Finset.sum_congr rfl hp]; simp [hk]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  calc _ = (d : ℂ)⁻¹ * ((d : ℂ)⁻¹ * (d : ℂ)) * ∑ x ∈ centeredRange d, u x * star (u x) := by ring
    _ = (d : ℂ)⁻¹ * ∑ x ∈ centeredRange d, u x * star (u x) := by
        rw [inv_mul_cancel₀ hd_ne, mul_one]

/-- Parseval–Plancherel identity for `idftVec`:
`∑_{k ∈ [d]_c} ‖(F_d⁻¹ u)_k‖² = d ∑_{j ∈ [d]_c} ‖u_j‖²`. -/
theorem sum_norm_sq_idftVec {d : ℕ} (hd : Odd d) (u : ℤ → ℂ) :
    ∑ k ∈ centeredRange d, ‖idftVec d u k‖ ^ 2 = (d : ℝ) * ∑ j ∈ centeredRange d, ‖u j‖ ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  have h := sum_norm_sq_dftVec hd (idftVec d u)
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [dftVec_idftVec hd u hj]] at h
  calc ∑ k ∈ centeredRange d, ‖idftVec d u k‖ ^ 2
      = (d : ℝ) * ((d : ℝ)⁻¹ * ∑ k ∈ centeredRange d, ‖idftVec d u k‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
    _ = (d : ℝ) * ∑ j ∈ centeredRange d, ‖u j‖ ^ 2 := by rw [← h]

/-- Shift-modulation identity for `dftVec`:
`(F_d (S_ℓ u))_j = exp(2π i j ℓ / d) * (F_d u)_j`. -/
theorem dftVec_circShift {d : ℕ} (hd : Odd d) (ℓ : ℤ) (u : ℤ → ℂ) (j : ℤ) :
    dftVec d (circShift d ℓ u) j =
      Complex.exp (2 * Real.pi * Complex.I * j * ℓ / d) * dftVec d u j := by
  rw [dftVec_apply, dftVec_apply, mul_left_comm]; congr 1
  calc ∑ k ∈ centeredRange d,
        circShift d ℓ u k * Complex.exp (-2 * Real.pi * Complex.I * j * k / d)
      = ∑ k ∈ centeredRange d, Complex.exp (2 * Real.pi * Complex.I * j * ℓ / d) *
          (u (modCentered d (k + ℓ)) *
            Complex.exp (-2 * Real.pi * Complex.I * j * modCentered d (k + ℓ) / d)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [circShift_apply, cexp_neg_two_pi_I_mul_modCentered_div, mul_left_comm,
          ← Complex.exp_add]; congr 2; push_cast; ring
    _ = Complex.exp (2 * Real.pi * Complex.I * j * ℓ / d) *
          ∑ q ∈ centeredRange d, u q * Complex.exp (-2 * Real.pi * Complex.I * j * q / d) := by
        rw [← Finset.mul_sum]; congr 1
        exact sum_centeredRange_modCentered_add hd ℓ
          (fun q ↦ u q * Complex.exp (-2 * Real.pi * Complex.I * j * q / d))

end DiscreteFourier

/-! ### 4. Matrix Norms, Subsampling, Hermitianization, and Banding -/

section MatrixNormsAndOps

section FrobeniusAndSup

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Frobenius norm `‖M‖_F = √(∑_{i,j} ‖M i j‖²)` on finite complex matrices. -/
@[expose] noncomputable def frobNorm (M : Matrix α β ℂ) : ℝ :=
  Real.sqrt (∑ i : α, ∑ j : β, ‖M i j‖ ^ 2)

/-- Definitional formula for `frobNorm`. -/
theorem frobNorm_def (M : Matrix α β ℂ) : frobNorm M = Real.sqrt (∑ i : α, ∑ j : β, ‖M i j‖ ^ 2) :=
  rfl

/-- Nonnegativity of `frobNorm`. -/
theorem frobNorm_nonneg (M : Matrix α β ℂ) : 0 ≤ frobNorm M := Real.sqrt_nonneg _

/-- Squared `frobNorm` equals the sum of squared entry norms. -/
theorem frobNorm_sq (M : Matrix α β ℂ) : frobNorm M ^ 2 = ∑ i : α, ∑ j : β, ‖M i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `frobNorm` of the zero matrix is zero. -/
@[simp] theorem frobNorm_zero : frobNorm (0 : Matrix α β ℂ) = 0 := by simp [frobNorm_def]

/-- Negation invariance of `frobNorm`. -/
@[simp] theorem frobNorm_neg (M : Matrix α β ℂ) :
    frobNorm (-M) = frobNorm M := by simp [frobNorm_def]

private lemma frobNorm_eq_matrixFrobNorm (M : Matrix α β ℂ) :
    frobNorm M = @Norm.norm (Matrix α β ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm M := by
  rw [frobNorm_def, @Matrix.frobenius_norm_def α β ℂ _ _ _ M, Real.sqrt_eq_rpow]; simp

/-- Triangle inequality for `frobNorm`. -/
theorem frobNorm_add_le (M N : Matrix α β ℂ) : frobNorm (M + N) ≤ frobNorm M + frobNorm N := by
  simpa only [frobNorm_eq_matrixFrobNorm] using
    @norm_add_le (Matrix α β ℂ)
      (Matrix.frobeniusSeminormedAddCommGroup (m := α) (n := β) (α := ℂ)).toSeminormedAddGroup
      M N

/-- Scalar homogeneity for `frobNorm`. -/
theorem frobNorm_smul (c : ℂ) (M : Matrix α β ℂ) : frobNorm (c • M) = ‖c‖ * frobNorm M := by
  rw [frobNorm_def, frobNorm_def]
  simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Transpose invariance of `frobNorm`. -/
@[simp] theorem frobNorm_transpose (M : Matrix α β ℂ) : frobNorm Mᵀ = frobNorm M := by
  rw [frobNorm_def, frobNorm_def, Finset.sum_comm]; simp_rw [Matrix.transpose_apply]

/-- Conjugate-transpose invariance of `frobNorm`. -/
@[simp] theorem frobNorm_conjTranspose (M : Matrix α β ℂ) : frobNorm Mᴴ = frobNorm M := by
  rw [frobNorm_def, frobNorm_def, Finset.sum_comm]
  simp_rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.norm_conj]

/-- Submultiplicativity of `frobNorm`. -/
theorem frobNorm_mul_le (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  simpa only [frobNorm_eq_matrixFrobNorm] using @Matrix.frobenius_norm_mul α β γ ℂ _ _ _ _ A B

private lemma ofReal_frobNorm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) : ((frobNorm B ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
  rw [frobNorm_sq]; push_cast
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
    have h := congrArg Complex.ofReal (Complex.normSq_eq_norm_sq z)
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def] at h; simpa using h.symm
  simp_rw [hnorm]; rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

/-- Left unitary invariance of `frobNorm`. -/
theorem frobNorm_mul_unitary_left [DecidableEq α] {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (M : Matrix α β ℂ) : frobNorm (U * M) = frobNorm M := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  apply Complex.ofReal_injective; rw [ofReal_frobNorm_sq_eq_trace, ofReal_frobNorm_sq_eq_trace]
  have hU' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U M, hU', Matrix.one_mul]

/-- Right unitary invariance of `frobNorm`. -/
theorem frobNorm_mul_unitary_right [DecidableEq β] (M : Matrix α β ℂ) {V : Matrix β β ℂ}
    (hV : V ∈ Matrix.unitaryGroup β ℂ) : frobNorm (M * V) = frobNorm M := by
  have hVstar : Vᴴ ∈ Matrix.unitaryGroup β ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hV
  calc frobNorm (M * V) = frobNorm ((M * V)ᴴ) := (frobNorm_conjTranspose _).symm
    _ = frobNorm (Vᴴ * Mᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = frobNorm Mᴴ := frobNorm_mul_unitary_left hVstar Mᴴ
    _ = frobNorm M := frobNorm_conjTranspose M

/-- Entrywise supremum norm `‖M‖_∞ = max_{i,j} ‖M i j‖` on finite complex matrices. -/
@[expose] noncomputable def entrySupNorm (M : Matrix α β ℂ) : ℝ :=
  (((Finset.univ : Finset (α × β)).sup fun p ↦ ‖M p.1 p.2‖₊ : NNReal) : ℝ)

/-- Definitional formula for `entrySupNorm`. -/
theorem entrySupNorm_def (M : Matrix α β ℂ) : entrySupNorm M =
    (((Finset.univ : Finset (α × β)).sup fun p ↦ ‖M p.1 p.2‖₊ : NNReal) : ℝ) := rfl

/-- Nonnegativity of `entrySupNorm`. -/
theorem entrySupNorm_nonneg (M : Matrix α β ℂ) : 0 ≤ entrySupNorm M := NNReal.coe_nonneg _

/-- Entrywise bound characterization of `entrySupNorm`. -/
theorem entrySupNorm_le_iff {M : Matrix α β ℂ} {r : ℝ} (hr : 0 ≤ r) :
    entrySupNorm M ≤ r ↔ ∀ i j, ‖M i j‖ ≤ r := by
  rw [entrySupNorm_def]; let r' : NNReal := ⟨r, hr⟩
  rw [show r = (r' : ℝ) from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ⟨i, j⟩ _ ↦ h i j⟩

/-- Each entry norm is bounded by `entrySupNorm`. -/
theorem norm_apply_le_entrySupNorm (M : Matrix α β ℂ) (i : α) (j : β) :
    ‖M i j‖ ≤ entrySupNorm M := (entrySupNorm_le_iff (entrySupNorm_nonneg M)).mp le_rfl i j

/-- Each entry norm is bounded by `frobNorm`. -/
theorem norm_apply_le_frobNorm (M : Matrix α β ℂ) (i : α) (j : β) : ‖M i j‖ ≤ frobNorm M := by
  have h1 : ‖M i j‖ ^ 2 ≤ ∑ k : β, ‖M i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ ‖M i k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ k : β, ‖M i k‖ ^ 2 ≤ frobNorm M ^ 2 := by
    rw [frobNorm_sq]; exact Finset.single_le_sum (f := fun a ↦ ∑ k : β, ‖M a k‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (M i j), frobNorm_nonneg M]

/-- Entrywise supremum norm is bounded by Frobenius norm. -/
theorem entrySupNorm_le_frobNorm (M : Matrix α β ℂ) : entrySupNorm M ≤ frobNorm M :=
  (entrySupNorm_le_iff (frobNorm_nonneg M)).mpr fun i j ↦ norm_apply_le_frobNorm M i j

/-- Frobenius norm is bounded by `√(|α| * |β|)` times entrywise supremum norm. -/
theorem frobNorm_le_sqrt_card_mul_entrySupNorm (M : Matrix α β ℂ) :
    frobNorm M ≤ Real.sqrt ((Fintype.card α * Fintype.card β : ℕ) : ℝ) * entrySupNorm M := by
  rw [frobNorm_def]
  have hsum : ∑ i : α, ∑ j : β, ‖M i j‖ ^ 2 ≤
      ((Fintype.card α * Fintype.card β : ℕ) : ℝ) * entrySupNorm M ^ 2 := by
    calc ∑ i : α, ∑ j : β, ‖M i j‖ ^ 2 ≤ ∑ _i : α, ∑ _j : β, entrySupNorm M ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have := norm_apply_le_entrySupNorm M i j
            nlinarith [norm_nonneg (M i j), entrySupNorm_nonneg M]
      _ = ((Fintype.card α * Fintype.card β : ℕ) : ℝ) * entrySupNorm M ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc Real.sqrt (∑ i : α, ∑ j : β, ‖M i j‖ ^ 2)
      ≤ Real.sqrt (((Fintype.card α * Fintype.card β : ℕ) : ℝ) * entrySupNorm M ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((Fintype.card α * Fintype.card β : ℕ) : ℝ) * entrySupNorm M := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (entrySupNorm_nonneg M)]

/-- `entrySupNorm` of the zero matrix is zero. -/
@[simp] theorem entrySupNorm_zero :
    entrySupNorm (0 : Matrix α β ℂ) = 0 := by simp [entrySupNorm_def]

/-- Negation invariance of `entrySupNorm`. -/
@[simp] theorem entrySupNorm_neg (M : Matrix α β ℂ) : entrySupNorm (-M) = entrySupNorm M := by
  simp [entrySupNorm_def]

/-- Triangle inequality for `entrySupNorm`. -/
theorem entrySupNorm_add_le (M N : Matrix α β ℂ) :
    entrySupNorm (M + N) ≤ entrySupNorm M + entrySupNorm N := by
  rw [entrySupNorm_le_iff (add_nonneg (entrySupNorm_nonneg M) (entrySupNorm_nonneg N))]
  exact fun i j ↦ (norm_add_le _ _).trans
    (add_le_add (norm_apply_le_entrySupNorm M i j) (norm_apply_le_entrySupNorm N i j))

/-- Scalar homogeneity for `entrySupNorm`. -/
theorem entrySupNorm_smul (c : ℂ) (M : Matrix α β ℂ) :
    entrySupNorm (c • M) = ‖c‖ * entrySupNorm M := by
  apply le_antisymm
  · rw [entrySupNorm_le_iff (mul_nonneg (norm_nonneg c) (entrySupNorm_nonneg M))]
    exact fun i j ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_entrySupNorm M i j) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos, entrySupNorm_le_iff (div_nonneg (entrySupNorm_nonneg _) hcpos.le)]
      exact fun i j ↦ by
        rw [le_div_iff₀' hcpos, ← norm_mul]; exact norm_apply_le_entrySupNorm (c • M) i j

/-- Transpose invariance of `entrySupNorm`. -/
@[simp]
theorem entrySupNorm_transpose (M : Matrix α β ℂ) : entrySupNorm Mᵀ = entrySupNorm M :=
  le_antisymm ((entrySupNorm_le_iff (entrySupNorm_nonneg M)).mpr fun i j ↦
    norm_apply_le_entrySupNorm M j i) ((entrySupNorm_le_iff (entrySupNorm_nonneg Mᵀ)).mpr fun i j ↦
    norm_apply_le_entrySupNorm Mᵀ j i)

/-- Conjugate-transpose invariance of `entrySupNorm`. -/
@[simp]
theorem entrySupNorm_conjTranspose (M : Matrix α β ℂ) : entrySupNorm Mᴴ = entrySupNorm M :=
  le_antisymm ((entrySupNorm_le_iff (entrySupNorm_nonneg M)).mpr fun i j ↦ by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using norm_apply_le_entrySupNorm M j i)
    ((entrySupNorm_le_iff (entrySupNorm_nonneg Mᴴ)).mpr fun i j ↦ by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using norm_apply_le_entrySupNorm Mᴴ j i)

end FrobeniusAndSup

section Subsampling

/-- Subsampled `K × L` matrix `M_{K,L}` with `(M_{K,L})_{k,ℓ} = M_{k(d/K), ℓ(d/L)}`. -/
@[expose] def subsampleMatrix {d K L : ℕ} (hK : K ∣ d) (hL : L ∣ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    Matrix (centeredRange K) (centeredRange L) ℂ :=
  Matrix.of fun k ℓ ↦ M ⟨k.1 * ((d / K : ℕ) : ℤ), mul_div_mem_centeredRange hK k.2⟩
    ⟨ℓ.1 * ((d / L : ℕ) : ℤ), mul_div_mem_centeredRange hL ℓ.2⟩

/-- Definitional formula for `subsampleMatrix`. -/
theorem subsampleMatrix_def {d K L : ℕ} (hK : K ∣ d) (hL : L ∣ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    subsampleMatrix hK hL M = Matrix.of fun k ℓ ↦
      M ⟨k.1 * ((d / K : ℕ) : ℤ), mul_div_mem_centeredRange hK k.2⟩
        ⟨ℓ.1 * ((d / L : ℕ) : ℤ), mul_div_mem_centeredRange hL ℓ.2⟩ := rfl

/-- Pointwise entry formula for `subsampleMatrix`. -/
@[simp, grind =]
theorem subsampleMatrix_apply {d K L : ℕ} (hK : K ∣ d) (hL : L ∣ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ)
    (k : centeredRange K) (ℓ : centeredRange L) :
    subsampleMatrix hK hL M k ℓ = M ⟨k.1 * ((d / K : ℕ) : ℤ), mul_div_mem_centeredRange hK k.2⟩
      ⟨ℓ.1 * ((d / L : ℕ) : ℤ), mul_div_mem_centeredRange hL ℓ.2⟩ := rfl

private lemma sum_sq_map_inj_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (hf : Function.Injective f) (g : κ → ℝ) :
    ∑ x : ι, g (f x) ^ 2 ≤ ∑ y : κ, g y ^ 2 := by
  classical
  calc ∑ x : ι, g (f x) ^ 2
      = ∑ y ∈ Finset.image f (Finset.univ : Finset ι), g y ^ 2 :=
        (Finset.sum_image (s := (Finset.univ : Finset ι)) (f := fun y ↦ g y ^ 2)
          (fun _ _ _ _ h ↦ hf h)).symm
    _ ≤ ∑ y : κ, g y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

/-- Frobenius norm of a subsampled matrix is bounded by the Frobenius norm of the original matrix
when `0 < d`. -/
theorem frobNorm_subsampleMatrix_le {d K L : ℕ} (hd : 0 < d) (hK : K ∣ d) (hL : L ∣ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    frobNorm (subsampleMatrix hK hL M) ≤ frobNorm M := by
  have hqK : 0 < (d / K : ℕ) := Nat.div_pos (Nat.le_of_dvd hd hK) (Nat.pos_of_dvd_of_pos hK hd)
  have hqL : 0 < (d / L : ℕ) := Nat.div_pos (Nat.le_of_dvd hd hL) (Nat.pos_of_dvd_of_pos hL hd)
  let fK : centeredRange K → centeredRange d :=
    fun k ↦ ⟨k.1 * ((d / K : ℕ) : ℤ), mul_div_mem_centeredRange hK k.2⟩
  let fL : centeredRange L → centeredRange d :=
    fun ℓ ↦ ⟨ℓ.1 * ((d / L : ℕ) : ℤ), mul_div_mem_centeredRange hL ℓ.2⟩
  have hfK : Function.Injective fK := fun _ _ h ↦
    Subtype.ext (mul_right_cancel₀ (Int.natCast_ne_zero.mpr hqK.ne') (congrArg Subtype.val h))
  have hfL : Function.Injective fL := fun _ _ h ↦
    Subtype.ext (mul_right_cancel₀ (Int.natCast_ne_zero.mpr hqL.ne') (congrArg Subtype.val h))
  have hsq : frobNorm (subsampleMatrix hK hL M) ^ 2 ≤ frobNorm M ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq]
    calc ∑ k : centeredRange K, ∑ ℓ : centeredRange L, ‖subsampleMatrix hK hL M k ℓ‖ ^ 2
        ≤ ∑ k : centeredRange K, ∑ j : centeredRange d, ‖M (fK k) j‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ sum_sq_map_inj_le fL hfL (fun j ↦ ‖M (fK k) j‖)
      _ = ∑ i ∈ Finset.image fK (Finset.univ : Finset (centeredRange K)),
            ∑ j : centeredRange d, ‖M i j‖ ^ 2 :=
          (Finset.sum_image (s := (Finset.univ : Finset (centeredRange K)))
            (f := fun i ↦ ∑ j : centeredRange d, ‖M i j‖ ^ 2) (fun _ _ _ _ h ↦ hfK h)).symm
      _ ≤ ∑ i : centeredRange d, ∑ j : centeredRange d, ‖M i j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  nlinarith [frobNorm_nonneg (subsampleMatrix hK hL M), frobNorm_nonneg M]

/-- Entrywise supremum norm of a subsampled matrix is bounded by that of the original matrix. -/
theorem entrySupNorm_subsampleMatrix_le {d K L : ℕ} (hK : K ∣ d) (hL : L ∣ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    entrySupNorm (subsampleMatrix hK hL M) ≤ entrySupNorm M :=
  (entrySupNorm_le_iff (entrySupNorm_nonneg M)).mpr fun _ _ ↦ norm_apply_le_entrySupNorm M _ _

end Subsampling

section HermitianizeAndBand

/-- Hermitianization `H(M) = (1 / 2) • (M + Mᴴ)` of a square matrix. -/
@[expose] noncomputable def hermitianize {α : Type*} (M : Matrix α α ℂ) : Matrix α α ℂ :=
  (1 / 2 : ℂ) • (M + Mᴴ)

/-- Definitional formula for `hermitianize`. -/
theorem hermitianize_def {α : Type*} (M : Matrix α α ℂ) :
    hermitianize M = (1 / 2 : ℂ) • (M + Mᴴ) := rfl

/-- Pointwise entry formula for `hermitianize`. -/
@[simp, grind =]
theorem hermitianize_apply {α : Type*} (M : Matrix α α ℂ) (i j : α) :
    hermitianize M i j = (1 / 2 : ℂ) * (M i j + star (M j i)) := rfl

/-- `hermitianize M` is always Hermitian. -/
theorem hermitianize_isHermitian {α : Type*} (M : Matrix α α ℂ) :
    (hermitianize M).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianize_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  rw [show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp, add_comm]

/-- A Hermitian matrix is fixed by `hermitianize`. -/
theorem hermitianize_eq_self_of_isHermitian {α : Type*} {M : Matrix α α ℂ}
    (hM : M.IsHermitian) : hermitianize M = M := by rw [hermitianize_def, hM.eq]; ext; simp; ring

/-- `hermitianize` does not increase Frobenius norm. -/
theorem frobNorm_hermitianize_le {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    frobNorm (hermitianize M) ≤ frobNorm M := by
  rw [hermitianize_def, frobNorm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have htri := frobNorm_add_le M Mᴴ; rw [frobNorm_conjTranspose] at htri; linarith

/-- `hermitianize` does not increase entrywise supremum norm. -/
theorem entrySupNorm_hermitianize_le {α : Type*} [Fintype α] (M : Matrix α α ℂ) :
    entrySupNorm (hermitianize M) ≤ entrySupNorm M := by
  rw [hermitianize_def, entrySupNorm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have htri := entrySupNorm_add_le M Mᴴ; rw [entrySupNorm_conjTranspose] at htri; linarith

/-- Band-restriction operator `T_γ(M)` keeping entries with `|i - j| ≤ γ - 1`. -/
@[expose] def bandRestrict (γ d : ℕ) (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  Matrix.of fun i j ↦ if |i.1 - j.1| ≤ (γ : ℤ) - 1 then M i j else 0

/-- Definitional formula for `bandRestrict`. -/
theorem bandRestrict_def (γ d : ℕ) (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    bandRestrict γ d M = Matrix.of fun i j ↦ if |i.1 - j.1| ≤ (γ : ℤ) - 1 then M i j else 0 :=
  rfl

/-- Pointwise entry formula for `bandRestrict`. -/
@[simp, grind =] theorem bandRestrict_apply (γ d : ℕ)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) (i j : centeredRange d) :
    bandRestrict γ d M i j = if |i.1 - j.1| ≤ (γ : ℤ) - 1 then M i j else 0 := rfl

/-- `bandRestrict γ d` preserves Hermitian symmetry. -/
theorem bandRestrict_isHermitian {γ d : ℕ} {M : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hM : M.IsHermitian) : (bandRestrict γ d M).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, bandRestrict_apply, bandRestrict_apply, abs_sub_comm j.1 i.1]
  split_ifs with h
  · exact congrFun (congrFun hM i) j
  · simp

/-- `bandRestrict` does not increase Frobenius norm. -/
theorem frobNorm_bandRestrict_le (γ d : ℕ) (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    frobNorm (bandRestrict γ d M) ≤ frobNorm M := by
  have hsq : frobNorm (bandRestrict γ d M) ^ 2 ≤ frobNorm M ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [bandRestrict_apply]; split_ifs <;> simp
  nlinarith [frobNorm_nonneg (bandRestrict γ d M), frobNorm_nonneg M]

/-- `bandRestrict` does not increase entrywise supremum norm. -/
theorem entrySupNorm_bandRestrict_le (γ d : ℕ)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    entrySupNorm (bandRestrict γ d M) ≤ entrySupNorm M := by
  rw [entrySupNorm_le_iff (entrySupNorm_nonneg M)]
  intro i j; rw [bandRestrict_apply]; split_ifs
  · exact norm_apply_le_entrySupNorm M i j
  · simp [entrySupNorm_nonneg M]

/-- Diagonal-band extraction `R(M)_{i,j} = M_{i, modCentered d (i + j)}` indexed by
`i ∈ [d]_c` and `j ∈ [2 * κ - 1]_c`. -/
@[expose] def bandDiag (κ d : ℕ) (hd : 0 < d) (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    Matrix (centeredRange d) (centeredRange (2 * κ - 1)) ℂ :=
  Matrix.of fun i j ↦ M i ⟨modCentered d (i.1 + j.1), modCentered_mem hd _⟩

/-- Definitional formula for `bandDiag`. -/
theorem bandDiag_def (κ d : ℕ) (hd : 0 < d) (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    bandDiag κ d hd M =
      Matrix.of fun i j ↦ M i ⟨modCentered d (i.1 + j.1), modCentered_mem hd _⟩ := rfl

/-- Pointwise entry formula for `bandDiag`. -/
@[simp, grind =]
theorem bandDiag_apply (κ d : ℕ) (hd : 0 < d) (M : Matrix (centeredRange d) (centeredRange d) ℂ)
    (i : centeredRange d) (j : centeredRange (2 * κ - 1)) :
    bandDiag κ d hd M i j = M i ⟨modCentered d (i.1 + j.1), modCentered_mem hd _⟩ := rfl

private lemma bandDiag_col_inj {κ d : ℕ} (hd : 0 < d) (hκ : 2 * κ - 1 ≤ d) (i : centeredRange d) :
    Function.Injective (fun j : centeredRange (2 * κ - 1) ↦
      (⟨modCentered d (i.1 + j.1), modCentered_mem hd _⟩ : centeredRange d)) := by
  intro j₁ j₂ h
  have hj₁ := mem_centeredRange_iff.mp j₁.2; have hj₂ := mem_centeredRange_iff.mp j₂.2
  have hval : modCentered d (i.1 + j₁.1) = modCentered d (i.1 + j₂.1) := congrArg Subtype.val h
  have h12 : i.1 + j₁.1 ≡ i.1 + j₂.1 [ZMOD (d : ℤ)] :=
    (modCentered_modeq d _).symm.trans (hval ▸ modCentered_modeq d _)
  have hsub := Int.modEq_iff_dvd.mp (by simpa using h12.sub_left i.1)
  have hdiv2 : (2 * κ - 1) / 2 ≤ κ - 1 := by omega
  have hlt : |j₂.1 - j₁.1| < (d : ℤ) := by rw [abs_lt]; omega
  exact Subtype.ext (by linarith [eq_zero_of_dvd_of_abs_lt hsub hlt])

/-- `bandDiag` does not increase Frobenius norm when `2 * κ - 1 ≤ d`. -/
theorem frobNorm_bandDiag_le {κ d : ℕ} (hd : 0 < d) (hκ : 2 * κ - 1 ≤ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    frobNorm (bandDiag κ d hd M) ≤ frobNorm M := by
  have hsq : frobNorm (bandDiag κ d hd M) ^ 2 ≤ frobNorm M ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq]
    exact Finset.sum_le_sum fun i _ ↦
      sum_sq_map_inj_le _ (bandDiag_col_inj hd hκ i) (fun j' ↦ ‖M i j'‖)
  nlinarith [frobNorm_nonneg (bandDiag κ d hd M), frobNorm_nonneg M]

/-- For odd `d` and `2 * κ - 1 ≤ d`, `bandDiag` preserves the Frobenius norm of `bandRestrict`. -/
theorem frobNorm_bandDiag_bandRestrict {κ d : ℕ} (hd : Odd d) (hκ : 2 * κ - 1 ≤ d)
    (M : Matrix (centeredRange d) (centeredRange d) ℂ) :
    frobNorm (bandDiag κ d hd.pos (bandRestrict κ d M)) = frobNorm (bandRestrict κ d M) := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_; rw [frobNorm_sq, frobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f : centeredRange (2 * κ - 1) → centeredRange d :=
    fun j ↦ ⟨modCentered d (i.1 + j.1), modCentered_mem hd.pos _⟩
  have hf : Function.Injective f := bandDiag_col_inj hd.pos hκ i
  calc ∑ j : centeredRange (2 * κ - 1), ‖bandDiag κ d hd.pos (bandRestrict κ d M) i j‖ ^ 2
      = ∑ j' ∈ Finset.image f (Finset.univ : Finset (centeredRange (2 * κ - 1))),
          ‖bandRestrict κ d M i j'‖ ^ 2 :=
        (Finset.sum_image (s := (Finset.univ : Finset (centeredRange (2 * κ - 1))))
          (f := fun j' ↦ ‖bandRestrict κ d M i j'‖ ^ 2) (fun _ _ _ _ h ↦ hf h)).symm
    _ = ∑ j' : centeredRange d, ‖bandRestrict κ d M i j'‖ ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j' _ hj' ↦ ?_
        rw [bandRestrict_apply]; split_ifs with hband
        · exfalso; apply hj'; rw [Finset.mem_image]
          have hκpos : 1 ≤ κ := by have : (0 : ℤ) ≤ |i.1 - j'.1| := abs_nonneg _; omega
          have hmem : j'.1 - i.1 ∈ centeredRange (2 * κ - 1) := by
            rw [mem_centeredRange_iff]; have hdiv : (2 * κ - 1) / 2 = κ - 1 := by omega
            have hle := abs_le.mp (by rwa [abs_sub_comm] : |j'.1 - i.1| ≤ (κ : ℤ) - 1); omega
          exact ⟨⟨j'.1 - i.1, hmem⟩, Finset.mem_univ _,
            Subtype.ext (by dsimp [f]; rw [add_sub_cancel]; exact modCentered_eq_self hd j'.2)⟩
        · simp

/-- If `M` vanishes outside the band `|i - j| ≤ κ - 1`, then `bandDiag` preserves its Frobenius
norm for odd `d` and `2 * κ - 1 ≤ d`. -/
theorem frobNorm_bandDiag_eq_of_band_supported {κ d : ℕ} (hd : Odd d) (hκ : 2 * κ - 1 ≤ d)
    {M : Matrix (centeredRange d) (centeredRange d) ℂ}
    (hsupp : ∀ i j : centeredRange d, (κ : ℤ) - 1 < |i.1 - j.1| → M i j = 0) :
    frobNorm (bandDiag κ d hd.pos M) = frobNorm M := by
  have hM : bandRestrict κ d M = M := by
    ext i j; rw [bandRestrict_apply]; split_ifs with h
    · rfl
    · exact (hsupp i j (lt_of_not_ge h)).symm
  simpa [hM] using frobNorm_bandDiag_bandRestrict hd hκ M

end HermitianizeAndBand

end MatrixNormsAndOps

end Papers.arxiv_2106_02517
