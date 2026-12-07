module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syo Kamata, Tatsuhiro Misumi, Naohisa
   Sueishi, Mithat Ünsal, "Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum
   mechanics with Grassmann fields and Wess-Zumino terms", arXiv:2111.05922 (v4),
   https://arxiv.org/abs/2111.05922, DOI: https://doi.org/10.1103/PhysRevD.107.045019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05922.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Grassmann Fields, Topological Wess-Zumino Terms, SUSY, and QES Sectors (arXiv:2111.05922v4)

Formalization of the fermion-sector decomposition, Matsubara determinant products, Wess-Zumino
spin localization, Clebsch–Gordan spin–Grassmann equivalence, $\mathcal{N}=1$ supersymmetric
quantum mechanics algebra, $L^2(\mathbb{R})$ normalizability dichotomy, and quasi-exactly
solvable (QES) polynomial invariant subspaces, proved under standard Lean axioms.

## Main declarations

- `grassmannSectorParam`, `grassmannDegeneracy`, `thermalPartitionNf`, `gradedPartitionNf`,
  `two_mul_cosh_pow_eq_sum`, `two_mul_sinh_pow_eq_sum`, `sum_grassmannDegeneracy`,
  `sum_graded_grassmannDegeneracy`, `hasProd_matsubara_cosh`, `mul_tprod_matsubara_sinh`:
  $N_f$-Grassmann sector decomposition, Witten-index degeneracy, and Matsubara Euler products.
- `periodic_integration_by_parts`, `dirichletKernel`, `dirichletKernel_sum`, `wzSpinCharacter`,
  `spinSector`, `spinMax`, `spinMin`, `spinMultiplicity`, `spinPartitionNf`,
  `sum_spinMultiplicity_mul_dim`, `spin_grassmann_equivalence`, `spin_grassmann_character`:
  Wess-Zumino periodic integration by parts, finite Poisson–Dirichlet summation, spin-$S$
  characters, and the exact spin–Grassmann partition-function equivalence.
- `susyQ`, `susyQAdj`, `susyHam`, `susyQ_comp_susyQ`, `susyQAdj_comp_susyQAdj`,
  `susyHam_fst_eq`, `susyHam_snd_eq`, `susyHam_ground_fst_zero`, `susyHam_ground_snd_zero`:
  $\mathcal{N}=1$ SUSY supercharges, nilpotency, diagonal quantum-deformed decomposition, and
  zero-energy ground-state wavefunctions.
- `integrable_exp_neg_two_twSuperpotential_div`, `not_integrable_exp_two_twSuperpotential_div`,
  `not_integrable_exp_neg_two_dwSuperpotential_div`,
  `not_integrable_exp_two_dwSuperpotential_div`: $L^2(\mathbb{R})$ normalizability dichotomy for
  canonical triple-well (unbroken SUSY / QES) and double-well (broken SUSY / pseudo-QES).
- `qesGaugeHam`, `qesGaugeHam_dw_natDegree_le`, `qesGaugeHam_tw_natDegree_le_and_parity`:
  similarity-transformed QES Hamiltonian and invariance of finite-dimensional polynomial
  subspaces.

## Source correspondence

* `SUSYexactWKB.tex` (`arXiv:2111.05922v4`, Section III):
  - `\eqref{useful}`, `\eqref{decom}`, `\eqref{decom2}`, `\eqref{c+q}`, `\eqref{directsum-0}`,
    `\eqref{Bose-Fermi}`: `grassmannSectorParam`, `grassmannDegeneracy`, `thermalPartitionNf`,
    `gradedPartitionNf`, `two_mul_cosh_pow_eq_sum`, `two_mul_sinh_pow_eq_sum`,
    `sum_grassmannDegeneracy`, `sum_graded_grassmannDegeneracy`.
  - `\eqref{eq:spf-4}`, `\eqref{eq:Poisson}`, `\eqref{eq:spf-6}`, `\eqref{spin}`,
    `\eqref{eq:spin-ghs}`: `periodic_integration_by_parts`, `dirichletKernel_sum`,
    `wzSpinCharacter`, `spinSector`, `spinMax`, `spinMin`, `spinMultiplicity`, `spinPartitionNf`,
    `sum_spinMultiplicity_mul_dim`, `spin_grassmann_equivalence`, `spin_grassmann_character`.
  - Section III.C: `susyQ`, `susyQAdj`, `susyHam`, `susyQ_comp_susyQ`,
    `susyQAdj_comp_susyQAdj`, `susyHam_fst_eq`, `susyHam_snd_eq`, `susyHam_ground_fst_zero`,
    `susyHam_ground_snd_zero`, normalizability dichotomy theorems, and `qesGaugeHam` invariance
    theorems.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_05922

/-! ### §III.A: QM with `N_f`-Grassmann fields and Matsubara products -/

/-- The integer quantum-deformation parameter `p_k = 2 * k - N_f` for fermion-number sector
`k` in the `N_f`-flavor Grassmann model. -/
def grassmannSectorParam (Nf k : ℕ) : ℤ :=
  2 * (k : ℤ) - (Nf : ℤ)

/-- Definitional unfolding of `grassmannSectorParam`. -/
theorem grassmannSectorParam_def :
    grassmannSectorParam = fun (Nf k : ℕ) ↦ 2 * (k : ℤ) - (Nf : ℤ) := (rfl)

@[simp, grind =]
theorem grassmannSectorParam_apply (Nf k : ℕ) :
    grassmannSectorParam Nf k = 2 * (k : ℤ) - (Nf : ℤ) := (rfl)

/-- The degeneracy `binom(N_f, k)` of fermion-number sector `k` in the `N_f`-flavor model. -/
def grassmannDegeneracy (Nf k : ℕ) : ℕ :=
  Nat.choose Nf k

/-- Definitional unfolding of `grassmannDegeneracy`. -/
theorem grassmannDegeneracy_def :
    grassmannDegeneracy = fun (Nf k : ℕ) ↦ Nat.choose Nf k := (rfl)

@[simp, grind =]
theorem grassmannDegeneracy_apply (Nf k : ℕ) :
    grassmannDegeneracy Nf k = Nat.choose Nf k := (rfl)

/-- Thermal partition function decomposition `Z(β) = ∑_{k=0}^{N_f} binom(N_f, k) Z_{2k - N_f}`
in terms of sector partition functions `Z_sec : ℤ → ℂ`. -/
def thermalPartitionNf (Nf : ℕ) (Z_sec : ℤ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (Nf + 1), (Nat.choose Nf k : ℂ) * Z_sec (2 * (k : ℤ) - (Nf : ℤ))

/-- Definitional unfolding of `thermalPartitionNf`. -/
theorem thermalPartitionNf_def :
    thermalPartitionNf = fun (Nf : ℕ) Z_sec ↦
      ∑ k ∈ Finset.range (Nf + 1), (Nat.choose Nf k : ℂ) * Z_sec (2 * (k : ℤ) - (Nf : ℤ)) :=
  (rfl)

@[simp, grind =]
theorem thermalPartitionNf_apply (Nf : ℕ) (Z_sec : ℤ → ℂ) :
    thermalPartitionNf Nf Z_sec =
      ∑ k ∈ Finset.range (Nf + 1), (Nat.choose Nf k : ℂ) * Z_sec (2 * (k : ℤ) - (Nf : ℤ)) :=
  (rfl)

/-- Graded (Witten-index) partition function decomposition
`Z̃(L) = ∑_{k=0}^{N_f} binom(N_f, k) (-1)^{N_f - k} Z_{2k - N_f}`. -/
def gradedPartitionNf (Nf : ℕ) (Z_sec : ℤ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (Nf + 1),
    (Nat.choose Nf k : ℂ) * (-1 : ℂ) ^ (Nf - k) * Z_sec (2 * (k : ℤ) - (Nf : ℤ))

/-- Definitional unfolding of `gradedPartitionNf`. -/
theorem gradedPartitionNf_def :
    gradedPartitionNf = fun (Nf : ℕ) Z_sec ↦
      ∑ k ∈ Finset.range (Nf + 1),
        (Nat.choose Nf k : ℂ) * (-1 : ℂ) ^ (Nf - k) * Z_sec (2 * (k : ℤ) - (Nf : ℤ)) :=
  (rfl)

@[simp, grind =]
theorem gradedPartitionNf_apply (Nf : ℕ) (Z_sec : ℤ → ℂ) :
    gradedPartitionNf Nf Z_sec =
      ∑ k ∈ Finset.range (Nf + 1),
        (Nat.choose Nf k : ℂ) * (-1 : ℂ) ^ (Nf - k) * Z_sec (2 * (k : ℤ) - (Nf : ℤ)) :=
  (rfl)

/-- Hyperbolic cosine binomial expansion `(2 * cosh A) ^ N_f`. -/
theorem two_mul_cosh_pow_eq_sum (Nf : ℕ) (A : ℂ) :
    (2 * Complex.cosh A) ^ Nf =
      ∑ k ∈ Finset.range (Nf + 1),
        (Nat.choose Nf k : ℂ) * Complex.exp ((2 * (k : ℂ) - Nf) * A) := by
  have h2c : 2 * Complex.cosh A = Complex.exp A + Complex.exp (-A) := Complex.two_cosh A
  rw [h2c, add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ Nf := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have hsub : ((Nf - k : ℕ) : ℂ) = (Nf : ℂ) - k := Nat.cast_sub hle
  have hexp : (k : ℂ) * A + ((Nf - k : ℕ) : ℂ) * (-A) = (2 * (k : ℂ) - Nf) * A := by
    rw [hsub]; ring
  rw [hexp, mul_comm]

/-- Real hyperbolic cosine binomial expansion `(2 * Real.cosh A) ^ N_f`. -/
theorem two_mul_real_cosh_pow_eq_sum (Nf : ℕ) (A : ℝ) :
    (2 * Real.cosh A) ^ Nf =
      ∑ k ∈ Finset.range (Nf + 1),
        (Nat.choose Nf k : ℝ) * Real.exp ((2 * (k : ℝ) - Nf) * A) := by
  have h2c : 2 * Real.cosh A = Real.exp A + Real.exp (-A) := by
    rw [Real.cosh_eq]; ring
  rw [h2c, add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ Nf := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  have hsub : ((Nf - k : ℕ) : ℝ) = (Nf : ℝ) - k := Nat.cast_sub hle
  have hexp : (k : ℝ) * A + ((Nf - k : ℕ) : ℝ) * (-A) = (2 * (k : ℝ) - Nf) * A := by
    rw [hsub]; ring
  rw [hexp, mul_comm]

/-- Hyperbolic sine binomial expansion `(2 * sinh A) ^ N_f`. -/
theorem two_mul_sinh_pow_eq_sum (Nf : ℕ) (A : ℂ) :
    (2 * Complex.sinh A) ^ Nf =
      ∑ k ∈ Finset.range (Nf + 1),
        (Nat.choose Nf k : ℂ) * (-1 : ℂ) ^ (Nf - k) * Complex.exp ((2 * (k : ℂ) - Nf) * A) := by
  have h2s : 2 * Complex.sinh A = Complex.exp A + (-Complex.exp (-A)) := by
    rw [Complex.two_sinh, sub_eq_add_neg]
  rw [h2s, add_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ Nf := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hsub : ((Nf - k : ℕ) : ℂ) = (Nf : ℂ) - k := Nat.cast_sub hle
  have hcomb : Complex.exp ((k : ℂ) * A) *
      ((-1 : ℂ) ^ (Nf - k) * Complex.exp (((Nf - k : ℕ) : ℂ) * (-A))) =
      (-1 : ℂ) ^ (Nf - k) * Complex.exp ((2 * (k : ℂ) - Nf) * A) := by
    rw [mul_left_comm, ← Complex.exp_add, hsub]
    congr 2; ring
  rw [hcomb, mul_comm _ (Nat.choose Nf k : ℂ), mul_assoc]

/-- Total Hilbert-space degeneracy `∑_{k=0}^{N_f} binom(N_f, k) = 2 ^ N_f`. -/
theorem sum_grassmannDegeneracy (Nf : ℕ) :
    ∑ k ∈ Finset.range (Nf + 1), grassmannDegeneracy Nf k = 2 ^ Nf := by
  simp only [grassmannDegeneracy_apply]
  exact Nat.sum_range_choose Nf

/-- Alternating (Witten-index) degeneracy sum vanishes for `N_f ≥ 1` and equals `1` at `N_f = 0`.
-/
theorem sum_graded_grassmannDegeneracy (Nf : ℕ) :
    ∑ k ∈ Finset.range (Nf + 1), (Nat.choose Nf k : ℤ) * (-1 : ℤ) ^ (Nf - k) =
      if Nf = 0 then 1 else 0 := by
  have hbin : (1 + (-1 : ℤ)) ^ Nf =
      ∑ k ∈ Finset.range (Nf + 1), (Nat.choose Nf k : ℤ) * (-1 : ℤ) ^ (Nf - k) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, one_mul, mul_comm]
  rw [← hbin, add_neg_cancel]
  cases Nf <;> simp

/-- `N_f = 1` thermal partition function (`N = 1` SUSY QM): `Z_{-1} + Z_{+1}`. -/
theorem thermalPartitionNf_one (Z_sec : ℤ → ℂ) :
    thermalPartitionNf 1 Z_sec = Z_sec (-1) + Z_sec 1 := by
  simp only [thermalPartitionNf_apply]
  norm_num [Finset.sum_range_succ]

/-- `N_f = 1` graded partition function (Witten index): `-Z_{-1} + Z_{+1}`. -/
theorem gradedPartitionNf_one (Z_sec : ℤ → ℂ) :
    gradedPartitionNf 1 Z_sec = -Z_sec (-1) + Z_sec 1 := by
  simp only [gradedPartitionNf_apply]
  norm_num [Finset.sum_range_succ]

/-- `N_f = 2` thermal partition function: `Z_{-2} + 2 * Z_0 + Z_2`. -/
theorem thermalPartitionNf_two (Z_sec : ℤ → ℂ) :
    thermalPartitionNf 2 Z_sec = Z_sec (-2) + 2 * Z_sec 0 + Z_sec 2 := by
  simp only [thermalPartitionNf_apply]
  norm_num [Finset.sum_range_succ]

/-- `N_f = 2` graded partition function: `Z_{-2} - 2 * Z_0 + Z_2`. -/
theorem gradedPartitionNf_two (Z_sec : ℤ → ℂ) :
    gradedPartitionNf 2 Z_sec = Z_sec (-2) - 2 * Z_sec 0 + Z_sec 2 := by
  simp only [gradedPartitionNf_apply]
  norm_num [Finset.sum_range_succ]
  ring

/-- Finite-cutoff product factorization splitting APBC (odd) and PBC (even) Matsubara modes. -/
theorem matsubara_finite_prod_mul (N : ℕ) (β ω : ℝ) :
    (∏ n ∈ Finset.range N, (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2))) *
      (∏ n ∈ Finset.range N, (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2))) =
      ∏ m ∈ Finset.range (2 * N), (1 + (β * ω) ^ 2 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hodd : 4 * Real.pi ^ 2 * ((N : ℝ) + 1 / 2) ^ 2 =
        Real.pi ^ 2 * (((2 * N : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have heven : 4 * Real.pi ^ 2 * ((N : ℝ) + 1) ^ 2 =
        Real.pi ^ 2 * (((2 * N + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; ring
    calc
      (∏ n ∈ Finset.range (N + 1),
          (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2))) *
        (∏ n ∈ Finset.range (N + 1),
          (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)))
        = ((∏ n ∈ Finset.range N,
            (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2))) *
          (∏ n ∈ Finset.range N,
            (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)))) *
          ((1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((N : ℝ) + 1 / 2) ^ 2)) *
            (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((N : ℝ) + 1) ^ 2))) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_mul_mul_comm]
      _ = ((∏ m ∈ Finset.range (2 * N),
            (1 + (β * ω) ^ 2 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2))) *
            (1 + (β * ω) ^ 2 / (Real.pi ^ 2 * (((2 * N : ℕ) : ℝ) + 1) ^ 2))) *
            (1 + (β * ω) ^ 2 / (Real.pi ^ 2 * (((2 * N + 1 : ℕ) : ℝ) + 1) ^ 2)) := by
        rw [ih, hodd, heven, mul_assoc]
      _ = ∏ m ∈ Finset.range (2 * (N + 1)),
            (1 + (β * ω) ^ 2 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) := by
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring,
          Finset.prod_range_succ, Finset.prod_range_succ]

private theorem summable_const_div_nat_add_sq (c s : ℝ) (hs : 0 < s) :
    Summable fun n : ℕ ↦ c / ((n : ℝ) + s) ^ 2 := by
  have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    have hp := (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using hp
  have hpos : ∀ n : ℕ, 0 ≤ min s 1 ^ 2 / ((n : ℝ) + s) ^ 2 := fun n ↦ by positivity
  have hle : ∀ n : ℕ, min s 1 ^ 2 / ((n : ℝ) + s) ^ 2 ≤ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hm : min s 1 ≤ 1 := min_le_right _ _
    have hms : min s 1 ≤ s := min_le_left _ _
    have hd : 0 < (n : ℝ) + s := by positivity
    have h1n : 0 < (n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos h1n), one_mul]
    have hmul : min s 1 * ((n : ℝ) + 1) ≤ (n : ℝ) + s := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      min s 1 ^ 2 * ((n : ℝ) + 1) ^ 2 = (min s 1 * ((n : ℝ) + 1)) ^ 2 := by ring
      _ ≤ ((n : ℝ) + s) ^ 2 := by gcongr
  have hbase : Summable fun n : ℕ ↦ min s 1 ^ 2 / ((n : ℝ) + s) ^ 2 :=
    Summable.of_nonneg_of_le hpos hle h1
  have hmne : min s 1 ^ 2 ≠ 0 := pow_ne_zero 2 (lt_min hs zero_lt_one).ne'
  have hsmul := hbase.mul_left (c / min s 1 ^ 2)
  refine hsmul.congr fun n ↦ ?_
  field_simp [hmne]

private theorem tendsto_matsubara_sinh_prod (t : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        t * ∏ n ∈ Finset.range N, (1 + t ^ 2 / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)))
      Filter.atTop (nhds (Real.sinh t)) := by
  have h := Complex.tendsto_euler_sin_prod (Complex.I * t / Real.pi)
  have him := (Complex.continuous_im.tendsto _).comp h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : (Complex.sin (Real.pi * (Complex.I * t / Real.pi))).im = Real.sinh t := by
    rw [show (Real.pi : ℂ) * (Complex.I * t / Real.pi) = (t : ℂ) * Complex.I by
      field_simp [hpi]]
    rw [Complex.sin_mul_I, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_sinh, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hsin] at him
  refine him.congr fun N ↦ ?_
  have hprod : (∏ j ∈ Finset.range N,
      ((1 : ℂ) - (Complex.I * t / Real.pi) ^ 2 / ((j : ℂ) + 1) ^ 2)) =
      ((∏ j ∈ Finset.range N, (1 + t ^ 2 / (Real.pi ^ 2 * ((j : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    field_simp [hpi, hj]
    rw [Complex.I_sq]
    ring
  rw [Function.comp_apply, hprod,
    show (Real.pi : ℂ) * (Complex.I * t / Real.pi) = Complex.I * (t : ℂ) by field_simp [hpi]]
  rw [mul_assoc, ← Complex.ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Infinite Euler product for the anti-periodic (APBC) Matsubara fermion determinant. -/
theorem hasProd_matsubara_cosh (β ω : ℝ) :
    HasProd (fun n : ℕ ↦ 1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2))
      (Real.cosh (β * ω / 2)) := by
  rcases eq_or_ne (β * ω) 0 with h0 | hne
  · simp [h0, hasProd_one]
  · have hsumm : Summable fun n : ℕ ↦
        (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2) := by
      refine (summable_const_div_nat_add_sq ((β * ω) ^ 2 / (4 * Real.pi ^ 2)) (1 / 2)
        (by norm_num)).congr fun n ↦ ?_
      have hn : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hn]
    have hmult : Multipliable fun n : ℕ ↦
        1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2) :=
      Real.multipliable_one_add_of_summable hsumm
    set t := β * ω / 2
    have ht : t ≠ 0 := div_ne_zero hne two_ne_zero
    have h_even := tendsto_matsubara_sinh_prod t
    have hmul2 : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have h_all := (tendsto_matsubara_sinh_prod (2 * t)).comp hmul2
    have h_even' : Filter.Tendsto (fun N : ℕ ↦
        t * ∏ n ∈ Finset.range N, (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)))
        Filter.atTop (nhds (Real.sinh t)) := by
      refine h_even.congr fun N ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun n _ ↦ ?_
      have ht2 : t ^ 2 = (β * ω) ^ 2 / 4 := by dsimp [t]; ring
      rw [ht2]
      field_simp [Real.pi_ne_zero]
    have h_all' : Filter.Tendsto (fun N : ℕ ↦
        (2 * t) * ∏ m ∈ Finset.range (2 * N),
          (1 + (β * ω) ^ 2 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)))
        Filter.atTop (nhds (Real.sinh (2 * t))) := by
      refine h_all.congr fun N ↦ ?_
      dsimp [Function.comp]
      congr 1; refine Finset.prod_congr rfl fun m _ ↦ ?_
      have ht2 : (2 * t) ^ 2 = (β * ω) ^ 2 := by dsimp [t]; ring
      rw [ht2]
    have hs : Real.sinh t ≠ 0 := mt Real.sinh_eq_zero.mp ht
    have hratio := h_all'.div (h_even'.const_mul 2) (mul_ne_zero two_ne_zero hs)
    have hcosh : Real.sinh (2 * t) / (2 * Real.sinh t) = Real.cosh t := by
      rw [Real.sinh_two_mul]
      field_simp [hs]
    rw [hcosh] at hratio
    have hodd_tend : Filter.Tendsto (fun N : ℕ ↦
        ∏ n ∈ Finset.range N, (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2)))
        Filter.atTop (nhds (Real.cosh t)) := by
      refine hratio.congr fun N ↦ ?_
      have hfac := matsubara_finite_prod_mul N β ω
      have hpos : 0 < ∏ n ∈ Finset.range N,
          (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)) :=
        Finset.prod_pos fun n _ ↦ by positivity
      have hne_den : 2 * (t * ∏ n ∈ Finset.range N,
          (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2))) ≠ 0 :=
        mul_ne_zero two_ne_zero (mul_ne_zero ht hpos.ne')
      dsimp only [Pi.div_apply]
      rw [← hfac]
      calc
        2 * t *
            ((∏ n ∈ Finset.range N,
                (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2))) *
              ∏ n ∈ Finset.range N,
                (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2))) /
            (2 * (t * ∏ n ∈ Finset.range N,
              (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2))))
          = (∏ n ∈ Finset.range N,
                (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2))) *
              (2 * (t * ∏ n ∈ Finset.range N,
                (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)))) /
            (2 * (t * ∏ n ∈ Finset.range N,
              (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)))) := by ring
        _ = ∏ n ∈ Finset.range N,
              (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1 / 2) ^ 2)) :=
          mul_div_cancel_right₀ _ hne_den
    exact (tendsto_nhds_unique hmult.hasProd.tendsto_prod_nat hodd_tend) ▸ hmult.hasProd

/-- Infinite Euler product for the periodic (PBC) Matsubara fermion determinant. -/
theorem hasProd_matsubara_sinh (β ω : ℝ) (h : β * ω ≠ 0) :
    HasProd (fun n : ℕ ↦ 1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2))
      (Real.sinh (β * ω / 2) / (β * ω / 2)) := by
  have hsumm : Summable fun n : ℕ ↦
      (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    refine (summable_const_div_nat_add_sq ((β * ω) ^ 2 / (4 * Real.pi ^ 2)) 1
      zero_lt_one).congr fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hn]
  have hmult : Multipliable fun n : ℕ ↦
      1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) :=
    Real.multipliable_one_add_of_summable hsumm
  set t := β * ω / 2
  have ht : t ≠ 0 := div_ne_zero h two_ne_zero
  have h_even := tendsto_matsubara_sinh_prod t
  have h_even' : Filter.Tendsto (fun N : ℕ ↦
      t * ∏ n ∈ Finset.range N, (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)))
      Filter.atTop (nhds (Real.sinh t)) := by
    refine h_even.congr fun N ↦ ?_
    congr 1; refine Finset.prod_congr rfl fun n _ ↦ ?_
    have ht2 : t ^ 2 = (β * ω) ^ 2 / 4 := by dsimp [t]; ring
    rw [ht2]
    field_simp [Real.pi_ne_zero]
  have h_div : Filter.Tendsto (fun N : ℕ ↦
      ∏ n ∈ Finset.range N, (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)))
      Filter.atTop (nhds (Real.sinh t / t)) := by
    have hmul := (h_even'.const_mul t⁻¹).congr fun N ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    simpa [div_eq_inv_mul] using hmul
  exact (tendsto_nhds_unique hmult.hasProd.tendsto_prod_nat h_div) ▸ hmult.hasProd

/-- Unconditional product identity `(β * ω / 2) * ∏' n, ... = Real.sinh (β * ω / 2)`. -/
theorem mul_tprod_matsubara_sinh (β ω : ℝ) :
    (β * ω / 2) * ∏' n : ℕ, (1 + (β * ω) ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)) =
      Real.sinh (β * ω / 2) := by
  rcases eq_or_ne (β * ω) 0 with h0 | hne
  · simp [h0]
  · rw [(hasProd_matsubara_sinh β ω hne).tprod_eq]
    have ht : β * ω / 2 ≠ 0 := div_ne_zero hne two_ne_zero
    exact mul_div_cancel₀ _ ht

/-! ### §III.B: Wess-Zumino term, Poisson summation, and Spin–Grassmann equivalence -/

/-- Periodic boundary integration by parts on `[0, β]` for `C^1` functions `tildePhi, f` with
`tildePhi β = tildePhi 0` and `f β = f 0`. -/
theorem periodic_integration_by_parts {tildePhi f : ℝ → ℝ} (β : ℝ)
    (hPhi : ContDiff ℝ 1 tildePhi) (hf : ContDiff ℝ 1 f)
    (hPhiPer : tildePhi β = tildePhi 0) (hfPer : f β = f 0) :
    ∫ τ in (0 : ℝ)..β, tildePhi τ * deriv f τ =
      -∫ τ in (0 : ℝ)..β, deriv tildePhi τ * f τ := by
  have hDPhi : ∀ τ ∈ Set.uIcc 0 β, HasDerivAt tildePhi (deriv tildePhi τ) τ := fun τ _ ↦
    (hPhi.differentiable (by simp)).differentiableAt.hasDerivAt
  have hDf : ∀ τ ∈ Set.uIcc 0 β, HasDerivAt f (deriv f τ) τ := fun τ _ ↦
    (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have hi1 : IntervalIntegrable (deriv tildePhi) MeasureTheory.volume 0 β :=
    (hPhi.continuous_deriv_one).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (deriv f) MeasureTheory.volume 0 β :=
    (hf.continuous_deriv_one).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hDPhi hDf hi1 hi2
  rw [hibp, hPhiPer, hfPer, sub_self, zero_sub]

/-- Symmetric finite-cutoff Dirichlet kernel `∑_{k = -K}^{K} exp (2 * π * i * k * x)`. -/
def dirichletKernel (K : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `dirichletKernel`. -/
theorem dirichletKernel_def :
    dirichletKernel = fun (K : ℕ) (x : ℝ) ↦
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) :=
  (rfl)

@[simp, grind =]
theorem dirichletKernel_apply (K : ℕ) (x : ℝ) :
    dirichletKernel K x =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) :=
  (rfl)

/-- Finite-cutoff Dirichlet / Poisson kernel summation identity at integer and non-integer
points. -/
theorem dirichletKernel_sum (K : ℕ) (x : ℝ) :
    (∀ (m : ℤ), x = m → dirichletKernel K x = (2 * K + 1 : ℂ)) ∧
      ((∀ m : ℤ, x ≠ m) →
        dirichletKernel K x =
          Complex.sin ((2 * K + 1 : ℂ) * Real.pi * x) / Complex.sin (Real.pi * x)) := by
  constructor
  · rintro m rfl
    simp only [dirichletKernel_apply, Complex.ofReal_intCast]
    have h1 : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((m : ℤ) : ℂ)) = 1 := fun k _ ↦ by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((m : ℤ) : ℂ) =
        ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (k * m)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
    rw [hcard]
    push_cast; ring
  · intro hnonint
    have hsin_ne : Complex.sin (Real.pi * x) ≠ 0 := by
      intro h0
      rw [Complex.sin_eq_zero_iff] at h0
      rcases h0 with ⟨m, hm⟩
      have hx : (x : ℂ) = m := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        calc
          (x : ℂ) = (Real.pi * x) / Real.pi := by field_simp [hpi]
          _ = (m * Real.pi) / Real.pi := by rw [hm]
          _ = m := by field_simp [hpi]
      exact hnonint m (by exact_mod_cast hx)
    have h2I_sin : ∀ z : ℂ, 2 * Complex.I * Complex.sin z =
        Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by
      intro z
      calc
        2 * Complex.I * Complex.sin z = Complex.I * (2 * Complex.sin z) := by ring
        _ = Complex.I * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
            Complex.I) := by rw [Complex.two_sin]
        _ = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
            Complex.I ^ 2 := by ring
        _ = Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by
          rw [Complex.I_sq]; ring
    set w := Complex.exp (Real.pi * Complex.I * x)
    have hden : w - w⁻¹ = 2 * Complex.I * Complex.sin (Real.pi * x) := by
      rw [h2I_sin, ← Complex.exp_neg]
      dsimp [w]
      congr 2 <;> ring
    have hdiff_ne : w - w⁻¹ ≠ 0 := by
      rw [hden]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_ne
    have hreindex : dirichletKernel K x =
        ∑ j ∈ Finset.range (2 * K + 1), w ^ (2 * ((j : ℤ) - K)) := by
      rw [dirichletKernel_apply]
      refine Finset.sum_bij (fun k _ ↦ (k + K).toNat) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(j : ℤ) - K, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkK : ((k + K).toNat : ℤ) - K = k := by omega
        rw [hkK]
        dsimp [w]
        rw [← Complex.exp_int_mul]
        congr 1; push_cast; ring
    have htele : (w - w⁻¹) * dirichletKernel K x =
        w ^ (2 * (K : ℤ) + 1) - w ^ (-(2 * (K : ℤ) + 1)) := by
      rw [hreindex, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (2 * K + 1),
          (w - w⁻¹) * w ^ (2 * ((j : ℤ) - K)) =
            w ^ (2 * (((j + 1 : ℕ) : ℤ) - K) - 1) - w ^ (2 * ((j : ℤ) - K) - 1) := by
        intro j _
        have hw0 : w ≠ 0 := Complex.exp_ne_zero _
        rw [sub_mul]
        have ha : w * w ^ (2 * ((j : ℤ) - K)) = w ^ (2 * (((j + 1 : ℕ) : ℤ) - K) - 1) := by
          rw [← zpow_one_add₀ hw0]
          congr 1; push_cast; ring
        have hb : w⁻¹ * w ^ (2 * ((j : ℤ) - K)) = w ^ (2 * ((j : ℤ) - K) - 1) := by
          rw [← zpow_neg_one, ← zpow_add₀ hw0]
          congr 1; ring
        rw [ha, hb]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j ↦ w ^ (2 * ((j : ℤ) - K) - 1))]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    have hnum : w ^ (2 * (K : ℤ) + 1) - w ^ (-(2 * (K : ℤ) + 1)) =
        2 * Complex.I * Complex.sin ((2 * K + 1 : ℂ) * Real.pi * x) := by
      dsimp [w]
      rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, h2I_sin]
      congr 2 <;> push_cast <;> ring
    have hdiv : dirichletKernel K x =
        (w ^ (2 * (K : ℤ) + 1) - w ^ (-(2 * (K : ℤ) + 1))) / (w - w⁻¹) :=
      eq_div_of_mul_eq hdiff_ne (by rw [mul_comm]; exact htele)
    rw [hdiv, hnum, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

/-- Spin-`S` (`S = twoS / 2`) Wess-Zumino localization character `∑_{m=-S}^{S} exp (2 * m * A)`.
-/
def wzSpinCharacter (twoS : ℕ) (A : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (twoS + 1), Complex.exp (((2 * (j : ℤ) - (twoS : ℤ) : ℤ) : ℂ) * A)

/-- Definitional unfolding of `wzSpinCharacter`. -/
theorem wzSpinCharacter_def :
    wzSpinCharacter = fun (twoS : ℕ) (A : ℂ) ↦
      ∑ j ∈ Finset.range (twoS + 1), Complex.exp (((2 * (j : ℤ) - (twoS : ℤ) : ℤ) : ℂ) * A) :=
  (rfl)

@[simp, grind =]
theorem wzSpinCharacter_apply (twoS : ℕ) (A : ℂ) :
    wzSpinCharacter twoS A =
      ∑ j ∈ Finset.range (twoS + 1), Complex.exp (((2 * (j : ℤ) - (twoS : ℤ) : ℤ) : ℂ) * A) :=
  (rfl)

/-- Weyl character numerator identity
`(exp A - exp (-A)) * χ_S(A) = exp ((2S+1) A) - exp (-(2S+1) A)`. -/
theorem exp_sub_neg_mul_wzSpinCharacter (twoS : ℕ) (A : ℂ) :
    (Complex.exp A - Complex.exp (-A)) * wzSpinCharacter twoS A =
      Complex.exp ((twoS + 1 : ℂ) * A) - Complex.exp (-(twoS + 1 : ℂ) * A) := by
  rw [wzSpinCharacter_apply, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (twoS + 1),
      (Complex.exp A - Complex.exp (-A)) *
          Complex.exp (((2 * (j : ℤ) - (twoS : ℤ) : ℤ) : ℂ) * A) =
        Complex.exp (((2 * ((j + 1 : ℕ) : ℤ) - (twoS : ℤ) - 1 : ℤ) : ℂ) * A) -
          Complex.exp (((2 * (j : ℤ) - (twoS : ℤ) - 1 : ℤ) : ℂ) * A) := by
    intro j _
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub
    (fun j ↦ Complex.exp (((2 * (j : ℤ) - (twoS : ℤ) - 1 : ℤ) : ℂ) * A))]
  congr 2 <;> push_cast <;> ring

/-- Dimension evaluation `wzSpinCharacter twoS 0 = twoS + 1`. -/
theorem wzSpinCharacter_zero_arg (twoS : ℕ) :
    wzSpinCharacter twoS 0 = twoS + 1 := by
  simp [wzSpinCharacter_apply]

/-- Spin value `S_k = N_f / 2 - k` in the Clebsch–Gordan decomposition of `(1/2)^{⊗ N_f}`. -/
def spinSector (Nf k : ℕ) : ℚ :=
  (Nf : ℚ) / 2 - k

/-- Definitional unfolding of `spinSector`. -/
theorem spinSector_def : spinSector = fun (Nf k : ℕ) ↦ (Nf : ℚ) / 2 - k := (rfl)

@[simp, grind =]
theorem spinSector_apply (Nf k : ℕ) : spinSector Nf k = (Nf : ℚ) / 2 - k := (rfl)

/-- Maximum spin `S_max = N_f / 2` in `(1/2)^{⊗ N_f}`. -/
def spinMax (Nf : ℕ) : ℚ :=
  (Nf : ℚ) / 2

/-- Definitional unfolding of `spinMax`. -/
theorem spinMax_def : spinMax = fun (Nf : ℕ) ↦ (Nf : ℚ) / 2 := (rfl)

@[simp, grind =]
theorem spinMax_apply (Nf : ℕ) : spinMax Nf = (Nf : ℚ) / 2 := (rfl)

/-- Minimum spin `S_min` (`0` for even `N_f`, `1/2` for odd `N_f`) in `(1/2)^{⊗ N_f}`. -/
def spinMin (Nf : ℕ) : ℚ :=
  if Even Nf then 0 else 1 / 2

/-- Definitional unfolding of `spinMin`. -/
theorem spinMin_def : spinMin = fun (Nf : ℕ) ↦ if Even Nf then 0 else 1 / 2 := (rfl)

@[simp, grind =]
theorem spinMin_apply (Nf : ℕ) : spinMin Nf = if Even Nf then 0 else 1 / 2 := (rfl)

/-- Clebsch–Gordan multiplicity `mult(N_f, k)` of spin `S_k = N_f / 2 - k` in `(1/2)^{⊗ N_f}`.
-/
def spinMultiplicity (Nf k : ℕ) : ℕ :=
  if k = 0 then 1 else Nat.choose Nf k - Nat.choose Nf (k - 1)

/-- Definitional unfolding of `spinMultiplicity`. -/
theorem spinMultiplicity_def :
    spinMultiplicity = fun (Nf k : ℕ) ↦
      if k = 0 then 1 else Nat.choose Nf k - Nat.choose Nf (k - 1) :=
  (rfl)

@[simp, grind =]
theorem spinMultiplicity_apply (Nf k : ℕ) :
    spinMultiplicity Nf k = if k = 0 then 1 else Nat.choose Nf k - Nat.choose Nf (k - 1) :=
  (rfl)

/-- Spin-`S_k` partition function sum over `m ∈ {-S_k, ..., +S_k}`. -/
def spinPartitionNf (Nf k : ℕ) (Z_sec : ℤ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (Nf - 2 * k + 1), Z_sec (2 * ((k : ℤ) + j) - Nf)

/-- Definitional unfolding of `spinPartitionNf`. -/
theorem spinPartitionNf_def :
    spinPartitionNf = fun (Nf k : ℕ) Z_sec ↦
      ∑ j ∈ Finset.range (Nf - 2 * k + 1), Z_sec (2 * ((k : ℤ) + j) - Nf) :=
  (rfl)

@[simp, grind =]
theorem spinPartitionNf_apply (Nf k : ℕ) (Z_sec : ℤ → ℂ) :
    spinPartitionNf Nf k Z_sec =
      ∑ j ∈ Finset.range (Nf - 2 * k + 1), Z_sec (2 * ((k : ℤ) + j) - Nf) :=
  (rfl)

/-- `spinSector Nf 0 = spinMax Nf`. -/
theorem spinSector_zero (Nf : ℕ) : spinSector Nf 0 = spinMax Nf := by
  simp

/-- `spinSector Nf (Nf / 2) = spinMin Nf`. -/
theorem spinSector_half (Nf : ℕ) : spinSector Nf (Nf / 2) = spinMin Nf := by
  simp only [spinSector_apply, spinMin_apply]
  rcases Nat.even_or_odd Nf with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte]
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    push_cast; ring
  · have hodd : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    push_cast; ring

private theorem choose_pred_le_of_le_half {Nf k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Nf / 2) :
    Nat.choose Nf (k - 1) ≤ Nat.choose Nf k := by
  have hk_le : k ≤ Nf := hk2.trans (Nat.div_le_self Nf 2)
  have hrec := Nat.choose_succ_right_eq Nf (k - 1)
  rw [Nat.sub_add_cancel hk1] at hrec
  have hle_rhs : k ≤ Nf - (k - 1) := by omega
  nlinarith [Nat.zero_le (Nat.choose Nf k)]

/-- Exact spin–Grassmann partition-function equivalence for arbitrary sector partition functions
`Z_sec : ℤ → ℂ`. -/
theorem spin_grassmann_equivalence (Nf : ℕ) (Z_sec : ℤ → ℂ) :
    ∑ k ∈ Finset.range (Nf / 2 + 1), (spinMultiplicity Nf k : ℂ) * spinPartitionNf Nf k Z_sec =
      thermalPartitionNf Nf Z_sec := by
  let S : ℕ → ℂ := fun k ↦
    if 2 * k ≤ Nf then ∑ j ∈ Finset.range (Nf - 2 * k + 1), Z_sec (2 * ((k : ℤ) + j) - Nf)
    else 0
  have hS_eq : ∀ k ∈ Finset.range (Nf / 2 + 1), spinPartitionNf Nf k Z_sec = S k := by
    intro k hk
    have hk2 : 2 * k ≤ Nf := by have := Finset.mem_range.mp hk; omega
    dsimp [S]
    simp only [hk2, ↓reduceIte, spinPartitionNf_apply]
  have hLHS :
      ∑ k ∈ Finset.range (Nf / 2 + 1), (spinMultiplicity Nf k : ℂ) * spinPartitionNf Nf k Z_sec =
        ∑ k ∈ Finset.range (Nf / 2 + 1), (Nat.choose Nf k : ℂ) * (S k - S (k + 1)) := by
    have h1 : ∀ k ∈ Finset.range (Nf / 2 + 1),
        (spinMultiplicity Nf k : ℂ) * spinPartitionNf Nf k Z_sec =
          (Nat.choose Nf k : ℂ) * S k -
            (if k = 0 then (0 : ℂ) else (Nat.choose Nf (k - 1) : ℂ) * S k) := by
      intro k hk
      rw [hS_eq k hk]
      rcases eq_or_ne k 0 with rfl | hne
      · simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hne
        have hk2 : k ≤ Nf / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hle := choose_pred_le_of_le_half hk1 hk2
        simp only [spinMultiplicity_apply, hne, ↓reduceIte, Nat.cast_sub hle]
        ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have hshift :
        ∑ k ∈ Finset.range (Nf / 2 + 1),
            (if k = 0 then (0 : ℂ) else (Nat.choose Nf (k - 1) : ℂ) * S k) =
          ∑ k ∈ Finset.range (Nf / 2 + 1), (Nat.choose Nf k : ℂ) * S (k + 1) := by
      rw [Finset.sum_range_succ' (fun k ↦ if k = 0 then (0 : ℂ) else
        (Nat.choose Nf (k - 1) : ℂ) * S k) (Nf / 2)]
      simp only [↓reduceIte, add_zero]
      have hS_top : S (Nf / 2 + 1) = 0 := by
        have hnot : ¬2 * (Nf / 2 + 1) ≤ Nf := by omega
        dsimp [S]; simp only [hnot, ↓reduceIte]
      rw [Finset.sum_range_succ (fun k ↦ (Nat.choose Nf k : ℂ) * S (k + 1)) (Nf / 2), hS_top,
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hLHS, thermalPartitionNf_apply]
  have hdiff_lt : ∀ k : ℕ, 2 * k < Nf →
      S k - S (k + 1) = Z_sec (2 * (k : ℤ) - Nf) + Z_sec (2 * ((Nf - k : ℕ) : ℤ) - Nf) := by
    intro k hk
    dsimp [S]
    simp only [hk.le, ↓reduceIte]
    by_cases h2 : 2 * (k + 1) ≤ Nf
    · simp only [h2, ↓reduceIte]
      rw [show Nf - 2 * k + 1 = (Nf - 2 * (k + 1) + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : (∑ x ∈ Finset.range (Nf - 2 * (k + 1) + 1),
          Z_sec (2 * ((k : ℤ) + ↑(x + 1)) - Nf)) =
          ∑ j ∈ Finset.range (Nf - 2 * (k + 1) + 1), Z_sec (2 * ((k : ℤ) + 1 + j) - Nf) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1; push_cast; ring
      have htop : (2 * ((k : ℤ) + ↑(Nf - 2 * (k + 1) + 1 + 1)) - Nf) =
          2 * ((Nf - k : ℕ) : ℤ) - Nf := by omega
      have hbot : (2 * ((k : ℤ) + ↑(0 : ℕ)) - Nf) = 2 * (k : ℤ) - Nf := by simp
      rw [hmid, htop, hbot]
      ring
    · simp only [h2, ↓reduceIte]
      have h1 : Nf - 2 * k + 1 = 2 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have htop : (2 * ((k : ℤ) + ↑(1 : ℕ)) - Nf) = 2 * ((Nf - k : ℕ) : ℤ) - Nf := by omega
      rw [htop]
      simp
  rcases Nat.even_or_odd Nf with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf, Finset.sum_range_succ]
    have hlast : S m - S (m + 1) = Z_sec (2 * (m : ℤ) - ↑(m + m)) := by
      have hle : 2 * m ≤ m + m := by omega
      have hnot : ¬2 * (m + 1) ≤ m + m := by omega
      dsimp [S]
      simp only [hle, hnot, ↓reduceIte, show m + m - 2 * m + 1 = 1 by omega]
      simp
    rw [hlast]
    have hfront :
        ∑ k ∈ Finset.range m, (Nat.choose (m + m) k : ℂ) * (S k - S (k + 1)) =
          ∑ k ∈ Finset.range m, (Nat.choose (m + m) k : ℂ) * Z_sec (2 * (k : ℤ) - ↑(m + m)) +
            ∑ k ∈ Finset.range m,
              (Nat.choose (m + m) (m + m - k) : ℂ) *
                Z_sec (2 * ((m + m - k : ℕ) : ℤ) - ↑(m + m)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : 2 * k < m + m := by have := Finset.mem_range.mp hk; omega
      have hsym : Nat.choose (m + m) (m + m - k) = Nat.choose (m + m) k :=
        Nat.choose_symm (by omega)
      rw [hdiff_lt k hlt, hsym]
      ring
    rw [hfront]
    have htail :
        ∑ k ∈ Finset.range m,
            (Nat.choose (m + m) (m + m - k) : ℂ) *
              Z_sec (2 * ((m + m - k : ℕ) : ℤ) - ↑(m + m)) =
          ∑ j ∈ Finset.range m,
            (Nat.choose (m + m) (m + 1 + j) : ℂ) *
              Z_sec (2 * ((m + 1 + j : ℕ) : ℤ) - ↑(m + m)) := by
      refine Finset.sum_bij (fun k _ ↦ m - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        have heq : m + 1 + (m - 1 - k) = m + m - k := by omega
        rw [heq]
    rw [htail]
    let g : ℕ → ℂ := fun j ↦ (Nat.choose (m + m) j : ℂ) * Z_sec (2 * (j : ℤ) - ↑(m + m))
    change (∑ k ∈ Finset.range m, g k) + (∑ j ∈ Finset.range m, g (m + 1 + j)) + g m =
      ∑ j ∈ Finset.range (m + m + 1), g j
    rw [show m + m + 1 = (m + 1) + m by ring]
    conv_rhs => rw [Finset.sum_range_add, Finset.sum_range_succ]
    ring
  · have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf]
    have hsplit :
        ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m + 1) k : ℂ) * (S k - S (k + 1)) =
          ∑ k ∈ Finset.range (m + 1),
              (Nat.choose (2 * m + 1) k : ℂ) * Z_sec (2 * (k : ℤ) - ↑(2 * m + 1)) +
            ∑ k ∈ Finset.range (m + 1),
              (Nat.choose (2 * m + 1) (2 * m + 1 - k) : ℂ) *
                Z_sec (2 * ((2 * m + 1 - k : ℕ) : ℤ) - ↑(2 * m + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : 2 * k < 2 * m + 1 := by have := Finset.mem_range.mp hk; omega
      have hsym : Nat.choose (2 * m + 1) (2 * m + 1 - k) = Nat.choose (2 * m + 1) k :=
        Nat.choose_symm (by omega)
      rw [hdiff_lt k hlt, hsym]
      ring
    rw [hsplit]
    have htail :
        ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * m + 1) (2 * m + 1 - k) : ℂ) *
              Z_sec (2 * ((2 * m + 1 - k : ℕ) : ℤ) - ↑(2 * m + 1)) =
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (2 * m + 1) (m + 1 + j) : ℂ) *
              Z_sec (2 * ((m + 1 + j : ℕ) : ℤ) - ↑(2 * m + 1)) := by
      refine Finset.sum_bij (fun k _ ↦ m - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨m - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        have heq : m + 1 + (m - k) = 2 * m + 1 - k := by omega
        rw [heq]
    rw [htail]
    let g : ℕ → ℂ := fun j ↦ (Nat.choose (2 * m + 1) j : ℂ) * Z_sec (2 * (j : ℤ) - ↑(2 * m + 1))
    change (∑ k ∈ Finset.range (m + 1), g k) + (∑ j ∈ Finset.range (m + 1), g (m + 1 + j)) =
      ∑ j ∈ Finset.range (2 * m + 1 + 1), g j
    rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by ring]
    conv_rhs => rw [Finset.sum_range_add]

/-- Character specialization of the spin–Grassmann equivalence. -/
theorem spin_grassmann_character (Nf : ℕ) (A : ℂ) :
    ∑ k ∈ Finset.range (Nf / 2 + 1),
        (spinMultiplicity Nf k : ℂ) * wzSpinCharacter (Nf - 2 * k) A =
      (2 * Complex.cosh A) ^ Nf := by
  have heq := spin_grassmann_equivalence Nf (fun m ↦ Complex.exp ((m : ℂ) * A))
  have hL :
      ∑ k ∈ Finset.range (Nf / 2 + 1),
          (spinMultiplicity Nf k : ℂ) * spinPartitionNf Nf k (fun m ↦ Complex.exp ((m : ℂ) * A)) =
        ∑ k ∈ Finset.range (Nf / 2 + 1),
          (spinMultiplicity Nf k : ℂ) * wzSpinCharacter (Nf - 2 * k) A := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 * k ≤ Nf := by have := Finset.mem_range.mp hk; omega
    congr 1
    simp only [spinPartitionNf_apply, wzSpinCharacter_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [Nat.cast_sub hk2]
    push_cast; ring
  have hR : thermalPartitionNf Nf (fun m ↦ Complex.exp ((m : ℂ) * A)) =
      (2 * Complex.cosh A) ^ Nf := by
    rw [thermalPartitionNf_apply, two_mul_cosh_pow_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; push_cast; ring
  rw [← hL, ← hR, heq]

/-- Dimension identity `∑_{k=0}^{⌊N_f/2⌋} mult(N_f, k) * (N_f - 2k + 1) = 2 ^ N_f`. -/
theorem sum_spinMultiplicity_mul_dim (Nf : ℕ) :
    ∑ k ∈ Finset.range (Nf / 2 + 1), spinMultiplicity Nf k * (Nf - 2 * k + 1) = 2 ^ Nf := by
  have h := spin_grassmann_character Nf 0
  have hL :
      ∑ k ∈ Finset.range (Nf / 2 + 1),
          (spinMultiplicity Nf k : ℂ) * wzSpinCharacter (Nf - 2 * k) 0 =
        ((∑ k ∈ Finset.range (Nf / 2 + 1),
          spinMultiplicity Nf k * (Nf - 2 * k + 1) : ℕ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wzSpinCharacter_zero_arg]
  have hR : (2 * Complex.cosh 0) ^ Nf = ((2 ^ Nf : ℕ) : ℂ) := by
    simp
  rw [hL, hR] at h
  exact_mod_cast h

/-! ### §III.C: N = 1 SUSY algebra, L²(ℝ) normalizability, and QES polynomial invariance -/

/-- Supercharge `Q = (ℏ d/dx + W') ψ_-` acting on `(ℝ → ℂ) × (ℝ → ℂ)`. -/
def susyQ (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (0, fun x ↦ (ℏ : ℂ) * deriv f.1 x + (W' x : ℂ) * f.1 x)

/-- Definitional unfolding of `susyQ`. -/
theorem susyQ_def :
    susyQ = fun (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) ↦
      (0, fun x ↦ (ℏ : ℂ) * deriv f.1 x + (W' x : ℂ) * f.1 x) :=
  (rfl)

@[simp, grind =]
theorem susyQ_apply (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) :
    susyQ W' ℏ f = (0, fun x ↦ (ℏ : ℂ) * deriv f.1 x + (W' x : ℂ) * f.1 x) :=
  (rfl)

/-- Adjoint supercharge `Q† = (-ℏ d/dx + W') ψ_+` acting on `(ℝ → ℂ) × (ℝ → ℂ)`. -/
def susyQAdj (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun x ↦ -(ℏ : ℂ) * deriv f.2 x + (W' x : ℂ) * f.2 x, 0)

/-- Definitional unfolding of `susyQAdj`. -/
theorem susyQAdj_def :
    susyQAdj = fun (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) ↦
      (fun x ↦ -(ℏ : ℂ) * deriv f.2 x + (W' x : ℂ) * f.2 x, 0) :=
  (rfl)

@[simp, grind =]
theorem susyQAdj_apply (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) :
    susyQAdj W' ℏ f = (fun x ↦ -(ℏ : ℂ) * deriv f.2 x + (W' x : ℂ) * f.2 x, 0) :=
  (rfl)

/-- Supersymmetric Hamiltonian `H = (1 / 2) {Q, Q†}` on `(ℝ → ℂ) × (ℝ → ℂ)`. -/
def susyHam (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (1 / 2 : ℂ) • (susyQ W' ℏ (susyQAdj W' ℏ f) + susyQAdj W' ℏ (susyQ W' ℏ f))

/-- Definitional unfolding of `susyHam`. -/
theorem susyHam_def :
    susyHam = fun (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) ↦
      (1 / 2 : ℂ) • (susyQ W' ℏ (susyQAdj W' ℏ f) + susyQAdj W' ℏ (susyQ W' ℏ f)) :=
  (rfl)

@[simp, grind =]
theorem susyHam_apply (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) :
    susyHam W' ℏ f =
      (1 / 2 : ℂ) • (susyQ W' ℏ (susyQAdj W' ℏ f) + susyQAdj W' ℏ (susyQ W' ℏ f)) :=
  (rfl)

/-- Nilpotency `Q² = 0` of the SUSY supercharge. -/
theorem susyQ_comp_susyQ (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) :
    susyQ W' ℏ (susyQ W' ℏ f) = 0 := by
  ext x <;> simp

/-- Nilpotency `(Q†)² = 0` of the adjoint SUSY supercharge. -/
theorem susyQAdj_comp_susyQAdj (W' : ℝ → ℝ) (ℏ : ℝ) (f : (ℝ → ℂ) × (ℝ → ℂ)) :
    susyQAdj W' ℏ (susyQAdj W' ℏ f) = 0 := by
  ext x <;> simp

/-- Diagonal decomposition of the first component of `susyHam` (`p = -1` sector). -/
theorem susyHam_fst_eq {W' W'' : ℝ → ℝ} {ℏ x : ℝ} {f : (ℝ → ℂ) × (ℝ → ℂ)}
    (hf1 : ContDiff ℝ 2 f.1) (hW' : HasDerivAt W' (W'' x) x) :
    (susyHam W' ℏ f).1 x =
      -(ℏ ^ 2 / 2 : ℂ) * deriv (deriv f.1) x +
        (quantumDeformedPotential W' W'' ℏ (-1) x : ℂ) * f.1 x := by
  have hd1 : HasDerivAt f.1 (deriv f.1 x) x :=
    (hf1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (deriv f.1) (deriv (deriv f.1) x) x :=
    (hf1.differentiable_deriv_two).differentiableAt.hasDerivAt
  have hW'C : HasDerivAt (fun y ↦ (W' y : ℂ)) (W'' x : ℂ) x := hW'.ofReal_comp
  have hfull : HasDerivAt (fun y ↦ (ℏ : ℂ) * deriv f.1 y + (W' y : ℂ) * f.1 y)
      ((ℏ : ℂ) * deriv (deriv f.1) x + ((W'' x : ℂ) * f.1 x + (W' x : ℂ) * deriv f.1 x)) x :=
    (hd2.const_mul (ℏ : ℂ)).add (hW'C.mul hd1)
  simp only [susyHam_apply, Prod.smul_fst, Prod.fst_add, susyQ_apply, susyQAdj_apply,
    zero_add, Pi.smul_apply, smul_eq_mul, hfull.deriv, quantumDeformedPotential_apply]
  push_cast
  ring

/-- Diagonal decomposition of the second component of `susyHam` (`p = +1` sector). -/
theorem susyHam_snd_eq {W' W'' : ℝ → ℝ} {ℏ x : ℝ} {f : (ℝ → ℂ) × (ℝ → ℂ)}
    (hf2 : ContDiff ℝ 2 f.2) (hW' : HasDerivAt W' (W'' x) x) :
    (susyHam W' ℏ f).2 x =
      -(ℏ ^ 2 / 2 : ℂ) * deriv (deriv f.2) x +
        (quantumDeformedPotential W' W'' ℏ 1 x : ℂ) * f.2 x := by
  have hd1 : HasDerivAt f.2 (deriv f.2 x) x :=
    (hf2.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (deriv f.2) (deriv (deriv f.2) x) x :=
    (hf2.differentiable_deriv_two).differentiableAt.hasDerivAt
  have hW'C : HasDerivAt (fun y ↦ (W' y : ℂ)) (W'' x : ℂ) x := hW'.ofReal_comp
  have hfull : HasDerivAt (fun y ↦ -(ℏ : ℂ) * deriv f.2 y + (W' y : ℂ) * f.2 y)
      (-(ℏ : ℂ) * deriv (deriv f.2) x + ((W'' x : ℂ) * f.2 x + (W' x : ℂ) * deriv f.2 x)) x :=
    (hd2.const_mul (-(ℏ : ℂ))).add (hW'C.mul hd1)
  simp only [susyHam_apply, Prod.smul_snd, Prod.snd_add, susyQ_apply, susyQAdj_apply,
    add_zero, Pi.smul_apply, smul_eq_mul, hfull.deriv, quantumDeformedPotential_apply]
  push_cast
  ring

/-- The state `(exp (-W / ℏ), 0)` is annihilated by `susyQ` when `W' = deriv W`. -/
theorem susyQ_ground_annihilated {W W' : ℝ → ℝ} {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (hW : ∀ x, HasDerivAt W (W' x) x) :
    susyQ W' ℏ (fun x ↦ Complex.exp (-(W x : ℂ) / ℏ), 0) = 0 := by
  ext x
  · simp
  · have hdW : HasDerivAt (fun y ↦ -(W y : ℂ) / ℏ) (-(W' x : ℂ) / ℏ) x :=
      ((hW x).ofReal_comp.neg).div_const (ℏ : ℂ)
    have hdexp : HasDerivAt (fun y ↦ Complex.exp (-(W y : ℂ) / ℏ))
        (Complex.exp (-(W x : ℂ) / ℏ) * (-(W' x : ℂ) / ℏ)) x :=
      hdW.cexp
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    simp only [susyQ_apply, Prod.snd_zero, Pi.zero_apply, hdexp.deriv]
    field_simp [hℏC]
    ring

/-- The state `(0, exp (+W / ℏ))` is annihilated by `susyQAdj` when `W' = deriv W`. -/
theorem susyQAdj_ground_annihilated {W W' : ℝ → ℝ} {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (hW : ∀ x, HasDerivAt W (W' x) x) :
    susyQAdj W' ℏ (0, fun x ↦ Complex.exp ((W x : ℂ) / ℏ)) = 0 := by
  ext x
  · have hdW : HasDerivAt (fun y ↦ (W y : ℂ) / ℏ) ((W' x : ℂ) / ℏ) x :=
      (hW x).ofReal_comp.div_const (ℏ : ℂ)
    have hdexp : HasDerivAt (fun y ↦ Complex.exp ((W y : ℂ) / ℏ))
        (Complex.exp ((W x : ℂ) / ℏ) * ((W' x : ℂ) / ℏ)) x :=
      hdW.cexp
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    simp only [susyQAdj_apply, Prod.fst_zero, Pi.zero_apply, hdexp.deriv]
    field_simp [hℏC]
    ring
  · simp

/-- Zero-energy SUSY ground state `(exp (-W / ℏ), 0)` is annihilated by `susyHam`. -/
theorem susyHam_ground_fst_zero {W W' : ℝ → ℝ} {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (hW : ∀ x, HasDerivAt W (W' x) x) :
    susyHam W' ℏ (fun x ↦ Complex.exp (-(W x : ℂ) / ℏ), 0) = 0 := by
  have hq : susyQ W' ℏ (fun x ↦ Complex.exp (-(W x : ℂ) / ℏ), 0) = 0 :=
    susyQ_ground_annihilated hℏ hW
  have hqa : susyQAdj W' ℏ (fun x ↦ Complex.exp (-(W x : ℂ) / ℏ), 0) = 0 := by
    ext x <;> simp
  rw [susyHam_apply, hq, hqa]
  ext x <;> simp

/-- Zero-energy SUSY ground state `(0, exp (+W / ℏ))` is annihilated by `susyHam`. -/
theorem susyHam_ground_snd_zero {W W' : ℝ → ℝ} {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (hW : ∀ x, HasDerivAt W (W' x) x) :
    susyHam W' ℏ (0, fun x ↦ Complex.exp ((W x : ℂ) / ℏ)) = 0 := by
  have hqa : susyQAdj W' ℏ (0, fun x ↦ Complex.exp ((W x : ℂ) / ℏ)) = 0 :=
    susyQAdj_ground_annihilated hℏ hW
  have hq : susyQ W' ℏ (0, fun x ↦ Complex.exp ((W x : ℂ) / ℏ)) = 0 := by
    ext x <;> simp
  rw [susyHam_apply, hqa, hq]
  ext x <;> simp

private theorem not_integrableOn_of_one_le_measurable {f : ℝ → ℝ} {s : Set ℝ}
    (hsm : MeasurableSet s) (hs : MeasureTheory.volume s = ⊤) (h1 : ∀ x ∈ s, 1 ≤ f x)
    (hf : MeasureTheory.Integrable f) : False := by
  have hfm : MeasureTheory.IntegrableOn f s := hf.integrableOn
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) s := by
    refine hfm.mono' MeasureTheory.aestronglyMeasurable_const ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hsm] with x hx
    have hfx := h1 x hx
    rw [Real.norm_eq_abs, abs_of_nonneg zero_le_one]
    exact hfx
  rw [MeasureTheory.integrableOn_const_iff] at hconst
  rcases hconst with h0 | hlt
  · simp at h0
  · exact hlt.ne hs

/-- Triple-well normalizability (`e^{-W/ℏ} ∈ L²(ℝ)`): `exp (-2 * twSuperpotential x / ℏ)` is
integrable on `ℝ` for every `0 < ℏ` (unbroken SUSY / QES). -/
theorem integrable_exp_neg_two_twSuperpotential_div {ℏ : ℝ} (hℏ : 0 < ℏ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-2 * twSuperpotential x / ℏ)) := by
  have hdom : MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (3 / ℏ) * Real.exp (-|x| / ℏ)) := by
    refine MeasureTheory.Integrable.const_mul ?_ _
    have hiic : MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-|x| / ℏ)) (Set.Iic 0) := by
      have h0 := integrableOn_exp_mul_Iic (div_pos one_pos hℏ) 0
      refine h0.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
      rw [Set.mem_Iic] at hx
      rw [abs_of_nonpos hx]; ring_nf
    have hioi : MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-|x| / ℏ)) (Set.Ioi 0) := by
      have h0 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos one_pos hℏ)) 0
      refine h0.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      rw [Set.mem_Ioi] at hx
      rw [abs_of_pos hx]; ring_nf
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hiic.union hioi
  have hcont : Continuous fun x : ℝ ↦ Real.exp (-2 * twSuperpotential x / ℏ) := by
    simp only [twSuperpotential_apply]
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  have hbound : |x| - 3 ≤ 2 * twSuperpotential x := by
    rw [twSuperpotential_apply]
    by_cases hx : |x| ≤ 2
    · have hsq : 0 ≤ (x ^ 2 - 1) ^ 2 := sq_nonneg _
      nlinarith
    · have hx2 : 2 ≤ |x| := le_of_not_ge hx
      have hxsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hxsq]
      nlinarith [sq_nonneg (|x| - 2), sq_nonneg (|x| ^ 2 - 3)]
  have hexp_le : Real.exp (-2 * twSuperpotential x / ℏ) ≤
      Real.exp (3 / ℏ) * Real.exp (-|x| / ℏ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : (-2 * twSuperpotential x) / ℏ ≤ (3 - |x|) / ℏ :=
      div_le_div_of_nonneg_right (by linarith) hℏ.le
    linarith [show -2 * twSuperpotential x / ℏ = (-2 * twSuperpotential x) / ℏ by ring,
      show 3 / ℏ + -|x| / ℏ = (3 - |x|) / ℏ by ring]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hexp_le

/-- Triple-well non-normalizability of the `+W` state: `exp (2 * twSuperpotential x / ℏ)` is not
integrable on `ℝ` for any `0 < ℏ`. -/
theorem not_integrable_exp_two_twSuperpotential_div {ℏ : ℝ} (hℏ : 0 < ℏ) :
    ¬MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (2 * twSuperpotential x / ℏ)) := by
  intro hf
  refine not_integrableOn_of_one_le_measurable (s := Set.Ici (2 : ℝ))
    measurableSet_Ici Real.volume_Ici (fun x hx ↦ ?_) hf
  rw [Set.mem_Ici] at hx
  rw [Real.one_le_exp_iff]
  have htw : 0 ≤ twSuperpotential x := by
    rw [twSuperpotential_apply]
    have hfac : (1 / 8 : ℝ) * x ^ 4 - (1 / 4) * x ^ 2 = (1 / 8) * x ^ 2 * (x ^ 2 - 2) := by ring
    rw [hfac]
    exact mul_nonneg (by positivity) (by nlinarith)
  exact div_nonneg (mul_nonneg two_pos.le htw) hℏ.le

/-- Double-well non-normalizability of `-W`: `exp (-2 * dwSuperpotential x / ℏ)` is not
integrable on `ℝ` for any `0 < ℏ` (broken SUSY / pseudo-QES). -/
theorem not_integrable_exp_neg_two_dwSuperpotential_div {ℏ : ℝ} (hℏ : 0 < ℏ) :
    ¬MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-2 * dwSuperpotential x / ℏ)) := by
  intro hf
  refine not_integrableOn_of_one_le_measurable (s := Set.Iic (-1 : ℝ))
    measurableSet_Iic Real.volume_Iic (fun x hx ↦ ?_) hf
  rw [Set.mem_Iic] at hx
  rw [Real.one_le_exp_iff]
  have hdw : dwSuperpotential x ≤ 0 := by
    have hfac : dwSuperpotential x = x * ((1 / 3) * x ^ 2 - 1 / 4) := by
      rw [dwSuperpotential_apply]; ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
  exact div_nonneg (by linarith) hℏ.le

/-- Double-well non-normalizability of `+W`: `exp (2 * dwSuperpotential x / ℏ)` is not
integrable on `ℝ` for any `0 < ℏ` (broken SUSY / pseudo-QES). -/
theorem not_integrable_exp_two_dwSuperpotential_div {ℏ : ℝ} (hℏ : 0 < ℏ) :
    ¬MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (2 * dwSuperpotential x / ℏ)) := by
  intro hf
  refine not_integrableOn_of_one_le_measurable (s := Set.Ici (1 : ℝ))
    measurableSet_Ici Real.volume_Ici (fun x hx ↦ ?_) hf
  rw [Set.mem_Ici] at hx
  rw [Real.one_le_exp_iff]
  have hdw : 0 ≤ dwSuperpotential x := by
    have hfac : dwSuperpotential x = x * ((1 / 3) * x ^ 2 - 1 / 4) := by
      rw [dwSuperpotential_apply]; ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by nlinarith)
  exact div_nonneg (mul_nonneg two_pos.le hdw) hℏ.le

/-- Similarity-transformed QES gauge Hamiltonian acting on polynomials `P ∈ ℝ[X]`. -/
def qesGaugeHam (W' W'' : Polynomial ℝ) (ℏ p : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  -Polynomial.C (ℏ ^ 2 / 2) * Polynomial.derivative (Polynomial.derivative P) +
    Polynomial.C ℏ * W' * Polynomial.derivative P +
    Polynomial.C (ℏ * (p + 1) / 2) * W'' * P

/-- Definitional unfolding of `qesGaugeHam`. -/
theorem qesGaugeHam_def :
    qesGaugeHam = fun W' W'' ℏ p P ↦
      -Polynomial.C (ℏ ^ 2 / 2) * Polynomial.derivative (Polynomial.derivative P) +
        Polynomial.C ℏ * W' * Polynomial.derivative P +
        Polynomial.C (ℏ * (p + 1) / 2) * W'' * P :=
  (rfl)

@[simp, grind =]
theorem qesGaugeHam_apply (W' W'' : Polynomial ℝ) (ℏ p : ℝ) (P : Polynomial ℝ) :
    qesGaugeHam W' W'' ℏ p P =
      -Polynomial.C (ℏ ^ 2 / 2) * Polynomial.derivative (Polynomial.derivative P) +
        Polynomial.C ℏ * W' * Polynomial.derivative P +
        Polynomial.C (ℏ * (p + 1) / 2) * W'' * P :=
  (rfl)

/-- Double-well QES polynomial subspace invariance: for `W' = X^2 - 1/4`, `W'' = 2 * X`, and
`p = -(n + 1)`, `qesGaugeHam` maps `{P : natDegree P ≤ n}` into itself. -/
theorem qesGaugeHam_dw_natDegree_le {n : ℕ} {ℏ : ℝ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ n) :
    (qesGaugeHam (Polynomial.X ^ 2 - Polynomial.C (1 / 4)) (Polynomial.C 2 * Polynomial.X)
      ℏ (-((n : ℝ) + 1)) P).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hP0 : ∀ k, n < k → P.coeff k = 0 :=
    (Polynomial.natDegree_le_iff_coeff_eq_zero).mp hdeg
  have hq :
      qesGaugeHam (Polynomial.X ^ 2 - Polynomial.C (1 / 4)) (Polynomial.C 2 * Polynomial.X)
        ℏ (-((n : ℝ) + 1)) P =
        -(Polynomial.C (ℏ ^ 2 / 2) * Polynomial.derivative (Polynomial.derivative P)) +
          Polynomial.C ℏ * (Polynomial.X ^ 2 * Polynomial.derivative P) -
          Polynomial.C (ℏ / 4) * Polynomial.derivative P +
          Polynomial.C (-ℏ * (n : ℝ)) * (Polynomial.X * P) := by
    rw [qesGaugeHam_apply]
    have hc1 : Polynomial.C ℏ * Polynomial.C (1 / 4 : ℝ) = Polynomial.C (ℏ / 4) := by
      rw [← Polynomial.C_mul]; congr 1; ring
    have h1 : Polynomial.C ℏ * (Polynomial.X ^ 2 - Polynomial.C (1 / 4)) *
        Polynomial.derivative P =
        Polynomial.C ℏ * (Polynomial.X ^ 2 * Polynomial.derivative P) -
          Polynomial.C (ℏ / 4) * Polynomial.derivative P := by
      calc
        Polynomial.C ℏ * (Polynomial.X ^ 2 - Polynomial.C (1 / 4)) * Polynomial.derivative P
          = (Polynomial.C ℏ * Polynomial.X ^ 2 - Polynomial.C ℏ * Polynomial.C (1 / 4)) *
              Polynomial.derivative P := by rw [mul_sub]
        _ = Polynomial.C ℏ * (Polynomial.X ^ 2 * Polynomial.derivative P) -
              Polynomial.C (ℏ / 4) * Polynomial.derivative P := by
            rw [sub_mul, hc1, mul_assoc (Polynomial.C ℏ)]
    have hc2 : Polynomial.C (ℏ * (-((n : ℝ) + 1) + 1) / 2) * Polynomial.C (2 : ℝ) =
        Polynomial.C (-ℏ * (n : ℝ)) := by
      rw [← Polynomial.C_mul]; congr 1; ring
    have h2 : Polynomial.C (ℏ * (-((n : ℝ) + 1) + 1) / 2) * (Polynomial.C 2 * Polynomial.X) * P =
        Polynomial.C (-ℏ * (n : ℝ)) * (Polynomial.X * P) := by
      rw [← mul_assoc (Polynomial.C _), hc2, mul_assoc]
    rw [h1, h2]
    ring
  rw [hq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  have hc2 : (Polynomial.derivative (Polynomial.derivative P)).coeff m = 0 := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, hP0 (m + 1 + 1) (by omega)]
    ring
  have hc1 : (Polynomial.derivative P).coeff m = 0 := by
    rw [Polynomial.coeff_derivative, hP0 (m + 1) (by omega)]
    ring
  rw [hc2, hc1, mul_zero, neg_zero, mul_zero, sub_zero, zero_add]
  have hxP : (Polynomial.X * P).coeff m = P.coeff (m - 1) := by
    calc
      (Polynomial.X * P).coeff m = (Polynomial.X * P).coeff ((m - 1) + 1) := by congr 1; omega
      _ = P.coeff (m - 1) := Polynomial.coeff_X_mul P (m - 1)
  rw [hxP]
  by_cases hmeq : m = n + 1
  · subst hmeq
    cases n with
    | zero => simp
    | succ k =>
      have h2le : 2 ≤ k + 1 + 1 := by omega
      simp only [h2le, ↓reduceIte]
      rw [show k + 1 + 1 - 2 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega,
        Polynomial.coeff_derivative]
      push_cast; ring
  · have ha : (if 2 ≤ m then (Polynomial.derivative P).coeff (m - 2) else 0) = 0 := by
      split_ifs with h2
      · rw [Polynomial.coeff_derivative, hP0 (m - 2 + 1) (by omega), zero_mul]
      · rfl
    have hb : P.coeff (m - 1) = 0 := hP0 (m - 1) (by omega)
    rw [ha, hb, mul_zero, mul_zero, add_zero]

private theorem coeff_eq_zero_of_parity {n k : ℕ} {P : Polynomial ℝ}
    (hpar : P.comp (-Polynomial.X) = (-1 : ℝ) ^ n • P) (hk : (-1 : ℝ) ^ k ≠ (-1 : ℝ) ^ n) :
    P.coeff k = 0 := by
  have h1 : (P.comp (-Polynomial.X)).coeff k = ((-1 : ℝ) ^ n • P).coeff k := by rw [hpar]
  have hcomp : (P.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
    rw [show -Polynomial.X = Polynomial.C (-1 : ℝ) * Polynomial.X by simp,
      Polynomial.comp_C_mul_X_coeff]
    ring
  rw [hcomp, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h1
  by_contra hc
  exact hk (mul_right_cancel₀ hc h1)

/-- Triple-well QES polynomial subspace invariance: for `W' = (1/2) * X * (X^2 - 1)`,
`W'' = (3/2) * X^2 - 1/2`, and `p = twParamOfQReal (-(n + 2))`, `qesGaugeHam` preserves both
`natDegree P ≤ n` and parity `P.comp (-X) = (-1) ^ n • P`. -/
theorem qesGaugeHam_tw_natDegree_le_and_parity {n : ℕ} {ℏ : ℝ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ n) (hpar : P.comp (-Polynomial.X) = (-1 : ℝ) ^ n • P) :
    let W' : Polynomial ℝ := Polynomial.C (1 / 2) * Polynomial.X * (Polynomial.X ^ 2 - 1)
    let W'' : Polynomial ℝ := Polynomial.C (3 / 2) * Polynomial.X ^ 2 - Polynomial.C (1 / 2)
    let p : ℝ := twParamOfQReal (-((n : ℤ) + 2))
    (qesGaugeHam W' W'' ℏ p P).natDegree ≤ n ∧
      (qesGaugeHam W' W'' ℏ p P).comp (-Polynomial.X) =
        (-1 : ℝ) ^ n • qesGaugeHam W' W'' ℏ p P := by
  dsimp only
  set W' : Polynomial ℝ := Polynomial.C (1 / 2) * Polynomial.X * (Polynomial.X ^ 2 - 1)
  set W'' : Polynomial ℝ := Polynomial.C (3 / 2) * Polynomial.X ^ 2 - Polynomial.C (1 / 2)
  set p : ℝ := twParamOfQReal (-((n : ℤ) + 2))
  have hp1 : p + 1 = -(2 * (n : ℝ) / 3) := by
    dsimp [p]; simp only [twParamOfQReal_apply]; push_cast; ring
  constructor
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hP0 : ∀ k, n < k → P.coeff k = 0 :=
      (Polynomial.natDegree_le_iff_coeff_eq_zero).mp hdeg
    have hq :
        qesGaugeHam W' W'' ℏ p P =
          -(Polynomial.C (ℏ ^ 2 / 2) * Polynomial.derivative (Polynomial.derivative P)) +
            Polynomial.C (ℏ / 2) * (Polynomial.X ^ 3 * Polynomial.derivative P) -
            Polynomial.C (ℏ / 2) * (Polynomial.X * Polynomial.derivative P) +
            Polynomial.C (-ℏ * (n : ℝ) / 2) * (Polynomial.X ^ 2 * P) -
            Polynomial.C (-ℏ * (n : ℝ) / 6) * P := by
      rw [qesGaugeHam_apply]
      have h1 : Polynomial.C ℏ * W' * Polynomial.derivative P =
          Polynomial.C (ℏ / 2) * (Polynomial.X ^ 3 * Polynomial.derivative P) -
            Polynomial.C (ℏ / 2) * (Polynomial.X * Polynomial.derivative P) := by
        dsimp [W']
        have hch : Polynomial.C ℏ * Polynomial.C (1 / 2 : ℝ) = Polynomial.C (ℏ / 2) := by
          rw [← Polynomial.C_mul]; congr 1; ring
        have hmul : Polynomial.C ℏ *
            (Polynomial.C (1 / 2) * Polynomial.X * (Polynomial.X ^ 2 - 1)) =
            Polynomial.C (ℏ / 2) * (Polynomial.X ^ 3 - Polynomial.X) := by
          rw [← mul_assoc (Polynomial.C ℏ), ← mul_assoc (Polynomial.C ℏ), hch]
          ring
        rw [hmul, mul_sub, sub_mul, mul_assoc (Polynomial.C (ℏ / 2)),
          mul_assoc (Polynomial.C (ℏ / 2))]
      have h2 : Polynomial.C (ℏ * (p + 1) / 2) * W'' * P =
          Polynomial.C (-ℏ * (n : ℝ) / 2) * (Polynomial.X ^ 2 * P) -
            Polynomial.C (-ℏ * (n : ℝ) / 6) * P := by
        dsimp [W'']
        have hc1 : Polynomial.C (ℏ * (p + 1) / 2) * Polynomial.C (3 / 2 : ℝ) =
            Polynomial.C (-ℏ * (n : ℝ) / 2) := by
          rw [← Polynomial.C_mul, hp1]; congr 1; ring
        have hc2 : Polynomial.C (ℏ * (p + 1) / 2) * Polynomial.C (1 / 2 : ℝ) =
            Polynomial.C (-ℏ * (n : ℝ) / 6) := by
          rw [← Polynomial.C_mul, hp1]; congr 1; ring
        calc
          Polynomial.C (ℏ * (p + 1) / 2) *
              (Polynomial.C (3 / 2) * Polynomial.X ^ 2 - Polynomial.C (1 / 2)) * P
            = (Polynomial.C (ℏ * (p + 1) / 2) * Polynomial.C (3 / 2) * Polynomial.X ^ 2 -
                Polynomial.C (ℏ * (p + 1) / 2) * Polynomial.C (1 / 2)) * P := by
              rw [mul_sub, ← mul_assoc (Polynomial.C _) (Polynomial.C (3 / 2))]
          _ = Polynomial.C (-ℏ * (n : ℝ) / 2) * (Polynomial.X ^ 2 * P) -
                Polynomial.C (-ℏ * (n : ℝ) / 6) * P := by
              rw [sub_mul, hc1, hc2, mul_assoc (Polynomial.C (-ℏ * (n : ℝ) / 2))]
      rw [h1, h2]
      ring
    rw [hq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have hc2 : (Polynomial.derivative (Polynomial.derivative P)).coeff m = 0 := by
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, hP0 (m + 1 + 1) (by omega)]
      ring
    have hcm : P.coeff m = 0 := hP0 m hm
    rw [hc2, hcm, mul_zero, neg_zero, zero_add, mul_zero, sub_zero]
    have hXP : (Polynomial.X * Polynomial.derivative P).coeff m =
        (Polynomial.derivative P).coeff (m - 1) := by
      calc
        (Polynomial.X * Polynomial.derivative P).coeff m
          = (Polynomial.X * Polynomial.derivative P).coeff ((m - 1) + 1) := by congr 1; omega
        _ = (Polynomial.derivative P).coeff (m - 1) :=
          Polynomial.coeff_X_mul (Polynomial.derivative P) (m - 1)
    have hxp : (Polynomial.derivative P).coeff (m - 1) = 0 := by
      rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by omega, hcm, zero_mul]
    rw [hXP, hxp, mul_zero, sub_zero]
    by_cases hm2 : m = n + 2
    · subst hm2
      cases n with
      | zero => simp
      | succ k =>
        have h3le : 3 ≤ k + 1 + 2 := by omega
        have h2le : 2 ≤ k + 1 + 2 := by omega
        simp only [h3le, h2le, ↓reduceIte]
        rw [show k + 1 + 2 - 3 = k by omega, show k + 1 + 2 - 2 = k + 1 by omega,
          Polynomial.coeff_derivative]
        push_cast; ring
    · by_cases hm1eq : m = n + 1
      · subst hm1eq
        cases n with
        | zero => simp
        | succ k =>
          have hk_ne : (-1 : ℝ) ^ k ≠ (-1 : ℝ) ^ (k + 1) := by
            intro heq
            rw [pow_succ] at heq
            have hz : (-1 : ℝ) ^ k = 0 := by linarith
            exact pow_ne_zero k (by norm_num) hz
          have hck : P.coeff k = 0 := coeff_eq_zero_of_parity hpar hk_ne
          have h3 : (if 3 ≤ k + 1 + 1 then (Polynomial.derivative P).coeff (k + 1 + 1 - 3)
              else 0) = 0 := by
            split_ifs with h3
            · rw [Polynomial.coeff_derivative, show k + 1 + 1 - 3 + 1 = k by omega, hck, zero_mul]
            · rfl
          have h2 : (if 2 ≤ k + 1 + 1 then P.coeff (k + 1 + 1 - 2) else 0) = 0 := by
            rw [ite_eq_left_iff.mpr (fun hneg ↦ False.elim (hneg (by omega))),
              show k + 1 + 1 - 2 = k by omega, hck]
          rw [h3, h2, mul_zero, mul_zero, add_zero]
      · have ha : (if 3 ≤ m then (Polynomial.derivative P).coeff (m - 3) else 0) = 0 := by
          split_ifs with h3
          · rw [Polynomial.coeff_derivative, hP0 (m - 3 + 1) (by omega), zero_mul]
          · rfl
        have hb : (if 2 ≤ m then P.coeff (m - 2) else 0) = 0 := by
          split_ifs with h2
          · exact hP0 (m - 2) (by omega)
          · rfl
        rw [ha, hb, mul_zero, mul_zero, add_zero]
  · have hW'comp : W'.comp (-Polynomial.X) = -W' := by
      dsimp [W']
      simp [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp]
    have hW''comp : W''.comp (-Polynomial.X) = W'' := by
      dsimp [W'']
      simp [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp]
    have hderiv1 : (Polynomial.derivative P).comp (-Polynomial.X) =
        -((-1 : ℝ) ^ n • Polynomial.derivative P) := by
      have hc := Polynomial.derivative_comp P (-Polynomial.X)
      rw [hpar, Polynomial.derivative_smul, Polynomial.derivative_neg, Polynomial.derivative_X,
        neg_one_mul] at hc
      exact neg_injective (by rw [neg_neg]; exact hc.symm)
    have hderiv2 : (Polynomial.derivative (Polynomial.derivative P)).comp (-Polynomial.X) =
        (-1 : ℝ) ^ n • Polynomial.derivative (Polynomial.derivative P) := by
      have hc := Polynomial.derivative_comp (Polynomial.derivative P) (-Polynomial.X)
      rw [hderiv1, Polynomial.derivative_neg, Polynomial.derivative_smul,
        Polynomial.derivative_neg, Polynomial.derivative_X, neg_one_mul] at hc
      exact neg_injective hc.symm
    simp only [qesGaugeHam_apply, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.neg_comp,
      Polynomial.C_comp, hW'comp, hW''comp, hderiv1, hderiv2, hpar]
    simp only [Polynomial.smul_eq_C_mul]
    ring

end Papers.arxiv_2111_05922
