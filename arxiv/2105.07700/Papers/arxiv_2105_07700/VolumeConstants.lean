module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Properties of a
   Regular Simplex Inscribed into a Ball", arXiv:2105.07700v1, https://arxiv.org/abs/2105.07700v1,
   DOI: https://doi.org/10.18255/1818-1015-2021-2-186-197. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2105_07700.MinimalEllipsoid

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume Constants $\varkappa_n$, $\sigma_n$, $K_n$, and Corollary 1

Section 3 (part 2) of Mikhail Nevskii, *On Properties of a Regular Simplex Inscribed into a Ball*
(`arXiv:2105.07700`): closed-form formulas for the unit-ball volume $\varkappa_n$, the inscribed
regular simplex volume $\sigma_n$, and the universal ratio $K_n = \varkappa_n / \sigma_n =
\mathrm{vol}(E) / \mathrm{vol}(S)$, Corollary 1 ($\|P\|_E = \|P'\|_{B_n}$), and
the boundary maximum-point characterization on the minimal ellipsoid $E$.

## Main declarations

* `kappa`, `sigma`, `volRatioK`: $\varkappa_n$, $\sigma_n$, and $K_n = \varkappa_n / \sigma_n$.
* `kappa_two_mul`, `kappa_two_mul_add_one`, `kappa_two_mul_add_one_factorial`: even/odd closed
  forms for $\varkappa_n$.
* `volRatioK_eq_gamma`, `volRatioK_two_mul`, `volRatioK_two_mul_add_one`: Gamma and even/odd
  closed forms for $K_n$.
* `volume_unitBallRegSimplex`, `volume_minimalEllipsoid_eq_volRatioK_mul`: volume of an inscribed
  regular simplex and $\mathrm{vol}(E) = K_n \mathrm{vol}(S)$.
* `corollary_1_norm_minimalEllipsoid` (Corollary 1): $\|P\|_E = \|P'\|_{B_n}$.
* `remark_max_points_minimalEllipsoid`: boundary maximum points of $\lambda(x)$ on $E$.

## Source correspondence

* Section 3 (formulas for $\varkappa_n$, $\sigma_n$, $K_n$), Corollary 1,
  and the remark following Corollary 1.

## Formalization notes

* Section 3 (display formula for $K_{2m+1}$): the source writes
  $K_{2m+1} = 2^{m + 1/2} (2 - \frac{1}{m+1})^{m + 1/2} \pi^m m!$, omitting the factor
  $1/\sqrt{2(m+1)}$ coming from $\sqrt{n+1} = \sqrt{2m+2}$ in $\sigma_{2m+1}$. The sharp identity
  is $K_{2m+1} = \frac{2^m}{\sqrt{m+1}} (2 - \frac{1}{m+1})^{m + 1/2} \pi^m m!$, proved in
  `volRatioK_two_mul_add_one`, with counterexample at $m = 0$ ($n = 1$) in
  `volRatioK_two_mul_add_one_source_counterexample`.
-/

public section

noncomputable section

open Finset MeasureTheory Module Metric
open scoped ENNReal InnerProductSpace Matrix Nat Pointwise

namespace Papers.arxiv_2105_07700

-- ## Volume constants $\varkappa_n$, $\sigma_n$, and $K_n$

/-- The volume $\varkappa_n = \mathrm{vol}(B_n) = \frac{\pi^{n/2}}{\Gamma(n/2 + 1)}$ of the
$n$-dimensional unit Euclidean ball. -/
def kappa (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (n : ℕ) :
    kappa n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  unfold kappa; rfl

/-- The volume $\sigma_n = \frac{1}{n!} \sqrt{n + 1} \left(\frac{n + 1}{n}\right)^{n/2}$ of a
regular $n$-simplex inscribed in the unit ball $B_n$. -/
def sigma (n : ℕ) : ℝ :=
  (1 / (n.factorial : ℝ)) * Real.sqrt ((n : ℝ) + 1) *
    (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / 2)

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (n : ℕ) :
    sigma n = (1 / (n.factorial : ℝ)) * Real.sqrt ((n : ℝ) + 1) *
      (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / 2) := by
  unfold sigma; rfl

/-- The universal volume ratio $K_n := \varkappa_n / \sigma_n = \mathrm{vol}(E) /
\mathrm{vol}(S)$ between the minimal ellipsoid $E$ and any $n$-simplex $S$. -/
def volRatioK (n : ℕ) : ℝ :=
  kappa n / sigma n

/-- Definitional unfolding of `volRatioK`. -/
theorem volRatioK_def (n : ℕ) : volRatioK n = kappa n / sigma n := by
  unfold volRatioK; rfl

theorem kappa_pos (n : ℕ) : 0 < kappa n := by
  unfold kappa
  have hGamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem sigma_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sigma n := by
  unfold sigma
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

theorem volRatioK_pos {n : ℕ} (hn : 1 ≤ n) : 0 < volRatioK n :=
  div_pos (kappa_pos n) (sigma_pos hn)

/-- For $n \ge 1$, the Lebesgue volume of $B_n$ equals $\varkappa_n$. -/
theorem volume_unitBall_eq_kappa {n : ℕ} (hn : 1 ≤ n) :
    (volume (unitBall n)).toReal = kappa n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [unitBall_def, EuclideanSpace.volume_closedBall, Fintype.card_fin]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  unfold kappa
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
  congr 1
  ring

/-- Even-dimension closed form $\varkappa_{2m} = \frac{\pi^m}{m!}$. -/
theorem kappa_two_mul (m : ℕ) :
    kappa (2 * m) = Real.pi ^ m / (m.factorial : ℝ) := by
  unfold kappa
  push_cast
  have h2 : (2 * (m : ℝ)) / 2 = (m : ℝ) := by ring
  rw [h2, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]

/-- Odd-dimension double-factorial closed form
$\varkappa_{2m+1} = \frac{2^{m+1} \pi^m}{(2m+1)!!}$. -/
theorem kappa_two_mul_add_one (m : ℕ) :
    kappa (2 * m + 1) = 2 ^ (m + 1) * Real.pi ^ m / ((2 * m + 1)‼ : ℝ) := by
  have : Nonempty (Fin (2 * m + 1)) := ⟨⟨0, by omega⟩⟩
  have h1 : (volume (unitBall (2 * m + 1))).toReal = kappa (2 * m + 1) :=
    volume_unitBall_eq_kappa (by omega)
  have h2 := InnerProductSpace.volume_closedBall_of_dim_odd
    (E := EuclideanSpace ℝ (Fin (2 * m + 1))) (k := m) (by simp) 0 1
  simp only [ENNReal.ofReal_one, one_pow, one_mul, finrank_euclideanSpace, Fintype.card_fin] at h2
  rw [← h1, unitBall_def, h2, ENNReal.toReal_ofReal (by positivity), mul_comm (2 ^ (m + 1))]

/-- Odd-dimension factorial closed form $\varkappa_{2m+1} = \frac{2 (m!) (4 \pi)^m}{(2m+1)!}$. -/
theorem kappa_two_mul_add_one_factorial (m : ℕ) :
    kappa (2 * m + 1) =
      2 * (m.factorial : ℝ) * (4 * Real.pi) ^ m / ((2 * m + 1).factorial : ℝ) := by
  rw [kappa_two_mul_add_one]
  have hfac : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1)‼ : ℝ) * (2 ^ m * (m.factorial : ℝ)) := by
    have hnat : (2 * m + 1).factorial = (2 * m + 1)‼ * (2 ^ m * m.factorial) := by
      rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
    exact_mod_cast hnat
  rw [hfac, mul_pow]
  have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 m]
  rw [h4]
  have hne1 : ((2 * m + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hne3 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hne1, hne2, hne3]
  ring

/-- General Gamma-function formula for $K_n = \frac{\varkappa_n}{\sigma_n}$ ($n \ge 1$):
$K_n = \frac{n! \, (\pi n)^{n/2}}{\Gamma(n/2 + 1) \, (n + 1)^{(n+1)/2}}$. -/
theorem volRatioK_eq_gamma {n : ℕ} (hn : 1 ≤ n) :
    volRatioK n =
      (n.factorial : ℝ) * (Real.pi * (n : ℝ)) ^ ((n : ℝ) / 2) /
        (Real.Gamma ((n : ℝ) / 2 + 1) * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) := by
  unfold volRatioK kappa sigma
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hGam_ne : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [Real.mul_rpow Real.pi_nonneg hn_pos.le,
    Real.div_rpow hn1_pos.le hn_pos.le, Real.sqrt_eq_rpow]
  have hpow_n1 : ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) =
      ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add hn1_pos]
    congr 1; ring
  rw [hpow_n1]
  have hne1 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hne2 : ((n : ℝ) + 1) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have hne3 : (n : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  field_simp [hfac_ne, hGam_ne, hne1, hne2, hne3]

/-- Even-dimension formula $K_{2m} = \frac{(2m)! (2\pi m)^m}{m! (2m+1)^{m + 1/2}}$ ($m \ge 1$). -/
theorem volRatioK_two_mul {m : ℕ} (hm : 1 ≤ m) :
    volRatioK (2 * m) =
      ((2 * m).factorial : ℝ) * (2 * Real.pi * (m : ℝ)) ^ m /
        ((m.factorial : ℝ) * (2 * (m : ℝ) + 1) ^ ((m : ℝ) + 1 / 2)) := by
  rw [volRatioK_eq_gamma (by omega)]
  push_cast
  have h2 : (2 * (m : ℝ)) / 2 = (m : ℝ) := by ring
  rw [h2, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  congr 1
  · congr 1; ring
  · congr 2; ring

/-- Repaired odd-dimension formula
$K_{2m+1} = \frac{2^m}{\sqrt{m+1}} \left(2 - \frac{1}{m+1}\right)^{m + 1/2} \pi^m m!$.
(In `arXiv:2105.07700` Section 3, the prefactor is printed as $2^{m + 1/2}$, omitting the
denominator $\sqrt{2(m+1)}$ from $\sigma_{2m+1}$.) -/
theorem volRatioK_two_mul_add_one (m : ℕ) :
    volRatioK (2 * m + 1) =
      ((2 : ℝ) ^ m / Real.sqrt ((m : ℝ) + 1)) *
        (2 - 1 / ((m : ℝ) + 1)) ^ ((m : ℝ) + 1 / 2) *
        Real.pi ^ m * (m.factorial : ℝ) := by
  unfold volRatioK sigma
  rw [kappa_two_mul_add_one_factorial]
  push_cast
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hfrac : (2 * (m : ℝ) + 1 + 1) / (2 * (m : ℝ) + 1) =
      (2 * ((m : ℝ) + 1)) / (2 * (m : ℝ) + 1) := by ring
  have hsub : 2 - 1 / ((m : ℝ) + 1) = (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) := by
    field_simp [hm1_pos.ne']; ring
  rw [hfrac, hsub, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.div_rpow (by positivity) h2m1_pos.le,
    Real.div_rpow h2m1_pos.le hm1_pos.le,
    Real.mul_rpow zero_le_two hm1_pos.le]
  have hpow_m1 : ((m : ℝ) + 1) ^ ((m : ℝ) + 1 / 2) =
      ((m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2) := by congr 1; ring
  have hpow_2m1 : (2 * (m : ℝ) + 1) ^ ((m : ℝ) + 1 / 2) =
      (2 * (m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2) := by congr 1; ring
  have h2m2_eq : (2 * (m : ℝ) + 1 + 1) ^ (1 / 2 : ℝ) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    rw [show 2 * (m : ℝ) + 1 + 1 = 2 * ((m : ℝ) + 1) by ring,
      Real.mul_rpow zero_le_two hm1_pos.le]
  rw [hpow_m1, hpow_2m1, h2m2_eq, mul_pow]
  have h4 : (4 : ℝ) ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4]
  have h2_num : (2 : ℝ) * 2 ^ (2 * m) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 * (m : ℝ) + 1) / 2) * (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add zero_lt_two,
      ← Real.rpow_add zero_lt_two,
      show (1 / 2 : ℝ) + (2 * (m : ℝ) + 1) / 2 + (m : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_natCast, pow_succ']
  have hfac_ne : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne1 : (2 * (m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2) ≠ 0 := by positivity
  have hne2 : ((m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2) ≠ 0 := by positivity
  have hne3 : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hne4 : (2 : ℝ) ^ ((2 * (m : ℝ) + 1) / 2) ≠ 0 := by positivity
  have hne5 : ((m : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  calc 2 * (m.factorial : ℝ) * (2 ^ (2 * m) * Real.pi ^ m) / ((2 * m + 1).factorial : ℝ) /
        (1 / ((2 * m + 1).factorial : ℝ) *
          ((2 : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 / 2 : ℝ)) *
          (2 ^ ((2 * (m : ℝ) + 1) / 2) * ((m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2) /
            (2 * (m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2)))
      = ((2 * 2 ^ (2 * m)) * (m.factorial : ℝ) * Real.pi ^ m *
          (2 * (m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2)) /
          ((2 : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) *
            2 ^ ((2 * (m : ℝ) + 1) / 2) * ((m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2)) := by
        field_simp [hfac_ne, hne1, hne2, hne3, hne4, hne5]
    _ = ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ (1 / 2 : ℝ)) *
          ((2 * (m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2) /
            ((m : ℝ) + 1) ^ ((2 * (m : ℝ) + 1) / 2)) *
          Real.pi ^ m * (m.factorial : ℝ) := by
        rw [h2_num]
        field_simp [hne1, hne2, hne3, hne4, hne5]

/-- Counterexample at $m = 0$ ($n = 1$) to the printed source formula for $K_{2m+1}$ in Section 3
of `arXiv:2105.07700`: $K_1 = 1$, whereas $2^{1/2} (2 - 1)^{1/2} \pi^0 0! = \sqrt{2} \neq 1$. -/
theorem volRatioK_two_mul_add_one_source_counterexample :
    volRatioK (2 * 0 + 1) ≠
      2 ^ ((0 : ℝ) + 1 / 2) * (2 - 1 / ((0 : ℝ) + 1)) ^ ((0 : ℝ) + 1 / 2) *
        Real.pi ^ 0 * ((0 : ℕ).factorial : ℝ) := by
  have hlhs : volRatioK (2 * 0 + 1) = 1 := by
    rw [volRatioK_two_mul_add_one 0]
    norm_num
  have hrhs :
      2 ^ ((0 : ℝ) + 1 / 2) * (2 - 1 / ((0 : ℝ) + 1)) ^ ((0 : ℝ) + 1 / 2) *
        Real.pi ^ 0 * ((0 : ℕ).factorial : ℝ) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hlhs, hrhs]
  intro h
  have hsq : (1 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := congr_arg (· ^ 2) h
  rw [one_pow, Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

/-- Determinant of the rank-one perturbation $I_n - c \mathbf{1} \mathbf{1}^T$ equals $1 - n c$. -/
private theorem det_one_sub_const_one_mul_one {n : ℕ} (c : ℝ) :
    (1 - Matrix.of fun _ _ : Fin n ↦ c).det = 1 - (n : ℝ) * c := by
  rcases n with _ | m
  · simp
  · let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1 - Matrix.of fun _ _ ↦ c
    let M1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = Fin.last m then 1 - ((m : ℝ) + 1) * c else M i j
    have hstep1 : M.det = M1.det := by
      suffices h : ∀ k : ℕ, (hk : k ≤ m) →
          M.det = (Matrix.of fun i j ↦
            if i = Fin.last m then
              M (Fin.last m) j +
                ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < k), M r.castSucc j
            else M i j).det by
        rw [h m le_rfl]
        congr 1; ext i j
        simp only [M1, Matrix.of_apply]
        split_ifs with hi
        · subst hi
          have hfilt_univ : Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < m) = Finset.univ := by
            ext r; simp
          rw [hfilt_univ]
          by_cases hj : j = Fin.last m
          · subst hj
            have hsum : ∑ r : Fin m, M r.castSucc (Fin.last m) = -(m : ℝ) * c := by
              have ht (r : Fin m) : M r.castSucc (Fin.last m) = -c := by
                simp [M, (Fin.castSucc_lt_last r).ne]
              simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            have hlast : M (Fin.last m) (Fin.last m) = 1 - c := by simp [M]
            rw [hlast, hsum]; ring
          · have hlast : M (Fin.last m) j = -c := by simp [M, Ne.symm hj]
            obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have hj₀ : M j₀.castSucc j₀.castSucc = 1 - c := by simp [M]
            have her :
                ∑ r ∈ Finset.univ.erase j₀, M r.castSucc j₀.castSucc = -((m - 1 : ℕ) : ℝ) * c := by
              have ht (r : Fin m) (hr : r ∈ Finset.univ.erase j₀) :
                  M r.castSucc j₀.castSucc = -c := by
                simp [M, Fin.castSucc_inj, Finset.ne_of_mem_erase hr]
              rw [Finset.sum_congr rfl ht, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              ring
            have hm1 : 1 ≤ m := Fin.pos j₀
            rw [hlast, hj₀, her, Nat.cast_sub hm1, Nat.cast_one]
            ring
        · rfl
      intro k hk
      induction k with
      | zero =>
        congr 1; ext i j
        simp only [Finset.filter_false_of_mem (fun _ _ ↦ Nat.not_lt_zero _), Finset.sum_empty,
          add_zero, Matrix.of_apply]
        split_ifs with hi
        · subst hi; rfl
        · rfl
      | succ k ihk =>
        rw [ihk (Nat.le_of_succ_le hk)]
        let r₀ : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
        have hr₀_ne : Fin.last m ≠ r₀.castSucc := (Fin.castSucc_lt_last r₀).ne'
        let Mk := Matrix.of fun i j ↦
          if i = Fin.last m then
            M (Fin.last m) j +
              ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < k), M r.castSucc j
          else M i j
        have hadd := Matrix.det_updateRow_add_smul_self Mk hr₀_ne (1 : ℝ)
        rw [one_smul] at hadd
        rw [← hadd]
        congr 1; ext i j
        simp only [Matrix.updateRow_apply, Pi.add_apply, Mk, Matrix.of_apply]
        by_cases hi : i = Fin.last m
        · simp only [hi, ite_true]
          rw [ite_eq_right (fun h ↦ absurd h.symm hr₀_ne)]
          have hfilt : Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < k + 1) =
              insert r₀ (Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < k)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, r₀]
            omega
          have hr₀_not_mem : r₀ ∉ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < k) := by
            simp [r₀]
          rw [hfilt, Finset.sum_insert hr₀_not_mem]
          ring
        · simp only [hi, ite_false]
    let M2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦ if j = Fin.last m then M1 i (Fin.last m) else M1 i j - M1 i (Fin.last m)
    have hstep2 : M1.det = M2.det := by
      suffices h : ∀ k : ℕ, (hk : k ≤ m) →
          M1.det = (Matrix.of fun i j ↦
            if j ≠ Fin.last m ∧ (j : ℕ) < k then M1 i j - M1 i (Fin.last m) else M1 i j).det by
        rw [h m le_rfl]
        congr 1; ext i j
        simp only [M2, Matrix.of_apply]
        by_cases hj : j = Fin.last m
        · simp [hj]
        · have hlt : (j : ℕ) < m :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hj (Fin.ext h))
          simp [hj, hlt]
      intro k hk
      induction k with
      | zero =>
        congr 1; ext i j
        simp only [Nat.not_lt_zero, and_false, ite_false, Matrix.of_apply]
      | succ k ihk =>
        rw [ihk (Nat.le_of_succ_le hk)]
        let c₀ : Fin (m + 1) := (⟨k, Nat.lt_of_succ_le hk⟩ : Fin m).castSucc
        have hc₀_ne : c₀ ≠ Fin.last m := (Fin.castSucc_lt_last _).ne
        let Nc := Matrix.of fun i j ↦
          if j ≠ Fin.last m ∧ (j : ℕ) < k then M1 i j - M1 i (Fin.last m) else M1 i j
        have hadd := Matrix.det_updateCol_add_smul_self Nc hc₀_ne (-1 : ℝ)
        rw [← hadd]
        congr 1; ext i j
        simp only [Matrix.updateCol_apply, smul_eq_mul, neg_one_mul, Nc, Matrix.of_apply]
        by_cases hj : j = c₀
        · subst hj
          have hc₀_not_lt : ¬ (c₀ ≠ Fin.last m ∧ (c₀ : ℕ) < k) := by simp [c₀]
          have hlast_not : ¬ (Fin.last m ≠ Fin.last m ∧ (Fin.last m : ℕ) < k) := by simp
          have hc₀_lt1 : c₀ ≠ Fin.last m ∧ (c₀ : ℕ) < k + 1 := ⟨hc₀_ne, by simp [c₀]⟩
          simp only [ite_true, hc₀_not_lt, ite_false, hlast_not, hc₀_lt1, and_true]
          split_ifs; ring
        · simp only [hj, ite_false]
          have hiff : (j ≠ Fin.last m ∧ (j : ℕ) < k) ↔ (j ≠ Fin.last m ∧ (j : ℕ) < k + 1) := by
            refine and_congr_right fun _ ↦ ?_
            have hjk_ne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext (by simpa [c₀] using h))
            omega
          simp only [hiff]
    have hut : M2.IsUpperTriangular := by
      intro i j hji
      have hj_ne : j ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hji (Fin.le_last i))
      have hij_ne : i ≠ j := ne_of_gt hji
      simp only [M2, Matrix.of_apply, hj_ne, ite_false, M1, M, Matrix.sub_apply,
        Matrix.one_apply, hij_ne]
      split_ifs <;> ring
    rw [hstep1, hstep2, Matrix.det_of_isUpperTriangular hut, Fin.prod_univ_castSucc]
    have hdiag (i : Fin m) : M2 i.castSucc i.castSucc = 1 := by
      simp [M2, M1, M, (Fin.castSucc_lt_last i).ne]
    simp_rw [hdiag, Finset.prod_const_one, one_mul]
    simp [M2, M1]

/-- The Lebesgue volume of the regular simplex inscribed in the unit ball $B_n$ ($n \ge 1$) is
$\sigma_n = \frac{1}{n!} \sqrt{n + 1} \left(\frac{n + 1}{n}\right)^{n/2}$. -/
theorem volume_unitBallRegSimplex {n : ℕ} (hn : 1 ≤ n) :
    (volume (unitBallRegSimplex n hn).closedInterior).toReal = sigma n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let c₀ : ℝ := (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)
  let oneVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let M : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.of fun _ _ ↦ c₀
  have hdetM : M.det = Real.sqrt ((n : ℝ) + 1) := by
    rw [det_one_sub_const_one_mul_one]
    dsimp only [c₀]
    field_simp [hn_pos.ne']
    ring
  let L' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x i - c₀ * ∑ j : Fin n, x j)
      map_add' := fun x y ↦ by
        ext i; simp [Finset.sum_add_distrib]; ring
      map_smul' := fun r x ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
  have hdetL' : LinearMap.det L' = Real.sqrt ((n : ℝ) + 1) := by
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    let b := eb.toBasis
    rw [← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b L' = M := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, eb.repr_apply_apply]
      simp only [L', M, eb, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hij : i = j <;> simp [hij]
    rw [hmat, hdetM]
  let eL' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { L' with
      invFun := fun y ↦ WithLp.toLp 2
        (fun i : Fin n ↦ y i + (c₀ / Real.sqrt ((n : ℝ) + 1)) * ∑ j : Fin n, y j)
      left_inv := fun x ↦ by
        ext i
        have hsum : ∑ j : Fin n, (x j - c₀ * ∑ k : Fin n, x k) =
            Real.sqrt ((n : ℝ) + 1) * ∑ j : Fin n, x j := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          dsimp only [c₀]
          field_simp [hn_pos.ne']
          ring
        simp only [L']
        rw [hsum]
        field_simp [(Real.sqrt_pos.mpr hn1_pos).ne']
        ring
      right_inv := fun y ↦ by
        ext i
        have hsum : ∑ j : Fin n, (y j + (c₀ / Real.sqrt ((n : ℝ) + 1)) * ∑ k : Fin n, y k) =
            (1 / Real.sqrt ((n : ℝ) + 1)) * ∑ j : Fin n, y j := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          dsimp only [c₀]
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn1_pos).ne']
          ring
        simp only [L']
        rw [hsum]
        field_simp [(Real.sqrt_pos.mpr hn1_pos).ne']
        ring }
  let F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eL'.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (c₀ • oneVec))
  let stdSimplex : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1}
  have himg_std : F '' stdSimplex = (nevskiiRegSimplex n hn).closedInterior := by
    ext y
    simp only [Set.mem_image, stdSimplex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      let w : Fin (n + 1) → ℝ := Fin.lastCases (1 - ∑ i : Fin n, x i) (fun i ↦ x i)
      refine ⟨w, ?_, fun j ↦ ?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last]
        ring
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [w, Fin.lastCases_last, Set.mem_Icc, sub_nonneg, hx1, true_and,
            sub_le_self_iff]
          exact Finset.sum_nonneg fun i _ ↦ hx0 i
        · simp only [w, Fin.lastCases_castSucc, Set.mem_Icc, hx0 i, true_and]
          exact (Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ i)).trans hx1
      · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by
            rw [Fin.sum_univ_castSucc]
            simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last]; ring),
          Fin.sum_univ_castSucc]
        ext i
        have hL'x (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
            (L' v).ofLp i = v.ofLp i - c₀ * ∑ j : Fin n, v.ofLp j := rfl
        simp only [F, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
          eL', LinearEquiv.coe_mk, AffineEquiv.vaddConst_apply, vadd_eq_add, oneVec,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hL'x, WithLp.ofLp_sum, Finset.sum_apply,
          Fin.lastCases_castSucc, Fin.lastCases_last, nevskiiRegSimplex_points,
          nevskiiRegVertex_castSucc, nevskiiRegVertex_last_apply, PiLp.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          w, c₀]
        ring
    · rintro ⟨w, hw1, hw01, rfl⟩
      let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ w i.castSucc)
      have hx_sum : ∑ i : Fin n, x i = 1 - w (Fin.last n) := by
        rw [Fin.sum_univ_castSucc] at hw1
        dsimp only [x]
        linarith
      refine ⟨x, ⟨fun i ↦ (hw01 i.castSucc).1, ?_⟩, ?_⟩
      · rw [hx_sum]; linarith [(hw01 (Fin.last n)).1]
      · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fin.sum_univ_castSucc]
        ext i
        have hL'x (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
            (L' v).ofLp i = v.ofLp i - c₀ * ∑ j : Fin n, v.ofLp j := rfl
        simp only [F, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
          eL', LinearEquiv.coe_mk, AffineEquiv.vaddConst_apply, vadd_eq_add, oneVec,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hL'x, WithLp.ofLp_sum, Finset.sum_apply,
          nevskiiRegSimplex_points, nevskiiRegVertex_castSucc, nevskiiRegVertex_last_apply,
          PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, c₀]
        rw [hx_sum]
        dsimp only [x]
        ring
  have hvol_std : volume stdSimplex = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
    suffices h : ∀ m : ℕ, (volume {x : Fin m → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}).toReal =
        1 / (m.factorial : ℝ) by
      have hmeas : MeasurableSet stdSimplex := by
        have hset : stdSimplex = (⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i}) ∩
            {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, x i ≤ 1} := by
          ext x; simp [stdSimplex]
        rw [hset]
        exact (MeasurableSet.iInter fun i ↦ measurableSet_le
          (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
          (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable).inter
          (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
            (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable)
            (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)))
      have hpres := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hmeas.nullMeasurableSet
      have hpre : (WithLp.toLp 2) ⁻¹' stdSimplex =
          {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := rfl
      rw [hpre] at hpres
      have hlt : volume {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} < ⊤ := by
        refine lt_of_le_of_lt
          (measure_mono (t := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 1) ?_) ?_
        · rintro x ⟨hx0, hx1⟩ i _
          refine ⟨hx0 i, ?_⟩
          calc x i ≤ ∑ j : Fin n, x j :=
                Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ i)
            _ ≤ 1 := hx1
        · rw [volume_pi_pi]
          simp [Real.volume_Icc]
      rw [← hpres, ← ENNReal.ofReal_toReal hlt.ne, h n]
    intro m
    induction m with
    | zero =>
      have huniv : {x : Fin 0 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} =
          Set.pi Set.univ (fun _ : Fin 0 ↦ Set.univ) := by
        ext x; simp
      rw [huniv, volume_pi_pi]
      simp
    | succ k ih =>
      let S_succ : Set (Fin (k + 1) → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
      let S_k : Set (Fin k → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}
      have hmeas_k : MeasurableSet S_k := by
        have hset : S_k = (⋂ i : Fin k, {y : Fin k → ℝ | 0 ≤ y i}) ∩
            {y : Fin k → ℝ | ∑ i : Fin k, y i ≤ 1} := by
          ext y; simp [S_k]
        rw [hset]
        exact (MeasurableSet.iInter fun i ↦ measurableSet_le
          (measurable_const : Measurable fun _ : Fin k → ℝ ↦ (0 : ℝ))
          (measurable_pi_apply i)).inter
          (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
            (measurable_const : Measurable fun _ : Fin k → ℝ ↦ (1 : ℝ)))
      have hmeas_succ : MeasurableSet S_succ := by
        have hset : S_succ = (⋂ i : Fin (k + 1), {x : Fin (k + 1) → ℝ | 0 ≤ x i}) ∩
            {x : Fin (k + 1) → ℝ | ∑ i : Fin (k + 1), x i ≤ 1} := by
          ext x; simp [S_succ]
        rw [hset]
        exact (MeasurableSet.iInter fun i ↦ measurableSet_le
          (measurable_const : Measurable fun _ : Fin (k + 1) → ℝ ↦ (0 : ℝ))
          (measurable_pi_apply i)).inter
          (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
            (measurable_const : Measurable fun _ : Fin (k + 1) → ℝ ↦ (1 : ℝ)))
      have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
      rw [← hmp.measure_preimage hmeas_succ.nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_apply (hmp.measurable hmeas_succ)]
      have hslice (t : ℝ) :
          volume (Prod.mk t ⁻¹'
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm ⁻¹' S_succ)) =
            if t ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - t) ^ k * volume S_k else 0 := by
        split_ifs with ht
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · rcases k with _ | k'
            · have huniv : Prod.mk (1 : ℝ) ⁻¹'
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm ⁻¹' S_succ) =
                  Set.univ := by
                ext y; simp [S_succ, MeasurableEquiv.piFinSuccAbove]
              have hSk_univ : S_k = Set.univ := by ext y; simp [S_k]
              rw [huniv, hSk_univ, sub_self, ENNReal.ofReal_zero, pow_zero, one_mul]
            · have hsub : Prod.mk (1 : ℝ) ⁻¹'
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 2) ↦ ℝ) 0).symm ⁻¹' S_succ) ⊆
                  {0} := by
                rintro y ⟨hy0, hy1⟩
                rw [Fin.sum_univ_succ] at hy1
                simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                  Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq] at hy0 hy1
                ext i
                simp only [Pi.zero_apply]
                have hyi0 : 0 ≤ y i := by simpa using hy0 i.succ
                have hsum0 : ∑ j : Fin (k' + 1), y j ≤ 0 := by linarith
                have hyi_le : y i ≤ ∑ j : Fin (k' + 1), y j :=
                  Finset.single_le_sum (fun j _ ↦ by simpa using hy0 j.succ) (Finset.mem_univ i)
                linarith
              have hvol0 : volume (Prod.mk (1 : ℝ) ⁻¹'
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 2) ↦ ℝ) 0).symm ⁻¹' S_succ)) =
                  0 :=
                measure_mono_null hsub (measure_singleton 0)
              rw [hvol0, sub_self, ENNReal.ofReal_zero, zero_pow (Nat.succ_ne_zero k'), zero_mul]
          · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
            have hset_eq : Prod.mk t ⁻¹'
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm ⁻¹' S_succ) =
                (1 - t) • S_k := by
              ext y
              simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
                Fin.insertNthEquiv_apply, Fin.insertNth_zero, S_succ, Set.mem_ofPred_eq,
                Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
                Set.mem_smul_set, S_k, cast_eq]
              constructor
              · rintro ⟨⟨_, hy0⟩, hy1⟩
                refine ⟨fun i ↦ y i / (1 - t), ⟨fun i ↦ div_nonneg (hy0 i) h1t_pos.le, ?_⟩, ?_⟩
                · rw [← Finset.sum_div, div_le_one h1t_pos]
                  linarith
                · ext i; exact mul_div_cancel₀ _ h1t_pos.ne'
              · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
                refine ⟨⟨ht.1, fun i ↦ mul_nonneg h1t_pos.le (hz0 i)⟩, ?_⟩
                simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
                nlinarith
            rw [hset_eq, Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin,
              abs_of_nonneg (pow_nonneg h1t_pos.le k), ENNReal.ofReal_pow h1t_pos.le]
        · have hemp : Prod.mk t ⁻¹'
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm ⁻¹' S_succ) =
              ∅ := by
            ext y
            simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv_apply, Fin.insertNth_zero, S_succ, Set.mem_ofPred_eq,
              Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
              Set.mem_empty_iff_false, iff_false, not_and, cast_eq]
            intro ⟨ht0, hy0⟩ hy1
            apply ht
            refine ⟨ht0, ?_⟩
            have hsum_nonneg : 0 ≤ ∑ i : Fin k, y i := Finset.sum_nonneg fun i _ ↦ hy0 i
            linarith
          rw [hemp, measure_empty]
      have hslice_ae : (fun t : ℝ ↦
          volume (Prod.mk t ⁻¹'
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm ⁻¹' S_succ)))
          =ᵐ[volume] Set.indicator (Set.Ico (0 : ℝ) 1)
            (fun t ↦ ENNReal.ofReal (1 - t) ^ k * volume S_k) := by
        have hdiff : {t : ℝ | t = 1}ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]
          exact measure_singleton 1
        filter_upwards [hdiff] with t ht_ne1
        simp only [Set.mem_compl_iff] at ht_ne1
        rw [hslice t]
        by_cases ht0 : 0 ≤ t
        · by_cases ht1 : t < 1
          · simp [ht0, ht1.le, ht1]
          · have ht_gt1 : 1 < t := lt_of_le_of_ne (not_lt.mp ht1) (Ne.symm ht_ne1)
            simp [not_le.mpr ht_gt1, not_lt.mpr ht_gt1.le]
        · simp [ht0]
      rw [lintegral_congr_ae hslice_ae, lintegral_indicator measurableSet_Ico]
      have hmul_const : ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - t) ^ k * volume S_k =
          (∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - t) ^ k) * volume S_k :=
        lintegral_mul_const (volume S_k)
          (Measurable.pow_const (ENNReal.measurable_ofReal.comp
            (measurable_const.sub measurable_id)) k)
      rw [hmul_const, ENNReal.toReal_mul, ih]
      have hint : (∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - t) ^ k).toReal =
          1 / ((k : ℝ) + 1) := by
        have hint_eq := ofReal_integral_eq_lintegral_ofReal (f := fun t : ℝ ↦ (1 - t) ^ k)
          (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
          ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦
            pow_nonneg (sub_nonneg.mpr ht.2.le) k)
        have hlint_eq : ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (1 - t) ^ k =
            ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ k) :=
          lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ico fun t ht ↦
            (ENNReal.ofReal_pow (sub_nonneg.mpr ht.2.le) k).symm)
        rw [hlint_eq, ← hint_eq,
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun t ht ↦
            pow_nonneg (sub_nonneg.mpr ht.2.le) k),
          integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ k) 1, sub_self, sub_zero,
          integral_pow, zero_pow (Nat.succ_ne_zero k), one_pow, sub_zero]
      rw [hint, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hvol_nevskii : (volume (nevskiiRegSimplex n hn).closedInterior).toReal =
      Real.sqrt ((n : ℝ) + 1) / (n.factorial : ℝ) := by
    have hFlin : F.linear.toLinearMap = L' := by ext x; rfl
    rw [← himg_std, Measure.addHaar_image_affineEquiv, hFlin, hdetL',
      abs_of_pos (Real.sqrt_pos.mpr hn1_pos), hvol_std,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (by positivity)]
    ring
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  have hreg_nev := isRegularInscribedSimplex_nevskiiRegSimplex hn
  obtain ⟨G, hG_pts, hG_ball⟩ := exists_affineEquiv_of_isRegularInscribedSimplex hn hreg_nev hreg₀
  have hmap_nev : (nevskiiRegSimplex n hn).map G.toAffineMap G.injective =
      unitBallRegSimplex n hn := Affine.Simplex.ext hG_pts
  let R : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos hn_pos hn1_pos)
  have hvol_ball_G : volume (G '' Metric.closedBall (nevskiiRegCenter n) R) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [hG_ball]
  rw [Measure.addHaar_image_affineEquiv, EuclideanSpace.volume_closedBall,
    EuclideanSpace.volume_closedBall, Fintype.card_fin] at hvol_ball_G
  have hdetG : |LinearMap.det G.linear.toLinearMap| = R⁻¹ ^ n := by
    have h1 := congr_arg ENNReal.toReal hvol_ball_G
    have hGam_nonneg : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by positivity
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal hR_pos.le, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul,
      ENNReal.toReal_ofReal hGam_nonneg] at h1
    have hGam_pos : 0 < Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
      have : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have h2 : |LinearMap.det G.linear.toLinearMap| * R ^ n = 1 :=
      mul_right_cancel₀ hGam_pos.ne' (by linarith)
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left h2
  have himg_closed : G '' (nevskiiRegSimplex n hn).closedInterior =
      (unitBallRegSimplex n hn).closedInterior := by
    have h1 := Affine.Simplex.closedInterior_map (nevskiiRegSimplex n hn)
      (f := G.toAffineMap) G.injective
    change ((nevskiiRegSimplex n hn).map G.toAffineMap G.injective).closedInterior =
      G '' (nevskiiRegSimplex n hn).closedInterior at h1
    rw [hmap_nev] at h1
    exact h1.symm
  rw [← himg_closed, Measure.addHaar_image_affineEquiv, hdetG, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hR_pos.le) n), hvol_nevskii]
  unfold sigma
  have hR_inv_pow : (R⁻¹) ^ n = (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) / 2) := by
    dsimp only [R]
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.inv_rpow (div_nonneg hn_pos.le hn1_pos.le),
      inv_div, ← Real.rpow_mul (div_nonneg hn1_pos.le hn_pos.le)]
    congr 1; ring
  rw [hR_inv_pow]
  ring

/-- Volume relation $\mathrm{vol}(E) = K_n \mathrm{vol}(S)$ between the minimal
ellipsoid $E$ and any nondegenerate $n$-simplex $S$ ($n \ge 1$). -/
theorem volume_minimalEllipsoid_eq_volRatioK_mul {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (volume (minimalEllipsoid hn s)).toReal =
      volRatioK n * (volume s.closedInterior).toReal := by
  let F := minimalEllipsoidAff hn s
  have hmap : (unitBallRegSimplex n hn).map F.toAffineMap F.injective = s :=
    Affine.Simplex.ext (minimalEllipsoidAff_apply_vertex hn s)
  have himg_s : F '' (unitBallRegSimplex n hn).closedInterior = s.closedInterior := by
    have h1 := Affine.Simplex.closedInterior_map (unitBallRegSimplex n hn)
      (f := F.toAffineMap) F.injective
    change ((unitBallRegSimplex n hn).map F.toAffineMap F.injective).closedInterior =
      F '' (unitBallRegSimplex n hn).closedInterior at h1
    rw [hmap] at h1
    exact h1.symm
  rw [minimalEllipsoid_def, ← himg_s, Measure.addHaar_image_affineEquiv,
    Measure.addHaar_image_affineEquiv, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), volume_unitBall_eq_kappa hn,
    volume_unitBallRegSimplex hn, volRatioK]
  have hsig_ne : sigma n ≠ 0 := (sigma_pos hn).ne'
  field_simp [hsig_ne]

-- ## Corollary 1 and Remark after Corollary 1

/-- **Corollary 1**: Suppose $S$ is a nondegenerate $n$-simplex ($n \ge 1$) with
minimal ellipsoid $E$, and $S'$ is an arbitrary regular simplex inscribed into $B_n$. If $P : C(E)
\to \Pi_1(\mathbb{R}^n)$ and $P' : C(B_n) \to \Pi_1(\mathbb{R}^n)$ are the interpolation
projectors with nodes at the vertices of $S$ and $S'$ respectively, then
$\|P\|_E = \|P'\|_{B_n}$. -/
theorem corollary_1_norm_minimalEllipsoid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    (hs' : IsRegularInscribedSimplex s' 0 1)
    (hsE : ∀ j : Fin (n + 1), s.points j ∈ minimalEllipsoid hn s)
    (hs'B : ∀ j : Fin (n + 1), s'.points j ∈ Metric.closedBall 0 1) :
    let : CompactSpace (minimalEllipsoid hn s) :=
      isCompact_iff_compactSpace.mp (minimalEllipsoid_isCompact hn s)
    ‖interpProjector s (minimalEllipsoid hn s) hsE‖ =
      ‖interpProjector s' (Metric.closedBall 0 1) hs'B‖ := by
  intro _
  let F := minimalEllipsoidAff hn s
  have hmap : (unitBallRegSimplex n hn).map F.toAffineMap F.injective = s :=
    Affine.Simplex.ext (minimalEllipsoidAff_apply_vertex hn s)
  have hlag (v : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 1)) :
      lagrangePoly s j (F v) = lagrangePoly (unitBallRegSimplex n hn) j v := by
    have h1 := lagrangePoly_map_affineEquiv (unitBallRegSimplex n hn) F j v
    rwa [hmap] at h1
  have hcomp₀ : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_closedBall 0 1
  have hs₀B : ∀ j : Fin (n + 1),
      (unitBallRegSimplex n hn).points j ∈ Metric.closedBall 0 1 :=
    fun j ↦ (isRegularInscribedSimplex_unitBallRegSimplex hn).vertex_mem_closedBall j
  have hnorm₀ : ‖interpProjector (unitBallRegSimplex n hn) (Metric.closedBall 0 1) hs₀B‖ =
      ‖interpProjector s' (Metric.closedBall 0 1) hs'B‖ :=
    (opNorm_interpProjector_regularSimplex hn
      (isRegularInscribedSimplex_unitBallRegSimplex hn) hs₀B).trans
      (opNorm_interpProjector_regularSimplex hn hs' hs'B).symm
  rw [opNorm_interpProjector_eq_sSup s (minimalEllipsoid_isCompact hn s) hsE,
    ← hnorm₀,
    opNorm_interpProjector_eq_sSup (unitBallRegSimplex n hn) hcomp₀ hs₀B]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hx
    refine ⟨u, hu, ?_⟩
    simp only [lebesgueFun_def]
    exact Finset.sum_congr rfl fun j _ ↦ congr_arg abs (hlag u j).symm
  · rintro ⟨u, hu, rfl⟩
    refine ⟨F u, ⟨u, hu, rfl⟩, ?_⟩
    simp only [lebesgueFun_def]
    exact Finset.sum_congr rfl fun j _ ↦ congr_arg abs (hlag u j)

/-- **Remark after Corollary 1**: For any nondegenerate $n$-simplex $S$ ($n \ge 1$) with minimal
ellipsoid $E$, let $g$ and $h$ be the centroids of a $(k(n) - 1)$-face $G$ and its complementary
$(n - k(n))$-face $H$, and let $y \in \partial E$ be the intersection point of the ray from $g$
through $h$ with the boundary of $E$. Then $\lambda(y) = \sum_{j=1}^{n+1} |\lambda_j(y)| =
\|P\|_E$. -/
theorem remark_max_points_minimalEllipsoid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsE : ∀ j : Fin (n + 1), s.points j ∈ minimalEllipsoid hn s)
    {I : Finset (Fin (n + 1))} (hI : I.card = kIndex n)
    {y : EuclideanSpace ℝ (Fin n)} (hy_front : y ∈ frontier (minimalEllipsoid hn s))
    (hy_ray : ∃ t : ℝ, 0 < t ∧
      y = faceCentroid s I + t • (complFaceCentroid s I - faceCentroid s I)) :
    let : CompactSpace (minimalEllipsoid hn s) :=
      isCompact_iff_compactSpace.mp (minimalEllipsoid_isCompact hn s)
    lebesgueFun s y = ‖interpProjector s (minimalEllipsoid hn s) hsE‖ := by
  intro _
  let F := minimalEllipsoidAff hn s
  let s₀ := unitBallRegSimplex n hn
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  have hmap : s₀.map F.toAffineMap F.injective = s :=
    Affine.Simplex.ext (minimalEllipsoidAff_apply_vertex hn s)
  have hF_g : F (faceCentroid s₀ I) = faceCentroid s I := by
    have hk_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by rw [hI]; exact one_le_kIndex hn)
    have hw1 : ∑ j ∈ I, (1 / (I.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hk_pos.ne']
    have hmap_aff :=
      I.map_affineCombination s₀.points (fun _ ↦ 1 / (I.card : ℝ)) hw1 F.toAffineMap
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
      Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hmap_aff
    change F.toAffineMap (∑ j ∈ I, (1 / (I.card : ℝ)) • s₀.points j) =
      ∑ j ∈ I, (1 / (I.card : ℝ)) • F.toAffineMap (s₀.points j) at hmap_aff
    rw [faceCentroid_def, faceCentroid_def, Finset.smul_sum, Finset.smul_sum]
    refine hmap_aff.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact congr_arg ((1 / (I.card : ℝ)) • ·) (minimalEllipsoidAff_apply_vertex hn s j)
  have hF_h : F (complFaceCentroid s₀ I) = complFaceCentroid s I := by
    have hk_le_n : I.card ≤ n := by
      rw [hI]
      rcases eq_or_lt_of_le hn with rfl | hn2
      · rw [kIndex_eq_one_of_le_four le_rfl (by omega)]
      · have := two_mul_kIndex_le hn2; omega
    have hcompl_card : Iᶜ.card = n + 1 - I.card := by simp [Finset.card_compl]
    have hnk_pos : (0 : ℝ) < ((n + 1 - I.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw1 : ∑ j ∈ Iᶜ, (1 / ((n + 1 - I.card : ℕ) : ℝ)) = 1 := by
      rw [Finset.sum_const, hcompl_card, nsmul_eq_mul, mul_one_div, div_self hnk_pos.ne']
    have hmap_aff := Iᶜ.map_affineCombination s₀.points
      (fun _ ↦ 1 / ((n + 1 - I.card : ℕ) : ℝ)) hw1 F.toAffineMap
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
      Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hmap_aff
    change F.toAffineMap (∑ j ∈ Iᶜ, (1 / ((n + 1 - I.card : ℕ) : ℝ)) • s₀.points j) =
      ∑ j ∈ Iᶜ, (1 / ((n + 1 - I.card : ℕ) : ℝ)) • F.toAffineMap (s₀.points j) at hmap_aff
    rw [complFaceCentroid_def, complFaceCentroid_def, Finset.smul_sum, Finset.smul_sum]
    refine hmap_aff.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact congr_arg ((1 / ((n + 1 - I.card : ℕ) : ℝ)) • ·)
      (minimalEllipsoidAff_apply_vertex hn s j)
  let u : EuclideanSpace ℝ (Fin n) := F.symm y
  have hu_front : u ∈ frontier (unitBall n) := by
    have himg : F '' frontier (unitBall n) = frontier (minimalEllipsoid hn s) :=
      F.toContinuousAffineEquiv.toHomeomorph.image_frontier _
    rw [← himg] at hy_front
    obtain ⟨u', hu', hFu'⟩ := hy_front
    have : u = u' := F.symm_apply_eq.mpr hFu'.symm
    rwa [this]
  have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rwa [unitBall_def, frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero] at hu_front
  obtain ⟨t, ht_pos, hy_eq⟩ := hy_ray
  have hu_ray : u = faceCentroid s₀ I + t • (complFaceCentroid s₀ I - faceCentroid s₀ I) := by
    apply F.injective
    have hFu : F u = y := F.apply_symm_apply y
    rw [hFu, hy_eq, ← hF_g, ← hF_h]
    have hlin : F.linear (complFaceCentroid s₀ I - faceCentroid s₀ I) =
        F (complFaceCentroid s₀ I) - F (faceCentroid s₀ I) := by
      simpa [vsub_eq_sub] using
        F.toAffineMap.linear_apply_vsub (complFaceCentroid s₀ I) (faceCentroid s₀ I)
    rw [← hlin]
    conv_lhs => rw [add_comm]
    have hmap_vadd := F.map_vadd (faceCentroid s₀ I)
      (t • (complFaceCentroid s₀ I - faceCentroid s₀ I))
    rw [vadd_eq_add, vadd_eq_add] at hmap_vadd
    conv_lhs at hmap_vadd => rw [add_comm]
    simpa [map_smul] using hmap_vadd.symm
  have hk_ge1 : 1 ≤ I.card := hI ▸ one_le_kIndex hn
  have hk_le_n : I.card ≤ n := by
    rw [hI]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [kIndex_eq_one_of_le_four le_rfl (by omega)]
    · have := two_mul_kIndex_le hn2; omega
  have hs₀B : ∀ j : Fin (n + 1), s₀.points j ∈ unitBall n :=
    fun j ↦ hreg₀.vertex_mem_closedBall j
  have hu_eq_ray : u = raySpherePoint 0 (faceCentroid s₀ I) (complFaceCentroid s₀ I) 1 :=
    (raySpherePoint_spec s₀ zero_lt_one hreg₀.centroid_eq hs₀B hk_ge1 hk_le_n).2.2 u hu_sph
      ⟨t, ht_pos, hu_ray⟩
  have hthm1 := theorem_1_max_points_of_lambda hn hreg₀ hs₀B hI
  have hcor1 := corollary_1_norm_minimalEllipsoid hn s hreg₀ hsE hs₀B
  have hy_Fu : y = F u := (F.apply_symm_apply y).symm
  have hlag (j : Fin (n + 1)) : lagrangePoly s j (F u) = lagrangePoly s₀ j u := by
    have h1 := lagrangePoly_map_affineEquiv s₀ F j u
    rwa [hmap] at h1
  rw [hcor1, ← hthm1, ← hu_eq_ray, hy_Fu]
  simp only [lebesgueFun_def]
  exact Finset.sum_congr rfl fun j _ ↦ congr_arg abs (hlag j)

end Papers.arxiv_2105_07700
