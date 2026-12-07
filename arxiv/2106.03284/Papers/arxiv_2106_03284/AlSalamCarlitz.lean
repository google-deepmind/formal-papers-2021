module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.BasicHypergeometricDifference
public import Papers.arxiv_2106_03284.BirthDeathInfinite

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss

/-!
# The Al-Salam--Carlitz II Birth-and-Death Process

Formalization under standard Lean axioms of Section 4.11 (`Al-Salam-Carlitz II`) of Ryu Sasaki,
*Exactly solvable discrete time birth and death processes*, `arXiv:2106.03284v1`
(`main.tex`, lines 1020–1038), on `ℕ` (`ℤ_{≥ 0}`):

1. **Rates, ground state, and difference/recurrence equations** (`0 < q < 1`, `0 < a < q⁻¹`):
   birth rate `B(x) = a q^{2x + 1}`, death rate `D(x) = (1 - q^x)(1 - a q^x)`, sharp uniform
   bound `B(x) + D(x) < 1`, ground state `\phi_0(x)^2 = a^x q^{x^2} / (q, a q; q)_x`, total
   mass `\sum_x \phi_0(x)^2 = (a q; q)_\infty^{-1}` via the Euler--Durfee identity, stationary
   distribution `\pi`, and Al-Salam--Carlitz II difference equation and dual three-term
   recurrence.
2. **Orthogonality, completeness, and spectral birth-and-death solutions**:
   `\ell^2(\mathbb N)` membership, pairwise orthogonality, norm normalization
   `d_n^2 = (a q)^n / (q; q)_n * (a q; q)_\infty` via the semi-infinite three-term recurrence
   norm theorem, completeness `\sum_n d_n^2 = 1` via Euler's first `q`-exponential series,
   continuous-time and discrete-time initial value problems (`0 < t_S < 1`), spectral
   representations, and a rational non-vacuity witness at `q = 1 / 2`, `a = 1`, `t_S = 1 / 2`.

## Main declarations

* `Papers.arxiv_2106_03284.alSalamCarlitzB`,
  `Papers.arxiv_2106_03284.alSalamCarlitzD`,
  `Papers.arxiv_2106_03284.alSalamCarlitzE`,
  `Papers.arxiv_2106_03284.alSalamCarlitzEta`,
  `Papers.arxiv_2106_03284.alSalamCarlitzP`,
  `Papers.arxiv_2106_03284.alSalamCarlitzDNorm`.
* `Papers.arxiv_2106_03284.alSalamCarlitz_isNatContBDRates`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_rate_add_lt_one`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_rate_bound`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_natPhi0_sq`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_tsum_natPhi0_sq`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_stationaryDist`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_diff_eq`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_rec_eq`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_memℓp_two`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_orthogonality`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_norm_eq`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_hasSum_d_sq`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_contBD_ivp`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_discreteBD_ivp`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_spectral_representations`,
  `Papers.arxiv_2106_03284.alSalamCarlitz_witness`.

## Source correspondence

`main.tex`, Section 4.11 (`lines 1020–1038`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset TauCeti
open scoped BigOperators ENNReal InnerProductSpace Topology lp

/-! ### 1. Definitions and basic evaluations -/

section Definitions

/-- Al-Salam--Carlitz II birth rate `B(x) = a q^{2x + 1}`. -/
def alSalamCarlitzB (q a : ℝ) (x : ℕ) : ℝ := a * q ^ (2 * x + 1)

lemma alSalamCarlitzB_def (q a : ℝ) : alSalamCarlitzB q a = fun x ↦ a * q ^ (2 * x + 1) := by rfl

@[simp, grind =]
lemma alSalamCarlitzB_apply (q a : ℝ) (x : ℕ) :
    alSalamCarlitzB q a x = a * q ^ (2 * x + 1) := by rfl

/-- Al-Salam--Carlitz II death rate `D(x) = (1 - q^x)(1 - a q^x)`. -/
def alSalamCarlitzD (q a : ℝ) (x : ℕ) : ℝ := (1 - q ^ x) * (1 - a * q ^ x)

lemma alSalamCarlitzD_def (q a : ℝ) :
    alSalamCarlitzD q a = fun x ↦ (1 - q ^ x) * (1 - a * q ^ x) := by rfl

@[simp, grind =]
lemma alSalamCarlitzD_apply (q a : ℝ) (x : ℕ) :
    alSalamCarlitzD q a x = (1 - q ^ x) * (1 - a * q ^ x) := by rfl

/-- Al-Salam--Carlitz II eigenvalue `\mathcal E(n) = 1 - q^n`. -/
def alSalamCarlitzE (q : ℝ) (n : ℕ) : ℝ := 1 - q ^ n

lemma alSalamCarlitzE_def (q : ℝ) : alSalamCarlitzE q = fun n ↦ 1 - q ^ n := by rfl

@[simp, grind =]
lemma alSalamCarlitzE_apply (q : ℝ) (n : ℕ) : alSalamCarlitzE q n = 1 - q ^ n := by rfl

/-- Al-Salam--Carlitz II sinusoidal coordinate `\eta(x) = q^{-x} - 1`. -/
noncomputable def alSalamCarlitzEta (q : ℝ) (x : ℕ) : ℝ := (q ^ x)⁻¹ - 1

lemma alSalamCarlitzEta_def (q : ℝ) : alSalamCarlitzEta q = fun x ↦ (q ^ x)⁻¹ - 1 := by rfl

@[simp, grind =]
lemma alSalamCarlitzEta_apply (q : ℝ) (x : ℕ) : alSalamCarlitzEta q x = (q ^ x)⁻¹ - 1 := by rfl

/-- Al-Salam--Carlitz II polynomial `\check P_n(x) = {}_2\phi_0(q^{-n}, q^{-x}; -; q, a^{-1} q^n)`
(`\eqref{alsalamIInorm}`). -/
noncomputable def alSalamCarlitzP (q a : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi20 ((q ^ n)⁻¹) ((q ^ x)⁻¹) q (a⁻¹ * q ^ n)

lemma alSalamCarlitzP_def (q a : ℝ) :
    alSalamCarlitzP q a = fun n x ↦ QCalculus.phi20 ((q ^ n)⁻¹) ((q ^ x)⁻¹) q (a⁻¹ * q ^ n) := by
  rfl

@[simp, grind =]
lemma alSalamCarlitzP_apply (q a : ℝ) (n x : ℕ) :
    alSalamCarlitzP q a n x = QCalculus.phi20 ((q ^ n)⁻¹) ((q ^ x)⁻¹) q (a⁻¹ * q ^ n) := by rfl

/-- Al-Salam--Carlitz II normalization constant
`d_n = \sqrt{(a q)^n / (q; q)_n \cdot (a q; q)_\infty}`. -/
noncomputable def alSalamCarlitzDNorm (q a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((a * q) ^ n / qPochhammer q q n * qPochhammerInf (a * q) q)

lemma alSalamCarlitzDNorm_def (q a : ℝ) :
    alSalamCarlitzDNorm q a =
      fun n ↦ Real.sqrt ((a * q) ^ n / qPochhammer q q n * qPochhammerInf (a * q) q) := by rfl

@[simp, grind =]
lemma alSalamCarlitzDNorm_apply (q a : ℝ) (n : ℕ) :
    alSalamCarlitzDNorm q a n =
      Real.sqrt ((a * q) ^ n / qPochhammer q q n * qPochhammerInf (a * q) q) := by rfl

/-- Boundary evaluation `\check P_0(x) = 1` for Al-Salam--Carlitz II polynomials. -/
lemma alSalamCarlitzP_zero_left (q a : ℝ) (x : ℕ) : alSalamCarlitzP q a 0 x = 1 := by
  simp [alSalamCarlitzP_apply, QCalculus.phi20_one_left]

/-- Boundary evaluation `\check P_n(0) = 1` for Al-Salam--Carlitz II polynomials. -/
lemma alSalamCarlitzP_zero_right (q a : ℝ) (n : ℕ) : alSalamCarlitzP q a n 0 = 1 := by
  simp [alSalamCarlitzP_apply, QCalculus.phi20_one_second]

end Definitions

/-! ### 2. Rate admissibility, uniform bounds, ground state, and difference equations -/

section RatesAndSpectral

variable {q a : ℝ}

private lemma mul_lt_one_of_lt_inv {q a : ℝ} (hq0 : 0 < q) (haq : a < q⁻¹) : a * q < 1 :=
  (mul_lt_mul_of_pos_right haq hq0).trans_eq (inv_mul_cancel₀ hq0.ne')

private lemma one_sub_mul_pow_pos {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (haq : a < q⁻¹) {x : ℕ} (hx : 1 ≤ x) : 0 < 1 - a * q ^ x := by
  have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
  have hle : a * q ^ x ≤ a * q :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hq0.le hq1.le hx).trans_eq (pow_one q))
      ha0.le
  linarith

private lemma qPochhammerInf_pos_of_lt_one {u q : ℝ} (hu : u < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < qPochhammerInf u q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hne : qPochhammerInf u q ≠ 0 := qPochhammerInf_ne_zero hq fun k _ ↦ by
    rcases le_or_gt u 0 with hu0 | hu0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hu0 (pow_nonneg hq0.le k)]
    · linarith [mul_le_of_le_one_right hu0.le (pow_le_one₀ hq0.le hq1.le (n := k))]
  have hge : 0 ≤ qPochhammerInf u q := ge_of_tendsto (tendsto_qPochhammer hq u)
    (Filter.Eventually.of_forall fun m ↦ (qPochhammer_pos hu hq0.le hq1.le m).le)
  exact lt_of_le_of_ne hge hne.symm

/-- Admissibility of the Al-Salam--Carlitz II birth-and-death rates `(B, D)` on `ℕ` when
`0 < q < 1` and `0 < a < q⁻¹`. -/
theorem alSalamCarlitz_isNatContBDRates (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (haq : a < q⁻¹) : IsNatContBDRates (alSalamCarlitzB q a) (alSalamCarlitzD q a) := by
  refine isNatContBDRates_iff.mpr ⟨by simp, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [alSalamCarlitzB_apply]; exact mul_pos ha0 (pow_pos hq0 _)
  · simp only [alSalamCarlitzD_apply]
    exact mul_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
      (one_sub_mul_pow_pos hq0 hq1 ha0 haq hx)

/-- Strict uniform bound `B(x) + D(x) < 1` for all `x : ℕ` when `0 < q < 1` and `0 < a < q⁻¹`. -/
theorem alSalamCarlitz_rate_add_lt_one (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (x : ℕ) : alSalamCarlitzB q a x + alSalamCarlitzD q a x < 1 := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp only [alSalamCarlitzB_apply, alSalamCarlitzD_apply, mul_zero, zero_add, pow_one,
      pow_zero, sub_self, zero_mul, add_zero]
    exact mul_lt_one_of_lt_inv hq0 haq
  · have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hne
    have hpow : q ^ (2 * x + 1) = q ^ x * q ^ (x + 1) := by rw [← pow_add]; congr 1; omega
    have hrew : 1 - (alSalamCarlitzB q a x + alSalamCarlitzD q a x) =
        q ^ x * ((1 - a * q ^ x) + a * (1 - q ^ (x + 1))) := by
      simp only [alSalamCarlitzB_apply, alSalamCarlitzD_apply]
      rw [hpow, pow_succ q x]
      ring
    have hpos : 0 < q ^ x * ((1 - a * q ^ x) + a * (1 - q ^ (x + 1))) :=
      mul_pos (pow_pos hq0 x) (add_pos (one_sub_mul_pow_pos hq0 hq1 ha0 haq hx)
        (mul_pos ha0 (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero x)))))
    linarith

/-- Uniform rate bound `B(x) + D(x) ≤ 1` for all `x : ℕ` when `0 < q < 1` and `0 < a < q⁻¹`. -/
theorem alSalamCarlitz_rate_bound (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (x : ℕ) : alSalamCarlitzB q a x + alSalamCarlitzD q a x ≤ 1 :=
  (alSalamCarlitz_rate_add_lt_one hq0 hq1 ha0 haq x).le

/-- Exact ground-state square formula `\phi_0(x)^2 = a^x q^{x^2} / (q, a q; q)_x` for
Al-Salam--Carlitz II. -/
theorem alSalamCarlitz_natPhi0_sq (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (x : ℕ) :
    (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x) ^ 2 =
      a ^ x * q ^ (x ^ 2) / (qPochhammer q q x * qPochhammer (a * q) q x) := by
  rw [(alSalamCarlitz_isNatContBDRates hq0 hq1 ha0 haq).natPhi0_sq x]
  have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
  induction x with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, alSalamCarlitzB_apply, alSalamCarlitzD_apply,
      qPochhammer_succ, qPochhammer_succ, pow_succ a k,
      show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring, pow_add q (k ^ 2) (2 * k + 1)]
    have hq_ne : qPochhammer q q k ≠ 0 := (qPochhammer_pos hq1 hq0.le hq1.le k).ne'
    have haq_ne : qPochhammer (a * q) q k ≠ 0 := (qPochhammer_pos haq1 hq0.le hq1.le k).ne'
    have h1q_ne : 1 - q ^ (k + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne'
    have h1aq_ne : 1 - a * q ^ (k + 1) ≠ 0 :=
      (one_sub_mul_pow_pos hq0 hq1 ha0 haq (Nat.succ_pos k)).ne'
    rw [show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'],
      show 1 - a * q * q ^ k = 1 - a * q ^ (k + 1) by rw [pow_succ']; ring]
    field_simp [hq_ne, haq_ne, h1q_ne, h1aq_ne]

/-- Total ground-state mass `\sum_{x = 0}^\infty \phi_0(x)^2 = (a q; q)_\infty^{-1}` deduced from
the Euler--Durfee identity `QCalculus.tsum_durfee`. -/
theorem alSalamCarlitz_tsum_natPhi0_sq (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (haq : a < q⁻¹) :
    ∑' x, (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x) ^ 2 =
      (qPochhammerInf (a * q) q)⁻¹ := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
  have hz : qPochhammerInf (a * q) q ≠ 0 := (qPochhammerInf_pos_of_lt_one haq1 hq0 hq1).ne'
  have hdurf := QCalculus.tsum_durfee (q := q) (z := a * q) hq hz
  rw [one_div] at hdurf
  rw [← hdurf]
  refine tsum_congr fun x ↦ ?_
  rw [alSalamCarlitz_natPhi0_sq hq0 hq1 ha0 haq x]
  have hexp : x * (x - 1) + x = x ^ 2 := by
    cases x with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; ring
  rw [mul_pow, ← mul_assoc, mul_comm (q ^ (x * (x - 1))) (a ^ x), mul_assoc, ← pow_add, hexp]

/-- Explicit Al-Salam--Carlitz II stationary distribution `\pi(x) = \phi_0(x)^2 (a q; q)_\infty`
and verification that `IsNatProbDist (natStationaryDist B D)`. -/
theorem alSalamCarlitz_stationaryDist (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹) :
    IsNatProbDist (natStationaryDist (alSalamCarlitzB q a) (alSalamCarlitzD q a)) ∧
      ∀ x, natStationaryDist (alSalamCarlitzB q a) (alSalamCarlitzD q a) x =
        a ^ x * q ^ (x ^ 2) / (qPochhammer q q x * qPochhammer (a * q) q x) *
          qPochhammerInf (a * q) q := by
  have hBD := alSalamCarlitz_isNatContBDRates hq0 hq1 ha0 haq
  have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
  have hinf_pos : 0 < qPochhammerInf (a * q) q := qPochhammerInf_pos_of_lt_one haq1 hq0 hq1
  have hsum : Summable fun x ↦ (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x) ^ 2 := by
    by_contra hns
    have h0 := tsum_eq_zero_of_not_summable hns
    rw [alSalamCarlitz_tsum_natPhi0_sq hq0 hq1 ha0 haq] at h0
    exact (inv_pos.mpr hinf_pos).ne' h0
  refine ⟨hBD.isNatProbDist_natStationaryDist hsum, fun x ↦ ?_⟩
  rw [natStationaryDist_apply, alSalamCarlitz_natPhi0_sq hq0 hq1 ha0 haq x,
    alSalamCarlitz_tsum_natPhi0_sq hq0 hq1 ha0 haq, div_inv_eq_mul]

/-- Lattice difference equation `\widetilde{\mathcal H} \check P_n = (1 - q^n) \check P_n` for
the Al-Salam--Carlitz II polynomials. -/
theorem alSalamCarlitz_diff_eq (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (n x : ℕ) :
    natDiffOp (alSalamCarlitzB q a) (alSalamCarlitzD q a) (alSalamCarlitzP q a n) x =
      alSalamCarlitzE q n * alSalamCarlitzP q a n x := by
  have h := QCalculus.phi20_alSalamCarlitzII_diff_eq (a := a) (q := q) hq0.ne' ha0.ne'
    (qPochhammer_pos hq1 hq0.le hq1.le n).ne' x
  simpa only [natDiffOp_apply, alSalamCarlitzB_apply, alSalamCarlitzD_apply,
    alSalamCarlitzP_apply, alSalamCarlitzE_apply] using h

/-- Dual three-term recurrence in `n` for the Al-Salam--Carlitz II polynomials:
`\eta(x) \check P_n(x) = (-a q^{-n})(\check P_{n+1}(x) - \check P_n(x)) + (1 - q^{-n})(\check
P_{n-1}(x) - \check P_n(x))`. -/
theorem alSalamCarlitz_rec_eq (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (n x : ℕ) :
    alSalamCarlitzEta q x * alSalamCarlitzP q a n x =
      (-a * (q ^ n)⁻¹) * (alSalamCarlitzP q a (n + 1) x - alSalamCarlitzP q a n x) +
        (1 - (q ^ n)⁻¹) * (alSalamCarlitzP q a (n - 1) x - alSalamCarlitzP q a n x) := by
  have h := QCalculus.phi20_alSalamCarlitzII_rec_eq (a := a) (q := q) hq0.ne' ha0.ne'
    (qPochhammer_pos hq1 hq0.le hq1.le (n + 1)).ne' x
  simpa only [alSalamCarlitzEta_apply, alSalamCarlitzP_apply] using h.symm

end RatesAndSpectral

/-! ### 3. Orthogonality, completeness, and single-component spectral BD solutions -/

section OrthogonalityAndIVP

variable {q a : ℝ}

private lemma summable_pow_mul_pow_sq {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 ≤ r) :
    Summable fun x : ℕ ↦ r ^ x * q ^ (x ^ 2) := by
  have hlim : Tendsto (fun k : ℕ ↦ r * q ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul r
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_iff K).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
  have hle_sq : K * (n + K) ≤ (n + K) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have hq_le : q ^ ((n + K) ^ 2) ≤ q ^ (K * (n + K)) :=
    pow_le_pow_of_le_one hq0.le hq1.le hle_sq
  have hK' : r * q ^ K ≤ 1 / 2 := (hK K le_rfl).le
  calc r ^ (n + K) * q ^ ((n + K) ^ 2)
      ≤ r ^ (n + K) * q ^ (K * (n + K)) := mul_le_mul_of_nonneg_left hq_le (pow_nonneg hr _)
    _ = (r * q ^ K) ^ (n + K) := by rw [mul_pow, pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ (n + K) := pow_le_pow_left₀ (mul_nonneg hr (pow_nonneg hq0.le K)) hK' _

/-- Positivity of the Al-Salam--Carlitz II normalization constant `d_n` for all `n : ℕ`. -/
lemma alSalamCarlitz_dNorm_pos (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (n : ℕ) : 0 < alSalamCarlitzDNorm q a n := by
  have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
  rw [alSalamCarlitzDNorm_apply]
  exact Real.sqrt_pos.mpr (mul_pos
    (div_pos (pow_pos (mul_pos ha0 hq0) n) (qPochhammer_pos hq1 hq0.le hq1.le n))
    (qPochhammerInf_pos_of_lt_one haq1 hq0 hq1))

/-- Exact square formula `d_n^2 = (a q)^n / (q; q)_n * (a q; q)_\infty`. -/
lemma alSalamCarlitz_dNorm_sq (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (n : ℕ) :
    (alSalamCarlitzDNorm q a n) ^ 2 =
      (a * q) ^ n / qPochhammer q q n * qPochhammerInf (a * q) q := by
  have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
  rw [alSalamCarlitzDNorm_apply]
  exact Real.sq_sqrt (mul_nonneg
    (div_nonneg (pow_nonneg (mul_pos ha0 hq0).le n) (qPochhammer_pos hq1 hq0.le hq1.le n).le)
    (qPochhammerInf_pos_of_lt_one haq1 hq0 hq1).le)

/-- Square-summability `\phi_0 \check P_n \in \ell^2(\mathbb N)` for all `n : ℕ`. -/
theorem alSalamCarlitz_memℓp_two (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (n : ℕ) :
    Memℓp (fun x ↦
      natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a n x) 2 := by
  rw [memℓp_two_iff_summable_sq]
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
  have hden_lim : Tendsto
      (fun x : ℕ ↦ (qPochhammer q q x * qPochhammer (a * q) q x)⁻¹) atTop
      (𝓝 (qPochhammerInf q q * qPochhammerInf (a * q) q)⁻¹) :=
    ((tendsto_qPochhammer hq_norm q).mul (tendsto_qPochhammer hq_norm (a * q))).inv₀
      (mul_ne_zero (qPochhammerInf_pos_of_lt_one hq1 hq0 hq1).ne'
        (qPochhammerInf_pos_of_lt_one haq1 hq0 hq1).ne')
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hden_lim.eventually (Metric.ball_mem_nhds _ one_pos))
  set L := (qPochhammerInf q q * qPochhammerInf (a * q) q)⁻¹
  set M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun x ↦ |(qPochhammer q q x * qPochhammer (a * q) q x)⁻¹|
  set M : ℝ := max M₀ (|L| + 1) + 1
  have hM_bound : ∀ x, (qPochhammer q q x * qPochhammer (a * q) q x)⁻¹ ≤ M := fun x ↦ by
    refine (le_abs_self _).trans ?_
    by_cases hx : x < N + 1
    · linarith [Finset.le_sup' (f := fun j ↦ |(qPochhammer q q j * qPochhammer (a * q) q j)⁻¹|)
        (Finset.mem_range.mpr hx), le_max_left M₀ (|L| + 1)]
    · have hb_dist := hN x (by omega); rw [Real.dist_eq] at hb_dist
      have h1 : |(qPochhammer q q x * qPochhammer (a * q) q x)⁻¹| - |L| ≤ 1 := by
        linarith [abs_sub_abs_le_abs_sub (qPochhammer q q x * qPochhammer (a * q) q x)⁻¹ L]
      linarith [le_max_right M₀ (|L| + 1)]
  have hpoch_le : ∀ x k : ℕ, k ≤ n →
      |qPochhammer ((q ^ x)⁻¹) q k| ≤ 2 ^ n * ((q⁻¹) ^ n) ^ x := fun x k hkn ↦ by
    have hqinv : (1 : ℝ) ≤ (q⁻¹) ^ x := one_le_pow₀ ((one_le_inv₀ hq0).mpr hq1.le)
    have hbase : ∀ j, |1 - (q ^ x)⁻¹ * q ^ j| ≤ 2 * (q⁻¹) ^ x := fun j ↦ by
      calc |1 - (q ^ x)⁻¹ * q ^ j| ≤ |1| + |(q ^ x)⁻¹ * q ^ j| := abs_sub _ _
        _ = 1 + (q⁻¹) ^ x * q ^ j := by
          rw [abs_one, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hq0.le x)),
            abs_of_nonneg (pow_nonneg hq0.le j), inv_pow]
        _ ≤ (q⁻¹) ^ x + (q⁻¹) ^ x * 1 := by gcongr; exact pow_le_one₀ hq0.le hq1.le
        _ = 2 * (q⁻¹) ^ x := by ring
    have hpow_k : |qPochhammer ((q ^ x)⁻¹) q k| ≤ (2 * (q⁻¹) ^ x) ^ k := by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [qPochhammer_succ, abs_mul, pow_succ]
        exact mul_le_mul (ih (by omega)) (hbase j) (abs_nonneg _) (by positivity)
    calc |qPochhammer ((q ^ x)⁻¹) q k| ≤ (2 * (q⁻¹) ^ x) ^ k := hpow_k
      _ ≤ (2 * (q⁻¹) ^ x) ^ n := pow_le_pow_right₀ (by linarith) hkn
      _ = 2 ^ n * ((q⁻¹) ^ n) ^ x := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm x n]
  let coeff : ℕ → ℝ := fun k ↦
    qPochhammer ((q ^ n)⁻¹) q k / qPochhammer q q k * ((-1 : ℝ) ^ k * (q ^ (k.choose 2))⁻¹) *
      (a⁻¹ * q ^ n) ^ k
  set A : ℝ := ∑ k ∈ Finset.range (n + 1), |coeff k| * 2 ^ n
  have hP_le : ∀ x : ℕ, (alSalamCarlitzP q a n x) ^ 2 ≤ A ^ 2 * ((q⁻¹) ^ (2 * n)) ^ x :=
      fun x ↦ by
    have hsum : alSalamCarlitzP q a n x = ∑ k ∈ Finset.range (n + 1),
        coeff k * qPochhammer ((q ^ x)⁻¹) q k := by
      rw [alSalamCarlitzP_apply, QCalculus.phi20_inv_pow_eq_sum_range hq0.ne']
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [coeff]; ring
    have habs : |alSalamCarlitzP q a n x| ≤ A * ((q⁻¹) ^ n) ^ x := by
      rw [hsum]
      calc |∑ k ∈ Finset.range (n + 1), coeff k * qPochhammer ((q ^ x)⁻¹) q k|
          ≤ ∑ k ∈ Finset.range (n + 1), |coeff k * qPochhammer ((q ^ x)⁻¹) q k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), (|coeff k| * 2 ^ n) * ((q⁻¹) ^ n) ^ x := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (hpoch_le x k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (abs_nonneg _)
        _ = A * ((q⁻¹) ^ n) ^ x := (Finset.sum_mul _ _ _).symm
    have hsq : (alSalamCarlitzP q a n x) ^ 2 ≤ (A * ((q⁻¹) ^ n) ^ x) ^ 2 := by
      rw [← sq_abs (alSalamCarlitzP q a n x)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [mul_pow, ← pow_mul, ← pow_mul, show n * (x * 2) = 2 * n * x by ring, pow_mul] at hsq
  have hdom :=
    (summable_pow_mul_pow_sq hq0 hq1 (r := a * (q⁻¹) ^ (2 * n)) (by positivity)).mul_left
      (M * A ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_) hdom
  rw [mul_pow, alSalamCarlitz_natPhi0_sq hq0 hq1 ha0 haq x, div_eq_mul_inv]
  have h1 : a ^ x * q ^ (x ^ 2) * (qPochhammer q q x * qPochhammer (a * q) q x)⁻¹ ≤
      M * a ^ x * q ^ (x ^ 2) := by
    calc a ^ x * q ^ (x ^ 2) * (qPochhammer q q x * qPochhammer (a * q) q x)⁻¹
        ≤ a ^ x * q ^ (x ^ 2) * M := by gcongr; exact hM_bound x
      _ = M * a ^ x * q ^ (x ^ 2) := by ring
  have hM_nn : 0 ≤ M := by
    have h0 := hM_bound 0
    have h0' : (0 : ℝ) < (qPochhammer q q 0 * qPochhammer (a * q) q 0)⁻¹ := by norm_num
    linarith
  calc (a ^ x * q ^ (x ^ 2) * (qPochhammer q q x * qPochhammer (a * q) q x)⁻¹) *
          (alSalamCarlitzP q a n x) ^ 2
      ≤ (M * a ^ x * q ^ (x ^ 2)) * (A ^ 2 * ((q⁻¹) ^ (2 * n)) ^ x) :=
        mul_le_mul h1 (hP_le x) (sq_nonneg _) (by positivity)
    _ = M * A ^ 2 * ((a * (q⁻¹) ^ (2 * n)) ^ x * q ^ (x ^ 2)) := by rw [mul_pow]; ring

/-- Square-summability of the orthonormal basis functions
`\hat\phi_n(x) = d_n \phi_0(x) \check P_n(x)`. -/
lemma alSalamCarlitz_hatPhi_memℓp_two (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (n : ℕ) :
    Memℓp (fun x ↦ alSalamCarlitzDNorm q a n *
      natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a n x) 2 := by
  convert (alSalamCarlitz_memℓp_two hq0 hq1 ha0 haq n).const_smul
    (alSalamCarlitzDNorm q a n) using 1
  ext x; simp [mul_assoc]

/-- Pairwise orthogonality and `d_n^2` normalization for Al-Salam--Carlitz II polynomials:
`\sum_{x = 0}^\infty \phi_0(x)^2 \check P_n(x) \check P_m(x) = \delta_{nm} / d_n^2`. -/
theorem alSalamCarlitz_orthogonality (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (n m : ℕ) :
    ∑' x, (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a n x) *
        (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a m x) =
      if n = m then ((alSalamCarlitzDNorm q a n) ^ 2)⁻¹ else 0 := by
  have hBD := alSalamCarlitz_isNatContBDRates hq0 hq1 ha0 haq
  have hM := alSalamCarlitz_rate_bound hq0 hq1 ha0 haq
  have hmem := alSalamCarlitz_memℓp_two hq0 hq1 ha0 haq
  have heig := alSalamCarlitz_diff_eq hq0 hq1 ha0
  have hEinj : Function.Injective (alSalamCarlitzE q) := fun i j hij ↦ by
    simp only [alSalamCarlitzE_apply] at hij
    exact (pow_right_strictAnti₀ hq0 hq1).injective (by linarith)
  have horth : ∀ i j, i ≠ j →
      ∑' x, (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a i x) *
        (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a j x) =
        0 := fun i j hne ↦ by
    have h0 := hBD.tsum_natPhi0_sq_mul_eq_zero_of_natDiffOp_eq hM (hmem i) (hmem j)
      (heig i) (heig j) fun hE ↦ hne (hEinj hE)
    simpa only [show ∀ x, (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x) ^ 2 *
        alSalamCarlitzP q a i x * alSalamCarlitzP q a j x =
        (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a i x) *
          (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a j x)
        from fun x ↦ by ring] using h0
  rcases eq_or_ne n m with rfl | hne
  · simp only [↓reduceIte]
    let A : ℕ → ℝ := fun k ↦ -a * (q ^ k)⁻¹
    let C : ℕ → ℝ := fun k ↦ 1 - (q ^ k)⁻¹
    have hA_ne : ∀ k, A k ≠ 0 := fun k ↦
      mul_ne_zero (neg_ne_zero.mpr ha0.ne') (inv_ne_zero (pow_ne_zero k hq0.ne'))
    have hnorm_rec := (tsum_sq_mul_eq_of_threeTermRecurrence (alSalamCarlitzP_zero_left q a)
      hA_ne (alSalamCarlitz_rec_eq hq0 hq1 ha0) hmem horth).2 n
    have hprod_all : ∀ k : ℕ, (∏ j ∈ Finset.range k, (C (j + 1) / A j)) =
        qPochhammer q q k / (a * q) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Finset.prod_range_succ, ih, qPochhammer_succ, pow_succ (a * q) j]
        dsimp [A, C]
        have hj : q ^ j ≠ 0 := pow_ne_zero j hq0.ne'
        rw [pow_succ q j, mul_pow]
        field_simp [ha0.ne', hq0.ne', hj]; ring
    have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
    have hinf_ne : qPochhammerInf (a * q) q ≠ 0 := (qPochhammerInf_pos_of_lt_one haq1 hq0 hq1).ne'
    have hq_ne : qPochhammer q q n ≠ 0 := (qPochhammer_pos hq1 hq0.le hq1.le n).ne'
    have haq_ne : (a * q) ^ n ≠ 0 := pow_ne_zero n (mul_pos ha0 hq0).ne'
    rw [show (fun x ↦ (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x *
        alSalamCarlitzP q a n x) *
        (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a n x)) =
        fun x ↦ (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x *
        alSalamCarlitzP q a n x) ^ 2 from funext fun x ↦ (sq _).symm,
      hnorm_rec, hprod_all n, alSalamCarlitz_tsum_natPhi0_sq hq0 hq1 ha0 haq,
      alSalamCarlitz_dNorm_sq hq0 hq1 ha0 haq n]
    field_simp [hinf_ne, hq_ne, haq_ne]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    exact horth n m hne

/-- Exact orthonormal normalization `d_n^2 \sum_x \phi_0(x)^2 \check P_n(x)^2 = 1` and
`\sum_x (d_n \phi_0(x) \check P_n(x))^2 = 1`. -/
theorem alSalamCarlitz_norm_eq (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    (n : ℕ) :
    (alSalamCarlitzDNorm q a n) ^ 2 *
        ∑' x, (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x *
          alSalamCarlitzP q a n x) ^ 2 = 1 ∧
      ∑' x, (alSalamCarlitzDNorm q a n *
        natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x *
          alSalamCarlitzP q a n x) ^ 2 = 1 := by
  have hd_ne : (alSalamCarlitzDNorm q a n) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (alSalamCarlitz_dNorm_pos hq0 hq1 ha0 haq n).ne'
  have h1 : (alSalamCarlitzDNorm q a n) ^ 2 *
      ∑' x, (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x *
        alSalamCarlitzP q a n x) ^ 2 = 1 := by
    have ho := alSalamCarlitz_orthogonality hq0 hq1 ha0 haq n n
    simp only [↓reduceIte, ← sq] at ho
    rw [ho, mul_inv_cancel₀ hd_ne]
  refine ⟨h1, ?_⟩
  rw [show (fun x ↦ (alSalamCarlitzDNorm q a n *
      natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a n x) ^ 2) =
      fun x ↦ (alSalamCarlitzDNorm q a n) ^ 2 *
        (natPhi0 (alSalamCarlitzB q a) (alSalamCarlitzD q a) x * alSalamCarlitzP q a n x) ^ 2
      from funext fun x ↦ by ring, tsum_mul_left, h1]

/-- Completeness `\sum_{n = 0}^\infty d_n^2 = 1` (`HasSum` and `tsum` forms) via Euler's first
`q`-exponential series `QCalculus.hasSum_inv_qPochhammer_mul_pow`. -/
theorem alSalamCarlitz_hasSum_d_sq (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹) :
    HasSum (fun n ↦ (alSalamCarlitzDNorm q a n) ^ 2) 1 ∧
      ∑' n, (alSalamCarlitzDNorm q a n) ^ 2 = 1 := by
  have haq1 : a * q < 1 := mul_lt_one_of_lt_inv hq0 haq
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have haq_norm : ‖a * q‖ < 1 := by rwa [Real.norm_of_nonneg (mul_pos ha0 hq0).le]
  have hinf_ne : qPochhammerInf (a * q) q ≠ 0 := (qPochhammerInf_pos_of_lt_one haq1 hq0 hq1).ne'
  have hsum := (QCalculus.hasSum_inv_qPochhammer_mul_pow hq_norm haq_norm).mul_right
    (qPochhammerInf (a * q) q)
  rw [one_div_mul_cancel hinf_ne] at hsum
  have hfin : HasSum (fun n ↦ (alSalamCarlitzDNorm q a n) ^ 2) 1 :=
    hsum.congr_fun fun n ↦ alSalamCarlitz_dNorm_sq hq0 hq1 ha0 haq n
  exact ⟨hfin, hfin.tsum_eq⟩

private lemma alSalamCarlitz_E_props (hq0 : 0 < q) (hq1 : q < 1) :
    alSalamCarlitzE q 0 = 0 ∧ (∀ n, 1 ≤ n → 0 < alSalamCarlitzE q n) ∧
      Function.Injective (alSalamCarlitzE q) :=
  ⟨by simp, fun n hn ↦ sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)), fun m n h ↦ by
    simp only [alSalamCarlitzE_apply] at h
    exact (pow_right_strictAnti₀ hq0 hq1).injective (by linarith)⟩

/-- Continuous-time Al-Salam--Carlitz II initial-value problem, probability conservation,
transition probability kernel, and convergence as `t → ∞` to `natStationaryDist`. -/
theorem alSalamCarlitz_contBD_ivp (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹) :
    let B := alSalamCarlitzB q a; let D := alSalamCarlitzD q a;
    let E := alSalamCarlitzE q;
    let φ : ℕ → ℕ → ℝ := fun n x ↦
      alSalamCarlitzDNorm q a n * natPhi0 B D x * alSalamCarlitzP q a n x;
    let K_ct : ℝ → ℕ → ℕ → ℝ := fun t x y ↦
      φ 0 x * (φ 0 y)⁻¹ * ∑' n, Real.exp (-E n * t) * φ n x * φ n y;
    (∀ n x, natMarkovStep (natContBDKernel B D) (fun y ↦ φ 0 y * φ n y) x =
      -E n * (φ 0 x * φ n x)) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φ 0 y) 2 →
      let c : ℕ → ℝ := fun n ↦ ∑' y, φ n y * (p₀ y / φ 0 y);
      let P_ct : ℝ → ℕ → ℝ := fun t x ↦ φ 0 x * ∑' n, c n * Real.exp (-E n * t) * φ n x;
      (∀ x, P_ct 0 x = p₀ x) ∧
      (∀ t ≥ 0, ∀ x, HasDerivAt (fun s ↦ P_ct s x)
        (natMarkovStep (natContBDKernel B D) (P_ct t) x) t) ∧
      (∀ t ≥ 0, HasSum (P_ct t) (c 0)) ∧ ((∀ y, 0 ≤ p₀ y) → ∀ t ≥ 0, ∀ x, 0 ≤ P_ct t x) ∧
      (∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (c 0 * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c 0 = 1 ∧ (∀ t ≥ 0, IsNatProbDist (P_ct t)) ∧
        ∀ x, Tendsto (fun t ↦ P_ct t x) atTop (𝓝 (natStationaryDist B D x)))) ∧
    (∀ x y, K_ct 0 x y = if x = y then 1 else 0) ∧ (∀ t ≥ 0, IsNatColStochastic (K_ct t)) ∧
    (∀ t ≥ 0, ∀ x y, HasDerivAt (fun s ↦ K_ct s x y)
      (natMarkovStep (natContBDKernel B D) (fun z ↦ K_ct t z y) x) t) ∧
    (∀ x y, Tendsto (fun t ↦ K_ct t x y) atTop (𝓝 (natStationaryDist B D x))) := by
  have hE := alSalamCarlitz_E_props hq0 hq1
  exact natContBD_singleComponent_ivp (alSalamCarlitz_isNatContBDRates hq0 hq1 ha0 haq)
    (alSalamCarlitz_rate_bound hq0 hq1 ha0 haq) (alSalamCarlitzP_zero_left q a)
    (alSalamCarlitzP_zero_right q a) (alSalamCarlitz_diff_eq hq0 hq1 ha0)
    (alSalamCarlitz_dNorm_pos hq0 hq1 ha0 haq) (alSalamCarlitz_hasSum_d_sq hq0 hq1 ha0 haq).1
    (alSalamCarlitz_hatPhi_memℓp_two hq0 hq1 ha0 haq)
    (fun n ↦ (alSalamCarlitz_norm_eq hq0 hq1 ha0 haq n).2) hE.1 hE.2.1 hE.2.2

/-- Discrete-time Al-Salam--Carlitz II initial-value problem, eigenvalue bounds `|\kappa(n)| < 1`,
`ℓ`-step transition matrix, and convergence as `ℓ → ∞` to `natStationaryDist` for any step size
`0 < t_S < 1`. -/
theorem alSalamCarlitz_discreteBD_ivp (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (haq : a < q⁻¹)
    {t_S : ℝ} (ht : 0 < t_S) (ht1 : t_S < 1) :
    let B := alSalamCarlitzB q a; let D := alSalamCarlitzD q a;
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z);
    let φ : ℕ → ℕ → ℝ := fun n x ↦
      alSalamCarlitzDNorm q a n * natPhi0 B D x * alSalamCarlitzP q a n x;
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * alSalamCarlitzE q n;
    (κ 0 = 1 ∧ ∀ n, 1 ≤ n → |κ n| < 1) ∧
    (∀ n x, natMarkovStep L (fun y ↦ φ 0 y * φ n y) x = κ n * (φ 0 x * φ n x)) ∧
    (∀ {p₀ : ℕ → ℝ}, Memℓp (fun y ↦ p₀ y / φ 0 y) 2 →
      let c : ℕ → ℝ := fun n ↦ ∑' y, φ n y * (p₀ y / φ 0 y);
      (∀ ℓ x, (natMarkovStep L)^[ℓ] p₀ x = φ 0 x * ∑' n, c n * (κ n) ^ ℓ * φ n x) ∧
      (∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
        (𝓝 (c 0 * natStationaryDist B D x))) ∧
      (IsNatProbDist p₀ → c 0 = 1 ∧ (∀ ℓ, IsNatProbDist ((natMarkovStep L)^[ℓ] p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] p₀ x) atTop
          (𝓝 (natStationaryDist B D x)))) ∧
    (∀ ℓ x y, natMarkovKernelPow L ℓ x y =
      φ 0 x * (φ 0 y)⁻¹ * ∑' n, (κ n) ^ ℓ * φ n x * φ n y) ∧
    (∀ x y,
      Tendsto (fun ℓ ↦ natMarkovKernelPow L ℓ x y) atTop (𝓝 (natStationaryDist B D x))) := by
  have hE := alSalamCarlitz_E_props hq0 hq1
  exact natDiscreteBD_singleComponent_ivp (alSalamCarlitz_isNatContBDRates hq0 hq1 ha0 haq)
    (alSalamCarlitz_rate_bound hq0 hq1 ha0 haq) ht (by linarith) (alSalamCarlitzP_zero_left q a)
    (alSalamCarlitzP_zero_right q a) (alSalamCarlitz_diff_eq hq0 hq1 ha0)
    (alSalamCarlitz_dNorm_pos hq0 hq1 ha0 haq) (alSalamCarlitz_hasSum_d_sq hq0 hq1 ha0 haq).1
    (alSalamCarlitz_hatPhi_memℓp_two hq0 hq1 ha0 haq)
    (fun n ↦ (alSalamCarlitz_norm_eq hq0 hq1 ha0 haq n).2) hE.1 hE.2.1 hE.2.2

/-- Spectral representations of `\mathcal H`, `L_{BD}`, and `L` for Al-Salam--Carlitz II in
both orthonormal and explicit polynomial forms. -/
theorem alSalamCarlitz_spectral_representations (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (haq : a < q⁻¹) (t_S : ℝ) (x y : ℕ) :
    let B := alSalamCarlitzB q a; let D := alSalamCarlitzD q a;
    let P := alSalamCarlitzP q a; let E := alSalamCarlitzE q;
    let d := alSalamCarlitzDNorm q a;
    let φ : ℕ → ℕ → ℝ := fun n z ↦ d n * natPhi0 B D z * P n z;
    let κ : ℕ → ℝ := fun n ↦ 1 - t_S * E n;
    HasSum (fun n ↦ E n * φ n x * φ n y) (natSymHamiltonianEntry B D x y) ∧
    HasSum (fun n ↦ -φ 0 x * E n * φ n x * φ n y * (φ 0 y)⁻¹) (natContBDKernel B D x y) ∧
    HasSum (fun n ↦ -natStationaryDist B D x * E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y)
      (natContBDKernel B D x y) ∧
    HasSum (fun n ↦ φ 0 x * κ n * φ n x * φ n y * (φ 0 y)⁻¹)
      (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y) ∧
    HasSum (fun n ↦ natStationaryDist B D x * κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y)
      (natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y) := by
  have hE := alSalamCarlitz_E_props hq0 hq1
  exact natBD_singleComponent_spectral_representations
    (alSalamCarlitz_isNatContBDRates hq0 hq1 ha0 haq) (alSalamCarlitz_rate_bound hq0 hq1 ha0 haq)
    (alSalamCarlitzP_zero_left q a) (alSalamCarlitzP_zero_right q a)
    (alSalamCarlitz_diff_eq hq0 hq1 ha0) (alSalamCarlitz_dNorm_pos hq0 hq1 ha0 haq)
    (alSalamCarlitz_hasSum_d_sq hq0 hq1 ha0 haq).1
    (alSalamCarlitz_hatPhi_memℓp_two hq0 hq1 ha0 haq)
    (fun n ↦ (alSalamCarlitz_norm_eq hq0 hq1 ha0 haq n).2) hE.2.2 t_S x y

/-- Concrete intended-domain non-vacuity witness at `q = 1 / 2`, `a = 1`, `t_S = 1 / 2`: verifies
admissibility, strict rate bound `< 1`, exact rational values of `natPhi0` and `alSalamCarlitzP`,
completeness `HasSum (d n ^ 2) 1`, and discrete-time convergence from `\delta_0` to
`natStationaryDist`. -/
theorem alSalamCarlitz_witness :
    let q : ℝ := 1 / 2; let a : ℝ := 1; let t_S : ℝ := 1 / 2;
    let B := alSalamCarlitzB q a; let D := alSalamCarlitzD q a;
    let L := natDiscreteBDKernel (fun z ↦ t_S * B z) (fun z ↦ t_S * D z);
    IsNatContBDRates B D ∧ (∀ x, B x + D x < 1) ∧
      (natPhi0 B D 1) ^ 2 = 2 ∧ (natPhi0 B D 2) ^ 2 = 4 / 9 ∧
      alSalamCarlitzP q a 1 1 = 0 ∧ alSalamCarlitzP q a 1 2 = -2 ∧
      HasSum (fun n ↦ (alSalamCarlitzDNorm q a n) ^ 2) 1 ∧
      ∀ x, Tendsto (fun ℓ ↦ (natMarkovStep L)^[ℓ] (fun z ↦ if z = 0 then (1 : ℝ) else 0) x)
        atTop (𝓝 (natStationaryDist B D x)) := by
  intro q a t_S B D L
  have hq0 : (0 : ℝ) < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have ha0 : (0 : ℝ) < a := by norm_num [a]
  have haq : a < q⁻¹ := by norm_num [q, a]
  have hphi1 : (natPhi0 B D 1) ^ 2 = 2 := by
    rw [alSalamCarlitz_natPhi0_sq hq0 hq1 ha0 haq 1, qPochhammer_one, qPochhammer_one]
    norm_num [q, a]
  have hphi2 : (natPhi0 B D 2) ^ 2 = 4 / 9 := by
    rw [alSalamCarlitz_natPhi0_sq hq0 hq1 ha0 haq 2, qPochhammer_succ, qPochhammer_one,
      qPochhammer_succ, qPochhammer_one]
    norm_num [q, a]
  have hP11 : alSalamCarlitzP q a 1 1 = 0 := by
    rw [alSalamCarlitzP_apply, QCalculus.phi20_inv_pow_eq_sum_range hq0.ne',
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [qPochhammer_zero, qPochhammer_one]
    norm_num [q, a]
  have hP12 : alSalamCarlitzP q a 1 2 = -2 := by
    rw [alSalamCarlitzP_apply, QCalculus.phi20_inv_pow_eq_sum_range hq0.ne',
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [qPochhammer_zero, qPochhammer_one]
    norm_num [q, a]
  have hdisc := alSalamCarlitz_discreteBD_ivp hq0 hq1 ha0 haq (t_S := t_S) (by norm_num [t_S])
    (by norm_num [t_S])
  have hp0_mem : Memℓp (fun y ↦ (if y = 0 then (1 : ℝ) else 0) /
      (alSalamCarlitzDNorm q a 0 * natPhi0 B D y * alSalamCarlitzP q a 0 y)) 2 :=
    memℓp_two_div_of_support_finite ((Set.finite_singleton 0).subset fun z hz ↦ by
      rw [Set.mem_singleton_iff]; by_contra hne
      exact hz (by simp [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]))
  exact ⟨alSalamCarlitz_isNatContBDRates hq0 hq1 ha0 haq,
    alSalamCarlitz_rate_add_lt_one hq0 hq1 ha0 haq, hphi1, hphi2, hP11, hP12,
    (alSalamCarlitz_hasSum_d_sq hq0 hq1 ha0 haq).1,
    ((hdisc.2.2.1 hp0_mem).2.2 (isNatProbDist_ite 0)).2.2⟩

end OrthogonalityAndIVP

end Papers.arxiv_2106_03284
