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

public import Papers.arxiv_2106_03284.BirthDeathFinite
public import PaperLib.Analysis.OrthogonalPolynomials.BasicHypergeometricDifference
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Finite Birth-and-Death Processes: Affine `q`-Krawtchouk and `q`-Krawtchouk

Formalization under standard Lean axioms of Sections 4.5 (`affine q-Krawtchouk`,
`main.tex:849–869`) and 4.6 (`q-Krawtchouk`, `main.tex:873–894`) of Ryu Sasaki,
*Exactly solvable discrete time birth and death processes*, `arXiv:2106.03284v1`:
- **§4.5 Affine `q`-Krawtchouk** (`0 < q < 1`, `0 < p < q⁻¹`): quadratic rates `B, D`,
  `\check P_n(x)`, `\phi_0(x)^2`, total mass `(p q)^{-N}`, self-dual eigensystem, IVPs,
  spectral representations, and witness (`N = 2, q = 1 / 2, p = 1, t_S = 1 / 8`).
- **§4.6 `q`-Krawtchouk** (`0 < q < 1`, `p > 0`): linear rates `B, D`, `\check P_n(x)`,
  `\phi_0(x)^2`, total mass `(-p q; q)_N / (p^N q^{N(N + 1)/2})`, three-term eigensystem,
  IVPs, spectral representations, and witness (`N = 2, q = 1 / 2, p = 1, t_S = 1 / 8`).

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset TauCeti
open scoped BigOperators Matrix Topology

private lemma mul_lt_one_of_lt_inv {q p : ℝ} (hq0 : 0 < q) (hpq : p < q⁻¹) : p * q < 1 :=
  (mul_lt_mul_of_pos_right hpq hq0).trans_eq (inv_mul_cancel₀ hq0.ne')

private lemma qPochhammer_two (a q : ℝ) : qPochhammer a q 2 = (1 - a) * (1 - a * q) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, qPochhammer_succ, qPochhammer_one, pow_one]

private lemma qPochhammer_sub_succ {N k : ℕ} (hk : k < N) (q : ℝ) :
    qPochhammer q q (N - k) = qPochhammer q q (N - (k + 1)) * (1 - q ^ (N - k)) := by
  conv_lhs => rw [show N - k = (N - (k + 1)) + 1 by omega, qPochhammer_succ]
  rw [← pow_succ', show N - (k + 1) + 1 = N - k by omega]

private lemma sum_qBinom_mul_qPochhammer_mul_pow {R : Type*} [CommRing R] (q : R) :
    ∀ (N : ℕ) (z : R),
      ∑ x ∈ range (N + 1), QAnalogue.qBinom q N x * qPochhammer z q x * z ^ (N - x) = 1
  | 0, z => by simp
  | N + 1, z => by
    have hsplit : (∑ x ∈ range (N + 2),
          QAnalogue.qBinom q (N + 1) x * qPochhammer z q x * z ^ (N + 1 - x)) =
        (∑ x ∈ range (N + 1),
          QAnalogue.qBinom q N (x + 1) * qPochhammer z q (x + 1) * z ^ (N - x)) +
        (∑ x ∈ range (N + 1),
          q ^ (N - x) * QAnalogue.qBinom q N x * qPochhammer z q (x + 1) * z ^ (N - x)) +
        z ^ (N + 1) := by
      rw [sum_range_succ' _ (N + 1)]
      simp only [QAnalogue.qBinom_zero_right, qPochhammer_zero, Nat.sub_zero, one_mul,
        Nat.add_sub_add_right, ← sum_add_distrib]
      exact congrArg (· + z ^ (N + 1))
        (sum_congr rfl fun x _ ↦ by rw [QAnalogue.qBinom_succ_succ']; ring)
    have hfirst : (∑ x ∈ range (N + 1),
          QAnalogue.qBinom q N (x + 1) * qPochhammer z q (x + 1) * z ^ (N - x)) + z ^ (N + 1) =
        z * ∑ x ∈ range (N + 1), QAnalogue.qBinom q N x * qPochhammer z q x * z ^ (N - x) := by
      rw [sum_range_succ _ N, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self N), zero_mul,
        zero_mul, add_zero, sum_range_succ' _ N]
      simp only [QAnalogue.qBinom_zero_right, qPochhammer_zero, Nat.sub_zero, one_mul, mul_add,
        mul_sum]
      refine congrArg₂ (· + ·) (sum_congr rfl fun x hx ↦ ?_) (by rw [← pow_succ'])
      rw [show N - x = N - (x + 1) + 1 by have := mem_range.mp hx; omega, pow_succ']; ring
    have hsecond : (∑ x ∈ range (N + 1),
          q ^ (N - x) * QAnalogue.qBinom q N x * qPochhammer z q (x + 1) * z ^ (N - x)) =
        (1 - z) * ∑ x ∈ range (N + 1),
          QAnalogue.qBinom q N x * qPochhammer (z * q) q x * (z * q) ^ (N - x) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ ↦ by rw [qPochhammer_succ_left, mul_pow]; ring
    rw [hsplit, add_right_comm, hfirst, hsecond, sum_qBinom_mul_qPochhammer_mul_pow q N z,
      sum_qBinom_mul_qPochhammer_mul_pow q N (z * q)]
    ring

private lemma nat_two_mul_mul_pred_div_two (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  cases m with | zero => simp | succ k =>
    rw [Nat.succ_sub_one, Nat.mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

private lemma nat_two_mul_mul_succ_div_two (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

private lemma nat_mul_pred_div_two_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  have h : 2 * ((k + 1) * k / 2) = 2 * (k * (k - 1) / 2 + k) := by
    rw [Nat.mul_add 2, nat_two_mul_mul_pred_div_two,
      show (k + 1) * k = k * (k + 1) by ring, nat_two_mul_mul_succ_div_two]
    cases k with | zero => simp | succ m => rw [Nat.succ_sub_one]; ring
  omega

private lemma nat_mul_pred_div_two_sub {N k : ℕ} (hk : k ≤ N) :
    k * (k - 1) / 2 + N * (N + 1) / 2 = (N - k) * (N - k + 1) / 2 + k * N := by
  have h : 2 * (k * (k - 1) / 2 + N * (N + 1) / 2) =
      2 * ((N - k) * (N - k + 1) / 2 + k * N) := by
    rw [Nat.mul_add 2, nat_two_mul_mul_pred_div_two, nat_two_mul_mul_succ_div_two,
      Nat.mul_add 2, nat_two_mul_mul_succ_div_two]
    cases k with | zero => simp | succ m => rw [Nat.succ_sub_one]; zify [hk]; ring
  omega

/-! ### 1. Affine `q`-Krawtchouk (`§4.5`, `main.tex:849–869`) -/

/-- Affine `q`-Krawtchouk birth rate `B(x) = (q^{x - N} - 1)(1 - p q^{x + 1})`. -/
noncomputable def affineQKrawtchoukB (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  (q ^ x / q ^ N - 1) * (1 - p * q ^ (x + 1))
lemma affineQKrawtchoukB_def (q : ℝ) (N : ℕ) (p : ℝ) :
    affineQKrawtchoukB q N p = fun x ↦ (q ^ x / q ^ N - 1) * (1 - p * q ^ (x + 1)) := by rfl
@[simp, grind =] lemma affineQKrawtchoukB_apply (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    affineQKrawtchoukB q N p x = (q ^ x / q ^ N - 1) * (1 - p * q ^ (x + 1)) := by rfl

/-- Affine `q`-Krawtchouk death rate `D(x) = p q^{x - N} (1 - q^x)`. -/
noncomputable def affineQKrawtchoukD (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  p * (q ^ x / q ^ N) * (1 - q ^ x)
lemma affineQKrawtchoukD_def (q : ℝ) (N : ℕ) (p : ℝ) :
    affineQKrawtchoukD q N p = fun x ↦ p * (q ^ x / q ^ N) * (1 - q ^ x) := by rfl
@[simp, grind =] lemma affineQKrawtchoukD_apply (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    affineQKrawtchoukD q N p x = p * (q ^ x / q ^ N) * (1 - q ^ x) := by rfl

/-- Affine `q`-Krawtchouk eigenvalue `\mathcal E(n) = q^{-n} - 1`. -/
noncomputable def affineQKrawtchoukE (q : ℝ) (n : ℕ) : ℝ := (q ^ n)⁻¹ - 1
lemma affineQKrawtchoukE_def (q : ℝ) : affineQKrawtchoukE q = fun n ↦ (q ^ n)⁻¹ - 1 := by rfl
@[simp, grind =] lemma affineQKrawtchoukE_apply (q : ℝ) (n : ℕ) :
    affineQKrawtchoukE q n = (q ^ n)⁻¹ - 1 := by rfl

/-- Affine `q`-Krawtchouk sinusoidal coordinate `\eta(x) = q^{-x} - 1`. -/
noncomputable def affineQKrawtchoukEta (q : ℝ) (x : ℕ) : ℝ := (q ^ x)⁻¹ - 1
lemma affineQKrawtchoukEta_def (q : ℝ) : affineQKrawtchoukEta q = fun x ↦ (q ^ x)⁻¹ - 1 := by rfl
@[simp, grind =] lemma affineQKrawtchoukEta_apply (q : ℝ) (x : ℕ) :
    affineQKrawtchoukEta q x = (q ^ x)⁻¹ - 1 := by rfl

/-- Affine `q`-Krawtchouk eigenpolynomial
`\check P_n(x) = {}_3\phi_2(q^{-n}, q^{-x}, 0; p q, q^{-N}; q, q)`. -/
noncomputable def affineQKrawtchoukP (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi32 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 (p * q) ((q ^ N)⁻¹) q q
lemma affineQKrawtchoukP_def (q : ℝ) (N : ℕ) (p : ℝ) : affineQKrawtchoukP q N p =
    fun n x ↦ QCalculus.phi32 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 (p * q) ((q ^ N)⁻¹) q q := by rfl
@[simp, grind =] lemma affineQKrawtchoukP_apply (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) :
    affineQKrawtchoukP q N p n x =
      QCalculus.phi32 ((q ^ n)⁻¹) ((q ^ x)⁻¹) 0 (p * q) ((q ^ N)⁻¹) q q := by rfl

/-- Affine `q`-Krawtchouk normalization constant
`d_n = \sqrt{\frac{(q; q)_N}{(q; q)_n (q; q)_{N - n}} \frac{(p q; q)_n}{(p q)^n} (p q)^N}`. -/
noncomputable def affineQKrawtchoukDNorm (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
    (qPochhammer (p * q) q n / (p * q) ^ n) * (p * q) ^ N)
lemma affineQKrawtchoukDNorm_def (q : ℝ) (N : ℕ) (p : ℝ) : affineQKrawtchoukDNorm q N p = fun n ↦
    Real.sqrt (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
      (qPochhammer (p * q) q n / (p * q) ^ n) * (p * q) ^ N) := by rfl
@[simp, grind =] lemma affineQKrawtchoukDNorm_apply (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    affineQKrawtchoukDNorm q N p n = Real.sqrt (qPochhammer q q N /
      (qPochhammer q q n * qPochhammer q q (N - n)) *
      (qPochhammer (p * q) q n / (p * q) ^ n) * (p * q) ^ N) := by rfl

lemma affineQKrawtchoukP_zero_left (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    affineQKrawtchoukP q N p 0 x = 1 := by simp [affineQKrawtchoukP_apply]
lemma affineQKrawtchoukP_zero_right (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    affineQKrawtchoukP q N p n 0 = 1 := by simp [affineQKrawtchoukP_apply]
lemma affineQKrawtchoukP_symm (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) :
    affineQKrawtchoukP q N p n x = affineQKrawtchoukP q N p x n :=
  QCalculus.phi32_affineQKrawtchouk_symm p q N n x

lemma affineQKrawtchoukDNorm_pos {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    (hpq : p < q⁻¹) (N n : ℕ) : 0 < affineQKrawtchoukDNorm q N p n := by
  have hpq1 := mul_lt_one_of_lt_inv hq0 hpq; have hpq0 := mul_pos hp0 hq0
  rw [affineQKrawtchoukDNorm_apply]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (div_pos (qPochhammer_pos hq1 hq0.le hq1.le N)
    (mul_pos (qPochhammer_pos hq1 hq0.le hq1.le n) (qPochhammer_pos hq1 hq0.le hq1.le (N - n))))
    (div_pos (qPochhammer_pos hpq1 hq0.le hq1.le n) (pow_pos hpq0 n))) (pow_pos hpq0 N))

lemma affineQKrawtchoukDNorm_sq {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    (hpq : p < q⁻¹) (N n : ℕ) :
    (affineQKrawtchoukDNorm q N p n) ^ 2 =
      qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
        (qPochhammer (p * q) q n / (p * q) ^ n) * (p * q) ^ N := by
  have hpos := affineQKrawtchoukDNorm_pos hq0 hq1 hp0 hpq N n
  rw [affineQKrawtchoukDNorm_apply] at hpos ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

lemma affineQKrawtchoukDNorm_zero_sq {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    (hpq : p < q⁻¹) (N : ℕ) : (affineQKrawtchoukDNorm q N p 0) ^ 2 = (p * q) ^ N := by
  rw [affineQKrawtchoukDNorm_sq hq0 hq1 hp0 hpq N 0]
  simp [(qPochhammer_pos hq1 hq0.le hq1.le N).ne']

/-- Admissibility of the affine `q`-Krawtchouk rates on `{0, ..., N}` for `0 < q < 1` and
`0 < p < q⁻¹`. -/
theorem affineQKrawtchouk_isFinContBDRates {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hpq : p < q⁻¹) :
    IsFinContBDRates N (affineQKrawtchoukB q N p) (affineQKrawtchoukD q N p) := by
  refine isFinContBDRates_iff.mpr
    ⟨by simp, by simp [(pow_pos hq0 N).ne'], fun x hx ↦ ?_, fun x hx1 _ ↦ ?_⟩
  · have hb1 : 0 < q ^ x / q ^ N - 1 :=
      sub_pos.mpr ((one_lt_div (pow_pos hq0 N)).mpr (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hx))
    have hle : p * q ^ (x + 1) ≤ p * q := mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_pos x)).trans_eq (pow_one q)) hp0.le
    exact mul_pos hb1 (by linarith [mul_lt_one_of_lt_inv hq0 hpq])
  · exact mul_pos (mul_pos hp0 (div_pos (pow_pos hq0 x) (pow_pos hq0 N)))
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))

/-- Exact affine `q`-Krawtchouk ground-state weight
`\phi_0(x)^2 = \frac{(q; q)_N}{(q; q)_x (q; q)_{N - x}} \frac{(p q; q)_x}{(p q)^x}`. -/
theorem affineQKrawtchouk_finPhi0_sq {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hpq : p < q⁻¹) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (affineQKrawtchoukB q N p) (affineQKrawtchoukD q N p) x) ^ 2 =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        (qPochhammer (p * q) q x / (p * q) ^ x) := by
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  rw [(affineQKrawtchouk_isFinContBDRates (N := N) hq0 hq1 hp0 hpq).finPhi0_sq hx]
  induction x with
  | zero => simp [(qPochhammer_pos hq1 hq0.le hq1.le N).ne']
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hx
    have hqN : q ^ N = q ^ k * q ^ (N - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
    have hqrat0 : q ^ k / q ^ N = (q ^ (N - k))⁻¹ := by
      rw [hqN, div_mul_cancel_left₀ (pow_pos hq0 k).ne']
    have hqrat1 : q ^ (k + 1) / q ^ N = q / q ^ (N - k) := by
      rw [pow_succ, hqN, mul_div_mul_left _ _ (pow_pos hq0 k).ne']
    rw [prod_range_succ, ih hk.le, affineQKrawtchoukB_apply, affineQKrawtchoukD_apply,
      qPochhammer_succ q q k, qPochhammer_succ (p * q) q k, qPochhammer_sub_succ hk q,
      pow_succ (p * q) k, show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'],
      show 1 - p * q * q ^ k = 1 - p * q ^ (k + 1) by rw [pow_succ']; ring, hqrat0, hqrat1]
    field_simp [(qPochhammer_pos hq1 hq0.le hq1.le k).ne',
      (qPochhammer_pos hq1 hq0.le hq1.le (N - (k + 1))).ne',
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne',
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega : N - k ≠ 0))).ne', (pow_pos hpq0 k).ne',
      (pow_pos hq0 (N - k)).ne', hq0.ne', hp0.ne']

/-- Affine `q`-Krawtchouk ground-state total mass `\sum_x \phi_0(x)^2 = (p q)^{-N}`. -/
theorem affineQKrawtchouk_sum_finPhi0_sq (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hpq : p < q⁻¹) :
    (∑ x : Fin (N + 1), (finPhi0 (affineQKrawtchoukB q N p) (affineQKrawtchoukD q N p) x) ^ 2) =
      ((p * q) ^ N)⁻¹ := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hpq_ne : p * q ≠ 0 := (mul_pos hp0 hq0).ne'
  have hsum : (∑ x : Fin (N + 1),
        (finPhi0 (affineQKrawtchoukB q N p) (affineQKrawtchoukD q N p) x) ^ 2) =
      (∑ x ∈ range (N + 1), QAnalogue.qBinom q N x * qPochhammer (p * q) q x * (p * q) ^ (N - x)) *
        ((p * q) ^ N)⁻¹ := by
    rw [← Fin.sum_univ_eq_sum_range, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    have hx : (x : ℕ) ≤ N := Nat.le_of_lt_succ x.isLt
    rw [affineQKrawtchouk_finPhi0_sq hq0 hq1 hp0 hpq hx,
      ← QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hqnorm hx]
    have hpow : (p * q) ^ N = (p * q) ^ (x : ℕ) * (p * q) ^ (N - (x : ℕ)) := by
      rw [← pow_add, Nat.add_sub_cancel' hx]
    field_simp [pow_ne_zero (x : ℕ) hpq_ne, pow_ne_zero N hpq_ne]; rw [hpow]; ring
  rw [hsum, sum_qBinom_mul_qPochhammer_mul_pow q N (p * q), one_mul]

/-- Affine `q`-Krawtchouk stationary probability
`\pi(x) = \frac{(q; q)_N}{(q; q)_x (q; q)_{N - x}} \frac{(p q; q)_x}{(p q)^x} (p q)^N`. -/
theorem affineQKrawtchouk_stationaryDist (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hpq : p < q⁻¹) (x : Fin (N + 1)) :
    finStationaryDist N (affineQKrawtchoukB q N p) (affineQKrawtchoukD q N p) x =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        (qPochhammer (p * q) q x / (p * q) ^ (x : ℕ)) * (p * q) ^ N := by
  rw [finStationaryDist_apply,
    affineQKrawtchouk_finPhi0_sq hq0 hq1 hp0 hpq (Nat.le_of_lt_succ x.isLt),
    affineQKrawtchouk_sum_finPhi0_sq N hq0 hq1 hp0 hpq, div_inv_eq_mul]

/-- Difference equation for the affine `q`-Krawtchouk eigenpolynomials (`n ≤ N`). -/
theorem affineQKrawtchouk_diff_eq {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : p < q⁻¹) {n : ℕ} (hn : n ≤ N) (x : ℕ) :
    affineQKrawtchoukB q N p x *
        (affineQKrawtchoukP q N p n x - affineQKrawtchoukP q N p n (x + 1)) +
      affineQKrawtchoukD q N p x *
        (affineQKrawtchoukP q N p n x - affineQKrawtchoukP q N p n (x - 1)) =
      affineQKrawtchoukE q n * affineQKrawtchoukP q N p n x := by
  simpa only [affineQKrawtchoukB_apply, affineQKrawtchoukD_apply, affineQKrawtchoukP_apply,
    affineQKrawtchoukE_apply] using QCalculus.phi32_affineQKrawtchouk_diff_eq hq0.ne' hn
      (qPochhammer_pos hq1 hq0.le hq1.le N).ne'
      (qPochhammer_pos (mul_lt_one_of_lt_inv hq0 hpq) hq0.le hq1.le n).ne' x

/-- Dual difference equation (three-term recurrence) for affine `q`-Krawtchouk (`x ≤ N`). -/
theorem affineQKrawtchouk_rec_eq {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : p < q⁻¹) {x : ℕ} (hx : x ≤ N) (n : ℕ) :
    affineQKrawtchoukB q N p n *
        (affineQKrawtchoukP q N p n x - affineQKrawtchoukP q N p (n + 1) x) +
      affineQKrawtchoukD q N p n *
        (affineQKrawtchoukP q N p n x - affineQKrawtchoukP q N p (n - 1) x) =
      affineQKrawtchoukEta q x * affineQKrawtchoukP q N p n x := by
  have h := QCalculus.phi32_affineQKrawtchouk_rec_eq hq0.ne' hx
    (qPochhammer_pos hq1 hq0.le hq1.le N).ne'
    (qPochhammer_pos (mul_lt_one_of_lt_inv hq0 hpq) hq0.le hq1.le x).ne' n
  dsimp only at h; simp only [affineQKrawtchoukB_apply, affineQKrawtchoukD_apply,
    affineQKrawtchoukP_apply, affineQKrawtchoukEta_apply]; linarith

/-- Complete finite BD eigensystem for the affine `q`-Krawtchouk family
(`0 < q < 1`, `0 < p < q⁻¹`). -/
theorem affineQKrawtchouk_isFinBDEigensystem (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hpq : p < q⁻¹) :
    IsFinBDEigensystem N (affineQKrawtchoukB q N p) (affineQKrawtchoukD q N p)
      (affineQKrawtchoukP q N p) (affineQKrawtchoukE q) (affineQKrawtchoukDNorm q N p) := by
  have hBD := affineQKrawtchouk_isFinContBDRates (N := N) hq0 hq1 hp0 hpq
  refine finBD_exactSolvable_of_dualRates (η := affineQKrawtchoukEta q) hBD hBD
    (fun n _ ↦ affineQKrawtchoukP_zero_right q N p n)
    (fun n hn x _ ↦ affineQKrawtchouk_diff_eq hq0 hq1 hpq hn x)
    (fun n _ x hx ↦ affineQKrawtchouk_rec_eq hq0 hq1 hpq hx n) (by simp)
    (fun i _ j _ hij ↦ by
      simp only [affineQKrawtchoukE_apply, sub_left_inj, inv_inj] at hij
      exact (pow_right_strictAnti₀ hq0 hq1).injective hij)
    (fun n _ ↦ affineQKrawtchoukDNorm_pos hq0 hq1 hp0 hpq N n) ?_ ?_
  · rw [affineQKrawtchoukDNorm_zero_sq hq0 hq1 hp0 hpq N,
      affineQKrawtchouk_sum_finPhi0_sq N hq0 hq1 hp0 hpq,
      mul_inv_cancel₀ (pow_ne_zero N (mul_pos hp0 hq0).ne')]
  · intro n hn; rw [affineQKrawtchoukDNorm_sq hq0 hq1 hp0 hpq N n,
      affineQKrawtchoukDNorm_zero_sq hq0 hq1 hp0 hpq N,
      affineQKrawtchouk_finPhi0_sq hq0 hq1 hp0 hpq hn]

/-- Continuous-time affine `q`-Krawtchouk IVP, transition kernel, and stationary relaxation. -/
theorem affineQKrawtchouk_contBD_ivp_and_transition (N : ℕ) {q p : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp0 : 0 < p) (hpq : p < q⁻¹) (p₀ : Fin (N + 1) → ℝ) :
    let B := affineQKrawtchoukB q N p; let D := affineQKrawtchoukD q N p
    let P := affineQKrawtchoukP q N p; let E := affineQKrawtchoukE q
    let d := affineQKrawtchoukDNorm q N p
    finContBDSol N B D P E d p₀ 0 = p₀ ∧
      (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E d p₀ s x)
        (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧
      (IsFinProbDist p₀ → ∀ x, Tendsto (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop
        (𝓝 (qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
          (qPochhammer (p * q) q x / (p * q) ^ (x : ℕ)) * (p * q) ^ N))) ∧
      (∀ x y, finContBDTransition N B D P E d 0 x y = if x = y then 1 else 0) ∧
      (∀ t x y, HasDerivAt (fun s ↦ finContBDTransition N B D P E d s x y)
        (((finContBDMatrix N B D).mulVec (fun z ↦ finContBDTransition N B D P E d t z y)) x) t) ∧
      ∀ x y, Tendsto (fun t ↦ finContBDTransition N B D P E d t x y) atTop
        (𝓝 (qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
          (qPochhammer (p * q) q x / (p * q) ^ (x : ℕ)) * (p * q) ^ N)) := by
  simpa only [affineQKrawtchouk_stationaryDist N hq0 hq1 hp0 hpq] using
    finContBD_ivp_and_transition (affineQKrawtchouk_isFinBDEigensystem N hq0 hq1 hp0 hpq) p₀

/-- Discrete-time affine `q`-Krawtchouk `ℓ`-step IVP, transition matrix, and stationary
relaxation. -/
theorem affineQKrawtchouk_discreteBD_ivp_and_transition (N : ℕ) {q p t_S : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp0 : 0 < p) (hpq : p < q⁻¹) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (affineQKrawtchoukB q N p x + affineQKrawtchoukD q N p x) < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := affineQKrawtchoukB q N p; let D := affineQKrawtchoukD q N p
    let P := affineQKrawtchoukP q N p; let E := affineQKrawtchoukE q
    let d := affineQKrawtchoukDNorm q N p
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    (∀ n : Fin (N + 1),
      L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ * finPhiHat B D P d n x) ∧
      (∀ ℓ x y, (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ *
        ∑ n : Fin (N + 1), (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧
      (IsFinProbDist p₀ → (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x) atTop
          (𝓝 (qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
            (qPochhammer (p * q) q x / (p * q) ^ (x : ℕ)) * (p * q) ^ N))) ∧
      ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop
        (𝓝 (qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
          (qPochhammer (p * q) q x / (p * q) ^ (x : ℕ)) * (p * q) ^ N)) := by
  simpa only [affineQKrawtchouk_stationaryDist N hq0 hq1 hp0 hpq] using
    finDiscreteBD_ivp_and_transition
      (affineQKrawtchouk_isFinBDEigensystem N hq0 hq1 hp0 hpq) ht hbdd p₀

/-- Spectral representations of `finSymHamiltonian`, `finContBDMatrix`, and
`finDiscreteBDMatrix` for the affine `q`-Krawtchouk process. -/
theorem affineQKrawtchouk_spectral_representations (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hpq : p < q⁻¹) (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := affineQKrawtchoukB q N p; let D := affineQKrawtchoukD q N p
    let P := affineQKrawtchoukP q N p; let E := affineQKrawtchoukE q
    let d := affineQKrawtchoukDNorm q N p
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    finSymHamiltonian N B D x y =
      ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x * finPhiHat B D P d n y ∧
    finContBDMatrix N B D x y = -finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      E n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    finContBDMatrix N B D x y = -finStationaryDist N B D x * ∑ n : Fin (N + 1),
      E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y ∧
    L x y = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      κ n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    L x y = finStationaryDist N B D x * ∑ n : Fin (N + 1),
      κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y :=
  finBD_spectral_representations (affineQKrawtchouk_isFinBDEigensystem N hq0 hq1 hp0 hpq) t_S x y

/-- Concrete non-vacuity witness for §4.5 (`N = 2`, `q = 1 / 2`, `p = 1`, `t_S = 1 / 8`). -/
theorem affineQKrawtchouk_witness :
    IsFinBDEigensystem 2 (affineQKrawtchoukB (1 / 2) 2 1) (affineQKrawtchoukD (1 / 2) 2 1)
        (affineQKrawtchoukP (1 / 2) 2 1) (affineQKrawtchoukE (1 / 2))
        (affineQKrawtchoukDNorm (1 / 2) 2 1) ∧
      finStationaryDist 2 (affineQKrawtchoukB (1 / 2) 2 1) (affineQKrawtchoukD (1 / 2) 2 1) =
        ![1 / 4, 3 / 8, 3 / 8] ∧
      affineQKrawtchoukP (1 / 2) 2 1 1 1 = 1 / 3 ∧
      ∑ n : Fin 3, (affineQKrawtchoukDNorm (1 / 2) 2 1 n) ^ 2 = 1 ∧
      ∀ p₀ : Fin 3 → ℝ, IsFinProbDist p₀ → ∀ x : Fin 3,
        Tendsto (fun ℓ ↦ ((finDiscreteBDMatrix 2
          (fun z ↦ (1 / 8 : ℝ) * affineQKrawtchoukB (1 / 2) 2 1 z)
          (fun z ↦ (1 / 8 : ℝ) * affineQKrawtchoukD (1 / 2) 2 1 z) ^ ℓ).mulVec p₀) x)
          atTop (𝓝 (![1 / 4, 3 / 8, 3 / 8] x)) := by
  have hSys := affineQKrawtchouk_isFinBDEigensystem 2 (q := 1 / 2) (p := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstat : finStationaryDist 2 (affineQKrawtchoukB (1 / 2) 2 1)
      (affineQKrawtchoukD (1 / 2) 2 1) = ![1 / 4, 3 / 8, 3 / 8] := by
    ext x; rw [affineQKrawtchouk_stationaryDist 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; fin_cases x <;> norm_num [qPochhammer_two, qPochhammer_one]
  have hP11 : affineQKrawtchoukP (1 / 2) 2 1 1 1 = 1 / 3 := by
    rw [affineQKrawtchoukP_apply, QCalculus.phi32_inv_pow_eq_sum_range (by norm_num) 1]
    simp [sum_range_succ, qPochhammer_one]; norm_num
  have hbdd : ∀ x ≤ 2, (1 / 8 : ℝ) *
      (affineQKrawtchoukB (1 / 2) 2 1 x + affineQKrawtchoukD (1 / 2) 2 1 x) < 1 := fun x hx ↦ by
    interval_cases x <;> norm_num [affineQKrawtchoukB_apply, affineQKrawtchoukD_apply]
  refine ⟨hSys, hstat, hP11, hSys.sum_d_sq, fun p₀ hp₀ x ↦ ?_⟩
  rw [← hstat]
  exact ((finDiscreteBD_ivp_and_transition hSys (by norm_num) hbdd p₀).2.2.2.2.2.1 hp₀).2 x

/-! ### 2. `q`-Krawtchouk (`§4.6`, `main.tex:873–894`) -/

/-- `q`-Krawtchouk birth rate `B(x) = q^{x - N} - 1`. -/
noncomputable def qKrawtchoukB (q : ℝ) (N x : ℕ) : ℝ := q ^ x / q ^ N - 1
lemma qKrawtchoukB_def (q : ℝ) (N : ℕ) : qKrawtchoukB q N = fun x ↦ q ^ x / q ^ N - 1 := by rfl
@[simp, grind =] lemma qKrawtchoukB_apply (q : ℝ) (N x : ℕ) :
    qKrawtchoukB q N x = q ^ x / q ^ N - 1 := by rfl

/-- `q`-Krawtchouk death rate `D(x) = p (1 - q^x)`. -/
def qKrawtchoukD (q p : ℝ) (x : ℕ) : ℝ := p * (1 - q ^ x)
lemma qKrawtchoukD_def (q p : ℝ) : qKrawtchoukD q p = fun x ↦ p * (1 - q ^ x) := by rfl
@[simp, grind =] lemma qKrawtchoukD_apply (q p : ℝ) (x : ℕ) :
    qKrawtchoukD q p x = p * (1 - q ^ x) := by rfl

/-- `q`-Krawtchouk eigenvalue `\mathcal E(n) = (q^{-n} - 1)(1 + p q^n)`. -/
noncomputable def qKrawtchoukE (q p : ℝ) (n : ℕ) : ℝ := ((q ^ n)⁻¹ - 1) * (1 + p * q ^ n)
lemma qKrawtchoukE_def (q p : ℝ) :
    qKrawtchoukE q p = fun n ↦ ((q ^ n)⁻¹ - 1) * (1 + p * q ^ n) := by rfl
@[simp, grind =] lemma qKrawtchoukE_apply (q p : ℝ) (n : ℕ) :
    qKrawtchoukE q p n = ((q ^ n)⁻¹ - 1) * (1 + p * q ^ n) := by rfl

/-- `q`-Krawtchouk sinusoidal coordinate `\eta(x) = q^{-x} - 1`. -/
noncomputable def qKrawtchoukEta (q : ℝ) (x : ℕ) : ℝ := (q ^ x)⁻¹ - 1
lemma qKrawtchoukEta_def (q : ℝ) : qKrawtchoukEta q = fun x ↦ (q ^ x)⁻¹ - 1 := by rfl
@[simp, grind =] lemma qKrawtchoukEta_apply (q : ℝ) (x : ℕ) :
    qKrawtchoukEta q x = (q ^ x)⁻¹ - 1 := by rfl

/-- `q`-Krawtchouk eigenpolynomial
`\check P_n(x) = {}_3\phi_2(q^{-n}, q^{-x}, -p q^n; q^{-N}, 0; q, q)`. -/
noncomputable def qKrawtchoukP (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi32 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (-p * q ^ n) ((q ^ N)⁻¹) 0 q q
lemma qKrawtchoukP_def (q : ℝ) (N : ℕ) (p : ℝ) : qKrawtchoukP q N p =
    fun n x ↦ QCalculus.phi32 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (-p * q ^ n) ((q ^ N)⁻¹) 0 q q := by rfl
@[simp, grind =] lemma qKrawtchoukP_apply (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) :
    qKrawtchoukP q N p n x =
      QCalculus.phi32 ((q ^ n)⁻¹) ((q ^ x)⁻¹) (-p * q ^ n) ((q ^ N)⁻¹) 0 q q := by rfl

/-- `q`-Krawtchouk normalization constant matching `main.tex:885–889`. -/
noncomputable def qKrawtchoukDNorm (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
    (qPochhammer (-p) q n / (qPochhammer (-p * q ^ (N + 1)) q n * p ^ n * q ^ (n * (n + 1) / 2))) *
    ((1 + p * q ^ (2 * n)) / (1 + p)) * (p ^ N * q ^ (N * (N + 1) / 2) / qPochhammer (-p * q) q N))
lemma qKrawtchoukDNorm_def (q : ℝ) (N : ℕ) (p : ℝ) : qKrawtchoukDNorm q N p = fun n ↦ Real.sqrt
    (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) * (qPochhammer (-p) q n /
      (qPochhammer (-p * q ^ (N + 1)) q n * p ^ n * q ^ (n * (n + 1) / 2))) *
      ((1 + p * q ^ (2 * n)) / (1 + p)) *
      (p ^ N * q ^ (N * (N + 1) / 2) / qPochhammer (-p * q) q N)) := by rfl
@[simp, grind =] lemma qKrawtchoukDNorm_apply (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    qKrawtchoukDNorm q N p n = Real.sqrt (qPochhammer q q N / (qPochhammer q q n *
      qPochhammer q q (N - n)) * (qPochhammer (-p) q n / (qPochhammer (-p * q ^ (N + 1)) q n *
      p ^ n * q ^ (n * (n + 1) / 2))) * ((1 + p * q ^ (2 * n)) / (1 + p)) *
      (p ^ N * q ^ (N * (N + 1) / 2) / qPochhammer (-p * q) q N)) := by rfl

lemma qKrawtchoukP_zero_left (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    qKrawtchoukP q N p 0 x = 1 := by simp [qKrawtchoukP_apply]
lemma qKrawtchoukP_zero_right (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    qKrawtchoukP q N p n 0 = 1 := by simp [qKrawtchoukP_apply]

lemma qKrawtchoukDNorm_pos {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (N n : ℕ) :
    0 < qKrawtchoukDNorm q N p n := by
  rw [qKrawtchoukDNorm_apply]
  have h1 : -p < 1 := by linarith
  have h2 : -p * q ^ (N + 1) < 1 := by linarith [mul_pos hp0 (pow_pos hq0 (N + 1))]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (div_pos (qPochhammer_pos hq1 hq0.le hq1.le N)
    (mul_pos (qPochhammer_pos hq1 hq0.le hq1.le n) (qPochhammer_pos hq1 hq0.le hq1.le (N - n))))
    (div_pos (qPochhammer_pos h1 hq0.le hq1.le n) (mul_pos (mul_pos
      (qPochhammer_pos h2 hq0.le hq1.le n) (pow_pos hp0 n)) (pow_pos hq0 (n * (n + 1) / 2)))))
    (div_pos (by positivity) (by linarith)))
    (div_pos (mul_pos (pow_pos hp0 N) (pow_pos hq0 (N * (N + 1) / 2)))
      (qPochhammer_pos (by linarith [mul_pos hp0 hq0]) hq0.le hq1.le N)))

lemma qKrawtchoukDNorm_sq {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (N n : ℕ) :
    (qKrawtchoukDNorm q N p n) ^ 2 =
      qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
        (qPochhammer (-p) q n / (qPochhammer (-p * q ^ (N + 1)) q n * p ^ n *
          q ^ (n * (n + 1) / 2))) * ((1 + p * q ^ (2 * n)) / (1 + p)) *
        (p ^ N * q ^ (N * (N + 1) / 2) / qPochhammer (-p * q) q N) := by
  have hpos := qKrawtchoukDNorm_pos hq0 hq1 hp0 N n
  rw [qKrawtchoukDNorm_apply] at hpos ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

lemma qKrawtchoukDNorm_zero_sq {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (N : ℕ) :
    (qKrawtchoukDNorm q N p 0) ^ 2 = p ^ N * q ^ (N * (N + 1) / 2) / qPochhammer (-p * q) q N := by
  rw [qKrawtchoukDNorm_sq hq0 hq1 hp0 N 0]
  simp [(qPochhammer_pos hq1 hq0.le hq1.le N).ne', (show 1 + p ≠ 0 by linarith)]

/-- Admissibility of the `q`-Krawtchouk rates on `{0, ..., N}` for `0 < q < 1` and `p > 0`. -/
theorem qKrawtchouk_isFinContBDRates {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) : IsFinContBDRates N (qKrawtchoukB q N) (qKrawtchoukD q p) := by
  refine isFinContBDRates_iff.mpr
    ⟨by simp, by simp [(pow_pos hq0 N).ne'], fun x hx ↦ ?_, fun x hx1 _ ↦ ?_⟩
  · exact sub_pos.mpr ((one_lt_div (pow_pos hq0 N)).mpr (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hx))
  · exact mul_pos hp0 (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))

/-- Exact `q`-Krawtchouk ground-state weight
`\phi_0(x)^2 = \frac{(q; q)_N}{(q; q)_x (q; q)_{N - x}} p^{-x} q^{x(x - 1)/2 - x N}`. -/
theorem qKrawtchouk_finPhi0_sq {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (qKrawtchoukB q N) (qKrawtchoukD q p) x) ^ 2 =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        (p ^ x)⁻¹ * q ^ (x * (x - 1) / 2) / q ^ (x * N) := by
  rw [(qKrawtchouk_isFinContBDRates (N := N) hq0 hq1 hp0).finPhi0_sq hx]
  induction x with
  | zero => simp [(qPochhammer_pos hq1 hq0.le hq1.le N).ne']
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hx
    have hqN : q ^ N = q ^ k * q ^ (N - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
    have hqrat0 : q ^ k / q ^ N = (q ^ (N - k))⁻¹ := by
      rw [hqN, div_mul_cancel_left₀ (pow_pos hq0 k).ne']
    rw [prod_range_succ, ih hk.le, qKrawtchoukB_apply, qKrawtchoukD_apply, qPochhammer_succ q q k,
      qPochhammer_sub_succ hk q, show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'],
      pow_succ p k, Nat.add_sub_cancel k 1, nat_mul_pred_div_two_succ k,
      pow_add q (k * (k - 1) / 2) k, show (k + 1) * N = k * N + N by ring,
      pow_add q (k * N) N, hqrat0, hqN]
    field_simp [(qPochhammer_pos hq1 hq0.le hq1.le k).ne',
      (qPochhammer_pos hq1 hq0.le hq1.le (N - (k + 1))).ne',
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne',
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega : N - k ≠ 0))).ne', (pow_pos hp0 k).ne',
      (pow_pos hq0 k).ne', (pow_pos hq0 (N - k)).ne', (pow_pos hq0 (k * N)).ne', hp0.ne']

/-- `q`-Krawtchouk ground-state total mass
`\sum_x \phi_0(x)^2 = (-p q; q)_N / (p^N q^{N(N + 1)/2})`. -/
theorem qKrawtchouk_sum_finPhi0_sq (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) :
    (∑ x : Fin (N + 1), (finPhi0 (qKrawtchoukB q N) (qKrawtchoukD q p) x) ^ 2) =
      qPochhammer (-p * q) q N / (p ^ N * q ^ (N * (N + 1) / 2)) := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hsum : (∑ x : Fin (N + 1), (finPhi0 (qKrawtchoukB q N) (qKrawtchoukD q p) x) ^ 2) =
      qPochhammer (-p⁻¹ * (q ^ N)⁻¹) q N := by
    rw [QCalculus.qPochhammer_eq_sum_qBinom _ q N, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun x _ ↦ ?_
    have hx : (x : ℕ) ≤ N := Nat.le_of_lt_succ x.isLt
    have hneg : (-1 : ℝ) ^ (x : ℕ) * (-(p⁻¹ * (q ^ N)⁻¹)) ^ (x : ℕ) =
        (p⁻¹ * (q ^ N)⁻¹) ^ (x : ℕ) := by rw [← mul_pow, neg_mul_neg, one_mul]
    rw [qKrawtchouk_finPhi0_sq hq0 hq1 hp0 hx,
      ← QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hqnorm hx,
      Nat.choose_two_right (x : ℕ), neg_mul,
      show (-1 : ℝ) ^ (x : ℕ) * q ^ ((x : ℕ) * ((x : ℕ) - 1) / 2) * QAnalogue.qBinom q N x *
          (-(p⁻¹ * (q ^ N)⁻¹)) ^ (x : ℕ) = QAnalogue.qBinom q N x *
          q ^ ((x : ℕ) * ((x : ℕ) - 1) / 2) *
          ((-1 : ℝ) ^ (x : ℕ) * (-(p⁻¹ * (q ^ N)⁻¹)) ^ (x : ℕ)) by ring,
      hneg, mul_pow, inv_pow, inv_pow, ← pow_mul, Nat.mul_comm N x, div_eq_mul_inv]; ring
  have hrev := QCalculus.qPochhammer_mul_inv_pow_eq (q := q) (t := -p⁻¹) hq0.ne'
    (neg_ne_zero.mpr (inv_ne_zero hp0.ne')) N
  have hqt : q / (-p⁻¹) = -p * q := by rw [div_neg, div_inv_eq_mul]; ring
  have hch : (N + 1).choose 2 = N * (N + 1) / 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rw [hsum, hrev, hqt, hch, show (-1 : ℝ) ^ N * (-p⁻¹) ^ N = ((-1 : ℝ) * (-p⁻¹)) ^ N by
    rw [mul_pow], neg_mul_neg, one_mul, inv_pow, div_eq_mul_inv, mul_inv]; ring

/-- `q`-Krawtchouk stationary probability
`\pi(x) = \frac{(q; q)_N}{(q; q)_x (q; q)_{N - x}}
  \frac{p^{N - x} q^{(N - x)(N - x + 1)/2}}{(-p q; q)_N}`. -/
theorem qKrawtchouk_stationaryDist (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    (x : Fin (N + 1)) :
    finStationaryDist N (qKrawtchoukB q N) (qKrawtchoukD q p) x =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        p ^ (N - (x : ℕ)) * q ^ ((N - (x : ℕ)) * (N - (x : ℕ) + 1) / 2) /
          qPochhammer (-p * q) q N := by
  have hx : (x : ℕ) ≤ N := Nat.le_of_lt_succ x.isLt
  have hp_pow : p ^ N = p ^ (x : ℕ) * p ^ (N - (x : ℕ)) := by
    rw [← pow_add, Nat.add_sub_cancel' hx]
  have hq_exp : q ^ ((x : ℕ) * ((x : ℕ) - 1) / 2) * q ^ (N * (N + 1) / 2) =
      q ^ ((N - (x : ℕ)) * (N - (x : ℕ) + 1) / 2) * q ^ ((x : ℕ) * N) := by
    rw [← pow_add, ← pow_add, nat_mul_pred_div_two_sub hx]
  have hpq_ne : qPochhammer (-p * q) q N ≠ 0 :=
    (qPochhammer_pos (by linarith [mul_pos hp0 hq0]) hq0.le hq1.le N).ne'
  rw [finStationaryDist_apply, qKrawtchouk_finPhi0_sq hq0 hq1 hp0 hx,
    qKrawtchouk_sum_finPhi0_sq N hq0 hq1 hp0]
  field_simp [(qPochhammer_pos hq1 hq0.le hq1.le x).ne',
    (qPochhammer_pos hq1 hq0.le hq1.le (N - x)).ne', (pow_pos hp0 x).ne',
    (pow_pos hq0 (x * N)).ne', (pow_pos hp0 N).ne', (pow_pos hq0 (N * (N + 1) / 2)).ne', hpq_ne]
  congr 1; rw [hp_pow]
  rw [show qPochhammer q q N * q ^ ((x : ℕ) * ((x : ℕ) - 1) / 2) *
      (p ^ (x : ℕ) * p ^ (N - (x : ℕ))) * q ^ (N * (N + 1) / 2) =
    qPochhammer q q N * p ^ (x : ℕ) * p ^ (N - (x : ℕ)) *
      (q ^ ((x : ℕ) * ((x : ℕ) - 1) / 2) * q ^ (N * (N + 1) / 2)) by ring, hq_exp]; ring

/-- Difference equation for the `q`-Krawtchouk eigenpolynomials (`n ≤ N`). -/
theorem qKrawtchouk_diff_eq {N : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : ℝ) {n : ℕ}
    (hn : n ≤ N) (x : ℕ) :
    qKrawtchoukB q N x * (qKrawtchoukP q N p n x - qKrawtchoukP q N p n (x + 1)) +
      qKrawtchoukD q p x * (qKrawtchoukP q N p n x - qKrawtchoukP q N p n (x - 1)) =
      qKrawtchoukE q p n * qKrawtchoukP q N p n x := by
  simpa only [qKrawtchoukB_apply, qKrawtchoukD_apply, qKrawtchoukP_apply, qKrawtchoukE_apply] using
    QCalculus.phi32_qKrawtchouk_diff_eq (p := p) hq0.ne' hn
      (qPochhammer_pos hq1 hq0.le hq1.le N).ne' x

/-- Three-term recurrence in `n` for the `q`-Krawtchouk eigenpolynomials (`x ≤ N`). -/
theorem qKrawtchouk_rec_eq {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    {x : ℕ} (hx : x ≤ N) (n : ℕ) :
    let A := (1 - q ^ n / q ^ N) * (1 + p * q ^ n) /
      ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)))
    let C := -p * q⁻¹ * (q ^ N)⁻¹ * q ^ (2 * n) * (1 + p * q ^ (n + N)) * (1 - q ^ n) /
      ((1 + p * q⁻¹ * q ^ (2 * n)) * (1 + p * q ^ (2 * n)))
    qKrawtchoukEta q x * qKrawtchoukP q N p n x =
      A * (qKrawtchoukP q N p (n + 1) x - qKrawtchoukP q N p n x) +
        C * (qKrawtchoukP q N p (n - 1) x - qKrawtchoukP q N p n x) :=
  (QCalculus.phi32_qKrawtchouk_rec_eq (p := p) hq0.ne' (n := n) hx
    (qPochhammer_pos hq1 hq0.le hq1.le N).ne' (by positivity) (by positivity)
    (fun _ ↦ by positivity)).symm

/-- Complete finite BD eigensystem for the `q`-Krawtchouk family (`0 < q < 1`, `p > 0`). -/
theorem qKrawtchouk_isFinBDEigensystem (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) :
    IsFinBDEigensystem N (qKrawtchoukB q N) (qKrawtchoukD q p)
      (qKrawtchoukP q N p) (qKrawtchoukE q p) (qKrawtchoukDNorm q N p) := by
  have hBD := qKrawtchouk_isFinContBDRates (N := N) hq0 hq1 hp0
  let A : ℕ → ℝ := fun n ↦ (1 - q ^ n / q ^ N) * (1 + p * q ^ n) /
    ((1 + p * q ^ (2 * n)) * (1 + p * q ^ (2 * n + 1)))
  let C : ℕ → ℝ := fun n ↦ -p * q⁻¹ * (q ^ N)⁻¹ * q ^ (2 * n) * (1 + p * q ^ (n + N)) *
    (1 - q ^ n) / ((1 + p * q⁻¹ * q ^ (2 * n)) * (1 + p * q ^ (2 * n)))
  have hA_ne : ∀ k < N, A k ≠ 0 := fun k hk ↦ by
    have hlt := (one_lt_div (pow_pos hq0 N)).mpr (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hk)
    exact div_ne_zero (mul_ne_zero (by linarith) (by positivity)) (by positivity)
  have hE_strict : StrictMono (qKrawtchoukE q p) := fun m n hmn ↦ by
    have hlt : q ^ n < q ^ m := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hmn
    have hinv : (q ^ m)⁻¹ < (q ^ n)⁻¹ := (inv_lt_inv₀ (pow_pos hq0 m) (pow_pos hq0 n)).mpr hlt
    have hexp : ∀ k : ℕ, qKrawtchoukE q p k = (q ^ k)⁻¹ - 1 + p - p * q ^ k := fun k ↦ by
      rw [qKrawtchoukE_apply]; field_simp [(pow_pos hq0 k).ne']; ring
    rw [hexp m, hexp n]; linarith [mul_lt_mul_of_pos_left hlt hp0]
  have hratio : ∀ k < N, (qKrawtchoukDNorm q N p (k + 1)) ^ 2 * (C (k + 1) / A k) =
      (qKrawtchoukDNorm q N p k) ^ 2 := fun k hk ↦ by
    let K := qPochhammer q q N / (qPochhammer q q k * qPochhammer q q (N - (k + 1))) *
      (qPochhammer (-p) q k / qPochhammer (-p * q ^ (N + 1)) q k) *
      (p ^ N * q ^ (N * (N + 1) / 2) / qPochhammer (-p * q) q N) / (1 + p)
    have h_npN : qPochhammer (-p * q ^ (N + 1)) q (k + 1) =
        qPochhammer (-p * q ^ (N + 1)) q k * (1 + p * q ^ (N + k + 1)) := by
      rw [qPochhammer_succ, show N + k + 1 = N + 1 + k by omega, pow_add q (N + 1) k]; ring
    have h_tri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [Nat.mul_comm (k + 1) (k + 2), nat_mul_pred_div_two_succ (k + 1),
        Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]
    have hL : (qKrawtchoukDNorm q N p (k + 1)) ^ 2 * (C (k + 1) / A k) =
        K * ((1 + p * q ^ k) / ((1 - q ^ (k + 1)) * (1 + p * q ^ (N + k + 1)) * p ^ (k + 1) *
          q ^ (k * (k + 1) / 2 + (k + 1))) * (1 + p * q ^ (2 * k + 2)) * (C (k + 1) / A k)) := by
      rw [qKrawtchoukDNorm_sq hq0 hq1 hp0 N (k + 1), show k + 1 + 1 = k + 2 by ring,
        show 2 * (k + 1) = 2 * k + 2 by ring, qPochhammer_succ q q k, qPochhammer_succ (-p) q k,
        h_npN, h_tri, show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ']]
      simp only [K, div_eq_mul_inv, mul_inv]; ring
    have hR : (qKrawtchoukDNorm q N p k) ^ 2 = K *
        (((1 - q ^ (N - k)) * p ^ k * q ^ (k * (k + 1) / 2))⁻¹ * (1 + p * q ^ (2 * k))) := by
      rw [qKrawtchoukDNorm_sq hq0 hq1 hp0 N k, qPochhammer_sub_succ hk q]
      simp only [K, div_eq_mul_inv, mul_inv]; ring
    rw [hL, hR]; congr 1; dsimp only [A, C]
    have hqN : q ^ N = q ^ k * q ^ (N - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
    have hq_den : p * q⁻¹ * q ^ (2 * k + 2) = p * q ^ (2 * k + 1) := by
      field_simp [hq0.ne']; ring
    have hqrat_den : 1 - q ^ k / q ^ N = -(1 - q ^ (N - k)) / q ^ (N - k) := by
      rw [hqN, div_mul_cancel_left₀ (pow_pos hq0 k).ne']
      field_simp [(pow_pos hq0 (N - k)).ne']; ring
    have hq_num : -p * q⁻¹ * (q ^ N)⁻¹ * q ^ (2 * k + 2) =
        -p * (q ^ (N - k))⁻¹ * q ^ (k + 1) := by
      rw [hqN, show q ^ (2 * k + 2) = q * q ^ k * q ^ (k + 1) by
        rw [← pow_succ', ← pow_add, show k + 1 + (k + 1) = 2 * k + 2 by ring]]
      field_simp [hq0.ne', (pow_pos hq0 k).ne', (pow_pos hq0 (N - k)).ne']
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, show k + 1 + N = N + k + 1 by omega,
      pow_add q (k * (k + 1) / 2) (k + 1), pow_succ p k, hq_den, hqrat_den, hq_num]
    field_simp [(sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne',
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega : N - k ≠ 0))).ne',
      (by positivity : 1 + p * q ^ k ≠ 0), (by positivity : 1 + p * q ^ (N + k + 1) ≠ 0),
      (by positivity : 1 + p * q ^ (2 * k) ≠ 0), (by positivity : 1 + p * q ^ (2 * k + 1) ≠ 0),
      (by positivity : 1 + p * q ^ (2 * k + 2) ≠ 0), (pow_pos hp0 k).ne',
      (pow_pos hq0 (k * (k + 1) / 2)).ne', (pow_pos hq0 (k + 1)).ne',
      (pow_pos hq0 (N - k)).ne', hp0.ne']
  refine finBD_exactSolvable_of_threeTerm (η := qKrawtchoukEta q) (A := A) (C := C) hBD
    (fun n _ ↦ qKrawtchoukP_zero_right q N p n) (fun n hn x _ ↦ qKrawtchouk_diff_eq hq0 hq1 p hn x)
    (fun n _ x hx ↦ qKrawtchouk_rec_eq hq0 hq1 hp0 hx n) (by simp [A, (pow_pos hq0 N).ne']) hA_ne
    (by simp) (fun _ _ _ _ h ↦ hE_strict.injective h)
    (fun n _ ↦ qKrawtchoukDNorm_pos hq0 hq1 hp0 N n) ?_ ?_
  · rw [qKrawtchoukDNorm_zero_sq hq0 hq1 hp0 N, qKrawtchouk_sum_finPhi0_sq N hq0 hq1 hp0]
    have h3 : qPochhammer (-(p * q)) q N ≠ 0 := by
      rw [← neg_mul]; exact (qPochhammer_pos (by linarith [mul_pos hp0 hq0]) hq0.le hq1.le N).ne'
    field_simp [(pow_pos hp0 N).ne', (pow_pos hq0 (N * (N + 1) / 2)).ne', h3]
  · intro n hn; induction n with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, ← mul_assoc, mul_right_comm, hratio k (by omega),
        ih (Nat.le_of_succ_le hn)]

/-- Continuous-time `q`-Krawtchouk IVP, transition kernel, and stationary relaxation. -/
theorem qKrawtchouk_contBD_ivp_and_transition (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (p₀ : Fin (N + 1) → ℝ) :
    let B := qKrawtchoukB q N; let D := qKrawtchoukD q p; let P := qKrawtchoukP q N p
    let E := qKrawtchoukE q p; let d := qKrawtchoukDNorm q N p
    finContBDSol N B D P E d p₀ 0 = p₀ ∧
      (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E d p₀ s x)
        (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧
      (IsFinProbDist p₀ → ∀ x, Tendsto (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop
        (𝓝 (qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
          p ^ (N - (x : ℕ)) * q ^ ((N - (x : ℕ)) * (N - (x : ℕ) + 1) / 2) /
          qPochhammer (-p * q) q N))) ∧
      (∀ x y, finContBDTransition N B D P E d 0 x y = if x = y then 1 else 0) ∧
      (∀ t x y, HasDerivAt (fun s ↦ finContBDTransition N B D P E d s x y)
        (((finContBDMatrix N B D).mulVec (fun z ↦ finContBDTransition N B D P E d t z y)) x) t) ∧
      ∀ x y, Tendsto (fun t ↦ finContBDTransition N B D P E d t x y) atTop
        (𝓝 (qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
          p ^ (N - (x : ℕ)) * q ^ ((N - (x : ℕ)) * (N - (x : ℕ) + 1) / 2) /
          qPochhammer (-p * q) q N)) := by
  simpa only [qKrawtchouk_stationaryDist N hq0 hq1 hp0] using
    finContBD_ivp_and_transition (qKrawtchouk_isFinBDEigensystem N hq0 hq1 hp0) p₀

/-- Discrete-time `q`-Krawtchouk `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem qKrawtchouk_discreteBD_ivp_and_transition (N : ℕ) {q p t_S : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hp0 : 0 < p) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (qKrawtchoukB q N x + qKrawtchoukD q p x) < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := qKrawtchoukB q N; let D := qKrawtchoukD q p; let P := qKrawtchoukP q N p
    let E := qKrawtchoukE q p; let d := qKrawtchoukDNorm q N p
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    (∀ n : Fin (N + 1),
      L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ * finPhiHat B D P d n x) ∧
      (∀ ℓ x y, (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ *
        ∑ n : Fin (N + 1), (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧
      (IsFinProbDist p₀ → (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x) atTop
          (𝓝 (qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
            p ^ (N - (x : ℕ)) * q ^ ((N - (x : ℕ)) * (N - (x : ℕ) + 1) / 2) /
            qPochhammer (-p * q) q N))) ∧
      ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop
        (𝓝 (qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
          p ^ (N - (x : ℕ)) * q ^ ((N - (x : ℕ)) * (N - (x : ℕ) + 1) / 2) /
          qPochhammer (-p * q) q N)) := by
  simpa only [qKrawtchouk_stationaryDist N hq0 hq1 hp0] using
    finDiscreteBD_ivp_and_transition (qKrawtchouk_isFinBDEigensystem N hq0 hq1 hp0) ht hbdd p₀

/-- Spectral representations of `finSymHamiltonian`, `finContBDMatrix`, and
`finDiscreteBDMatrix` for the `q`-Krawtchouk process. -/
theorem qKrawtchouk_spectral_representations (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := qKrawtchoukB q N; let D := qKrawtchoukD q p; let P := qKrawtchoukP q N p
    let E := qKrawtchoukE q p; let d := qKrawtchoukDNorm q N p
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    finSymHamiltonian N B D x y =
      ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x * finPhiHat B D P d n y ∧
    finContBDMatrix N B D x y = -finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      E n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    finContBDMatrix N B D x y = -finStationaryDist N B D x * ∑ n : Fin (N + 1),
      E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y ∧
    L x y = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      κ n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    L x y = finStationaryDist N B D x * ∑ n : Fin (N + 1),
      κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y :=
  finBD_spectral_representations (qKrawtchouk_isFinBDEigensystem N hq0 hq1 hp0) t_S x y

/-- Concrete non-vacuity witness for §4.6 (`N = 2`, `q = 1 / 2`, `p = 1`, `t_S = 1 / 8`). -/
theorem qKrawtchouk_witness :
    IsFinBDEigensystem 2 (qKrawtchoukB (1 / 2) 2) (qKrawtchoukD (1 / 2) 1)
        (qKrawtchoukP (1 / 2) 2 1) (qKrawtchoukE (1 / 2) 1) (qKrawtchoukDNorm (1 / 2) 2 1) ∧
      finStationaryDist 2 (qKrawtchoukB (1 / 2) 2) (qKrawtchoukD (1 / 2) 1) =
        ![1 / 15, 2 / 5, 8 / 15] ∧
      qKrawtchoukP (1 / 2) 2 1 1 1 = 1 / 2 ∧
      ∑ n : Fin 3, (qKrawtchoukDNorm (1 / 2) 2 1 n) ^ 2 = 1 ∧
      ∀ p₀ : Fin 3 → ℝ, IsFinProbDist p₀ → ∀ x : Fin 3,
        Tendsto (fun ℓ ↦ ((finDiscreteBDMatrix 2
          (fun z ↦ (1 / 8 : ℝ) * qKrawtchoukB (1 / 2) 2 z)
          (fun z ↦ (1 / 8 : ℝ) * qKrawtchoukD (1 / 2) 1 z) ^ ℓ).mulVec p₀) x)
          atTop (𝓝 (![1 / 15, 2 / 5, 8 / 15] x)) := by
  have hSys := qKrawtchouk_isFinBDEigensystem 2 (q := 1 / 2) (p := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hstat : finStationaryDist 2 (qKrawtchoukB (1 / 2) 2) (qKrawtchoukD (1 / 2) 1) =
      ![1 / 15, 2 / 5, 8 / 15] := by
    ext x; rw [qKrawtchouk_stationaryDist 2 (by norm_num) (by norm_num) (by norm_num)]
    fin_cases x <;> norm_num [qPochhammer_two, qPochhammer_one]
  have hP11 : qKrawtchoukP (1 / 2) 2 1 1 1 = 1 / 2 := by
    rw [qKrawtchoukP_apply, QCalculus.phi32_inv_pow_eq_sum_range (by norm_num) 1]
    simp [sum_range_succ, qPochhammer_one]; norm_num
  have hbdd : ∀ x ≤ 2, (1 / 8 : ℝ) * (qKrawtchoukB (1 / 2) 2 x + qKrawtchoukD (1 / 2) 1 x) < 1 :=
    fun x hx ↦ by interval_cases x <;> norm_num [qKrawtchoukB_apply, qKrawtchoukD_apply]
  refine ⟨hSys, hstat, hP11, hSys.sum_d_sq, fun p₀ hp₀ x ↦ ?_⟩
  rw [← hstat]
  exact ((finDiscreteBD_ivp_and_transition hSys (by norm_num) hbdd p₀).2.2.2.2.2.1 hp₀).2 x

end Papers.arxiv_2106_03284
