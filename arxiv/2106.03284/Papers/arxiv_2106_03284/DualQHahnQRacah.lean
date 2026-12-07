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

public import Papers.arxiv_2106_03284.QuantumQKrawtchoukHahn
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.SixPhiFive

/-!
# Finite Birth-and-Death Processes: Dual `q`-Hahn and `q`-Racah

Formalization under standard Lean axioms of §§4.9 (`main.tex:948–976`) and 4.10
(`main.tex:979–1018`) of Ryu Sasaki, *Exactly solvable discrete time birth and death processes*,
`arXiv:2106.03284v1`: §4.9 (`0 < q < 1`, `0 < a, b < 1`, `a * b ≠ q` required for `B(0) > 0`
and `\phi_0(0)^2 = 1`) and §4.10 (`0 < q < 1`, `0 < d < 1`, `0 < a < q^N d`, `q d < b < 1`,
`a ≤ b`; pole-free `qRacahDNorm` removes the `\tilde d = 1` pole in `main.tex:1004` and agrees
with `main.tex:1002–1007` when `\tilde d ≠ 1` via `qRacahDNorm_sq_eq`).
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset TauCeti
open scoped BigOperators Matrix Topology

private lemma mul_lt_one_of_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy1 : y ≤ 1) :
    x * y < 1 := (mul_le_of_le_one_right hx0 hy1).trans_lt hx1

private lemma one_sub_mul_pow_ne_zero {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (j : ℕ) : 1 - x * q ^ j ≠ 0 :=
  (sub_pos.mpr (mul_lt_one_of_le hx0 hx1 (pow_le_one₀ hq0 hq1))).ne'

private lemma one_sub_inv_pow_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ}
    (hN : N ≠ 0) : 1 - (q ^ N)⁻¹ ≠ 0 := by
  have := (one_lt_inv₀ (pow_pos hq0 N)).mpr (pow_lt_one₀ hq0.le hq1 hN); linarith

private lemma qPochhammer_two (a q : ℝ) : qPochhammer a q 2 = (1 - a) * (1 - a * q) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, qPochhammer_succ, qPochhammer_one, pow_one]

private lemma zpow_two_mul_sub_one {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    q ^ (2 * (k : ℤ) - 1) = q ^ (2 * k) / q := by
  rw [zpow_sub₀ hq, zpow_one, show (2 : ℤ) * k = ((2 * k : ℕ) : ℤ) by omega, zpow_natCast]

private lemma neg_one_pow_mul_qPochhammer_pos {u q : ℝ} {m : ℕ}
    (hu : ∀ j < m, 1 < u * q ^ j) : 0 < (-1 : ℝ) ^ m * qPochhammer u q m := by
  induction m with | zero => simp | succ k ih =>
    rw [pow_succ (-1 : ℝ) k, qPochhammer_succ]
    have h1 := ih fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)
    have h2 : 0 < -(1 - u * q ^ k) := by linarith [hu k (Nat.lt_succ_self k)]
    calc (0 : ℝ) < ((-1 : ℝ) ^ k * qPochhammer u q k) * -(1 - u * q ^ k) := mul_pos h1 h2
      _ = (-1 : ℝ) ^ k * (-1) * (qPochhammer u q k * (1 - u * q ^ k)) := by ring

/-! ### 1. Dual `q`-Hahn (`§4.9`, `main.tex:948–976`) -/
section DualQHahn

/-- Dual `q`-Hahn birth rate `B(x)` (`main.tex:951–953`). -/
noncomputable def dualQHahnB (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  (q ^ x / q ^ N - 1) * (1 - a * q ^ x) * (1 - a * b * q ^ x / q) /
    ((1 - a * b * q ^ (2 * x) / q) * (1 - a * b * q ^ (2 * x)))
lemma dualQHahnB_def (q : ℝ) (N : ℕ) (a b : ℝ) : dualQHahnB q N a b = fun x ↦
    (q ^ x / q ^ N - 1) * (1 - a * q ^ x) * (1 - a * b * q ^ x / q) /
      ((1 - a * b * q ^ (2 * x) / q) * (1 - a * b * q ^ (2 * x))) := by rfl
@[simp, grind =] lemma dualQHahnB_apply (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) :
    dualQHahnB q N a b x = (q ^ x / q ^ N - 1) * (1 - a * q ^ x) * (1 - a * b * q ^ x / q) /
      ((1 - a * b * q ^ (2 * x) / q) * (1 - a * b * q ^ (2 * x))) := by rfl

/-- Dual `q`-Hahn death rate `D(x)` (`main.tex:955–957`, `D(0) = 0`). -/
noncomputable def dualQHahnD (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  a * q ^ x / q ^ (N + 1) *
    ((1 - q ^ x) * (1 - a * b * q ^ (x + N) / q) * (1 - b * q ^ x / q)) /
    ((1 - a * b * q ^ (2 * x) / q ^ 2) * (1 - a * b * q ^ (2 * x) / q))
lemma dualQHahnD_def (q : ℝ) (N : ℕ) (a b : ℝ) : dualQHahnD q N a b = fun x ↦
    a * q ^ x / q ^ (N + 1) *
      ((1 - q ^ x) * (1 - a * b * q ^ (x + N) / q) * (1 - b * q ^ x / q)) /
      ((1 - a * b * q ^ (2 * x) / q ^ 2) * (1 - a * b * q ^ (2 * x) / q)) := by rfl
@[simp, grind =] lemma dualQHahnD_apply (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) :
    dualQHahnD q N a b x = a * q ^ x / q ^ (N + 1) *
      ((1 - q ^ x) * (1 - a * b * q ^ (x + N) / q) * (1 - b * q ^ x / q)) /
      ((1 - a * b * q ^ (2 * x) / q ^ 2) * (1 - a * b * q ^ (2 * x) / q)) := by rfl

/-- Dual `q`-Hahn eigenvalue `\mathcal E(n) = q^{-n} - 1`. -/
noncomputable def dualQHahnE (q : ℝ) (n : ℕ) : ℝ := (q ^ n)⁻¹ - 1
lemma dualQHahnE_def (q : ℝ) : dualQHahnE q = fun n ↦ (q ^ n)⁻¹ - 1 := by rfl
@[simp, grind =] lemma dualQHahnE_apply (q : ℝ) (n : ℕ) : dualQHahnE q n = (q ^ n)⁻¹ - 1 := by rfl

/-- Dual `q`-Hahn sinusoidal coordinate `\eta(x) = (q^{-x} - 1)(1 - a b q^{x - 1})`. -/
noncomputable def dualQHahnEta (q a b : ℝ) (x : ℕ) : ℝ := ((q ^ x)⁻¹ - 1) * (1 - a * b * q ^ x / q)
lemma dualQHahnEta_def (q a b : ℝ) :
    dualQHahnEta q a b = fun x ↦ ((q ^ x)⁻¹ - 1) * (1 - a * b * q ^ x / q) := by rfl
@[simp, grind =] lemma dualQHahnEta_apply (q a b : ℝ) (x : ℕ) :
    dualQHahnEta q a b x = ((q ^ x)⁻¹ - 1) * (1 - a * b * q ^ x / q) := by rfl

/-- Dual `q`-Hahn eigenpolynomial `{}_3\phi_2(q^{-n}, a b q^{x - 1}, q^{-x}; a, q^{-N}; q, q)`. -/
noncomputable def dualQHahnP (q : ℝ) (N : ℕ) (a b : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ x / q) ((q ^ x)⁻¹) a ((q ^ N)⁻¹) q q
lemma dualQHahnP_def (q : ℝ) (N : ℕ) (a b : ℝ) : dualQHahnP q N a b = fun n x ↦
    QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ x / q) ((q ^ x)⁻¹) a ((q ^ N)⁻¹) q q := by rfl
@[simp, grind =] lemma dualQHahnP_apply (q : ℝ) (N : ℕ) (a b : ℝ) (n x : ℕ) :
    dualQHahnP q N a b n x =
      QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ x / q) ((q ^ x)⁻¹) a ((q ^ N)⁻¹) q q := by rfl

/-- Dual `q`-Hahn normalization constant `d_n` (`main.tex:967–970`). -/
noncomputable def dualQHahnDNorm (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
    (qPochhammer a q n * qPochhammer b q (N - n) / (qPochhammer b q N * a ^ n)) *
    (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N))
lemma dualQHahnDNorm_def (q : ℝ) (N : ℕ) (a b : ℝ) : dualQHahnDNorm q N a b = fun n ↦
    Real.sqrt (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
      (qPochhammer a q n * qPochhammer b q (N - n) / (qPochhammer b q N * a ^ n)) *
      (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N)) := by rfl
@[simp, grind =] lemma dualQHahnDNorm_apply (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) :
    dualQHahnDNorm q N a b n = Real.sqrt (qPochhammer q q N / (qPochhammer q q n *
      qPochhammer q q (N - n)) * (qPochhammer a q n * qPochhammer b q (N - n) /
      (qPochhammer b q N * a ^ n)) * (qPochhammer b q N * a ^ N /
      qPochhammer (a * b) q N)) := by rfl

lemma dualQHahnP_zero_left (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) :
    dualQHahnP q N a b 0 x = 1 := by simp
lemma dualQHahnP_zero_right (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) :
    dualQHahnP q N a b n 0 = 1 := by simp

lemma dualQHahnDNorm_pos {N n : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (_hb0 : 0 < b) (hb1 : b < 1) : 0 < dualQHahnDNorm q N a b n := by
  have hab1 : a * b < 1 := mul_lt_one_of_le ha0.le ha1 hb1.le
  have := qPochhammer_pos hq1 hq0.le hq1.le N; have := qPochhammer_pos hq1 hq0.le hq1.le n
  have := qPochhammer_pos hq1 hq0.le hq1.le (N - n); have := qPochhammer_pos ha1 hq0.le hq1.le n
  have := qPochhammer_pos hb1 hq0.le hq1.le (N - n); have := qPochhammer_pos hb1 hq0.le hq1.le N
  have := qPochhammer_pos hab1 hq0.le hq1.le N
  rw [dualQHahnDNorm_apply]; exact Real.sqrt_pos.mpr (by positivity)

lemma dualQHahnDNorm_sq {N n : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    (dualQHahnDNorm q N a b n) ^ 2 =
      qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
        (qPochhammer a q n * qPochhammer b q (N - n) / (qPochhammer b q N * a ^ n)) *
        (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N) := by
  have hpos := dualQHahnDNorm_pos (N := N) (n := n) hq0 hq1 ha0 ha1 hb0 hb1
  rw [dualQHahnDNorm_apply] at hpos ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

lemma dualQHahnDNorm_zero_sq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    (dualQHahnDNorm q N a b 0) ^ 2 = qPochhammer b q N * a ^ N / qPochhammer (a * b) q N := by
  rw [dualQHahnDNorm_sq hq0 hq1 ha0 ha1 hb0 hb1]
  simp [(qPochhammer_pos hq1 hq0.le hq1.le N).ne', (qPochhammer_pos hb1 hq0.le hq1.le N).ne']

/-- Admissibility of dual `q`-Hahn rates on `{0, ..., N}` (`a * b ≠ q`). -/
theorem dualQHahn_isFinContBDRates {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) :
    IsFinContBDRates N (dualQHahnB q N a b) (dualQHahnD q N a b) := by
  have hab0 : 0 ≤ a * b := mul_nonneg ha0.le hb0.le
  have hab1 : a * b < 1 := mul_lt_one_of_le ha0.le ha1 hb1.le
  have h1abq : 1 - a * b / q ≠ 0 := sub_ne_zero.mpr fun h ↦
    hab (by field_simp [hq0.ne'] at h; linarith)
  refine isFinContBDRates_iff.mpr
    ⟨by simp, by simp [(pow_pos hq0 N).ne'], fun x hx ↦ ?_, fun x hx1 _ ↦ ?_⟩
  · have hqN := sub_pos.mpr
      ((one_lt_div (pow_pos hq0 N)).mpr (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hx))
    have h1a := sub_pos.mpr (mul_lt_one_of_le ha0.le ha1 (pow_le_one₀ hq0.le hq1.le (n := x)))
    have h1ab2 := sub_pos.mpr (mul_lt_one_of_le hab0 hab1 (pow_le_one₀ hq0.le hq1.le (n := 2 * x)))
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [dualQHahnB_apply, pow_zero, mul_one, mul_zero]
      rw [show (1 / q ^ N - 1) * (1 - a) * (1 - a * b / q) / ((1 - a * b / q) * (1 - a * b)) =
          (1 / q ^ N - 1) * (1 - a) / (1 - a * b) by field_simp [h1abq]]
      exact div_pos (mul_pos (by simpa using hqN) (by simpa using h1a)) (by simpa using h1ab2)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      have h1 : 0 < 1 - a * b * q ^ (k + 1) / q := by
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hq0.ne']
        exact sub_pos.mpr (mul_lt_one_of_le hab0 hab1 (pow_le_one₀ hq0.le hq1.le))
      have h2 : 0 < 1 - a * b * q ^ (2 * (k + 1)) / q := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ← mul_assoc,
          mul_div_cancel_right₀ _ hq0.ne']
        exact sub_pos.mpr (mul_lt_one_of_le hab0 hab1 (pow_le_one₀ hq0.le hq1.le))
      exact div_pos (mul_pos (mul_pos hqN h1a) h1) (mul_pos h2 h1ab2)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hx1
    have hpow2 : a * b * q ^ (2 * (k + 1)) / q ^ 2 = a * b * q ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ← mul_assoc,
        mul_div_cancel_right₀ _ (sq_pos_of_pos hq0).ne']
    have hpow1 : a * b * q ^ (2 * (k + 1)) / q = a * b * q ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ← mul_assoc,
        mul_div_cancel_right₀ _ hq0.ne']
    have hpowN : a * b * q ^ (k + 1 + N) / q = a * b * q ^ (k + N) := by
      rw [show k + 1 + N = (k + N) + 1 by omega, pow_succ, ← mul_assoc,
        mul_div_cancel_right₀ _ hq0.ne']
    have hpowb : b * q ^ (k + 1) / q = b * q ^ k := by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hq0.ne']
    rw [dualQHahnD_apply, hk, hpow2, hpow1, hpowN, hpowb]
    have h1q := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega : k + 1 ≠ 0))
    have h1abN := sub_pos.mpr (mul_lt_one_of_le hab0 hab1 (pow_le_one₀ hq0.le hq1.le (n := k + N)))
    have h1b := sub_pos.mpr (mul_lt_one_of_le hb0.le hb1 (pow_le_one₀ hq0.le hq1.le (n := k)))
    have h1d2 := sub_pos.mpr (mul_lt_one_of_le hab0 hab1 (pow_le_one₀ hq0.le hq1.le (n := 2 * k)))
    have h1d1 := sub_pos.mpr (mul_lt_one_of_le hab0 hab1
      (pow_le_one₀ hq0.le hq1.le (n := 2 * k + 1)))
    exact div_pos (mul_pos (div_pos (mul_pos ha0 (pow_pos hq0 (k + 1))) (pow_pos hq0 (N + 1)))
      (mul_pos (mul_pos h1q h1abN) h1b)) (mul_pos h1d2 h1d1)

/-- Exact dual `q`-Hahn ground-state weight `\phi_0(x)^2` (`main.tex:962–965`). -/
theorem dualQHahn_finPhi0_sq {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (dualQHahnB q N a b) (dualQHahnD q N a b) x) ^ 2 =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        (qPochhammer a q x * qPochhammer (a * b * q⁻¹) q x /
          (qPochhammer (a * b * q ^ N) q x * qPochhammer b q x * a ^ x)) *
        ((1 - a * b * q ^ (2 * (x : ℤ) - 1)) / (1 - a * b * q⁻¹)) := by
  have hab0 : 0 ≤ a * b := mul_nonneg ha0.le hb0.le
  have hab1 : a * b < 1 := mul_lt_one_of_le ha0.le ha1 hb1.le
  have h1abq : 1 - a * b * q⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦
    hab (by field_simp [hq0.ne'] at h; linarith)
  rw [(dualQHahn_isFinContBDRates hq0 hq1 ha0 ha1 hb0 hb1 hab).finPhi0_sq hx]
  induction x with
  | zero => simp [(qPochhammer_pos hq1 hq0.le hq1.le N).ne', div_self h1abq]
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hx
    have hqN : q ^ N = q ^ k * q ^ (N - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
    have h1abk : 1 - a * b * (q ^ (2 * k) / q) ≠ 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa [div_eq_mul_inv] using h1abq
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hq0.ne']
        exact one_sub_mul_pow_ne_zero hab0 hab1 hq0.le hq1.le (2 * m + 1)
    have h_ab2k : 1 - a * b * (q ^ (2 * k) / q) = (q - a * b * q ^ (2 * k)) / q := by
      field_simp [hq0.ne']
    have h_ab2k' : 1 - a * b * q ^ (2 * k) / q = (q - a * b * q ^ (2 * k)) / q := by
      field_simp [hq0.ne']
    have hq2k_ne : q - a * b * q ^ (2 * k) ≠ 0 := fun h ↦ by
      rw [h_ab2k, h, zero_div] at h1abk; exact h1abk rfl
    have hq_sub : q ^ k / q ^ N - 1 = (1 - q ^ (N - k)) / q ^ (N - k) := by
      rw [hqN]; field_simp [(pow_pos hq0 k).ne', (pow_pos hq0 (N - k)).ne']
    have h_aDN : a * q ^ (k + 1) / q ^ (N + 1) = a / q ^ (N - k) := by
      rw [pow_succ q k, pow_succ q N, hqN]
      field_simp [(pow_pos hq0 k).ne', (pow_pos hq0 (N - k)).ne', hq0.ne']
    have hpk : qPochhammer (a * b * q⁻¹) q k ≠ 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [qPochhammer_succ_left, show a * b * q⁻¹ * q = a * b by field_simp [hq0.ne']]
        exact mul_ne_zero h1abq (qPochhammer_pos hab1 hq0.le hq1.le m).ne'
    have hN_sub : qPochhammer q q (N - k) = qPochhammer q q (N - (k + 1)) * (1 - q ^ (N - k)) := by
      conv_lhs => rw [show N - k = (N - (k + 1)) + 1 by omega, qPochhammer_succ]
      rw [← pow_succ', show N - (k + 1) + 1 = N - k by omega]
    have h1ab2 : a * b * q ^ (2 * (k + 1)) / q ^ 2 = a * b * q ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ← mul_assoc,
        mul_div_cancel_right₀ _ (sq_pos_of_pos hq0).ne']
    have h1ab21 : a * b * q ^ (2 * (k + 1)) / q = a * b * q ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ← mul_assoc,
        mul_div_cancel_right₀ _ hq0.ne']
    have h1ab21' : a * b * (q ^ (2 * (k + 1)) / q) = a * b * q ^ (2 * k + 1) := by
      rw [← mul_div_assoc, h1ab21]
    have h1abN : a * b * q ^ (k + 1 + N) / q = a * b * q ^ (N + k) := by
      rw [show k + 1 + N = (N + k) + 1 by omega, pow_succ, ← mul_assoc,
        mul_div_cancel_right₀ _ hq0.ne']
    have hbq : b * q ^ (k + 1) / q = b * q ^ k := by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hq0.ne']
    rw [prod_range_succ, ih hk.le, dualQHahnB_apply, dualQHahnD_apply, qPochhammer_succ q q k,
      hN_sub, qPochhammer_succ a q k, qPochhammer_succ (a * b * q⁻¹) q k,
      qPochhammer_succ (a * b * q ^ N) q k, qPochhammer_succ b q k, pow_succ a k,
      zpow_two_mul_sub_one hq0.ne' k, zpow_two_mul_sub_one hq0.ne' (k + 1), h_ab2k, h_ab2k',
      h1ab2, h1ab21, h1ab21', h1abN, hbq, hq_sub, h_aDN,
      show a * b * q ^ k / q = a * b * (q ^ k / q) by rw [mul_div_assoc],
      show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [pow_succ'],
      show a * b * q⁻¹ * q ^ k = a * b * (q ^ k / q) by rw [div_eq_mul_inv]; ring,
      show a * b * q ^ N * q ^ k = a * b * q ^ (N + k) by rw [pow_add]; ring]
    field_simp [(qPochhammer_pos hq1 hq0.le hq1.le N).ne',
      (qPochhammer_pos hq1 hq0.le hq1.le k).ne',
      (qPochhammer_pos hq1 hq0.le hq1.le (N - (k + 1))).ne',
      (qPochhammer_pos ha1 hq0.le hq1.le k).ne', (qPochhammer_pos hb1 hq0.le hq1.le k).ne',
      (qPochhammer_pos (mul_lt_one_of_le hab0 hab1 (pow_le_one₀ hq0.le hq1.le (n := N)))
        hq0.le hq1.le k).ne',
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne',
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega : N - k ≠ 0))).ne',
      one_sub_mul_pow_ne_zero hab0 hab1 hq0.le hq1.le (2 * k),
      one_sub_mul_pow_ne_zero hab0 hab1 hq0.le hq1.le (2 * k + 1),
      one_sub_mul_pow_ne_zero hab0 hab1 hq0.le hq1.le (N + k),
      one_sub_mul_pow_ne_zero hb0.le hb1 hq0.le hq1.le k,
      one_sub_mul_pow_ne_zero ha0.le ha1 hq0.le hq1.le k, h1abq, hq2k_ne, hpk,
      (pow_pos hq0 (N - k)).ne', (pow_pos ha0 k).ne', ha0.ne', hq0.ne']

/-- Dual `q`-Hahn ground-state total mass, deduced directly from `qHahn_isFinBDEigensystem`. -/
theorem dualQHahn_sum_finPhi0_sq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) :
    (∑ x : Fin (N + 1), (finPhi0 (dualQHahnB q N a b) (dualQHahnD q N a b) x) ^ 2) =
      qPochhammer (a * b) q N / (qPochhammer b q N * a ^ N) := by
  have habN := (qPochhammer_pos (mul_lt_one_of_le ha0.le ha1 hb1.le) hq0.le hq1.le N).ne'
  have hbN := (qPochhammer_pos hb1 hq0.le hq1.le N).ne'
  have hmul : (∑ x : Fin (N + 1), (finPhi0 (dualQHahnB q N a b) (dualQHahnD q N a b) x) ^ 2) *
      (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N) = 1 := by
    rw [sum_mul, sum_congr rfl fun x _ ↦ by
      rw [dualQHahn_finPhi0_sq hq0 hq1 ha0 ha1 hb0 hb1 hab (Nat.le_of_lt_succ x.isLt),
        ← qHahnDNorm_sq_eq hq0 hq1 ha0 ha1 hb0 hb1 hab]]
    exact (qHahn_isFinBDEigensystem N hq0 hq1 ha0 ha1 hb0 hb1).sum_d_sq
  exact (eq_div_of_mul_eq (div_ne_zero (mul_ne_zero hbN (pow_ne_zero N ha0.ne')) habN)
    hmul).trans (by rw [one_div_div])

/-- Dual `q`-Hahn stationary probability `\pi(x)`. -/
theorem dualQHahn_stationaryDist (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) (x : Fin (N + 1)) :
    finStationaryDist N (dualQHahnB q N a b) (dualQHahnD q N a b) x =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        (qPochhammer a q x * qPochhammer (a * b * q⁻¹) q x /
          (qPochhammer (a * b * q ^ N) q x * qPochhammer b q x * a ^ (x : ℕ))) *
        ((1 - a * b * q ^ (2 * (x : ℤ) - 1)) / (1 - a * b * q⁻¹)) *
        (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N) := by
  rw [finStationaryDist_apply,
    dualQHahn_finPhi0_sq hq0 hq1 ha0 ha1 hb0 hb1 hab (Nat.le_of_lt_succ x.isLt),
    dualQHahn_sum_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1 hab, div_div_eq_mul_div]; ring

/-- Difference equation for dual `q`-Hahn eigenpolynomials (`n ≤ N`). -/
theorem dualQHahn_diff_eq {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) {n : ℕ} (hn : n ≤ N) (x : ℕ) :
    dualQHahnB q N a b x * (dualQHahnP q N a b n x - dualQHahnP q N a b n (x + 1)) +
      dualQHahnD q N a b x * (dualQHahnP q N a b n x - dualQHahnP q N a b n (x - 1)) =
      dualQHahnE q n * dualQHahnP q N a b n x := by
  have hab0 : 0 ≤ a * b := mul_nonneg ha0.le hb0.le
  have hab1 : a * b < 1 := mul_lt_one_of_le ha0.le ha1 hb1.le
  have h1abq : 1 - a * b / q ≠ 0 := sub_ne_zero.mpr fun h ↦
    hab (by field_simp [hq0.ne'] at h; linarith)
  have hd0 : 1 - a * b / q * q ^ (2 * x) ≠ 0 := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using h1abq
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ,
        show a * b / q * (q ^ (2 * k + 1) * q) = a * b * q ^ (2 * k + 1) by field_simp [hq0.ne']]
      exact one_sub_mul_pow_ne_zero hab0 hab1 hq0.le hq1.le (2 * k + 1)
  have hd1 : 1 - a * b / q * q ^ (2 * x + 1) ≠ 0 := by
    rw [pow_succ, show a * b / q * (q ^ (2 * x) * q) = a * b * q ^ (2 * x) by field_simp [hq0.ne']]
    exact one_sub_mul_pow_ne_zero hab0 hab1 hq0.le hq1.le (2 * x)
  have hd_1 : x ≠ 0 → 1 - a * b / q * q⁻¹ * q ^ (2 * x) ≠ 0 := fun hx0 ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_two,
      show a * b / q * q⁻¹ * (q ^ (2 * k) * (q * q)) = a * b * q ^ (2 * k) by field_simp [hq0.ne']]
    exact one_sub_mul_pow_ne_zero hab0 hab1 hq0.le hq1.le (2 * k)
  have hB : dualQHahnB q N a b x =
      -(1 - a * q ^ x) * (1 - q ^ x / q ^ N) * (1 - a * b / q * q ^ x) /
        ((1 - a * b / q * q ^ (2 * x)) * (1 - a * b / q * q ^ (2 * x + 1))) := by
    rw [dualQHahnB_apply, pow_succ q (2 * x)]
    field_simp [hq0.ne', (pow_pos hq0 N).ne', hd0,
      show 1 - a * b / q * (q ^ (2 * x) * q) ≠ 0 by rwa [← pow_succ]]; ring
  have hD : dualQHahnD q N a b x = (1 - q ^ x) * q ^ x * q⁻¹ * (a - a * b / q * q ^ x) *
      ((q ^ N)⁻¹ - a * b / q * q ^ x) /
      ((1 - a * b / q * q⁻¹ * q ^ (2 * x)) * (1 - a * b / q * q ^ (2 * x))) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [dualQHahnD_apply, pow_add q x N, pow_succ q N]
      field_simp [hq0.ne', (pow_pos hq0 N).ne', hd0, hd_1 hx0]
  simpa only [dualQHahnP_apply, dualQHahnE_apply, hB, hD] using
    QCalculus.phi32_dualQHahn_diff_eq hq0.ne' hn (qPochhammer_pos hq1 hq0.le hq1.le N).ne'
      (qPochhammer_pos ha1 hq0.le hq1.le n).ne' hd0 hd1 hd_1

/-- Dual three-term recurrence in `n` for dual `q`-Hahn (`x ≤ N`). -/
theorem dualQHahn_rec_eq {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha1 : a < 1)
    (n : ℕ) {x : ℕ} (hx : x ≤ N) :
    qHahnB q N a n * (dualQHahnP q N a b n x - dualQHahnP q N a b (n + 1) x) +
      qHahnD q N a b n * (dualQHahnP q N a b n x - dualQHahnP q N a b (n - 1) x) =
      dualQHahnEta q a b x * dualQHahnP q N a b n x := by
  have h := QCalculus.phi32_dualQHahn_rec_eq (b := b) hq0.ne' hx
    (qPochhammer_pos hq1 hq0.le hq1.le N).ne' (qPochhammer_pos ha1 hq0.le hq1.le x).ne' n
  dsimp only at h
  simpa only [qHahnB_apply, qHahnD_apply, dualQHahnP_apply, dualQHahnEta_apply] using
    by linarith [h]

/-- Complete finite BD eigensystem for dual `q`-Hahn (`0 < q < 1`, `0 < a, b < 1`, `a * b ≠ q`). -/
theorem dualQHahn_isFinBDEigensystem (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) :
    IsFinBDEigensystem N (dualQHahnB q N a b) (dualQHahnD q N a b)
      (dualQHahnP q N a b) (dualQHahnE q) (dualQHahnDNorm q N a b) := by
  have hE_inj : Set.InjOn (dualQHahnE q) (Set.Iic N) := fun _ _ _ _ h ↦
    (strictMono_nat_of_lt_succ fun k ↦ by
      simp only [dualQHahnE_apply]
      linarith [(inv_lt_inv₀ (pow_pos hq0 k) (pow_pos hq0 (k + 1))).mpr
        (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.lt_succ_self k))]).injective h
  refine finBD_exactSolvable_of_dualRates
    (dualQHahn_isFinContBDRates hq0 hq1 ha0 ha1 hb0 hb1 hab)
    (qHahn_isFinContBDRates hq0 hq1 ha0 ha1 hb1) (fun n _ ↦ dualQHahnP_zero_right q N a b n)
    (fun n hn x _ ↦ dualQHahn_diff_eq hq0 hq1 ha0 ha1 hb0 hb1 hab hn x)
    (fun n _ x hx ↦ dualQHahn_rec_eq hq0 hq1 ha1 n hx) (by simp) hE_inj
    (fun _ _ ↦ dualQHahnDNorm_pos hq0 hq1 ha0 ha1 hb0 hb1) ?_
    (fun n hn ↦ by rw [dualQHahnDNorm_sq hq0 hq1 ha0 ha1 hb0 hb1,
      qHahn_finPhi0_sq hq0 hq1 ha0 ha1 hb0 hb1 hn,
      dualQHahnDNorm_zero_sq N hq0 hq1 ha0 ha1 hb0 hb1])
  rw [dualQHahnDNorm_zero_sq N hq0 hq1 ha0 ha1 hb0 hb1,
    dualQHahn_sum_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1 hab]
  field_simp [(qPochhammer_pos (mul_lt_one_of_le ha0.le ha1 hb1.le) hq0.le hq1.le N).ne',
    (qPochhammer_pos hb1 hq0.le hq1.le N).ne', (pow_pos ha0 N).ne']

/-- Continuous-time dual `q`-Hahn IVP, transition kernel, and stationary relaxation. -/
theorem dualQHahn_contBD_ivp_and_transition (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := dualQHahnB q N a b; let D := dualQHahnD q N a b; let P := dualQHahnP q N a b
    let E := dualQHahnE q; let d := dualQHahnDNorm q N a b
    finContBDSol N B D P E d p₀ 0 = p₀ ∧ (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E d p₀
      s x) (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧ (IsFinProbDist p₀ → ∀ x,
        Tendsto (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop (𝓝 (finStationaryDist N B D x)))
      ∧ (∀ x y, finContBDTransition N B D P E d 0 x y = if x = y then 1 else 0) ∧ (∀ t x y,
        HasDerivAt (fun s ↦ finContBDTransition N B D P E d s x y) (((finContBDMatrix N B D).mulVec
          (fun z ↦ finContBDTransition N B D P E d t z y)) x) t) ∧ ∀ x y, Tendsto
        (fun t ↦ finContBDTransition N B D P E d t x y) atTop (𝓝 (finStationaryDist N B D x)) :=
  finContBD_ivp_and_transition (dualQHahn_isFinBDEigensystem N hq0 hq1 ha0 ha1 hb0 hb1 hab) p₀

/-- Discrete-time dual `q`-Hahn `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem dualQHahn_discreteBD_ivp_and_transition (N : ℕ) {q a b t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (dualQHahnB q N a b x + dualQHahnD q N a b x) < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := dualQHahnB q N a b; let D := dualQHahnD q N a b; let P := dualQHahnP q N a b
    let E := dualQHahnE q; let d := dualQHahnDNorm q N a b
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    (∀ n : Fin (N + 1), L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x *
      finPhiHat B D P d n x) = κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x *
        finPhiHat B D P d n x)) ∧ κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ * finPhiHat B D P d n x) ∧ (∀ ℓ x y,
        (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ * ∑ n : Fin (N + 1),
          (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧ (IsFinProbDist p₀ →
        (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧ ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x)
          atTop (𝓝 (finStationaryDist N B D x))) ∧ ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop
        (𝓝 (finStationaryDist N B D x)) :=
  finDiscreteBD_ivp_and_transition
    (dualQHahn_isFinBDEigensystem N hq0 hq1 ha0 ha1 hb0 hb1 hab) ht hbdd p₀

/-- Spectral representations for the dual `q`-Hahn process. -/
theorem dualQHahn_spectral_representations (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q)
    (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := dualQHahnB q N a b; let D := dualQHahnD q N a b; let P := dualQHahnP q N a b
    let E := dualQHahnE q; let d := dualQHahnDNorm q N a b
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    finSymHamiltonian N B D x y = ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x *
      finPhiHat B D P d n y ∧ finContBDMatrix N B D x y = -finPhiHat B D P d 0 x *
      ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x * finPhiHat B D P d n y *
        (finPhiHat B D P d 0 y)⁻¹ ∧ finContBDMatrix N B D x y = -finStationaryDist N B D x *
      ∑ n : Fin (N + 1), E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y ∧ L x y =
      finPhiHat B D P d 0 x * ∑ n : Fin (N + 1), κ n * finPhiHat B D P d n x *
        finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧ L x y = finStationaryDist N B D x *
      ∑ n : Fin (N + 1), κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y :=
  finBD_spectral_representations
    (dualQHahn_isFinBDEigensystem N hq0 hq1 ha0 ha1 hb0 hb1 hab) t_S x y

/-- Concrete non-vacuity witness for §4.9
(`N = 2, q = 1 / 2, a = 1 / 3, b = 1 / 2, t_S = 1 / 4`). -/
theorem dualQHahn_witness :
    IsFinBDEigensystem 2 (dualQHahnB (1 / 2) 2 (1 / 3) (1 / 2))
        (dualQHahnD (1 / 2) 2 (1 / 3) (1 / 2)) (dualQHahnP (1 / 2) 2 (1 / 3) (1 / 2))
        (dualQHahnE (1 / 2)) (dualQHahnDNorm (1 / 2) 2 (1 / 3) (1 / 2)) ∧
      finStationaryDist 2 (dualQHahnB (1 / 2) 2 (1 / 3) (1 / 2))
        (dualQHahnD (1 / 2) 2 (1 / 3) (1 / 2)) = ![3 / 55, 36 / 115, 160 / 253] ∧
      ∑ n : Fin 3, (dualQHahnDNorm (1 / 2) 2 (1 / 3) (1 / 2) n) ^ 2 = 1 ∧
      ∀ p₀ : Fin 3 → ℝ, IsFinProbDist p₀ → ∀ x : Fin 3,
        Tendsto (fun ℓ ↦ ((finDiscreteBDMatrix 2
          (fun z ↦ (1 / 4 : ℝ) * dualQHahnB (1 / 2) 2 (1 / 3) (1 / 2) z)
          (fun z ↦ (1 / 4 : ℝ) * dualQHahnD (1 / 2) 2 (1 / 3) (1 / 2) z) ^ ℓ).mulVec p₀) x)
          atTop (𝓝 (![3 / 55, 36 / 115, 160 / 253] x)) := by
  have hSys := dualQHahn_isFinBDEigensystem 2 (q := 1 / 2) (a := 1 / 3) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hstat : finStationaryDist 2 (dualQHahnB (1 / 2) 2 (1 / 3) (1 / 2))
      (dualQHahnD (1 / 2) 2 (1 / 3) (1 / 2)) = ![3 / 55, 36 / 115, 160 / 253] := by
    ext x; rw [dualQHahn_stationaryDist 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x]
    fin_cases x <;> norm_num [qPochhammer_two, qPochhammer_one]
  have hbdd : ∀ x ≤ 2, (1 / 4 : ℝ) *
      (dualQHahnB (1 / 2) 2 (1 / 3) (1 / 2) x + dualQHahnD (1 / 2) 2 (1 / 3) (1 / 2) x) < 1 := by
    intro x hx; interval_cases x <;> norm_num [dualQHahnB_apply, dualQHahnD_apply]
  refine ⟨hSys, hstat, hSys.sum_d_sq, fun p₀ hp₀ x ↦ ?_⟩; rw [← hstat]
  exact ((finDiscreteBD_ivp_and_transition hSys (by norm_num) hbdd p₀).2.2.2.2.2.1 hp₀).2 x

/-- At `a * b = q`, the literal `main.tex:951–953` formula for `B(0)` degenerates
(`0 / 0 = 0`). -/
lemma dualQHahnB_zero_eq_zero_of_mul_eq_q {q : ℝ} (hq : q ≠ 0) (N : ℕ) {a b : ℝ}
    (hab : a * b = q) : dualQHahnB q N a b 0 = 0 := by
  simp [dualQHahnB_apply, hab, div_self hq]

end DualQHahn

/-! ### 2. `q`-Racah (`§4.10`, `main.tex:979–1018`) -/
section QRacah

/-- Auxiliary parameter `\tilde d = a b c d⁻¹ q⁻¹` with `c = q^{-N}`. -/
noncomputable def qRacahDTilde (q : ℝ) (N : ℕ) (a b d : ℝ) : ℝ := a * b * (q ^ N)⁻¹ * d⁻¹ * q⁻¹
lemma qRacahDTilde_def (q : ℝ) (N : ℕ) (a b d : ℝ) :
    qRacahDTilde q N a b d = a * b * (q ^ N)⁻¹ * d⁻¹ * q⁻¹ := by rfl
@[simp, grind =] lemma qRacahDTilde_apply (q : ℝ) (N : ℕ) (a b d : ℝ) :
    qRacahDTilde q N a b d = a * b * (q ^ N)⁻¹ * d⁻¹ * q⁻¹ := by rfl

/-- `q`-Racah birth rate matching `main.tex:983–985`. -/
noncomputable def qRacahB (q : ℝ) (N : ℕ) (a b d : ℝ) (x : ℕ) : ℝ :=
  -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - (q ^ N)⁻¹ * q ^ x) * (1 - d * q ^ x) /
    ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1)))
lemma qRacahB_def (q : ℝ) (N : ℕ) (a b d : ℝ) : qRacahB q N a b d = fun x ↦
    -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - (q ^ N)⁻¹ * q ^ x) * (1 - d * q ^ x) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1))) := by rfl
@[simp, grind =] lemma qRacahB_apply (q : ℝ) (N : ℕ) (a b d : ℝ) (x : ℕ) : qRacahB q N a b d x =
    -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - (q ^ N)⁻¹ * q ^ x) * (1 - d * q ^ x) /
      ((1 - d * q ^ (2 * x)) * (1 - d * q ^ (2 * x + 1))) := by rfl

/-- `q`-Racah death rate matching `main.tex:987–990` (with `D(0) = 0`). -/
noncomputable def qRacahD (q : ℝ) (N : ℕ) (a b d : ℝ) (x : ℕ) : ℝ :=
  -(qRacahDTilde q N a b d * (1 - a⁻¹ * d * q ^ x) * (1 - b⁻¹ * d * q ^ x) *
      (1 - q ^ N * d * q ^ x) * (1 - q ^ x)) /
    ((1 - d * q ^ (2 * x) / q) * (1 - d * q ^ (2 * x)))
lemma qRacahD_def (q : ℝ) (N : ℕ) (a b d : ℝ) : qRacahD q N a b d = fun x ↦
    -(qRacahDTilde q N a b d * (1 - a⁻¹ * d * q ^ x) * (1 - b⁻¹ * d * q ^ x) *
        (1 - q ^ N * d * q ^ x) * (1 - q ^ x)) /
      ((1 - d * q ^ (2 * x) / q) * (1 - d * q ^ (2 * x))) := by rfl
@[simp, grind =] lemma qRacahD_apply (q : ℝ) (N : ℕ) (a b d : ℝ) (x : ℕ) : qRacahD q N a b d x =
    -(qRacahDTilde q N a b d * (1 - a⁻¹ * d * q ^ x) * (1 - b⁻¹ * d * q ^ x) *
        (1 - q ^ N * d * q ^ x) * (1 - q ^ x)) /
      ((1 - d * q ^ (2 * x) / q) * (1 - d * q ^ (2 * x))) := by rfl

/-- `q`-Racah eigenvalue `\mathcal E(n) = (q^{-n} - 1)(1 - \tilde d q^n)`. -/
noncomputable def qRacahE (q : ℝ) (N : ℕ) (a b d : ℝ) (n : ℕ) : ℝ :=
  ((q ^ n)⁻¹ - 1) * (1 - qRacahDTilde q N a b d * q ^ n)
lemma qRacahE_def (q : ℝ) (N : ℕ) (a b d : ℝ) : qRacahE q N a b d = fun n ↦
    ((q ^ n)⁻¹ - 1) * (1 - qRacahDTilde q N a b d * q ^ n) := by rfl
@[simp, grind =] lemma qRacahE_apply (q : ℝ) (N : ℕ) (a b d : ℝ) (n : ℕ) :
    qRacahE q N a b d n = ((q ^ n)⁻¹ - 1) * (1 - qRacahDTilde q N a b d * q ^ n) := by rfl

/-- `q`-Racah sinusoidal coordinate `\eta(x) = (q^{-x} - 1)(1 - d q^x)`. -/
noncomputable def qRacahEta (q d : ℝ) (x : ℕ) : ℝ := ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x)
lemma qRacahEta_def (q d : ℝ) : qRacahEta q d = fun x ↦ ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) := by rfl
@[simp, grind =] lemma qRacahEta_apply (q d : ℝ) (x : ℕ) :
    qRacahEta q d x = ((q ^ x)⁻¹ - 1) * (1 - d * q ^ x) := by rfl

/-- `q`-Racah eigenpolynomial
`\check P_n(x) = {}_4\phi_3(q^{-n}, \tilde d q^n, q^{-x}, d q^x; a, b, q^{-N}; q, q)`. -/
noncomputable def qRacahP (q : ℝ) (N : ℕ) (a b d : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi43 ((q ^ n)⁻¹) (qRacahDTilde q N a b d * q ^ n) ((q ^ x)⁻¹) (d * q ^ x)
    a b ((q ^ N)⁻¹) q q
lemma qRacahP_def (q : ℝ) (N : ℕ) (a b d : ℝ) : qRacahP q N a b d = fun n x ↦
    QCalculus.phi43 ((q ^ n)⁻¹) (qRacahDTilde q N a b d * q ^ n) ((q ^ x)⁻¹) (d * q ^ x)
      a b ((q ^ N)⁻¹) q q := by rfl
@[simp, grind =] lemma qRacahP_apply (q : ℝ) (N : ℕ) (a b d : ℝ) (n x : ℕ) :
    qRacahP q N a b d n x = QCalculus.phi43 ((q ^ n)⁻¹) (qRacahDTilde q N a b d * q ^ n)
      ((q ^ x)⁻¹) (d * q ^ x) a b ((q ^ N)⁻¹) q q := by rfl

/-- Pole-free `q`-Racah normalization constant `d_n` valid including `\tilde d = 1`. -/
noncomputable def qRacahDNorm (q : ℝ) (N : ℕ) (a b d : ℝ) (n : ℕ) : ℝ :=
  let dt := qRacahDTilde q N a b d
  Real.sqrt (qPochhammer a q n * qPochhammer b q n * qPochhammer ((q ^ N)⁻¹) q n *
    (if n = 0 then 1 else qPochhammer (dt * q) q (n - 1) * (1 - dt * q ^ (2 * n))) /
    (qPochhammer (a⁻¹ * dt * q) q n * qPochhammer (b⁻¹ * dt * q) q n *
      qPochhammer (q ^ N * dt * q) q n * qPochhammer q q n * d ^ n) *
    ((-1 : ℝ) ^ N * (qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
      qPochhammer (q ^ N * d * q) q N) * dt ^ N * q ^ (N * (N + 1) / 2) /
      (qPochhammer (dt * q) q N * qPochhammer (d * q) q (2 * N))))
lemma qRacahDNorm_def (q : ℝ) (N : ℕ) (a b d : ℝ) :
    qRacahDNorm q N a b d = fun n ↦ let dt := qRacahDTilde q N a b d
      Real.sqrt
        (qPochhammer a q n * qPochhammer b q n *
          qPochhammer ((q ^ N)⁻¹) q n *
          (if n = 0 then 1 else qPochhammer (dt * q) q (n - 1) *
            (1 - dt * q ^ (2 * n))) /
          (qPochhammer (a⁻¹ * dt * q) q n * qPochhammer (b⁻¹ * dt * q) q n *
            qPochhammer (q ^ N * dt * q) q n * qPochhammer q q n * d ^ n) *
          ((-1 : ℝ) ^ N * (qPochhammer (a⁻¹ * d * q) q N *
            qPochhammer (b⁻¹ * d * q) q N * qPochhammer (q ^ N * d * q) q N) *
            dt ^ N * q ^ (N * (N + 1) / 2) /
            (qPochhammer (dt * q) q N * qPochhammer (d * q) q (2 * N)))) := by rfl
@[simp, grind =] lemma qRacahDNorm_apply (q : ℝ) (N : ℕ) (a b d : ℝ) (n : ℕ) :
    qRacahDNorm q N a b d n = let dt := qRacahDTilde q N a b d
      Real.sqrt (qPochhammer a q n * qPochhammer b q n * qPochhammer ((q ^ N)⁻¹) q n *
        (if n = 0 then 1 else qPochhammer (dt * q) q (n - 1) * (1 - dt * q ^ (2 * n))) /
        (qPochhammer (a⁻¹ * dt * q) q n * qPochhammer (b⁻¹ * dt * q) q n *
          qPochhammer (q ^ N * dt * q) q n * qPochhammer q q n * d ^ n) *
        ((-1 : ℝ) ^ N * (qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
          qPochhammer (q ^ N * d * q) q N) * dt ^ N * q ^ (N * (N + 1) / 2) /
          (qPochhammer (dt * q) q N * qPochhammer (d * q) q (2 * N)))) := by rfl

lemma qRacahP_zero_left (q : ℝ) (N : ℕ) (a b d : ℝ) (x : ℕ) : qRacahP q N a b d 0 x = 1 := by simp
lemma qRacahP_zero_right (q : ℝ) (N : ℕ) (a b d : ℝ) (n : ℕ) : qRacahP q N a b d n 0 = 1 := by simp

private lemma qRacah_a_lt_one {N : ℕ} {q a d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd1 : d < 1)
    (haN : a < q ^ N * d) : a < 1 := by
  rcases le_or_gt 0 d with hd0 | hd0
  · exact (haN.trans_le (mul_le_of_le_one_left hd0 (pow_le_one₀ hq0.le hq1.le))).trans hd1
  · exact haN.trans
      ((mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq0.le N) hd0.le).trans_lt zero_lt_one)

private lemma qRacah_dt_pos {N : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hd0 : 0 < d) (ha0 : 0 < a)
    (hqd : q * d < b) : 0 < qRacahDTilde q N a b d := by
  have := (mul_pos hq0 hd0).trans hqd; rw [qRacahDTilde_apply]; positivity

private lemma qRacah_dt_q_lt_one {N : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hd0 : 0 < d) (ha0 : 0 < a)
    (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1) : qRacahDTilde q N a b d * q < 1 := by
  have h1 : a * (q ^ N)⁻¹ * d⁻¹ < 1 := by
    rw [show a * (q ^ N)⁻¹ * d⁻¹ = a / (q ^ N * d) by field_simp]
    exact (div_lt_one (mul_pos (pow_pos hq0 N) hd0)).mpr haN
  rw [qRacahDTilde_apply, show a * b * (q ^ N)⁻¹ * d⁻¹ * q⁻¹ * q =
    (a * (q ^ N)⁻¹ * d⁻¹) * b by field_simp [hq0.ne']]
  exact mul_lt_one_of_le (by have := (mul_pos hq0 hd0).trans hqd; positivity) h1 hb1.le

private lemma qRacah_b_inv_dt_q_lt_one {N : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hd0 : 0 < d)
    (haN : a < q ^ N * d) (hqd : q * d < b) : b⁻¹ * qRacahDTilde q N a b d * q < 1 := by
  have hb0 := (mul_pos hq0 hd0).trans hqd
  rw [qRacahDTilde_apply, show b⁻¹ * (a * b * (q ^ N)⁻¹ * d⁻¹ * q⁻¹) * q =
    a / (q ^ N * d) by field_simp [hq0.ne', hb0.ne', hd0.ne']]
  exact (div_lt_one (mul_pos (pow_pos hq0 N) hd0)).mpr haN

private lemma qRacah_b_inv_d_q_lt_one {q b d : ℝ} (hq0 : 0 < q) (hd0 : 0 < d) (hqd : q * d < b) :
    b⁻¹ * d * q < 1 := by
  have hb0 := (mul_pos hq0 hd0).trans hqd; rw [mul_assoc, inv_mul_lt_iff₀ hb0]; linarith

private lemma qRacah_qN_d_q_lt_one {N : ℕ} {q d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) : q ^ N * d * q < 1 :=
  mul_lt_one_of_le (by positivity)
    ((mul_le_of_le_one_left hd0.le (pow_le_one₀ hq0.le hq1.le)).trans_lt hd1) hq1.le

private lemma qRacah_qN_dt_q_lt_one {N : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1) :
    q ^ N * qRacahDTilde q N a b d * q < 1 := by
  rw [mul_assoc (q ^ N)]
  exact (mul_le_of_le_one_left (mul_pos (qRacah_dt_pos hq0 hd0 ha0 hqd) hq0).le
    (pow_le_one₀ hq0.le hq1.le)).trans_lt (qRacah_dt_q_lt_one hq0 hd0 ha0 haN hqd hb1)

private lemma qRacah_inv_qN_gt {N j : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hj : j < N) :
    1 < (q ^ N)⁻¹ * q ^ j := by
  rw [← div_eq_inv_mul, one_lt_div (pow_pos hq0 N)]; exact pow_lt_pow_right_of_lt_one₀ hq0 hq1 hj

private lemma qRacah_a_inv_d_pow_gt {N j : ℕ} {q a d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (ha0 : 0 < a) (haN : a < q ^ N * d) (hj : j ≤ N) : 1 < a⁻¹ * d * q ^ j := by
  rw [mul_assoc, lt_inv_mul_iff₀ ha0, mul_one, mul_comm d (q ^ j)]
  exact haN.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1.le hj) hd0.le)

private lemma qRacah_a_inv_dt_q_gt {N j : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (ha0 : 0 < a) (hqd : q * d < b) (hj : j < N) :
    1 < a⁻¹ * qRacahDTilde q N a b d * q * q ^ j := by
  have h1 : q ^ N * d ≤ q * d * q ^ j := by
    rw [mul_right_comm, ← pow_succ']; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq0.le hq1.le hj) hd0.le
  rw [qRacahDTilde_apply, show a⁻¹ * (a * b * (q ^ N)⁻¹ * d⁻¹ * q⁻¹) * q * q ^ j =
    (b * q ^ j) / (q ^ N * d) by field_simp [ha0.ne', hq0.ne', hd0.ne']]
  exact (one_lt_div (mul_pos (pow_pos hq0 N) hd0)).mpr
    (h1.trans_lt (mul_lt_mul_of_pos_right hqd (pow_pos hq0 j)))

private lemma qRacah_dt_q_pow_ne_zero {N j : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd0 : 0 < d) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (hj : 1 ≤ j) : 1 - qRacahDTilde q N a b d * q ^ j ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; rw [pow_succ', ← mul_assoc]
  exact one_sub_mul_pow_ne_zero (mul_pos (qRacah_dt_pos hq0 hd0 ha0 hqd) hq0).le
    (qRacah_dt_q_lt_one hq0 hd0 ha0 haN hqd hb1) hq0.le hq1.le m

lemma qRacahDNorm_pos {N n : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (_hab : a ≤ b) (hn : n ≤ N) : 0 < qRacahDNorm q N a b d n := by
  set dt := qRacahDTilde q N a b d
  have hdt0 := qRacah_dt_pos (N := N) hq0 hd0 ha0 hqd
  have hdtq := qRacah_dt_q_lt_one hq0 hd0 ha0 haN hqd hb1
  have := qPochhammer_pos (qRacah_a_lt_one hq0 hq1 hd1 haN) hq0.le hq1.le n
  have := qPochhammer_pos hb1 hq0.le hq1.le n; have := qPochhammer_pos hdtq hq0.le hq1.le N
  have := qPochhammer_pos (mul_lt_one_of_le hd0.le hd1 hq1.le) hq0.le hq1.le (2 * N)
  have := qPochhammer_pos (qRacah_b_inv_dt_q_lt_one hq0 hd0 haN hqd) hq0.le hq1.le n
  have := qPochhammer_pos (qRacah_qN_dt_q_lt_one hq0 hq1 hd0 ha0 haN hqd hb1) hq0.le hq1.le n
  have := qPochhammer_pos hq1 hq0.le hq1.le n
  have := qPochhammer_pos (qRacah_b_inv_d_q_lt_one hq0 hd0 hqd) hq0.le hq1.le N
  have := qPochhammer_pos (qRacah_qN_d_q_lt_one (N := N) hq0 hq1 hd0 hd1) hq0.le hq1.le N
  have hw : 0 < if n = 0 then 1 else qPochhammer (dt * q) q (n - 1) * (1 - dt * q ^ (2 * n)) := by
    cases n with | zero => simp | succ k =>
      rw [Nat.add_sub_cancel]
      exact mul_pos (qPochhammer_pos hdtq hq0.le hq1.le k) (sub_pos.mpr (by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', ← mul_assoc]
        exact mul_lt_one_of_le (by positivity) hdtq (pow_le_one₀ hq0.le hq1.le)))
  have hdiv : 0 < qPochhammer ((q ^ N)⁻¹) q n / qPochhammer (a⁻¹ * dt * q) q n := by
    have h1 := neg_one_pow_mul_qPochhammer_pos (m := n) fun j hj ↦
      qRacah_inv_qN_gt hq0 hq1 (hj.trans_le hn)
    have h2 : 0 < (-1 : ℝ) ^ n * qPochhammer (a⁻¹ * dt * q) q n :=
      neg_one_pow_mul_qPochhammer_pos (m := n) fun j hj ↦
        qRacah_a_inv_dt_q_gt hq0 hq1 hd0 ha0 hqd (hj.trans_le hn)
    simpa only [mul_div_mul_left _ _ (pow_ne_zero (a := (-1 : ℝ)) n (by norm_num))] using
      div_pos h1 h2
  have had := neg_one_pow_mul_qPochhammer_pos (u := a⁻¹ * d * q) (q := q) (m := N)
    fun j hj ↦ by
      rw [mul_assoc (a⁻¹ * d), ← pow_succ']
      exact qRacah_a_inv_d_pow_gt hq0 hq1 hd0 ha0 haN (by omega)
  rw [qRacahDNorm_apply]; refine Real.sqrt_pos.mpr (mul_pos ?_ ?_)
  · rw [show qPochhammer a q n * qPochhammer b q n * qPochhammer ((q ^ N)⁻¹) q n *
        (if n = 0 then 1 else qPochhammer (dt * q) q (n - 1) * (1 - dt * q ^ (2 * n))) /
        (qPochhammer (a⁻¹ * dt * q) q n * qPochhammer (b⁻¹ * dt * q) q n *
          qPochhammer (q ^ N * dt * q) q n * qPochhammer q q n * d ^ n) =
        (qPochhammer ((q ^ N)⁻¹) q n / qPochhammer (a⁻¹ * dt * q) q n) * (qPochhammer a q n *
          qPochhammer b q n * (if n = 0 then 1 else qPochhammer (dt * q) q (n - 1) *
            (1 - dt * q ^ (2 * n))) / (qPochhammer (b⁻¹ * dt * q) q n *
            qPochhammer (q ^ N * dt * q) q n * qPochhammer q q n * d ^ n)) by ring]
    exact mul_pos hdiv (by positivity)
  · rw [show (-1 : ℝ) ^ N * (qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
        qPochhammer (q ^ N * d * q) q N) = ((-1 : ℝ) ^ N * qPochhammer (a⁻¹ * d * q) q N) *
        (qPochhammer (b⁻¹ * d * q) q N * qPochhammer (q ^ N * d * q) q N) by ring]; positivity

lemma qRacahDNorm_sq {N n : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (hab : a ≤ b) (hn : n ≤ N) :
    (qRacahDNorm q N a b d n) ^ 2 =
      let dt := qRacahDTilde q N a b d
      qPochhammer a q n * qPochhammer b q n * qPochhammer ((q ^ N)⁻¹) q n *
        (if n = 0 then 1 else
          qPochhammer (dt * q) q (n - 1) * (1 - dt * q ^ (2 * n))) /
        (qPochhammer (a⁻¹ * dt * q) q n * qPochhammer (b⁻¹ * dt * q) q n *
          qPochhammer (q ^ N * dt * q) q n * qPochhammer q q n * d ^ n) *
        ((-1 : ℝ) ^ N *
          (qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
            qPochhammer (q ^ N * d * q) q N) *
          dt ^ N * q ^ (N * (N + 1) / 2) /
          (qPochhammer (dt * q) q N * qPochhammer (d * q) q (2 * N))) := by
  have hpos := qRacahDNorm_pos hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab hn
  rw [qRacahDNorm_apply] at hpos ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp hpos).le

lemma qRacahDNorm_zero_sq (N : ℕ) {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (hab : a ≤ b) :
    (qRacahDNorm q N a b d 0) ^ 2 = let dt := qRacahDTilde q N a b d
      (-1 : ℝ) ^ N * (qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
        qPochhammer (q ^ N * d * q) q N) * dt ^ N * q ^ (N * (N + 1) / 2) /
        (qPochhammer (dt * q) q N * qPochhammer (d * q) q (2 * N)) := by
  rw [qRacahDNorm_sq hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab (Nat.zero_le N)]; simp

/-- Agreement of `(qRacahDNorm q N a b d n)^2` with literal `main.tex:1002–1007`
when `\tilde d ≠ 1`. -/
theorem qRacahDNorm_sq_eq {N n : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (hab : a ≤ b) (hn : n ≤ N) (hdt : qRacahDTilde q N a b d ≠ 1) :
    (qRacahDNorm q N a b d n) ^ 2 = let dt := qRacahDTilde q N a b d
      qPochhammer a q n * qPochhammer b q n * qPochhammer ((q ^ N)⁻¹) q n * qPochhammer dt q n /
        (qPochhammer (a⁻¹ * dt * q) q n * qPochhammer (b⁻¹ * dt * q) q n *
          qPochhammer (q ^ N * dt * q) q n * qPochhammer q q n * d ^ n) *
        ((1 - dt * q ^ (2 * n)) / (1 - dt)) *
        ((-1 : ℝ) ^ N * (qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
          qPochhammer (q ^ N * d * q) q N) * dt ^ N * q ^ (N * (N + 1) / 2) /
          (qPochhammer (dt * q) q N * qPochhammer (d * q) q (2 * N))) := by
  have h1dt : 1 - qRacahDTilde q N a b d ≠ 0 := sub_ne_zero.mpr hdt.symm
  rw [qRacahDNorm_sq hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab hn]
  cases n with
  | zero =>
    simp only [qPochhammer_zero, one_mul, mul_one, ↓reduceIte, mul_zero, pow_zero, div_one]
    rw [div_self h1dt, one_mul]
  | succ k =>
    set dt := qRacahDTilde q N a b d
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [qPochhammer_succ_left dt q k]
    have halg (P Q R S : ℝ) : P * (Q * (1 - dt * q ^ (2 * (k + 1)))) / R * S =
        P * ((1 - dt) * Q) / R * ((1 - dt * q ^ (2 * (k + 1))) / (1 - dt)) * S := by
      have hmul : P * ((1 - dt) * Q) / R * ((1 - dt * q ^ (2 * (k + 1))) / (1 - dt)) =
          P * (Q * (1 - dt * q ^ (2 * (k + 1)))) / R := by
        calc P * ((1 - dt) * Q) / R * ((1 - dt * q ^ (2 * (k + 1))) / (1 - dt))
            = (P * Q / R) * ((1 - dt) * ((1 - dt * q ^ (2 * (k + 1))) / (1 - dt))) := by ring
          _ = (P * Q / R) * (1 - dt * q ^ (2 * (k + 1))) := by rw [mul_div_cancel₀ _ h1dt]
          _ = P * (Q * (1 - dt * q ^ (2 * (k + 1)))) / R := by ring
      rw [hmul]
    exact halg _ _ _ _

/-- Admissibility of the `q`-Racah rates on `{0, ..., N}` (`main.tex:983–994`). -/
theorem qRacah_isFinContBDRates {N : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (_hab : a ≤ b) : IsFinContBDRates N (qRacahB q N a b d) (qRacahD q N a b d) := by
  have ha1 := qRacah_a_lt_one hq0 hq1 hd1 haN; have hb0 := (mul_pos hq0 hd0).trans hqd
  have hdt := qRacah_dt_pos (N := N) hq0 hd0 ha0 hqd
  refine isFinContBDRates_iff.mpr
    ⟨by simp, by simp [(pow_pos hq0 N).ne'], fun x hx ↦ ?_, fun x hx1 hxN ↦ ?_⟩
  · have h1a := sub_pos.mpr (mul_lt_one_of_le ha0.le ha1 (pow_le_one₀ hq0.le hq1.le (n := x)))
    have h1b := sub_pos.mpr (mul_lt_one_of_le hb0.le hb1 (pow_le_one₀ hq0.le hq1.le (n := x)))
    have h1c : -(1 - (q ^ N)⁻¹ * q ^ x) > 0 := by linarith [qRacah_inv_qN_gt hq0 hq1 hx]
    have h1d := sub_pos.mpr (mul_lt_one_of_le hd0.le hd1 (pow_le_one₀ hq0.le hq1.le (n := x)))
    have hd2x := sub_pos.mpr (mul_lt_one_of_le hd0.le hd1 (pow_le_one₀ hq0.le hq1.le (n := 2 * x)))
    have hd2x1 := sub_pos.mpr (mul_lt_one_of_le hd0.le hd1
      (pow_le_one₀ hq0.le hq1.le (n := 2 * x + 1)))
    rw [qRacahB_apply, show -(1 - a * q ^ x) * (1 - b * q ^ x) * (1 - (q ^ N)⁻¹ * q ^ x) *
        (1 - d * q ^ x) = (1 - a * q ^ x) * (1 - b * q ^ x) * (-(1 - (q ^ N)⁻¹ * q ^ x)) *
        (1 - d * q ^ x) by ring]
    exact div_pos (mul_pos (mul_pos (mul_pos h1a h1b) h1c) h1d) (mul_pos hd2x hd2x1)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hx1
    have h1ad : -(1 - a⁻¹ * d * q ^ x) > 0 := by
      linarith [qRacah_a_inv_d_pow_gt hq0 hq1 hd0 ha0 haN hxN]
    have h1bd : 0 < 1 - b⁻¹ * d * q ^ x := by
      have : b⁻¹ * d * q ^ x ≤ b⁻¹ * d * q := by
        rw [hk, pow_succ', ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)
      linarith [qRacah_b_inv_d_q_lt_one hq0 hd0 hqd]
    have hqNd1 : q ^ N * d < 1 :=
      (mul_le_of_le_one_left hd0.le (pow_le_one₀ hq0.le hq1.le (n := N))).trans_lt hd1
    have h1qNd : 0 < 1 - q ^ N * d * q ^ x :=
      sub_pos.mpr (mul_lt_one_of_le (by positivity) hqNd1 (pow_le_one₀ hq0.le hq1.le (n := x)))
    have h1q := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega : x ≠ 0))
    have hd2x1 : 0 < 1 - d * q ^ (2 * x) / q := by
      rw [hk, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ← mul_assoc,
        mul_div_cancel_right₀ _ hq0.ne']
      exact sub_pos.mpr (mul_lt_one_of_le hd0.le hd1 (pow_le_one₀ hq0.le hq1.le))
    have hd2x := sub_pos.mpr (mul_lt_one_of_le hd0.le hd1 (pow_le_one₀ hq0.le hq1.le (n := 2 * x)))
    rw [qRacahD_apply, show -(qRacahDTilde q N a b d * (1 - a⁻¹ * d * q ^ x) *
        (1 - b⁻¹ * d * q ^ x) * (1 - q ^ N * d * q ^ x) * (1 - q ^ x)) =
        qRacahDTilde q N a b d * (-(1 - a⁻¹ * d * q ^ x)) * (1 - b⁻¹ * d * q ^ x) *
          (1 - q ^ N * d * q ^ x) * (1 - q ^ x) by ring]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hdt h1ad) h1bd) h1qNd) h1q)
      (mul_pos hd2x1 hd2x)

/-- Exact `q`-Racah ground-state weight `\phi_0(x)^2` (`main.tex:998–1000`). -/
theorem qRacah_finPhi0_sq {N : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (hab : a ≤ b) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (qRacahB q N a b d) (qRacahD q N a b d) x) ^ 2 =
      qPochhammer a q x * qPochhammer b q x * qPochhammer ((q ^ N)⁻¹) q x * qPochhammer d q x /
        (qPochhammer (a⁻¹ * d * q) q x * qPochhammer (b⁻¹ * d * q) q x *
          qPochhammer (q ^ N * d * q) q x * qPochhammer q q x * qRacahDTilde q N a b d ^ x) *
        ((1 - d * q ^ (2 * x)) / (1 - d)) := by
  have hb0 := (mul_pos hq0 hd0).trans hqd
  have hdt := qRacah_dt_pos (N := N) hq0 hd0 ha0 hqd; have h1d : 1 - d ≠ 0 := (sub_pos.mpr hd1).ne'
  rw [(qRacah_isFinContBDRates hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab).finPhi0_sq hx]
  induction x with
  | zero => simp [div_self h1d]
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_le hx; have hqN : q ^ (k + 1) = q * q ^ k := pow_succ' q k
    have hadk : qPochhammer (a⁻¹ * d * q) q k ≠ 0 := fun h ↦ by
      have hpos := neg_one_pow_mul_qPochhammer_pos (u := a⁻¹ * d * q) (q := q) (m := k)
        fun j hj ↦ by
          rw [mul_assoc (a⁻¹ * d), ← pow_succ']
          exact qRacah_a_inv_d_pow_gt hq0 hq1 hd0 ha0 haN (by omega)
      rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hbd_k := (qPochhammer_pos (qRacah_b_inv_d_q_lt_one hq0 hd0 hqd) hq0.le hq1.le k).ne'
    have hqNd_k :=
      (qPochhammer_pos (qRacah_qN_d_q_lt_one (N := N) hq0 hq1 hd0 hd1) hq0.le hq1.le k).ne'
    have hq_k := (qPochhammer_pos hq1 hq0.le hq1.le k).ne'
    have had1 : 1 - a⁻¹ * d * q ^ (k + 1) ≠ 0 := by
      linarith [qRacah_a_inv_d_pow_gt hq0 hq1 hd0 ha0 haN hx]
    have hbd1 : 1 - b⁻¹ * d * q ^ (k + 1) ≠ 0 := by
      rw [hqN, ← mul_assoc]
      exact one_sub_mul_pow_ne_zero (by positivity) (qRacah_b_inv_d_q_lt_one hq0 hd0 hqd)
        hq0.le hq1.le k
    have hqNd1 : 1 - q ^ N * d * q ^ (k + 1) ≠ 0 := by
      rw [hqN, ← mul_assoc]
      exact one_sub_mul_pow_ne_zero (by positivity) (qRacah_qN_d_q_lt_one (N := N) hq0 hq1 hd0 hd1)
        hq0.le hq1.le k
    have hq1_ne : 1 - q ^ (k + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega : k + 1 ≠ 0))).ne'
    have hd2k := one_sub_mul_pow_ne_zero hd0.le hd1 hq0.le hq1.le (2 * k)
    have hd2k1 := one_sub_mul_pow_ne_zero hd0.le hd1 hq0.le hq1.le (2 * k + 1)
    have hd2k2 := one_sub_mul_pow_ne_zero hd0.le hd1 hq0.le hq1.le (2 * (k + 1))
    rw [prod_range_succ, ih hk.le, qRacahB_apply, qRacahD_apply, qPochhammer_succ a q k,
      qPochhammer_succ b q k, qPochhammer_succ ((q ^ N)⁻¹) q k, qPochhammer_succ d q k,
      qPochhammer_succ (a⁻¹ * d * q) q k, qPochhammer_succ (b⁻¹ * d * q) q k,
      qPochhammer_succ (q ^ N * d * q) q k, qPochhammer_succ q q k,
      pow_succ (qRacahDTilde q N a b d) k, show d * q ^ (2 * (k + 1)) / q = d * q ^ (2 * k + 1) by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ← mul_assoc,
          mul_div_cancel_right₀ _ hq0.ne'],
      show a⁻¹ * d * q * q ^ k = a⁻¹ * d * q ^ (k + 1) by rw [hqN]; ring,
      show b⁻¹ * d * q * q ^ k = b⁻¹ * d * q ^ (k + 1) by rw [hqN]; ring,
      show q ^ N * d * q * q ^ k = q ^ N * d * q ^ (k + 1) by rw [hqN]; ring,
      show 1 - q * q ^ k = 1 - q ^ (k + 1) by rw [hqN]]
    have halg (Pa Pb Pc Pd Pad Pbd PNd Pq dt a1 b1 c1 d1 ad1 bd1 nd1 q1 d2k d2k1 d2k2 : ℝ)
        (hPad : Pad ≠ 0) (hPbd : Pbd ≠ 0) (hPNd : PNd ≠ 0) (hPq : Pq ≠ 0) (hdtk : dt ^ k ≠ 0)
        (hdt1 : dt ≠ 0) (hd : 1 - d ≠ 0) (h_ad1 : ad1 ≠ 0) (h_bd1 : bd1 ≠ 0) (h_nd1 : nd1 ≠ 0)
        (h_q1 : q1 ≠ 0) (h_d2k : d2k ≠ 0) (h_d2k1 : d2k1 ≠ 0) (h_d2k2 : d2k2 ≠ 0) :
        Pa * Pb * Pc * Pd / (Pad * Pbd * PNd * Pq * dt ^ k) * (d2k / (1 - d)) *
          (-(a1 * b1 * c1 * d1) / (d2k * d2k1) /
            (-(dt * ad1 * bd1 * nd1 * q1) / (d2k1 * d2k2))) =
        Pa * a1 * (Pb * b1) * (Pc * c1) * (Pd * d1) /
          (Pad * ad1 * (Pbd * bd1) * (PNd * nd1) * (Pq * q1) * (dt ^ k * dt)) *
          (d2k2 / (1 - d)) := by
      field_simp
    simpa only [neg_mul] using halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hadk hbd_k hqNd_k hq_k (pow_pos hdt k).ne' hdt.ne' h1d had1 hbd1 hqNd1 hq1_ne
      hd2k hd2k1 hd2k2

/-- `q`-Racah ground-state total mass via `QCalculus.sum_jackson_6phi5_poleFree`. -/
theorem qRacah_sum_finPhi0_sq (N : ℕ) {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (hab : a ≤ b) :
    (∑ x : Fin (N + 1), (finPhi0 (qRacahB q N a b d) (qRacahD q N a b d) x) ^ 2) =
      qPochhammer (qRacahDTilde q N a b d * q) q N * qPochhammer (d * q) q (2 * N) /
        ((-1 : ℝ) ^ N * qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
          qPochhammer (q ^ N * d * q) q N * qRacahDTilde q N a b d ^ N *
          q ^ (N * (N + 1) / 2)) := by
  set dt := qRacahDTilde q N a b d; have hb0 := (mul_pos hq0 hd0).trans hqd
  have hdt := qRacah_dt_pos (N := N) hq0 hd0 ha0 hqd; have h1d : 1 - d ≠ 0 := (sub_pos.mpr hd1).ne'
  have hadN_ne : qPochhammer (d * q / a) q N ≠ 0 := by
    have h := neg_one_pow_mul_qPochhammer_pos (u := a⁻¹ * d * q) (q := q) (m := N)
      fun j hj ↦ by
        rw [mul_assoc (a⁻¹ * d), ← pow_succ']
        exact qRacah_a_inv_d_pow_gt hq0 hq1 hd0 ha0 haN (by omega)
    rw [show d * q / a = a⁻¹ * d * q by ring]
    intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
  have hbd_lt : d * q / b < 1 := by rw [div_lt_one hb0]; linarith
  have hbdN_ne := (qPochhammer_pos hbd_lt hq0.le hq1.le N).ne'
  have hd2N_ne := (qPochhammer_pos (mul_lt_one_of_le hd0.le hd1 hq1.le) hq0.le hq1.le (2 * N)).ne'
  have hqN_ne := (qPochhammer_pos hq1 hq0.le hq1.le N).ne'
  have halpha : ∀ x : ℕ, QCalculus.deltaBaileyAlpha d q x * (-1 : ℝ) ^ x * (q ^ (x.choose 2))⁻¹ =
      qPochhammer d q x / qPochhammer q q x * ((1 - d * q ^ (2 * x)) / (1 - d)) := fun x ↦ by
    cases x with | zero => simp [div_self h1d] | succ k =>
      rw [QCalculus.deltaBaileyAlpha_succ, qPochhammer_succ_left d q k,
        show (k + 1) * k / 2 = (k + 1).choose 2 by rw [Nat.choose_two_right, Nat.add_sub_cancel]]
      have hC := (pow_pos hq0 ((k + 1).choose 2)).ne'
      have hPq := (qPochhammer_pos hq1 hq0.le hq1.le (k + 1)).ne'
      have hs : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by rw [sq, ← mul_pow]; simp
      generalize (-1 : ℝ) ^ (k + 1) = s at hs ⊢
      generalize q ^ (k + 1).choose 2 = C at hC ⊢
      generalize qPochhammer q q (k + 1) = Pq at hPq ⊢
      generalize qPochhammer (d * q) q k = Pdq
      rw [show s * C * (1 - d * q ^ (2 * (k + 1))) * Pdq / Pq * s * C⁻¹ =
          s ^ 2 * (C * C⁻¹ * (1 - d * q ^ (2 * (k + 1))) * Pdq / Pq) by ring, hs, one_mul]
      field_simp [h1d, hC, hPq]
  have hdt_inv : d * q ^ (N + 1) / (a * b) = dt⁻¹ := by
    dsimp only [dt]; rw [qRacahDTilde_apply, pow_succ']
    field_simp [ha0.ne', hb0.ne', hd0.ne', hq0.ne']
  have hterm : ∀ x ≤ N, (finPhi0 (qRacahB q N a b d) (qRacahD q N a b d) x) ^ 2 =
      QCalculus.deltaBaileyAlpha d q x * (-1 : ℝ) ^ x * (q ^ (x.choose 2))⁻¹ *
        (qPochhammer a q x * qPochhammer b q x * qPochhammer ((q ^ N)⁻¹) q x /
          (qPochhammer (d * q / a) q x * qPochhammer (d * q / b) q x *
            qPochhammer (d * q ^ (N + 1)) q x)) * (d * q ^ (N + 1) / (a * b)) ^ x := fun x hx ↦ by
    rw [qRacah_finPhi0_sq hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab hx, halpha x, hdt_inv, inv_pow,
      show d * q / a = a⁻¹ * d * q by ring, show d * q / b = b⁻¹ * d * q by ring,
      show d * q ^ (N + 1) = q ^ N * d * q by rw [pow_succ']; ring]; ring
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (finPhi0 (qRacahB q N a b d) (qRacahD q N a b d) x) ^ 2),
    sum_congr rfl fun x hx ↦ hterm x (Nat.le_of_lt_succ (mem_range.mp hx)),
    QCalculus.sum_jackson_6phi5_poleFree ha0.ne' hb0.ne' hq0.ne' hqN_ne hd2N_ne hadN_ne hbdN_ne]
  have hdt_split_eq : dt⁻¹ * (q ^ N)⁻¹ = d * q / (a * b) := by
    dsimp only [dt]; rw [qRacahDTilde_apply]
    field_simp [ha0.ne', hb0.ne', hd0.ne', hq0.ne', (pow_pos hq0 N).ne']
  have hdt_split : qPochhammer (d * q / (a * b)) q N =
      (-1 : ℝ) ^ N * dt⁻¹ ^ N * (q ^ ((N + 1).choose 2))⁻¹ * qPochhammer (dt * q) q N := by
    have h := QCalculus.qPochhammer_mul_inv_pow_eq
      (q := q) (t := dt⁻¹) hq0.ne' (inv_ne_zero hdt.ne') N
    rwa [hdt_split_eq, show q / dt⁻¹ = dt * q by rw [div_inv_eq_mul, mul_comm]] at h
  rw [hdt_split, show qPochhammer (d * q) q (2 * N) = qPochhammer (d * q) q N *
      qPochhammer (q ^ N * d * q) q N by rw [two_mul, qPochhammer_add]; congr 2; ring,
    show (N + 1).choose 2 = N * (N + 1) / 2 by rw [Nat.choose_two_right, Nat.add_sub_cancel,
      Nat.mul_comm], show d * q / a = a⁻¹ * d * q by ring, show d * q / b = b⁻¹ * d * q by ring]
  rw [show d * q / a = a⁻¹ * d * q by ring] at hadN_ne
  rw [show d * q / b = b⁻¹ * d * q by ring] at hbdN_ne
  have hqNd_ne :=
    (qPochhammer_pos (qRacah_qN_d_q_lt_one (N := N) hq0 hq1 hd0 hd1) hq0.le hq1.le N).ne'
  have hpowN : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero (a := (-1 : ℝ)) N (by norm_num)
  have hC := (pow_pos hq0 (N * (N + 1) / 2)).ne'
  have hnegN : ((-1 : ℝ) ^ N) ^ 2 = 1 := by rw [sq, ← mul_pow]; simp
  generalize (-1 : ℝ) ^ N = s at hpowN hnegN ⊢
  generalize q ^ (N * (N + 1) / 2) = C at hC ⊢
  generalize qPochhammer (a⁻¹ * d * q) q N = Pad at hadN_ne ⊢
  generalize qPochhammer (b⁻¹ * d * q) q N = Pbd at hbdN_ne ⊢
  generalize qPochhammer (q ^ N * d * q) q N = PNd at hqNd_ne ⊢
  generalize qPochhammer (d * q) q N = Pdq
  generalize qPochhammer (dt * q) q N = Pdt
  rw [inv_pow]
  field_simp [hadN_ne, hbdN_ne, hqNd_ne, hdt.ne', hC, hpowN]
  rw [hnegN, mul_one]

/-- `q`-Racah stationary probability `\pi(x)`. -/
theorem qRacah_stationaryDist (N : ℕ) {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (hab : a ≤ b) (x : Fin (N + 1)) :
    finStationaryDist N (qRacahB q N a b d) (qRacahD q N a b d) x =
      (qRacahDNorm q N a b d 0) ^ 2 *
        (qPochhammer a q x * qPochhammer b q x * qPochhammer ((q ^ N)⁻¹) q x * qPochhammer d q x /
          (qPochhammer (a⁻¹ * d * q) q x * qPochhammer (b⁻¹ * d * q) q x *
            qPochhammer (q ^ N * d * q) q x * qPochhammer q q x *
            qRacahDTilde q N a b d ^ (x : ℕ)) * ((1 - d * q ^ (2 * (x : ℕ))) / (1 - d))) := by
  rw [finStationaryDist_apply,
    qRacah_finPhi0_sq hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab (Nat.le_of_lt_succ x.isLt),
    qRacah_sum_finPhi0_sq N hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab,
    qRacahDNorm_zero_sq N hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab, div_div_eq_mul_div, mul_comm]; ring

/-- Difference equation for the `q`-Racah eigenpolynomials (`n ≤ N`). -/
theorem qRacah_diff_eq {N : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (_hab : a ≤ b) {n : ℕ} (hn : n ≤ N) (x : ℕ) :
    qRacahB q N a b d x * (qRacahP q N a b d n x - qRacahP q N a b d n (x + 1)) +
      qRacahD q N a b d x * (qRacahP q N a b d n x - qRacahP q N a b d n (x - 1)) =
      qRacahE q N a b d n * qRacahP q N a b d n x := by
  have hb0 := (mul_pos hq0 hd0).trans hqd; have ha1 := qRacah_a_lt_one hq0 hq1 hd1 haN
  have hd_0 := one_sub_mul_pow_ne_zero hd0.le hd1 hq0.le hq1.le (2 * x)
  have hd_m1 : x ≠ 0 → 1 - d * q⁻¹ * q ^ (2 * x) ≠ 0 := fun hx0 ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ,
      show d * q⁻¹ * (q ^ (2 * k + 1) * q) = d * q ^ (2 * k + 1) by field_simp [hq0.ne']]
    exact one_sub_mul_pow_ne_zero hd0.le hd1 hq0.le hq1.le (2 * k + 1)
  have hdt : a * b * (q ^ N)⁻¹ / (d * q) = qRacahDTilde q N a b d := by
    rw [qRacahDTilde_apply]; field_simp [hq0.ne', hd0.ne']
  have hD : qRacahD q N a b d x = -(1 - q ^ x) * (a - d * q ^ x) * (b - d * q ^ x) *
      ((q ^ N)⁻¹ - d * q ^ x) / (d * q * (1 - d * q⁻¹ * q ^ (2 * x)) * (1 - d * q ^ (2 * x))) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [qRacahD_apply, qRacahDTilde_apply, div_eq_mul_inv (d * q ^ (2 * x)) q]
      field_simp [hq0.ne', hd0.ne', ha0.ne', hb0.ne', (pow_pos hq0 N).ne', hd_0, hd_m1 hx0]
  simpa only [hdt, qRacahB_apply, qRacahP_apply, qRacahE_apply, hD] using
    QCalculus.phi43_qRacah_inv_pow_diff_eq hq0.ne' hd0.ne' hn
      (qPochhammer_pos hq1 hq0.le hq1.le N).ne' (qPochhammer_pos ha1 hq0.le hq1.le n).ne'
      (qPochhammer_pos hb1 hq0.le hq1.le n).ne' hd_0
      (one_sub_mul_pow_ne_zero hd0.le hd1 hq0.le hq1.le (2 * x + 1)) hd_m1

/-- Strict monotonicity of the `q`-Racah eigenvalue `\mathcal E(n)`. -/
theorem qRacahE_strictMono {N : ℕ} {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1) (_hab : a ≤ b) :
    StrictMono (qRacahE q N a b d) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hdtq := qRacah_dt_q_lt_one hq0 hd0 ha0 haN hqd hb1
    have hdt0 := qRacah_dt_pos (N := N) hq0 hd0 ha0 hqd
    have h1 := sub_pos.mpr
      (mul_lt_one_of_le (mul_pos hdt0 hq0).le hdtq (pow_le_one₀ hq0.le hq1.le (n := 2 * k)))
    have hdiff : qRacahE q N a b d (k + 1) - qRacahE q N a b d k =
        (1 - q) * (1 - qRacahDTilde q N a b d * q * q ^ (2 * k)) / q ^ (k + 1) := by
      rw [qRacahE_apply, qRacahE_apply, pow_succ q k, two_mul k, pow_add]
      field_simp [hq0.ne', (pow_pos hq0 k).ne']; ring
    linarith [div_pos (mul_pos (sub_pos.mpr hq1) h1) (pow_pos hq0 (k + 1))]

/-- Complete finite BD eigensystem for `q`-Racah (`main.tex:979–1014`, incl. `\tilde d = 1`). -/
theorem qRacah_isFinBDEigensystem (N : ℕ) {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hd0 : 0 < d)
    (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b) (hb1 : b < 1)
    (hab : a ≤ b) : IsFinBDEigensystem N (qRacahB q N a b d) (qRacahD q N a b d)
      (qRacahP q N a b d) (qRacahE q N a b d) (qRacahDNorm q N a b d) := by
  set dt := qRacahDTilde q N a b d
  have hb0 := (mul_pos hq0 hd0).trans hqd; have ha1 := qRacah_a_lt_one hq0 hq1 hd1 haN
  have hdt0 := qRacah_dt_pos (N := N) hq0 hd0 ha0 hqd
  have hdtq := qRacah_dt_q_lt_one hq0 hd0 ha0 haN hqd hb1
  have hdt_pow : ∀ j, 1 ≤ j → 1 - dt * q ^ j ≠ 0 :=
    fun j hj ↦ qRacah_dt_q_pow_ne_zero hq0 hq1 hd0 ha0 haN hqd hb1 hj
  have h1dtq : 1 - dt * q ≠ 0 := by simpa only [pow_one] using hdt_pow 1 le_rfl
  let A : ℕ → ℝ := fun n ↦ if n = 0 then (1 - a) * (1 - b) * (1 - (q ^ N)⁻¹) / (1 - dt * q) else
    (1 - a * q ^ n) * (1 - b * q ^ n) * (1 - (q ^ N)⁻¹ * q ^ n) * (1 - dt * q ^ n) /
      ((1 - dt * q ^ (2 * n)) * (1 - dt * q ^ (2 * n + 1)))
  let C : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (1 - q ^ n) * (a - dt * q ^ n) * (b - dt * q ^ n) *
    ((q ^ N)⁻¹ - dt * q ^ n) / (dt * q * (1 - dt * q⁻¹ * q ^ (2 * n)) * (1 - dt * q ^ (2 * n)))
  have hrec : ∀ n ≤ N, ∀ x ≤ N, qRacahEta q d x * qRacahP q N a b d n x =
      A n * (qRacahP q N a b d (n + 1) x - qRacahP q N a b d n x) +
        C n * (qRacahP q N a b d (n - 1) x - qRacahP q N a b d n x) := fun n _ x hx ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [A, C, ↓reduceIte, zero_mul, add_zero, qRacahP_zero_left]
      rcases eq_or_ne N 0 with rfl | hN0
      · obtain rfl : x = 0 := by omega
        simp [qRacahEta_apply]
      · have hP1 : qRacahP q N a b d 1 x = 1 + (1 - dt * q) * (((q ^ x)⁻¹ - 1) * (1 - d * q ^ x)) /
            ((1 - a) * (1 - b) * (1 - (q ^ N)⁻¹)) := by
          rw [qRacahP_apply, QCalculus.phi43_inv_pow_eq_sum_range hq0.ne' 1, sum_range_succ,
            sum_range_one]
          simp only [qPochhammer_zero, mul_one, div_one, pow_zero, qPochhammer_one, pow_one]
          field_simp [hq0.ne', (sub_pos.mpr hq1).ne', (sub_pos.mpr ha1).ne',
            (sub_pos.mpr hb1).ne', one_sub_inv_pow_ne_zero hq0 hq1 hN0]; ring
        rw [hP1, qRacahEta_apply, add_sub_cancel_left]
        field_simp [(sub_pos.mpr ha1).ne', (sub_pos.mpr hb1).ne',
          one_sub_inv_pow_ne_zero hq0 hq1 hN0, h1dtq,
          sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 hN0).ne, (pow_pos hq0 N).ne']
    · have hdt_eq : a * b * (q ^ N)⁻¹ / (d * q) = dt := by
        dsimp only [dt]; rw [qRacahDTilde_apply]; field_simp [hq0.ne', hd0.ne']
      have hd_1 : n ≠ 0 → 1 - dt * q⁻¹ * q ^ (2 * n) ≠ 0 := fun _ ↦ by
        rw [show q ^ (2 * n) = q * q ^ (2 * n - 1) by
            rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega],
          show dt * q⁻¹ * (q * q ^ (2 * n - 1)) = dt * q ^ (2 * n - 1) by field_simp [hq0.ne']]
        exact hdt_pow (2 * n - 1) (by omega)
      have h := QCalculus.phi43_qRacah_inv_pow_rec_eq (n := n) hq0.ne' ha0.ne' hb0.ne' hd0.ne' hx
        (qPochhammer_pos hq1 hq0.le hq1.le N).ne' (qPochhammer_pos ha1 hq0.le hq1.le x).ne'
        (qPochhammer_pos hb1 hq0.le hq1.le x).ne'
        (by rw [hdt_eq]; exact hdt_pow (2 * n) (by omega))
        (by rw [hdt_eq]; exact hdt_pow (2 * n + 1) (by omega))
        (fun hn ↦ by rw [hdt_eq]; exact hd_1 hn)
      dsimp only at h
      simpa only [A, C, hn0, ↓reduceIte, hdt_eq, qRacahP_apply, qRacahEta_apply] using h.symm
  have hAN : A N = 0 := by by_cases hN : N = 0 <;> simp [A, hN, (pow_pos hq0 _).ne']
  have hA_ne : ∀ k < N, A k ≠ 0 := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_pos.mpr ha1).ne' (sub_pos.mpr hb1).ne')
        (one_sub_inv_pow_ne_zero hq0 hq1 hk.ne')) h1dtq
    · simp only [A, hk0, ↓reduceIte]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (one_sub_mul_pow_ne_zero ha0.le ha1
        hq0.le hq1.le k) (one_sub_mul_pow_ne_zero hb0.le hb1 hq0.le hq1.le k))
        (by linarith [qRacah_inv_qN_gt hq0 hq1 hk])) (hdt_pow k (Nat.one_le_iff_ne_zero.mpr hk0)))
        (mul_ne_zero (hdt_pow (2 * k) (by omega)) (hdt_pow (2 * k + 1) (by omega)))
  have hratio : ∀ k < N, (qRacahDNorm q N a b d (k + 1)) ^ 2 * (C (k + 1) / A k) =
      (qRacahDNorm q N a b d k) ^ 2 := fun k hk ↦ by
    have hdt_eq : a * b * (q ^ N)⁻¹ = d * (dt * q) := by
      dsimp only [dt]; rw [qRacahDTilde_apply]; field_simp [hq0.ne', hd0.ne', (pow_pos hq0 N).ne']
    have hfac : ∀ j, (a - dt * q ^ (j + 1)) * (b - dt * q ^ (j + 1)) *
        ((q ^ N)⁻¹ - dt * q ^ (j + 1)) = (d * (dt * q)) * (1 - a⁻¹ * dt * q ^ (j + 1)) *
        (1 - b⁻¹ * dt * q ^ (j + 1)) * (1 - q ^ N * dt * q ^ (j + 1)) := fun j ↦ by
      rw [← hdt_eq]; field_simp [ha0.ne', hb0.ne', (pow_pos hq0 N).ne']
    have ha_inv_ne : ∀ j < N, 1 - a⁻¹ * dt * q ^ (j + 1) ≠ 0 := fun j hj ↦ by
      have := qRacah_a_inv_dt_q_gt hq0 hq1 hd0 ha0 hqd hj
      rw [mul_assoc (a⁻¹ * dt), ← pow_succ'] at this; linarith
    have hb_inv_ne : ∀ j, 1 - b⁻¹ * dt * q ^ (j + 1) ≠ 0 := fun j ↦ by
      rw [pow_succ', ← mul_assoc (b⁻¹ * dt)]
      exact one_sub_mul_pow_ne_zero (by positivity) (qRacah_b_inv_dt_q_lt_one hq0 hd0 haN hqd)
        hq0.le hq1.le j
    have hqN_ne : ∀ j, 1 - q ^ N * dt * q ^ (j + 1) ≠ 0 := fun j ↦ by
      rw [pow_succ', ← mul_assoc (q ^ N * dt)]
      exact one_sub_mul_pow_ne_zero (by positivity)
        (qRacah_qN_dt_q_lt_one hq0 hq1 hd0 ha0 haN hqd hb1) hq0.le hq1.le j
    have hc_ne : ∀ j ≤ N, qPochhammer ((q ^ N)⁻¹) q j ≠ 0 := fun j hj ↦ fun h0 ↦ by
      have := neg_one_pow_mul_qPochhammer_pos (m := j) fun i hi ↦
        qRacah_inv_qN_gt hq0 hq1 (hi.trans_le hj)
      rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    have hadt_ne : ∀ j ≤ N, qPochhammer (a⁻¹ * dt * q) q j ≠ 0 := fun j hj ↦ fun h0 ↦ by
      have := neg_one_pow_mul_qPochhammer_pos (m := j) fun i hi ↦
        qRacah_a_inv_dt_q_gt hq0 hq1 hd0 ha0 hqd (hi.trans_le hj)
      rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    have hdt_ne : dt ≠ 0 := hdt0.ne'
    cases k with
    | zero =>
      have hCA : C 1 / A 0 = (d * (1 - q) * (1 - a⁻¹ * dt * q) * (1 - b⁻¹ * dt * q) *
          (1 - q ^ N * dt * q) / (1 - dt * q ^ 2)) / ((1 - a) * (1 - b) * (1 - (q ^ N)⁻¹)) := by
        dsimp only [A, C]; simp only [one_ne_zero, ↓reduceIte, pow_one, mul_one]
        have hfac0 := hfac 0; simp only [zero_add, pow_one] at hfac0
        rw [show dt * q⁻¹ * q ^ (2 * 1) = dt * q by field_simp [hq0.ne'],
          mul_assoc (1 - q), mul_assoc (1 - q), hfac0]
        rw [show (1 - q) * (d * (dt * q) * (1 - a⁻¹ * dt * q) * (1 - b⁻¹ * dt * q) *
              (1 - q ^ N * dt * q)) / (dt * q * (1 - dt * q) * (1 - dt * q ^ 2)) =
            (d * (1 - q) * (1 - a⁻¹ * dt * q) * (1 - b⁻¹ * dt * q) * (1 - q ^ N * dt * q) /
              (1 - dt * q ^ 2)) / (1 - dt * q) by
            field_simp [hdt_ne, hq0.ne', h1dtq, hdt_pow 2 (by omega)]]
        exact div_div_div_cancel_right₀ h1dtq _ _
      rw [show (0 + 1 : ℕ) = 1 by rfl,
        qRacahDNorm_sq hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab (by omega : 1 ≤ N),
        qRacahDNorm_zero_sq N hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab, hCA]
      dsimp only
      rw [show qRacahDTilde q N a b d = dt from rfl]
      simp only [ite_eq_right Nat.one_ne_zero, qPochhammer_one, qPochhammer_zero, one_mul, pow_one,
        Nat.sub_self, show 2 * 1 = 2 by rfl]
      generalize (-1 : ℝ) ^ N * (qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
          qPochhammer (q ^ N * d * q) q N) * dt ^ N * q ^ (N * (N + 1) / 2) /
        (qPochhammer (dt * q) q N * qPochhammer (d * q) q (2 * N)) = K
      have hcinv := one_sub_inv_pow_ne_zero hq0 hq1 hk.ne'
      have hadt0 := ha_inv_ne 0 hk; simp only [zero_add, pow_one] at hadt0
      have hbdt0 := hb_inv_ne 0; simp only [zero_add, pow_one] at hbdt0
      have hqN0 := hqN_ne 0; simp only [zero_add, pow_one] at hqN0
      have hmain : (1 - a) * (1 - b) * (1 - (q ^ N)⁻¹) * (1 - dt * q ^ 2) /
          ((1 - a⁻¹ * dt * q) * (1 - b⁻¹ * dt * q) * (1 - q ^ N * dt * q) * (1 - q) * d) *
          (d * (1 - q) * (1 - a⁻¹ * dt * q) * (1 - b⁻¹ * dt * q) * (1 - q ^ N * dt * q) /
            (1 - dt * q ^ 2) / ((1 - a) * (1 - b) * (1 - (q ^ N)⁻¹))) = 1 := by
        generalize 1 - (q ^ N)⁻¹ = cinv at hcinv ⊢
        generalize 1 - a⁻¹ * dt * q = uad at hadt0 ⊢
        generalize 1 - b⁻¹ * dt * q = ubd at hbdt0 ⊢
        generalize 1 - q ^ N * dt * q = uNq at hqN0 ⊢
        field_simp [(sub_pos.mpr ha1).ne', (sub_pos.mpr hb1).ne', hcinv, hadt0, hbdt0, hqN0,
          (sub_pos.mpr hq1).ne', hd0.ne', hdt_pow 2 (by omega)]
      rw [mul_right_comm, hmain, one_mul]
    | succ m =>
      have hCA : C (m + 2) / A (m + 1) = (d * (1 - q ^ (m + 2)) * (1 - a⁻¹ * dt * q ^ (m + 2)) *
          (1 - b⁻¹ * dt * q ^ (m + 2)) * (1 - q ^ N * dt * q ^ (m + 2)) *
          (1 - dt * q ^ (2 * m + 2))) / ((1 - dt * q ^ (2 * m + 4)) * (1 - a * q ^ (m + 1)) *
          (1 - b * q ^ (m + 1)) * (1 - (q ^ N)⁻¹ * q ^ (m + 1)) * (1 - dt * q ^ (m + 1))) := by
        dsimp only [A, C]; simp only [show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, ↓reduceIte]
        have hfacm := hfac (m + 1); rw [show m + 1 + 1 = m + 2 by omega] at hfacm
        rw [show 2 * (m + 2) = (2 * m + 3) + 1 by omega, show dt * q⁻¹ * q ^ (2 * m + 3 + 1) =
            dt * q ^ (2 * m + 3) by rw [pow_succ]; field_simp [hq0.ne'],
          show 2 * m + 3 + 1 = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
          show 2 * m + 2 + 1 = 2 * m + 3 by omega,
          mul_assoc (1 - q ^ (m + 2)), mul_assoc (1 - q ^ (m + 2)), hfacm]
        have hcinv : 1 - (q ^ N)⁻¹ * q ^ (m + 1) ≠ 0 := by linarith [qRacah_inv_qN_gt hq0 hq1 hk]
        have hb1m := one_sub_mul_pow_ne_zero hb0.le hb1 hq0.le hq1.le (m + 1)
        generalize 1 - (q ^ N)⁻¹ * q ^ (m + 1) = ucinv at hcinv ⊢
        generalize 1 - b * q ^ (m + 1) = ub at hb1m ⊢
        generalize 1 - a⁻¹ * dt * q ^ (m + 2) = uadt
        generalize 1 - b⁻¹ * dt * q ^ (m + 2) = ubdt
        field_simp [hdt_ne, hq0.ne', hdt_pow (2 * m + 3) (by omega),
          hdt_pow (2 * m + 4) (by omega), hdt_pow (2 * m + 2) (by omega),
          one_sub_mul_pow_ne_zero ha0.le ha1 hq0.le hq1.le (m + 1), hb1m,
          hcinv, hdt_pow (m + 1) (by omega)]
      rw [show m + 1 + 1 = m + 2 by omega,
        qRacahDNorm_sq hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab (by omega : m + 2 ≤ N),
        qRacahDNorm_sq hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab hk.le, hCA]
      dsimp only
      rw [show qRacahDTilde q N a b d = dt from rfl,
        qPochhammer_succ a q (m + 1), qPochhammer_succ b q (m + 1),
        qPochhammer_succ ((q ^ N)⁻¹) q (m + 1), qPochhammer_succ (a⁻¹ * dt * q) q (m + 1),
        qPochhammer_succ (b⁻¹ * dt * q) q (m + 1), qPochhammer_succ (q ^ N * dt * q) q (m + 1),
        qPochhammer_succ q q (m + 1), pow_succ d (m + 1),
        show a⁻¹ * dt * q * q ^ (m + 1) = a⁻¹ * dt * q ^ (m + 2) by rw [mul_assoc, ← pow_succ'],
        show b⁻¹ * dt * q * q ^ (m + 1) = b⁻¹ * dt * q ^ (m + 2) by rw [mul_assoc, ← pow_succ'],
        show q ^ N * dt * q * q ^ (m + 1) = q ^ N * dt * q ^ (m + 2) by rw [mul_assoc, ← pow_succ'],
        show 1 - q * q ^ (m + 1) = 1 - q ^ (m + 2) by rw [← pow_succ']]
      simp only [show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, ↓reduceIte,
        show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel,
        show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
        qPochhammer_succ (dt * q) q m,
        show dt * q * q ^ m = dt * q ^ (m + 1) by rw [mul_assoc, ← pow_succ']]
      generalize (-1 : ℝ) ^ N * (qPochhammer (a⁻¹ * d * q) q N * qPochhammer (b⁻¹ * d * q) q N *
          qPochhammer (q ^ N * d * q) q N) * dt ^ N * q ^ (N * (N + 1) / 2) /
        (qPochhammer (dt * q) q N * qPochhammer (d * q) q (2 * N)) = K
      rw [mul_right_comm]; congr 1
      have hPa := (qPochhammer_pos ha1 hq0.le hq1.le (m + 1)).ne'
      have hPb := (qPochhammer_pos hb1 hq0.le hq1.le (m + 1)).ne'
      have hPdt := (qPochhammer_pos hdtq hq0.le hq1.le m).ne'
      have hPbdt :=
        (qPochhammer_pos (qRacah_b_inv_dt_q_lt_one hq0 hd0 haN hqd) hq0.le hq1.le (m + 1)).ne'
      have hPNdt := (qPochhammer_pos (qRacah_qN_dt_q_lt_one hq0 hq1 hd0 ha0 haN hqd hb1)
        hq0.le hq1.le (m + 1)).ne'
      have hPq := (qPochhammer_pos hq1 hq0.le hq1.le (m + 1)).ne'
      have hPc := hc_ne (m + 1) hk.le
      have hPadt := hadt_ne (m + 1) hk.le
      have hcinv : 1 - (q ^ N)⁻¹ * q ^ (m + 1) ≠ 0 := by linarith [qRacah_inv_qN_gt hq0 hq1 hk]
      have hadtm := ha_inv_ne (m + 1) hk; simp only [Nat.add_assoc] at hadtm
      have hbdtm := hb_inv_ne (m + 1); simp only [Nat.add_assoc] at hbdtm
      have hqNdtm := hqN_ne (m + 1); simp only [Nat.add_assoc] at hqNdtm
      have hb1m := one_sub_mul_pow_ne_zero hb0.le hb1 hq0.le hq1.le (m + 1)
      have hdtm1 := hdt_pow (m + 1) (by omega)
      generalize qPochhammer a q (m + 1) = Pa at hPa ⊢
      generalize qPochhammer b q (m + 1) = Pb at hPb ⊢
      generalize qPochhammer ((q ^ N)⁻¹) q (m + 1) = Pc at hPc ⊢
      generalize qPochhammer (dt * q) q m = Pdt at hPdt ⊢
      generalize qPochhammer (a⁻¹ * dt * q) q (m + 1) = Padt at hPadt ⊢
      generalize qPochhammer (b⁻¹ * dt * q) q (m + 1) = Pbdt at hPbdt ⊢
      generalize qPochhammer (q ^ N * dt * q) q (m + 1) = PNdt at hPNdt ⊢
      generalize qPochhammer q q (m + 1) = Pq at hPq ⊢
      generalize 1 - (q ^ N)⁻¹ * q ^ (m + 1) = ucinv at hcinv ⊢
      generalize 1 - b * q ^ (m + 1) = ub at hb1m ⊢
      generalize 1 - dt * q ^ (m + 1) = udtm at hdtm1 ⊢
      generalize 1 - a⁻¹ * dt * q ^ (m + 2) = uadt at hadtm ⊢
      generalize 1 - b⁻¹ * dt * q ^ (m + 2) = ubdt at hbdtm ⊢
      generalize 1 - q ^ N * dt * q ^ (m + 2) = uNdt at hqNdtm ⊢
      field_simp [hPa, hPb, hPc, hPdt, hPadt, hPbdt, hPNdt, hPq, (pow_pos hd0 (m + 1)).ne',
        hd0.ne', hdt_pow (2 * m + 4) (by omega), hdtm1,
        one_sub_mul_pow_ne_zero ha0.le ha1 hq0.le hq1.le (m + 1), hb1m, hcinv,
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega : m + 2 ≠ 0))).ne',
        hadtm, hbdtm, hqNdtm]
  refine finBD_exactSolvable_of_threeTerm (η := qRacahEta q d) (A := A) (C := C)
    (qRacah_isFinContBDRates hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab)
    (fun n _ ↦ qRacahP_zero_right q N a b d n)
    (fun n hn x _ ↦ qRacah_diff_eq hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab hn x) hrec hAN hA_ne
    (by simp) (fun _ _ _ _ h ↦
      (qRacahE_strictMono hq0 hq1 hd0 ha0 haN hqd hb1 hab).injective h)
    (fun _ hn ↦ qRacahDNorm_pos hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab hn) ?_ ?_
  · rw [qRacahDNorm_zero_sq N hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab,
      qRacah_sum_finPhi0_sq N hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab]
    dsimp only
    rw [show qRacahDTilde q N a b d = dt from rfl]
    have hPdt := (qPochhammer_pos hdtq hq0.le hq1.le N).ne'
    have hPd2 := (qPochhammer_pos (mul_lt_one_of_le hd0.le hd1 hq1.le) hq0.le hq1.le (2 * N)).ne'
    have hqNdq :=
      (qPochhammer_pos (qRacah_qN_d_q_lt_one (N := N) hq0 hq1 hd0 hd1) hq0.le hq1.le N).ne'
    have hbdq := (qPochhammer_pos (qRacah_b_inv_d_q_lt_one hq0 hd0 hqd) hq0.le hq1.le N).ne'
    have hadq : qPochhammer (a⁻¹ * d * q) q N ≠ 0 := fun h0 ↦ by
      have hpos := neg_one_pow_mul_qPochhammer_pos (u := a⁻¹ * d * q) (q := q) (m := N)
        fun i hi ↦ by
          rw [mul_assoc (a⁻¹ * d), ← pow_succ']
          exact qRacah_a_inv_d_pow_gt hq0 hq1 hd0 ha0 haN (by omega)
      rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    generalize qPochhammer (dt * q) q N = Pdt at hPdt ⊢
    generalize qPochhammer (d * q) q (2 * N) = Pd2 at hPd2 ⊢
    generalize qPochhammer (a⁻¹ * d * q) q N = Pad at hadq ⊢
    generalize qPochhammer (b⁻¹ * d * q) q N = Pbd at hbdq ⊢
    generalize qPochhammer (q ^ N * d * q) q N = PNd at hqNdq ⊢
    field_simp [hPdt, hPd2, hadq, hbdq, hqNdq, pow_ne_zero N hdt0.ne',
      (pow_pos hq0 (N * (N + 1) / 2)).ne', pow_ne_zero (a := (-1 : ℝ)) N (by norm_num)]
    exact div_self (pow_ne_zero N hdt0.ne')
  · intro n hn; induction n with | zero => simp | succ k ih =>
      rw [prod_range_succ, ← mul_assoc, mul_right_comm, hratio k (by omega), ih (by omega)]

/-- Continuous-time `q`-Racah IVP, transition kernel, and stationary relaxation. -/
theorem qRacah_contBD_ivp_and_transition (N : ℕ) {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b)
    (hb1 : b < 1) (hab : a ≤ b) (p₀ : Fin (N + 1) → ℝ) :
    let B := qRacahB q N a b d; let D := qRacahD q N a b d; let P := qRacahP q N a b d
    let E := qRacahE q N a b d; let dN := qRacahDNorm q N a b d
    finContBDSol N B D P E dN p₀ 0 = p₀ ∧ (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E dN
      p₀ s x) (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E dN p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P dN p₀ 0 = 1) ∧ (IsFinProbDist p₀ → ∀ x,
        Tendsto (fun t ↦ finContBDSol N B D P E dN p₀ t x) atTop (𝓝 (finStationaryDist N B D x)))
      ∧ (∀ x y, finContBDTransition N B D P E dN 0 x y = if x = y then 1 else 0) ∧ (∀ t x y,
        HasDerivAt (fun s ↦ finContBDTransition N B D P E dN s x y) (((finContBDMatrix N B D).mulVec
          (fun z ↦ finContBDTransition N B D P E dN t z y)) x) t) ∧ ∀ x y, Tendsto
        (fun t ↦ finContBDTransition N B D P E dN t x y) atTop (𝓝 (finStationaryDist N B D x)) :=
  finContBD_ivp_and_transition
    (qRacah_isFinBDEigensystem N hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab) p₀

/-- Discrete-time `q`-Racah `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem qRacah_discreteBD_ivp_and_transition (N : ℕ) {q a b d t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b)
    (hb1 : b < 1) (hab : a ≤ b) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (qRacahB q N a b d x + qRacahD q N a b d x) < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := qRacahB q N a b d; let D := qRacahD q N a b d; let P := qRacahP q N a b d
    let E := qRacahE q N a b d; let dN := qRacahDNorm q N a b d
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    (∀ n : Fin (N + 1), L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P dN 0 x *
      finPhiHat B D P dN n x) = κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P dN 0 x *
        finPhiHat B D P dN n x)) ∧ κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P dN 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P dN p₀ n * (κ n) ^ ℓ * finPhiHat B D P dN n x) ∧ (∀ ℓ x y,
        (L ^ ℓ) x y = finPhiHat B D P dN 0 x * (finPhiHat B D P dN 0 y)⁻¹ * ∑ n : Fin (N + 1),
          (κ n) ^ ℓ * finPhiHat B D P dN n x * finPhiHat B D P dN n y) ∧ (IsFinProbDist p₀ →
        (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧ ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x)
          atTop (𝓝 (finStationaryDist N B D x))) ∧ ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop
        (𝓝 (finStationaryDist N B D x)) :=
  finDiscreteBD_ivp_and_transition
    (qRacah_isFinBDEigensystem N hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab) ht hbdd p₀

/-- Spectral representations for the `q`-Racah process. -/
theorem qRacah_spectral_representations (N : ℕ) {q a b d : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hd0 : 0 < d) (hd1 : d < 1) (ha0 : 0 < a) (haN : a < q ^ N * d) (hqd : q * d < b)
    (hb1 : b < 1) (hab : a ≤ b) (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := qRacahB q N a b d; let D := qRacahD q N a b d; let P := qRacahP q N a b d
    let E := qRacahE q N a b d; let dN := qRacahDNorm q N a b d
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    finSymHamiltonian N B D x y = ∑ n : Fin (N + 1), E n * finPhiHat B D P dN n x *
      finPhiHat B D P dN n y ∧ finContBDMatrix N B D x y = -finPhiHat B D P dN 0 x *
      ∑ n : Fin (N + 1), E n * finPhiHat B D P dN n x * finPhiHat B D P dN n y *
        (finPhiHat B D P dN 0 y)⁻¹ ∧ finContBDMatrix N B D x y = -finStationaryDist N B D x *
      ∑ n : Fin (N + 1), E n * ((dN n) ^ 2 / (dN 0) ^ 2) * P n x * P n y ∧ L x y =
      finPhiHat B D P dN 0 x * ∑ n : Fin (N + 1), κ n * finPhiHat B D P dN n x *
        finPhiHat B D P dN n y * (finPhiHat B D P dN 0 y)⁻¹ ∧ L x y = finStationaryDist N B D x *
      ∑ n : Fin (N + 1), κ n * ((dN n) ^ 2 / (dN 0) ^ 2) * P n x * P n y :=
  finBD_spectral_representations
    (qRacah_isFinBDEigensystem N hq0 hq1 hd0 hd1 ha0 haN hqd hb1 hab) t_S x y

/-- Concrete non-vacuity witnesses for §4.10 (`N = 2, q = 1 / 2, d = 1 / 2, a = 1 / 16, b = 1 / 2`
and the pole-free `\tilde d = 1` witness `N = 1, q = 1 / 2, d = 1 / 4, a = 3 / 32, b = 2 / 3`). -/
theorem qRacah_witness :
    IsFinBDEigensystem 2 (qRacahB (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2))
        (qRacahD (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2)) (qRacahP (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2))
        (qRacahE (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2))
        (qRacahDNorm (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2)) ∧
      finStationaryDist 2 (qRacahB (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2))
        (qRacahD (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2)) = ![4 / 49, 2 / 7, 31 / 49] ∧
      ∑ n : Fin 3, (qRacahDNorm (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2) n) ^ 2 = 1 ∧
      (∀ p₀ : Fin 3 → ℝ, IsFinProbDist p₀ → ∀ x : Fin 3, Tendsto (fun ℓ ↦ ((finDiscreteBDMatrix 2
        (fun z ↦ (1 / 8 : ℝ) * qRacahB (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2) z)
        (fun z ↦ (1 / 8 : ℝ) * qRacahD (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2) z) ^ ℓ).mulVec p₀) x)
        atTop (𝓝 (![4 / 49, 2 / 7, 31 / 49] x))) ∧
      IsFinBDEigensystem 1 (qRacahB (1 / 2) 1 (3 / 32) (2 / 3) (1 / 4))
        (qRacahD (1 / 2) 1 (3 / 32) (2 / 3) (1 / 4)) (qRacahP (1 / 2) 1 (3 / 32) (2 / 3) (1 / 4))
        (qRacahE (1 / 2) 1 (3 / 32) (2 / 3) (1 / 4))
        (qRacahDNorm (1 / 2) 1 (3 / 32) (2 / 3) (1 / 4)) ∧
      (qRacahDNorm (1 / 2) 1 (3 / 32) (2 / 3) (1 / 4) 0) ^ 2 = 13 / 42 := by
  have hSys := qRacah_isFinBDEigensystem 2 (q := 1 / 2) (a := 1 / 16) (b := 1 / 2) (d := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hSys1 := qRacah_isFinBDEigensystem 1 (q := 1 / 2) (a := 3 / 32) (b := 2 / 3) (d := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hstat : finStationaryDist 2 (qRacahB (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2))
      (qRacahD (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2)) = ![4 / 49, 2 / 7, 31 / 49] := by
    ext x; rw [qRacah_stationaryDist 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x,
      qRacahDNorm_zero_sq 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      qRacahDTilde_apply, show (2 * 2 : ℕ) = 2 + 2 by rfl, qPochhammer_add]
    fin_cases x <;> norm_num [qPochhammer_two, qPochhammer_one]
  have hbdd : ∀ x ≤ 2, (1 / 8 : ℝ) * (qRacahB (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2) x +
      qRacahD (1 / 2) 2 (1 / 16) (1 / 2) (1 / 2) x) < 1 := by
    intro x hx; interval_cases x <;> norm_num [qRacahB_apply, qRacahD_apply, qRacahDTilde_apply]
  have hd10 : (qRacahDNorm (1 / 2) 1 (3 / 32) (2 / 3) (1 / 4) 0) ^ 2 = 13 / 42 := by
    rw [qRacahDNorm_zero_sq 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [qRacahDTilde_apply, qPochhammer_two, qPochhammer_one]
  refine ⟨hSys, hstat, hSys.sum_d_sq, fun p₀ hp₀ x ↦ ?_, hSys1, hd10⟩; rw [← hstat]
  exact ((finDiscreteBD_ivp_and_transition hSys (by norm_num) hbdd p₀).2.2.2.2.2.1 hp₀).2 x

end QRacah

end Papers.arxiv_2106_03284
