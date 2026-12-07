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
# Finite Birth-and-Death Processes: Quantum `q`-Krawtchouk and `q`-Hahn

Formalization under standard Lean axioms of quantum `q`-Krawtchouk (`0 < q < 1`, `(q ^ N)⁻¹ < p`)
and `q`-Hahn (`0 < q < 1`, `0 < a, b < 1`) from Ryu Sasaki, *Exactly solvable discrete time birth
and death processes*, `arXiv:2106.03284v1`. Pole-free `qHahnDNorm` removes the `0 / 0` singularity
at `n = 0, a * b = q` and agrees with the standard formula when `a * b ≠ q` (`qHahnDNorm_sq_eq`).
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset TauCeti
open scoped BigOperators Matrix Topology

private lemma qp_two (a q : ℝ) : qPochhammer a q 2 = (1 - a) * (1 - a * q) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, qPochhammer_succ, qPochhammer_one, pow_one]
private lemma qp_sub_succ {N k : ℕ} (hk : k < N) (q : ℝ) :
    qPochhammer q q (N - k) = qPochhammer q q (N - (k + 1)) * (1 - q ^ (N - k)) := by
  rw [show N - k = N - (k + 1) + 1 by omega, qPochhammer_succ, ← pow_succ']
private lemma qp_pos {x q : ℝ} (hx : x < 1) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    0 < qPochhammer x q m := qPochhammer_pos hx hq0.le hq1.le m
private lemma qp_ne {x q : ℝ} (hx : x < 1) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    qPochhammer x q m ≠ 0 := (qp_pos hx hq0 hq1 m).ne'
private lemma mul_lt_one_of_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy1 : y ≤ 1) :
    x * y < 1 := (mul_le_of_le_one_right hx0 hy1).trans_lt hx1
private lemma one_sub_mul_pow_pos {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (j : ℕ) : 0 < 1 - x * q ^ j :=
  sub_pos.mpr (mul_lt_one_of_le hx0 hx1 (pow_le_one₀ hq0 hq1))
private lemma one_sub_mul_pow_ne {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (j : ℕ) : 1 - x * q ^ j ≠ 0 := (one_sub_mul_pow_pos hx0 hx1 hq0 hq1 j).ne'
private lemma one_sub_pow_ne {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : k ≠ 0) :
    1 - q ^ k ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 hk)).ne'
private lemma one_sub_inv_pow_ne {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : N ≠ 0) :
    1 - (q ^ N)⁻¹ ≠ 0 :=
  by linarith [(one_lt_inv₀ (pow_pos hq0 N)).mpr (pow_lt_one₀ hq0.le hq1 hN)]
private lemma one_sub_div_pow_ne {N k : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hk : k < N) :
    1 - q ^ k / q ^ N ≠ 0 :=
  by linarith [(one_lt_div (pow_pos hq0 N)).mpr (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hk)]
private lemma qpow_ne {q : ℝ} (hq : 0 < q) (k : ℕ) : q ^ k ≠ 0 := (pow_pos hq k).ne'
private lemma pow_split {k N : ℕ} (hk : k ≤ N) (q : ℝ) : q ^ N = q ^ k * q ^ (N - k) := by
  rw [← pow_add, Nat.add_sub_cancel' hk]
private lemma qp_mul_inv_pow_div {q b : ℝ} (hq0 : 0 < q) (hb : b ≠ 0) (k : ℕ) :
    qPochhammer (b⁻¹ * q * (q ^ k)⁻¹) q k = (-1 : ℝ) ^ k * (b⁻¹ * q) ^ k *
      (q ^ ((k + 1).choose 2))⁻¹ * qPochhammer b q k := by
  have h := QCalculus.qPochhammer_mul_inv_pow_eq (q := q) (t := b⁻¹ * q) hq0.ne'
    (mul_ne_zero (inv_ne_zero hb) hq0.ne') k
  rwa [show q / (b⁻¹ * q) = b by field_simp [hb, hq0.ne']] at h
private lemma nat_choose_two_add_succ_eq {N x : ℕ} (hx : x ≤ N) :
    x.choose 2 + (N + 1).choose 2 = N * x + (N - x + 1).choose 2 := by
  have h2 k : 2 * (k + 1).choose 2 = (k + 1) * k := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (k + 1) k]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  suffices 2 * (x.choose 2 + (N + 1).choose 2) = 2 * (N * x + (N - x + 1).choose 2) by omega
  rw [Nat.mul_add, Nat.mul_add, h2, h2]
  cases x with | zero => simp | succ _ => rw [h2]; zify [hx]; ring
private lemma sum_qBinom_mul_qp {R : Type*} [CommRing R] (q : R) : ∀ (N : ℕ) (u : R),
    ∑ x ∈ range (N + 1), QAnalogue.qBinom q N x * qPochhammer (u * q ^ x) q (N - x) *
      u ^ x * q ^ (x * (x - 1)) = 1
  | 0, _ => by simp
  | N + 1, u => by
    let T w y := QAnalogue.qBinom q N y * qPochhammer (w * q ^ y) q (N - y) * w ^ y *
      q ^ (y * (y - 1))
    let P y := qPochhammer (u * q ^ (y + 1)) q (N - y) * u ^ (y + 1) * q ^ ((y + 1) * y)
    have hA : (∑ y ∈ range (N + 1), QAnalogue.qBinom q N (y + 1) * P y) +
        qPochhammer u q (N + 1) = (1 - u * q ^ N) * ∑ x ∈ range (N + 1), T u x := by
      rw [sum_range_succ, show QAnalogue.qBinom q N (N + 1) * P N = 0 by simp, add_zero,
        sum_range_succ' (T u) N, mul_add, mul_sum]
      refine congrArg₂ (· + ·) (sum_congr rfl fun y hy ↦ ?_)
        (by simp [T, QAnalogue.qBinom_zero_right, qPochhammer_succ]; ring)
      have := mem_range.mp hy; dsimp [P, T]
      rw [show N - y = N - (y + 1) + 1 by omega, qPochhammer_succ,
        mul_assoc u (q ^ (y + 1)), ← pow_add, show y + 1 + (N - (y + 1)) = N by omega]; ring
    have hB : (∑ y ∈ range (N + 1), q ^ (N - y) * QAnalogue.qBinom q N y * P y) =
        (u * q ^ N) * ∑ y ∈ range (N + 1), T (u * q) y := by
      rw [mul_sum]; refine sum_congr rfl fun y hy ↦ ?_
      have hq : q ^ (N - y) * q ^ ((y + 1) * y) = q ^ N * q ^ y * q ^ (y * (y - 1)) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1
        zify [Nat.le_of_lt_succ (mem_range.mp hy)]; cases y <;> simp; ring
      dsimp [P, T]; rw [pow_succ' q y, ← mul_assoc u q (q ^ y), pow_succ u y, mul_pow]
      linear_combination (QAnalogue.qBinom q N y * qPochhammer (u * q * q ^ y) q (N - y) *
        u ^ y * u) * hq
    rw [sum_range_succ']; simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one,
      QAnalogue.qBinom_zero_right, one_mul, Nat.zero_mul, Nat.add_sub_add_right]
    rw [show (∑ y ∈ range (N + 1), QAnalogue.qBinom q (N + 1) (y + 1) * qPochhammer
        (u * q ^ (y + 1)) q (N - y) * u ^ (y + 1) * q ^ ((y + 1) * y)) =
        ∑ y ∈ range (N + 1), (q ^ (N - y) * QAnalogue.qBinom q N y * P y +
          QAnalogue.qBinom q N (y + 1) * P y) from sum_congr rfl fun y _ ↦ by
        dsimp [P]; rw [QAnalogue.qBinom_succ_succ']; ring,
      sum_add_distrib, add_assoc, hA, hB, sum_qBinom_mul_qp q N u, sum_qBinom_mul_qp q N (u * q)]
    ring

/-! ### 1. Quantum `q`-Krawtchouk -/
section QuantumQKrawtchouk

/-- Quantum `q`-Krawtchouk birth rate `B(x) = p⁻¹ q^x (q^{x - N} - 1)`. -/
noncomputable def quantumQKrawtchoukB (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  p⁻¹ * q ^ x * (q ^ x / q ^ N - 1)
lemma quantumQKrawtchoukB_def (q : ℝ) (N : ℕ) (p : ℝ) :
    quantumQKrawtchoukB q N p = fun x ↦ p⁻¹ * q ^ x * (q ^ x / q ^ N - 1) := by rfl
@[simp, grind =] lemma quantumQKrawtchoukB_apply (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    quantumQKrawtchoukB q N p x = p⁻¹ * q ^ x * (q ^ x / q ^ N - 1) := by rfl
/-- Quantum `q`-Krawtchouk death rate `D(x) = (1 - q^x)(1 - p⁻¹ q^{x - N - 1})`. -/
noncomputable def quantumQKrawtchoukD (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) : ℝ :=
  (1 - q ^ x) * (1 - p⁻¹ * q ^ x / q ^ (N + 1))
lemma quantumQKrawtchoukD_def (q : ℝ) (N : ℕ) (p : ℝ) :
    quantumQKrawtchoukD q N p = fun x ↦ (1 - q ^ x) * (1 - p⁻¹ * q ^ x / q ^ (N + 1)) := by rfl
@[simp, grind =] lemma quantumQKrawtchoukD_apply (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    quantumQKrawtchoukD q N p x = (1 - q ^ x) * (1 - p⁻¹ * q ^ x / q ^ (N + 1)) := by rfl
/-- Quantum `q`-Krawtchouk eigenvalue `\mathcal E(n) = 1 - q^n`. -/
def quantumQKrawtchoukE (q : ℝ) (n : ℕ) : ℝ := 1 - q ^ n
lemma quantumQKrawtchoukE_def (q : ℝ) : quantumQKrawtchoukE q = fun n ↦ 1 - q ^ n := by rfl
@[simp, grind =] lemma quantumQKrawtchoukE_apply (q : ℝ) (n : ℕ) :
    quantumQKrawtchoukE q n = 1 - q ^ n := by rfl
/-- Quantum `q`-Krawtchouk sinusoidal coordinate `\eta(x) = q^{-x} - 1`. -/
noncomputable def quantumQKrawtchoukEta (q : ℝ) (x : ℕ) : ℝ := (q ^ x)⁻¹ - 1
lemma quantumQKrawtchoukEta_def (q : ℝ) :
    quantumQKrawtchoukEta q = fun x ↦ (q ^ x)⁻¹ - 1 := by rfl
@[simp, grind =] lemma quantumQKrawtchoukEta_apply (q : ℝ) (x : ℕ) :
    quantumQKrawtchoukEta q x = (q ^ x)⁻¹ - 1 := by rfl
/-- Quantum `q`-Krawtchouk eigenpolynomial `{}_2\phi_1(q^{-n}, q^{-x}; q^{-N}; q, p q^{n+1})`. -/
noncomputable def quantumQKrawtchoukP (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) ((q ^ N)⁻¹) q (p * q ^ (n + 1))
lemma quantumQKrawtchoukP_def (q : ℝ) (N : ℕ) (p : ℝ) : quantumQKrawtchoukP q N p =
    fun n x ↦ QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) ((q ^ N)⁻¹) q (p * q ^ (n + 1)) := by rfl
@[simp, grind =] lemma quantumQKrawtchoukP_apply (q : ℝ) (N : ℕ) (p : ℝ) (n x : ℕ) :
    quantumQKrawtchoukP q N p n x =
      QCalculus.phi21 ((q ^ n)⁻¹) ((q ^ x)⁻¹) ((q ^ N)⁻¹) q (p * q ^ (n + 1)) := by rfl
/-- Quantum `q`-Krawtchouk normalization constant `d_n`. -/
noncomputable def quantumQKrawtchoukDNorm (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) : ℝ := Real.sqrt
  (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) * (p⁻¹ ^ n / q ^ (N * n) /
    qPochhammer (p⁻¹ * (q ^ n)⁻¹) q n) * qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N)
lemma quantumQKrawtchoukDNorm_def (q : ℝ) (N : ℕ) (p : ℝ) : quantumQKrawtchoukDNorm q N p =
    fun n ↦ Real.sqrt (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
      (p⁻¹ ^ n / q ^ (N * n) / qPochhammer (p⁻¹ * (q ^ n)⁻¹) q n) *
      qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N) := by rfl
@[simp, grind =] lemma quantumQKrawtchoukDNorm_apply (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    quantumQKrawtchoukDNorm q N p n = Real.sqrt (qPochhammer q q N / (qPochhammer q q n *
      qPochhammer q q (N - n)) * (p⁻¹ ^ n / q ^ (N * n) / qPochhammer (p⁻¹ * (q ^ n)⁻¹) q n) *
      qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N) := by rfl
lemma quantumQKrawtchoukP_zero_left (q : ℝ) (N : ℕ) (p : ℝ) (x : ℕ) :
    quantumQKrawtchoukP q N p 0 x = 1 := by simp
lemma quantumQKrawtchoukP_zero_right (q : ℝ) (N : ℕ) (p : ℝ) (n : ℕ) :
    quantumQKrawtchoukP q N p n 0 = 1 := by simp
private lemma inv_mul_inv_pow_lt_one {N k : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) (hk : k ≤ N) : p⁻¹ * (q ^ k)⁻¹ < 1 := by
  have hp0 : 0 < p := (inv_pos.mpr (pow_pos hq0 N)).trans hqp
  exact (mul_lt_mul_of_pos_left (((inv_le_inv₀ (pow_pos hq0 k) (pow_pos hq0 N)).mpr
    (pow_le_pow_of_le_one hq0.le hq1.le hk)).trans_lt hqp) (inv_pos.mpr hp0)).trans_eq
    (inv_mul_cancel₀ hp0.ne')
lemma quantumQKrawtchoukDNorm_pos {N n : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) (hn : n ≤ N) : 0 < quantumQKrawtchoukDNorm q N p n := by
  have h1 := qp_pos hq1 hq0 hq1; have := h1 N; have := h1 n; have := h1 (N - n)
  have := qp_pos (inv_mul_inv_pow_lt_one hq0 hq1 hqp hn) hq0 hq1 n
  have := qp_pos (inv_mul_inv_pow_lt_one hq0 hq1 hqp le_rfl) hq0 hq1 N
  have : 0 < p := (inv_pos.mpr (pow_pos hq0 N)).trans hqp
  rw [quantumQKrawtchoukDNorm_apply]; exact Real.sqrt_pos.mpr (by positivity)
lemma quantumQKrawtchoukDNorm_sq {N n : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) (hn : n ≤ N) : (quantumQKrawtchoukDNorm q N p n) ^ 2 =
      qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) * (p⁻¹ ^ n /
        q ^ (N * n) / qPochhammer (p⁻¹ * (q ^ n)⁻¹) q n) * qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := by
  have h := quantumQKrawtchoukDNorm_pos hq0 hq1 hqp hn
  rw [quantumQKrawtchoukDNorm_apply] at h ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp h).le
lemma quantumQKrawtchoukDNorm_zero_sq (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) :
    (quantumQKrawtchoukDNorm q N p 0) ^ 2 = qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := by
  rw [quantumQKrawtchoukDNorm_sq hq0 hq1 hqp (Nat.zero_le N)]; simp [qp_ne hq1 hq0 hq1 N]

/-- Admissibility of quantum `q`-Krawtchouk rates on `{0, ..., N}`. -/
theorem quantumQKrawtchouk_isFinContBDRates {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) :
    IsFinContBDRates N (quantumQKrawtchoukB q N p) (quantumQKrawtchoukD q N p) := by
  have hp0 : 0 < p := (inv_pos.mpr (pow_pos hq0 N)).trans hqp
  refine isFinContBDRates_iff.mpr ⟨by simp, by simp [qpow_ne hq0 N], fun x hx ↦ mul_pos
    (mul_pos (inv_pos.mpr hp0) (pow_pos hq0 x)) (sub_pos.mpr ((one_lt_div (pow_pos hq0 N)).mpr
      (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hx))), fun x hx1 _ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx1
  refine mul_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 y.succ_ne_zero)) (sub_pos.mpr ?_)
  rw [pow_succ', pow_succ', mul_div_assoc, mul_div_mul_left _ _ hq0.ne', inv_mul_lt_iff₀ hp0,
    mul_one, div_eq_mul_inv]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (pow_pos hq0 N).le)
    (pow_le_one₀ hq0.le hq1.le)).trans_lt hqp

/-- Exact quantum `q`-Krawtchouk ground-state weight `\phi_0(x)^2`. -/
theorem quantumQKrawtchouk_finPhi0_sq {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (quantumQKrawtchoukB q N p) (quantumQKrawtchoukD q N p) x) ^ 2 =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        (p⁻¹ ^ x * q ^ (x * (x - 1)) / q ^ (x * N) / qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x) := by
  have hp0 : 0 < p := (inv_pos.mpr (pow_pos hq0 N)).trans hqp
  have huN := inv_mul_inv_pow_lt_one hq0 hq1 hqp le_rfl
  rw [(quantumQKrawtchouk_isFinContBDRates hq0 hq1 hqp).finPhi0_sq hx]
  induction x with | zero => simp [qp_ne hq1 hq0 hq1 N] | succ k ih =>
    have hk : k < N := hx
    rw [prod_range_succ, ih hk.le, quantumQKrawtchoukB_apply, quantumQKrawtchoukD_apply,
      qPochhammer_succ q q k, qp_sub_succ hk q, qPochhammer_succ (p⁻¹ * (q ^ N)⁻¹) q k,
      pow_succ p⁻¹ k, show (k + 1) * N = k * N + N by ring, pow_add q (k * N),
      show (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k by cases k <;> simp; ring,
      pow_add q _ (2 * k), show p⁻¹ * q ^ (k + 1) / q ^ (N + 1) = p⁻¹ * (q ^ N)⁻¹ * q ^ k by
        rw [pow_succ', pow_succ']; field_simp [hq0.ne'], ← pow_succ' q k, pow_split hk.le q,
      show q ^ (2 * k) = q ^ k * q ^ k by rw [two_mul, pow_add],
      show q ^ k / (q ^ k * q ^ (N - k)) - 1 = (1 - q ^ (N - k)) / q ^ (N - k) by
        field_simp [qpow_ne hq0 k, qpow_ne hq0 (N - k)]]
    field_simp [qp_ne hq1 hq0 hq1 k, qp_ne hq1 hq0 hq1 (N - (k + 1)), qp_ne huN hq0 hq1 k,
      one_sub_pow_ne hq0 hq1 k.succ_ne_zero, one_sub_pow_ne hq0 hq1 (by omega : N - k ≠ 0),
      one_sub_mul_pow_ne (by positivity) huN hq0.le hq1.le k, qpow_ne hq0 k, qpow_ne hq0 (N - k),
      qpow_ne hq0 (k * N), hp0.ne']

/-- Quantum `q`-Krawtchouk ground-state total mass `\sum_x \phi_0(x)^2 = (p⁻¹ q⁻ᴺ; q)_N⁻¹`. -/
theorem quantumQKrawtchouk_sum_finPhi0_sq (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) : (∑ x : Fin (N + 1), (finPhi0 (quantumQKrawtchoukB q N p)
      (quantumQKrawtchoukD q N p) x) ^ 2) = (qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N)⁻¹ := by
  have huN := inv_mul_inv_pow_lt_one hq0 hq1 hqp le_rfl; refine eq_inv_of_mul_eq_one_left ?_
  rw [sum_mul, Fin.sum_univ_eq_sum_range (fun x ↦ (finPhi0 (quantumQKrawtchoukB q N p)
    (quantumQKrawtchoukD q N p) x) ^ 2 * qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N)]
  refine (sum_congr rfl fun x hx ↦ ?_).trans (sum_qBinom_mul_qp q N (p⁻¹ * (q ^ N)⁻¹))
  have hxN := Nat.le_of_lt_succ (mem_range.mp hx)
  rw [quantumQKrawtchouk_finPhi0_sq hq0 hq1 hqp hxN,
    ← QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0.le])
      hxN, show qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N = qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x *
      qPochhammer (p⁻¹ * (q ^ N)⁻¹ * q ^ x) q (N - x) by
      rw [← qPochhammer_add, Nat.add_sub_of_le hxN], mul_assoc (QAnalogue.qBinom q N x),
    ← mul_assoc _ (qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x), div_mul_cancel₀ _ (qp_ne huN hq0 hq1 x),
    show p⁻¹ ^ x * q ^ (x * (x - 1)) / q ^ (x * N) = (p⁻¹ * (q ^ N)⁻¹) ^ x * q ^ (x * (x - 1)) by
      rw [mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm N x]; field_simp [qpow_ne hq0 (x * N)]]
  ring

/-- Quantum `q`-Krawtchouk stationary probability `\pi(x)`. -/
theorem quantumQKrawtchouk_stationaryDist (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) (x : Fin (N + 1)) :
    finStationaryDist N (quantumQKrawtchoukB q N p) (quantumQKrawtchoukD q N p) x =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        (p⁻¹ ^ (x : ℕ) * q ^ ((x : ℕ) * ((x : ℕ) - 1)) / q ^ ((x : ℕ) * N) /
          qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x) * qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := by
  rw [finStationaryDist_apply, quantumQKrawtchouk_sum_finPhi0_sq N hq0 hq1 hqp,
    quantumQKrawtchouk_finPhi0_sq hq0 hq1 hqp (Nat.le_of_lt_succ x.isLt), div_inv_eq_mul]

/-- Difference equation for the quantum `q`-Krawtchouk eigenpolynomials (`n ≤ N`). -/
theorem quantumQKrawtchouk_diff_eq {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) {n : ℕ} (hn : n ≤ N) (x : ℕ) :
    quantumQKrawtchoukB q N p x * (quantumQKrawtchoukP q N p n x -
        quantumQKrawtchoukP q N p n (x + 1)) + quantumQKrawtchoukD q N p x *
        (quantumQKrawtchoukP q N p n x - quantumQKrawtchoukP q N p n (x - 1)) =
      quantumQKrawtchoukE q n * quantumQKrawtchoukP q N p n x := by
  simpa only [quantumQKrawtchoukB_apply, quantumQKrawtchoukD_apply, quantumQKrawtchoukP_apply,
    quantumQKrawtchoukE_apply] using QCalculus.phi21_quantumQKrawtchouk_diff_eq hq0.ne'
    ((inv_pos.mpr (pow_pos hq0 N)).trans hqp).ne' hn (qp_ne hq1 hq0 hq1 N) x

/-- Three-term recurrence in `n` for quantum `q`-Krawtchouk (`n ≤ N`, `x ≤ N`). -/
theorem quantumQKrawtchouk_rec_eq {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) {n x : ℕ} (hn : n ≤ N) (hx : x ≤ N) :
    let A := (1 - q ^ n / q ^ N) / (p * q ^ (2 * n + 1))
    let C := (1 - q ^ n) * (1 - p * q ^ n) / (p * q ^ (2 * n))
    quantumQKrawtchoukEta q x * quantumQKrawtchoukP q N p n x =
      A * (quantumQKrawtchoukP q N p (n + 1) x - quantumQKrawtchoukP q N p n x) +
        C * (quantumQKrawtchoukP q N p (n - 1) x - quantumQKrawtchoukP q N p n x) :=
  (QCalculus.phi21_quantumQKrawtchouk_rec_eq hq0.ne'
    ((inv_pos.mpr (pow_pos hq0 N)).trans hqp).ne' hn (Or.inr hx) (qp_ne hq1 hq0 hq1 N)).symm

/-- Complete finite BD eigensystem for quantum `q`-Krawtchouk (`0 < q < 1`, `(q ^ N)⁻¹ < p`). -/
theorem quantumQKrawtchouk_isFinBDEigensystem (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) :
    IsFinBDEigensystem N (quantumQKrawtchoukB q N p) (quantumQKrawtchoukD q N p)
      (quantumQKrawtchoukP q N p) (quantumQKrawtchoukE q) (quantumQKrawtchoukDNorm q N p) := by
  have hp0 : 0 < p := (inv_pos.mpr (pow_pos hq0 N)).trans hqp
  let A n := (1 - q ^ n / q ^ N) / (p * q ^ (2 * n + 1))
  let C n := (1 - q ^ n) * (1 - p * q ^ n) / (p * q ^ (2 * n))
  have hratio k (hk : k < N) : (quantumQKrawtchoukDNorm q N p (k + 1)) ^ 2 * (C (k + 1) / A k) =
      (quantumQKrawtchoukDNorm q N p k) ^ 2 := by
    set w := 1 - p⁻¹ * (q ^ (k + 1))⁻¹
    have hw : w ≠ 0 := sub_ne_zero.mpr (inv_mul_inv_pow_lt_one hq0 hq1 hqp hk).ne'
    dsimp only [A, C]; rw [quantumQKrawtchoukDNorm_sq hq0 hq1 hqp hk,
      quantumQKrawtchoukDNorm_sq hq0 hq1 hqp hk.le, qPochhammer_succ q q k, ← pow_succ' q k,
      pow_succ p⁻¹ k, qp_sub_succ hk q, show q ^ (N * (k + 1)) = q ^ (N * k) * (q ^ k *
        q ^ (N - k)) by rw [mul_add, mul_one, pow_add, pow_split hk.le q],
      show qPochhammer (p⁻¹ * (q ^ (k + 1))⁻¹) q (k + 1) = w * qPochhammer (p⁻¹ * (q ^ k)⁻¹) q k
        by rw [qPochhammer_succ_left]; congr 2; rw [pow_succ]; field_simp [hq0.ne'],
      show 1 - p * q ^ (k + 1) = -(p * q ^ k * q) * w by
        dsimp only [w]; rw [pow_succ q k]; field_simp [hp0.ne', qpow_ne hq0 k, hq0.ne']; ring,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ q (2 * k + 1),
      show 1 - q ^ k / q ^ N = -(1 - q ^ (N - k)) / q ^ (N - k) by
        rw [pow_split hk.le q]; field_simp [qpow_ne hq0 k, qpow_ne hq0 (N - k)]; ring]
    field_simp [qp_ne hq1 hq0 hq1 k, qp_ne hq1 hq0 hq1 (N - (k + 1)), qp_ne
      (inv_mul_inv_pow_lt_one hq0 hq1 hqp le_rfl) hq0 hq1 N, qp_ne (inv_mul_inv_pow_lt_one hq0
      hq1 hqp hk.le) hq0 hq1 k, hw, one_sub_pow_ne hq0 hq1 k.succ_ne_zero, one_sub_pow_ne hq0 hq1
      (by omega : N - k ≠ 0), qpow_ne hq0 k, qpow_ne hq0 (N - k), qpow_ne hq0 (N * k),
      qpow_ne hq0 (2 * k + 1), hp0.ne', hq0.ne']
  refine finBD_exactSolvable_of_threeTerm (η := quantumQKrawtchoukEta q) (A := A) (C := C)
    (quantumQKrawtchouk_isFinContBDRates hq0 hq1 hqp) (fun _ _ ↦ by simp)
    (fun n hn x _ ↦ quantumQKrawtchouk_diff_eq hq0 hq1 hqp hn x)
    (fun n hn x hx ↦ quantumQKrawtchouk_rec_eq hq0 hq1 hqp hn hx) (by simp [A, qpow_ne hq0 N])
    (fun k hk ↦ div_ne_zero (one_sub_div_pow_ne hq0 hq1 hk) (by positivity)) (by simp)
    (StrictMono.injective (f := quantumQKrawtchoukE q) fun _ _ h ↦ sub_lt_sub_left
      (pow_lt_pow_right_of_lt_one₀ hq0 hq1 h) 1).injOn
    (fun _ hn ↦ quantumQKrawtchoukDNorm_pos hq0 hq1 hqp hn) (by
      rw [quantumQKrawtchoukDNorm_zero_sq N hq0 hq1 hqp,
        quantumQKrawtchouk_sum_finPhi0_sq N hq0 hq1 hqp]
      exact mul_inv_cancel₀ (qp_ne (inv_mul_inv_pow_lt_one hq0 hq1 hqp le_rfl) hq0 hq1 N))
    fun n hn ↦ by induction n with | zero => simp | succ k ih =>
      rw [prod_range_succ, ← mul_assoc, mul_right_comm, hratio k (by omega), ih (by omega)]

/-- Continuous-time quantum `q`-Krawtchouk IVP, transition kernel, and stationary relaxation. -/
theorem quantumQKrawtchouk_contBD_ivp_and_transition (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) (p₀ : Fin (N + 1) → ℝ) :
    let B := quantumQKrawtchoukB q N p; let D := quantumQKrawtchoukD q N p
    let P := quantumQKrawtchoukP q N p; let E := quantumQKrawtchoukE q
    let d := quantumQKrawtchoukDNorm q N p
    finContBDSol N B D P E d p₀ 0 = p₀ ∧ (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E d
      p₀ s x) (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧ (IsFinProbDist p₀ → ∀ x,
      Tendsto (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop (𝓝 (finStationaryDist N B D x))) ∧
      (∀ x y, finContBDTransition N B D P E d 0 x y = if x = y then 1 else 0) ∧ (∀ t x y,
      HasDerivAt (fun s ↦ finContBDTransition N B D P E d s x y) (((finContBDMatrix N B D).mulVec
      (fun z ↦ finContBDTransition N B D P E d t z y)) x) t) ∧ ∀ x y, Tendsto (fun t ↦
      finContBDTransition N B D P E d t x y) atTop (𝓝 (finStationaryDist N B D x)) :=
  finContBD_ivp_and_transition (quantumQKrawtchouk_isFinBDEigensystem N hq0 hq1 hqp) p₀

/-- Discrete-time quantum `q`-Krawtchouk `ℓ`-step IVP, transition matrix, and relaxation. -/
theorem quantumQKrawtchouk_discreteBD_ivp_and_transition (N : ℕ) {q p t_S : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hqp : (q ^ N)⁻¹ < p) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (quantumQKrawtchoukB q N p x + quantumQKrawtchoukD q N p x) < 1)
    (p₀ : Fin (N + 1) → ℝ) :
    let B := quantumQKrawtchoukB q N p; let D := quantumQKrawtchoukD q N p
    let P := quantumQKrawtchoukP q N p; let E := quantumQKrawtchoukE q
    let d := quantumQKrawtchoukDNorm q N p; let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    (∀ n : Fin (N + 1), L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D
      P d n x) = κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧ (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x =
      finPhiHat B D P d 0 x * ∑ n : Fin (N + 1), finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ *
      finPhiHat B D P d n x) ∧ (∀ ℓ x y, (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d
      0 y)⁻¹ * ∑ n : Fin (N + 1), (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧
      (IsFinProbDist p₀ → (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧ ∀ x, Tendsto (fun ℓ ↦
      ((L ^ ℓ).mulVec p₀) x) atTop (𝓝 (finStationaryDist N B D x))) ∧ ∀ x y, Tendsto (fun ℓ ↦
      (L ^ ℓ) x y) atTop (𝓝 (finStationaryDist N B D x)) :=
  finDiscreteBD_ivp_and_transition (quantumQKrawtchouk_isFinBDEigensystem N hq0 hq1 hqp)
    ht hbdd p₀

/-- Spectral representations for the quantum `q`-Krawtchouk process. -/
theorem quantumQKrawtchouk_spectral_representations (N : ℕ) {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : (q ^ N)⁻¹ < p) (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := quantumQKrawtchoukB q N p; let D := quantumQKrawtchoukD q N p
    let P := quantumQKrawtchoukP q N p; let E := quantumQKrawtchoukE q
    let d := quantumQKrawtchoukDNorm q N p; let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    finSymHamiltonian N B D x y = ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x * finPhiHat B D P
      d n y ∧ finContBDMatrix N B D x y = -finPhiHat B D P d 0 x * ∑ n : Fin (N + 1), E n *
      finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
      finContBDMatrix N B D x y = -finStationaryDist N B D x * ∑ n : Fin (N + 1), E n * ((d n) ^ 2
      / (d 0) ^ 2) * P n x * P n y ∧ L x y = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1), κ n *
      finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧ L x y =
      finStationaryDist N B D x * ∑ n : Fin (N + 1), κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x *
      P n y :=
  finBD_spectral_representations (quantumQKrawtchouk_isFinBDEigensystem N hq0 hq1 hqp) t_S x y

/-- Concrete non-vacuity witness for quantum `q`-Krawtchouk (`N = 2`, `q = 1 / 2`, `p = 5`). -/
theorem quantumQKrawtchouk_witness :
    IsFinBDEigensystem 2 (quantumQKrawtchoukB (1 / 2) 2 5) (quantumQKrawtchoukD (1 / 2) 2 5)
        (quantumQKrawtchoukP (1 / 2) 2 5) (quantumQKrawtchoukE (1 / 2))
        (quantumQKrawtchoukDNorm (1 / 2) 2 5) ∧
      finStationaryDist 2 (quantumQKrawtchoukB (1 / 2) 2 5) (quantumQKrawtchoukD (1 / 2) 2 5) =
        ![3 / 25, 18 / 25, 4 / 25] ∧ quantumQKrawtchoukP (1 / 2) 2 5 1 1 = 1 / 6 ∧
      ∑ n : Fin 3, (quantumQKrawtchoukDNorm (1 / 2) 2 5 n) ^ 2 = 1 ∧
      ∀ p₀ : Fin 3 → ℝ, IsFinProbDist p₀ → ∀ x : Fin 3, Tendsto (fun ℓ ↦ ((finDiscreteBDMatrix 2
        (fun z ↦ (1 / 4 : ℝ) * quantumQKrawtchoukB (1 / 2) 2 5 z)
        (fun z ↦ (1 / 4 : ℝ) * quantumQKrawtchoukD (1 / 2) 2 5 z) ^ ℓ).mulVec p₀) x)
        atTop (𝓝 (![3 / 25, 18 / 25, 4 / 25] x)) := by
  have hS := quantumQKrawtchouk_isFinBDEigensystem 2 (q := 1 / 2) (p := 5) (by norm_num)
    (by norm_num) (by norm_num)
  have hst : finStationaryDist 2 (quantumQKrawtchoukB (1 / 2) 2 5)
      (quantumQKrawtchoukD (1 / 2) 2 5) = ![3 / 25, 18 / 25, 4 / 25] := by
    ext x; rw [quantumQKrawtchouk_stationaryDist 2 (by norm_num) (by norm_num) (by norm_num) x]
    fin_cases x <;> norm_num [qp_two, qPochhammer_one]
  refine ⟨hS, hst, ?_, hS.sum_d_sq, fun p₀ hp₀ x ↦ ?_⟩
  · rw [quantumQKrawtchoukP_apply, QCalculus.phi21_inv_pow_eq_sum_range (by norm_num) 1,
      sum_range_succ, sum_range_one]; norm_num [qPochhammer_one]
  · rw [← hst]; exact ((finDiscreteBD_ivp_and_transition hS (t_S := 1 / 4) (by norm_num)
      (fun z hz ↦ by interval_cases z <;> norm_num) p₀).2.2.2.2.2.1 hp₀).2 x

end QuantumQKrawtchouk

/-! ### 2. `q`-Hahn -/
section QHahn

/-- `q`-Hahn birth rate `B(x) = (1 - a q^x)(q^{x - N} - 1)`. -/
noncomputable def qHahnB (q : ℝ) (N : ℕ) (a : ℝ) (x : ℕ) : ℝ :=
  (1 - a * q ^ x) * (q ^ x / q ^ N - 1)
lemma qHahnB_def (q : ℝ) (N : ℕ) (a : ℝ) :
    qHahnB q N a = fun x ↦ (1 - a * q ^ x) * (q ^ x / q ^ N - 1) := by rfl
@[simp, grind =] lemma qHahnB_apply (q : ℝ) (N : ℕ) (a : ℝ) (x : ℕ) :
    qHahnB q N a x = (1 - a * q ^ x) * (q ^ x / q ^ N - 1) := by rfl
/-- `q`-Hahn death rate `D(x) = a q⁻¹ (1 - q^x)(q^{x - N} - b)`. -/
noncomputable def qHahnD (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  a * q⁻¹ * (1 - q ^ x) * (q ^ x / q ^ N - b)
lemma qHahnD_def (q : ℝ) (N : ℕ) (a b : ℝ) :
    qHahnD q N a b = fun x ↦ a * q⁻¹ * (1 - q ^ x) * (q ^ x / q ^ N - b) := by rfl
@[simp, grind =] lemma qHahnD_apply (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) :
    qHahnD q N a b x = a * q⁻¹ * (1 - q ^ x) * (q ^ x / q ^ N - b) := by rfl
/-- `q`-Hahn eigenvalue `\mathcal E(n) = (q^{-n} - 1)(1 - a b q^{n - 1})`. -/
noncomputable def qHahnE (q a b : ℝ) (n : ℕ) : ℝ := ((q ^ n)⁻¹ - 1) * (1 - a * b * q ^ n / q)
lemma qHahnE_def (q a b : ℝ) :
    qHahnE q a b = fun n ↦ ((q ^ n)⁻¹ - 1) * (1 - a * b * q ^ n / q) := by rfl
@[simp, grind =] lemma qHahnE_apply (q a b : ℝ) (n : ℕ) :
    qHahnE q a b n = ((q ^ n)⁻¹ - 1) * (1 - a * b * q ^ n / q) := by rfl
/-- `q`-Hahn sinusoidal coordinate `\eta(x) = q^{-x} - 1`. -/
noncomputable def qHahnEta (q : ℝ) (x : ℕ) : ℝ := (q ^ x)⁻¹ - 1
lemma qHahnEta_def (q : ℝ) : qHahnEta q = fun x ↦ (q ^ x)⁻¹ - 1 := by rfl
@[simp, grind =] lemma qHahnEta_apply (q : ℝ) (x : ℕ) : qHahnEta q x = (q ^ x)⁻¹ - 1 := by rfl
/-- `q`-Hahn eigenpolynomial `{}_3\phi_2(q^{-n}, a b q^{n-1}, q^{-x}; a, q^{-N}; q, q)`. -/
noncomputable def qHahnP (q : ℝ) (N : ℕ) (a b : ℝ) (n x : ℕ) : ℝ :=
  QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ n / q) ((q ^ x)⁻¹) a ((q ^ N)⁻¹) q q
lemma qHahnP_def (q : ℝ) (N : ℕ) (a b : ℝ) : qHahnP q N a b = fun n x ↦
    QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ n / q) ((q ^ x)⁻¹) a ((q ^ N)⁻¹) q q := by rfl
@[simp, grind =] lemma qHahnP_apply (q : ℝ) (N : ℕ) (a b : ℝ) (n x : ℕ) : qHahnP q N a b n x =
    QCalculus.phi32 ((q ^ n)⁻¹) (a * b * q ^ n / q) ((q ^ x)⁻¹) a ((q ^ N)⁻¹) q q := by rfl
/-- Pole-free `q`-Hahn normalization constant `d_n` valid for all `0 < a, b < 1`. -/
noncomputable def qHahnDNorm (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : ℝ := Real.sqrt
  (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) * (qPochhammer a q n *
    (if n = 0 then 1 else qPochhammer (a * b) q (n - 1) * (1 - a * b * q ^ (2 * n - 1))) /
    (qPochhammer (a * b * q ^ N) q n * qPochhammer b q n * a ^ n)) *
    (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N))
lemma qHahnDNorm_def (q : ℝ) (N : ℕ) (a b : ℝ) : qHahnDNorm q N a b = fun n ↦ Real.sqrt (
    qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) * (qPochhammer a q n * (if
    n = 0 then 1 else qPochhammer (a * b) q (n - 1) * (1 - a * b * q ^ (2 * n - 1))) /
    (qPochhammer (a * b * q ^ N) q n * qPochhammer b q n * a ^ n)) * (qPochhammer b q N * a ^ N /
    qPochhammer (a * b) q N)) := by rfl
@[simp, grind =] lemma qHahnDNorm_apply (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : qHahnDNorm q N a b n =
    Real.sqrt (qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) * (qPochhammer
      a q n * (if n = 0 then 1 else qPochhammer (a * b) q (n - 1) * (1 - a * b * q ^ (2 * n - 1)))
      / (qPochhammer (a * b * q ^ N) q n * qPochhammer b q n * a ^ n)) * (qPochhammer b q N *
      a ^ N / qPochhammer (a * b) q N)) := by rfl
lemma qHahnP_zero_left (q : ℝ) (N : ℕ) (a b : ℝ) (x : ℕ) : qHahnP q N a b 0 x = 1 := by simp
lemma qHahnP_zero_right (q : ℝ) (N : ℕ) (a b : ℝ) (n : ℕ) : qHahnP q N a b n 0 = 1 := by simp
lemma qHahnDNorm_pos {N n : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : 0 < qHahnDNorm q N a b n := by
  have hab1 := mul_lt_one_of_le ha0.le ha1 hb1.le
  have h1 := qp_pos hq1 hq0 hq1; have := h1 N; have := h1 n; have := h1 (N - n)
  have := qp_pos ha1 hq0 hq1 n; have := qp_pos hb1 hq0 hq1 n
  have := qp_pos hb1 hq0 hq1 N; have := qp_pos hab1 hq0 hq1 N
  have := qp_pos (mul_lt_one_of_le (by positivity) hab1 (pow_le_one₀ hq0.le hq1.le (n := N)))
    hq0 hq1 n
  have : 0 < if n = 0 then 1 else qPochhammer (a * b) q (n - 1) *
      (1 - a * b * q ^ (2 * n - 1)) := by cases n with | zero => simp | succ k =>
    simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using mul_pos (qp_pos hab1 hq0 hq1 k)
      (one_sub_mul_pow_pos (by positivity) hab1 hq0.le hq1.le (2 * k + 1))
  rw [qHahnDNorm_apply]; exact Real.sqrt_pos.mpr (by positivity)
lemma qHahnDNorm_sq {N n : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : (qHahnDNorm q N a b n) ^ 2 =
      qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) * (qPochhammer a q n *
        (if n = 0 then 1 else qPochhammer (a * b) q (n - 1) * (1 - a * b * q ^ (2 * n - 1))) /
        (qPochhammer (a * b * q ^ N) q n * qPochhammer b q n * a ^ n)) *
        (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N) := by
  have h := qHahnDNorm_pos (N := N) (n := n) hq0 hq1 ha0 ha1 hb0 hb1
  rw [qHahnDNorm_apply] at h ⊢; exact Real.sq_sqrt (Real.sqrt_pos.mp h).le
lemma qHahnDNorm_zero_sq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    (qHahnDNorm q N a b 0) ^ 2 = qPochhammer b q N * a ^ N / qPochhammer (a * b) q N := by
  rw [qHahnDNorm_sq hq0 hq1 ha0 ha1 hb0 hb1]; simp [qp_ne hq1 hq0 hq1 N]

/-- Agreement of `(qHahnDNorm q N a b n)^2` with the standard expression when `a * b ≠ q`. -/
theorem qHahnDNorm_sq_eq {N n : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b ≠ q) : (qHahnDNorm q N a b n) ^ 2 =
      qPochhammer q q N / (qPochhammer q q n * qPochhammer q q (N - n)) *
        (qPochhammer a q n * qPochhammer (a * b * q⁻¹) q n / (qPochhammer (a * b * q ^ N) q n *
          qPochhammer b q n * a ^ n)) * ((1 - a * b * q ^ (2 * (n : ℤ) - 1)) / (1 - a * b * q⁻¹))
        * (qPochhammer b q N * a ^ N / qPochhammer (a * b) q N) := by
  have hne : 1 - a * b * q⁻¹ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hab (by field_simp [hq0.ne'] at h; linarith)
  rw [qHahnDNorm_sq hq0 hq1 ha0 ha1 hb0 hb1]
  cases n with | zero => simp [div_self hne] | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, show 2 * (k + 1) - 1 = 2 * k + 1
      by omega, show 2 * ((k + 1 : ℕ) : ℤ) - 1 = ((2 * k + 1 : ℕ) : ℤ) by omega, zpow_natCast,
      qPochhammer_succ_left (a * b * q⁻¹) q k, show a * b * q⁻¹ * q = a * b by
        field_simp [hq0.ne']]; field_simp [hne]

/-- Admissibility of `q`-Hahn rates on `{0, ..., N}` (`0 < q < 1`, `0 < a, b < 1`). -/
theorem qHahn_isFinContBDRates {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb1 : b < 1) : IsFinContBDRates N (qHahnB q N a) (qHahnD q N a b) :=
  isFinContBDRates_iff.mpr ⟨by simp, by simp [qpow_ne hq0 N], fun x hx ↦ mul_pos
    (one_sub_mul_pow_pos ha0.le ha1 hq0.le hq1.le x)
    (sub_pos.mpr ((one_lt_div (pow_pos hq0 N)).mpr (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hx))),
    fun x _ hxN ↦ by
      have := (one_le_div (pow_pos hq0 N)).mpr (pow_le_pow_of_le_one hq0.le hq1.le hxN)
      exact mul_pos (mul_pos (mul_pos ha0 (inv_pos.mpr hq0))
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))) (by linarith)⟩

/-- Exact `q`-Hahn ground-state weight `\phi_0(x)^2`. -/
theorem qHahn_finPhi0_sq {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 (qHahnB q N a) (qHahnD q N a b) x) ^ 2 = qPochhammer q q N /
      (qPochhammer q q x * qPochhammer q q (N - x)) *
        (qPochhammer a q x * qPochhammer b q (N - x) / (qPochhammer b q N * a ^ x)) := by
  rw [(qHahn_isFinContBDRates hq0 hq1 ha0 ha1 hb1).finPhi0_sq hx]
  induction x with | zero => simp [qp_ne hq1 hq0 hq1 N, qp_ne hb1 hq0 hq1 N] | succ k ih =>
    have hk : k < N := hx
    have hqNk : q ^ (N - k) = q * q ^ (N - (k + 1)) := by
      rw [← pow_succ', show N - (k + 1) + 1 = N - k by omega]
    rw [prod_range_succ, ih hk.le, qHahnB_apply, qHahnD_apply, qPochhammer_succ q q k,
      qPochhammer_succ a q k, pow_succ a k, qp_sub_succ hk q, ← pow_succ' q k,
      show qPochhammer b q (N - k) = qPochhammer b q (N - (k + 1)) * (1 - b * q ^ (N - (k + 1)))
        by rw [show N - k = N - (k + 1) + 1 by omega, qPochhammer_succ],
      show q ^ k / q ^ N - 1 = (1 - q ^ (N - k)) / (q * q ^ (N - (k + 1))) by
        rw [← hqNk, pow_split hk.le q]; field_simp [qpow_ne hq0 k, qpow_ne hq0 (N - k)],
      show q ^ (k + 1) / q ^ N - b = (1 - b * q ^ (N - (k + 1))) / q ^ (N - (k + 1)) by
        rw [pow_succ, pow_split hk.le q, hqNk]
        field_simp [qpow_ne hq0 k, hq0.ne', qpow_ne hq0 (N - (k + 1))]]
    field_simp [qp_ne hq1 hq0 hq1 k, qp_ne hq1 hq0 hq1 (N - (k + 1)), qp_ne hb1 hq0 hq1 N,
      qp_ne hb1 hq0 hq1 (N - (k + 1)), one_sub_pow_ne hq0 hq1 k.succ_ne_zero, one_sub_pow_ne hq0
      hq1 (by omega : N - k ≠ 0), one_sub_mul_pow_ne hb0.le hb1 hq0.le hq1.le (N - (k + 1)),
      ha0.ne', qpow_ne ha0 k, hq0.ne', qpow_ne hq0 (N - (k + 1))]

/-- `q`-Hahn ground-state total mass `\sum_x \phi_0(x)^2 = (a b; q)_N / ((b; q)_N a^N)`. -/
theorem qHahn_sum_finPhi0_sq (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    (∑ x : Fin (N + 1), (finPhi0 (qHahnB q N a) (qHahnD q N a b) x) ^ 2) =
      qPochhammer (a * b) q N / (qPochhammer b q N * a ^ N) := by
  let u := b⁻¹ * q; let c := u * (q ^ N)⁻¹
  let E m := (-1 : ℝ) ^ m * u ^ m * (q ^ ((m + 1).choose 2))⁻¹
  have hcN_eq : qPochhammer c q N = E N * qPochhammer b q N := qp_mul_inv_pow_div hq0 hb0.ne' N
  have hcN_ne : qPochhammer c q N ≠ 0 := by
    dsimp [E, u]; rw [hcN_eq]; exact mul_ne_zero (by positivity) (qp_ne hb1 hq0 hq1 N)
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (finPhi0 (qHahnB q N a) (qHahnD q N a b) x) ^ 2)]
  refine (sum_congr rfl fun x hx ↦ ?_).trans
    ((QCalculus.sum_qChuVandermonde hq0.ne' ha0.ne' (qp_ne hq1 hq0 hq1 N) hcN_ne).trans ?_)
  · have hx := Nat.le_of_lt_succ (mem_range.mp hx)
    have hsp : qPochhammer c q N = qPochhammer c q x * qPochhammer (c * q ^ x) q (N - x) := by
      rw [← qPochhammer_add, Nat.add_sub_of_le hx]
    have hcx_ne : qPochhammer c q x ≠ 0 := left_ne_zero_of_mul (hsp ▸ hcN_ne)
    have hpow (z : ℝ) : z ^ N = z ^ x * z ^ (N - x) := by rw [← pow_add, Nat.add_sub_cancel' hx]
    have hbx : qPochhammer b q (N - x) = (-1 : ℝ) ^ x * q ^ (x.choose 2) * (q ^ (N * x))⁻¹ *
        u ^ x * qPochhammer b q N / qPochhammer c q x := (eq_div_iff hcx_ne).mpr <|
      mul_right_cancel₀ (by dsimp [E]; positivity : E (N - x) ≠ 0) <| by
        rw [mul_right_comm, mul_comm _ (E (N - x)), ← qp_mul_inv_pow_div hq0 hb0.ne' (N - x),
          show b⁻¹ * q * (q ^ (N - x))⁻¹ = c * q ^ x by
            dsimp [c, u]; rw [pow_split hx q]; field_simp [qpow_ne hq0 x, qpow_ne hq0 (N - x)],
          mul_comm _ (qPochhammer c q x), ← hsp, hcN_eq]; dsimp only [E]
        rw [hpow (-1), hpow u, show (q ^ ((N + 1).choose 2))⁻¹ = q ^ (x.choose 2) *
          (q ^ (N * x))⁻¹ * (q ^ ((N - x + 1).choose 2))⁻¹ by
          field_simp [qpow_ne hq0 _, qpow_ne hq0 _, qpow_ne hq0 (N * x)]
          rw [← pow_add, ← pow_add, Nat.add_comm ((N + 1).choose 2),
            nat_choose_two_add_succ_eq hx]]; ring
    rw [qHahn_finPhi0_sq hq0 hq1 ha0 ha1 hb0 hb1 hx, hbx,
      QCalculus.qPochhammer_inv_pow_eq hq0.ne' hx (qp_ne hq1 hq0 hq1 (N - x)),
      show c * q ^ N / a = u / a by dsimp [c]; field_simp [qpow_ne hq0 N], div_pow]
    field_simp [qp_ne hq1 hq0 hq1 x, qp_ne hq1 hq0 hq1 (N - x), hcx_ne, qp_ne hb1 hq0 hq1 N,
      ha0.ne', qpow_ne hq0 (N * x), qpow_ne hq0 x, qpow_ne hq0 N]
  · rw [show c / a = (a * b)⁻¹ * q * (q ^ N)⁻¹ by dsimp [c, u]; ring,
      qp_mul_inv_pow_div hq0 (mul_pos ha0 hb0).ne' N, hcN_eq]; dsimp only [E]
    rw [show ((a * b)⁻¹ * q) ^ N = a⁻¹ ^ N * u ^ N by
      rw [← mul_pow]; congr 1; dsimp [u]; field_simp [ha0.ne', hb0.ne'], inv_pow]
    dsimp only [u]; field_simp [ha0.ne', hb0.ne', hq0.ne',
      qpow_ne hq0 ((N + 1).choose 2), qp_ne hb1 hq0 hq1 N]

/-- `q`-Hahn stationary probability `\pi(x)`. -/
theorem qHahn_stationaryDist (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (x : Fin (N + 1)) :
    finStationaryDist N (qHahnB q N a) (qHahnD q N a b) x =
      qPochhammer q q N / (qPochhammer q q x * qPochhammer q q (N - x)) *
        (qPochhammer a q x * qPochhammer b q (N - x) * a ^ (N - (x : ℕ)) /
          qPochhammer (a * b) q N) := by
  have hx := Nat.le_of_lt_succ x.isLt
  rw [finStationaryDist_apply, qHahn_finPhi0_sq hq0 hq1 ha0 ha1 hb0 hb1 hx,
    qHahn_sum_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1]
  field_simp [qp_ne hq1 hq0 hq1 x, qp_ne hq1 hq0 hq1 (N - x), qp_ne hb1 hq0 hq1 N,
    qp_ne (mul_lt_one_of_le ha0.le ha1 hb1.le) hq0 hq1 N, qpow_ne ha0 x, qpow_ne ha0 N]
  rw [pow_split hx a]; ring

/-- Difference equation for the `q`-Hahn eigenpolynomials (`n ≤ N`). -/
theorem qHahn_diff_eq {N : ℕ} {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha1 : a < 1)
    {n : ℕ} (hn : n ≤ N) (x : ℕ) :
    qHahnB q N a x * (qHahnP q N a b n x - qHahnP q N a b n (x + 1)) +
      qHahnD q N a b x * (qHahnP q N a b n x - qHahnP q N a b n (x - 1)) =
      qHahnE q a b n * qHahnP q N a b n x := by
  simpa only [qHahnB_apply, qHahnD_apply, qHahnP_apply, qHahnE_apply] using
    QCalculus.phi32_qHahn_diff_eq (b := b) hq0.ne' hn (qp_ne hq1 hq0 hq1 N)
      (qp_ne ha1 hq0 hq1 n) x

/-- Strict monotonicity of `\mathcal E(n)` (`0 < q < 1`, `0 < a, b < 1`). -/
theorem qHahnE_strictMono {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : StrictMono (qHahnE q a b) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hab1 := one_sub_mul_pow_pos (mul_nonneg ha0.le hb0.le)
      (mul_lt_one_of_le ha0.le ha1 hb1.le) hq0.le hq1.le (2 * k)
    have hdiff : qHahnE q a b (k + 1) - qHahnE q a b k = (1 - q) * (1 - a * b * q ^ (2 * k)) /
        q ^ (k + 1) := by
      rw [qHahnE_apply, qHahnE_apply, pow_succ q k, two_mul k, pow_add]
      field_simp [hq0.ne', qpow_ne hq0 k]; ring
    linarith [div_pos (mul_pos (sub_pos.mpr hq1) hab1) (pow_pos hq0 (k + 1))]

/-- Complete finite BD eigensystem for `q`-Hahn (`0 < q < 1`, `0 < a, b < 1`,
including `a * b = q`). -/
theorem qHahn_isFinBDEigensystem (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) : IsFinBDEigensystem N (qHahnB q N a)
      (qHahnD q N a b) (qHahnP q N a b) (qHahnE q a b) (qHahnDNorm q N a b) := by
  have hab1 := mul_lt_one_of_le ha0.le ha1 hb1.le
  have hne_ab j := one_sub_mul_pow_ne (mul_nonneg ha0.le hb0.le) hab1 hq0.le hq1.le j
  have hne_a j := one_sub_mul_pow_ne ha0.le ha1 hq0.le hq1.le j
  have hne_b j := one_sub_mul_pow_ne hb0.le hb1 hq0.le hq1.le j
  have hqpq := qp_ne hq1 hq0 hq1; have hqpb := qp_ne hb1 hq0 hq1
  have habN := qp_ne (mul_lt_one_of_le (by positivity) hab1 (pow_le_one₀ hq0.le hq1.le (n := N)))
    hq0 hq1
  let A : ℕ → ℝ := fun
    | 0 => (1 - a) * (1 - (q ^ N)⁻¹) / (1 - a * b)
    | m + 1 => (1 - a * q ^ (m + 1)) * (1 - q ^ (m + 1) / q ^ N) * (1 - a * b * q ^ m) /
        ((1 - a * b * q ^ (2 * m + 1)) * (1 - a * b * q ^ (2 * m + 2)))
  let C : ℕ → ℝ := fun
    | 0 => 0
    | m + 1 => -(1 - q ^ (m + 1)) * q ^ m * (a - a * b * q ^ m) * ((q ^ N)⁻¹ - a * b * q ^ m) /
        ((1 - a * b * q ^ (2 * m)) * (1 - a * b * q ^ (2 * m + 1)))
  have hdm j : a * b / q * q ^ (j + 1) = a * b * q ^ j := by rw [pow_succ]; field_simp [hq0.ne']
  have hrec n (_ : n ≤ N) x (hx : x ≤ N) : qHahnEta q x * qHahnP q N a b n x =
      A n * (qHahnP q N a b (n + 1) x - qHahnP q N a b n x) +
        C n * (qHahnP q N a b (n - 1) x - qHahnP q N a b n x) := by cases n with
    | zero =>
      simp only [A, C, zero_mul, add_zero, qHahnP_zero_left]
      rcases eq_or_ne N 0 with rfl | hN0
      · simp [Nat.eq_zero_of_le_zero hx]
      · rw [qHahnP_apply, QCalculus.phi32_inv_pow_eq_sum_range hq0.ne' 1, sum_range_succ,
          sum_range_one]
        simp only [qPochhammer_zero, mul_one, div_one, pow_zero, qPochhammer_one, pow_one,
          qHahnEta_apply, show (1 : ℝ) - (q ^ N)⁻¹ = -(1 - q ^ N) / q ^ N by
            field_simp [qpow_ne hq0 N]; ring]
        field_simp [(sub_pos.mpr hq1).ne', (sub_pos.mpr ha1).ne', (sub_pos.mpr hab1).ne',
          one_sub_pow_ne hq0 hq1 hN0, hq0.ne', qpow_ne hq0 N, qpow_ne hq0 x]; ring
    | succ m =>
      have h0 : a * b / q * q ^ (2 * (m + 1)) = a * b * q ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, hdm]
      have h2 : a * b / q * q⁻¹ * q ^ (2 * (m + 1)) = a * b * q ^ (2 * m) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, pow_succ]; field_simp [hq0.ne']
      have h := QCalculus.phi32_qHahn_rec_eq (b := b) hq0.ne' hx (hqpq N) (qp_ne ha1 hq0 hq1 x)
        (h0 ▸ hne_ab _) (hdm (2 * (m + 1)) ▸ hne_ab _) (fun _ ↦ h2 ▸ hne_ab _)
      dsimp only at h; rw [hdm m, hdm (2 * (m + 1)), h0, h2, show -(1 - q ^ (m + 1)) * q ^ (m + 1)
        * q⁻¹ = -(1 - q ^ (m + 1)) * q ^ m by rw [mul_assoc, pow_succ q m]; field_simp [hq0.ne']]
        at h
      simpa only [A, C, show 2 * (m + 1) = 2 * m + 2 by omega, qHahnP_apply, qHahnEta_apply]
        using h.symm
  have hratio k (hk : k < N) : (qHahnDNorm q N a b (k + 1)) ^ 2 * (C (k + 1) / A k) =
      (qHahnDNorm q N a b k) ^ 2 := by
    have hqk1 := one_sub_pow_ne hq0 hq1 k.succ_ne_zero; cases k with
    | zero =>
      rw [Nat.zero_add, qHahnDNorm_sq hq0 hq1 ha0 ha1 hb0 hb1,
        qHahnDNorm_zero_sq N hq0 hq1 ha0 ha1 hb0 hb1]
      simp only [A, C, one_ne_zero, ↓reduceIte, pow_zero, pow_one, mul_one, qPochhammer_zero,
        qPochhammer_one, Nat.sub_self, Nat.zero_add, show 2 * 1 - 1 = 1 by rfl, Nat.mul_zero]
      rw [show qPochhammer q q N = qPochhammer q q (N - 1) * (1 - q ^ N) by
          simpa using qp_sub_succ hk q,
        show 1 - (q ^ N)⁻¹ = -(1 - q ^ N) / q ^ N by field_simp [qpow_ne hq0 N]; ring,
        show (q ^ N)⁻¹ - a * b = (1 - a * b * q ^ N) / q ^ N by field_simp [qpow_ne hq0 N],
        show a - a * b = a * (1 - b) by ring]
      field_simp [hqpq (N - 1), hqpb N, qp_ne hab1 hq0 hq1 N, hqk1, one_sub_pow_ne hq0 hq1 hk.ne',
        show 1 - a * b ≠ 0 by simpa using hne_ab 0,
        (by convert hne_ab 1 using 2; ring : 1 - q * a * b ≠ 0),
        (by convert hne_ab N using 2; ring : 1 - q ^ N * a * b ≠ 0), qpow_ne hq0 N,
        (sub_pos.mpr ha1).ne', (sub_pos.mpr hb1).ne', (sub_pos.mpr hq1).ne', ha0.ne']
    | succ m =>
      rw [qHahnDNorm_sq (n := m + 2) hq0 hq1 ha0 ha1 hb0 hb1, qHahnDNorm_sq (n := m + 1) hq0 hq1
        ha0 ha1 hb0 hb1]
      simp only [A, C, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show m + 2 - 1 = m + 1 by omega, show 2 * (m + 2) - 1 = 2 * m + 3 by omega,
        show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
      rw [qPochhammer_succ q q (m + 1), ← pow_succ' q (m + 1), qPochhammer_succ a q (m + 1),
        qPochhammer_succ (a * b * q ^ N) q (m + 1), qPochhammer_succ b q (m + 1), qPochhammer_succ
        (a * b) q m, pow_succ a (m + 1), qp_sub_succ hk q, show m + 1 + 1 = m + 2 by omega,
        show 2 * m + 2 + 1 = 2 * m + 3 by omega, show a * b * q ^ N * q ^ (m + 1) =
        a * b * q ^ (N + (m + 1)) by rw [pow_add]; ring, show 1 - q ^ (m + 1) / q ^ N =
        -(1 - q ^ (N - (m + 1))) / q ^ (N - (m + 1)) by
          rw [pow_split hk.le q]; field_simp [qpow_ne hq0 _, qpow_ne hq0 _]; ring,
        show a - a * b * q ^ (m + 1) = a * (1 - b * q ^ (m + 1)) by ring,
        show (q ^ N)⁻¹ - a * b * q ^ (m + 1) = (1 - a * b * q ^ (N + (m + 1))) / q ^ N by
          rw [pow_add]; field_simp [qpow_ne hq0 N]; ring]
      field_simp [hqpq (m + 1), hqpq (N - (m + 2)), habN (m + 1), hqpb (m + 1), qp_ne hab1 hq0
        hq1 N, qpow_ne ha0 (m + 1), ha0.ne', hqk1, one_sub_pow_ne hq0 hq1 (by omega : N - (m + 1)
        ≠ 0), hne_ab m, hne_ab (2 * m + 1), hne_ab (2 * m + 2), hne_ab (2 * m + 3), hne_ab (N +
        (m + 1)), show 1 - q ^ (m + 1) * b ≠ 0 by rw [mul_comm]; exact hne_b (m + 1),
        one_sub_div_pow_ne hq0 hq1 hk, hne_a (m + 1), hne_b (m + 1), qpow_ne hq0 (m + 1),
        qpow_ne hq0 (N - (m + 1))]; rw [pow_split hk.le q]; ring
  have hAne k (hk : k < N) : A k ≠ 0 := by cases k with
    | zero => exact div_ne_zero (mul_ne_zero (sub_pos.mpr ha1).ne'
        (one_sub_inv_pow_ne hq0 hq1 hk.ne')) (sub_pos.mpr hab1).ne'
    | succ m => exact div_ne_zero (mul_ne_zero (mul_ne_zero (hne_a (m + 1))
        (one_sub_div_pow_ne hq0 hq1 hk)) (hne_ab m)) (mul_ne_zero (hne_ab _) (hne_ab _))
  refine finBD_exactSolvable_of_threeTerm (η := qHahnEta q) (A := A) (C := C)
    (qHahn_isFinContBDRates hq0 hq1 ha0 ha1 hb1) (fun n _ ↦ qHahnP_zero_right q N a b n)
    (fun n hn x _ ↦ qHahn_diff_eq hq0 hq1 ha1 hn x) hrec (by cases N <;> simp [A, qpow_ne hq0])
    hAne (by simp) (fun _ _ _ _ h ↦ (qHahnE_strictMono hq0 hq1 ha0 ha1 hb0 hb1).injective h)
    (fun _ _ ↦ qHahnDNorm_pos hq0 hq1 ha0 ha1 hb0 hb1) (by
      rw [qHahnDNorm_zero_sq N hq0 hq1 ha0 ha1 hb0 hb1,
        qHahn_sum_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1]
      field_simp [hqpb N, qp_ne hab1 hq0 hq1 N, qpow_ne ha0 N]) fun n hn ↦ by
    induction n with | zero => simp | succ k ih =>
      rw [prod_range_succ, ← mul_assoc, mul_right_comm, hratio k (by omega), ih (by omega)]

/-- Continuous-time `q`-Hahn IVP, transition kernel, and stationary relaxation. -/
theorem qHahn_contBD_ivp_and_transition (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (p₀ : Fin (N + 1) → ℝ) :
    let B := qHahnB q N a; let D := qHahnD q N a b; let P := qHahnP q N a b
    let E := qHahnE q a b; let d := qHahnDNorm q N a b
    finContBDSol N B D P E d p₀ 0 = p₀ ∧ (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E d
      p₀ s x) (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧ (IsFinProbDist p₀ → ∀ x,
      Tendsto (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop (𝓝 (finStationaryDist N B D x))) ∧
      (∀ x y, finContBDTransition N B D P E d 0 x y = if x = y then 1 else 0) ∧ (∀ t x y,
      HasDerivAt (fun s ↦ finContBDTransition N B D P E d s x y) (((finContBDMatrix N B D).mulVec
      (fun z ↦ finContBDTransition N B D P E d t z y)) x) t) ∧ ∀ x y, Tendsto (fun t ↦
      finContBDTransition N B D P E d t x y) atTop (𝓝 (finStationaryDist N B D x)) :=
  finContBD_ivp_and_transition (qHahn_isFinBDEigensystem N hq0 hq1 ha0 ha1 hb0 hb1) p₀

/-- Discrete-time `q`-Hahn `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem qHahn_discreteBD_ivp_and_transition (N : ℕ) {q a b t_S : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (qHahnB q N a x + qHahnD q N a b x) < 1) (p₀ : Fin (N + 1) → ℝ) :
    let B := qHahnB q N a; let D := qHahnD q N a b; let P := qHahnP q N a b
    let E := qHahnE q a b; let d := qHahnDNorm q N a b
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    (∀ n : Fin (N + 1), L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D
      P d n x) = κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧ (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x =
      finPhiHat B D P d 0 x * ∑ n : Fin (N + 1), finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ *
      finPhiHat B D P d n x) ∧ (∀ ℓ x y, (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d
      0 y)⁻¹ * ∑ n : Fin (N + 1), (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧
      (IsFinProbDist p₀ → (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧ ∀ x, Tendsto (fun ℓ ↦
      ((L ^ ℓ).mulVec p₀) x) atTop (𝓝 (finStationaryDist N B D x))) ∧ ∀ x y, Tendsto (fun ℓ ↦
      (L ^ ℓ) x y) atTop (𝓝 (finStationaryDist N B D x)) :=
  finDiscreteBD_ivp_and_transition (qHahn_isFinBDEigensystem N hq0 hq1 ha0 ha1 hb0 hb1) ht hbdd p₀

/-- Spectral representations for the `q`-Hahn process. -/
theorem qHahn_spectral_representations (N : ℕ) {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (t_S : ℝ) (x y : Fin (N + 1)) :
    let B := qHahnB q N a; let D := qHahnD q N a b; let P := qHahnP q N a b
    let E := qHahnE q a b; let d := qHahnDNorm q N a b
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    finSymHamiltonian N B D x y = ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x * finPhiHat B D P
      d n y ∧ finContBDMatrix N B D x y = -finPhiHat B D P d 0 x * ∑ n : Fin (N + 1), E n *
      finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
      finContBDMatrix N B D x y = -finStationaryDist N B D x * ∑ n : Fin (N + 1), E n * ((d n) ^ 2
      / (d 0) ^ 2) * P n x * P n y ∧ L x y = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1), κ n *
      finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧ L x y =
      finStationaryDist N B D x * ∑ n : Fin (N + 1), κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x *
      P n y :=
  finBD_spectral_representations (qHahn_isFinBDEigensystem N hq0 hq1 ha0 ha1 hb0 hb1) t_S x y

/-- Concrete non-vacuity witnesses for `q`-Hahn (including the pole-free `a * b = q` case). -/
theorem qHahn_witness :
    IsFinBDEigensystem 2 (qHahnB (1 / 2) 2 (1 / 3)) (qHahnD (1 / 2) 2 (1 / 3) (1 / 2))
        (qHahnP (1 / 2) 2 (1 / 3) (1 / 2)) (qHahnE (1 / 2) (1 / 3) (1 / 2))
        (qHahnDNorm (1 / 2) 2 (1 / 3) (1 / 2)) ∧
      finStationaryDist 2 (qHahnB (1 / 2) 2 (1 / 3)) (qHahnD (1 / 2) 2 (1 / 3) (1 / 2)) =
        ![3 / 55, 12 / 55, 8 / 11] ∧
      ∑ n : Fin 3, (qHahnDNorm (1 / 2) 2 (1 / 3) (1 / 2) n) ^ 2 = 1 ∧
      IsFinBDEigensystem 1 (qHahnB (1 / 2) 1 (3 / 4)) (qHahnD (1 / 2) 1 (3 / 4) (2 / 3))
        (qHahnP (1 / 2) 1 (3 / 4) (2 / 3)) (qHahnE (1 / 2) (3 / 4) (2 / 3))
        (qHahnDNorm (1 / 2) 1 (3 / 4) (2 / 3)) ∧
      (qHahnDNorm (1 / 2) 1 (3 / 4) (2 / 3) 0) ^ 2 = 1 / 2 := by
  have hSys := qHahn_isFinBDEigensystem 2 (q := 1 / 2) (a := 1 / 3) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hSys, ?_, hSys.sum_d_sq, qHahn_isFinBDEigensystem 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · ext x; rw [qHahn_stationaryDist 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) x]; fin_cases x <;> norm_num [qp_two, qPochhammer_one]
  · rw [qHahnDNorm_zero_sq 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]; norm_num [qPochhammer_one]

end QHahn

end Papers.arxiv_2106_03284
