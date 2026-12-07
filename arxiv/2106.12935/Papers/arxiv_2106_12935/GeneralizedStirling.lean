module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen Oussi, "$(p, q)$-analogues of the
   generalized Touchard polynomials and Stirling numbers", arXiv:2106.12935,
   https://arxiv.org/abs/2106.12935, DOI: https://doi.org/10.1016/j.indag.2021.12.009. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.QCalculus.PostQuantumDeriv
public import PaperLib.Combinatorics.Enumerative.QStirling
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde

/-!
# $(p, q)$-Deformed Generalized Stirling Numbers of the Second Kind

Formalizes Section 2 (Proposition 2.1) and Section 3.1 of Lahcen Oussi, *$(p, q)$-analogues of
the generalized Touchard polynomials and Stirling numbers* (`arXiv:2106.12935v2`,
`main.tex`), under standard Lean axioms.

## Main declarations

- `pqStirlingSecond`, `pqBellNumber`, `tildePqStirlingSecond`, `tildePqBellPoly`,
  `tildePqBellNumber`: $(p, q)$-Stirling numbers $S_{p,q}(n, k)$, $(p, q)$-Bell numbers, and their
  $p^{\binom{k}{2}}$-rescaled counterparts (`coordMul_pqDeriv_iter_of_ne_zero`).
- `comm_pow_of_pqWeyl`, `cor_pqDeriv_coordMul_pow`, `assoc_obstruction_single_p`,
  `no_single_base_posEnd`: Weyl--Fibonacci commutation laws, Corollary 3.2, and single-base
  associativity obstruction.
- `genPqStirlingTwoBase`, `genPqStirling`, `genPqBellPoly`, `genPqBellNumber`,
  `genPqStirling_succ_of_pos`, `genPqStirling_eq_pow_mul_one`, `genPqStirlingReal_zero_one`,
  `posDeformedPqDerivEnd_normal_order`, `genPqStirlingTwoBase_unique_of_pos`: two-base and
  single-base generalized $(p, q)$-Stirling and Bell quantities, recurrence, examples, and
  uniqueness on $(0, \infty)$.

## Source correspondence & errata

- Proposition 2.1 (Eqs. (30)–(32)): `pqStirlingSecond`, `pqBellNumber`,
  `coordMul_pqDeriv_iter_of_ne_zero`.
- Proposition 3.1 (Eq. (37)) and Corollary 3.2 (Eq. (38)):
  `comm_pow_of_pqWeyl`, `cor_pqDeriv_coordMul_pow_end`, `cor_pqDeriv_coordMul_pow`.
- Definition 3.3 (Eqs. (39)–(41)), Examples 3.4, Theorem 3.5 (Eq. (42)),
  Corollary 3.6, Remark 3.7: `genPqStirlingTwoBase`,
  `genPqStirling`, `genPqBellPoly`, `genPqBellNumber`, `genPqStirling_succ_of_pos`,
  `genPqStirling_eq_pow_mul_one`, `genPqStirlingReal_zero_one`, `mul_pow_of_pqWeyl_twoBase`, and
  normal-ordering uniqueness on $(0, \infty)$ (`genPqStirlingTwoBase_unique_of_pos`).
- Single-base associativity note: imposing $U V - q V U = h V^s W_p$, $W_p V = p V W_p$,
  $W_p V^s = p^s V^s W_p$, and $U W_p = p W_p U$ forces $p(p^s - 1) h V^s W_p^2 = 0$
  (`assoc_obstruction_single_p`, `no_single_base_posEnd`); two-base $(p^{1-s}, p, q)$ holds on
  $(0, \infty)$.
-/

public section

namespace Papers.arxiv_2106_12935

section PqStirling
variable {R : Type*} [CommSemiring R]

/-- The $(p, q)$-Stirling numbers of the second kind $S_{p,q}(n, k)$. -/
def pqStirlingSecond (p q : R) : ℕ → ℕ → R
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
  | n + 1, k + 1 => p ^ (n - k) * q ^ k * pqStirlingSecond p q n k +
      QCalculus.pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1)
theorem pqStirlingSecond_def (p q : R) (n k : ℕ) : pqStirlingSecond p q n k = match n, k with
    | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
    | n + 1, k + 1 => p ^ (n - k) * q ^ k * pqStirlingSecond p q n k +
        QCalculus.pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1) := by
  cases n <;> cases k <;> rfl
@[grind =] theorem pqStirlingSecond_zero_zero (p q : R) :
    pqStirlingSecond p q 0 0 = 1 := by rfl
@[grind =] theorem pqStirlingSecond_zero_succ (p q : R) (k : ℕ) :
    pqStirlingSecond p q 0 (k + 1) = 0 := by rfl
@[simp, grind =] theorem pqStirlingSecond_succ_zero (p q : R) (n : ℕ) :
    pqStirlingSecond p q (n + 1) 0 = 0 := by rfl
theorem pqStirlingSecond_succ_succ (p q : R) (n k : ℕ) :
    pqStirlingSecond p q (n + 1) (k + 1) = p ^ (n - k) * q ^ k * pqStirlingSecond p q n k +
      QCalculus.pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1) := by rfl
/-- Positive-index recurrence Eq. (31) (Sec. 2 Eq. (2.11)) for $S_{p,q}(n, k)$ when
$n, k \ge 1$. -/
theorem pqStirlingSecond_of_pos (p q : R) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    pqStirlingSecond p q n k = p ^ (n - k) * q ^ (k - 1) * pqStirlingSecond p q (n - 1) (k - 1) +
      QCalculus.pqInt p q k * pqStirlingSecond p q (n - 1) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [pqStirlingSecond_succ_succ]
@[simp] theorem pqStirlingSecond_eq_zero_of_lt (p q : R) {n k : ℕ} (h : n < k) :
    pqStirlingSecond p q n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => simp [pqStirlingSecond_zero_succ]
  | succ n ih => cases k with | zero => omega | succ k =>
      rw [pqStirlingSecond_succ_succ, ih (by omega), ih (by omega)]; simp
@[simp] theorem pqStirlingSecond_self (p q : R) (n : ℕ) :
    pqStirlingSecond p q n n = q ^ Nat.choose n 2 := by
  induction n with | zero => simp [pqStirlingSecond_zero_zero] | succ n ih =>
    rw [pqStirlingSecond_succ_succ, ih, pqStirlingSecond_eq_zero_of_lt p q (Nat.lt_succ_self n),
      Nat.sub_self, pow_zero, one_mul, mul_zero, add_zero, Nat.choose_succ_succ,
      Nat.choose_one_right, pow_add, mul_comm]
/-- Ring-homomorphism preservation for $S_{p,q}(n, k)$. -/
theorem map_pqStirlingSecond {S : Type*} [CommSemiring S] (f : R →+* S) (p q : R) (n k : ℕ) :
    f (pqStirlingSecond p q n k) = pqStirlingSecond (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k with | zero => simp | succ k =>
      simp [pqStirlingSecond_succ_succ, ih, QCalculus.map_pqInt]
/-- Specialization $S_{1, q}(n, k) = S_q(n, k)$. -/
theorem pqStirlingSecond_one_left (q : R) (n k : ℕ) :
    pqStirlingSecond 1 q n k = QAnalogue.qStirlingSecond q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k with | zero => simp | succ k =>
      rw [pqStirlingSecond_succ_succ, QAnalogue.qStirlingSecond_succ_succ, one_pow, one_mul,
        QCalculus.pqInt_one_left, ih, ih]
/-- Classical specialization $S_{1, 1}(n, k) = S(n, k)$. -/
theorem pqStirlingSecond_one_one (n k : ℕ) :
    pqStirlingSecond (1 : R) 1 n k = (Nat.stirlingSecond n k : R) := by
  rw [pqStirlingSecond_one_left, QAnalogue.qStirlingSecond_one_left]

/-- The $(p, q)$-Bell numbers $B_n(p, q) = \sum_{k=0}^n S_{p,q}(n, k)$. -/
def pqBellNumber (p q : R) (n : ℕ) : R := ∑ k ∈ Finset.range (n + 1), pqStirlingSecond p q n k
theorem pqBellNumber_def (p q : R) (n : ℕ) :
    pqBellNumber p q n = ∑ k ∈ Finset.range (n + 1), pqStirlingSecond p q n k := by rfl
@[simp] theorem pqBellNumber_zero (p q : R) : pqBellNumber p q 0 = 1 := by simp [pqBellNumber_def]
@[simp] theorem pqBellNumber_one (p q : R) : pqBellNumber p q 1 = 1 := by
  simp [pqBellNumber_def, Finset.sum_range_succ]
/-- Rescaled $(p, q)$-Stirling numbers $\tilde{S}_{p,q}(n, k)$. -/
def tildePqStirlingSecond (p q : R) (n k : ℕ) : R := p ^ Nat.choose k 2 * pqStirlingSecond p q n k
theorem tildePqStirlingSecond_def (p q : R) (n k : ℕ) :
    tildePqStirlingSecond p q n k = p ^ Nat.choose k 2 * pqStirlingSecond p q n k := by rfl
/-- Rescaled $(p, q)$-Bell polynomials $\tilde{B}_n(p, q; x)$. -/
def tildePqBellPoly (p q : R) (n : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), tildePqStirlingSecond p q n k * x ^ k
theorem tildePqBellPoly_def (p q : R) (n : ℕ) (x : R) :
    tildePqBellPoly p q n x =
      ∑ k ∈ Finset.range (n + 1), tildePqStirlingSecond p q n k * x ^ k := by rfl
/-- Rescaled $(p, q)$-Bell numbers $\tilde{B}_n(p, q) = \tilde{B}_n(p, q; 1)$. -/
def tildePqBellNumber (p q : R) (n : ℕ) : R := tildePqBellPoly p q n 1
theorem tildePqBellNumber_def (p q : R) (n : ℕ) :
    tildePqBellNumber p q n = tildePqBellPoly p q n 1 := by rfl
end PqStirling

/-- Proposition 2.1 (Eq. (30)):
$(X D_{p,q})^n f(x) = \sum_{k=0}^n S_{p,q}(n, k) x^k (N_p^{n-k} D_{p,q}^k f)(x)$ for
$x \neq 0$, $p, q \neq 0$, $p \neq q$. -/
theorem coordMul_pqDeriv_iter_of_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] {p q : 𝕜}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (n : ℕ) (f : 𝕜 → 𝕜) {x : 𝕜} (hx : x ≠ 0) :
    ((fun g ↦ QCalculus.coordMul (QCalculus.pqDeriv p q g))^[n] f) x =
      ∑ k ∈ Finset.range (n + 1), pqStirlingSecond p q n k * x ^ k *
        ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k] f)) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let S : 𝕜 → 𝕜 := fun y ↦ ∑ k ∈ Finset.range (n + 1), pqStirlingSecond p q n k * y ^ k *
      ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k] f)) y
    rw [Function.iterate_succ_apply', QCalculus.coordMul_apply,
      QCalculus.pqDeriv_congr_of_ne_zero (g := S) hx (ih (mul_ne_zero hp hx))
        (ih (mul_ne_zero hq hx)), QCalculus.pqDeriv_fun_sum _ p q _ hx, Finset.mul_sum]
    let A (k : ℕ) : 𝕜 := p ^ (n - k) * q ^ k * pqStirlingSecond p q n k * x ^ (k + 1) *
      ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k + 1] f)) x
    let B (k : ℕ) : 𝕜 := QCalculus.pqInt p q k * pqStirlingSecond p q n k * x ^ k *
      ((QCalculus.fibScale p)^[n + 1 - k] ((QCalculus.pqDeriv p q)^[k] f)) x
    have hstep : ∀ k ∈ Finset.range (n + 1), x * QCalculus.pqDeriv p q
        (fun y ↦ pqStirlingSecond p q n k * y ^ k *
          ((QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k] f)) y) x = A k + B k := by
      intro k hk
      have hsub : n - k + 1 = n + 1 - k := by have := Finset.mem_range.mp hk; omega
      let gk : 𝕜 → 𝕜 := (QCalculus.fibScale p)^[n - k] ((QCalculus.pqDeriv p q)^[k] f)
      rw [show (fun y ↦ pqStirlingSecond p q n k * y ^ k * gk y) =
          fun y ↦ pqStirlingSecond p q n k * (QCalculus.coordMul^[k] gk) y by
          ext y; simp [QCalculus.coordMul_iter_apply, mul_assoc],
        QCalculus.pqDeriv_const_mul _ _ _ _ hx, QCalculus.pqDeriv_coordMul_iter_of_ne_zero hpq k
          gk hx, QCalculus.coordMul_iter_apply, QCalculus.pqDeriv_fibScale_iter_of_ne_zero hp q
          (n - k) _ hx, ← Function.iterate_succ_apply' (QCalculus.pqDeriv p q) k f,
        ← Function.iterate_succ_apply' (QCalculus.fibScale p) (n - k) _, Nat.succ_eq_add_one,
        Nat.succ_eq_add_one, hsub]
      cases k <;> (dsimp only [A, B]; simp only [QCalculus.pqInt_zero, zero_mul, add_zero,
        Nat.add_sub_cancel, pow_succ']; ring)
    have hBsplit : ∑ k ∈ Finset.range (n + 1), B k = ∑ k ∈ Finset.range (n + 1), B (k + 1) := by
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), B k), ← show B (n + 1) = 0 by simp [B],
        ← Finset.sum_range_succ, Finset.sum_range_succ', show B 0 = 0 by simp [B], add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hBsplit, ← Finset.sum_add_distrib]
    symm; rw [Finset.sum_range_succ']; simp only [pqStirlingSecond_succ_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [A, B]; rw [Nat.succ_sub_succ_eq_sub, pqStirlingSecond_succ_succ]; ring

/-- Multiplicative homomorphism `vPow (k : ℝ) = (vPow 1) ^ k` from `vPow 0 = 1` and
`vPow (a + b) = vPow a * vPow b`. -/
theorem vPow_natCast {A : Type*} [Ring A] {vPow : ℝ → A} (hv0 : vPow 0 = 1)
    (hv_add : ∀ a b : ℝ, vPow (a + b) = vPow a * vPow b) (k : ℕ) :
    vPow (k : ℝ) = (vPow 1) ^ k := by
  induction k with | zero => simp [hv0] | succ k ih => rw [Nat.cast_succ, hv_add, ih, pow_succ]

/-- Proposition 3.1 (Eq. (37)):
$U V^k - q^k V^k U = h [k]_{p, q} V^{s + k - 1} W_p$ in any complex associative algebra. -/
theorem comm_pow_of_pqWeyl {A : Type*} [Ring A] [Algebra ℂ A] {u w : A} {vPow : ℝ → A}
    (hv0 : vPow 0 = 1) (hv_add : ∀ a b : ℝ, vPow (a + b) = vPow a * vPow b) {p q s : ℝ} {h : ℂ}
    (huv : u * vPow 1 - (q : ℂ) • (vPow 1 * u) = h • (vPow s * w))
    (hwv : w * vPow 1 = (p : ℂ) • (vPow 1 * w)) (k : ℕ) :
    u * (vPow 1) ^ k - ((q : ℂ) ^ k) • ((vPow 1) ^ k * u) =
      (h * ((QCalculus.pqInt p q k : ℝ) : ℂ)) • (vPow (s + (k : ℝ) - 1) * w) := by
  have huv' := sub_eq_iff_eq_add'.mp huv
  induction k with
  | zero => simp
  | succ k ih =>
    have hv1 : (vPow 1) ^ k * vPow s = vPow (s + (k : ℝ)) := by
      rw [← vPow_natCast hv0 hv_add k, ← hv_add, add_comm]
    have hv2 : vPow (s + (k : ℝ) - 1) * vPow 1 = vPow (s + (k : ℝ)) := by
      rw [← hv_add, sub_add_cancel]
    rw [sub_eq_iff_eq_add', pow_succ, ← mul_assoc, sub_eq_iff_eq_add'.mp ih, add_mul,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, huv', hwv, mul_add, smul_add,
      mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, smul_smul,
      ← mul_assoc ((vPow 1) ^ k) (vPow 1) u, ← pow_succ, ← pow_succ,
      ← mul_assoc ((vPow 1) ^ k) (vPow s) w, hv1, ← mul_assoc (vPow (s + (k : ℝ) - 1)) _ w, hv2,
      add_assoc, ← add_smul, show s + ((k + 1 : ℕ) : ℝ) - 1 = s + (k : ℝ) by push_cast; ring,
      QCalculus.pqInt_succ]
    congr 1; congr 1; push_cast; ring

/-- Fraction-form `[k]_{p, q}` version of Proposition 3.1 for $p \neq q$. -/
theorem comm_pow_of_pqWeyl_pqNumber {A : Type*} [Ring A] [Algebra ℂ A] {u w : A} {vPow : ℝ → A}
    (hv0 : vPow 0 = 1) (hv_add : ∀ a b : ℝ, vPow (a + b) = vPow a * vPow b) {p q s : ℝ}
    (hpq : p ≠ q) {h : ℂ} (huv : u * vPow 1 - (q : ℂ) • (vPow 1 * u) = h • (vPow s * w))
    (hwv : w * vPow 1 = (p : ℂ) • (vPow 1 * w)) (k : ℕ) :
    u * (vPow 1) ^ k - ((q : ℂ) ^ k) • ((vPow 1) ^ k * u) =
      (h * (QCalculus.pqNumber p q (k : ℝ) : ℂ)) • (vPow (s + (k : ℝ) - 1) * w) := by
  rw [QCalculus.pqNumber_natCast hpq k]; exact comm_pow_of_pqWeyl hv0 hv_add huv hwv k

/-- Associativity obstruction for the single-base commutation rules Eqs. (33)--(35):
imposing $U V - q V U = h V^s W_p$, $W_p V = p V W_p$, $W_p V^s = p^s V^s W_p$, and
$U W_p = p W_p U$ in an associative algebra forces $p(p^s - 1) h V^s W_p^2 = 0$. -/
theorem assoc_obstruction_single_p {A : Type*} [Ring A] [Algebra ℂ A] {u w : A} {vPow : ℝ → A}
    {p q s : ℝ} {h : ℂ}
    (huv : u * vPow 1 - (q : ℂ) • (vPow 1 * u) = h • (vPow s * w))
    (hwv : w * vPow 1 = (p : ℂ) • (vPow 1 * w))
    (hwvs : w * vPow s = ((p ^ s : ℝ) : ℂ) • (vPow s * w)) (huw : u * w = (p : ℂ) • (w * u)) :
    (((p * (p ^ s - 1) : ℝ) : ℂ) * h) • (vPow s * w ^ 2) = 0 := by
  have huv' := sub_eq_iff_eq_add'.mp huv
  have hleft : (u * w) * vPow 1 = ((p : ℂ) ^ 2 * (q : ℂ)) • (vPow 1 * (w * u)) +
      (((p * p ^ s : ℝ) : ℂ) * h) • (vPow s * w ^ 2) := by
    rw [huw, smul_mul_assoc, mul_assoc, huv', mul_add, mul_smul_comm, mul_smul_comm,
      ← mul_assoc w (vPow 1) u, hwv, smul_mul_assoc, mul_assoc (vPow 1) w u,
      ← mul_assoc w (vPow s) w, hwvs, smul_mul_assoc, mul_assoc (vPow s) w w, ← sq, smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul]; push_cast; congr 1 <;> (congr 1; ring)
  have hright : u * (w * vPow 1) = ((p : ℂ) ^ 2 * (q : ℂ)) • (vPow 1 * (w * u)) +
      ((p : ℂ) * h) • (vPow s * w ^ 2) := by
    rw [hwv, mul_smul_comm, ← mul_assoc u (vPow 1) w, huv', add_mul, smul_mul_assoc,
      smul_mul_assoc, mul_assoc (vPow 1) u w, huw, mul_smul_comm, mul_assoc (vPow s) w w, ← sq,
      smul_add, smul_smul, smul_smul, smul_smul]; congr 1; congr 1; ring
  have heq : (u * w) * vPow 1 - u * (w * vPow 1) = 0 := by rw [mul_assoc, sub_self]
  rw [hleft, hright, add_sub_add_left_eq_sub, ← sub_smul] at heq
  convert heq using 2; push_cast; ring

/-- Two-base real $(p, q)$-deformed generalized Stirling numbers of the second kind. -/
noncomputable def genPqStirlingTwoBaseReal (s h p₁ p₂ q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
  | n + 1, k + 1 => p₁ ^ (n - k) * q ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) *
        genPqStirlingTwoBaseReal s h p₁ p₂ q n k +
      h * QCalculus.pqNumber p₂ q (s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ)) *
        genPqStirlingTwoBaseReal s h p₁ p₂ q n (k + 1)
theorem genPqStirlingTwoBaseReal_def (s h p₁ p₂ q : ℝ) (n k : ℕ) :
    genPqStirlingTwoBaseReal s h p₁ p₂ q n k = match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 => p₁ ^ (n - k) * q ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) *
          genPqStirlingTwoBaseReal s h p₁ p₂ q n k +
        h * QCalculus.pqNumber p₂ q (s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ)) *
          genPqStirlingTwoBaseReal s h p₁ p₂ q n (k + 1) := by cases n <;> cases k <;> rfl
@[grind =] theorem genPqStirlingTwoBaseReal_zero_zero (s h p₁ p₂ q : ℝ) :
    genPqStirlingTwoBaseReal s h p₁ p₂ q 0 0 = 1 := by rfl
@[grind =] theorem genPqStirlingTwoBaseReal_zero_succ (s h p₁ p₂ q : ℝ) (k : ℕ) :
    genPqStirlingTwoBaseReal s h p₁ p₂ q 0 (k + 1) = 0 := by rfl
@[simp, grind =] theorem genPqStirlingTwoBaseReal_succ_zero (s h p₁ p₂ q : ℝ) (n : ℕ) :
    genPqStirlingTwoBaseReal s h p₁ p₂ q (n + 1) 0 = 0 := by rfl
theorem genPqStirlingTwoBaseReal_succ_succ (s h p₁ p₂ q : ℝ) (n k : ℕ) :
    genPqStirlingTwoBaseReal s h p₁ p₂ q (n + 1) (k + 1) =
      p₁ ^ (n - k) * q ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) *
        genPqStirlingTwoBaseReal s h p₁ p₂ q n k +
      h * QCalculus.pqNumber p₂ q (s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ)) *
        genPqStirlingTwoBaseReal s h p₁ p₂ q n (k + 1) := by rfl

/-- Two-base complex $(p, q)$-deformed generalized Stirling numbers of the second kind. -/
noncomputable def genPqStirlingTwoBase (s p₁ p₂ q : ℝ) (h : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
  | n + 1, k + 1 => ((p₁ ^ (n - k) * q ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) : ℝ) : ℂ) *
        genPqStirlingTwoBase s p₁ p₂ q h n k +
      h * (QCalculus.pqNumber p₂ q (s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ)) : ℂ) *
        genPqStirlingTwoBase s p₁ p₂ q h n (k + 1)
theorem genPqStirlingTwoBase_def (s p₁ p₂ q : ℝ) (h : ℂ) (n k : ℕ) :
    genPqStirlingTwoBase s p₁ p₂ q h n k = match n, k with
      | 0, 0 => 1 | 0, _ + 1 => 0 | _ + 1, 0 => 0
      | n + 1, k + 1 => ((p₁ ^ (n - k) * q ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) : ℝ) : ℂ) *
          genPqStirlingTwoBase s p₁ p₂ q h n k +
        h * (QCalculus.pqNumber p₂ q (s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ)) : ℂ) *
          genPqStirlingTwoBase s p₁ p₂ q h n (k + 1) := by cases n <;> cases k <;> rfl
@[grind =] theorem genPqStirlingTwoBase_zero_zero (s p₁ p₂ q : ℝ) (h : ℂ) :
    genPqStirlingTwoBase s p₁ p₂ q h 0 0 = 1 := by rfl
@[grind =] theorem genPqStirlingTwoBase_zero_succ (s p₁ p₂ q : ℝ) (h : ℂ) (k : ℕ) :
    genPqStirlingTwoBase s p₁ p₂ q h 0 (k + 1) = 0 := by rfl
@[simp, grind =] theorem genPqStirlingTwoBase_succ_zero (s p₁ p₂ q : ℝ) (h : ℂ) (n : ℕ) :
    genPqStirlingTwoBase s p₁ p₂ q h (n + 1) 0 = 0 := by rfl
theorem genPqStirlingTwoBase_succ_succ (s p₁ p₂ q : ℝ) (h : ℂ) (n k : ℕ) :
    genPqStirlingTwoBase s p₁ p₂ q h (n + 1) (k + 1) =
      ((p₁ ^ (n - k) * q ^ (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) : ℝ) : ℂ) *
        genPqStirlingTwoBase s p₁ p₂ q h n k +
      h * (QCalculus.pqNumber p₂ q (s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ)) : ℂ) *
        genPqStirlingTwoBase s p₁ p₂ q h n (k + 1) := by rfl
@[simp] theorem ofReal_genPqStirlingTwoBaseReal (s h p₁ p₂ q : ℝ) (n k : ℕ) :
    (genPqStirlingTwoBaseReal s h p₁ p₂ q n k : ℂ) =
      genPqStirlingTwoBase s p₁ p₂ q (h : ℂ) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [genPqStirlingTwoBaseReal_zero_zero,
      genPqStirlingTwoBaseReal_zero_succ, genPqStirlingTwoBase_zero_zero,
      genPqStirlingTwoBase_zero_succ]
  | succ n ih => cases k with | zero => simp | succ k =>
      rw [genPqStirlingTwoBaseReal_succ_succ, genPqStirlingTwoBase_succ_succ]; push_cast
      rw [ih, ih]
@[simp] theorem genPqStirlingTwoBase_eq_zero_of_lt (s p₁ p₂ q : ℝ) (h : ℂ) {n k : ℕ}
    (hkn : n < k) : genPqStirlingTwoBase s p₁ p₂ q h n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => simp [genPqStirlingTwoBase_zero_succ]
  | succ n ih => cases k with | zero => omega | succ k =>
      rw [genPqStirlingTwoBase_succ_succ, ih (by omega), ih (by omega)]; simp
@[simp] theorem genPqStirlingTwoBase_self (s p₁ p₂ q : ℝ) (h : ℂ) (n : ℕ) :
    genPqStirlingTwoBase s p₁ p₂ q h n n = (q : ℂ) ^ Nat.choose n 2 := by
  induction n with | zero => simp [genPqStirlingTwoBase_zero_zero] | succ n ih =>
    rw [genPqStirlingTwoBase_succ_succ, ih,
      genPqStirlingTwoBase_eq_zero_of_lt s p₁ p₂ q h (Nat.lt_succ_self n), Nat.sub_self, pow_zero,
      one_mul, sub_self, mul_zero, zero_add, Real.rpow_natCast, Complex.ofReal_pow, mul_zero,
      add_zero, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_comm]
@[simp] theorem genPqStirlingTwoBaseReal_eq_zero_of_lt (s h p₁ p₂ q : ℝ) {n k : ℕ} (hkn : n < k) :
    genPqStirlingTwoBaseReal s h p₁ p₂ q n k = 0 := by
  rw [← Complex.ofReal_eq_zero, ofReal_genPqStirlingTwoBaseReal,
    genPqStirlingTwoBase_eq_zero_of_lt _ _ _ _ _ hkn]
@[simp] theorem genPqStirlingTwoBaseReal_self (s h p₁ p₂ q : ℝ) (n : ℕ) :
    genPqStirlingTwoBaseReal s h p₁ p₂ q n n = q ^ Nat.choose n 2 := by
  rw [← Complex.ofReal_inj, ofReal_genPqStirlingTwoBaseReal, genPqStirlingTwoBase_self,
    Complex.ofReal_pow]

/-- Single-base $(p, q)$-deformed generalized Stirling numbers. -/
noncomputable def genPqStirling (s p q : ℝ) (h : ℂ) (n k : ℕ) : ℂ :=
  genPqStirlingTwoBase s p p q h n k
theorem genPqStirling_def (s p q : ℝ) (h : ℂ) (n k : ℕ) :
    genPqStirling s p q h n k = genPqStirlingTwoBase s p p q h n k := by rfl
/-- Single-base real $(p, q)$-deformed generalized Stirling numbers. -/
noncomputable def genPqStirlingReal (s h p q : ℝ) (n k : ℕ) : ℝ :=
  genPqStirlingTwoBaseReal s h p p q n k
theorem genPqStirlingReal_def (s h p q : ℝ) (n k : ℕ) :
    genPqStirlingReal s h p q n k = genPqStirlingTwoBaseReal s h p p q n k := by rfl
@[simp] theorem ofReal_genPqStirlingReal (s h p q : ℝ) (n k : ℕ) :
    (genPqStirlingReal s h p q n k : ℂ) = genPqStirling s p q (h : ℂ) n k :=
  ofReal_genPqStirlingTwoBaseReal s h p p q n k
@[grind =] theorem genPqStirling_zero_zero (s p q : ℝ) (h : ℂ) :
    genPqStirling s p q h 0 0 = 1 := by rfl
@[grind =] theorem genPqStirling_zero_succ (s p q : ℝ) (h : ℂ) (k : ℕ) :
    genPqStirling s p q h 0 (k + 1) = 0 := by rfl
@[simp, grind =] theorem genPqStirling_succ_zero (s p q : ℝ) (h : ℂ) (n : ℕ) :
    genPqStirling s p q h (n + 1) 0 = 0 := by rfl
@[simp] theorem genPqStirling_eq_zero_of_lt (s p q : ℝ) (h : ℂ) {n k : ℕ} (hkn : n < k) :
    genPqStirling s p q h n k = 0 := genPqStirlingTwoBase_eq_zero_of_lt s p p q h hkn
@[simp] theorem genPqStirling_self (s p q : ℝ) (h : ℂ) (n : ℕ) :
    genPqStirling s p q h n n = (q : ℂ) ^ Nat.choose n 2 := genPqStirlingTwoBase_self s p p q h n
@[grind =] theorem genPqStirlingReal_zero_zero (s h p q : ℝ) :
    genPqStirlingReal s h p q 0 0 = 1 := by rfl
@[grind =] theorem genPqStirlingReal_zero_succ (s h p q : ℝ) (k : ℕ) :
    genPqStirlingReal s h p q 0 (k + 1) = 0 := by rfl
@[simp, grind =] theorem genPqStirlingReal_succ_zero (s h p q : ℝ) (n : ℕ) :
    genPqStirlingReal s h p q (n + 1) 0 = 0 := by rfl
@[simp] theorem genPqStirlingReal_eq_zero_of_lt (s h p q : ℝ) {n k : ℕ} (hkn : n < k) :
    genPqStirlingReal s h p q n k = 0 := genPqStirlingTwoBaseReal_eq_zero_of_lt s h p p q hkn
@[simp] theorem genPqStirlingReal_self (s h p q : ℝ) (n : ℕ) :
    genPqStirlingReal s h p q n n = q ^ Nat.choose n 2 :=
  genPqStirlingTwoBaseReal_self s h p p q n
/-- Generalized $(p, q)$-Bell polynomials $\mathfrak{B}_{s; h \mid n; p, q}(x)$. -/
noncomputable def genPqBellPoly (s p q : ℝ) (h : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), genPqStirling s p q h n k * x ^ k
theorem genPqBellPoly_def (s p q : ℝ) (h : ℂ) (n : ℕ) (x : ℂ) :
    genPqBellPoly s p q h n x =
      ∑ k ∈ Finset.range (n + 1), genPqStirling s p q h n k * x ^ k := by rfl
/-- Generalized $(p, q)$-Bell numbers $\mathfrak{B}_{s; h}(n \mid p, q)$. -/
noncomputable def genPqBellNumber (s p q : ℝ) (h : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), genPqStirling s p q h n k
theorem genPqBellNumber_def (s p q : ℝ) (h : ℂ) (n : ℕ) :
    genPqBellNumber s p q h n = ∑ k ∈ Finset.range (n + 1), genPqStirling s p q h n k := by rfl
/-- Rescaled two-base real generalized $(p, q)$-Stirling numbers. -/
noncomputable def tildeGenPqStirlingTwoBaseReal (s h p₁ p₂ q : ℝ) (n k : ℕ) : ℝ :=
  p₁ ^ Nat.choose k 2 * genPqStirlingTwoBaseReal s h p₁ p₂ q n k
theorem tildeGenPqStirlingTwoBaseReal_def (s h p₁ p₂ q : ℝ) (n k : ℕ) :
    tildeGenPqStirlingTwoBaseReal s h p₁ p₂ q n k =
      p₁ ^ Nat.choose k 2 * genPqStirlingTwoBaseReal s h p₁ p₂ q n k := by rfl
/-- Rescaled two-base real generalized $(p, q)$-Bell polynomials. -/
noncomputable def tildeGenPqBellPolyTwoBaseReal (s h p₁ p₂ q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), tildeGenPqStirlingTwoBaseReal s h p₁ p₂ q n k * x ^ k
theorem tildeGenPqBellPolyTwoBaseReal_def (s h p₁ p₂ q : ℝ) (n : ℕ) (x : ℝ) :
    tildeGenPqBellPolyTwoBaseReal s h p₁ p₂ q n x =
      ∑ k ∈ Finset.range (n + 1), tildeGenPqStirlingTwoBaseReal s h p₁ p₂ q n k * x ^ k := by rfl
/-- Rescaled two-base real generalized $(p, q)$-Bell numbers. -/
noncomputable def tildeGenPqBellNumberTwoBaseReal (s h p₁ p₂ q : ℝ) (n : ℕ) : ℝ :=
  tildeGenPqBellPolyTwoBaseReal s h p₁ p₂ q n 1
theorem tildeGenPqBellNumberTwoBaseReal_def (s h p₁ p₂ q : ℝ) (n : ℕ) :
    tildeGenPqBellNumberTwoBaseReal s h p₁ p₂ q n =
      tildeGenPqBellPolyTwoBaseReal s h p₁ p₂ q n 1 := by rfl
/-- Rescaled single-base real generalized $(p, q)$-Stirling numbers. -/
noncomputable def tildeGenPqStirlingReal (s h p q : ℝ) (n k : ℕ) : ℝ :=
  tildeGenPqStirlingTwoBaseReal s h p p q n k
theorem tildeGenPqStirlingReal_def (s h p q : ℝ) (n k : ℕ) :
    tildeGenPqStirlingReal s h p q n k = tildeGenPqStirlingTwoBaseReal s h p p q n k := by rfl
/-- Rescaled single-base real generalized $(p, q)$-Bell polynomials. -/
noncomputable def tildeGenPqBellPolyReal (s h p q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  tildeGenPqBellPolyTwoBaseReal s h p p q n x
theorem tildeGenPqBellPolyReal_def (s h p q : ℝ) (n : ℕ) (x : ℝ) :
    tildeGenPqBellPolyReal s h p q n x = tildeGenPqBellPolyTwoBaseReal s h p p q n x := by rfl
/-- Rescaled single-base real generalized $(p, q)$-Bell numbers. -/
noncomputable def tildeGenPqBellNumberReal (s h p q : ℝ) (n : ℕ) : ℝ :=
  tildeGenPqBellNumberTwoBaseReal s h p p q n
theorem tildeGenPqBellNumberReal_def (s h p q : ℝ) (n : ℕ) :
    tildeGenPqBellNumberReal s h p q n = tildeGenPqBellNumberTwoBaseReal s h p p q n := by rfl

/-- Right boundary condition $\mathfrak{S}_{s;h}(n, 0 \mid p, q) = \delta_{n, 0}$. -/
theorem genPqStirling_zero_right (s p q : ℝ) (h : ℂ) (n : ℕ) :
    genPqStirling s p q h n 0 = if n = 0 then 1 else 0 := by cases n <;> rfl

/-- Left boundary condition $\mathfrak{S}_{s;h}(0, k \mid p, q) = \delta_{0, k}$. -/
theorem genPqStirling_zero_left (s p q : ℝ) (h : ℂ) (k : ℕ) :
    genPqStirling s p q h 0 k = if k = 0 then 1 else 0 := by cases k <;> rfl

/-- Theorem 3.5 (Eq. (42)): recurrence for $\mathfrak{S}_{s; h}(n + 1, k \mid p, q)$ for
$k \ge 1$. -/
theorem genPqStirling_succ_of_pos (s p q : ℝ) (h : ℂ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    genPqStirling s p q h (n + 1) k =
      ((p ^ ((n : ℝ) - (k : ℝ) + 1) *
          q ^ (s * ((n : ℝ) - (k : ℝ) + 1) + (k : ℝ) - 1) : ℝ) : ℂ) *
        genPqStirling s p q h n (k - 1) +
      h * (QCalculus.pqNumber p q (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) : ℂ) *
        genPqStirling s p q h n k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  by_cases hle : k ≤ n
  · rw [genPqStirling_def, genPqStirlingTwoBase_succ_succ, ← genPqStirling_def,
      ← genPqStirling_def, Nat.add_sub_cancel,
      show s * ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) + ((k + 1 : ℕ) : ℝ) - 1 =
        s * ((n : ℝ) - (k : ℝ)) + (k : ℝ) by push_cast; ring,
      show (n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) by push_cast [hle]; ring,
      Real.rpow_natCast, show s * ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) + ((k + 1 : ℕ) : ℝ) =
        s * ((n : ℝ) - (k + 1 : ℝ)) + (k + 1 : ℝ) by push_cast; rfl]
  · rw [genPqStirling_eq_zero_of_lt s p q h (by omega), Nat.add_sub_cancel,
      genPqStirling_eq_zero_of_lt s p q h (by omega),
      genPqStirling_eq_zero_of_lt s p q h (by omega)]; simp

/-- Examples 3.4 ($n = 1$): $\mathfrak{S}_{s;h}(1, 1 \mid p, q) = 1$. -/
theorem genPqStirling_one_one (s p q : ℝ) (h : ℂ) :
    genPqStirling s p q h 1 1 = 1 := by simp
@[simp] theorem genPqBellNumber_one (s p q : ℝ) (h : ℂ) : genPqBellNumber s p q h 1 = 1 := by
  simp [genPqBellNumber_def, Finset.sum_range_succ]
/-- Examples 3.4 ($n = 2$): $\mathfrak{S}_{s;h}(2, 1 \mid p, q) = h$ for $p \neq q$. -/
theorem genPqStirling_two_one (s : ℝ) {p q : ℝ} (hpq : p ≠ q) (h : ℂ) :
    genPqStirling s p q h 2 1 = h := by
  rw [genPqStirling_def, genPqStirlingTwoBase_succ_succ]; simp [QCalculus.pqNumber_one hpq]
/-- Examples 3.4 ($n = 2$): $\mathfrak{S}_{s;h}(2, 2 \mid p, q) = q$. -/
theorem genPqStirling_two_two (s p q : ℝ) (h : ℂ) :
    genPqStirling s p q h 2 2 = (q : ℂ) := by simp
/-- Examples 3.4 ($n = 2$): $\mathfrak{B}_{s;h}(2 \mid p, q) = h + q$ for $p \neq q$. -/
theorem genPqBellNumber_two (s : ℝ) {p q : ℝ} (hpq : p ≠ q) (h : ℂ) :
    genPqBellNumber s p q h 2 = h + (q : ℂ) := by
  simp [genPqBellNumber_def, Finset.sum_range_succ, genPqStirling_two_one s hpq h]
/-- Examples 3.4 ($n = 3$): $\mathfrak{S}_{s;h}(3, 1 \mid p, q) = h^2 [s+1]_{p,q}$ for
$p \neq q$. -/
theorem genPqStirling_three_one (s : ℝ) {p q : ℝ} (hpq : p ≠ q) (h : ℂ) :
    genPqStirling s p q h 3 1 = h ^ 2 * (QCalculus.pqNumber p q (s + 1) : ℂ) := by
  have h21 : genPqStirlingTwoBase s p p q h 2 1 = h := genPqStirling_two_one s hpq h
  rw [genPqStirling_def, genPqStirlingTwoBase_succ_succ, h21, genPqStirlingTwoBase_succ_zero]
  norm_num; ring
/-- Examples 3.4 ($n = 3$): $\mathfrak{S}_{s;h}(3, 2 \mid p, q) = h q ([2]_{p,q} + p q^s)$ for
$q > 0$, $p \neq q$. -/
theorem genPqStirling_three_two (s : ℝ) {p q : ℝ} (hq : 0 < q) (hpq : p ≠ q) (h : ℂ) :
    genPqStirling s p q h 3 2 =
      h * (q : ℂ) * ((QCalculus.pqNumber p q 2 : ℂ) + (p : ℂ) * ((q ^ s : ℝ) : ℂ)) := by
  have h21 : genPqStirlingTwoBase s p p q h 2 1 = h := genPqStirling_two_one s hpq h
  have h22 : genPqStirlingTwoBase s p p q h 2 2 = (q : ℂ) := genPqStirling_two_two s p q h
  rw [genPqStirling_def, genPqStirlingTwoBase_succ_succ, h21, h22]
  norm_num [Real.rpow_add hq s 1]; ring
/-- Examples 3.4 ($n = 3$): $\mathfrak{S}_{s;h}(3, 3 \mid p, q) = q^3$. -/
theorem genPqStirling_three_three (s p q : ℝ) (h : ℂ) :
    genPqStirling s p q h 3 3 = (q : ℂ) ^ 3 := by simp
/-- Examples 3.4 ($n = 3$): evaluation of $\mathfrak{B}_{s;h}(3 \mid p, q)$ for $q > 0$,
$p \neq q$. -/
theorem genPqBellNumber_three (s : ℝ) {p q : ℝ} (hq : 0 < q) (hpq : p ≠ q) (h : ℂ) :
    genPqBellNumber s p q h 3 =
      (q : ℂ) ^ 3 + h * (q : ℂ) * ((QCalculus.pqNumber p q 2 : ℂ) + ((q ^ s : ℝ) : ℂ) * (p : ℂ)) +
        h ^ 2 * (QCalculus.pqNumber p q (s + 1) : ℂ) := by
  simp only [genPqBellNumber_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, genPqStirling_succ_zero, genPqStirling_three_one s hpq h,
    genPqStirling_three_two s hq hpq h, genPqStirling_three_three]; ring

/-- Two-base $h$-homogeneity: $\mathfrak{S}_{s; h}(n, k \mid p_1, p_2, q) =
h^{n - k} \mathfrak{S}_{s; 1}(n, k \mid p_1, p_2, q)$ for $k \le n$. -/
theorem genPqStirlingTwoBase_eq_pow_mul_one (s p₁ p₂ q : ℝ) (h : ℂ) {n k : ℕ} (hk : k ≤ n) :
    genPqStirlingTwoBase s p₁ p₂ q h n k =
      h ^ (n - k) * genPqStirlingTwoBase s p₁ p₂ q 1 n k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with | zero => simp | succ k =>
      have hk' : k ≤ n := Nat.le_of_succ_le_succ hk
      rw [genPqStirlingTwoBase_succ_succ, genPqStirlingTwoBase_succ_succ,
        Nat.succ_sub_succ_eq_sub, ih hk']
      rcases eq_or_lt_of_le hk' with rfl | hlt
      · simp
      · rw [ih (Nat.succ_le_of_lt hlt), show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
/-- Corollary 3.6:
$\mathfrak{S}_{s; h}(n, k \mid p, q) = h^{n - k} \mathfrak{S}_{s; 1}(n, k \mid p, q)$
for $k \le n$. -/
theorem genPqStirling_eq_pow_mul_one (s p q : ℝ) (h : ℂ) {n k : ℕ} (hk : k ≤ n) :
    genPqStirling s p q h n k = h ^ (n - k) * genPqStirling s p q 1 n k :=
  genPqStirlingTwoBase_eq_pow_mul_one s p p q h hk
/-- Integer-exponent variant of Corollary 3.6 valid for all $n, k \in \mathbb{N}$ (both sides
vanish when $n < k$). -/
theorem genPqStirling_eq_zpow_mul_one (s p q : ℝ) (h : ℂ) (n k : ℕ) :
    genPqStirling s p q h n k = h ^ ((n : ℤ) - (k : ℤ)) * genPqStirling s p q 1 n k := by
  by_cases hk : k ≤ n
  · rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast]
    exact genPqStirling_eq_pow_mul_one s p q h hk
  · simp [genPqStirling_eq_zero_of_lt, show n < k by omega]
/-- Remark 3.7: specialization $\mathfrak{S}_{0; 1}(n, k \mid p, q) = S_{p,q}(n, k)$ for
$p \neq q$. -/
theorem genPqStirlingReal_zero_one {p q : ℝ} (hpq : p ≠ q) (n k : ℕ) :
    genPqStirlingReal 0 1 p q n k = pqStirlingSecond p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k with | zero => simp | succ k =>
      rw [genPqStirlingReal_def, genPqStirlingTwoBaseReal_succ_succ, pqStirlingSecond_succ_succ]
      simp only [← genPqStirlingReal_def, ih, zero_mul, zero_add, Real.rpow_natCast, one_mul]
      rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl,
        QCalculus.pqNumber_natCast hpq (k + 1)]
/-- Specialization of the rescaled two-base generalized Stirling numbers at $(s, h, p_1, p_2) =
(0, 1, p, p)$ to $\tilde{S}_{p,q}(n, k)$ for $p \neq q$. -/
theorem tildeGenPqStirlingTwoBaseReal_zero_one {p q : ℝ} (hpq : p ≠ q) (n k : ℕ) :
    tildeGenPqStirlingTwoBaseReal 0 1 p p q n k = tildePqStirlingSecond p q n k := by
  rw [tildeGenPqStirlingTwoBaseReal_def, tildePqStirlingSecond_def,
    ← genPqStirlingReal_def, genPqStirlingReal_zero_one hpq]
/-- Specialization $\tilde{\mathfrak{S}}_{0; 1}(n, k \mid p, q) = \tilde{S}_{p,q}(n, k)$ for
$p \neq q$. -/
theorem tildeGenPqStirlingReal_zero_one {p q : ℝ} (hpq : p ≠ q) (n k : ℕ) :
    tildeGenPqStirlingReal 0 1 p q n k = tildePqStirlingSecond p q n k :=
  tildeGenPqStirlingTwoBaseReal_zero_one hpq n k

private lemma mul_pow_of_comm_smul {A : Type*} [Ring A] [Algebra ℂ A] {u w : A} {p₁ : ℝ}
    (huw : u * w = (p₁ : ℂ) • (w * u)) (m : ℕ) :
    u * w ^ m = ((p₁ : ℂ) ^ m) • (w ^ m * u) := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, huw, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, ← pow_succ]

private lemma mul_pow_of_pqWeyl_twoBase_aux {A : Type*} [Ring A] [Algebra ℂ A] {u w : A}
    {vPow : ℝ → A} (hv0 : vPow 0 = 1) (hv_add : ∀ a b : ℝ, vPow (a + b) = vPow a * vPow b)
    {s p₁ p₂ q : ℝ} {h : ℂ}
    (hu_cone : ∀ a b : ℕ, u * vPow (s * (a : ℝ) + (b : ℝ)) -
      ((q ^ (s * (a : ℝ) + (b : ℝ)) : ℝ) : ℂ) • (vPow (s * (a : ℝ) + (b : ℝ)) * u) =
      (h * (QCalculus.pqNumber p₂ q (s * (a : ℝ) + (b : ℝ)) : ℂ)) •
        (vPow (s + (s * (a : ℝ) + (b : ℝ)) - 1) * w))
    (huw : u * w = (p₁ : ℂ) • (w * u)) (n : ℕ) :
    (vPow 1 * u) ^ n = ∑ k ∈ Finset.range (n + 1), genPqStirlingTwoBase s p₁ p₂ q h n k •
      (vPow (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) * w ^ (n - k) * u ^ k) := by
  induction n with | zero => simp [hv0] | succ n ih =>
    let α (m j : ℝ) : ℝ := s * (m - j) + j
    rw [pow_succ', ih, Finset.mul_sum]
    let Aterm (k : ℕ) : A := (((p₁ ^ (n - k) * q ^ α n k : ℝ) : ℂ) *
      genPqStirlingTwoBase s p₁ p₂ q h n k) •
        (vPow (α (n + 1) (k + 1)) * w ^ (n - k) * u ^ (k + 1))
    let Bterm (k : ℕ) : A := (h * (QCalculus.pqNumber p₂ q (α n k) : ℂ) *
      genPqStirlingTwoBase s p₁ p₂ q h n k) •
        (vPow (α ((n + 1 : ℕ) : ℝ) k) * w ^ (n + 1 - k) * u ^ k)
    have hstep : ∀ k ∈ Finset.range (n + 1), (vPow 1 * u) *
        (genPqStirlingTwoBase s p₁ p₂ q h n k • (vPow (α n k) * w ^ (n - k) * u ^ k)) =
        Aterm k + Bterm k := by
      intro k hk
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hu_k := sub_eq_iff_eq_add'.mp (hu_cone (n - k) k); rw [Nat.cast_sub hle] at hu_k
      have hvA : vPow 1 * vPow (α n k) = vPow (α (n + 1) (k + 1)) := by
        rw [← hv_add]; congr 1; dsimp [α]; ring
      have hvB : vPow 1 * vPow (s + α n k - 1) = vPow (α ((n + 1 : ℕ) : ℝ) k) := by
        rw [← hv_add]; congr 1; dsimp [α]; push_cast; ring
      rw [mul_smul_comm]
      have hprod : (vPow 1 * u) * (vPow (α n k) * w ^ (n - k) * u ^ k) =
          ((p₁ ^ (n - k) * q ^ α n k : ℝ) : ℂ) •
            (vPow (α (n + 1) (k + 1)) * w ^ (n - k) * u ^ (k + 1)) +
          (h * (QCalculus.pqNumber p₂ q (α n k) : ℂ)) •
            (vPow (α ((n + 1 : ℕ) : ℝ) k) * w ^ (n + 1 - k) * u ^ k) := by
        dsimp only [α]
        rw [mul_assoc (vPow 1) u _, ← mul_assoc u _ _, ← mul_assoc u (vPow _) _, hu_k,
          add_mul, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
          smul_mul_assoc, mul_smul_comm, mul_smul_comm]
        simp only [← mul_assoc]
        rw [hvA, hvB, mul_assoc (vPow _) u (w ^ (n - k)), mul_pow_of_comm_smul huw (n - k),
          mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc (vPow _) w (w ^ (n - k)),
          ← pow_succ' w (n - k), show n - k + 1 = n + 1 - k by omega]
        simp only [mul_assoc, ← pow_succ' u k]; push_cast; congr 1; congr 1; ring
      rw [hprod, smul_add, smul_smul, smul_smul]; dsimp only [Aterm, Bterm]
      congr 1 <;> (congr 1; ring)
    have hBsplit :
        ∑ k ∈ Finset.range (n + 1), Bterm k = ∑ k ∈ Finset.range (n + 1), Bterm (k + 1) := by
      have hB0 : Bterm 0 = 0 := by cases n <;> simp [Bterm, α]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), Bterm k),
        ← show Bterm (n + 1) = 0 by simp [Bterm], ← Finset.sum_range_succ,
        Finset.sum_range_succ', hB0, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hBsplit, ← Finset.sum_add_distrib]
    symm; rw [Finset.sum_range_succ']
    simp only [genPqStirlingTwoBase_succ_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [Aterm, Bterm, α]
    rw [Nat.succ_sub_succ_eq_sub, genPqStirlingTwoBase_succ_succ, add_smul]; push_cast; congr 1

/-- Abstract two-base normal ordering for $(V U)^n$ in any complex associative algebra under
two-base Weyl--Fibonacci commutation relations. -/
theorem mul_pow_of_pqWeyl_twoBase {A : Type*} [Ring A] [Algebra ℂ A] {u w : A} {vPow : ℝ → A}
    (hv0 : vPow 0 = 1) (hv_add : ∀ a b : ℝ, vPow (a + b) = vPow a * vPow b)
    {s p₁ p₂ q : ℝ} {h : ℂ}
    (hu_vpow : ∀ α : ℝ, u * vPow α - ((q ^ α : ℝ) : ℂ) • (vPow α * u) =
      (h * (QCalculus.pqNumber p₂ q α : ℂ)) • (vPow (s + α - 1) * w))
    (huw : u * w = (p₁ : ℂ) • (w * u)) (n : ℕ) :
    (vPow 1 * u) ^ n = ∑ k ∈ Finset.range (n + 1), genPqStirlingTwoBase s p₁ p₂ q h n k •
      (vPow (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) * w ^ (n - k) * u ^ k) :=
  mul_pow_of_pqWeyl_twoBase_aux hv0 hv_add (fun _ _ ↦ hu_vpow _) huw n

/-- Abstract single-base normal ordering for $(V U)^n$ when $p_1 = p_2 = p$. -/
theorem mul_pow_of_pqWeyl {A : Type*} [Ring A] [Algebra ℂ A] {u w : A} {vPow : ℝ → A}
    (hv0 : vPow 0 = 1) (hv_add : ∀ a b : ℝ, vPow (a + b) = vPow a * vPow b)
    {s p q : ℝ} {h : ℂ}
    (hu_vpow : ∀ α : ℝ, u * vPow α - ((q ^ α : ℝ) : ℂ) • (vPow α * u) =
      (h * (QCalculus.pqNumber p q α : ℂ)) • (vPow (s + α - 1) * w))
    (huw : u * w = (p : ℂ) • (w * u)) (n : ℕ) :
    (vPow 1 * u) ^ n = ∑ k ∈ Finset.range (n + 1), genPqStirling s p q h n k •
      (vPow (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) * w ^ (n - k) * u ^ k) :=
  mul_pow_of_pqWeyl_twoBase hv0 hv_add hu_vpow huw n

/-- Normal ordering of $(V U)^n$ for integer exponent $s = m \in \mathbb{N}$ when $U$ and $W_p$
commute as $U W_p = p W_p U$. -/
theorem mul_pow_of_pqWeyl_nat {A : Type*} [Ring A] [Algebra ℂ A] {u w : A} {vPow : ℝ → A}
    (hv0 : vPow 0 = 1) (hv_add : ∀ a b : ℝ, vPow (a + b) = vPow a * vPow b)
    (m : ℕ) {p q : ℝ} (hpq : p ≠ q) {h : ℂ}
    (huv : u * vPow 1 - (q : ℂ) • (vPow 1 * u) = h • (vPow (m : ℝ) * w))
    (hwv : w * vPow 1 = (p : ℂ) • (vPow 1 * w)) (huw : u * w = (p : ℂ) • (w * u)) (n : ℕ) :
    (vPow 1 * u) ^ n = ∑ k ∈ Finset.range (n + 1), genPqStirling (m : ℝ) p q h n k •
      (vPow ((m : ℝ) * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) * w ^ (n - k) * u ^ k) := by
  refine mul_pow_of_pqWeyl_twoBase_aux hv0 hv_add (fun a b ↦ ?_) huw n
  have hcast : (m : ℝ) * (a : ℝ) + (b : ℝ) = ((m * a + b : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, vPow_natCast hv0 hv_add (m * a + b), Real.rpow_natCast, Complex.ofReal_pow]
  exact comm_pow_of_pqWeyl_pqNumber hv0 hv_add hpq huv hwv (m * a + b)

/-- Real-exponent coordinate multiplication endomorphism on $(0, \infty)$. -/
noncomputable def posRpowMulEnd (α : ℝ) : Module.End ℂ ({x : ℝ // 0 < x} → ℂ) where
  toFun f x := ((x.1 ^ α : ℝ) : ℂ) * f x
  map_add' f g := by ext x; simp [Pi.add_apply, mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
@[simp] theorem posRpowMulEnd_apply (α : ℝ) (f : {x : ℝ // 0 < x} → ℂ) (x : {x : ℝ // 0 < x}) :
    posRpowMulEnd α f x = ((x.1 ^ α : ℝ) : ℂ) * f x := by rfl
theorem posRpowMulEnd_zero : posRpowMulEnd 0 = 1 := by ext f x; simp
theorem posRpowMulEnd_add (a b : ℝ) :
    posRpowMulEnd (a + b) = posRpowMulEnd a * posRpowMulEnd b := by
  ext f x; simp [Real.rpow_add x.2, mul_assoc]
/-- Fibonacci scaling endomorphism $(W_p f)(x) = f(p x)$ on $(0, \infty)$ for $p > 0$. -/
def posFibScaleEnd {p : ℝ} (hp : 0 < p) : Module.End ℂ ({x : ℝ // 0 < x} → ℂ) where
  toFun f x := f ⟨p * x.1, mul_pos hp x.2⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
@[simp] theorem posFibScaleEnd_apply {p : ℝ} (hp : 0 < p) (f : {x : ℝ // 0 < x} → ℂ)
    (x : {x : ℝ // 0 < x}) : posFibScaleEnd hp f x = f ⟨p * x.1, mul_pos hp x.2⟩ := by rfl
private noncomputable def extPos (f : {x : ℝ // 0 < x} → ℂ) (z : ℂ) : ℂ :=
  if hz : 0 < z.re then f ⟨z.re, hz⟩ else 0
private lemma pqDeriv_extPos {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f : {x : ℝ // 0 < x} → ℂ) (x : {x : ℝ // 0 < x}) :
    QCalculus.pqDeriv (p : ℂ) (q : ℂ) (extPos f) (x.1 : ℂ) =
      (f ⟨p * x.1, mul_pos hp x.2⟩ - f ⟨q * x.1, mul_pos hq x.2⟩) /
        (((p - q) * x.1 : ℝ) : ℂ) := by
  rw [QCalculus.pqDeriv_of_ne_zero (Complex.ofReal_ne_zero.mpr x.2.ne'),
    ← Complex.ofReal_mul p x.1, ← Complex.ofReal_mul q x.1]
  simp [extPos, Complex.ofReal_re, mul_pos hp x.2, mul_pos hq x.2]
/-- Post-quantum $(p, q)$-derivative endomorphism on $(0, \infty)$ for $p, q > 0$. -/
noncomputable def posPqDerivEnd {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Module.End ℂ ({x : ℝ // 0 < x} → ℂ) where
  toFun f x := QCalculus.pqDeriv (p : ℂ) (q : ℂ) (extPos f) (x.1 : ℂ)
  map_add' f g := by ext x; simp only [pqDeriv_extPos hp hq, Pi.add_apply]; ring
  map_smul' c f := by
    ext x; simp only [pqDeriv_extPos hp hq, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring
@[simp] theorem posPqDerivEnd_apply {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f : {x : ℝ // 0 < x} → ℂ) (x : {x : ℝ // 0 < x}) :
    posPqDerivEnd hp hq f x = (f ⟨p * x.1, mul_pos hp x.2⟩ - f ⟨q * x.1, mul_pos hq x.2⟩) /
      (((p - q) * x.1 : ℝ) : ℂ) := pqDeriv_extPos hp hq f x
/-- Deformed post-quantum operator $U = h V^s D_{p,q}$ on $(0, \infty)$. -/
noncomputable def posDeformedPqDerivEnd (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : ℂ) :
    Module.End ℂ ({x : ℝ // 0 < x} → ℂ) := h • (posRpowMulEnd s * posPqDerivEnd hp hq)
theorem posDeformedPqDerivEnd_def (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : ℂ) :
    posDeformedPqDerivEnd s hp hq h = h • (posRpowMulEnd s * posPqDerivEnd hp hq) := by rfl
@[simp] theorem posDeformedPqDerivEnd_apply (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : ℂ)
    (f : {x : ℝ // 0 < x} → ℂ) (x : {x : ℝ // 0 < x}) :
    posDeformedPqDerivEnd s hp hq h f x =
      h * ((x.1 ^ s : ℝ) : ℂ) * posPqDerivEnd hp hq f x := by
  simp only [posDeformedPqDerivEnd_def, LinearMap.smul_apply, mul_apply_eq_comp, Pi.smul_apply,
    smul_eq_mul, posRpowMulEnd_apply, posPqDerivEnd_apply, mul_assoc]
private lemma posFibScaleEnd_mul_posRpowMulEnd {p : ℝ} (hp : 0 < p) (α : ℝ) :
    posFibScaleEnd hp * posRpowMulEnd α =
      ((p ^ α : ℝ) : ℂ) • (posRpowMulEnd α * posFibScaleEnd hp) := by
  ext f x; simp [Real.mul_rpow hp.le x.2.le, mul_assoc]
/-- Weyl--Fibonacci commutation between $U = h X^s D_{p,q}$ and $X^\alpha$ on $(0, \infty)$. -/
theorem posDeformedPqDerivEnd_comm_posRpowMulEnd (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (h : ℂ) (α : ℝ) :
    posDeformedPqDerivEnd s hp hq h * posRpowMulEnd α -
        ((q ^ α : ℝ) : ℂ) • (posRpowMulEnd α * posDeformedPqDerivEnd s hp hq h) =
      (h * (QCalculus.pqNumber p q α : ℂ)) • (posRpowMulEnd (s + α - 1) * posFibScaleEnd hp) := by
  ext f x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, posDeformedPqDerivEnd_apply, posPqDerivEnd_apply,
    posRpowMulEnd_apply, posFibScaleEnd_apply, Real.mul_rpow hp.le x.2.le,
    Real.mul_rpow hq.le x.2.le, QCalculus.pqNumber_def, add_sub_assoc, Real.rpow_add x.2,
    Real.rpow_sub_one x.2.ne', Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]
  have hpq' : (p : ℂ) - (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hpq)
  field_simp [hpq', Complex.ofReal_ne_zero.mpr x.2.ne']; ring
/-- Exact commutation between $U = h X^s D_{p,q}$ and $W_p = N_p$ on $(0, \infty)$:
$U W_p = p^{1-s} W_p U$. -/
theorem posDeformedPqDerivEnd_comm_posFibScaleEnd (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ℂ) : posDeformedPqDerivEnd s hp hq h * posFibScaleEnd hp =
      ((p ^ (1 - s) : ℝ) : ℂ) • (posFibScaleEnd hp * posDeformedPqDerivEnd s hp hq h) := by
  ext f x
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    posDeformedPqDerivEnd_apply, posPqDerivEnd_apply, posFibScaleEnd_apply,
    Real.mul_rpow hp.le x.2.le, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one,
    Real.rpow_neg hp.le]
  have heq : (⟨p * (q * x.1), mul_pos hp (mul_pos hq x.2)⟩ : {t : ℝ // 0 < t}) =
      ⟨q * (p * x.1), mul_pos hq (mul_pos hp x.2)⟩ := by ext; ring
  rw [heq]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne',
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp s).ne']
/-- Operator-level Corollary 3.2 (Eq. (38)):
$D_{p,q} X^k - q^k X^k D_{p,q} = [k]_{p,q} X^{k-1} N_p$ in `Module.End ℂ` on $(0, \infty)$. -/
theorem cor_pqDeriv_coordMul_pow_end {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (k : ℕ) :
    posPqDerivEnd hp hq * (posRpowMulEnd 1) ^ k -
        ((q : ℂ) ^ k) • ((posRpowMulEnd 1) ^ k * posPqDerivEnd hp hq) =
      ((QCalculus.pqInt p q k : ℝ) : ℂ) • (posRpowMulEnd ((k : ℝ) - 1) * posFibScaleEnd hp) := by
  have h0 : posDeformedPqDerivEnd 0 hp hq 1 = posPqDerivEnd hp hq := by
    simp [posDeformedPqDerivEnd_def, posRpowMulEnd_zero]
  have huv : posPqDerivEnd hp hq * posRpowMulEnd 1 -
      (q : ℂ) • (posRpowMulEnd 1 * posPqDerivEnd hp hq) =
      (1 : ℂ) • (posRpowMulEnd 0 * posFibScaleEnd hp) := by
    simpa [h0, QCalculus.pqNumber_one hpq] using
      posDeformedPqDerivEnd_comm_posRpowMulEnd 0 hp hq hpq 1 1
  have hwv : posFibScaleEnd hp * posRpowMulEnd 1 =
      (p : ℂ) • (posRpowMulEnd 1 * posFibScaleEnd hp) := by
    simpa using posFibScaleEnd_mul_posRpowMulEnd hp 1
  simpa using comm_pow_of_pqWeyl posRpowMulEnd_zero posRpowMulEnd_add huv hwv k

/-- Corollary 3.2 (Eq. (38)):
$D_{p,q} (X^k f)(x) = q^k x^k D_{p,q} f(x) + [k]_{p,q} x^{k-1} (N_p f)(x)$ on $(0, \infty)$. -/
theorem cor_pqDeriv_coordMul_pow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (k : ℕ)
    (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    QCalculus.pqDeriv p q (QCalculus.coordMul^[k] f) x =
      q ^ k * x ^ k * QCalculus.pqDeriv p q f x +
        QCalculus.pqInt p q k * x ^ (k - 1) * QCalculus.fibScale p f x := by
  let fc : {t : ℝ // 0 < t} → ℂ := fun y ↦ (f y.1 : ℂ)
  have hreal_d : ∀ g : ℝ → ℝ, posPqDerivEnd hp hq (fun y ↦ (g y.1 : ℂ)) ⟨x, hx⟩ =
      ((QCalculus.pqDeriv p q g x : ℝ) : ℂ) := fun g ↦ by
    rw [posPqDerivEnd_apply, QCalculus.pqDeriv_of_ne_zero hx.ne']; push_cast; rfl
  have hend := congr_fun (LinearMap.congr_fun
    (cor_pqDeriv_coordMul_pow_end hp hq hpq k) fc) ⟨x, hx⟩
  have hfc : (posRpowMulEnd 1 ^ k) fc = fun y ↦ ((QCalculus.coordMul^[k] f) y.1 : ℂ) := by
    rw [← vPow_natCast posRpowMulEnd_zero posRpowMulEnd_add k]
    ext y; simp [fc, QCalculus.coordMul_iter_apply]
  have hpow : (posRpowMulEnd 1 ^ k) (posPqDerivEnd hp hq fc) ⟨x, hx⟩ =
      (x : ℂ) ^ k * ((QCalculus.pqDeriv p q f x : ℝ) : ℂ) := by
    rw [← vPow_natCast posRpowMulEnd_zero posRpowMulEnd_add k, posRpowMulEnd_apply, hreal_d]
    simp
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hfc, hreal_d, hpow, posRpowMulEnd_apply,
    posFibScaleEnd_apply, fc] at hend
  have hkpred : QCalculus.pqInt p q k * x ^ ((k : ℝ) - 1) =
      QCalculus.pqInt p q k * x ^ (k - 1) := by
    cases k with
    | zero => simp
    | succ k => push_cast; rw [add_sub_cancel_right, Real.rpow_natCast]
  have hreal := Complex.ofReal_inj.mp (show (((QCalculus.pqDeriv p q
      (QCalculus.coordMul^[k] f) x - q ^ k * x ^ k * QCalculus.pqDeriv p q f x : ℝ)) : ℂ) =
      ((QCalculus.pqInt p q k * x ^ ((k : ℝ) - 1) * f (p * x) : ℝ) : ℂ) by
    push_cast; linear_combination hend)
  rw [QCalculus.fibScale_apply, ← hkpred]; linarith

/-- Impossibility of a single-base realization on $(0, \infty)$ for $p > 0$, $p \neq 1$, $s \neq 0$,
and $h \neq 0$: no endomorphism $U$ satisfies both $U X - q X U = h X^s N_p$ and
$U N_p = p N_p U$. -/
theorem no_single_base_posEnd {p q s : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) (hs : s ≠ 0) {h : ℂ}
    (hh : h ≠ 0) (u : Module.End ℂ ({x : ℝ // 0 < x} → ℂ))
    (huv : u * posRpowMulEnd 1 - (q : ℂ) • (posRpowMulEnd 1 * u) =
      h • (posRpowMulEnd s * posFibScaleEnd hp)) :
    u * posFibScaleEnd hp ≠ (p : ℂ) • (posFibScaleEnd hp * u) := by
  intro huw
  have hwv : posFibScaleEnd hp * posRpowMulEnd 1 =
      (p : ℂ) • (posRpowMulEnd 1 * posFibScaleEnd hp) := by
    simpa using posFibScaleEnd_mul_posRpowMulEnd hp 1
  have heval := congr_fun (LinearMap.congr_fun
    (assoc_obstruction_single_p huv hwv (posFibScaleEnd_mul_posRpowMulEnd hp s) huw)
    (fun _ ↦ 1)) ⟨1, zero_lt_one⟩
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, sq, LinearMap.zero_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, posRpowMulEnd_apply, posFibScaleEnd_apply, Real.one_rpow,
    Complex.ofReal_one, mul_one, mul_eq_zero, Complex.ofReal_eq_zero] at heval
  rcases heval with (rfl | hsub) | rfl
  · exact hp.ne' rfl
  · have hlog := congr_arg Real.log (sub_eq_zero.mp hsub)
    rw [Real.log_rpow hp, Real.log_one, mul_eq_zero] at hlog
    rcases hlog with rfl | hlog
    · exact hs rfl
    · have hexp := congr_arg Real.exp hlog
      rw [Real.exp_log hp, Real.exp_zero] at hexp; exact hp1 hexp
  · exact hh rfl

/-- Two-base normal-ordering expansion of $(X \cdot h X^s D_{p,q})^n$ on $(0, \infty)$ with
bases $(p^{1-s}, p, q)$. -/
theorem posDeformedPqDerivEnd_normal_order (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (h : ℂ) (n : ℕ) :
    (posRpowMulEnd 1 * posDeformedPqDerivEnd s hp hq h) ^ n =
      ∑ k ∈ Finset.range (n + 1), genPqStirlingTwoBase s (p ^ (1 - s)) p q h n k •
        (posRpowMulEnd (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) *
          posFibScaleEnd hp ^ (n - k) * posDeformedPqDerivEnd s hp hq h ^ k) :=
  mul_pow_of_pqWeyl_twoBase posRpowMulEnd_zero posRpowMulEnd_add
    (posDeformedPqDerivEnd_comm_posRpowMulEnd s hp hq hpq h)
    (posDeformedPqDerivEnd_comm_posFibScaleEnd s hp hq h) n

private noncomputable def posPowerVec (β : ℝ) : {x : ℝ // 0 < x} → ℂ :=
  fun x ↦ ((x.1 ^ β : ℝ) : ℂ)
private lemma posDeformedPqDerivEnd_pow_posPowerVec (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (h : ℂ) (k : ℕ) (β : ℝ) :
    (posDeformedPqDerivEnd s hp hq h ^ k) (posPowerVec β) =
      (h ^ k * ∏ i ∈ Finset.range k, (QCalculus.pqNumber p q (β + (i : ℝ) * (s - 1)) : ℂ)) •
        posPowerVec (β + (k : ℝ) * (s - 1)) := by
  have hone : ∀ γ : ℝ, posDeformedPqDerivEnd s hp hq h (posPowerVec γ) =
      (h * (QCalculus.pqNumber p q γ : ℂ)) • posPowerVec (γ + (s - 1)) := fun γ ↦ by
    ext x
    have hpq' : (p : ℂ) - (q : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hpq)
    simp only [posDeformedPqDerivEnd_apply, posPqDerivEnd_apply, Pi.smul_apply, smul_eq_mul,
      posPowerVec, Real.mul_rpow hp.le x.2.le, Real.mul_rpow hq.le x.2.le, QCalculus.pqNumber_def,
      show γ + (s - 1) = s + γ - 1 by ring, add_sub_assoc, Real.rpow_add x.2,
      Real.rpow_sub_one x.2.ne', Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]
    field_simp [hpq', Complex.ofReal_ne_zero.mpr x.2.ne']
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hone, smul_smul, Finset.prod_range_succ,
      pow_succ, show β + (k : ℝ) * (s - 1) + (s - 1) = β + ((k + 1 : ℕ) : ℝ) * (s - 1) by
        push_cast; ring]; congr 1; ring
private lemma posFibScaleEnd_pow_posPowerVec {p : ℝ} (hp : 0 < p) (m : ℕ) (γ : ℝ) :
    (posFibScaleEnd hp ^ m) (posPowerVec γ) =
      ((p ^ ((m : ℝ) * γ) : ℝ) : ℂ) • posPowerVec γ := by
  induction m with | zero => simp | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul]; ext x
    simp only [Pi.smul_apply, smul_eq_mul, posFibScaleEnd_apply, posPowerVec,
      Real.mul_rpow hp.le x.2.le, show ((m + 1 : ℕ) : ℝ) * γ = (m : ℝ) * γ + γ by push_cast; ring,
      Real.rpow_add hp, Complex.ofReal_mul, mul_assoc]
private lemma eq_zero_of_sum_pow_eq_zero {n : ℕ} {d μ : ℕ → ℂ} (hinj : Function.Injective μ)
    (hsum : ∀ j ≤ n, ∑ k ∈ Finset.range (n + 1), d k * (μ j) ^ k = 0) : ∀ k ≤ n, d k = 0 := by
  let v : Fin (n + 1) → ℂ := fun i ↦ μ i.1; let w : Fin (n + 1) → ℂ := fun k ↦ d k.1
  have hdet : (Matrix.vandermonde v).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij ↦ Fin.ext (hinj hij)
  have hmul : (Matrix.vandermonde v).mulVec w = 0 := by
    ext i; change (∑ k : Fin (n + 1), v i ^ (k : ℕ) * w k) = 0
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ μ i.1 ^ k * d k) (n + 1)]
    simpa only [mul_comm (μ i.1 ^ _)] using hsum i.1 (Nat.lt_succ_iff.mp i.2)
  exact fun k hk ↦
    congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) ⟨k, Nat.lt_succ_of_le hk⟩

/-- Uniqueness of the two-base normal-ordering coefficients in `Module.End ℂ` on $(0, \infty)$
for $p, q > 0$, $p \neq q$, and $h \neq 0$. -/
theorem genPqStirlingTwoBase_unique_of_posEnd (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) {h : ℂ} (hh : h ≠ 0) (n : ℕ) (c : ℕ → ℂ)
    (hc : (posRpowMulEnd 1 * posDeformedPqDerivEnd s hp hq h) ^ n =
      ∑ k ∈ Finset.range (n + 1), c k • (posRpowMulEnd (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) *
        posFibScaleEnd hp ^ (n - k) * posDeformedPqDerivEnd s hp hq h ^ k)) :
    ∀ k ≤ n, c k = genPqStirlingTwoBase s (p ^ (1 - s)) p q h n k := by
  let d (k : ℕ) : ℂ := c k - genPqStirlingTwoBase s (p ^ (1 - s)) p q h n k
  let P (β : ℝ) (k : ℕ) : ℂ :=
    ((p ^ (((n - k : ℕ) : ℝ) * (β + (k : ℝ) * (s - 1))) : ℝ) : ℂ) * h ^ k *
      ∏ i ∈ Finset.range k, (QCalculus.pqNumber p q (β + (i : ℝ) * (s - 1)) : ℂ)
  have hdiff : ∑ k ∈ Finset.range (n + 1), d k •
      (posRpowMulEnd (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) *
        posFibScaleEnd hp ^ (n - k) * posDeformedPqDerivEnd s hp hq h ^ k) = 0 := by
    simp only [d, sub_smul, Finset.sum_sub_distrib, ← hc,
      posDeformedPqDerivEnd_normal_order s hp hq hpq h n, sub_self]
  have heval : ∀ β : ℝ, ∑ k ∈ Finset.range (n + 1), d k * P β k = 0 := fun β ↦ by
    have h0 := congr_fun (LinearMap.congr_fun hdiff (posPowerVec β)) ⟨1, zero_lt_one⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.zero_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      posDeformedPqDerivEnd_pow_posPowerVec s hp hq hpq h _ β, map_smul,
      posFibScaleEnd_pow_posPowerVec hp _ _, posRpowMulEnd_apply, posPowerVec, Real.one_rpow,
      Complex.ofReal_one, mul_one] at h0
    convert h0 using 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [P]; ring
  suffices hd0 : ∀ k ≤ n, d k = 0 from fun k hk ↦ sub_eq_zero.mp (hd0 k hk)
  by_cases hs : s = 1
  · subst hs
    let μ (j : ℕ) : ℂ := h * ((p ^ (-(j : ℝ)) : ℝ) : ℂ) * (QCalculus.pqNumber p q (j : ℝ) : ℂ)
    have hμinj : Function.Injective μ := fun i j hij ↦ by
      have hreal : ∀ m : ℕ, p ^ (-(m : ℝ)) * QCalculus.pqNumber p q (m : ℝ) =
          (1 - (q / p) ^ m) / (p - q) := fun m ↦ by
        rw [Real.rpow_neg hp.le, Real.rpow_natCast, QCalculus.pqNumber_def, Real.rpow_natCast,
          Real.rpow_natCast, div_pow]; field_simp [pow_ne_zero m hp.ne', sub_ne_zero.mpr hpq]
      have hij' : μ i = μ j := hij; simp only [μ] at hij'
      rw [mul_assoc h, mul_assoc h, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        mul_right_inj' hh, Complex.ofReal_inj, hreal i, hreal j,
        div_left_inj₀ (sub_ne_zero.mpr hpq), sub_right_inj] at hij'
      have hlog := congr_arg Real.log hij'; rw [Real.log_pow, Real.log_pow] at hlog
      have hlog_ne : Real.log (q / p) ≠ 0 := fun hz ↦ hpq (by
        have hexp := congr_arg Real.exp hz
        rw [Real.exp_log (div_pos hq hp), Real.exp_zero, div_eq_iff hp.ne', one_mul] at hexp
        exact hexp.symm)
      exact Nat.cast_injective (mul_right_cancel₀ hlog_ne hlog)
    refine eq_zero_of_sum_pow_eq_zero hμinj fun j _ ↦ ?_
    have hj := heval (j : ℝ)
    have hrew : ∑ k ∈ Finset.range (n + 1), d k * P (j : ℝ) k =
        ((p ^ ((n : ℝ) * (j : ℝ)) : ℝ) : ℂ) * ∑ k ∈ Finset.range (n + 1), d k * (μ j) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [P, μ]; simp only [sub_self, mul_zero, add_zero, Finset.prod_const,
        Finset.card_range]
      have hp_split : p ^ (((n - k : ℕ) : ℝ) * (j : ℝ)) =
          p ^ ((n : ℝ) * (j : ℝ)) * (p ^ (-(j : ℝ))) ^ k := by
        rw [Nat.cast_sub hle, ← Real.rpow_natCast _ k, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
        congr 1; ring
      rw [hp_split, Complex.ofReal_mul, Complex.ofReal_pow]; ring
    rw [hrew, mul_eq_zero] at hj
    exact hj.resolve_left (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne')
  · intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hj_eval := heval ((j : ℝ) * (1 - s))
      have hsum_single : ∑ k ∈ Finset.range (n + 1), d k * P ((j : ℝ) * (1 - s)) k =
          d j * P ((j : ℝ) * (1 - s)) j := by
        refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) fun hnot ↦
          absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [ih k hlt (by omega), zero_mul]
        · dsimp only [P]
          rw [Finset.prod_eq_zero (Finset.mem_range.mpr hgt) (by
            rw [show (j : ℝ) * (1 - s) + (j : ℝ) * (s - 1) = 0 by ring, QCalculus.pqNumber_zero,
              Complex.ofReal_zero]), mul_zero, mul_zero]
      rw [hsum_single, mul_eq_zero] at hj_eval
      refine hj_eval.resolve_right (mul_ne_zero (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne') (pow_ne_zero j hh)) ?_)
      refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ Complex.ofReal_ne_zero.mpr
        (QCalculus.pqNumber_ne_zero hp hq hpq ?_)
      have hilt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hi)
      rw [show (j : ℝ) * (1 - s) + (i : ℝ) * (s - 1) = ((j : ℝ) - (i : ℝ)) * (1 - s) by ring]
      exact mul_ne_zero (by linarith) (sub_ne_zero.mpr (Ne.symm hs))

/-- Pointwise uniqueness of the two-base normal-ordering coefficients on functions
$f : \mathbb{R} \to \mathbb{C}$ evaluated on $(0, \infty)$. -/
theorem genPqStirlingTwoBase_unique_of_pos (s : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) {h : ℂ} (hh : h ≠ 0) (n : ℕ) (c : ℕ → ℂ)
    (hc : ∀ (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x),
      (((posRpowMulEnd 1 * posDeformedPqDerivEnd s hp hq h) ^ n) (fun y ↦ f y.1)) ⟨x, hx⟩ =
        ∑ k ∈ Finset.range (n + 1),
          c k * ((posRpowMulEnd (s * ((n : ℝ) - (k : ℝ)) + (k : ℝ)) *
            posFibScaleEnd hp ^ (n - k) * posDeformedPqDerivEnd s hp hq h ^ k)
            (fun y ↦ f y.1)) ⟨x, hx⟩) :
    ∀ k ≤ n, c k = genPqStirlingTwoBase s (p ^ (1 - s)) p q h n k := by
  refine genPqStirlingTwoBase_unique_of_posEnd s hp hq hpq hh n c ?_
  ext g ⟨x, hx⟩
  let f : ℝ → ℂ := fun t ↦ if ht : 0 < t then g ⟨t, ht⟩ else 0
  have hfg : (fun y : {t : ℝ // 0 < t} ↦ f y.1) = g := by ext y; simp [f, y.2]
  have h1 := hc f hx; rw [hfg] at h1
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using h1

end Papers.arxiv_2106_12935
