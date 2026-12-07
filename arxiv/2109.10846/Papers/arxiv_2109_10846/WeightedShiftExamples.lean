module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shailesh Trivedi,
   "Bounded point evaluation for operators with the wandering subspace property",
   arXiv:2109.10846 (v2), https://arxiv.org/abs/2109.10846.
   Original paper copyright (c) 2021 Shailesh Trivedi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2109_10846.AnalyticBpe
public import Papers.arxiv_2109_10846.WeightedShiftBase

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Example 3.7: Weighted Shift on $\ell^2(\mathbb{N})$ Separating
$\mathbb{D}(0, r(T')^{-1})$ from $\mathrm{abpe}(T)$

Formalization under standard Lean axioms of Example 3.7 from Section 3 of Shailesh Trivedi,
*Bounded point evaluation for operators with the wandering subspace property*
(`arXiv:2109.10846v2`):

* The weight sequence `ex37Weight` ($\lambda_k = 1/2$ for $2^n + 1 \le k \le 3 \cdot 2^{n-1}$ with
  $n \ge 2$, and $1$ otherwise) and its Cauchy dual `ex37DualWeight`.
* The bounded operator `ex37Op` on $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℂ) 2`) defined by
  $T e_0 = \lambda_0 e_0 + \lambda_1 e_1$ and $T e_n = \lambda_{n+1} e_{n+1}$ for $n \ge 1$.
* Left-invertibility (`isLeftInvertible_ex37Op`), analyticity of $T'$
  (`isAnalyticOperator_cauchyDual_ex37Op`), the wandering subspace property
  (`hasWanderingSubspaceProperty_ex37Op`), and $\ker T^* = \mathbb{C}(e_0 - e_1)$
  (`ker_adjoint_ex37Op_eq_span`).
* Product identity (`prod_ex37DualWeight_eq`), exponent bound (`ex37_exponent_bound`), local
  spectral radius bound $r_{T'}(e_0 - e_1) \le 2^{2/3}$
  (`localSpectralRadius_cauchyDual_ex37Op_le`),
  spectral radius $r(T') = 2$ (`spectralRadius_cauchyDual_ex37Op`), and the strict disc inclusion
  $\mathbb{D}(0, r(T')^{-1}) \subsetneq \mathbb{D}(0, 2^{-2/3}) \subseteq \mathrm{abpe}(T)
  \subseteq \mathrm{bpe}(T)$ (`eball_inv_spectralRadius_ex37Op_ssubset`).

## Main declarations

* `Papers.arxiv_2109_10846.ex37Weight`, `Papers.arxiv_2109_10846.ex37DualWeight`,
  `Papers.arxiv_2109_10846.ex37Alpha`, `Papers.arxiv_2109_10846.ex37Op`
* `Papers.arxiv_2109_10846.isLeftInvertible_ex37Op`,
  `Papers.arxiv_2109_10846.isAnalyticOperator_cauchyDual_ex37Op`,
  `Papers.arxiv_2109_10846.hasWanderingSubspaceProperty_ex37Op`,
  `Papers.arxiv_2109_10846.ker_adjoint_ex37Op_eq_span`
* `Papers.arxiv_2109_10846.prod_ex37DualWeight_eq`,
  `Papers.arxiv_2109_10846.prod_ex37DualWeight_two_pow_one_ne`,
  `Papers.arxiv_2109_10846.ex37_exponent_bound`,
  `Papers.arxiv_2109_10846.localSpectralRadius_cauchyDual_ex37Op_le`,
  `Papers.arxiv_2109_10846.spectralRadius_cauchyDual_ex37Op`,
  `Papers.arxiv_2109_10846.eball_inv_spectralRadius_ex37Op_ssubset`

## Source correspondence

* Section 3, Example 3.7 (eqs. (3.3)–(3.4), `arXiv:2109.10846v2`, `main.tex`,
  lines 801–897): `ex37Weight`, `ex37DualWeight`, `ex37Alpha`, `ex37Op`,
  `isLeftInvertible_ex37Op`, `isAnalyticOperator_cauchyDual_ex37Op`,
  `hasWanderingSubspaceProperty_ex37Op`, `ker_adjoint_ex37Op_eq_span`, `prod_ex37DualWeight_eq`,
  `ex37_exponent_bound`, `localSpectralRadius_cauchyDual_ex37Op_le`,
  `spectralRadius_cauchyDual_ex37Op`, `eball_inv_spectralRadius_ex37Op_ssubset`.

## Formalization Notes

* In Example 3.7 (eq. (3.3), `main.tex`, lines 862–866), the product identity
  $\lambda'_1 \cdots \lambda'_n = 2^{2^{m_n - 1} + \alpha_{k_n}} / 8$ holds for $m_n \ge 2$
  ($n \ge 4$, `prod_ex37DualWeight_eq`), whereas at $m = 1$ ($n = 2$),
  $\lambda'_1 \lambda'_2 = 1/2 \ne 1/4$ (`prod_ex37DualWeight_two_pow_one_ne`); this finite-index
  threshold does not affect the asymptotic $\limsup_{n \to \infty}$ bound.
-/

public section

namespace Papers.arxiv_2109_10846

open ContinuousLinearMap Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

private noncomputable abbrev L2Nat := lp (fun _ : ℕ ↦ ℂ) 2

section Example37

/-- The weight sequence $(\lambda_k)_{k \in \mathbb{N}}$ of Example 3.7 (`arXiv:2109.10846v2`):
$\lambda_k = 1/2$ when $2^n + 1 \le k \le 3 \cdot 2^{n-1}$ for some $n \ge 2$, and $1$ otherwise. -/
noncomputable def ex37Weight (k : ℕ) : ℝ := by
  classical
  exact if ∃ n : ℕ, 2 ≤ n ∧ 2 ^ n + 1 ≤ k ∧ k ≤ 3 * 2 ^ (n - 1) then (1 / 2 : ℝ) else 1

/-- The Cauchy-dual weight sequence $(\lambda'_k)_{k \in \mathbb{N}}$ of Example 3.7:
$\lambda'_0 = \lambda'_1 = 1/2$ and $\lambda'_n = \lambda_n^{-1}$ for $n \ge 2$. -/
@[expose] noncomputable def ex37DualWeight : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | n + 2 => (ex37Weight (n + 2))⁻¹

@[simp] theorem ex37DualWeight_zero : ex37DualWeight 0 = 1 / 2 := rfl

@[simp] theorem ex37DualWeight_one : ex37DualWeight 1 = 1 / 2 := rfl

@[simp] theorem ex37DualWeight_add_two (n : ℕ) :
    ex37DualWeight (n + 2) = (ex37Weight (n + 2))⁻¹ := rfl

theorem ex37Weight_mem_Icc (k : ℕ) : ex37Weight k ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  classical
  rw [ex37Weight]; split_ifs <;> constructor <;> norm_num

theorem ex37Weight_pos (k : ℕ) : 0 < ex37Weight k :=
  lt_of_lt_of_le (by norm_num) (ex37Weight_mem_Icc k).1

theorem ex37Weight_eq_one_of_le_four {k : ℕ} (hk : k ≤ 4) : ex37Weight k = 1 := by
  classical
  rw [ex37Weight]; refine ite_eq_right_iff.mpr fun ⟨n, hn2, hlow, _⟩ ↦ ?_
  have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2; omega

theorem ex37Weight_eq_half_of_mem_block {n k : ℕ} (hn : 2 ≤ n)
    (hlow : 2 ^ n + 1 ≤ k) (hhigh : k ≤ 3 * 2 ^ (n - 1)) : ex37Weight k = 1 / 2 := by
  classical
  rw [ex37Weight]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨n, hn, hlow, hhigh⟩ hnot

theorem ex37Weight_eq_one_of_mem_upper_block {n k : ℕ} (hn : 2 ≤ n)
    (hlow : 3 * 2 ^ (n - 1) + 1 ≤ k) (hhigh : k ≤ 2 ^ (n + 1)) : ex37Weight k = 1 := by
  classical
  rw [ex37Weight]; refine ite_eq_right_iff.mpr fun ⟨m, hm2, hmlow, hmhigh⟩ ↦ ?_
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have : 2 ^ (m - 1) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by cases m with | zero => omega | succ m' => simp [pow_succ']
    omega
  · omega
  · have : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega); omega

theorem ex37DualWeight_mem_Icc_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ex37DualWeight k ∈ Set.Icc (1 : ℝ) 2 := by
  rcases k with _ | _ | m
  · omega
  · omega
  · simp only [ex37DualWeight]; obtain ⟨hlo, hhi⟩ := ex37Weight_mem_Icc (m + 2)
    refine ⟨(one_le_inv₀ (by linarith)).mpr hhi, ?_⟩
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem ex37DualWeight_pos (k : ℕ) : 0 < ex37DualWeight k := by
  rcases k with _ | _ | k
  · simp [ex37DualWeight]
  · simp [ex37DualWeight]
  · exact lt_of_lt_of_le zero_lt_one (ex37DualWeight_mem_Icc_of_two_le (by omega)).1

theorem ex37DualWeight_eq_two_of_mem_block {n k : ℕ} (hn : 2 ≤ n)
    (hlow : 2 ^ n + 1 ≤ k) (hhigh : k ≤ 3 * 2 ^ (n - 1)) : ex37DualWeight k = 2 := by
  have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rcases k with _ | _ | m
  · omega
  · omega
  · simp only [ex37DualWeight, ex37Weight_eq_half_of_mem_block hn hlow hhigh]; norm_num

theorem ex37DualWeight_eq_one_of_mem_upper_block {n k : ℕ} (hn : 2 ≤ n)
    (hlow : 3 * 2 ^ (n - 1) + 1 ≤ k) (hhigh : k ≤ 2 ^ (n + 1)) : ex37DualWeight k = 1 := by
  have : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases k with _ | _ | m
  · omega
  · omega
  · simp only [ex37DualWeight, ex37Weight_eq_one_of_mem_upper_block hn hlow hhigh]; norm_num

/-- For every $m \ge 2$, $\prod_{j=1}^{2^m} \lambda'_j = 2^{2^{m-1}} / 8$. -/
theorem prod_ex37DualWeight_two_pow {m : ℕ} (hm : 2 ≤ m) :
    ∏ j ∈ Finset.Icc 1 (2 ^ m), ex37DualWeight j = (2 : ℝ) ^ (2 ^ (m - 1)) / 8 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show Finset.Icc 1 (2 ^ 2) = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    have h1 : ex37DualWeight 1 = 1 / 2 := rfl
    have h234 : ex37DualWeight 2 = 1 ∧ ex37DualWeight 3 = 1 ∧ ex37DualWeight 4 = 1 := by
      simp [ex37DualWeight, ex37Weight_eq_one_of_le_four]
    rw [h1, h234.1, h234.2.1, h234.2.2]; norm_num
  | succ k hk ih =>
    have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with | zero => omega | succ k' => simp [pow_succ']
    have hpow_succ : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by rw [pow_succ', hpow_eq]; ring
    have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    rw [prod_Icc_split Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ k)), ih,
      prod_Icc_split (by omega : 2 ^ k + 1 ≤ 3 * 2 ^ (k - 1)) (by omega)]
    have hmid : ∏ j ∈ Finset.Icc (2 ^ k + 1) (3 * 2 ^ (k - 1)), ex37DualWeight j =
        (2 : ℝ) ^ (2 ^ (k - 1)) := by
      rw [Finset.prod_congr rfl fun j hj ↦
        ex37DualWeight_eq_two_of_mem_block hk (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2,
        Finset.prod_const, Nat.card_Icc,
        show 3 * 2 ^ (k - 1) + 1 - (2 ^ k + 1) = 2 ^ (k - 1) by omega]
    have hhi : ∏ j ∈ Finset.Icc (3 * 2 ^ (k - 1) + 1) (2 ^ (k + 1)), ex37DualWeight j = 1 :=
      Finset.prod_eq_one fun j hj ↦ ex37DualWeight_eq_one_of_mem_upper_block hk
        (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    rw [hmid, hhi, mul_one, div_mul_eq_mul_div, ← pow_add, ← two_mul, ← hpow_eq, Nat.add_sub_cancel]

/-- At $m = 1$ ($n = 2^1 = 2$), $\lambda'_1 \lambda'_2 = 1/2 \ne 2^{2^0} / 8 = 1/4$, showing that
the threshold $m \ge 2$ ($n \ge 4$) in `prod_ex37DualWeight_two_pow` and `prod_ex37DualWeight_eq`
is sharp. -/
theorem prod_ex37DualWeight_two_pow_one_ne :
    ∏ j ∈ Finset.Icc 1 (2 ^ 1), ex37DualWeight j ≠ (2 : ℝ) ^ (2 ^ (1 - 1)) / 8 := by
  rw [show Finset.Icc 1 (2 ^ 1) = {1, 2} by decide,
    Finset.prod_pair (by norm_num : (1 : ℕ) ≠ 2), ex37DualWeight_one,
    show (2 : ℕ) = 0 + 2 from rfl, ex37DualWeight_add_two,
    ex37Weight_eq_one_of_le_four (by norm_num : 0 + 2 ≤ 4)]
  norm_num

/-- The block offset exponent $\alpha_{k_n} = \min(k_n, 2^{m_n - 1})$ of Example 3.7. -/
def ex37Alpha (m k : ℕ) : ℕ := min k (2 ^ (m - 1))

/-- Product identity (eq. (3.3)): for $n = 2^m + k$ with $m \ge 2$ and $0 \le k < 2^m$,
$\prod_{j=1}^n \lambda'_j = 2^{2^{m-1} + \alpha_k} / 8$. -/
theorem prod_ex37DualWeight_eq {m k : ℕ} (hm : 2 ≤ m) (hk : k < 2 ^ m) :
    ∏ j ∈ Finset.Icc 1 (2 ^ m + k), ex37DualWeight j =
      (2 : ℝ) ^ (2 ^ (m - 1) + ex37Alpha m k) / 8 := by
  have hm_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
    cases m with | zero => omega | succ m' => simp [pow_succ']
  rw [prod_Icc_split Nat.one_le_two_pow (Nat.le_add_right _ _), prod_ex37DualWeight_two_pow hm]
  by_cases hle : k ≤ 2 ^ (m - 1)
  · have htail : ∏ j ∈ Finset.Icc (2 ^ m + 1) (2 ^ m + k), ex37DualWeight j = (2 : ℝ) ^ k := by
      rw [Finset.prod_congr rfl fun j hj ↦ ex37DualWeight_eq_two_of_mem_block hm
        (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega),
        Finset.prod_const, Nat.card_Icc, show 2 ^ m + k + 1 - (2 ^ m + 1) = k by omega]
    rw [htail, show ex37Alpha m k = k from min_eq_left hle, div_mul_eq_mul_div, ← pow_add]
  · push Not at hle; rw [prod_Icc_split (by omega : 2 ^ m + 1 ≤ 3 * 2 ^ (m - 1)) (by omega)]
    have hmid : ∏ j ∈ Finset.Icc (2 ^ m + 1) (3 * 2 ^ (m - 1)), ex37DualWeight j =
        (2 : ℝ) ^ (2 ^ (m - 1)) := by
      rw [Finset.prod_congr rfl fun j hj ↦
        ex37DualWeight_eq_two_of_mem_block hm (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2,
        Finset.prod_const, Nat.card_Icc,
        show 3 * 2 ^ (m - 1) + 1 - (2 ^ m + 1) = 2 ^ (m - 1) by omega]
    have hhi : ∏ j ∈ Finset.Icc (3 * 2 ^ (m - 1) + 1) (2 ^ m + k), ex37DualWeight j = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hpow_succ : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by rw [pow_succ', hm_eq]; ring
      exact ex37DualWeight_eq_one_of_mem_upper_block hm (Finset.mem_Icc.mp hj).1
        (by have := (Finset.mem_Icc.mp hj).2; omega)
    rw [hmid, hhi, mul_one, show ex37Alpha m k = 2 ^ (m - 1) from min_eq_right hle.le,
      div_mul_eq_mul_div, ← pow_add]

/-- Exponent bound (eq. (3.4)): for all $m \ge 1$ and $0 \le k < 2^m$,
$(2^{m-1} + \alpha_k) / (2^m + k) \le 2/3$. -/
theorem ex37_exponent_bound {m k : ℕ} (hm : 1 ≤ m) (hk : k < 2 ^ m) :
    ((2 ^ (m - 1) + ex37Alpha m k : ℕ) : ℝ) / ((2 ^ m + k : ℕ) : ℝ) ≤ 2 / 3 := by
  have hden_pos : (0 : ℝ) < ((2 ^ m + k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_pos_left (Nat.two_pow_pos m) k)
  rw [div_le_div_iff₀ hden_pos (by norm_num)]; norm_cast
  have hm_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
    cases m with | zero => omega | succ m' => simp [pow_succ']
  unfold ex37Alpha; omega

private noncomputable def ex37Fun (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => (ex37Weight 0 : ℂ) * f 0
  | k + 1 => (ex37Weight (k + 1) : ℂ) * f k

private lemma ex37Weight_mul_norm_sq_le (k : ℕ) (z : ℂ) :
    ‖(ex37Weight k : ℂ) * z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := ex37Weight_mem_Icc k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

private lemma ex37Fun_summable (f : L2Nat) : Summable (fun k ↦ ‖ex37Fun f k‖ ^ 2) := by
  rw [← summable_nat_add_iff 1]
  exact (lp2_summable_norm_sq f).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦
    ex37Weight_mul_norm_sq_le (k + 1) (f k)

private lemma ex37Fun_tsum_le (f : L2Nat) : ∑' k, ‖ex37Fun f k‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
  have hsum := ex37Fun_summable f; rw [hsum.tsum_eq_zero_add]
  have h0 : ‖ex37Fun f 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    simp only [ex37Fun, ex37Weight_eq_one_of_le_four (by norm_num : 0 ≤ 4),
      Complex.ofReal_one, one_mul, lp2_norm_sq_eq_tsum]
    exact Summable.le_tsum (lp2_summable_norm_sq f) 0 (fun _ _ ↦ sq_nonneg _)
  have htail : ∑' k, ‖ex37Fun f (k + 1)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [lp2_norm_sq_eq_tsum]
    exact Summable.tsum_le_tsum (fun k ↦ ex37Weight_mul_norm_sq_le (k + 1) (f k))
      ((summable_nat_add_iff 1).mpr hsum) (lp2_summable_norm_sq f)
  nlinarith [norm_nonneg f]

/-- The bounded linear operator $T$ of Example 3.7 on $\ell^2(\mathbb{N})$
(`lp (fun _ : ℕ ↦ ℂ) 2`), defined by $T e_0 = \lambda_0 e_0 + \lambda_1 e_1$ and
$T e_n = \lambda_{n+1} e_{n+1}$ for $n \ge 1$. -/
noncomputable def ex37Op : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  mkLp2Op ex37Fun (fun f g i ↦ by cases i <;> simp [ex37Fun, mul_add])
    (fun c f i ↦ by cases i <;> simp only [ex37Fun, Pi.smul_apply, smul_eq_mul] <;> ring)
    (fun f ↦ memℓp2_of_summable_norm_sq (ex37Fun_summable f))
    (fun f ↦ lp2_norm_le_of_tsum_sq_le _ (by positivity) (ex37Fun_tsum_le f))

@[simp] theorem ex37Op_apply_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ex37Op f 0 = (ex37Weight 0 : ℂ) * f 0 := by simp [ex37Op, ex37Fun]

@[simp] theorem ex37Op_apply_succ (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    ex37Op f (k + 1) = (ex37Weight (k + 1) : ℂ) * f k := by simp [ex37Op, ex37Fun]

theorem ex37Op_single_zero : ex37Op (lp.single 2 0 1) =
      (ex37Weight 0 : ℂ) • lp.single 2 0 1 + (ex37Weight 1 : ℂ) • lp.single 2 1 1 := by
  refine lp.ext (funext fun i ↦ ?_)
  change _ = (ex37Weight 0 : ℂ) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) i +
    (ex37Weight 1 : ℂ) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 1) i
  rcases i with _ | _ | k <;> simp

theorem ex37Op_single_succ {n : ℕ} (hn : 1 ≤ n) :
    ex37Op (lp.single 2 n 1) = (ex37Weight (n + 1) : ℂ) • lp.single 2 (n + 1) 1 := by
  refine lp.ext (funext fun i ↦ ?_)
  change _ = (ex37Weight (n + 1) : ℂ) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) 1) i
  cases i with
  | zero => simp [show 0 ≠ n by omega]
  | succ k => by_cases hkn : k = n <;> simp [hkn]

private noncomputable def ex37AdjFun (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => (ex37Weight 0 : ℂ) * g 0 + (ex37Weight 1 : ℂ) * g 1
  | k + 1 => (ex37Weight (k + 2) : ℂ) * g (k + 2)

private lemma ex37AdjFun_summable (g : L2Nat) : Summable (fun k ↦ ‖ex37AdjFun g k‖ ^ 2) := by
  rw [← summable_nat_add_iff 1]
  exact ((summable_nat_add_iff 2).mpr (lp2_summable_norm_sq g)).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun k ↦ ex37Weight_mul_norm_sq_le (k + 2) (g (k + 2))

private lemma ex37AdjFun_tsum_le (g : L2Nat) : ∑' k, ‖ex37AdjFun g k‖ ^ 2 ≤ (3 * ‖g‖) ^ 2 := by
  have hsum := ex37AdjFun_summable g; rw [hsum.tsum_eq_zero_add]
  have h0_le : ‖g 0‖ ≤ ‖g‖ := by
    simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) g 0
  have h1_le : ‖g 1‖ ≤ ‖g‖ := by
    simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) g 1
  have h0 : ‖ex37AdjFun g 0‖ ^ 2 ≤ 4 * ‖g‖ ^ 2 := by
    simp only [ex37AdjFun, ex37Weight_eq_one_of_le_four (by norm_num : 0 ≤ 4),
      ex37Weight_eq_one_of_le_four (by norm_num : 1 ≤ 4), Complex.ofReal_one, one_mul]
    have htri : ‖g 0 + g 1‖ ≤ 2 * ‖g‖ := (norm_add_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (g 0 + g 1), norm_nonneg g]
  have htail : ∑' k, ‖ex37AdjFun g (k + 1)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [lp2_norm_sq_eq_tsum]
    have hle1 : ∑' k, ‖ex37AdjFun g (k + 1)‖ ^ 2 ≤ ∑' k, ‖g (k + 2)‖ ^ 2 :=
      Summable.tsum_le_tsum (fun k ↦ ex37Weight_mul_norm_sq_le (k + 2) (g (k + 2)))
        ((summable_nat_add_iff 1).mpr hsum) ((summable_nat_add_iff 2).mpr (lp2_summable_norm_sq g))
    have hle2 : ∑' k, ‖g (k + 2)‖ ^ 2 ≤ ∑' k, ‖g k‖ ^ 2 := by
      have hs0 := lp2_summable_norm_sq g
      rw [hs0.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs0).tsum_eq_zero_add]
      nlinarith [sq_nonneg ‖g 0‖, sq_nonneg ‖g 1‖]
    linarith
  nlinarith [norm_nonneg g]

private noncomputable def ex37AdjOp : L2Nat →L[ℂ] L2Nat :=
  mkLp2Op ex37AdjFun (fun f g i ↦ by cases i <;> simp only [ex37AdjFun, Pi.add_apply] <;> ring)
    (fun c f i ↦ by cases i <;> simp only [ex37AdjFun, Pi.smul_apply, smul_eq_mul] <;> ring)
    (fun g ↦ memℓp2_of_summable_norm_sq (ex37AdjFun_summable g))
    (fun g ↦ lp2_norm_le_of_tsum_sq_le _ (by positivity) (ex37AdjFun_tsum_le g))

private lemma ex37Op_adjoint_eq : ex37Op.adjoint = ex37AdjOp := by
  refine lp2_adjoint_eq_of_inner ex37Op ex37AdjOp fun f g ↦ ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs1 : Summable (fun i : ℕ ↦ ⟪ex37AdjOp f i, g i⟫_ℂ) := lp.summable_inner (ex37AdjOp f) g
  have hs2 : Summable (fun i : ℕ ↦ ⟪f i, ex37Op g i⟫_ℂ) := lp.summable_inner f (ex37Op g)
  rw [hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hs2).tsum_eq_zero_add]
  have h0 : ⟪ex37AdjOp f 0, g 0⟫_ℂ = ⟪f 0, ex37Op g 0⟫_ℂ + ⟪f 1, ex37Op g 1⟫_ℂ := by
    change ⟪ex37AdjFun f 0, g 0⟫_ℂ = _
    rw [ex37AdjFun, ex37Op_apply_zero, ex37Op_apply_succ, RCLike.inner_apply, RCLike.inner_apply,
      RCLike.inner_apply, map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]; ring
  have htail : ∑' k, ⟪ex37AdjOp f (k + 1), g (k + 1)⟫_ℂ =
      ∑' k, ⟪f (k + 1 + 1), ex37Op g (k + 1 + 1)⟫_ℂ := by
    refine tsum_congr fun k ↦ ?_; change ⟪ex37AdjFun f (k + 1), g (k + 1)⟫_ℂ = _
    rw [ex37AdjFun, ex37Op_apply_succ, RCLike.inner_apply, RCLike.inner_apply, map_mul,
      Complex.conj_ofReal]; ring
  rw [h0, htail, add_assoc]

@[simp] theorem ex37Op_adjoint_apply_zero (g : lp (fun _ : ℕ ↦ ℂ) 2) :
    ex37Op.adjoint g 0 = (ex37Weight 0 : ℂ) * g 0 + (ex37Weight 1 : ℂ) * g 1 := by
  rw [ex37Op_adjoint_eq]; rfl

@[simp] theorem ex37Op_adjoint_apply_succ (g : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    ex37Op.adjoint g (k + 1) = (ex37Weight (k + 2) : ℂ) * g (k + 2) := by
  rw [ex37Op_adjoint_eq]; rfl

private noncomputable def ex37DiagSeq : ℕ → ℂ
  | 0 => 2
  | k + 1 => ((ex37Weight (k + 2) : ℂ) ^ 2)

private noncomputable def ex37InvDiagSeq : ℕ → ℂ
  | 0 => 1 / 2
  | k + 1 => (((ex37Weight (k + 2)) ^ 2)⁻¹ : ℂ)

private lemma ex37_diag_props : IsLeftInvertible ex37Op ∧
      cauchyDual ex37Op = ex37Op.comp (mkDiagLp2Op ex37InvDiagSeq 4 (by norm_num) fun i ↦ by
        cases i with
        | zero => simp only [ex37InvDiagSeq, norm_div, norm_one, RCLike.norm_ofNat]; norm_num
        | succ k =>
          simp only [ex37InvDiagSeq, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          obtain ⟨hlo, _⟩ := ex37Weight_mem_Icc (k + 2)
          rw [abs_of_pos (by linarith), inv_le_comm₀ (by positivity) (by norm_num)]
          nlinarith) := by
  refine isLeftInvertible_and_cauchyDual_of_diag ex37Op ex37DiagSeq ex37InvDiagSeq 4 (by norm_num)
    _ (fun f i ↦ ?_) (fun i ↦ ?_)
  · cases i with
    | zero =>
      simp only [ex37Op_adjoint_apply_zero, ex37Op_apply_zero, ex37Op_apply_succ,
        ex37DiagSeq, ex37Weight_eq_one_of_le_four (by norm_num : 0 ≤ 4),
        ex37Weight_eq_one_of_le_four (by norm_num : 1 ≤ 4), Complex.ofReal_one, one_mul]; ring
    | succ k => simp only [ex37Op_adjoint_apply_succ, ex37Op_apply_succ, ex37DiagSeq]; ring
  · cases i with
    | zero => simp only [ex37InvDiagSeq, ex37DiagSeq]; ring
    | succ k =>
      have hw := Complex.ofReal_ne_zero.mpr (ex37Weight_pos (k + 2)).ne'
      simp only [ex37InvDiagSeq, ex37DiagSeq]; field_simp [hw]

/-- The operator `ex37Op` of Example 3.7 is left-invertible. -/
theorem isLeftInvertible_ex37Op : IsLeftInvertible ex37Op := ex37_diag_props.1

@[simp] theorem cauchyDual_ex37Op_apply_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    cauchyDual ex37Op f 0 = (ex37DualWeight 0 : ℂ) * f 0 := by
  rw [ex37_diag_props.2, comp_apply, ex37Op_apply_zero]
  simp only [mkDiagLp2Op_apply, ex37InvDiagSeq]
  rw [ex37Weight_eq_one_of_le_four (by norm_num : 0 ≤ 4)]; simp [ex37DualWeight]

@[simp] theorem cauchyDual_ex37Op_apply_one (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    cauchyDual ex37Op f 1 = (ex37DualWeight 1 : ℂ) * f 0 := by
  rw [ex37_diag_props.2, comp_apply, ex37Op_apply_succ]
  simp only [mkDiagLp2Op_apply, ex37InvDiagSeq]
  rw [ex37Weight_eq_one_of_le_four (by norm_num : 1 ≤ 4)]; simp [ex37DualWeight]

@[simp] theorem cauchyDual_ex37Op_apply_add_two (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    cauchyDual ex37Op f (k + 2) = (ex37DualWeight (k + 2) : ℂ) * f (k + 1) := by
  rw [ex37_diag_props.2, comp_apply, ex37Op_apply_succ]
  simp only [mkDiagLp2Op_apply, ex37InvDiagSeq, ex37DualWeight, Complex.ofReal_inv]
  have hw := Complex.ofReal_ne_zero.mpr (ex37Weight_pos (k + 2)).ne'; field_simp [hw]

theorem cauchyDual_ex37Op_single_zero : cauchyDual ex37Op (lp.single 2 0 1) =
      (ex37DualWeight 0 : ℂ) • lp.single 2 0 1 + (ex37DualWeight 1 : ℂ) • lp.single 2 1 1 := by
  refine lp.ext (funext fun i ↦ ?_)
  change _ = (ex37DualWeight 0 : ℂ) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1) i +
    (ex37DualWeight 1 : ℂ) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 1) i
  rcases i with _ | _ | k <;> simp

theorem cauchyDual_ex37Op_single_succ {n : ℕ} (hn : 1 ≤ n) :
    cauchyDual ex37Op (lp.single 2 n 1) =
      (ex37DualWeight (n + 1) : ℂ) • lp.single 2 (n + 1) 1 := by
  refine lp.ext (funext fun i ↦ ?_)
  change _ = (ex37DualWeight (n + 1) : ℂ) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) 1) i
  match i with
  | 0 => simp [show 0 ≠ n by omega]
  | 1 => simp [show 0 ≠ n by omega, Pi.single_eq_of_ne (show (1 : ℕ) ≠ n + 1 by omega)]
  | k + 2 =>
    by_cases hkn : k + 1 = n
    · subst hkn; simp
    · simp [hkn]

private lemma cauchyDual_ex37Op_pow_apply_zero (f : L2Nat) (N : ℕ) :
    ((cauchyDual ex37Op ^ N) f) 0 = (((1 / 2 : ℝ) ^ N : ℝ) : ℂ) * f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, cauchyDual_ex37Op_apply_zero, ih]
    simp [ex37DualWeight, pow_succ', mul_assoc]

private lemma cauchyDual_ex37Op_pow_apply_of_le (f : L2Nat) {m N : ℕ} (hm : 1 ≤ m) (hNm : m ≤ N) :
    ((cauchyDual ex37Op ^ N) f) m = ((∏ j ∈ Finset.Icc 1 m, ex37DualWeight j : ℝ) : ℂ) *
      (((1 / 2 : ℝ) ^ (N - m) : ℝ) : ℂ) * f 0 := by
  induction N generalizing m with
  | zero => omega
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp]; rcases m with _ | _ | k
    · omega
    · rw [cauchyDual_ex37Op_apply_one, cauchyDual_ex37Op_pow_apply_zero]; simp [mul_assoc]
    · rw [cauchyDual_ex37Op_apply_add_two, ih (by omega) (by omega),
        Icc_insert_succ (by omega : 1 ≤ k + 1 + 1),
        Finset.prod_insert (by simp), show N + 1 - (k + 2) = N - (k + 1) by omega]; push_cast; ring

private lemma half_le_prod_ex37DualWeight {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Icc 1 m, ex37DualWeight j := by
  induction m, hm using Nat.le_induction with
  | base => simp [ex37DualWeight]
  | succ k hk ih =>
    rw [Icc_insert_succ (by omega : 1 ≤ k + 1), Finset.prod_insert (by simp)]
    have := (ex37DualWeight_mem_Icc_of_two_le (k := k + 1) (by omega)).1; nlinarith

private lemma prod_ex37DualWeight_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∏ j ∈ Finset.Icc 1 a, ex37DualWeight j ≤ ∏ j ∈ Finset.Icc 1 b, ex37DualWeight j := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [Icc_insert_succ (by omega : 1 ≤ k + 1), Finset.prod_insert (by simp)]
    have := (ex37DualWeight_mem_Icc_of_two_le (k := k + 1) (by omega)).1
    have := Finset.prod_nonneg fun j (_ : j ∈ Finset.Icc 1 k) ↦ (ex37DualWeight_pos j).le; nlinarith

/-- The Cauchy dual of `ex37Op` is an analytic operator. -/
theorem isAnalyticOperator_cauchyDual_ex37Op : IsAnalyticOperator (cauchyDual ex37Op) := by
  rw [isAnalyticOperator_iff]; intro y hy; have hy0 : y 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖y 0‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖y‖ / ‖y 0‖); set M : ℕ := N + 1; obtain ⟨f, hf⟩ := hy M
    have hf0_eq : y 0 = (((1 / 2 : ℝ) ^ M : ℝ) : ℂ) * f 0 := by
      have h0 := congrArg (fun g : L2Nat ↦ g 0) hf
      rw [cauchyDual_ex37Op_pow_apply_zero] at h0; exact h0.symm
    have hfM_eq : y M = ((∏ j ∈ Finset.Icc 1 M, ex37DualWeight j : ℝ) : ℂ) * f 0 := by
      have hM := congrArg (fun g : L2Nat ↦ g M) hf
      rw [cauchyDual_ex37Op_pow_apply_of_le f (by omega) le_rfl, Nat.sub_self, pow_zero] at hM
      simpa using hM.symm
    have hnorm0 : ‖y 0‖ = (1 / 2 : ℝ) ^ M * ‖f 0‖ := by
      rw [hf0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnormM : ‖y M‖ = (∏ j ∈ Finset.Icc 1 M, ex37DualWeight j) * ‖f 0‖ := by
      rw [hfM_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ (ex37DualWeight_pos j).le)]
    have hle_y : ‖y M‖ ≤ ‖y‖ := by
      simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) y M
    have hpow2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have hf0_ge : (2 : ℝ) ^ M * ‖y 0‖ ≤ ‖f 0‖ := by rw [hnorm0, ← mul_assoc, ← mul_pow]; norm_num
    have hprod_ge := half_le_prod_ex37DualWeight (m := M) (by omega)
    have hbound : (1 / 2 : ℝ) * ((M : ℝ) * ‖y 0‖) ≤ ‖y‖ := by
      calc (1 / 2 : ℝ) * ((M : ℝ) * ‖y 0‖) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ M * ‖y 0‖) := by gcongr
        _ ≤ (∏ j ∈ Finset.Icc 1 M, ex37DualWeight j) * ‖f 0‖ := by gcongr
        _ = ‖y M‖ := hnormM.symm
        _ ≤ ‖y‖ := hle_y
    have hmul : 2 * ‖y‖ < (M : ℝ) * ‖y 0‖ :=
      (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N))
    linarith
  refine lp.ext (funext fun i ↦ ?_); cases i with
  | zero => exact hy0
  | succ k =>
    obtain ⟨f, hf⟩ := hy (k + 1); have h0 := congrArg (fun g : L2Nat ↦ g 0) hf
    rw [cauchyDual_ex37Op_pow_apply_zero, hy0] at h0; have hf0 : f 0 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))
    have hk := congrArg (fun g : L2Nat ↦ g (k + 1)) hf
    rw [cauchyDual_ex37Op_pow_apply_of_le f (by omega) le_rfl, hf0, mul_zero] at hk
    simpa using hk.symm

/-- The operator `ex37Op` of Example 3.7 has the wandering subspace property. -/
theorem hasWanderingSubspaceProperty_ex37Op : HasWanderingSubspaceProperty ex37Op :=
  isLeftInvertible_ex37Op.hasWanderingSubspaceProperty_of_isAnalyticOperator_cauchyDual
    isAnalyticOperator_cauchyDual_ex37Op

/-- $\ker T^* = \mathbb{C} \cdot (e_0 - e_1)$ for `ex37Op`. -/
theorem ker_adjoint_ex37Op_eq_span : LinearMap.ker ex37Op.adjoint.toLinearMap =
      Submodule.span ℂ ({lp.single 2 0 1 - lp.single 2 1 1} : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  ext g; rw [LinearMap.mem_ker, coe_coe, Submodule.mem_span_singleton]; constructor
  · intro hg; refine ⟨g 0, ?_⟩
    have hg0 : g 0 + g 1 = 0 := by
      have h0 := congrArg (fun f : L2Nat ↦ f 0) hg
      rw [ex37Op_adjoint_apply_zero, ex37Weight_eq_one_of_le_four (by norm_num : 0 ≤ 4),
        ex37Weight_eq_one_of_le_four (by norm_num : 1 ≤ 4)] at h0; simpa using h0
    refine lp.ext (funext fun i ↦ ?_); rcases i with _ | _ | k
    · simp
    · simp only [zero_add, lp_coe_smul, lp_coe_sub, lp.single_apply, Pi.single_apply,
        one_ne_zero, ↓reduceIte, zero_sub, mul_neg, mul_one]
      exact (eq_neg_of_add_eq_zero_right hg0).symm
    · have hk := congrArg (fun f : L2Nat ↦ f (k + 1)) hg
      rw [ex37Op_adjoint_apply_succ] at hk; have hgk : g (k + 2) = 0 :=
        (mul_eq_zero.mp hk).resolve_left (Complex.ofReal_ne_zero.mpr (ex37Weight_pos (k + 2)).ne')
      simp [hgk]
  · rintro ⟨c, rfl⟩; refine lp.ext (funext fun i ↦ ?_); cases i with
    | zero =>
      rw [ex37Op_adjoint_apply_zero, ex37Weight_eq_one_of_le_four (by norm_num : 0 ≤ 4),
        ex37Weight_eq_one_of_le_four (by norm_num : 1 ≤ 4)]; simp
    | succ k => rw [ex37Op_adjoint_apply_succ]; simp

private lemma cauchyDual_ex37Op_pow_single_one (N : ℕ) :
    ((cauchyDual ex37Op) ^ N) (lp.single 2 1 1) =
      ((∏ j ∈ Finset.Icc 2 (N + 1), ex37DualWeight j : ℝ) : ℂ) • lp.single 2 (N + 1) 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, cauchyDual_ex37Op_single_succ (by omega),
      smul_smul, Icc_insert_succ (by omega : 2 ≤ N + 1 + 1), Finset.prod_insert (by simp)]
    push_cast; ring_nf

private lemma cauchyDual_ex37Op_pow_single_zero_apply_of_gt {N m : ℕ} (hm : N + 1 ≤ m) :
    ((cauchyDual ex37Op) ^ N) (lp.single 2 0 1) m = 0 := by
  induction N generalizing m with
  | zero => simp [show m ≠ 0 by omega]
  | succ N ih =>
    rcases m with _ | _ | k
    · omega
    · omega
    · rw [pow_succ', mul_apply_eq_comp, cauchyDual_ex37Op_apply_add_two, ih (by omega), mul_zero]

private lemma cauchyDual_ex37Op_pow_x0_norm_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ‖((cauchyDual ex37Op) ^ N) (lp.single 2 0 1 - lp.single 2 1 1)‖ ^ 2 ≤
      ((N : ℝ) + 17) * (∏ j ∈ Finset.Icc 1 N, ex37DualWeight j) ^ 2 := by
  set y := ((cauchyDual ex37Op) ^ N) (lp.single 2 0 1 - lp.single 2 1 1)
  set P : ℝ := ∏ j ∈ Finset.Icc 1 N, ex37DualWeight j
  have hP_pos : 0 < P := lt_of_lt_of_le (by norm_num) (half_le_prod_ex37DualWeight hN)
  have hy_sub : ∀ m : ℕ, y m = ((cauchyDual ex37Op) ^ N) (lp.single 2 0 1) m -
      ((cauchyDual ex37Op) ^ N) (lp.single 2 1 1) m := fun m ↦ by simp [y, map_sub]
  have hy0 : ‖y 0‖ ^ 2 ≤ P ^ 2 := by
    rw [hy_sub 0, cauchyDual_ex37Op_pow_apply_zero, cauchyDual_ex37Op_pow_single_one]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
      ↓reduceIte, mul_one, show (0 : ℕ) ≠ N + 1 by omega, mul_zero, sub_zero, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hleP : (1 / 2 : ℝ) ^ N ≤ P :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN).trans_eq (pow_one _) |>.trans
        (half_le_prod_ex37DualWeight hN)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  have hym : ∀ m : ℕ, 1 ≤ m → m ≤ N → ‖y m‖ ^ 2 ≤ P ^ 2 := fun m hm1 hmN ↦ by
    rw [hy_sub m, cauchyDual_ex37Op_pow_apply_of_le _ hm1 hmN, cauchyDual_ex37Op_pow_single_one]
    have hpm_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 m, ex37DualWeight j :=
      Finset.prod_nonneg fun j _ ↦ (ex37DualWeight_pos j).le
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
      ↓reduceIte, mul_one, show m ≠ N + 1 by omega, mul_zero, sub_zero, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hpm_nn,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hprod_le : (∏ j ∈ Finset.Icc 1 m, ex37DualWeight j) * (1 / 2 : ℝ) ^ (N - m) ≤ P :=
      (mul_le_of_le_one_right hpm_nn (pow_le_one₀ (n := N - m) (by norm_num) (by norm_num))).trans
        (prod_ex37DualWeight_mono hm1 hmN)
    have hprod_nn : 0 ≤ (∏ j ∈ Finset.Icc 1 m, ex37DualWeight j) * (1 / 2 : ℝ) ^ (N - m) :=
      mul_nonneg hpm_nn (pow_nonneg (by norm_num) _)
    nlinarith
  have hyN1 : ‖y (N + 1)‖ ^ 2 ≤ 16 * P ^ 2 := by
    rw [hy_sub (N + 1), cauchyDual_ex37Op_pow_single_zero_apply_of_gt le_rfl,
      cauchyDual_ex37Op_pow_single_one, zero_sub, norm_neg]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
      ↓reduceIte, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ (ex37DualWeight_pos j).le)]
    have hP_eq : P = (1 / 2 : ℝ) * ∏ j ∈ Finset.Icc 2 N, ex37DualWeight j := by
      simp only [P]; rw [Icc_insert_left hN, Finset.prod_insert (by simp)]; simp [ex37DualWeight]
    have h2_eq : ∏ j ∈ Finset.Icc 2 (N + 1), ex37DualWeight j = 2 * ex37DualWeight (N + 1) * P := by
      rw [Icc_insert_succ (by omega : 2 ≤ N + 1), Finset.prod_insert (by simp), hP_eq]; ring
    have hwN1 := (ex37DualWeight_mem_Icc_of_two_le (by omega : 2 ≤ N + 1)).2
    have hle4 : ∏ j ∈ Finset.Icc 2 (N + 1), ex37DualWeight j ≤ 4 * P := by rw [h2_eq]; nlinarith
    calc (∏ j ∈ Finset.Icc 2 (N + 1), ex37DualWeight j) ^ 2 ≤ (4 * P) ^ 2 :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ (ex37DualWeight_pos j).le) hle4 2
      _ = 16 * P ^ 2 := by ring
  have hy_gt : ∀ m : ℕ, N + 2 ≤ m → y m = 0 := fun m hm ↦ by
    rw [hy_sub m, cauchyDual_ex37Op_pow_single_zero_apply_of_gt (by omega),
      cauchyDual_ex37Op_pow_single_one]; simp [show m ≠ N + 1 by omega]
  rw [lp2_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range (N + 2))
    (fun m hm ↦ by rw [Finset.mem_range, not_lt] at hm; simp [hy_gt m hm]), Finset.sum_range_succ]
  have hsum1 : ∑ m ∈ Finset.range (N + 1), ‖y m‖ ^ 2 ≤ ((N + 1 : ℕ) : ℝ) * P ^ 2 := by
    calc ∑ m ∈ Finset.range (N + 1), ‖y m‖ ^ 2 ≤ ∑ _ ∈ Finset.range (N + 1), P ^ 2 :=
          Finset.sum_le_sum fun m hm ↦ by
            rw [Finset.mem_range] at hm; rcases m with _ | m
            · exact hy0
            · exact hym (m + 1) (by omega) (by omega)
      _ = ((N + 1 : ℕ) : ℝ) * P ^ 2 := by simp
  push_cast at hsum1; linarith

lemma prod_ex37DualWeight_le_rpow_two_thirds {N : ℕ} (hN4 : 4 ≤ N) :
    ∏ j ∈ Finset.Icc 1 N, ex37DualWeight j ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set m : ℕ := Nat.log 2 N; set k : ℕ := N - 2 ^ m
  have hm2 : 2 ≤ m := by simpa using Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN4
  have hN_eq : N = 2 ^ m + k := (Nat.add_sub_of_le (Nat.pow_log_le_self 2 (by omega))).symm
  have hk_lt : k < 2 ^ m := by
    have hlt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    rw [pow_succ'] at hlt; omega
  conv_lhs => rw [hN_eq, prod_ex37DualWeight_eq hm2 hk_lt]
  have hexp := ex37_exponent_bound (by omega : 1 ≤ m) hk_lt; rw [← hN_eq] at hexp
  calc (2 : ℝ) ^ (2 ^ (m - 1) + ex37Alpha m k) / 8 ≤ (2 : ℝ) ^ (2 ^ (m - 1) + ex37Alpha m k) := by
            have : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (m - 1) + ex37Alpha m k) := by positivity
            linarith
    _ = (2 : ℝ) ^ (((2 ^ (m - 1) + ex37Alpha m k : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((2 / 3 : ℝ) * (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_iff₀ hN_pos).mp hexp)
    _ = ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ N := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) N, ← Real.rpow_mul (by norm_num)]

/-- Local spectral radius bound at $e_0 - e_1$ for Example 3.7:
$r_{T'}(e_0 - e_1) \le 2^{2/3}$. -/
theorem localSpectralRadius_cauchyDual_ex37Op_le :
    localSpectralRadius (cauchyDual ex37Op) (lp.single 2 0 1 - lp.single 2 1 1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) / 3)) := by
  set x0 : L2Nat := lp.single 2 0 1 - lp.single 2 1 1
  set r : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3); have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  rw [localSpectralRadius_def]
  have hlim : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal (((N : ℝ) + 17) ^ (1 / (2 * (N : ℝ))) * r)) atTop (𝓝 (ENNReal.ofReal r)) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hbase : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 17) ^ (1 / (2 * (N : ℝ)))) atTop (𝓝 1) :=
      ((tendsto_rpow_div_mul_add (1 / 2) 1 (-17) (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun N ↦ by
          simp only [Function.comp_apply]; congr 1; field_simp; ring
    simpa using hbase.mul_const r
  rw [← hlim.limsup_eq]; refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with N hN4
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hP_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 N, ex37DualWeight j :=
    Finset.prod_nonneg fun j _ ↦ (ex37DualWeight_pos j).le
  have hnorm_le : ‖((cauchyDual ex37Op) ^ N) x0‖ ≤ ((N : ℝ) + 17) ^ ((1 : ℝ) / 2) * r ^ N := by
    have hsq_le : ‖((cauchyDual ex37Op) ^ N) x0‖ ^ 2 ≤
        (((N : ℝ) + 17) ^ ((1 : ℝ) / 2) * r ^ N) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (((N : ℝ) + 17) ^ ((1 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]; norm_num
      exact (cauchyDual_ex37Op_pow_x0_norm_sq_le (by omega : 1 ≤ N)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP_nn
          (prod_ex37DualWeight_le_rpow_two_thirds hN4) 2) (by positivity))
    have hrhs_nn : 0 ≤ ((N : ℝ) + 17) ^ ((1 : ℝ) / 2) * r ^ N :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hr_pos.le N)
    nlinarith [norm_nonneg (((cauchyDual ex37Op) ^ N) x0)]
  refine nnnorm_rpow_one_div_le_ofReal _ N ?_
  calc ‖((cauchyDual ex37Op) ^ N) x0‖ ^ (1 / (N : ℝ))
        ≤ (((N : ℝ) + 17) ^ ((1 : ℝ) / 2) * r ^ N) ^ (1 / (N : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by positivity)
    _ = (((N : ℝ) + 17) ^ ((1 : ℝ) / 2)) ^ (1 / (N : ℝ)) * (r ^ N) ^ (1 / (N : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
    _ = ((N : ℝ) + 17) ^ (1 / (2 * (N : ℝ))) * r := by
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast r N,
            ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hN_pos.ne', Real.rpow_one]; congr 2; ring

private lemma cauchyDual_ex37Op_pow_single_of_ge_one {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ((cauchyDual ex37Op) ^ N) (lp.single 2 m 1) =
      ((∏ j ∈ Finset.Icc 1 N, ex37DualWeight (m + j) : ℝ) : ℂ) • lp.single 2 (m + N) 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, cauchyDual_ex37Op_single_succ (by omega),
      smul_smul, Icc_insert_succ (by omega : 1 ≤ N + 1), Finset.prod_insert (by simp),
      show m + N + 1 = m + (N + 1) by omega]; push_cast; ring_nf

/-- The spectral radius of the Cauchy dual $T'$ in Example 3.7 equals $2$. -/
theorem spectralRadius_cauchyDual_ex37Op : spectralRadius ℂ (cauchyDual ex37Op) = 2 := by
  refine le_antisymm ?_ ?_
  · have hnorm : ‖cauchyDual ex37Op‖ ≤ 2 := by
      refine opNorm_le_bound _ (by norm_num) fun f ↦ lp2_norm_le_of_tsum_sq_le _ (by positivity) ?_
      have hsum := lp2_summable_norm_sq (cauchyDual ex37Op f)
      rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
      have h0 : ‖cauchyDual ex37Op f 0‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖f 0‖ ^ 2 := by
        rw [cauchyDual_ex37Op_apply_zero]; simp only [ex37DualWeight, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; nlinarith [sq_nonneg ‖f 0‖]
      have h1 : ‖cauchyDual ex37Op f 1‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖f 0‖ ^ 2 := by
        rw [cauchyDual_ex37Op_apply_one]; simp only [ex37DualWeight, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; nlinarith [sq_nonneg ‖f 0‖]
      have htail : ∑' k, ‖cauchyDual ex37Op f (k + 2)‖ ^ 2 ≤ 4 * ∑' k, ‖f (k + 1)‖ ^ 2 := by
        rw [← tsum_mul_left]; refine Summable.tsum_le_tsum (fun k ↦ ?_)
          ((summable_nat_add_iff 2).mpr hsum)
          (((summable_nat_add_iff 1).mpr (lp2_summable_norm_sq f)).mul_left 4)
        rw [cauchyDual_ex37Op_apply_add_two, norm_mul, Complex.norm_real]
        obtain ⟨hlo, hhi⟩ := ex37DualWeight_mem_Icc_of_two_le (by omega : 2 ≤ k + 2)
        rw [Real.norm_of_nonneg (by linarith), mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hf_split : ∑' k, ‖f (k + 1)‖ ^ 2 ≤ ‖f‖ ^ 2 - ‖f 0‖ ^ 2 := by
        rw [lp2_norm_sq_eq_tsum, (lp2_summable_norm_sq f).tsum_eq_zero_add]; linarith
      nlinarith [sq_nonneg ‖f 0‖]
    exact (spectralRadius_le_nnNorm (cauchyDual ex37Op)).trans (by exact_mod_cast hnorm)
  · have hsub : Tendsto (fun k : ℕ ↦
        (‖(cauchyDual ex37Op) ^ (2 ^ (k + 1))‖₊ : ℝ≥0∞) ^ (1 / ((2 ^ (k + 1) : ℕ) : ℝ)))
        atTop (𝓝 (spectralRadius ℂ (cauchyDual ex37Op))) :=
      (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius (cauchyDual ex37Op)).comp
        (tendsto_atTop_atTop.mpr fun b ↦
          ⟨b, fun k hk ↦ hk.trans ((Nat.le_add_right k 1).trans (Nat.lt_two_pow_self).le)⟩)
    refine ge_of_tendsto' hsub fun k ↦ ?_
    set n : ℕ := k + 2; set N : ℕ := 2 ^ (k + 1)
    have hpow_eq : 2 ^ n = 2 * N := by simp [n, N, pow_succ']
    have hprod : ∏ j ∈ Finset.Icc 1 N, ex37DualWeight (2 ^ n + j) = (2 : ℝ) ^ N := by
      rw [Finset.prod_congr rfl fun j hj ↦
        ex37DualWeight_eq_two_of_mem_block (by omega : 2 ≤ n)
          (by have := (Finset.mem_Icc.mp hj).1; omega)
          (by have := (Finset.mem_Icc.mp hj).2; rw [show n - 1 = k + 1 by omega]; omega),
        Finset.prod_const, Nat.card_Icc, show N + 1 - 1 = N by omega]
    have hv_norm : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 ^ n + N) (1 : ℂ)‖ = 1 := by simp
    have hv_norm0 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 ^ n) (1 : ℂ)‖ = 1 := by simp
    have hnorm_ge : (2 : ℝ) ^ N ≤ ‖(cauchyDual ex37Op) ^ N‖ := by
      calc (2 : ℝ) ^ N =
            ‖((cauchyDual ex37Op) ^ N) (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 ^ n) (1 : ℂ))‖ := by
              rw [cauchyDual_ex37Op_pow_single_of_ge_one Nat.one_le_two_pow N, hprod, norm_smul,
                Complex.norm_real, Real.norm_of_nonneg (by positivity), hv_norm, mul_one]
        _ ≤ ‖(cauchyDual ex37Op) ^ N‖ * ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 ^ n) (1 : ℂ)‖ :=
            ((cauchyDual ex37Op) ^ N).le_opNorm _
        _ = ‖(cauchyDual ex37Op) ^ N‖ := by rw [hv_norm0, mul_one]
    have henn_ge : (2 : ℝ≥0∞) ^ N ≤ (‖(cauchyDual ex37Op) ^ N‖₊ : ℝ≥0∞) := by
      conv_lhs => rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2) N]
      conv_rhs => rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal hnorm_ge
    calc (2 : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ N) ^ (1 / (N : ℝ)) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            mul_one_div_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero (k + 1) (by omega))),
            ENNReal.rpow_one]
      _ ≤ (‖(cauchyDual ex37Op) ^ N‖₊ : ℝ≥0∞) ^ (1 / (N : ℝ)) :=
          ENNReal.rpow_le_rpow henn_ge (by positivity)

/-- Strict open-disc inclusion in Example 3.7:
$\mathbb{D}(0, r(T')^{-1}) \subsetneq \mathbb{D}(0, 2^{-2/3}) \subseteq \mathrm{abpe}(T)
\subseteq \mathrm{bpe}(T)$. -/
theorem eball_inv_spectralRadius_ex37Op_ssubset :
    Metric.eball (0 : ℂ) (spectralRadius ℂ (cauchyDual ex37Op))⁻¹ ⊂
      Metric.eball (0 : ℂ) (ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ) / 3))) ∧
    Metric.eball (0 : ℂ) (ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ) / 3))) ⊆ abpe ex37Op ∧
    abpe ex37Op ⊆ bpe ex37Op := by
  have hinv_eq : (ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) / 3)))⁻¹ =
      ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ) / 3)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
      ← Real.rpow_neg (by norm_num)]; congr 2; ring
  have hr_le : ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ) / 3)) ≤ invLocalSpectralRadiusInf ex37Op := by
    rw [invLocalSpectralRadiusInf_def]
    refine le_iInf fun x ↦ ?_
    have hx_span : x.1 ∈ Submodule.span ℂ ({lp.single 2 0 1 - lp.single 2 1 1} :
        Set L2Nat) := by rw [← ker_adjoint_ex37Op_eq_span]; exact x.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_span
    have hloc_le : localSpectralRadius (cauchyDual ex37Op) (x : L2Nat) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [← hc]; exact localSpectralRadius_smul_le _ c _
        (Real.rpow_nonneg (by norm_num) _) localSpectralRadius_cauchyDual_ex37Op_le
    exact hinv_eq ▸ ENNReal.inv_le_inv.mpr hloc_le
  have hsub_abpe :
      Metric.eball (0 : ℂ) (ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ) / 3))) ⊆ abpe ex37Op :=
    (Metric.eball_subset_eball hr_le).trans
      (isLeftInvertible_ex37Op.eball_invLocalSpectralRadiusInf_subset_abpe
        hasWanderingSubspaceProperty_ex37Op)
  refine ⟨hinv_eq ▸ eball_ssubset_of_inv_lt ?_, hsub_abpe, abpe_subset_bpe ex37Op⟩
  rw [spectralRadius_cauchyDual_ex37Op, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  refine (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))).mpr ?_
  rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) from (Real.rpow_neg_one 2).symm,
    ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)

end Example37

end Papers.arxiv_2109_10846
