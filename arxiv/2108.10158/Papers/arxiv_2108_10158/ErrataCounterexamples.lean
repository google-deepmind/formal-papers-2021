module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Nonlinear Fourier transform
   and probability distributions", arXiv:2108.10158 (v1), https://arxiv.org/abs/2108.10158.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10158.Basic
public import Papers.arxiv_2108_10158.DiscreteTransforms
public import Papers.arxiv_2108_10158.BetaAsymptotics
public import Papers.arxiv_2108_10158.GeneralPartitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Source Discrepancies (`README.md#formalization-notes`)

This module provides compiling Lean 4 counterexamples on genuine carriers for the four
formula discrepancies recorded in `README.md#formalization-notes`:

1. `erratum1_polytopes_power_counterexample`: in Eq. (1) (`main.tex:191–196`, Section 1), writing
   `(E(-2l, n) * J) ^ d` instead of `E(-2l, n) * J ^ d` fails for `d = 2, n = 1, l = 1 / 4`.
2. `erratum2a_discreteG_phase_counterexample`, `erratum2b_discreteG_tan_scale_counterexample`, and
   `erratum2c_dirDerivG_phase_counterexample`: in Sections 1, 2, and 4, telescoping `E_δ(1, n)`
   yields a left phase `E_δ(N, n) = (-1)^n I` on `\mathcal{G}_N` and `D^d \mathcal{G}_N`,
   shifting the inverse DFT phase in Propositions 2 and 1 to `E_δ(2l - N, n)`, while matching
   `I + (1/N) L_N` requires `N * tan(u_l / N)`.
3. `erratum3_inverse_dft_normalization_counterexample`: in Eq. (15) and Propositions 2 and 1,
   discrete Fourier orthogonality gives factor `N ^ (d - 1)` rather than `N ^ d`
   (`N = 2, d = 1, l = 0`).
4. `erratum4_discrete_beta_zero_index_counterexample`: in Theorem 2 (`main.tex:253–258`, Section 1),
   omitting the positivity hypothesis `1 ≤ l_N` (present in Lemma 1) allows `l_N = 0`, where
   `discreteBetaPMF N 0 1 0 = 0 ≠ 2 = p_β(0; 1, 2)`.
-/

public section

namespace Papers.arxiv_2108_10158

open Complex Matrix

private lemma E_neg_one_one : E (-1 : ℝ) (1 : ℝ) = -1 := by
  have hg := gaugeMatrix_one 1
  simp only [zpow_one, neg_smul, one_smul] at hg
  have hmul := gaugeMatrix_mul_inv 1 1
  rw [hg, Int.cast_one, neg_mul, one_mul, neg_eq_iff_eq_neg] at hmul
  have hinv := E_neg_mul_E (1 : ℝ) (1 : ℝ)
  have hE1 : E (1 : ℝ) (1 : ℝ) = -1 := by simpa using hmul
  rw [hE1, mul_neg, mul_one, neg_eq_iff_eq_neg] at hinv
  exact hinv

private lemma E_delta_zero_left_id (N : ℕ) (n : ℝ) : E_delta N 0 n = 1 := by
  have hu : E_delta N 0 n * star (E_delta N 0 n) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp (E_delta_mem_specialUnitaryGroup N 0 n)).1
  have hidemp : E_delta N 0 n * E_delta N 0 n = E_delta N 0 n := by
    simpa using (E_delta_add_left N 0 0 n).symm
  calc E_delta N 0 n = E_delta N 0 n * (E_delta N 0 n * star (E_delta N 0 n)) := by
        rw [hu, mul_one]
    _ = (E_delta N 0 n * E_delta N 0 n) * star (E_delta N 0 n) := by rw [mul_assoc]
    _ = E_delta N 0 n * star (E_delta N 0 n) := by rw [hidemp]
    _ = 1 := hu

private lemma univ_fin2_sort : (Finset.univ : Finset (Fin 2)).sort (· ≥ ·) = [1, 0] := by
  have hperm : ((Finset.univ : Finset (Fin 2)).sort (· ≥ ·)).Perm [1, 0] :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr fun x ↦ by
      fin_cases x <;> simp
  have hsorted : ((Finset.univ : Finset (Fin 2)).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Finset.pairwise_sort _ _
  exact hperm.eq_of_pairwise' hsorted (by decide)

/-- Erratum 1 (`Eq. (1)`, `main.tex:191–196`): `(E(-2l, n) * J)^2 = -1 ≠ E(-2l, n) * J^2` at
`l = 1/4, n = 1`. -/
theorem erratum1_polytopes_power_counterexample :
    (E (-2 * (1 / 4 : ℝ)) (1 : ℝ) * J) ^ 2 ≠ E (-2 * (1 / 4 : ℝ)) (1 : ℝ) * J ^ 2 := by
  have hlhs : (E (-2 * (1 / 4 : ℝ)) (1 : ℝ) * J) ^ 2 = -1 := by
    rw [sq, ← mul_assoc, mul_assoc (E _ _), J_mul_E, ← mul_assoc, E_mul_E_neg, one_mul,
      ← sq, J_sq]
  have hrhs : E (-2 * (1 / 4 : ℝ)) (1 : ℝ) * J ^ 2 = -E (-2 * (1 / 4 : ℝ)) (1 : ℝ) := by
    rw [J_sq, mul_neg, mul_one]
  rw [hlhs, hrhs]
  intro h
  have hE : E (-2 * (1 / 4 : ℝ)) (1 : ℝ) = 1 := neg_inj.mp h.symm
  have hsq : E (-2 * (1 / 4 : ℝ)) (1 : ℝ) * E (-2 * (1 / 4 : ℝ)) (1 : ℝ) = E (-1 : ℝ) (1 : ℝ) := by
    rw [← E_add_left]
    congr 1; ring
  rw [hE, mul_one, E_neg_one_one] at hsq
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hsq
  simp at h00
  norm_num at h00

/-- Erratum 2a (Section 2, `\mathcal{G}_N` telescoping phase): for `N = 2` and `u = ![0, 0]`,
    the phase-omitted product equals `1` for every `n`, whereas `discreteG 2 ![0, 0] 0` and
    `discreteG 2 ![0, 0] 1` are negatives of each other (`E_delta 2 2 0` vs `-E_delta 2 2 0`). -/
theorem erratum2a_discreteG_phase_counterexample :
    discreteG 2 ![0, 0] 0 ≠ 1 ∨ discreteG 2 ![0, 0] 1 ≠ 1 := by
  by_cases h0 : discreteG 2 ![0, 0] 0 = 1
  · right
    rw [discreteG_eq_prod_cos_sin, univ_fin2_sort] at h0 ⊢
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, zero_div,
      Real.cos_zero, Complex.ofReal_one, one_smul, Real.sin_zero, Complex.ofReal_zero,
      zero_smul, add_zero, Nat.cast_ofNat, Fin.val_zero, Nat.cast_zero, Fin.val_one] at h0 ⊢
    have horth := sum_E_delta_mul_E_delta_neg (by decide : 0 < 2) (1 : Fin 2) (0 : Fin 2)
    have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Fin.sum_univ_two] at horth
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, E_delta_zero_left_id,
      mul_one, Fin.val_one, Nat.cast_one] at horth
    rw [h0] at horth
    intro h1
    simp only [Nat.cast_one] at h1
    rw [h1] at horth
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) horth
    simp at h00
  · exact Or.inl h0

/-- Erratum 2b (Section 2, `\mathcal{G}_N` vs `\mathcal{F}_N`): for `N = 2`, `u = ![π/2, 0]`,
    `n = 0`,
    `discreteG 2 u 0 ≠ (∏ l, cos(u_l / 2)) • (E_δ(2, 0) * discreteF 2 (fun l ↦ tan(u_l / 2)) 0)`
    (missing factor `N = 2` inside `N * tan(u_l / N)`). -/
theorem erratum2b_discreteG_tan_scale_counterexample :
    let u : Fin 2 → ℝ := ![Real.pi / 2, 0]
    discreteG 2 u 0 ≠
      (∏ l : Fin 2, (Real.cos (u l / 2) : ℂ)) •
        (E_delta 2 (2 : ℝ) ((0 : Fin 2) : ℝ) *
          discreteF 2 (fun l ↦ Real.tan (u l / 2)) 0) := by
  intro u h
  have htrue := discreteG_eq_cos_mul_discreteF_tan 2 u 0 (by
    intro l
    fin_cases l
    · dsimp [u]
      have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
      rw [harg, Real.cos_pi_div_four]
      positivity
    · simp [u])
  rw [htrue] at h
  have hcos : (∏ l : Fin 2, (Real.cos (u l / 2) : ℂ)) ≠ 0 := by
    simp only [Fin.prod_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_div, Real.cos_zero, Complex.ofReal_one, mul_one, ne_eq,
      Complex.ofReal_eq_zero]
    have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four]
    positivity
  have hF := smul_right_injective _ hcos h
  simp only [Nat.cast_ofNat] at hF
  have hF1 : discreteF 2 (fun l ↦ (2 : ℝ) * Real.tan (u l / 2)) 0 =
      (1 + ((1 : ℂ) / 2) • discreteL 2 (fun l ↦ (2 : ℝ) * Real.tan (u l / 2)) 1 0) *
      (1 + ((1 : ℂ) / 2) • discreteL 2 (fun l ↦ (2 : ℝ) * Real.tan (u l / 2)) 0 0) := by
    rw [discreteF_eq_prod, univ_fin2_sort]
    simp
  have hF2 : discreteF 2 (fun l ↦ Real.tan (u l / 2)) 0 =
      (1 + ((1 : ℂ) / 2) • discreteL 2 (fun l ↦ Real.tan (u l / 2)) 1 0) *
      (1 + ((1 : ℂ) / 2) • discreteL 2 (fun l ↦ Real.tan (u l / 2)) 0 0) := by
    rw [discreteF_eq_prod, univ_fin2_sort]
    simp
  rw [hF1, hF2, discreteL_eq, discreteL_eq, discreteL_eq, discreteL_eq] at hF
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_div, Real.tan_zero, mul_zero, Complex.ofReal_zero, zero_smul, smul_zero, add_zero,
    Fin.val_zero, Nat.cast_zero, E_delta_zero_left_id, one_mul] at hF
  have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [harg, Real.tan_pi_div_four] at hF
  have hcancel := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
    E_delta 2 (-2 : ℝ) ((0 : Fin 2) : ℝ) * M) hF
  have hid : E_delta 2 (-2 : ℝ) (0 : ℝ) * E_delta 2 2 (0 : ℝ) = 1 := by
    rw [← E_delta_add_left]
    convert E_delta_zero_left_id 2 (0 : ℝ) using 2
    ring
  simp only [Fin.val_zero, Nat.cast_zero] at hcancel
  rw [← mul_assoc, ← mul_assoc, hid, one_mul, one_mul] at hcancel
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hcancel
  have hJ01 : J 0 1 = 1 := rfl
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ01] at h01
  norm_num at h01

/-- Erratum 2c (Propositions 2 and 1): because
    `D^d \mathcal{G}_N` carries the left phase `E_δ(N, n) = (-1)^n I`, using the unshifted inverse
    DFT kernel `E_δ(2l, n)` at `N = 2, d = 1, l = 0, u = ![1, 0]` gives `0 ≠ 1 = AP 2 0 1`. -/
theorem erratum2c_dirDerivG_phase_counterexample :
    ((2 : ℂ) ^ (0 : ℕ) •
      ((∑ n : Fin 2, E_delta 2 (2 * ((0 : Fin 2) : ℝ)) (n : ℝ) *
        dirDerivG 2 1 ![1, 0] n) * J_inv_pow 1)) 0 0 ≠ (AP 2 0 1 : ℂ) := by
  have hAP : AP 2 0 1 = 1 := by
    rw [← card_piAntidiag_filter_alt_eq_AP]
    decide
  rw [hAP, Nat.cast_one, pow_zero, one_smul]
  have hE0 : E_delta 2 (2 : ℝ) (0 : ℝ) = 1 :=
    E_delta_zero_right 2 2
  have hE1 : E_delta 2 (2 : ℝ) (1 : ℝ) = -1 := by
    have horth := sum_E_delta_mul_E_delta_neg (by decide : 0 < 2) (1 : Fin 2) (0 : Fin 2)
    have hne : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Fin.sum_univ_two] at horth
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, E_delta_zero_left_id,
      mul_one, Fin.val_one, Nat.cast_one, hE0] at horth
    exact eq_neg_of_add_eq_zero_right horth
  have hdir : ∀ n : Fin 2,
      E_delta 2 (2 * ((0 : Fin 2) : ℝ)) (n : ℝ) * dirDerivG 2 1 ![1, 0] n * J_inv_pow 1 =
        E_delta 2 (2 : ℝ) (n : ℝ) * (((1 : ℂ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro n
    rw [dirDerivG_eq_sum_piAntidiag]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, E_delta_zero_left_id, one_mul, pow_one,
      Nat.cast_ofNat]
    have hpi : (Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 1) = {![1, 0], ![0, 1]} := by
      ext k
      rw [Finset.mem_piAntidiag, Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hk
        have hk0 : k 0 ≤ 1 := by omega
        have hk1 : k 1 ≤ 1 := by omega
        interval_cases h0 : k 0 <;> interval_cases h1 : k 1
        · omega
        · right; ext i; fin_cases i <;> simp [h0, h1]
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · omega
      · rintro (rfl | rfl) <;> decide
    have hne_pair : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by decide
    have halt10 : alt ![1, 0] = 0 := by decide
    have hmult10 : Nat.multinomial (Finset.univ : Finset (Fin 2)) ![1, 0] = 1 := by decide
    rw [hpi, Finset.sum_pair hne_pair]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_one, pow_zero, Complex.ofReal_one, Complex.ofReal_zero,
      mul_one, mul_zero, zero_smul, add_zero, halt10, Nat.cast_zero, mul_zero,
      E_delta_zero_left_id, hmult10, Nat.cast_one]
    have hJ1 : J * J_inv_pow 1 = 1 := by simpa using J_pow_mul_J_inv_pow 1
    rw [mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, hJ1]
  rw [Finset.sum_mul, Fin.sum_univ_two]
  have h0 := hdir 0
  have h1 := hdir 1
  simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h0 h1 ⊢
  rw [h0, h1, hE0, hE1, one_mul, neg_one_mul, add_neg_cancel, Matrix.zero_apply]
  exact zero_ne_one

/-- Erratum 3 (Propositions 2 and 1): with the paper's `N ^ d`
    normalization instead of `N ^ (d - 1)`, `N = 2, d = 1, l = 0` gives `2 ≠ 1 = AP 2 0 1`. -/
theorem erratum3_inverse_dft_normalization_counterexample :
    ((2 : ℂ) ^ (1 : ℕ) •
      ((∑ n : Fin 2, E_delta 2 (2 * ((0 : Fin 2) : ℝ) - ((2 : ℕ) : ℝ)) (n : ℝ) *
        dirDerivG 2 1 ![1, 0] n) * J_inv_pow 1)) 0 0 ≠ (AP 2 0 1 : ℂ) := by
  let p : Convexity.StdSimplex NNReal (Fin 2) :=
    ⟨Finsupp.single 0 1, by intro i; simp, by simp⟩
  have htrue := inv_dft_dirDerivG_simplex 1 le_rfl p (0 : Fin 2)
  have hp_eq : (fun j : Fin 2 ↦ (p.weights j : ℝ)) = ![(1 : ℝ), 0] := by
    ext j; fin_cases j <;> simp [p]
  rw [hp_eq] at htrue
  have hAP : AP 2 0 1 = 1 := by
    rw [← card_piAntidiag_filter_alt_eq_AP]
    decide
  rw [hAP, Nat.cast_one]
  simp only [Nat.sub_self, pow_zero, one_smul] at htrue
  rw [pow_one, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, htrue]
  have huniq : (Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 1).filter
      (fun k ↦ alt k = ((0 : Fin 2) : ℕ)) = {![1, 0]} := by
    ext k
    constructor
    · intro hk
      have h1 : k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 1 :=
        (Finset.mem_filter.mp hk).1
      have h2 : alt k = 0 := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_piAntidiag, Fin.sum_univ_two] at h1
      have hk0 : k 0 ≤ 1 := by omega
      have hk1 : k 1 ≤ 1 := by omega
      interval_cases h_0 : k 0 <;> interval_cases h_1 : k 1
      · simp_all
      · have hk_eq : k = ![0, 1] := by
          ext i; fin_cases i <;> simp [h_0, h_1]
        have halt01 : alt ![0, 1] = 1 := by decide
        rw [hk_eq, halt01] at h2
        omega
      · have hk_eq : k = ![1, 0] := by
          ext i; fin_cases i <;> simp [h_0, h_1]
        simp [hk_eq]
      · omega
    · intro hk
      rw [Finset.mem_singleton.mp hk]
      decide
  rw [huniq, Finset.sum_singleton, TauCeti.Probability.multinomialWeightReal_def]
  have hmult : Nat.multinomial (Finset.univ : Finset (Fin 2)) ![1, 0] = 1 := by decide
  simp [p, hmult, Fin.prod_univ_two]

/-- Erratum 4 (Theorem 2, `main.tex:253–258`): for any `1 ≤ N`, the grid index `l_N = 0` lies in
    `{0, …, N - 1}` (satisfying `l_N < N` without `1 ≤ l_N`), and for `a = 0, b = 1, λ = 0` we have
    `discreteBetaPMF N 0 1 0 = 0 ≠ 2 = p_β(0; 1, 2)`. -/
theorem erratum4_discrete_beta_zero_index_counterexample {N : ℕ} (hN : 1 ≤ N) :
    0 ∈ Finset.range N ∧ discreteBetaPMF N 0 1 0 = 0 ∧
      discreteBetaPMF N 0 1 0 ≠ (1 + 1 : ℝ) :=
  ⟨Finset.mem_range.mpr hN, discreteBetaPMF_zero_index N 0 1, by
    rw [discreteBetaPMF_zero_index]
    norm_num⟩

end Papers.arxiv_2108_10158
