module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas M. Mikhaeil, Zahra Monfared, Daniel
   Durstewitz, "On the difficulty of learning chaotic dynamics with RNNs", arXiv:2110.07238
   (v1), https://arxiv.org/abs/2110.07238. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07238.ChaosAndGeneralCriteria
public import Papers.arxiv_2110_07238.ErrataCycleHyperplane

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Discrepancy #2: Chaotic PLRNN with Decoupled Parameter Directions

This module re-exports `ErrataCycleHyperplane` (Discrepancy #1) and commits compiling Lean 4
counterexamples on genuine `PLRNN` and MSE-loss carriers for the second source discrepancy
documented in `Papers/arxiv_2110_07238/README.md` for `arXiv:2110.07238v3`:

- **Discrepancy #2 — Theorem 2(ii) (lines 513--521, 1795--1838)**:
  On `cePLRNNChaos : PLRNN 1 2` (`A = diag(3/2, 1/2)`, `W = Matrix.of ![![-3, 0], ![0, 0]]`,
  `C = 0`, `h = ![1, 0]`), the open region `(-2, 2) × ℝ` is a basin of attraction for the chaotic
  invariant set `[-1/2, 1] × {0}`. Both at the explicit irrational seeds `z₁ = (√2 / 3, 1)` and
  `z₂ = (√2 / 3, -1)` and for 2D Lebesgue-almost every `(x₁, y₁) ∈ (-2, 2) × ℝ`, the orbit is
  bounded, smooth (`z_t m ≠ 0`), not asymptotically periodic, and has exact top Lyapunov exponent
  `Real.log (3/2) > 0`. Nevertheless, the `h₂` BPTT tangent satisfies `‖bpttVecTangent‖ < 2`,
  the full-rank MSE loss gradient `|∂L_T / ∂h₂| → 0` (even though `∂^+ z_t / ∂h₂ = e₂ ≠ 0`),
  `∂z_T / ∂w_{01} = 0` for `y₁ < 0`, and `∂L_T / ∂h₁ = 0` for the output readout
  `B_row = Matrix.of ![![0, 1]]`.

## Main declarations

- `Papers.arxiv_2110_07238.cePLRNNChaos`: concrete 2D tent-contraction `PLRNN 1 2`.
- `Papers.arxiv_2110_07238.tentThreeHalves`: scalar tent map `x ↦ 1 - (3/2) |x|`.
- `Papers.arxiv_2110_07238.cePLRNNChaosAttractor`: bounded forward-invariant chaotic set
  `[-1/2, 1] × {0}`.
- `Papers.arxiv_2110_07238.erratum2_plrnn_chaos_irrational`: explicit irrational-seed
  counterexample to unamended Theorem 2(ii).
- `Papers.arxiv_2110_07238.erratum2_plrnn_chaos_ae`: 2D Lebesgue-a.e. counterexample on the open
  basin `(-2, 2) × ℝ`.

## Source correspondence

- `neurips_2022.tex` Section 3.3 Theorem 2 (lines 513--521) and Appendix A.2.2 (lines 1795--1838).

## Formalization notes

Documents that Theorem 2(ii) requires non-cancellation and expanding-subspace alignment conditions
to deduce BPTT parameter-tangent and MSE loss-gradient divergence from `λ > 0`; see
`Papers/arxiv_2110_07238/README.md` and `ChaosAndGeneralCriteria.lean`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix MeasureTheory Metric Topology
open scoped Matrix.Norms.L2Operator

/-! ### Discrepancy #2: Chaotic Product System with Decoupled Directions (Theorem 2(ii)) -/

section Erratum2ChaoticPLRNN

/-- Concrete 2D `PLRNN` (`A = diag(3/2, 1/2)`, `W = Matrix.of ![![-3, 0], ![0, 0]]`, `C = 0`,
`h = ![1, 0]`), i.e., `F(x, y) = (1 - (3/2) |x|, (1/2) y)`, admitting the chaotic invariant set
`Γ* = [-1/2, 1] × {0}` with open basin `(-2, 2) × ℝ` and positive Lyapunov exponent
`Real.log (3/2) > 0`, yet bounded `h₂` tangent (`< 2`) and vanishing full-rank MSE gradient
`∂L_T / ∂h₂ → 0`. -/
noncomputable def cePLRNNChaos : PLRNN 1 2 where
  autoDiag := ![3 / 2, 1 / 2]
  connWeight := Matrix.of ![![-(3 : ℝ), 0], ![0, 0]]
  inputWeight := 0
  bias := ![1, 0]

/-- Scalar tent map `x ↦ 1 - (3/2) |x|` governing the first coordinate of `cePLRNNChaos`. -/
noncomputable def tentThreeHalves (x : ℝ) : ℝ :=
  1 - (3 / 2 : ℝ) * |x|

private lemma cePLRNNChaos_step_eq (z : EuclideanSpace ℝ (Fin 2)) :
    (cePLRNNChaos.step 0 z) 0 = tentThreeHalves (z 0) ∧
    (cePLRNNChaos.step 0 z) 1 = (1 / 2 : ℝ) * z 1 := by
  have hz01 : (3 / 2 : ℝ) * z 0 - 3 * NeuralNetwork.relu (z 0) + 1 = tentThreeHalves (z 0) := by
    rw [NeuralNetwork.relu_def, tentThreeHalves]
    rcases le_total (z 0) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hsymm : ∀ (v : Fin 2 → ℝ) (i : Fin 2),
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) i = v i := fun _ _ ↦ rfl
  rw [PLRNN.step_def, PLRNN.autoMatrix_def]
  simp only [PiLp.add_apply, toEuclideanCLM_eq_symm_mulVec, hsymm, vecAct_def,
    NeuralNetwork.multidimAct_def]
  constructor
  · simp [cePLRNNChaos, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith [hz01]
  · simp [cePLRNNChaos, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma cePLRNNChaos_iterate_coords (z : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    ((cePLRNNChaos.step 0)^[t] z) 0 = tentThreeHalves^[t] (z 0) ∧
    ((cePLRNNChaos.step 0)^[t] z) 1 = (1 / 2 : ℝ) ^ t * z 1 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hst := cePLRNNChaos_step_eq ((cePLRNNChaos.step 0)^[k] z)
    rw [hst.1, hst.2, ih.1, ih.2, pow_succ']
    constructor <;> [rfl; ring]

private lemma tentThreeHalves_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) 1) :
    tentThreeHalves x ∈ Set.Icc (-1 / 2 : ℝ) 1 := by
  rw [Set.mem_Icc] at hx ⊢
  rw [tentThreeHalves]
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h]; constructor <;> linarith
  · rw [abs_of_nonneg h]; constructor <;> linarith

private lemma tentThreeHalves_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    tentThreeHalves x ∈ Set.Ioo (-2 : ℝ) 2 := by
  rw [Set.mem_Ioo] at hx ⊢
  rw [tentThreeHalves]
  have habs : |x| < 2 := abs_lt.mpr hx
  constructor <;> linarith [abs_nonneg x]

private lemma tentThreeHalves_eventually_Icc {x : ℝ} (hx : x ∈ Set.Ioo (-2 : ℝ) 2) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, tentThreeHalves^[t] x ∈ Set.Icc (-1 / 2 : ℝ) 1 := by
  have hinv : ∀ t : ℕ, tentThreeHalves^[t] x ∈ Set.Ioo (-2 : ℝ) 2 := fun t ↦ by
    induction t with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact tentThreeHalves_mem_Ioo ih
  have hexists : ∃ t₀ : ℕ, tentThreeHalves^[t₀] x ∈ Set.Icc (-1 / 2 : ℝ) 1 := by
    by_contra hnone
    push Not at hnone
    have hnot_pos : ∀ t : ℕ, tentThreeHalves^[t] x < 0 := by
      intro t
      by_cases ht0 : tentThreeHalves^[t] x < 0
      · exact ht0
      · exfalso
        have ht_ge : 0 ≤ tentThreeHalves^[t] x := not_lt.mp ht0
        have hgt1 : 1 < tentThreeHalves^[t] x := by
          by_contra hle
          exact hnone t ⟨by linarith, not_lt.mp hle⟩
        have hnext : tentThreeHalves^[t + 1] x < -1 / 2 := by
          rw [Function.iterate_succ_apply', tentThreeHalves, abs_of_nonneg ht_ge]
          linarith
        have hstep_pos : ∀ k : ℕ, tentThreeHalves^[t + 1 + k] x < -1 / 2 := by
          intro k
          induction k with
          | zero => exact hnext
          | succ m ihm =>
            rw [show t + 1 + (m + 1) = (t + 1 + m) + 1 by omega]
            have hm_neg : tentThreeHalves^[t + 1 + m] x < 0 := by linarith
            by_contra hnot
            have hge1 : 1 < tentThreeHalves^[(t + 1 + m) + 1] x := by
              by_contra hle
              exact hnone ((t + 1 + m) + 1) ⟨not_lt.mp hnot, not_lt.mp hle⟩
            rw [Function.iterate_succ_apply', tentThreeHalves, abs_of_neg hm_neg] at hge1
            linarith
        have hgrow : ∀ k : ℕ,
            tentThreeHalves^[t + 1 + k] x + 2 =
              (3 / 2 : ℝ) ^ k * (tentThreeHalves^[t + 1] x + 2) := by
          intro k
          induction k with
          | zero => simp
          | succ m ihm =>
            have hm_neg : tentThreeHalves^[t + 1 + m] x < 0 := by linarith [hstep_pos m]
            rw [show t + 1 + (m + 1) = (t + 1 + m) + 1 by omega, Function.iterate_succ_apply',
              tentThreeHalves, abs_of_neg hm_neg, pow_succ']
            linarith [ihm]
        have hpos_init : 0 < tentThreeHalves^[t + 1] x + 2 := by
          linarith [(Set.mem_Ioo.mp (hinv (t + 1))).1]
        have hlim : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k * (tentThreeHalves^[t + 1] x + 2))
            atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hpos_init
        obtain ⟨k, hk⟩ := (hlim.eventually (eventually_gt_atTop 2)).exists
        have hlt2' : tentThreeHalves^[t + 1 + k] x + 2 < 2 := by linarith [hstep_pos k]
        linarith [hk, hgrow k]
    have hgrow : ∀ t : ℕ, tentThreeHalves^[t] x + 2 = (3 / 2 : ℝ) ^ t * (x + 2) := fun t ↦ by
      induction t with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', tentThreeHalves, abs_of_neg (hnot_pos k), pow_succ']
        linarith
    have hpos_init : 0 < x + 2 := by linarith [(Set.mem_Ioo.mp hx).1]
    have hlim : Tendsto (fun t : ℕ ↦ (3 / 2 : ℝ) ^ t * (x + 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hpos_init
    obtain ⟨t, ht⟩ := (hlim.eventually (eventually_gt_atTop 2)).exists
    have hlt2 : tentThreeHalves^[t] x + 2 < 2 := by linarith [hnot_pos t]
    linarith [ht, hgrow t]
  obtain ⟨T₀, hT₀⟩ := hexists
  refine ⟨T₀, fun t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction m with
  | zero => exact hT₀
  | succ k ih =>
    rw [show T₀ + (k + 1) = (T₀ + k) + 1 by omega, Function.iterate_succ_apply']
    exact tentThreeHalves_mem_Icc ih

private lemma cePLRNNChaos_regionMatrix_eq (z : EuclideanSpace ℝ (Fin 2)) :
    cePLRNNChaos.regionMatrix z =
      Matrix.diagonal ![if 0 < z 0 then -(3 / 2 : ℝ) else (3 / 2 : ℝ), (1 / 2 : ℝ)] := by
  rw [PLRNN.regionMatrix_def, PLRNN.autoMatrix_def, PLRNN.activeDiag_def]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · by_cases h : 0 < z.ofLp 0 <;>
      simp [cePLRNNChaos, Matrix.diagonal, PLRNN.activeIndicator_apply, h]; norm_num
  · simp [cePLRNNChaos, Matrix.diagonal]
  · simp [cePLRNNChaos, Matrix.diagonal]
  · simp [cePLRNNChaos, Matrix.diagonal]

private lemma matProd_diagonal_two (d₀ d₁ : ℕ → ℝ) (n : ℕ) :
    matProd (fun k ↦ Matrix.diagonal ![d₀ k, d₁ k]) n =
      Matrix.diagonal ![∏ k ∈ Finset.range n, d₀ k, ∏ k ∈ Finset.range n, d₁ k] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [matProd_succ, ih, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Finset.prod_range_succ, mul_comm]

private lemma tentThreeHalves_lipschitz (a b : ℝ) :
    |tentThreeHalves a - tentThreeHalves b| ≤ (3 / 2 : ℝ) * |a - b| := by
  rw [tentThreeHalves, tentThreeHalves]
  have heq : 1 - (3 / 2 : ℝ) * |a| - (1 - (3 / 2 : ℝ) * |b|) = (3 / 2 : ℝ) * (|b| - |a|) := by
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using abs_abs_sub_abs_le a b)
    (by norm_num)

private lemma tentThreeHalves_iterate_lipschitz (k : ℕ) (a b : ℝ) :
    |tentThreeHalves^[k] a - tentThreeHalves^[k] b| ≤ (3 / 2 : ℝ) ^ k * |a - b| := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (tentThreeHalves_lipschitz _ _).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 3 / 2))

private lemma tentThreeHalves_zero_iterate_form (k : ℕ) (hk : 1 ≤ k) :
    ∃ m : ℤ, Odd m ∧ tentThreeHalves^[k] 0 = (m : ℝ) / (2 : ℝ) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, odd_one, by simp [tentThreeHalves]⟩
  | succ n hn ih =>
    rcases ih with ⟨m, hm, heq⟩
    have hn1 : 1 ≤ n := hn
    rw [Function.iterate_succ_apply', heq, tentThreeHalves, abs_div,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (n - 1)), Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      have hpow : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
      rw [hpow, pow_succ']; simp
    have hexact : 1 - (3 / 2 : ℝ) * (|↑m| / (2 : ℝ) ^ (n - 1)) =
        (((2 ^ n : ℤ) - 3 * |m| : ℤ) : ℝ) / (2 : ℝ) ^ n := by
      push_cast
      rw [h2]
      have hp : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hp]
    rw [hexact]
    refine ⟨(2 ^ n : ℤ) - 3 * |m|, ?_, rfl⟩
    have heven : Even ((2 : ℤ) ^ n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have hodd_abs : Odd |m| := by
      rcases le_total 0 m with hm0 | hm0
      · rw [abs_of_nonneg hm0]; exact hm
      · rw [abs_of_nonpos hm0]; exact hm.neg
    have hodd3 : Odd (3 * |m|) := (by decide : Odd (3 : ℤ)).mul hodd_abs
    simpa [sub_eq_add_neg] using heven.add_odd hodd3.neg

private lemma tentThreeHalves_zero_iterate_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    tentThreeHalves^[k] 0 ≠ 0 := by
  rcases tentThreeHalves_zero_iterate_form k hk with ⟨m, hm, heq⟩
  rw [heq]
  have hm0 : m ≠ 0 := fun h ↦ by subst h; simp at hm
  exact div_ne_zero (Int.cast_ne_zero.mpr hm0) (pow_ne_zero _ (by norm_num))

private lemma tentThreeHalves_same_sign_step {a b : ℝ} (hab : 0 ≤ a * b) :
    |tentThreeHalves a - tentThreeHalves b| = (3 / 2 : ℝ) * |a - b| := by
  rw [tentThreeHalves, tentThreeHalves]
  have heq : 1 - (3 / 2 : ℝ) * |a| - (1 - (3 / 2 : ℝ) * |b|) = (3 / 2 : ℝ) * (|b| - |a|) := by
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  rcases mul_nonneg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_sub_comm]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    congr 1; rw [show -b - -a = a - b by ring]

private lemma tentThreeHalves_irrational_form (x : ℝ) (hx : Irrational x) (t : ℕ) :
    ∃ (q : ℚ) (s : ℤ), (s = 1 ∨ s = -1) ∧
      tentThreeHalves^[t] x = (q : ℝ) + (s : ℝ) * (3 / 2 : ℝ) ^ t * x := by
  induction t with
  | zero => exact ⟨0, 1, Or.inl rfl, by simp⟩
  | succ n ih =>
    rcases ih with ⟨q, s, hs, heq⟩
    have hne0 : tentThreeHalves^[n] x ≠ 0 := by
      rw [heq]
      intro h0
      let r : ℚ := s * (3 / 2 : ℚ) ^ n
      have hr0 : r ≠ 0 := by
        dsimp only [r]
        rcases hs with rfl | rfl <;> positivity
      have hirr : Irrational ((q : ℝ) + (r : ℝ) * x) :=
        irrational_ratCast_add_iff.mpr (irrational_ratCast_mul_iff.mpr ⟨hr0, hx⟩)
      have hcast : (q : ℝ) + (s : ℝ) * (3 / 2 : ℝ) ^ n * x = (q : ℝ) + (r : ℝ) * x := by
        dsimp only [r]; push_cast; ring
      rw [← hcast, h0] at hirr
      exact not_irrational_zero hirr
    rw [Function.iterate_succ_apply', tentThreeHalves]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · rw [abs_of_neg hlt, heq]
      refine ⟨1 + (3 / 2 : ℚ) * q, s, hs, ?_⟩
      push_cast; rw [pow_succ']; ring
    · rw [abs_of_pos hgt, heq]
      refine ⟨1 - (3 / 2 : ℚ) * q, -s, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
      · push_cast; rw [pow_succ']; ring

private lemma tentThreeHalves_irrational_ne_zero {x : ℝ} (hx : Irrational x) (t : ℕ) :
    tentThreeHalves^[t] x ≠ 0 := by
  rcases tentThreeHalves_irrational_form x hx t with ⟨q, s, hs, heq⟩
  rw [heq]
  intro h0
  let r : ℚ := s * (3 / 2 : ℚ) ^ t
  have hr0 : r ≠ 0 := by
    dsimp only [r]
    rcases hs with rfl | rfl <;> positivity
  have hirr : Irrational ((q : ℝ) + (r : ℝ) * x) :=
    irrational_ratCast_add_iff.mpr (irrational_ratCast_mul_iff.mpr ⟨hr0, hx⟩)
  have hcast : (q : ℝ) + (s : ℝ) * (3 / 2 : ℝ) ^ t * x = (q : ℝ) + (r : ℝ) * x := by
    dsimp only [r]; push_cast; ring
  rw [← hcast, h0] at hirr
  exact not_irrational_zero hirr

private lemma tentThreeHalves_irrational_ne_shift {x : ℝ} (hx : Irrational x) (t k : ℕ)
    (hk : 1 ≤ k) : tentThreeHalves^[t + k] x ≠ tentThreeHalves^[t] x := by
  rcases tentThreeHalves_irrational_form x hx (t + k) with ⟨q₁, s₁, hs₁, heq₁⟩
  rcases tentThreeHalves_irrational_form x hx t with ⟨q₂, s₂, hs₂, heq₂⟩
  rw [heq₁, heq₂]
  intro heq
  let r : ℚ := s₁ * (3 / 2 : ℚ) ^ (t + k) - s₂ * (3 / 2 : ℚ) ^ t
  have hr_ne : r ≠ 0 := by
    intro hr0
    have h1 : |(s₁ : ℝ) * (3 / 2 : ℝ) ^ (t + k)| = |(s₂ : ℝ) * (3 / 2 : ℝ) ^ t| := by
      have hsub : ((r : ℚ) : ℝ) = 0 := by simp [hr0]
      dsimp only [r] at hsub
      push_cast at hsub
      rw [sub_eq_zero.mp hsub]
    have hs1 : |(s₁ : ℝ)| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hs2 : |(s₂ : ℝ)| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
    rw [abs_mul, hs1, one_mul, abs_mul, hs2, one_mul,
      abs_of_pos (pow_pos (by norm_num) _), abs_of_pos (pow_pos (by norm_num) _)] at h1
    have hlt : (3 / 2 : ℝ) ^ t < (3 / 2 : ℝ) ^ (t + k) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hirr : Irrational (((q₁ - q₂ : ℚ) : ℝ) + (r : ℝ) * x) :=
    irrational_ratCast_add_iff.mpr (irrational_ratCast_mul_iff.mpr ⟨hr_ne, hx⟩)
  have hzero : ((q₁ - q₂ : ℚ) : ℝ) + (r : ℝ) * x = 0 := by
    dsimp only [r]
    push_cast
    linarith
  rw [hzero] at hirr
  exact not_irrational_zero hirr

private lemma tentThreeHalves_not_asymptotically_periodic {x : ℝ} (hx : Irrational x) :
    ¬ ∃ k ≥ 1, Tendsto (fun t ↦ |tentThreeHalves^[t + k] x - tentThreeHalves^[t] x|)
      atTop (𝓝 0) := by
  rintro ⟨k, hk, hlim⟩
  set c : ℝ := |tentThreeHalves^[k] 0|
  have hc_pos : 0 < c := abs_pos.mpr (tentThreeHalves_zero_iterate_ne_zero hk)
  let δ : ℝ := c / (2 * (3 / 2 : ℝ) ^ k + 2)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hpow_half : (3 / 2 : ℝ) ^ k * δ < c / 2 := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]
    have hp : (0 : ℝ) < (3 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    nlinarith [hc_pos]
  obtain ⟨T, hT⟩ := (hlim.eventually (Metric.ball_mem_nhds 0 hδ_pos)).exists_forall_of_atTop
  have hlt_δ : ∀ t ≥ T, |tentThreeHalves^[t + k] x - tentThreeHalves^[t] x| < δ := fun t ht ↦ by
    have h := hT t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at h
  have hsame : ∀ t ≥ T, 0 ≤ tentThreeHalves^[t] x * tentThreeHalves^[t + k] x := by
    intro t ht
    by_contra hneg
    have hneg' : tentThreeHalves^[t] x * tentThreeHalves^[t + k] x < 0 := lt_of_not_ge hneg
    have hlt_d := hlt_δ t ht
    have hxt_lt : |tentThreeHalves^[t] x| < δ := by
      rcases mul_neg_iff.mp hneg' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1]
        have : tentThreeHalves^[t] x < |tentThreeHalves^[t + k] x - tentThreeHalves^[t] x| := by
          rw [abs_of_neg (by linarith)]; linarith
        linarith
      · rw [abs_of_neg h1]
        have : -tentThreeHalves^[t] x < |tentThreeHalves^[t + k] x - tentThreeHalves^[t] x| := by
          rw [abs_of_pos (by linarith)]; linarith
        linarith
    have hxtk_lt : |tentThreeHalves^[t + k] x| < δ := by
      rcases mul_neg_iff.mp hneg' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_neg h2]
        have :
            -tentThreeHalves^[t + k] x < |tentThreeHalves^[t + k] x - tentThreeHalves^[t] x| := by
          rw [abs_of_neg (by linarith)]; linarith
        linarith
      · rw [abs_of_pos h2]
        have : tentThreeHalves^[t + k] x < |tentThreeHalves^[t + k] x - tentThreeHalves^[t] x| := by
          rw [abs_of_pos (by linarith)]; linarith
        linarith
    have hδ_half : δ < c / 2 := by
      dsimp only [δ]
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have hp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith [hc_pos]
    have hlip : |tentThreeHalves^[t + k] x - tentThreeHalves^[k] 0| ≤
        (3 / 2 : ℝ) ^ k * |tentThreeHalves^[t] x| := by
      rw [add_comm t k, Function.iterate_add_apply]
      simpa only [sub_zero] using tentThreeHalves_iterate_lipschitz k (tentThreeHalves^[t] x) 0
    have hlip' : |tentThreeHalves^[t + k] x - tentThreeHalves^[k] 0| < c / 2 :=
      hlip.trans_lt ((mul_lt_mul_of_pos_left hxt_lt (pow_pos (by norm_num) k)).trans hpow_half)
    have htri : c ≤ |tentThreeHalves^[t + k] x| +
        |tentThreeHalves^[t + k] x - tentThreeHalves^[k] 0| := by
      dsimp only [c]
      calc |tentThreeHalves^[k] 0|
          = |tentThreeHalves^[t + k] x - (tentThreeHalves^[t + k] x - tentThreeHalves^[k] 0)| := by
            congr 1; ring
        _ ≤ |tentThreeHalves^[t + k] x| +
            |tentThreeHalves^[t + k] x - tentThreeHalves^[k] 0| := abs_sub _ _
    linarith
  have hgrow : ∀ m : ℕ,
      |tentThreeHalves^[T + m + k] x - tentThreeHalves^[T + m] x| =
        (3 / 2 : ℝ) ^ m * |tentThreeHalves^[T + k] x - tentThreeHalves^[T] x| := fun m ↦ by
    induction m with
    | zero => simp
    | succ j ih =>
      have hj : T ≤ T + j := Nat.le_add_right T j
      rw [show T + (j + 1) + k = (T + j + k) + 1 by omega,
        show T + (j + 1) = (T + j) + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply',
        tentThreeHalves_same_sign_step (by simpa only [mul_comm] using hsame (T + j) hj),
        ih, pow_succ']
      ring
  have hne : tentThreeHalves^[T + k] x ≠ tentThreeHalves^[T] x :=
    tentThreeHalves_irrational_ne_shift hx T k hk
  have hpos_diff : 0 < |tentThreeHalves^[T + k] x - tentThreeHalves^[T] x| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdiv : Tendsto (fun m : ℕ ↦
      (3 / 2 : ℝ) ^ m * |tentThreeHalves^[T + k] x - tentThreeHalves^[T] x|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hpos_diff
  obtain ⟨m, hm⟩ := (hdiv.eventually (eventually_gt_atTop δ)).exists
  have hbd := hlt_δ (T + m) (Nat.le_add_right T m)
  rw [hgrow m] at hbd
  linarith

private lemma cePLRNNChaos_hasFDerivAt_of_ne_zero {z : EuclideanSpace ℝ (Fin 2)}
    (hx : z 0 ≠ 0) :
    HasFDerivAt (cePLRNNChaos.step 0)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (cePLRNNChaos.regionMatrix z)) z := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    if 0 < z 0 then {w | 0 < w 0} else {w | w 0 < 0}
  have hU_open : IsOpen U := by
    dsimp only [U]
    split_ifs
    · exact isOpen_lt continuous_const ((continuous_apply 0).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).continuous)
    · exact isOpen_lt ((continuous_apply 0).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).continuous) continuous_const
  have hzU : z ∈ U := by
    dsimp only [U]
    split_ifs with hz0
    · exact hz0
    · exact lt_of_le_of_ne (not_lt.mp hz0) hx
  have heq : ∀ w ∈ U, cePLRNNChaos.step 0 w =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (cePLRNNChaos.regionMatrix z) w +
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] := by
    intro w hw
    have hstep := cePLRNNChaos_step_eq w
    have hreg := cePLRNNChaos_regionMatrix_eq z
    have hsymm : ∀ (v : Fin 2 → ℝ) (j : Fin 2),
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) j = v j := fun _ _ ↦ rfl
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [hstep.1, PiLp.add_apply, hreg, toEuclideanCLM_eq_symm_mulVec, hsymm, hsymm,
        Matrix.mulVec_diagonal]
      dsimp only [U] at hw
      split_ifs at hw with hz0
      · have hw0 : 0 < w 0 := hw
        simp [hz0, tentThreeHalves, abs_of_pos hw0]; ring
      · have hw0 : w 0 < 0 := hw
        simp [hz0, tentThreeHalves, abs_of_neg hw0]; ring
    · rw [hstep.2, PiLp.add_apply, hreg, toEuclideanCLM_eq_symm_mulVec, hsymm, hsymm,
        Matrix.mulVec_diagonal]
      simp
  have haff : HasFDerivAt
      (fun w ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (cePLRNNChaos.regionMatrix z) w +
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (cePLRNNChaos.regionMatrix z)) z :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (cePLRNNChaos.regionMatrix z)).hasFDerivAt.add_const _
  exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hzU) heq)

private lemma cePLRNNChaos_lyap_of_ne_zero (z : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ t : ℕ, ((cePLRNNChaos.step 0)^[t] z) 0 ≠ 0) :
    HasTopLyapunovExp (fun t ↦ cePLRNNChaos.regionMatrix ((cePLRNNChaos.step 0)^[t] z))
      (Real.log (3 / 2 : ℝ)) ∧
    HasTopLyapunovExpCLM (fun t ↦ fderiv ℝ (cePLRNNChaos.step 0) ((cePLRNNChaos.step 0)^[t] z))
      (Real.log (3 / 2 : ℝ)) ∧
    (∀ T : ℕ, ‖fderiv ℝ ((cePLRNNChaos.step 0)^[T]) z‖ = (3 / 2 : ℝ) ^ T) := by
  have hnorm : ∀ n : ℕ,
      ‖matProd (fun t ↦ cePLRNNChaos.regionMatrix ((cePLRNNChaos.step 0)^[t] z)) n‖ =
        (3 / 2 : ℝ) ^ n := fun n ↦ by
    have hfun : (fun t ↦ cePLRNNChaos.regionMatrix ((cePLRNNChaos.step 0)^[t] z)) =
        fun t ↦ Matrix.diagonal ![if 0 < ((cePLRNNChaos.step 0)^[t] z) 0 then -(3 / 2 : ℝ)
          else (3 / 2 : ℝ), (1 / 2 : ℝ)] :=
      funext fun t ↦ cePLRNNChaos_regionMatrix_eq _
    rw [hfun, matProd_diagonal_two, Matrix.l2_opNorm_diagonal]
    let v : Fin 2 → ℝ := ![∏ k ∈ Finset.range n,
      if 0 < ((cePLRNNChaos.step 0)^[k] z) 0 then -(3 / 2 : ℝ) else (3 / 2 : ℝ),
      ∏ _k ∈ Finset.range n, (1 / 2 : ℝ)]
    change ‖v‖ = (3 / 2 : ℝ) ^ n
    have h0 : ‖v 0‖ = (3 / 2 : ℝ) ^ n := by
      dsimp only [v]
      rw [Matrix.cons_val_zero, Real.norm_eq_abs, Finset.abs_prod]
      have hconst : ∀ k ∈ Finset.range n,
          |if 0 < ((cePLRNNChaos.step 0)^[k] z) 0 then -(3 / 2 : ℝ) else (3 / 2 : ℝ)| =
            (3 / 2 : ℝ) := fun k _ ↦ by split_ifs <;> norm_num
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_range]
    have h1 : ‖v 1‖ ≤ (3 / 2 : ℝ) ^ n := by
      dsimp only [v]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, Finset.prod_const, Finset.card_range,
        Real.norm_eq_abs, abs_of_pos (pow_pos (by norm_num) n)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.forall_fin_two.mpr ⟨h0.le, h1⟩)) ?_
    exact h0.symm.le.trans (norm_le_pi_norm v (0 : Fin 2))
  have hlyap : HasTopLyapunovExp (fun t ↦ cePLRNNChaos.regionMatrix ((cePLRNNChaos.step 0)^[t] z))
      (Real.log (3 / 2 : ℝ)) := by
    rw [hasTopLyapunovExp_iff]
    refine ⟨Eventually.of_forall fun n ↦ by rw [hnorm n]; positivity, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hnorm n, Real.log_pow, mul_div_cancel_left₀ _ hn_pos]
  have hfd : (fun t ↦ fderiv ℝ (cePLRNNChaos.step 0) ((cePLRNNChaos.step 0)^[t] z)) =
      fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (cePLRNNChaos.regionMatrix ((cePLRNNChaos.step 0)^[t] z)) :=
    funext fun t ↦ (cePLRNNChaos_hasFDerivAt_of_ne_zero (hx t)).fderiv
  have hclm : HasTopLyapunovExpCLM
      (fun t ↦ fderiv ℝ (cePLRNNChaos.step 0) ((cePLRNNChaos.step 0)^[t] z))
      (Real.log (3 / 2 : ℝ)) := by
    simpa only [hfd] using hasTopLyapunovExp_iff_clm.mp hlyap
  have hiter : ∀ T : ℕ, ‖fderiv ℝ ((cePLRNNChaos.step 0)^[T]) z‖ = (3 / 2 : ℝ) ^ T := fun T ↦ by
    have hdiff : ∀ t < T, DifferentiableAt ℝ (cePLRNNChaos.step 0)
        ((cePLRNNChaos.step 0)^[t] z) := fun t _ ↦
      (cePLRNNChaos_hasFDerivAt_of_ne_zero (hx t)).differentiableAt
    rw [fderiv_iterate_eq_clmProd (cePLRNNChaos.step 0) z T hdiff, hfd,
      ← toEuclideanCLM_matProd, Matrix.l2_opNorm_toEuclideanCLM, hnorm T]
  exact ⟨hlyap, hclm, hiter⟩

/-- Chaotic invariant set `Γ* = [-1/2, 1] × {0}` for `cePLRNNChaos`. -/
def cePLRNNChaosAttractor : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 0 ∈ Set.Icc (-1 / 2 : ℝ) 1 ∧ w 1 = 0}

private lemma cePLRNNChaos_attractor_invariant_and_bounded :
    cePLRNNChaosAttractor.Nonempty ∧
    Bornology.IsBounded cePLRNNChaosAttractor ∧
    (∀ w ∈ cePLRNNChaosAttractor, cePLRNNChaos.step 0 w ∈ cePLRNNChaosAttractor) := by
  refine ⟨⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0], by norm_num [cePLRNNChaosAttractor]⟩,
    ?_, ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun w hw ↦ ?_⟩
    rcases hw with ⟨hw0, hw1⟩
    rw [Set.mem_Icc] at hw0
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two, hw1]
    simp only [Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, add_zero, sq_abs]
    nlinarith [hw0.1, hw0.2]
  · intro w hw
    rcases hw with ⟨hw0, hw1⟩
    have hst := cePLRNNChaos_step_eq w
    exact ⟨by rw [hst.1]; exact tentThreeHalves_mem_Icc hw0, by rw [hst.2, hw1, mul_zero]⟩

private lemma cePLRNNChaos_basin_tendsto_and_bounded (z : EuclideanSpace ℝ (Fin 2))
    (hz0 : z 0 ∈ Set.Ioo (-2 : ℝ) 2) :
    Tendsto (fun t ↦ Metric.infDist ((cePLRNNChaos.step 0)^[t] z) cePLRNNChaosAttractor)
      atTop (𝓝 0) ∧
    (∀ t : ℕ, ‖(cePLRNNChaos.step 0)^[t] z‖ ≤ 2 + |z 1|) := by
  have hinv0 : ∀ t : ℕ, ((cePLRNNChaos.step 0)^[t] z) 0 ∈ Set.Ioo (-2 : ℝ) 2 := fun t ↦ by
    rw [(cePLRNNChaos_iterate_coords z t).1]
    induction t with
    | zero => exact hz0
    | succ k ih => rw [Function.iterate_succ_apply']; exact tentThreeHalves_mem_Ioo ih
  have hbd : ∀ t : ℕ, ‖(cePLRNNChaos.step 0)^[t] z‖ ≤ 2 + |z 1| := fun t ↦ by
    have h0 := Set.mem_Ioo.mp (hinv0 t)
    have h1 : |((cePLRNNChaos.step 0)^[t] z) 1| ≤ |z 1| := by
      rw [(cePLRNNChaos_iterate_coords z t).2, abs_mul,
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    have h0_sq : ((cePLRNNChaos.step 0)^[t] z) 0 ^ 2 ≤ 4 := by nlinarith [h0.1, h0.2]
    have h1_sq : ((cePLRNNChaos.step 0)^[t] z) 1 ^ 2 ≤ |z 1| ^ 2 := by
      nlinarith [abs_le.mp h1, abs_nonneg (z 1)]
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (z 1)]
  obtain ⟨T₀, hT₀⟩ := tentThreeHalves_eventually_Icc hz0
  have hdist : ∀ t ≥ T₀,
      Metric.infDist ((cePLRNNChaos.step 0)^[t] z) cePLRNNChaosAttractor ≤
        |(1 / 2 : ℝ) ^ t * z 1| := by
    intro t ht
    let p : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((cePLRNNChaos.step 0)^[t] z) 0, 0]
    have hp_mem : p ∈ cePLRNNChaosAttractor := by
      refine ⟨?_, rfl⟩
      change ((cePLRNNChaos.step 0)^[t] z) 0 ∈ Set.Icc (-1 / 2 : ℝ) 1
      rw [(cePLRNNChaos_iterate_coords z t).1]
      exact hT₀ t ht
    refine (Metric.infDist_le_dist_of_mem hp_mem).trans_eq ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hdiff0 : ((cePLRNNChaos.step 0)^[t] z - p) 0 = 0 := by
      change ((cePLRNNChaos.step 0)^[t] z) 0 - ((cePLRNNChaos.step 0)^[t] z) 0 = 0
      ring
    have hdiff1 : ((cePLRNNChaos.step 0)^[t] z - p) 1 = (1 / 2 : ℝ) ^ t * z 1 := by
      change ((cePLRNNChaos.step 0)^[t] z) 1 - 0 = _
      rw [(cePLRNNChaos_iterate_coords z t).2, sub_zero]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff0, hdiff1, abs_zero, zero_pow two_ne_zero,
      zero_add, sq_abs, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun t : ℕ ↦ |(1 / 2 : ℝ) ^ t * z 1|) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const |z 1|
    simpa only [zero_mul, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _)] using
      hpow
  exact ⟨squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    (eventually_ge_atTop T₀ |>.mono hdist) hlim, hbd⟩

private lemma cePLRNNChaos_not_asymptotically_periodic (z : EuclideanSpace ℝ (Fin 2))
    (hirr : Irrational (z 0)) :
    ¬ ∃ k ≥ 1,
      Tendsto (fun t ↦ ‖(cePLRNNChaos.step 0)^[t + k] z - (cePLRNNChaos.step 0)^[t] z‖)
        atTop (𝓝 0) := by
  rintro ⟨k, hk, hlim⟩
  apply tentThreeHalves_not_asymptotically_periodic hirr
  refine ⟨k, hk, squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hlim⟩
  rw [← (cePLRNNChaos_iterate_coords z (t + k)).1, ← (cePLRNNChaos_iterate_coords z t).1]
  simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le ((cePLRNNChaos.step 0)^[t + k] z - (cePLRNNChaos.step 0)^[t] z) 0

private lemma cePLRNNChaos_withBiasEntry1_step_coords (δ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ((cePLRNNChaos.withBiasEntry 1 δ).step 0 w) 0 = tentThreeHalves (w 0) ∧
    ((cePLRNNChaos.withBiasEntry 1 δ).step 0 w) 1 = (1 / 2 : ℝ) * w 1 + δ := by
  rw [cePLRNNChaos.step_withBiasEntry_eq 1 δ 0 w]
  have hst := cePLRNNChaos_step_eq w
  have hb1 : cePLRNNChaos.bias 1 = 0 := rfl
  simp [hst.1, hst.2, hb1, EuclideanSpace.single]

private lemma cePLRNNChaos_withBiasEntry1_paramOrbit (z : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (T : ℕ) :
    let F_h2 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withBiasEntry 1 d).step 0 w
    paramOrbit F_h2 z δ T = (cePLRNNChaos.step 0)^[T] z +
      (δ * ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  intro F_h2
  have hcoords : ∀ t : ℕ,
      (paramOrbit F_h2 z δ t) 0 = tentThreeHalves^[t] (z 0) ∧
      (paramOrbit F_h2 z δ t) 1 =
        (1 / 2 : ℝ) ^ t * z 1 + δ * ∑ k ∈ Finset.range t, (1 / 2 : ℝ) ^ k := fun t ↦ by
    induction t with
    | zero => simp [F_h2]
    | succ m ih =>
      rw [paramOrbit_succ]
      have hst := cePLRNNChaos_withBiasEntry1_step_coords δ (paramOrbit F_h2 z δ m)
      rw [hst.1, hst.2, ih.1, ih.2, Function.iterate_succ_apply', pow_succ']
      constructor
      · rfl
      · have hsum : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k =
            1 + (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
        rw [hsum]
        ring
  have horb := cePLRNNChaos_iterate_coords z T
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [EuclideanSpace.single, (hcoords T).1, horb.1]
  · simp [EuclideanSpace.single, (hcoords T).2, horb.2]

private lemma sum_half_pow_lt_two (T : ℕ) : ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k < 2 := by
  have hgeom := geom_sum_mul (1 / 2 : ℝ) T
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ T := pow_pos (by norm_num) T
  linarith

private lemma cePLRNNChaos_withBiasEntry1_bptt_and_loss (z : EuclideanSpace ℝ (Fin 2))
    (hx : ∀ t : ℕ, ((cePLRNNChaos.step 0)^[t] z) 0 ≠ 0) (T : ℕ) :
    let F_h2 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withBiasEntry 1 d).step 0 w
    let dθ_h2 : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let Dz : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ fderiv ℝ (cePLRNNChaos.step 0) ((cePLRNNChaos.step 0)^[t] z)
    deriv (fun d ↦ paramOrbit F_h2 z d T) (cePLRNNChaos.bias 1) = bpttVecTangent dθ_h2 Dz T ∧
    ‖deriv (fun d ↦ paramOrbit F_h2 z d T) (cePLRNNChaos.bias 1)‖ < 2 ∧
    |deriv (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (paramOrbit F_h2 z d T))
        (cePLRNNChaos.bias 1)| ≤ 4 * (1 / 2 : ℝ) ^ T * |z 1| := by
  intro F_h2 dθ_h2 Dz
  let cT : ℝ := ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k
  have hcT_nn : 0 ≤ cT := Finset.sum_nonneg fun k _ ↦ pow_nonneg (by norm_num) k
  have hcT_lt : cT < 2 := sum_half_pow_lt_two T
  have haff : (fun d ↦ paramOrbit F_h2 z d T) = fun d ↦
      (cePLRNNChaos.step 0)^[T] z + (d * cT) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun d ↦ cePLRNNChaos_withBiasEntry1_paramOrbit z d T
  have hderiv : HasDerivAt (fun d ↦ paramOrbit F_h2 z d T)
      (cT • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (cePLRNNChaos.bias 1) := by
    rw [haff]
    have hsm : HasDerivAt (fun d ↦ (d * cT) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (cT • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (cePLRNNChaos.bias 1) := by
      simpa using ((hasDerivAt_id (cePLRNNChaos.bias 1)).mul_const cT).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    exact hsm.const_add _
  have hbptt : bpttVecTangent dθ_h2 Dz T =
      cT • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    change bpttVecTangent dθ_h2 Dz T =
      (∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    clear haff hderiv hcT_nn hcT_lt cT
    induction T with
    | zero => simp [bpttVecTangent_zero]
    | succ m ih =>
      rw [bpttVecTangent_succ, ih]
      have hDz_m : Dz m (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
          (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        dsimp only [Dz]
        rw [(cePLRNNChaos_hasFDerivAt_of_ne_zero (hx m)).fderiv,
          cePLRNNChaos_regionMatrix_eq _, toEuclideanCLM_eq_symm_mulVec]
        refine PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [EuclideanSpace.single],
          by simp [EuclideanSpace.single]⟩)
      rw [map_smul, hDz_m, smul_smul, show dθ_h2 m = (1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
        from (one_smul ℝ _).symm, ← add_smul]
      congr 1
      have hsum : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k =
          1 + (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
        rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      linarith
  have hnorm_deriv : ‖deriv (fun d ↦ paramOrbit F_h2 z d T) (cePLRNNChaos.bias 1)‖ < 2 := by
    rw [hderiv.deriv, norm_smul, Real.norm_of_nonneg hcT_nn,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 1, mul_one]
    exact hcT_lt
  have horb0 : paramOrbit F_h2 z (cePLRNNChaos.bias 1) T = (cePLRNNChaos.step 0)^[T] z := by
    have hb1 : cePLRNNChaos.bias 1 = 0 := rfl
    have hparam := cePLRNNChaos_withBiasEntry1_paramOrbit z (cePLRNNChaos.bias 1) T
    dsimp only at hparam
    rw [hparam, hb1, zero_mul, zero_smul, add_zero]
  have hL := (hasFDerivAt_mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
    (paramOrbit F_h2 z (cePLRNNChaos.bias 1) T)).comp_hasDerivAt (cePLRNNChaos.bias 1) hderiv
  have hm1 : ∀ v : EuclideanSpace ℝ (Fin 2), matrixRectCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v :=
    fun v ↦ PiLp.ext fun i ↦ by simp [matrixRectCLM_apply]
  have hL_deriv : deriv (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (paramOrbit F_h2 z d T)) (cePLRNNChaos.bias 1) =
      2 * cT * ((1 / 2 : ℝ) ^ T * z 1) := by
    have heq : (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (paramOrbit F_h2 z d T)) =
        mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∘ fun d ↦ paramOrbit F_h2 z d T := rfl
    rw [heq, hL.deriv, horb0]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply, nsmul_eq_mul,
      Nat.cast_ofNat, hm1, sub_zero]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hzT := (cePLRNNChaos_iterate_coords z T).2
    simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, hzT]
    simp
    ring
  refine ⟨hderiv.deriv.trans hbptt.symm, hnorm_deriv, ?_⟩
  rw [hL_deriv, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hcT_nn, abs_mul,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) T)]
  calc 2 * cT * ((1 / 2 : ℝ) ^ T * |z 1|)
      = (2 * cT) * ((1 / 2 : ℝ) ^ T * |z 1|) := by ring
    _ ≤ 4 * ((1 / 2 : ℝ) ^ T * |z 1|) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 4 * (1 / 2 : ℝ) ^ T * |z 1| := by ring

private lemma cePLRNNChaos_withConnWeight01_const_of_nonpos {z : EuclideanSpace ℝ (Fin 2)}
    (hy : z 1 ≤ 0) (δ : ℝ) (T : ℕ) :
    let F_w01 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withConnWeightEntry 0 1 d).step 0 w
    paramOrbit F_w01 z δ T = (cePLRNNChaos.step 0)^[T] z := by
  intro F_w01
  induction T with
  | zero => simp [F_w01]
  | succ m ih =>
    rw [paramOrbit_succ, Function.iterate_succ_apply', ih]
    dsimp only [F_w01]
    rw [cePLRNNChaos.step_withConnWeightEntry_eq 0 1 δ 0]
    have hm1 : ((cePLRNNChaos.step 0)^[m] z) 1 ≤ 0 := by
      rw [(cePLRNNChaos_iterate_coords z m).2]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num) m) hy
    have hrelu : NeuralNetwork.relu (((cePLRNNChaos.step 0)^[m] z) 1) = 0 := by
      rw [NeuralNetwork.relu_def, max_eq_right hm1]
    rw [hrelu, mul_zero, zero_smul, add_zero]

private lemma cePLRNNChaos_withBiasEntry0_second_const (z : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (T : ℕ) :
    let F_h0 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withBiasEntry 0 d).step 0 w
    (paramOrbit F_h0 z δ T) 1 = (1 / 2 : ℝ) ^ T * z 1 := by
  intro F_h0
  induction T with
  | zero => simp [F_h0]
  | succ m ih =>
    rw [paramOrbit_succ, pow_succ']
    dsimp only [F_h0]
    rw [cePLRNNChaos.step_withBiasEntry_eq 0 δ 0, PiLp.add_apply,
      (cePLRNNChaos_step_eq (paramOrbit F_h0 z δ m)).2, ih]
    simp [EuclideanSpace.single]
    ring

private lemma cePLRNNChaos_withBiasEntry0_loss_const (z : EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    let F_h0 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withBiasEntry 0 d).step 0 w
    let B_row : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    deriv (fun d ↦ mseStepLoss B_row 0 (paramOrbit F_h0 z d T)) (cePLRNNChaos.bias 0) = 0 := by
  intro F_h0 B_row
  have hconst : (fun d ↦ mseStepLoss B_row 0 (paramOrbit F_h0 z d T)) =
      fun _ ↦ ((1 / 2 : ℝ) ^ T * z 1) ^ 2 := by
    ext d
    rw [mseStepLoss_def, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    have h0 : (matrixRectCLM B_row (paramOrbit F_h0 z d T)) 0 = (1 / 2 : ℝ) ^ T * z 1 := by
      change (B_row.mulVec (paramOrbit F_h0 z d T).ofLp) 0 = _
      simp only [B_row, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
      have hs := cePLRNNChaos_withBiasEntry0_second_const z d T
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
      exact hs
    rw [h0, Real.norm_eq_abs, sq_abs]
  rw [hconst, deriv_const]

/-- Explicit irrational-seed counterexample on `cePLRNNChaos : PLRNN 1 2`: both
`z₁ = (√2 / 3, 1)` and `z₂ = (√2 / 3, -1)` lie in the open basin `(-2, 2) × ℝ` of the bounded
invariant chaotic set `cePLRNNChaosAttractor = [-1/2, 1] × {0}`, stay bounded and away from
switching hyperplanes (`z_t m ≠ 0`), are not asymptotically periodic, and have exact top Lyapunov
exponent `Real.log (3/2) > 0` with exploding Jacobians `(3/2)^T → ∞`. Nevertheless:
- At `z₁`: for `θ = h₂` (`bias 1`, where immediate derivative `e₂ ≠ 0`),
  `bpttVecTangent dθ_h2 Dz T = deriv (paramOrbit ... T) (bias 1)` has norm `< 2` uniformly, and
  full-rank MSE loss gradient `|∂L_T / ∂h₂| → 0`;
- At `z₁`: for `θ = h₁` (`bias 0`) and rank-deficient observation `B_row = Matrix.of ![![0, 1]]`,
  `∂L_T / ∂h₁ = 0` for all `T`;
- At `z₂`: for `θ = w₀₁` (`connWeight 0 1`), `∂z_T / ∂w₀₁ = 0` and `∂L_T / ∂w₀₁ = 0` for all `T`.
-/
theorem erratum2_plrnn_chaos_irrational :
    let z₁ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sqrt 2 / 3, 1]
    let z₂ : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.sqrt 2 / 3, -1]
    let F_h2 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withBiasEntry 1 d).step 0 w
    let F_h0 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withBiasEntry 0 d).step 0 w
    let F_w01 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withConnWeightEntry 0 1 d).step 0 w
    let dθ_h2 : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let B_row : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    cePLRNNChaosAttractor.Nonempty ∧
    Bornology.IsBounded cePLRNNChaosAttractor ∧
    (∀ w ∈ cePLRNNChaosAttractor, cePLRNNChaos.step 0 w ∈ cePLRNNChaosAttractor) ∧
    0 < Real.log (3 / 2 : ℝ) ∧
    (∀ t : ℕ, dθ_h2 t ≠ 0) ∧
    (∀ z ∈ ({z₁, z₂} : Set (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun t ↦ Metric.infDist ((cePLRNNChaos.step 0)^[t] z) cePLRNNChaosAttractor)
        atTop (𝓝 0) ∧
      (∃ R : ℝ, ∀ t : ℕ, ‖(cePLRNNChaos.step 0)^[t] z‖ ≤ R) ∧
      (∀ t : ℕ, ∀ m : Fin 2, ((cePLRNNChaos.step 0)^[t] z) m ≠ 0) ∧
      (¬ ∃ k ≥ 1,
        Tendsto (fun t ↦ ‖(cePLRNNChaos.step 0)^[t + k] z - (cePLRNNChaos.step 0)^[t] z‖)
          atTop (𝓝 0)) ∧
      HasTopLyapunovExp (fun t ↦ cePLRNNChaos.regionMatrix ((cePLRNNChaos.step 0)^[t] z))
        (Real.log (3 / 2 : ℝ)) ∧
      HasTopLyapunovExpCLM
        (fun t ↦ fderiv ℝ (cePLRNNChaos.step 0) ((cePLRNNChaos.step 0)^[t] z))
        (Real.log (3 / 2 : ℝ)) ∧
      Tendsto (fun T ↦ ‖fderiv ℝ ((cePLRNNChaos.step 0)^[T]) z‖) atTop atTop) ∧
    (∀ T : ℕ,
      deriv (fun d ↦ paramOrbit F_h2 z₁ d T) (cePLRNNChaos.bias 1) =
        bpttVecTangent dθ_h2
          (fun t ↦ fderiv ℝ (cePLRNNChaos.step 0) ((cePLRNNChaos.step 0)^[t] z₁)) T ∧
      ‖deriv (fun d ↦ paramOrbit F_h2 z₁ d T) (cePLRNNChaos.bias 1)‖ < 2) ∧
    Tendsto (fun T ↦ |deriv (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (paramOrbit F_h2 z₁ d T)) (cePLRNNChaos.bias 1)|) atTop (𝓝 0) ∧
    (∀ T : ℕ,
      deriv (fun d ↦ mseStepLoss B_row 0 (paramOrbit F_h0 z₁ d T)) (cePLRNNChaos.bias 0) = 0) ∧
    (∀ T : ℕ, deriv (fun d ↦ paramOrbit F_w01 z₂ d T) (cePLRNNChaos.connWeight 0 1) = 0) ∧
    (∀ T : ℕ, deriv (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (paramOrbit F_w01 z₂ d T)) (cePLRNNChaos.connWeight 0 1) = 0) := by
  intro z₁ z₂ F_h2 F_h0 F_w01 dθ_h2 B_row
  obtain ⟨hne, hbd_attr, hinv_attr⟩ := cePLRNNChaos_attractor_invariant_and_bounded
  have hirr_x : Irrational (Real.sqrt 2 / 3) := by
    have hq : (1 / 3 : ℚ) ≠ 0 := by norm_num
    simpa [div_eq_mul_inv, mul_comm] using irrational_sqrt_two.ratCast_mul hq
  have hx_Ioo : Real.sqrt 2 / 3 ∈ Set.Ioo (-2 : ℝ) 2 := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hlt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' zero_lt_two]; norm_num
    exact ⟨by linarith, by linarith⟩
  have hlog_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hdθ_ne : ∀ t : ℕ, dθ_h2 t ≠ 0 := fun _ h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [dθ_h2, EuclideanSpace.single] at h1
  have hx_z1 : ∀ t : ℕ, ((cePLRNNChaos.step 0)^[t] z₁) 0 ≠ 0 := fun t ↦ by
    rw [(cePLRNNChaos_iterate_coords z₁ t).1]
    exact tentThreeHalves_irrational_ne_zero hirr_x t
  refine ⟨hne, hbd_attr, hinv_attr, hlog_pos, hdθ_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz0_eq : z 0 = Real.sqrt 2 / 3 := by
      rcases hz with rfl | rfl <;> rfl
    have hz1_ne : z 1 ≠ 0 := by
      rcases hz with rfl | rfl <;> norm_num [z₁, z₂]
    have hirr : Irrational (z 0) := hz0_eq ▸ hirr_x
    have hz0 : z 0 ∈ Set.Ioo (-2 : ℝ) 2 := hz0_eq ▸ hx_Ioo
    have hx_ne : ∀ t : ℕ, ((cePLRNNChaos.step 0)^[t] z) 0 ≠ 0 := fun t ↦ by
      rw [(cePLRNNChaos_iterate_coords z t).1]
      exact tentThreeHalves_irrational_ne_zero hirr t
    have hne_all : ∀ t : ℕ, ∀ m : Fin 2, ((cePLRNNChaos.step 0)^[t] z) m ≠ 0 := fun t ↦
      Fin.forall_fin_two.mpr ⟨hx_ne t, by
        rw [(cePLRNNChaos_iterate_coords z t).2]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hz1_ne⟩
    obtain ⟨hbasin, hbd⟩ := cePLRNNChaos_basin_tendsto_and_bounded z hz0
    obtain ⟨hlyap, hclm, hiter⟩ := cePLRNNChaos_lyap_of_ne_zero z hx_ne
    have hdiv : Tendsto (fun T ↦ ‖fderiv ℝ ((cePLRNNChaos.step 0)^[T]) z‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).congr fun T ↦ (hiter T).symm
    exact ⟨hbasin, ⟨2 + |z 1|, hbd⟩, hne_all, cePLRNNChaos_not_asymptotically_periodic z hirr,
      hlyap, hclm, hdiv⟩
  · intro T
    have h := cePLRNNChaos_withBiasEntry1_bptt_and_loss z₁ hx_z1 T
    exact ⟨h.1, h.2.1⟩
  · have hlim : Tendsto (fun T : ℕ ↦ 4 * (1 / 2 : ℝ) ^ T * |z₁ 1|) atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 4 |>.mul_const |z₁ 1|
      simpa using hpow
    exact squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun T ↦ (cePLRNNChaos_withBiasEntry1_bptt_and_loss z₁ hx_z1 T).2.2) hlim
  · exact fun T ↦ cePLRNNChaos_withBiasEntry0_loss_const z₁ T
  · intro T
    have hc : (fun d ↦ paramOrbit F_w01 z₂ d T) = fun _ ↦ (cePLRNNChaos.step 0)^[T] z₂ :=
      funext fun d ↦ cePLRNNChaos_withConnWeight01_const_of_nonpos (by norm_num [z₂]) d T
    rw [hc, deriv_const]
  · intro T
    have hc : (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (paramOrbit F_w01 z₂ d T)) =
        fun _ ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ((cePLRNNChaos.step 0)^[T] z₂) :=
      funext fun d ↦ congrArg _
        (cePLRNNChaos_withConnWeight01_const_of_nonpos (by norm_num [z₂]) d T)
    rw [hc, deriv_const]

/-- Two-dimensional Lebesgue-almost-everywhere counterexample on `cePLRNNChaos : PLRNN 1 2`: on
`Set.Ioo (-2 : ℝ) 2 ×ˢ Set.univ`, which has positive `volume.prod volume` measure, almost every
initial state `z = (p.1, p.2)` converges to `cePLRNNChaosAttractor`, stays bounded, never hits
switching hyperplanes, is not asymptotically periodic, and has top Lyapunov exponent
`Real.log (3/2) > 0` with exploding Jacobians `(3/2)^T → ∞`. Yet uniformly a.e.:
- `‖∂z_T / ∂h₂‖ < 2` and full-rank `|∂L_T / ∂h₂| → 0` (even though `∂^+ z_t / ∂h₂ = e₂ ≠ 0`);
- For `B_row = Matrix.of ![![0, 1]]`, `∂L_T / ∂h₁ = 0` for all `T`;
- On the positive-measure open sub-basin `Set.Ioo (-2) 2 ×ˢ Set.Iio 0`, `∂z_T / ∂w₀₁ = 0` and
  `∂L_T / ∂w₀₁ = 0` for all `T`. -/
theorem erratum2_plrnn_chaos_ae :
    let Ω : Set (ℝ × ℝ) := Set.Ioo (-2 : ℝ) 2 ×ˢ Set.univ
    let Ωneg : Set (ℝ × ℝ) := Set.Ioo (-2 : ℝ) 2 ×ˢ Set.Iio (0 : ℝ)
    let F_h2 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withBiasEntry 1 d).step 0 w
    let F_h0 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withBiasEntry 0 d).step 0 w
    let F_w01 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ d w ↦ (cePLRNNChaos.withConnWeightEntry 0 1 d).step 0 w
    let dθ_h2 : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let B_row : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    0 < (volume.prod volume) Ω ∧
    0 < (volume.prod volume) Ωneg ∧
    ∀ᵐ p ∂((volume.prod volume).restrict Ω),
      let z : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]
      Tendsto (fun t ↦ Metric.infDist ((cePLRNNChaos.step 0)^[t] z) cePLRNNChaosAttractor)
        atTop (𝓝 0) ∧
      (∃ R : ℝ, ∀ t : ℕ, ‖(cePLRNNChaos.step 0)^[t] z‖ ≤ R) ∧
      (∀ t : ℕ, ∀ m : Fin 2, ((cePLRNNChaos.step 0)^[t] z) m ≠ 0) ∧
      (¬ ∃ k ≥ 1,
        Tendsto (fun t ↦ ‖(cePLRNNChaos.step 0)^[t + k] z - (cePLRNNChaos.step 0)^[t] z‖)
          atTop (𝓝 0)) ∧
      HasTopLyapunovExp (fun t ↦ cePLRNNChaos.regionMatrix ((cePLRNNChaos.step 0)^[t] z))
        (Real.log (3 / 2 : ℝ)) ∧
      HasTopLyapunovExpCLM
        (fun t ↦ fderiv ℝ (cePLRNNChaos.step 0) ((cePLRNNChaos.step 0)^[t] z))
        (Real.log (3 / 2 : ℝ)) ∧
      Tendsto (fun T ↦ ‖fderiv ℝ ((cePLRNNChaos.step 0)^[T]) z‖) atTop atTop ∧
      (∀ T : ℕ,
        deriv (fun d ↦ paramOrbit F_h2 z d T) (cePLRNNChaos.bias 1) =
          bpttVecTangent dθ_h2
            (fun t ↦ fderiv ℝ (cePLRNNChaos.step 0) ((cePLRNNChaos.step 0)^[t] z)) T ∧
        ‖deriv (fun d ↦ paramOrbit F_h2 z d T) (cePLRNNChaos.bias 1)‖ < 2) ∧
      Tendsto (fun T ↦ |deriv (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (paramOrbit F_h2 z d T)) (cePLRNNChaos.bias 1)|) atTop (𝓝 0) ∧
      (∀ T : ℕ,
        deriv (fun d ↦ mseStepLoss B_row 0 (paramOrbit F_h0 z d T)) (cePLRNNChaos.bias 0) = 0) ∧
      (p.2 < 0 →
        (∀ T : ℕ, deriv (fun d ↦ paramOrbit F_w01 z d T) (cePLRNNChaos.connWeight 0 1) = 0) ∧
        (∀ T : ℕ, deriv (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
          (paramOrbit F_w01 z d T)) (cePLRNNChaos.connWeight 0 1) = 0)) := by
  intro Ω Ωneg F_h2 F_h0 F_w01 dθ_h2 B_row
  have hΩ_pos : 0 < (volume.prod volume) Ω := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (by simp) (by simp)
  have hΩneg_pos : 0 < (volume.prod volume) Ωneg := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (by simp) (by simp)
  have hae_bad : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), Irrational p.1 ∧ p.2 ≠ 0 := by
    rw [ae_iff]
    let S₁ : Set (ℝ × ℝ) := Set.range ((↑) : ℚ → ℝ) ×ˢ Set.univ
    let S₂ : Set (ℝ × ℝ) := Set.univ ×ˢ {(0 : ℝ)}
    have hsub : {p : ℝ × ℝ | ¬ (Irrational p.1 ∧ p.2 ≠ 0)} ⊆ S₁ ∪ S₂ := by
      intro p hp
      simp only [Set.mem_ofPred_eq, not_and, not_not, Irrational] at hp
      by_cases hirr : p.1 ∈ Set.range ((↑) : ℚ → ℝ)
      · exact Or.inl ⟨hirr, trivial⟩
      · exact Or.inr ⟨trivial, Set.mem_singleton_iff.mpr (hp hirr)⟩
    have hS₁ : (volume.prod volume) S₁ = 0 := by
      rw [Measure.prod_prod, (Set.countable_range _).measure_zero volume, zero_mul]
    have hS₂ : (volume.prod volume) S₂ = 0 := by
      rw [Measure.prod_prod, measure_singleton (0 : ℝ), mul_zero]
    exact measure_mono_null hsub (measure_union_null hS₁ hS₂)
  have hae_Ω : ∀ᵐ p ∂((volume.prod volume).restrict Ω),
      p ∈ Ω ∧ Irrational p.1 ∧ p.2 ≠ 0 :=
    (ae_restrict_mem (MeasurableSet.prod measurableSet_Ioo MeasurableSet.univ)).and
      (ae_restrict_of_ae hae_bad)
  refine ⟨hΩ_pos, hΩneg_pos, hae_Ω.mono fun p ⟨hpΩ, hirr1, hp2⟩ ↦ ?_⟩
  intro z
  have hz0 : z 0 ∈ Set.Ioo (-2 : ℝ) 2 := hpΩ.1
  have hirr : Irrational (z 0) := hirr1
  have hx_ne : ∀ t : ℕ, ((cePLRNNChaos.step 0)^[t] z) 0 ≠ 0 := fun t ↦ by
    rw [(cePLRNNChaos_iterate_coords z t).1]
    exact tentThreeHalves_irrational_ne_zero hirr t
  have hz1_ne : z 1 ≠ 0 := hp2
  have hne_all : ∀ t : ℕ, ∀ m : Fin 2, ((cePLRNNChaos.step 0)^[t] z) m ≠ 0 := fun t ↦
    Fin.forall_fin_two.mpr ⟨hx_ne t, by
      rw [(cePLRNNChaos_iterate_coords z t).2]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hz1_ne⟩
  obtain ⟨hbasin, hbd⟩ := cePLRNNChaos_basin_tendsto_and_bounded z hz0
  obtain ⟨hlyap, hclm, hiter⟩ := cePLRNNChaos_lyap_of_ne_zero z hx_ne
  have hdiv : Tendsto (fun T ↦ ‖fderiv ℝ ((cePLRNNChaos.step 0)^[T]) z‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).congr fun T ↦ (hiter T).symm
  have hlim_h2 : Tendsto (fun T ↦ |deriv (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (paramOrbit F_h2 z d T)) (cePLRNNChaos.bias 1)|) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℕ ↦ 4 * (1 / 2 : ℝ) ^ T * |z 1|) atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 4 |>.mul_const |z 1|
      simpa using hpow
    exact squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun T ↦ (cePLRNNChaos_withBiasEntry1_bptt_and_loss z hx_ne T).2.2) hlim
  refine ⟨hbasin, ⟨2 + |z 1|, hbd⟩, hne_all, cePLRNNChaos_not_asymptotically_periodic z hirr,
    hlyap, hclm, hdiv, fun T ↦ ?_, hlim_h2,
    fun T ↦ cePLRNNChaos_withBiasEntry0_loss_const z T, fun hp2_neg ↦ ⟨?_, ?_⟩⟩
  · have h := cePLRNNChaos_withBiasEntry1_bptt_and_loss z hx_ne T
    exact ⟨h.1, h.2.1⟩
  · intro T
    have hc : (fun d ↦ paramOrbit F_w01 z d T) = fun _ ↦ (cePLRNNChaos.step 0)^[T] z :=
      funext fun d ↦ cePLRNNChaos_withConnWeight01_const_of_nonpos hp2_neg.le d T
    rw [hc, deriv_const]
  · intro T
    have hc : (fun d ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (paramOrbit F_w01 z d T)) =
        fun _ ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ((cePLRNNChaos.step 0)^[T] z) :=
      funext fun d ↦ congrArg _ (cePLRNNChaos_withConnWeight01_const_of_nonpos hp2_neg.le d T)
    rw [hc, deriv_const]

end Erratum2ChaoticPLRNN

end Papers.arxiv_2110_07238
