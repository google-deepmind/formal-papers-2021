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

public import Papers.arxiv_2110_07238.CyclesAndQuasiPeriodicity
public import Papers.arxiv_2110_07238.SparseForcing

import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexample for Discrepancy #1: Attracting PLRNN Fixed Point on a Switching Hyperplane

This module commits a compiling Lean 4 counterexample on genuine `PLRNN` and MSE-loss carriers
for the first source discrepancy documented in `README.md` for
`arXiv:2110.07238v3`:

- **Discrepancy #1 — Theorem 1(i) & (iii) (lines 379--387, 1754--1755)**:
  On `cePLRNNCycle : PLRNN 1 2` (`A = 0`, `W = Matrix.of ![![7/8, -3/8], ![-3/8, 7/8]]`, `C = 0`,
  `h = 0`), the origin `0` is a globally attracting fixed point (`∀ z, Tendsto (fun t ↦
  Metric.infDist ((cePLRNNCycle.step 0)^[t] z) {0}) atTop (𝓝 0)`) whose cycle Jacobian
  `regionMatrix 0 = 0` has spectral radius `0 < 1`. Yet `0` lies on both switching hyperplanes
  `{z_m = 0}`, and at `z₁ = (1, 1)` the entire trajectory stays in the strictly positive orthant
  (`(1/2)^t • (1, 1)`), with `‖fderiv ℝ ((cePLRNNCycle.step 0)^[T]) z₁‖ ≥ (5/4)^T → ∞`,
  exploding BPTT parameter tangents `bpttVecTangent`, and exploding full-rank MSE loss gradient
  `|∂L_T / ∂w_{00}| → ∞`.

## Main declarations

- `Papers.arxiv_2110_07238.cePLRNNCycle`: concrete 2-unit `PLRNN 1 2` with globally attracting
  origin on switching hyperplanes.
- `Papers.arxiv_2110_07238.erratum1_plrnn_cycle_on_hyperplane`: joint verification of global
  convergence to `{0}`, cycle spectral radius `< 1`, and exponential explosion of state Jacobians,
  BPTT parameter tangents, and full-rank MSE loss gradients from `z₁ = (1, 1)`.

## Source correspondence

- `neurips_2022.tex` Section 3.1.2 Theorem 1 (lines 379--387) and Appendix A.2
  (lines 1753--1767).

## Formalization notes

Documents that Theorem 1(i) & (iii) for PLRNNs require the attracting `k`-cycle to avoid the ReLU
switching hyperplanes `{z_m = 0}`; see `README.md`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix Metric Topology
open scoped Matrix.Norms.L2Operator

/-! ### Discrepancy #1: Fixed Point on a Switching Hyperplane (Theorem 1(i) & (iii)) -/

section Erratum1CycleHyperplane

/-- Concrete 2D `PLRNN` (`A = 0`, `W = Matrix.of ![![7/8, -3/8], ![-3/8, 7/8]]`, `C = 0`, `h = 0`)
whose origin `0` is a globally attracting fixed point with `regionMatrix 0 = 0`, yet `z₁ = (1, 1)`
has exploding Jacobians `(5/4)^T → ∞` and exploding BPTT/MSE loss gradients. -/
noncomputable def cePLRNNCycle : PLRNN 1 2 where
  autoDiag := fun _ ↦ 0
  connWeight := Matrix.of ![![(7 / 8 : ℝ), -(3 / 8 : ℝ)], ![-(3 / 8 : ℝ), (7 / 8 : ℝ)]]
  inputWeight := 0
  bias := fun _ ↦ 0

private lemma tendsto_euclidean_two_zero {f : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hcoord : ∀ i : Fin 2, Tendsto (fun t ↦ f t i) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t ↦ ‖f t 0‖ ^ 2 + ‖f t 1‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hcoord 0).norm.pow 2).add ((hcoord 1).norm.pow 2)
  have heq : (fun t ↦ ‖f t - 0‖) = fun t ↦ √(‖f t 0‖ ^ 2 + ‖f t 1‖ ^ 2) :=
    funext fun t ↦ by rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [heq]
  simpa using hlim.sqrt

private lemma cePLRNNCycle_step_coords (x y : ℝ) :
    let z : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
    (cePLRNNCycle.step 0 z) 0 = (7 / 8 : ℝ) * max x 0 - (3 / 8 : ℝ) * max y 0 ∧
    (cePLRNNCycle.step 0 z) 1 = -(3 / 8 : ℝ) * max x 0 + (7 / 8 : ℝ) * max y 0 := by
  intro z
  have hsymm : ∀ (v : Fin 2 → ℝ) (i : Fin 2),
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm v) i = v i := fun _ _ ↦ rfl
  have hz0 : z.ofLp 0 = x := rfl
  have hz1 : z.ofLp 1 = y := rfl
  rw [PLRNN.step_def, PLRNN.autoMatrix_def]
  simp only [PiLp.add_apply, toEuclideanCLM_eq_symm_mulVec, hsymm, vecAct_def,
    NeuralNetwork.multidimAct_def]
  constructor
  · simp [cePLRNNCycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two, NeuralNetwork.relu_def,
      hz0, hz1]
    ring
  · simp [cePLRNNCycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two, NeuralNetwork.relu_def,
      hz0, hz1]

private lemma cePLRNNCycle_step_zero : cePLRNNCycle.step 0 0 = 0 := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ?_)
  have h := cePLRNNCycle_step_coords 0 0
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0] :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  dsimp only at h
  rw [← h0] at h
  exact ⟨by simpa using h.1, by simpa using h.2⟩

private lemma cePLRNNCycle_regionMatrix_zero :
    cePLRNNCycle.regionMatrix (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have hact : PLRNN.activeDiag (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [PLRNN.activeDiag_def]
    ext i j
    simp [Matrix.diagonal]
  rw [PLRNN.regionMatrix_def, PLRNN.autoMatrix_def, hact, mul_zero, add_zero]
  ext i j
  simp [cePLRNNCycle, Matrix.diagonal]

private lemma cePLRNNCycle_step_pos_quadrant (z : EuclideanSpace ℝ (Fin 2))
    (hx : 0 ≤ z 0) (hy : 0 ≤ z 1) :
    (cePLRNNCycle.step 0 z) 0 = (7 / 8 : ℝ) * z 0 - (3 / 8 : ℝ) * z 1 ∧
    (cePLRNNCycle.step 0 z) 1 = -(3 / 8 : ℝ) * z 0 + (7 / 8 : ℝ) * z 1 := by
  have hz : z = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z 0, z 1] :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have h := cePLRNNCycle_step_coords (z 0) (z 1)
  dsimp only at h
  rw [← hz, max_eq_left hx, max_eq_left hy] at h
  exact h

private lemma cePLRNNCycle_step_nonpos_first (z : EuclideanSpace ℝ (Fin 2))
    (hx : z 0 ≤ 0) (hy : 0 ≤ z 1) :
    (cePLRNNCycle.step 0 z) 0 = -(3 / 8 : ℝ) * z 1 ∧
    (cePLRNNCycle.step 0 z) 1 = (7 / 8 : ℝ) * z 1 := by
  have hz : z = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z 0, z 1] :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have h := cePLRNNCycle_step_coords (z 0) (z 1)
  dsimp only at h
  rw [← hz, max_eq_right hx, max_eq_left hy] at h
  simpa using h

private lemma cePLRNNCycle_step_nonpos_second (z : EuclideanSpace ℝ (Fin 2))
    (hx : 0 ≤ z 0) (hy : z 1 ≤ 0) :
    (cePLRNNCycle.step 0 z) 0 = (7 / 8 : ℝ) * z 0 ∧
    (cePLRNNCycle.step 0 z) 1 = -(3 / 8 : ℝ) * z 0 := by
  have hz : z = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z 0, z 1] :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have h := cePLRNNCycle_step_coords (z 0) (z 1)
  dsimp only at h
  rw [← hz, max_eq_left hx, max_eq_right hy] at h
  simpa using h

private lemma cePLRNNCycle_step_nonpos_both (z : EuclideanSpace ℝ (Fin 2))
    (hx : z 0 ≤ 0) (hy : z 1 ≤ 0) : cePLRNNCycle.step 0 z = 0 := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ?_)
  have hz : z = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z 0, z 1] :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have h := cePLRNNCycle_step_coords (z 0) (z 1)
  dsimp only at h
  rw [← hz, max_eq_right hx, max_eq_right hy] at h
  exact ⟨by simpa using h.1, by simpa using h.2⟩

private lemma cePLRNNCycle_tendsto_of_nonpos_second (z : EuclideanSpace ℝ (Fin 2))
    (hx : 0 ≤ z 0) (hy : z 1 ≤ 0) :
    Tendsto (fun t ↦ (cePLRNNCycle.step 0)^[t] z) atTop (𝓝 0) := by
  have hpow : ∀ n : ℕ,
      ((cePLRNNCycle.step 0)^[n + 1] z) 0 = (7 / 8 : ℝ) ^ n * ((7 / 8 : ℝ) * z 0) ∧
      ((cePLRNNCycle.step 0)^[n + 1] z) 1 = (7 / 8 : ℝ) ^ n * (-(3 / 8 : ℝ) * z 0) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact cePLRNNCycle_step_nonpos_second z hx hy
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk0 : 0 ≤ ((cePLRNNCycle.step 0)^[k + 1] z) 0 := by
        rw [ih.1]; exact mul_nonneg (pow_nonneg (by norm_num) k) (mul_nonneg (by norm_num) hx)
      have hk1 : ((cePLRNNCycle.step 0)^[k + 1] z) 1 ≤ 0 := by
        rw [ih.2]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) k]
      have hst := cePLRNNCycle_step_nonpos_second ((cePLRNNCycle.step 0)^[k + 1] z) hk0 hk1
      rw [hst.1, hst.2, ih.1, pow_succ]
      constructor <;> ring
  have h78 : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_euclidean_two_zero (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hlim : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n * ((7 / 8 : ℝ) * z 0)) atTop (𝓝 0) := by
      simpa using h78.mul_const ((7 / 8 : ℝ) * z 0)
    exact hlim.congr fun n ↦ (hpow n).1.symm
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hlim : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n * (-(3 / 8 : ℝ) * z 0)) atTop (𝓝 0) := by
      simpa using h78.mul_const (-(3 / 8 : ℝ) * z 0)
    exact hlim.congr fun n ↦ (hpow n).2.symm

private lemma cePLRNNCycle_tendsto_of_nonpos_first (z : EuclideanSpace ℝ (Fin 2))
    (hx : z 0 ≤ 0) (hy : 0 ≤ z 1) :
    Tendsto (fun t ↦ (cePLRNNCycle.step 0)^[t] z) atTop (𝓝 0) := by
  have hpow : ∀ n : ℕ,
      ((cePLRNNCycle.step 0)^[n + 1] z) 0 = (7 / 8 : ℝ) ^ n * (-(3 / 8 : ℝ) * z 1) ∧
      ((cePLRNNCycle.step 0)^[n + 1] z) 1 = (7 / 8 : ℝ) ^ n * ((7 / 8 : ℝ) * z 1) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact cePLRNNCycle_step_nonpos_first z hx hy
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk0 : ((cePLRNNCycle.step 0)^[k + 1] z) 0 ≤ 0 := by
        rw [ih.1]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) k]
      have hk1 : 0 ≤ ((cePLRNNCycle.step 0)^[k + 1] z) 1 := by
        rw [ih.2]; exact mul_nonneg (pow_nonneg (by norm_num) k) (mul_nonneg (by norm_num) hy)
      have hst := cePLRNNCycle_step_nonpos_first ((cePLRNNCycle.step 0)^[k + 1] z) hk0 hk1
      rw [hst.1, hst.2, ih.2, pow_succ]
      constructor <;> ring
  have h78 : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_euclidean_two_zero (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hlim : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n * (-(3 / 8 : ℝ) * z 1)) atTop (𝓝 0) := by
      simpa using h78.mul_const (-(3 / 8 : ℝ) * z 1)
    exact hlim.congr fun n ↦ (hpow n).1.symm
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hlim : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n * ((7 / 8 : ℝ) * z 1)) atTop (𝓝 0) := by
      simpa using h78.mul_const ((7 / 8 : ℝ) * z 1)
    exact hlim.congr fun n ↦ (hpow n).2.symm

private lemma cePLRNNCycle_tendsto_from (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t ↦ (cePLRNNCycle.step 0)^[t] z) atTop (𝓝 0) := by
  by_cases hall : ∀ t : ℕ,
      0 ≤ ((cePLRNNCycle.step 0)^[t] z) 0 ∧ 0 ≤ ((cePLRNNCycle.step 0)^[t] z) 1
  · have heigen : ∀ t : ℕ,
        ((cePLRNNCycle.step 0)^[t] z) 0 + ((cePLRNNCycle.step 0)^[t] z) 1 =
          (1 / 2 : ℝ) ^ t * (z 0 + z 1) ∧
        ((cePLRNNCycle.step 0)^[t] z) 0 - ((cePLRNNCycle.step 0)^[t] z) 1 =
          (5 / 4 : ℝ) ^ t * (z 0 - z 1) := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hst := cePLRNNCycle_step_pos_quadrant _ (hall k).1 (hall k).2
        rw [hst.1, hst.2, pow_succ', pow_succ']
        constructor <;> linarith [ih.1, ih.2]
    have hzeq : z 0 = z 1 := by
      by_contra hne
      have hdiff_pos : 0 < |z 0 - z 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hpow54 : Tendsto (fun t : ℕ ↦ (5 / 4 : ℝ) ^ t * |z 0 - z 1|) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hdiff_pos
      have hpow12 : Tendsto (fun t ↦ (1 / 2 : ℝ) ^ t * (z 0 + z 1)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const (z 0 + z 1)
      obtain ⟨T₁, hT₁⟩ := (hpow54.eventually (eventually_gt_atTop 1)).exists_forall_of_atTop
      obtain ⟨T₂, hT₂⟩ := (hpow12.eventually (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
      let T := max T₁ T₂
      have h1 : 1 < |(5 / 4 : ℝ) ^ T * (z 0 - z 1)| := by
        rw [abs_mul, abs_of_pos (pow_pos (by norm_num) T)]
        exact hT₁ T (le_max_left _ _)
      have h2 : ((cePLRNNCycle.step 0)^[T] z) 0 + ((cePLRNNCycle.step 0)^[T] z) 1 < 1 := by
        rw [(heigen T).1]; exact hT₂ T (le_max_right _ _)
      have h3 : |((cePLRNNCycle.step 0)^[T] z) 0 - ((cePLRNNCycle.step 0)^[T] z) 1| ≤
          ((cePLRNNCycle.step 0)^[T] z) 0 + ((cePLRNNCycle.step 0)^[T] z) 1 := by
        rw [abs_le]; constructor <;> linarith [(hall T).1, (hall T).2]
      rw [(heigen T).2] at h3
      linarith
    have hlim0 : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * z 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const (z 0)
    refine tendsto_euclidean_two_zero (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · refine hlim0.congr fun t ↦ ?_
      have hsum := (heigen t).1
      have hdif := (heigen t).2
      have h2 : (1 / 2 : ℝ) ^ t * (z 0 + z 0) = 2 * ((1 / 2 : ℝ) ^ t * z 0) := by ring
      rw [← hzeq, sub_self, mul_zero] at hdif
      rw [← hzeq, h2] at hsum
      linarith
    · refine hlim0.congr fun t ↦ ?_
      have hsum := (heigen t).1
      have hdif := (heigen t).2
      have h2 : (1 / 2 : ℝ) ^ t * (z 0 + z 0) = 2 * ((1 / 2 : ℝ) ^ t * z 0) := by ring
      rw [← hzeq, sub_self, mul_zero] at hdif
      rw [← hzeq, h2] at hsum
      linarith
  · push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
    rw [← tendsto_add_atTop_iff_nat (f := fun t ↦ (cePLRNNCycle.step 0)^[t] z) t₀]
    have htail : (fun t ↦ (cePLRNNCycle.step 0)^[t + t₀] z) =
        fun t ↦ (cePLRNNCycle.step 0)^[t] ((cePLRNNCycle.step 0)^[t₀] z) :=
      funext fun t ↦ Function.iterate_add_apply (cePLRNNCycle.step 0) t t₀ z
    rw [htail]
    by_cases h0 : 0 ≤ ((cePLRNNCycle.step 0)^[t₀] z) 0
    · exact cePLRNNCycle_tendsto_of_nonpos_second _ h0 (ht₀ h0).le
    · have h0' : ((cePLRNNCycle.step 0)^[t₀] z) 0 ≤ 0 := (lt_of_not_ge h0).le
      by_cases h1 : 0 ≤ ((cePLRNNCycle.step 0)^[t₀] z) 1
      · exact cePLRNNCycle_tendsto_of_nonpos_first _ h0' h1
      · have heq : ∀ n ≥ 1, (cePLRNNCycle.step 0)^[n] ((cePLRNNCycle.step 0)^[t₀] z) = 0 := by
          intro n hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
          rw [add_comm 1 m, Function.iterate_add_apply, Function.iterate_one,
            cePLRNNCycle_step_nonpos_both _ h0' (lt_of_not_ge h1).le]
          clear hn
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, cePLRNNCycle_step_zero]
        exact tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ (heq n hn).symm)

private lemma cePLRNNCycle_orbit_ones (t : ℕ) :
    ((cePLRNNCycle.step 0)^[t] ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1])) 0 =
      (1 / 2 : ℝ) ^ t ∧
    ((cePLRNNCycle.step 0)^[t] ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1])) 1 =
      (1 / 2 : ℝ) ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hst := cePLRNNCycle_step_pos_quadrant _
      (by rw [ih.1]; positivity) (by rw [ih.2]; positivity)
    rw [hst.1, hst.2, ih.1, ih.2, pow_succ']
    constructor <;> ring

/-- On `cePLRNNCycle : PLRNN 1 2`, `{0}` is a globally attracting fixed point (`k = 1`,
`B_{{0}} = ℝ²`, and cycle Jacobian spectral radius `0 < 1`), yet at `z₁ = (1, 1)`:
- `‖fderiv ℝ ((cePLRNNCycle.step 0)^[T]) z₁‖ → ∞` (at least `(5/4)^T`);
- the BPTT tangent `deriv (paramOrbit F z₁ · T) (cePLRNNCycle.connWeight 0 0)` diverges `→ ∞`;
- the full-rank MSE step-loss gradient (`B = 1`, `x_target = (1, -1)`) diverges `→ ∞`. -/
theorem erratum1_plrnn_cycle_on_hyperplane :
    let z₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let x_target : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1]
    let F : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ w z ↦ (cePLRNNCycle.withConnWeightEntry 0 0 w).step 0 z
    Function.minimalPeriod (cePLRNNCycle.step 0) 0 = 1 ∧
    spectralRadius ℂ (matProd (fun i ↦
      cePLRNNCycle.regionMatrix ((cePLRNNCycle.step 0)^[i] 0)) 1).toComplex < 1 ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), Tendsto (fun t ↦ Metric.infDist ((cePLRNNCycle.step 0)^[t] z)
      (Set.range fun i : Fin 1 ↦ (cePLRNNCycle.step 0)^[i.1] 0)) atTop (𝓝 0)) ∧
    Tendsto (fun T ↦ ‖fderiv ℝ ((cePLRNNCycle.step 0)^[T]) z₁‖) atTop atTop ∧
    Tendsto (fun T ↦ ‖deriv (fun w ↦ paramOrbit F z₁ w T) (cePLRNNCycle.connWeight 0 0)‖)
      atTop atTop ∧
    Tendsto (fun T ↦ |deriv (fun w ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) x_target
      (paramOrbit F z₁ w T)) (cePLRNNCycle.connWeight 0 0)|) atTop atTop := by
  intro z₁ x_target F
  have hmin : Function.minimalPeriod (cePLRNNCycle.step 0) 0 = 1 :=
    minimalPeriod_eq_of_iterate_eq_of_injective _ one_pos cePLRNNCycle_step_zero
      (fun i j _ ↦ Subsingleton.elim i j)
  have hρ : spectralRadius ℂ (matProd (fun i ↦
      cePLRNNCycle.regionMatrix ((cePLRNNCycle.step 0)^[i] 0)) 1).toComplex < 1 := by
    rw [matProd_one, Function.iterate_zero, id_eq, cePLRNNCycle_regionMatrix_zero,
      Matrix.toComplex_zero]
    simp [spectralRadius]
  have hbasin : ∀ z : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun t ↦ Metric.infDist ((cePLRNNCycle.step 0)^[t] z)
        (Set.range fun i : Fin 1 ↦ (cePLRNNCycle.step 0)^[i.1] 0)) atTop (𝓝 0) := by
    intro z
    have hrange : (Set.range fun i : Fin 1 ↦ (cePLRNNCycle.step 0)^[i.1] 0) = {0} := by
      ext y; simp
    rw [hrange]
    refine (tendsto_iff_norm_sub_tendsto_zero.mp (cePLRNNCycle_tendsto_from z)).congr fun t ↦ ?_
    simp [Metric.infDist_singleton, dist_eq_norm]
  have hgt0 : ∀ t : ℕ, ∀ i : Fin 2, 0 < ((cePLRNNCycle.step 0)^[t] z₁) i := fun t ↦ by
    have ht := cePLRNNCycle_orbit_ones t
    exact Fin.forall_fin_two.mpr ⟨by dsimp only [z₁]; rw [ht.1]; positivity,
      by dsimp only [z₁]; rw [ht.2]; positivity⟩
  have hpos_z1 : ∀ t : ℕ, ∀ i : Fin 2, ((cePLRNNCycle.step 0)^[t] z₁) i ≠ 0 :=
    fun t i ↦ (hgt0 t i).ne'
  have hreg_z1 : ∀ t : ℕ, cePLRNNCycle.regionMatrix ((cePLRNNCycle.step 0)^[t] z₁) =
      cePLRNNCycle.connWeight := by
    intro t
    have hact : PLRNN.activeDiag ((cePLRNNCycle.step 0)^[t] z₁) = 1 := by
      rw [PLRNN.activeDiag_def]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [PLRNN.activeIndicator_apply, hgt0 t i]
      · simp [Matrix.diagonal, hij]
    have hauto : cePLRNNCycle.autoMatrix = 0 := by
      rw [PLRNN.autoMatrix_def]
      ext i j
      simp [cePLRNNCycle, Matrix.diagonal]
    rw [PLRNN.regionMatrix_def, hauto, hact, mul_one, zero_add]
  have hfd_norm : ∀ T : ℕ,
      (5 / 4 : ℝ) ^ T ≤ ‖fderiv ℝ ((cePLRNNCycle.step 0)^[T]) z₁‖ := by
    intro T
    have hdiff : ∀ t < T, HasFDerivAt (cePLRNNCycle.step 0)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) cePLRNNCycle.connWeight)
        ((cePLRNNCycle.step 0)^[t] z₁) := fun t _ ↦ by
      rw [← hreg_z1 t]
      exact cePLRNNCycle.hasFDerivAt_step_of_ne_zero 0 (hpos_z1 t)
    have hfd := hasFDerivAt_iterate (cePLRNNCycle.step 0)
      (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) cePLRNNCycle.connWeight) z₁ T hdiff
    rw [hfd.fderiv, ← toEuclideanCLM_matProd, matProd_const, Matrix.l2_opNorm_toEuclideanCLM]
    let u : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -1]
    have hu_pos : 0 < ‖u‖ := by
      have hne : u ≠ 0 := fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        norm_num [u] at this
      exact norm_pos_iff.mpr hne
    have hstep1 :
        Matrix.toEuclideanCLM (𝕜 := ℝ) cePLRNNCycle.connWeight u = (5 / 4 : ℝ) • u := by
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [toEuclideanCLM_eq_symm_mulVec, PiLp.smul_apply, smul_eq_mul]
        change (cePLRNNCycle.connWeight.mulVec u.ofLp) 0 = (5 / 4 : ℝ) * u 0
        have hu0 : u.ofLp 0 = 1 := rfl
        have hu1 : u.ofLp 1 = -1 := rfl
        simp [cePLRNNCycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0, hu1]; norm_num
      · simp only [toEuclideanCLM_eq_symm_mulVec, PiLp.smul_apply, smul_eq_mul]
        change (cePLRNNCycle.connWeight.mulVec u.ofLp) 1 = (5 / 4 : ℝ) * u 1
        have hu0 : u.ofLp 0 = 1 := rfl
        have hu1 : u.ofLp 1 = -1 := rfl
        simp [cePLRNNCycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0, hu1]; norm_num
    have hWu : ∀ n : ℕ,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (cePLRNNCycle.connWeight ^ n) u = (5 / 4 : ℝ) ^ n • u := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul, mul_apply_eq_comp, ih,
          map_smul, pow_succ', hstep1, smul_smul, mul_comm ((5 / 4 : ℝ) ^ k)]
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) (cePLRNNCycle.connWeight ^ T)).le_opNorm u
    rw [hWu T, norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) T)] at h1
    exact (mul_le_mul_iff_left₀ hu_pos).mp h1
  have hdiv_fd : Tendsto (fun T ↦ ‖fderiv ℝ ((cePLRNNCycle.step 0)^[T]) z₁‖) atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall hfd_norm)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  let Dz : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) cePLRNNCycle.connWeight
  let dθ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (1 / 2 : ℝ) ^ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have horb_eq : ∀ t, paramOrbit F z₁ (cePLRNNCycle.connWeight 0 0) t =
      (cePLRNNCycle.step 0)^[t] z₁ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ k ih =>
      simp only [paramOrbit_succ, F, PLRNN.withConnWeightEntry_self, ih,
        Function.iterate_succ_apply']
  have htan_deriv : ∀ T, HasDerivAt (fun w ↦ paramOrbit F z₁ w T)
      (bpttVecTangent dθ Dz T) (cePLRNNCycle.connWeight 0 0) := fun T ↦ by
    refine hasDerivAt_paramOrbit F z₁ (cePLRNNCycle.connWeight 0 0) dθ Dz T fun t _ ↦ ?_
    rw [horb_eq t]
    have hf := cePLRNNCycle.hasFDerivAt_withConnWeightEntry 0 0 0 (hpos_z1 t)
    have ht := cePLRNNCycle_orbit_ones t
    have hind : PLRNN.activeIndicator ((cePLRNNCycle.step 0)^[t] z₁) 0 = 1 := by
      simp [PLRNN.activeIndicator_apply, hgt0 t 0]
    have hdz_t : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (cePLRNNCycle.regionMatrix ((cePLRNNCycle.step 0)^[t] z₁)) = Dz t := by
      rw [hreg_z1 t]
    have hdθ_t : (PLRNN.activeIndicator ((cePLRNNCycle.step 0)^[t] z₁) 0 *
        ((cePLRNNCycle.step 0)^[t] z₁) 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = dθ t := by
      rw [hind, one_mul]
      dsimp only [z₁, dθ]
      rw [ht.1]
    rwa [hdθ_t, hdz_t] at hf
  have hphi_step : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)),
      (Dz k v) 0 - (Dz k v) 1 = (5 / 4 : ℝ) * (v 0 - v 1) := fun _ v ↦ by
    change (cePLRNNCycle.connWeight.mulVec v.ofLp) 0 -
        (cePLRNNCycle.connWeight.mulVec v.ofLp) 1 = (5 / 4 : ℝ) * (v 0 - v 1)
    simp [cePLRNNCycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hpsi_step : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 2)),
      (Dz k v) 0 + (Dz k v) 1 = (1 / 2 : ℝ) * (v 0 + v 1) := fun _ v ↦ by
    change (cePLRNNCycle.connWeight.mulVec v.ofLp) 0 +
        (cePLRNNCycle.connWeight.mulVec v.ofLp) 1 = (1 / 2 : ℝ) * (v 0 + v 1)
    simp [cePLRNNCycle, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hphi_tan : ∀ T ≥ 1,
      (5 / 4 : ℝ) ^ (T - 1) ≤ (bpttVecTangent dθ Dz T) 0 - (bpttVecTangent dθ Dz T) 1 := by
    intro T hT
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
    rw [Nat.add_sub_cancel_left]
    clear hT
    induction m with
    | zero =>
      simp [bpttVecTangent_succ, bpttVecTangent_zero, dθ, EuclideanSpace.single]
    | succ k ih =>
      rw [← add_assoc, bpttVecTangent_succ, PiLp.add_apply, PiLp.add_apply, pow_succ']
      have hstep_k := hphi_step (1 + k) (bpttVecTangent dθ Dz (1 + k))
      have hd_nn : 0 ≤ (dθ (1 + k)) 0 - (dθ (1 + k)) 1 := by
        simp [dθ, EuclideanSpace.single]
      linarith
  have hpsi_tan : ∀ T : ℕ,
      (bpttVecTangent dθ Dz T) 0 + (bpttVecTangent dθ Dz T) 1 =
        (T : ℝ) * (1 / 2 : ℝ) ^ (T - 1) := by
    intro T
    induction T with
    | zero => simp [bpttVecTangent_zero]
    | succ k ih =>
      rw [bpttVecTangent_succ, PiLp.add_apply, PiLp.add_apply]
      have hstep_k := hpsi_step k (bpttVecTangent dθ Dz k)
      have hd_sum : (dθ k) 0 + (dθ k) 1 = (1 / 2 : ℝ) ^ k := by
        simp [dθ, EuclideanSpace.single]
      have hcomb : (dθ k) 0 + (Dz k (bpttVecTangent dθ Dz k)) 0 +
          ((dθ k) 1 + (Dz k (bpttVecTangent dθ Dz k)) 1) =
          (1 / 2 : ℝ) ^ k +
            (1 / 2 : ℝ) * ((bpttVecTangent dθ Dz k) 0 + (bpttVecTangent dθ Dz k) 1) := by
        linarith
      rw [hcomb, ih]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ' (1 / 2 : ℝ) m]
        ring
  have htan_norm : ∀ T ≥ 1,
      (1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (T - 1) ≤ ‖bpttVecTangent dθ Dz T‖ := fun T hT ↦ by
    have hn0 : |(bpttVecTangent dθ Dz T) 0| ≤ ‖bpttVecTangent dθ Dz T‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (bpttVecTangent dθ Dz T) 0
    have hn1 : |(bpttVecTangent dθ Dz T) 1| ≤ ‖bpttVecTangent dθ Dz T‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (bpttVecTangent dθ Dz T) 1
    have htri : (bpttVecTangent dθ Dz T) 0 - (bpttVecTangent dθ Dz T) 1 ≤
        |(bpttVecTangent dθ Dz T) 0| + |(bpttVecTangent dθ Dz T) 1| := by
      linarith [le_abs_self (bpttVecTangent dθ Dz T 0), neg_le_abs (bpttVecTangent dθ Dz T 1)]
    linarith [hphi_tan T hT]
  have hdiv_tan : Tendsto (fun T ↦ ‖deriv (fun w ↦ paramOrbit F z₁ w T)
      (cePLRNNCycle.connWeight 0 0)‖) atTop atTop := by
    have hlow := (tendsto_pow_atTop_atTop_of_one_lt (r := (5 / 4 : ℝ)) (by norm_num)).comp
      (tendsto_sub_atTop_nat 1)
    have hlow' := hlow.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun T hT ↦ ?_) hlow'
    dsimp only [Function.comp_apply]
    rw [(htan_deriv T).deriv]
    exact htan_norm T hT
  have hloss_low : ∀ T ≥ 1,
      (5 / 4 : ℝ) ^ (T - 1) - 1 ≤
        |deriv (fun w ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) x_target
          (paramOrbit F z₁ w T)) (cePLRNNCycle.connWeight 0 0)| := by
    intro T hT
    have hL := (hasFDerivAt_mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) x_target
      (paramOrbit F z₁ (cePLRNNCycle.connWeight 0 0) T)).comp_hasDerivAt
      (cePLRNNCycle.connWeight 0 0) (htan_deriv T)
    have hm1 : ∀ v : EuclideanSpace ℝ (Fin 2),
        matrixRectCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v :=
      fun v ↦ PiLp.ext fun i ↦ by simp [matrixRectCLM_apply]
    have h1 : deriv (fun w ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) x_target
        (paramOrbit F z₁ w T)) (cePLRNNCycle.connWeight 0 0) =
        2 * inner ℝ (((cePLRNNCycle.step 0)^[T] z₁) - x_target) (bpttVecTangent dθ Dz T) := by
      have heq : (fun w ↦ mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) x_target
          (paramOrbit F z₁ w T)) =
          (mseStepLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) x_target) ∘
            fun w ↦ paramOrbit F z₁ w T := rfl
      rw [heq, hL.deriv, horb_eq T]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply, nsmul_eq_mul,
        Nat.cast_ofNat, hm1]
    have hinner :
        inner ℝ (((cePLRNNCycle.step 0)^[T] z₁) - x_target) (bpttVecTangent dθ Dz T) =
        ((1 / 2 : ℝ) ^ T * ((T : ℝ) * (1 / 2 : ℝ) ^ (T - 1))) -
          ((bpttVecTangent dθ Dz T) 0 - (bpttVecTangent dθ Dz T) 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hzT := cePLRNNCycle_orbit_ones T
      have hxt0 : x_target 0 = 1 := rfl
      have hxt1 : x_target 1 = -1 := rfl
      have hzT0 : ((cePLRNNCycle.step 0)^[T] z₁) 0 = (1 / 2 : ℝ) ^ T := hzT.1
      have hzT1 : ((cePLRNNCycle.step 0)^[T] z₁) 1 = (1 / 2 : ℝ) ^ T := hzT.2
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, hzT0, hzT1, hxt0, hxt1]
      calc (bpttVecTangent dθ Dz T) 0 * ((1 / 2 : ℝ) ^ T - 1) +
            (bpttVecTangent dθ Dz T) 1 * ((1 / 2 : ℝ) ^ T - -1)
          = (1 / 2 : ℝ) ^ T * ((bpttVecTangent dθ Dz T) 0 + (bpttVecTangent dθ Dz T) 1) -
              ((bpttVecTangent dθ Dz T) 0 - (bpttVecTangent dθ Dz T) 1) := by ring
        _ = (1 / 2 : ℝ) ^ T * ((T : ℝ) * (1 / 2 : ℝ) ^ (T - 1)) -
              ((bpttVecTangent dθ Dz T) 0 - (bpttVecTangent dθ Dz T) 1) := by
              rw [hpsi_tan T]
    have hT_pow : (T : ℝ) * (1 / 2 : ℝ) ^ (2 * T - 1) ≤ 1 := by
      have hle : (T : ℝ) ≤ (2 : ℝ) ^ (T - 1) := by
        have hlt : T - 1 < 2 ^ (T - 1) := Nat.lt_two_pow_self
        have hnat : T ≤ 2 ^ (T - 1) := by omega
        exact_mod_cast hnat
      have hsplit : (T : ℝ) * (1 / 2 : ℝ) ^ (2 * T - 1) ≤
          (2 : ℝ) ^ (T - 1) * (1 / 2 : ℝ) ^ (T - 1) * (1 / 2 : ℝ) ^ T := by
        calc (T : ℝ) * (1 / 2 : ℝ) ^ (2 * T - 1)
            = (T : ℝ) * ((1 / 2 : ℝ) ^ (T - 1) * (1 / 2 : ℝ) ^ T) := by
              rw [← pow_add, show T - 1 + T = 2 * T - 1 by omega]
          _ ≤ (2 : ℝ) ^ (T - 1) * ((1 / 2 : ℝ) ^ (T - 1) * (1 / 2 : ℝ) ^ T) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (2 : ℝ) ^ (T - 1) * (1 / 2 : ℝ) ^ (T - 1) * (1 / 2 : ℝ) ^ T := by ring
      have hinv : (2 : ℝ) ^ (T - 1) * (1 / 2 : ℝ) ^ (T - 1) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hinv, one_mul] at hsplit
      exact hsplit.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hprod_le : (1 / 2 : ℝ) ^ T * ((T : ℝ) * (1 / 2 : ℝ) ^ (T - 1)) ≤ 1 := by
      calc (1 / 2 : ℝ) ^ T * ((T : ℝ) * (1 / 2 : ℝ) ^ (T - 1))
          = (T : ℝ) * ((1 / 2 : ℝ) ^ T * (1 / 2 : ℝ) ^ (T - 1)) := by ring
        _ = (T : ℝ) * (1 / 2 : ℝ) ^ (2 * T - 1) := by
            rw [← pow_add, show T + (T - 1) = 2 * T - 1 by omega]
        _ ≤ 1 := hT_pow
    rw [h1, hinner]
    have hneg_ge : 2 * ((5 / 4 : ℝ) ^ (T - 1) - 1) ≤
        -(2 * ((1 / 2 : ℝ) ^ T * ((T : ℝ) * (1 / 2 : ℝ) ^ (T - 1)) -
          ((bpttVecTangent dθ Dz T) 0 - (bpttVecTangent dθ Dz T) 1))) := by
      linarith [hphi_tan T hT, hprod_le]
    have hnn : 0 ≤ (5 / 4 : ℝ) ^ (T - 1) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    exact (by linarith : (5 / 4 : ℝ) ^ (T - 1) - 1 ≤ 2 * ((5 / 4 : ℝ) ^ (T - 1) - 1)).trans
      (hneg_ge.trans (neg_le_abs _))
  have hdiv_loss : Tendsto (fun T ↦ |deriv (fun w ↦ mseStepLoss
      (1 : Matrix (Fin 2) (Fin 2) ℝ) x_target (paramOrbit F z₁ w T))
      (cePLRNNCycle.connWeight 0 0)|) atTop atTop := by
    have hlow : Tendsto (fun T : ℕ ↦ (5 / 4 : ℝ) ^ (T - 1) - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using
        ((tendsto_pow_atTop_atTop_of_one_lt (r := (5 / 4 : ℝ)) (by norm_num)).comp
          (tendsto_sub_atTop_nat 1)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono hloss_low) hlow
  exact ⟨hmin, hρ, hbasin, hdiv_fd, hdiv_tan, hdiv_loss⟩

end Erratum1CycleHyperplane

end Papers.arxiv_2110_07238
