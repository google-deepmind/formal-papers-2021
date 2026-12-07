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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2110_07238.DynamicalSystems

import PaperLib.Dynamics.Ergodic.LinearCocycle
import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# General Jacobian and BPTT Gradient Convergence Criteria (Theorem 4)

Formalizes Theorem 4 (Appendix A.3.2, lines 2046--2167) of Mikhaeil,
Monfared, and Durstewitz (`arXiv:2110.07238v3`) under standard Lean axioms:

- **Theorem 4(i)**: boundedness of `clmProd`, `matProd`, `bpttTangent`, `bpttVecTangent`, and
  step-loss gradients when `Summable (fun k ↦ ‖Dz k‖)` (plus convergence of products to `0`).
- **Theorem 4(ii) (repaired Wedderburn theorem)**: convergence of `ringProd J`, `clmProd J`, and
  `matProd J` to an invertible nonzero limit `K` when `Summable (fun k ↦ ‖J k - 1‖)` and
  `∀ k, IsUnit (J k)` in any complete `[NormedRing A] [NormOneClass A]`, plus automatic
  invertibility for `StandardRNN` with `Real.tanh` or `Real.sigmoid` (`0 < M`).
- **Theorem 4(iii)**: vanishing of `clmProd J` and `matProd J` when `∀ k, J k ≠ 0` and
  `∑ k ∈ Finset.range n, Real.log ‖J k‖ → -∞`.

## Main declarations

- `Papers.arxiv_2110_07238.prod_one_add_le_exp_tsum`: finite-product exponential bound.
- `Papers.arxiv_2110_07238.norm_clmProd_le_exp_tsum_and_tendsto_zero`,
  `Papers.arxiv_2110_07238.norm_bpttTangent_le_mul_exp_tsum`,
  `Papers.arxiv_2110_07238.norm_bpttVecTangent_le_mul_exp_tsum`,
  `Papers.arxiv_2110_07238.norm_matProd_le_exp_tsum_and_tendsto_zero`: Theorem 4(i).
- `Papers.arxiv_2110_07238.ringProd`,
  `Papers.arxiv_2110_07238.isUnit_of_norm_one_sub_lt_one`,
  `Papers.arxiv_2110_07238.wedderburn_converges_and_isUnit`,
  `Papers.arxiv_2110_07238.wedderburn_clmProd`,
  `Papers.arxiv_2110_07238.wedderburn_matProd`,
  `Papers.arxiv_2110_07238.StandardRNN.wedderburn_tanh`,
  `Papers.arxiv_2110_07238.StandardRNN.wedderburn_sigmoid`: repaired Theorem 4(ii).
- `Papers.arxiv_2110_07238.tendsto_clmProd_zero_of_sum_log_atBot`,
  `Papers.arxiv_2110_07238.tendsto_matProd_zero_of_sum_log_atBot`: Theorem 4(iii).

## Source correspondence

- `neurips_2022.tex` Appendix A.3.2 Theorem 4 (lines 2046--2167).

## Formalization notes

Theorem 4(ii) requires invertibility of every step Jacobian `∀ k, IsUnit (J k)` unless derived
from an everywhere-nonzero activation derivative (`Real.tanh` or `Real.sigmoid`); see
`README.md` and `ErrataUnitaryAndTruncation.lean`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix Topology
open scoped Matrix.Norms.L2Operator

/-! ### Theorem 4(i): Boundedness Under Summable Jacobians -/

section Theorem4PartI

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Elementary product-exponential bound `∏ k ∈ Finset.range n, (1 + a k) ≤ Real.exp (∑' k, a k)`.
-/
theorem prod_one_add_le_exp_tsum {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hsum : Summable a) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + a k) ≤ Real.exp (∑' k, a k) := by
  have h1 : ∏ k ∈ Finset.range n, (1 + a k) ≤ ∏ k ∈ Finset.range n, Real.exp (a k) :=
    Finset.prod_le_prod₀ (fun k _ ↦ add_nonneg zero_le_one (ha k)) fun k _ ↦ by
      rw [add_comm]; exact Real.add_one_le_exp (a k)
  have h2 : ∏ k ∈ Finset.range n, Real.exp (a k) = Real.exp (∑ k ∈ Finset.range n, a k) :=
    (Real.exp_sum (Finset.range n) a).symm
  exact h1.trans (h2 ▸ Real.exp_le_exp.mpr (hsum.sum_le_tsum (Finset.range n) fun k _ ↦ ha k))

private def bpttBound (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + a n * bpttBound a n

private lemma bpttBound_le_prod_one_add {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    bpttBound a n ≤ ∏ k ∈ Finset.range n, (1 + a k) := by
  induction n with
  | zero => simp [bpttBound]
  | succ k ih =>
    have hone : 1 ≤ ∏ j ∈ Finset.range k, (1 + a j) :=
      Finset.one_le_prod₀ fun j _ ↦ le_add_of_nonneg_right (ha j)
    rw [bpttBound, Finset.prod_range_succ, mul_comm _ (1 + a k)]
    nlinarith [ha k, ih, hone]

/-- **Theorem 4(i) (CLM Jacobian boundedness and vanishing)**. -/
theorem norm_clmProd_le_exp_tsum_and_tendsto_zero {Dz : ℕ → E →L[ℝ] E}
    (hDz : Summable (fun k ↦ ‖Dz k‖)) :
    (∀ n, ‖clmProd Dz n‖ ≤ Real.exp (∑' k, ‖Dz k‖)) ∧
    Tendsto (clmProd Dz) atTop (𝓝 0) := by
  have hle : ∀ n, ‖clmProd Dz n‖ ≤ Real.exp (∑' k, ‖Dz k‖) := fun n ↦
    (norm_clmProd_le Dz n).trans ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun _ _ ↦ le_add_of_nonneg_left zero_le_one)).trans
      (prod_one_add_le_exp_tsum (fun k ↦ norm_nonneg (Dz k)) hDz n))
  refine ⟨hle, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hDz.tendsto_atTop_zero.eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let C : ℝ := ∏ k ∈ Finset.range K, ‖Dz k‖
  have htail : ∀ n ≥ K, ‖clmProd Dz n‖ ≤ C * (1 / 2 : ℝ) ^ (n - K) := fun n hn ↦ by
    refine (norm_clmProd_le Dz n).trans ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, Finset.prod_range_add]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ ↦ norm_nonneg _)
    calc ∏ x ∈ Finset.range m, ‖Dz (K + x)‖
        ≤ ∏ _x ∈ Finset.range m, (1 / 2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun x _ ↦ hK (K + x) (Nat.le_add_right K x)
      _ = (1 / 2 : ℝ) ^ m := by simp
  have hlim : Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ (n - K)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_sub_atTop_nat K)
    simpa using hpow.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ norm_nonneg _) (eventually_atTop.mpr ⟨K, htail⟩)

/-- **Theorem 4(i) (CLM BPTT tangent and loss-gradient bounds)**. -/
theorem norm_bpttTangent_le_mul_exp_tsum (Dθ : ℕ → Θ →L[ℝ] E) (Dz : ℕ → E →L[ℝ] E)
    (DL : ℕ → E →L[ℝ] ℝ) {ξ C_L : ℝ} (hDz : Summable (fun k ↦ ‖Dz k‖))
    (hDθ : ∀ k, ‖Dθ k‖ ≤ ξ) (hDL : ∀ T, ‖DL T‖ ≤ C_L) (n : ℕ) :
    ‖bpttTangent Dθ Dz n‖ ≤ ξ * Real.exp (∑' k, ‖Dz k‖) ∧
    ‖(DL n).comp (bpttTangent Dθ Dz n)‖ ≤ C_L * ξ * Real.exp (∑' k, ‖Dz k‖) := by
  have hξ : 0 ≤ ξ := (norm_nonneg _).trans (hDθ 0)
  have hbound : ∀ m, ‖bpttTangent Dθ Dz m‖ ≤ ξ * bpttBound (fun k ↦ ‖Dz k‖) m := fun m ↦ by
    induction m with
    | zero => simp [bpttTangent_zero, bpttBound]
    | succ k ih =>
      rw [bpttTangent_succ, bpttBound]
      have h1 : ‖Dθ k + (Dz k).comp (bpttTangent Dθ Dz k)‖ ≤
          ‖Dθ k‖ + ‖(Dz k).comp (bpttTangent Dθ Dz k)‖ := norm_add_le _ _
      have h2 : ‖(Dz k).comp (bpttTangent Dθ Dz k)‖ ≤
          ‖Dz k‖ * (ξ * bpttBound (fun j ↦ ‖Dz j‖) k) :=
        ((Dz k).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      calc ‖Dθ k + (Dz k).comp (bpttTangent Dθ Dz k)‖
          ≤ ‖Dθ k‖ + ‖(Dz k).comp (bpttTangent Dθ Dz k)‖ := h1
        _ ≤ ξ + ‖Dz k‖ * (ξ * bpttBound (fun j ↦ ‖Dz j‖) k) := add_le_add (hDθ k) h2
        _ = ξ * (1 + ‖Dz k‖ * bpttBound (fun j ↦ ‖Dz j‖) k) := by ring
  have htan := (hbound n).trans (mul_le_mul_of_nonneg_left ((bpttBound_le_prod_one_add
    (fun k ↦ norm_nonneg (Dz k)) n).trans (prod_one_add_le_exp_tsum
      (fun k ↦ norm_nonneg (Dz k)) hDz n)) hξ)
  refine ⟨htan, ?_⟩
  calc ‖(DL n).comp (bpttTangent Dθ Dz n)‖
      ≤ ‖DL n‖ * ‖bpttTangent Dθ Dz n‖ := (DL n).opNorm_comp_le _
    _ ≤ C_L * (ξ * Real.exp (∑' k, ‖Dz k‖)) :=
        mul_le_mul (hDL n) htan (norm_nonneg _) ((norm_nonneg _).trans (hDL 0))
    _ = C_L * ξ * Real.exp (∑' k, ‖Dz k‖) := by ring

/-- **Theorem 4(i) (scalar-parameter vector BPTT bound)**. -/
theorem norm_bpttVecTangent_le_mul_exp_tsum (dθ : ℕ → E) (Dz : ℕ → E →L[ℝ] E)
    (DL : ℕ → E →L[ℝ] ℝ) {ξ C_L : ℝ} (hDz : Summable (fun k ↦ ‖Dz k‖))
    (hdθ : ∀ k, ‖dθ k‖ ≤ ξ) (hDL : ∀ T, ‖DL T‖ ≤ C_L) (n : ℕ) :
    ‖bpttVecTangent dθ Dz n‖ ≤ ξ * Real.exp (∑' k, ‖Dz k‖) ∧
    ‖DL n (bpttVecTangent dθ Dz n)‖ ≤ C_L * ξ * Real.exp (∑' k, ‖Dz k‖) := by
  let Dθ : ℕ → ℝ →L[ℝ] E := fun k ↦ ContinuousLinearMap.toSpanSingleton ℝ (dθ k)
  have hDθ : ∀ k, ‖Dθ k‖ ≤ ξ := fun k ↦ by
    simpa [Dθ, ContinuousLinearMap.norm_toSpanSingleton] using hdθ k
  have hvec : ∀ m, bpttVecTangent dθ Dz m = bpttTangent Dθ Dz m 1 := fun m ↦ by
    induction m with
    | zero => simp [bpttVecTangent_zero, bpttTangent_zero]
    | succ k ih =>
      rw [bpttVecTangent_succ, bpttTangent_succ, add_apply, ContinuousLinearMap.comp_apply, ih]
      simp [Dθ]
  have hclm := norm_bpttTangent_le_mul_exp_tsum Dθ Dz DL hDz hDθ hDL n
  refine ⟨?_, ?_⟩
  · calc ‖bpttVecTangent dθ Dz n‖ = ‖bpttTangent Dθ Dz n 1‖ := by rw [hvec]
      _ ≤ ‖bpttTangent Dθ Dz n‖ * ‖(1 : ℝ)‖ := (bpttTangent Dθ Dz n).le_opNorm 1
      _ ≤ ξ * Real.exp (∑' k, ‖Dz k‖) := by simpa using hclm.1
  · calc ‖DL n (bpttVecTangent dθ Dz n)‖
        = ‖((DL n).comp (bpttTangent Dθ Dz n)) 1‖ := by rw [hvec]; rfl
      _ ≤ ‖(DL n).comp (bpttTangent Dθ Dz n)‖ * ‖(1 : ℝ)‖ :=
          ((DL n).comp (bpttTangent Dθ Dz n)).le_opNorm 1
      _ ≤ C_L * ξ * Real.exp (∑' k, ‖Dz k‖) := by simpa using hclm.2

/-- **Theorem 4(i) (matrix version)**. -/
theorem norm_matProd_le_exp_tsum_and_tendsto_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℕ → Matrix ι ι ℝ} (hJ : Summable (fun k ↦ ‖J k‖)) :
    (∀ n, ‖matProd J n‖ ≤ Real.exp (∑' k, ‖J k‖)) ∧
    Tendsto (matProd J) atTop (𝓝 0) := by
  have hDz : Summable (fun k ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J k)‖) := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hJ
  have hclm := norm_clmProd_le_exp_tsum_and_tendsto_zero hDz
  refine ⟨fun n ↦ ?_, ?_⟩
  · simpa only [← toEuclideanCLM_matProd, Matrix.l2_opNorm_toEuclideanCLM] using hclm.1 n
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [← toEuclideanCLM_matProd, Matrix.l2_opNorm_toEuclideanCLM] using
      tendsto_zero_iff_norm_tendsto_zero.mp hclm.2

end Theorem4PartI

/-! ### Theorem 4(ii): Repaired Wedderburn Convergence to Invertible Limit -/

section Theorem4PartII

/-- Ordered product `J (n - 1) * ... * J 0` in any monoid `A`. -/
def ringProd {A : Type*} [Monoid A] (J : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => J n * ringProd J n

@[simp, grind =] lemma ringProd_zero {A : Type*} [Monoid A] (J : ℕ → A) :
    ringProd J 0 = 1 := by rfl
@[simp, grind =] lemma ringProd_succ {A : Type*} [Monoid A] (J : ℕ → A) (n : ℕ) :
    ringProd J (n + 1) = J n * ringProd J n := by rfl

/-- Equivalence between monoid `ringProd` and `matProd` for square matrices. -/
lemma ringProd_eq_matProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ → Matrix ι ι ℝ) (n : ℕ) : ringProd J n = matProd J n := by
  induction n with
  | zero => rw [ringProd_zero, matProd_zero]
  | succ k ih => rw [ringProd_succ, matProd_succ, ih]

/-- Equivalence between monoid `ringProd` and `clmProd` for continuous linear maps. -/
lemma ringProd_eq_clmProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ → E →L[ℝ] E) (n : ℕ) : ringProd J n = clmProd J n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [ringProd_succ, clmProd_succ, ih]; rfl

private lemma isUnit_ringProd {A : Type*} [Monoid A] (J : ℕ → A)
    (hJ : ∀ k, IsUnit (J k)) (n : ℕ) : IsUnit (ringProd J n) := by
  induction n with
  | zero => simpa only [ringProd_zero] using isUnit_one
  | succ k ih => rw [ringProd_succ]; exact (hJ k).mul ih

private lemma ringProd_add_comm_eq {A : Type*} [Monoid A] (J : ℕ → A) (m k : ℕ) :
    ringProd J (k + m) = ringProd (fun j ↦ J (j + m)) k * ringProd J m := by
  induction k with
  | zero => simp [ringProd_zero]
  | succ j ih => rw [Nat.succ_add, ringProd_succ, ih, ringProd_succ, mul_assoc]

/-- Neumann-series invertibility in any complete `[NormedRing A] [NormOneClass A]`. -/
theorem isUnit_of_norm_one_sub_lt_one {A : Type*} [NormedRing A] [NormOneClass A]
    [CompleteSpace A] {x : A} (hx : ‖1 - x‖ < 1) : IsUnit x := by
  set t : A := 1 - x
  have hpow : ∀ n : ℕ, ‖t ^ n‖ ≤ ‖t‖ ^ n := fun n ↦ by
    induction n with
    | zero => simp [norm_one]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg t))
  have hsum : Summable (fun n : ℕ ↦ t ^ n) :=
    ((summable_geometric_of_lt_one (norm_nonneg t) hx).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hpow).of_norm
  set y : A := ∑' n : ℕ, t ^ n
  have hsplit : y = 1 + ∑' n : ℕ, t ^ (n + 1) := by
    simpa only [pow_zero] using hsum.tsum_eq_zero_add
  have hshift : t * y = y - 1 := by
    rw [show t * y = ∑' n : ℕ, t ^ (n + 1) from by
      simpa only [pow_succ'] using (hsum.tsum_mul_left t).symm]
    exact eq_sub_of_add_eq' hsplit.symm
  have hshift' : y * t = y - 1 := by
    rw [show y * t = ∑' n : ℕ, t ^ (n + 1) from by
      simpa only [pow_succ] using (hsum.tsum_mul_right t).symm]
    exact eq_sub_of_add_eq' hsplit.symm
  exact ⟨⟨x, y, by calc x * y = (1 - t) * y := by simp [t]
    _ = y - t * y := by rw [sub_mul, one_mul]
    _ = 1 := by rw [hshift]; abel, by calc y * x = y * (1 - t) := by simp [t]
    _ = y - y * t := by rw [mul_sub, mul_one]
    _ = 1 := by rw [hshift']; abel⟩, rfl⟩

private lemma norm_ringProd_le_exp_tsum {A : Type*} [NormedRing A] [NormOneClass A]
    (J : ℕ → A) (hP : Summable (fun k ↦ ‖J k - 1‖)) (n : ℕ) :
    ‖ringProd J n‖ ≤ Real.exp (∑' k, ‖J k - 1‖) := by
  have hJ : ∀ k, ‖J k‖ ≤ 1 + ‖J k - 1‖ := fun k ↦ by
    calc ‖J k‖ = ‖1 + (J k - 1)‖ := by congr 1; abel
      _ ≤ ‖(1 : A)‖ + ‖J k - 1‖ := norm_add_le _ _
      _ = 1 + ‖J k - 1‖ := by rw [norm_one]
  have hprod : ∀ m, ‖ringProd J m‖ ≤ ∏ k ∈ Finset.range m, (1 + ‖J k - 1‖) := fun m ↦ by
    induction m with
    | zero => simp [ringProd_zero, norm_one]
    | succ k ih =>
      rw [ringProd_succ, Finset.prod_range_succ, mul_comm _ (1 + ‖J k - 1‖)]
      exact (norm_mul_le _ _).trans (mul_le_mul (hJ k) ih (norm_nonneg _)
        (add_nonneg zero_le_one (norm_nonneg _)))
  exact (hprod n).trans (prod_one_add_le_exp_tsum (fun k ↦ norm_nonneg _) hP n)

private lemma exists_tendsto_ringProd {A : Type*} [NormedRing A] [NormOneClass A]
    [CompleteSpace A] (J : ℕ → A) (hP : Summable (fun k ↦ ‖J k - 1‖)) :
    ∃ K : A, Tendsto (ringProd J) atTop (𝓝 K) := by
  let B : ℝ := Real.exp (∑' k, ‖J k - 1‖)
  have hdist : ∀ n : ℕ, dist (ringProd J n) (ringProd J n.succ) ≤ ‖J n - 1‖ * B := fun n ↦ by
    have hdiff : ringProd J (n + 1) - ringProd J n = (J n - 1) * ringProd J n := by
      rw [ringProd_succ, sub_mul, one_mul]
    rw [dist_eq_norm, norm_sub_rev, hdiff]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_ringProd_le_exp_tsum J hP n) (norm_nonneg _))
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    ((hP.mul_right B).of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist))

/-- **Theorem 4(ii) (repaired Wedderburn theorem in complete normed rings)**. -/
theorem wedderburn_converges_and_isUnit {A : Type*} [NormedRing A] [NormOneClass A]
    [CompleteSpace A] (J : ℕ → A) (hP : Summable (fun k ↦ ‖J k - 1‖))
    (hunit : ∀ k, IsUnit (J k)) :
    ∃ K : A, Tendsto (ringProd J) atTop (𝓝 K) ∧ IsUnit K := by
  obtain ⟨K, hK⟩ := exists_tendsto_ringProd J hP
  let B : ℝ := Real.exp (∑' k, ‖J k - 1‖)
  have htend_tail : Tendsto (fun m : ℕ ↦ B * (∑' l, ‖J l - 1‖ - ∑ l ∈ Finset.range m, ‖J l - 1‖))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ ∑' l, ‖J l - 1‖ - ∑ l ∈ Finset.range m, ‖J l - 1‖)
        atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' l, ‖J l - 1‖)).sub hP.tendsto_sum_tsum_nat
    simpa only [mul_zero] using hsub.const_mul B
  obtain ⟨m, hm⟩ := (htend_tail.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let Jm : ℕ → A := fun j ↦ J (j + m)
  have hPm : Summable (fun j ↦ ‖Jm j - 1‖) := (summable_nat_add_iff m).mpr hP
  obtain ⟨Km, hKm⟩ := exists_tendsto_ringProd Jm hPm
  have htail_bound : ∀ k : ℕ, ‖ringProd Jm k - 1‖ ≤ 1 / 2 := fun k ↦ by
    have htele : ringProd Jm k - 1 =
        ∑ j ∈ Finset.range k, (ringProd Jm (j + 1) - ringProd Jm j) := by
      simpa only [ringProd_zero] using (Finset.sum_range_sub (ringProd Jm) k).symm
    have hterm : ∀ j, ‖ringProd Jm (j + 1) - ringProd Jm j‖ ≤ ‖Jm j - 1‖ * B := fun j ↦ by
      have hdiff : ringProd Jm (j + 1) - ringProd Jm j = (Jm j - 1) * ringProd Jm j := by
        rw [ringProd_succ, sub_mul, one_mul]
      rw [hdiff]
      have hBm : Real.exp (∑' l, ‖Jm l - 1‖) ≤ B := by
        refine Real.exp_le_exp.mpr ?_
        linarith [hP.sum_add_tsum_nat_add m,
          Finset.sum_nonneg (f := fun l ↦ ‖J l - 1‖) (s := Finset.range m) fun _ _ ↦ norm_nonneg _]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_ringProd_le_exp_tsum Jm hPm j).trans hBm) (norm_nonneg _))
    have hpart : ∑ j ∈ Finset.range k, ‖Jm j - 1‖ ≤
        ∑' l, ‖J l - 1‖ - ∑ l ∈ Finset.range m, ‖J l - 1‖ := by
      have h1 : ∑ l ∈ Finset.range (m + k), ‖J l - 1‖ =
          ∑ l ∈ Finset.range m, ‖J l - 1‖ + ∑ j ∈ Finset.range k, ‖Jm j - 1‖ := by
        rw [Finset.sum_range_add]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [Jm, Nat.add_comm]
      linarith [hP.sum_le_tsum (Finset.range (m + k)) (fun _ _ ↦ norm_nonneg _)]
    calc ‖ringProd Jm k - 1‖
        ≤ ∑ j ∈ Finset.range k, ‖ringProd Jm (j + 1) - ringProd Jm j‖ := by
          rw [htele]; exact norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, ‖Jm j - 1‖ * B := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = B * ∑ j ∈ Finset.range k, ‖Jm j - 1‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ B * (∑' l, ‖J l - 1‖ - ∑ l ∈ Finset.range m, ‖J l - 1‖) :=
          mul_le_mul_of_nonneg_left hpart (Real.exp_pos _).le
      _ ≤ 1 / 2 := hm
  have hKm_norm : ‖1 - Km‖ < 1 := by
    have hle : ‖Km - 1‖ ≤ 1 / 2 := le_of_tendsto (hKm.sub tendsto_const_nhds).norm
      (Eventually.of_forall htail_bound)
    rw [norm_sub_rev]; linarith
  have h1 : Tendsto (fun k ↦ ringProd J (k + m)) atTop (𝓝 K) :=
    by simpa only [Function.comp_def] using hK.comp (tendsto_add_atTop_nat m)
  have h2 : Tendsto (fun k ↦ ringProd J (k + m)) atTop (𝓝 (Km * ringProd J m)) :=
    (hKm.mul_const (ringProd J m)).congr fun k ↦ (ringProd_add_comm_eq J m k).symm
  exact ⟨K, hK, tendsto_nhds_unique h1 h2 ▸
    (isUnit_of_norm_one_sub_lt_one hKm_norm).mul (isUnit_ringProd J hunit m)⟩

/-- **Theorem 4(ii) (CLM Wedderburn theorem)**. -/
theorem wedderburn_clmProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] (J : ℕ → E →L[ℝ] E)
    (hP : Summable (fun k ↦ ‖J k - ContinuousLinearMap.id ℝ E‖))
    (hunit : ∀ k, IsUnit (J k)) :
    ∃ K : E →L[ℝ] E,
      Tendsto (clmProd J) atTop (𝓝 K) ∧ IsUnit K ∧ K ≠ 0 ∧ 0 < ‖K‖ ∧
        Tendsto (fun n ↦ ‖clmProd J n‖) atTop (𝓝 ‖K‖) := by
  let _inst : NormOneClass (E →L[ℝ] E) := ⟨ContinuousLinearMap.norm_id⟩
  obtain ⟨K, hK, hKu⟩ := wedderburn_converges_and_isUnit J hP hunit
  have hclm : clmProd J = ringProd J := funext fun n ↦ (ringProd_eq_clmProd J n).symm
  rw [← hclm] at hK
  exact ⟨K, hK, hKu, hKu.ne_zero, norm_pos_iff.mpr hKu.ne_zero, hK.norm⟩

/-- **Theorem 4(ii) (matrix Wedderburn theorem, `0 < M`)**. -/
theorem wedderburn_matProd {M : ℕ} (hM : 0 < M) (J : ℕ → Matrix (Fin M) (Fin M) ℝ)
    (hP : Summable (fun k ↦ ‖J k - 1‖)) (hunit : ∀ k, IsUnit (J k)) :
    ∃ K : Matrix (Fin M) (Fin M) ℝ,
      Tendsto (matProd J) atTop (𝓝 K) ∧ IsUnit K ∧ K ≠ 0 ∧ 0 < ‖K‖ ∧
        Tendsto (fun n ↦ ‖matProd J n‖) atTop (𝓝 ‖K‖) := by
  have _hne : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let _instS : NormedSpace ℝ (Matrix (Fin M) (Fin M) ℝ) := Matrix.instL2OpNormedSpace
  let _instO : NormOneClass (Matrix (Fin M) (Fin M) ℝ) := Matrix.l2OpNormOneClass
  obtain ⟨K, hK, hKu⟩ := wedderburn_converges_and_isUnit J hP hunit
  have hmat : matProd J = ringProd J := funext fun n ↦ (ringProd_eq_matProd J n).symm
  rw [← hmat] at hK
  exact ⟨K, hK, hKu, hKu.ne_zero, norm_pos_iff.mpr hKu.ne_zero, hK.norm⟩

/-- If `IsUnit rnn.weight` and `f'` is everywhere nonzero, every step Jacobian of `StandardRNN`
is invertible. -/
theorem StandardRNN.isUnit_jacobianMatrix_of_ne_zero {N M : ℕ} (rnn : StandardRNN N M)
    {f' : ℝ → ℝ} (hf' : ∀ x, f' x ≠ 0) (hw : IsUnit rnn.weight)
    (s : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin M)) :
    IsUnit (rnn.jacobianMatrix f' s z) := by
  rw [StandardRNN.jacobianMatrix_def]
  have hdiag : IsUnit (Matrix.diagonal fun i ↦ f' (rnn.preact s z i)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hf' (rnn.preact s z i)
  exact hdiag.mul hw

private lemma StandardRNN.isUnit_weight_of_summable_jacobian_sub_one {N M : ℕ} (hM : 0 < M)
    (rnn : StandardRNN N M) {f' : ℝ → ℝ} (hf' : ∀ x, f' x ≠ 0) (s : ℕ → Fin N → ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin M))
    (hP : Summable (fun k ↦ ‖rnn.jacobianMatrix f' (s k) (z k) - 1‖)) :
    IsUnit rnn.weight := by
  have _hne : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let _instS : NormedSpace ℝ (Matrix (Fin M) (Fin M) ℝ) := Matrix.instL2OpNormedSpace
  let _instO : NormOneClass (Matrix (Fin M) (Fin M) ℝ) := Matrix.l2OpNormOneClass
  obtain ⟨k₀, hk₀⟩ := (hP.tendsto_atTop_zero.eventually (Iio_mem_nhds one_pos)).exists
  have hj : IsUnit (rnn.jacobianMatrix f' (s k₀) (z k₀)) :=
    isUnit_of_norm_one_sub_lt_one (by simpa [norm_sub_rev] using hk₀)
  let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal fun i ↦ f' (rnn.preact (s k₀) (z k₀) i)
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hf' (rnn.preact (s k₀) (z k₀) i)
  rcases hD with ⟨uD, huD⟩
  rw [StandardRNN.jacobianMatrix_def] at hj
  have hunit_mul : IsUnit ((↑uD⁻¹ : Matrix (Fin M) (Fin M) ℝ) * (D * rnn.weight)) :=
    uD⁻¹.isUnit.mul hj
  rwa [← Matrix.mul_assoc, ← huD, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul] at hunit_mul

/-- **Theorem 4(ii) (`StandardRNN` with `Real.tanh`)**: summable `‖J k - 1‖` forces `J k → 1`,
invertibility of `rnn.weight`, and invertibility of every `J k`, so `matProd J` converges to an
invertible nonzero limit `K`. -/
theorem StandardRNN.wedderburn_tanh {N M : ℕ} (hM : 0 < M) (rnn : StandardRNN N M)
    (s : ℕ → Fin N → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin M))
    (hP : Summable (fun k ↦ ‖rnn.jacobianMatrix (deriv Real.tanh) (s k) (z k) - 1‖)) :
    ∃ K : Matrix (Fin M) (Fin M) ℝ,
      Tendsto (matProd (fun k ↦ rnn.jacobianMatrix (deriv Real.tanh) (s k) (z k))) atTop (𝓝 K) ∧
      IsUnit K ∧ K ≠ 0 ∧ 0 < ‖K‖ := by
  have hf' : ∀ x : ℝ, deriv Real.tanh x ≠ 0 := fun x ↦ by
    rw [Real.deriv_tanh]; exact one_div_ne_zero (pow_ne_zero 2 (Real.cosh_pos x).ne')
  have hw : IsUnit rnn.weight := rnn.isUnit_weight_of_summable_jacobian_sub_one hM hf' s z hP
  have hunit : ∀ k, IsUnit (rnn.jacobianMatrix (deriv Real.tanh) (s k) (z k)) := fun k ↦
    rnn.isUnit_jacobianMatrix_of_ne_zero hf' hw (s k) (z k)
  rcases wedderburn_matProd hM _ hP hunit with ⟨K, hK, hKu, hKne, hKpos, _⟩
  exact ⟨K, hK, hKu, hKne, hKpos⟩

/-- **Theorem 4(ii) (`StandardRNN` with `Real.sigmoid`)**: summable `‖J k - 1‖` forces
invertibility of `rnn.weight` and convergence of `matProd J` to an invertible nonzero limit `K`. -/
theorem StandardRNN.wedderburn_sigmoid {N M : ℕ} (hM : 0 < M) (rnn : StandardRNN N M)
    (s : ℕ → Fin N → ℝ) (z : ℕ → EuclideanSpace ℝ (Fin M))
    (hP : Summable (fun k ↦ ‖rnn.jacobianMatrix (deriv Real.sigmoid) (s k) (z k) - 1‖)) :
    ∃ K : Matrix (Fin M) (Fin M) ℝ,
      Tendsto (matProd (fun k ↦ rnn.jacobianMatrix (deriv Real.sigmoid) (s k) (z k))) atTop
        (𝓝 K) ∧
      IsUnit K ∧ K ≠ 0 ∧ 0 < ‖K‖ := by
  have hf' : ∀ x : ℝ, deriv Real.sigmoid x ≠ 0 := fun x ↦ (Real.deriv_sigmoid_pos x).ne'
  have hw : IsUnit rnn.weight := rnn.isUnit_weight_of_summable_jacobian_sub_one hM hf' s z hP
  have hunit : ∀ k, IsUnit (rnn.jacobianMatrix (deriv Real.sigmoid) (s k) (z k)) := fun k ↦
    rnn.isUnit_jacobianMatrix_of_ne_zero hf' hw (s k) (z k)
  rcases wedderburn_matProd hM _ hP hunit with ⟨K, hK, hKu, hKne, hKpos, _⟩
  exact ⟨K, hK, hKu, hKne, hKpos⟩

end Theorem4PartII

/-! ### Theorem 4(iii): Vanishing When Log-Norm Sums Diverge to -∞ -/

section Theorem4PartIII

/-- **Theorem 4(iii) (CLM vanishing)**. -/
theorem tendsto_clmProd_zero_of_sum_log_atBot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J : ℕ → E →L[ℝ] E} (hJ : ∀ k, J k ≠ 0)
    (hlog : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Real.log ‖J k‖) atTop atBot) :
    Tendsto (clmProd J) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hle : ∀ n, ‖clmProd J n‖ ≤ Real.exp (∑ k ∈ Finset.range n, Real.log ‖J k‖) := fun n ↦ by
    refine (norm_clmProd_le J n).trans_eq ?_
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦ (Real.exp_log (norm_pos_iff.mpr (hJ k))).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp hlog) (fun _ ↦ norm_nonneg _) hle

/-- **Theorem 4(iii) (matrix vanishing)**. -/
theorem tendsto_matProd_zero_of_sum_log_atBot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : ℕ → Matrix ι ι ℝ} (hJ : ∀ k, J k ≠ 0)
    (hlog : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Real.log ‖J k‖) atTop atBot) :
    Tendsto (matProd J) atTop (𝓝 0) := by
  have hJclm : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℝ) (J k) ≠ 0 := fun k h ↦
    hJ k ((Matrix.toEuclideanCLM (𝕜 := ℝ)).injective (by simpa using h))
  have hlog_clm :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J k)‖)
        atTop atBot := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hlog
  have hclm := tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_clmProd_zero_of_sum_log_atBot hJclm hlog_clm)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [← toEuclideanCLM_matProd, Matrix.l2_opNorm_toEuclideanCLM] using hclm

end Theorem4PartIII

end Papers.arxiv_2110_07238
