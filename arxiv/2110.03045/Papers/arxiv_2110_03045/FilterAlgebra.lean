module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix G. Jones, Gideon Simpson, "Iterate
   Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problems", arXiv:2110.03045,
   https://arxiv.org/abs/2110.03045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Recurrences and Iterate Averaging for the Kalman Filter and 3DVAR

Exact finite-step recurrences, precision updates, Kalman gain identities, and Cesàro
iterate-averaging decompositions into bias and variance components for the Kalman filter and 3DVAR
applied to the artificial linear inverse problem $y_n = A u^\dagger + \eta_n$.

## Main declarations

* `Papers.arxiv_2110_03045.iterateAvg`: Cesàro iterate average
  $\bar{u}_n = \frac{1}{n} \sum_{k=1}^n u_k$ and recursive update
  $\bar{u}_n = \frac{1}{n} u_n + \frac{n-1}{n} \bar{u}_{n-1}$.
* `Papers.arxiv_2110_03045.kalmanCovOp`, `Papers.arxiv_2110_03045.kalmanGainOp`,
  `Papers.arxiv_2110_03045.kalmanMeanOp`,
  `Papers.arxiv_2110_03045.kalmanGainOp_eq_cov_mul_adjoint`,
  `Papers.arxiv_2110_03045.kalmanPrecision_step`,
  `Papers.arxiv_2110_03045.kalmanCovOp_comp_one_add`,
  `Papers.arxiv_2110_03045.kalmanCovOp_precision_eq`,
  `Papers.arxiv_2110_03045.kalmanGainOp_eq_inv_mul_adjoint`,
  `Papers.arxiv_2110_03045.kalmanMeanOp_eq_general`,
  `Papers.arxiv_2110_03045.kalmanMeanOp_eq`,
  `Papers.arxiv_2110_03045.kalmanCovOp_isUnit_innovation`: operator Kalman filter recursion and
  $n$-step identities of Lemma 2.4 for injective prior covariance $C_0$ (with possibly unbounded
  inverse $C_0^{-1}$ on $\mathrm{Ran}(C_0)$): precision additivity
  $C_n^{-1} = C_{n-1}^{-1} + \gamma^{-2} A^* A = C_0^{-1} + \gamma^{-2} n A^* A$, gain identities
  $K_n = (\gamma^2 C_{n-1}^{-1} + A^* A)^{-1} A^* = (\gamma^2 C_0^{-1} + n A^* A)^{-1} A^* =
  \gamma^{-2} C_n A^*$, batch mean formula
  $m_n = (\gamma^2 n^{-1} C_0^{-1} + A^* A)^{-1}(A^* \bar{y}_n + \gamma^2 n^{-1} C_0^{-1} m_0)$,
  and automatic invertibility of $A C_n A^* + \gamma^2 I$ for positive semidefinite $C_0$.
* `Papers.arxiv_2110_03045.scalarKalmanCov`, `Papers.arxiv_2110_03045.scalarKalmanGain`,
  `Papers.arxiv_2110_03045.scalarKalmanMean`,
  `Papers.arxiv_2110_03045.scalarKalmanCov_eq`,
  `Papers.arxiv_2110_03045.scalarKalmanGain_eq`,
  `Papers.arxiv_2110_03045.scalarKalmanMean_eq`: closed-form scalar Kalman filter formulas.
* `Papers.arxiv_2110_03045.threeDVarStep`, `Papers.arxiv_2110_03045.threeDVarSeq`,
  `Papers.arxiv_2110_03045.iterateAvg_threeDVarSeq_eq`,
  `Papers.arxiv_2110_03045.threeDVarBiasTerm`, `Papers.arxiv_2110_03045.threeDVarVarTerm`,
  `Papers.arxiv_2110_03045.iterateAvg_threeDVarErrorSeq_eq`,
  `Papers.arxiv_2110_03045.threeDVarBiasTerm_eq_qFilter`,
  `Papers.arxiv_2110_03045.threeDVarVarTerm_eq_qFilter`: exact 3DVAR iterate-averaging expansion
  and bias-variance decomposition in terms of $q_{n,\alpha}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03045`):
* Equations (1.3), (1.4), (1.14): `iterateAvg`, `kalmanCovOp`,
  `kalmanGainOp`, `kalmanMeanOp`, `threeDVarStep`, `threeDVarSeq`.
* Lemma 2.4: `kalmanPrecision_step`, `kalmanGainOp_eq_cov_mul_adjoint`,
  `kalmanCovOp_comp_one_add`, `kalmanCovOp_precision_eq`, `kalmanGainOp_eq_inv_mul_adjoint`,
  `kalmanMeanOp_eq_general`, `kalmanMeanOp_eq`, `kalmanCovOp_isUnit_innovation`,
  `scalarKalmanCov_eq`, `scalarKalmanGain_eq`, `scalarKalmanMean_eq`.
* Lemma 2.5 (lines 553--558): `iterateAvg_threeDVarSeq_eq`.
* Corollary 2.6: `threeDVarBiasTerm`, `threeDVarVarTerm`,
  `iterateAvg_threeDVarErrorSeq_eq`.
* Lemma 2.8 (Equations (2.4)--(2.5)): `threeDVarBiasTerm_eq_qFilter`,
  `threeDVarVarTerm_eq_qFilter`.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2110_03045

/-! ### Cesàro Iterate Averaging -/

section IterateAveraging

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cesàro iterate average $\bar{u}_n = \frac{1}{n} \sum_{k=1}^n u_k$ of a 1-indexed sequence
`k ↦ u (k + 1)`. At `n = 0`, it returns `0`. -/
@[expose] noncomputable def iterateAvg (u : ℕ → V) (n : ℕ) : V :=
  ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, u (k + 1)

/-- Definitional unfolding of `iterateAvg`. -/
theorem iterateAvg_def (u : ℕ → V) (n : ℕ) :
    iterateAvg u n = ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, u (k + 1) := rfl

/-- At `n = 0`, `iterateAvg u 0 = 0`. -/
@[simp]
theorem iterateAvg_zero (u : ℕ → V) : iterateAvg u 0 = 0 := by
  simp [iterateAvg]

/-- At `n = 1`, `iterateAvg u 1 = u 1`. -/
@[simp]
theorem iterateAvg_one (u : ℕ → V) : iterateAvg u 1 = u 1 := by
  simp [iterateAvg]

/-- Recursive update $\bar{u}_{n+1} = \frac{1}{n+1} u_{n+1} + \frac{n}{n+1} \bar{u}_n$
corresponding to Equation (1.14). -/
theorem iterateAvg_succ (u : ℕ → V) (n : ℕ) :
    iterateAvg u (n + 1) =
      (((n + 1 : ℕ) : ℝ)⁻¹) • u (n + 1) +
        ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) • iterateAvg u n := by
  rw [iterateAvg, Finset.sum_range_succ, smul_add, add_comm]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [iterateAvg, smul_smul]
    congr 1
    field_simp [hn_ne]

/-- Linearity of `iterateAvg` under addition of sequences. -/
theorem iterateAvg_add (u v : ℕ → V) (n : ℕ) :
    iterateAvg (fun k ↦ u k + v k) n = iterateAvg u n + iterateAvg v n := by
  simp [iterateAvg, Finset.sum_add_distrib, smul_add]

/-- Linearity of `iterateAvg` under subtraction of sequences. -/
theorem iterateAvg_sub (u v : ℕ → V) (n : ℕ) :
    iterateAvg (fun k ↦ u k - v k) n = iterateAvg u n - iterateAvg v n := by
  simp [iterateAvg, Finset.sum_sub_distrib, smul_sub]

/-- `iterateAvg` of a constant sequence equals that constant for `n ≥ 1`. -/
theorem iterateAvg_const (c : V) {n : ℕ} (hn : 1 ≤ n) :
    iterateAvg (fun _ ↦ c) n = c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iterateAvg, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn_ne, one_smul]

/-- Clearing the `n⁻¹` denominator in `iterateAvg`: for `n ≥ 1`,
`(n : ℝ) • iterateAvg u n = ∑ k ∈ Finset.range n, u (k + 1)`. -/
theorem natCast_smul_iterateAvg (u : ℕ → V) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) • iterateAvg u n = ∑ k ∈ Finset.range n, u (k + 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [iterateAvg, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]

end IterateAveraging

/-! ### General 3DVAR Recurrence and Iterate Averaging Decomposition -/

section ThreeDVarAlgebra

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Single step of the 3DVAR filter:
$u_n = \mathcal{K} y_n + (I - \mathcal{K} A) u_{n-1}$. -/
@[expose] def threeDVarStep (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u : X) (y : Y) : X :=
  K y + (LinearMap.id (R := ℝ) (M := X) - K.comp A) u

/-- Definitional unfolding of `threeDVarStep`. -/
theorem threeDVarStep_def (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u : X) (y : Y) :
    threeDVarStep K A u y = K y + (LinearMap.id (R := ℝ) (M := X) - K.comp A) u := rfl

/-- The sequence of 3DVAR iterates `u_0, u_1, u_2, ...` starting from `u₀` with observations
`y 1, y 2, ...`. -/
@[expose] def threeDVarSeq (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y) : ℕ → X
  | 0 => u₀
  | n + 1 => threeDVarStep K A (threeDVarSeq K A u₀ y n) (y (n + 1))

/-- At `n = 0`, `threeDVarSeq K A u₀ y 0 = u₀`. -/
@[simp]
theorem threeDVarSeq_zero (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y) :
    threeDVarSeq K A u₀ y 0 = u₀ := rfl

/-- Step equation for `threeDVarSeq`. -/
theorem threeDVarSeq_succ (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y) (n : ℕ) :
    threeDVarSeq K A u₀ y (n + 1) =
      K (y (n + 1)) + (LinearMap.id (R := ℝ) (M := X) - K.comp A) (threeDVarSeq K A u₀ y n) :=
  rfl

/-- Explicit unrolled form of the `n`-th 3DVAR iterate:
$$u_n = \sum_{j=0}^{n-1} (I - \mathcal{K} A)^{n - 1 - j} \mathcal{K} y_{j+1}
  + (I - \mathcal{K} A)^n u_0.$$ -/
theorem threeDVarSeq_eq_sum (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y) (n : ℕ) :
    threeDVarSeq K A u₀ y n =
      (∑ j ∈ Finset.range n,
        ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ (n - 1 - j)) (K (y (j + 1)))) +
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ n) u₀ := by
  let T : X →ₗ[ℝ] X := LinearMap.id (R := ℝ) (M := X) - K.comp A
  change threeDVarSeq K A u₀ y n =
    (∑ j ∈ Finset.range n, (T ^ (n - 1 - j)) (K (y (j + 1)))) + (T ^ n) u₀
  induction n with
  | zero => simp
  | succ m ih =>
    rw [threeDVarSeq_succ]
    change K (y (m + 1)) + T (threeDVarSeq K A u₀ y m) =
      (∑ j ∈ Finset.range (m + 1), (T ^ (m + 1 - 1 - j)) (K (y (j + 1)))) + (T ^ (m + 1)) u₀
    rw [ih, map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_apply_eq_self, ← mul_apply_eq_comp, ← pow_succ']
    have hshift :
        ∑ j ∈ Finset.range m, T ((T ^ (m - 1 - j)) (K (y (j + 1)))) =
          ∑ j ∈ Finset.range m, (T ^ (m - j)) (K (y (j + 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      rw [← mul_apply_eq_comp, ← pow_succ', show m - 1 - j + 1 = m - j by omega]
    rw [hshift]
    abel

/-- Section 2 unlabelled lemma (lines 553--558 of `main.tex`):
$$\bar{u}_n = \sum_{k=0}^{n-1} \frac{n-k}{n} (I - \mathcal{K} A)^k \mathcal{K} \bar{y}_{n-k}
  + \sum_{k=0}^{n-1} \frac{1}{n} (I - \mathcal{K} A)^k (I - \mathcal{K} A) u_0.$$ -/
theorem iterateAvg_threeDVarSeq_eq (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (u₀ : X) (y : ℕ → Y)
    (n : ℕ) :
    iterateAvg (threeDVarSeq K A u₀ y) n =
      (∑ k ∈ Finset.range n,
        (((n - k : ℕ) : ℝ) / (n : ℝ)) •
          ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (K (iterateAvg y (n - k)))) +
      ∑ k ∈ Finset.range n,
        ((n : ℝ)⁻¹) • ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k)
          ((LinearMap.id (R := ℝ) (M := X) - K.comp A) u₀) := by
  let T : X →ₗ[ℝ] X := LinearMap.id (R := ℝ) (M := X) - K.comp A
  change iterateAvg (threeDVarSeq K A u₀ y) n =
    (∑ k ∈ Finset.range n,
      (((n - k : ℕ) : ℝ) / (n : ℝ)) • (T ^ k) (K (iterateAvg y (n - k)))) +
    ∑ k ∈ Finset.range n, ((n : ℝ)⁻¹) • (T ^ k) (T u₀)
  have hsum_split :
      ∑ m ∈ Finset.range n, threeDVarSeq K A u₀ y (m + 1) =
        (∑ m ∈ Finset.range n,
          ∑ j ∈ Finset.range (m + 1), (T ^ (m - j)) (K (y (j + 1)))) +
        ∑ m ∈ Finset.range n, (T ^ (m + 1)) u₀ := by
    have hterm :
        ∀ m ∈ Finset.range n,
          threeDVarSeq K A u₀ y (m + 1) =
            (∑ j ∈ Finset.range (m + 1), (T ^ (m - j)) (K (y (j + 1)))) + (T ^ (m + 1)) u₀ := by
      intro m _
      simpa [T] using threeDVarSeq_eq_sum K A u₀ y (m + 1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [iterateAvg, hsum_split, smul_add]
  congr 1
  · have hsigma1 :
        ∑ m ∈ Finset.range n,
          ∑ j ∈ Finset.range (m + 1), (T ^ (m - j)) (K (y (j + 1))) =
        ∑ p ∈ (Finset.range n).sigma (fun m ↦ Finset.range (m + 1)),
          (T ^ (p.1 - p.2)) (K (y (p.2 + 1))) := by
      rw [Finset.sum_sigma]
    have hsigma2 :
        ∑ k ∈ Finset.range n,
          ∑ j ∈ Finset.range (n - k), (T ^ k) (K (y (j + 1))) =
        ∑ q ∈ (Finset.range n).sigma (fun k ↦ Finset.range (n - k)),
          (T ^ q.1) (K (y (q.2 + 1))) := by
      rw [Finset.sum_sigma]
    have hswap :
        ∑ p ∈ (Finset.range n).sigma (fun m ↦ Finset.range (m + 1)),
          (T ^ (p.1 - p.2)) (K (y (p.2 + 1))) =
        ∑ q ∈ (Finset.range n).sigma (fun k ↦ Finset.range (n - k)),
          (T ^ q.1) (K (y (q.2 + 1))) := by
      refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
        ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hm, hj⟩
        have hm' := Finset.mem_range.mp hm
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;>
          dsimp only at * <;> omega
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h_eq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hj₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hj₂⟩
        have hj₁' := Finset.mem_range.mp hj₁
        have hj₂' := Finset.mem_range.mp hj₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h_eq ⊢
        dsimp only at *
        omega
      · rintro ⟨a, b⟩ hq
        rcases Finset.mem_sigma.mp hq with ⟨hk, hj⟩
        have hk' := Finset.mem_range.mp hk
        have hj' := Finset.mem_range.mp hj
        refine ⟨⟨a + b, b⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, ?_⟩
        · dsimp only at *; omega
        · dsimp only at *; omega
        · simp
      · intro _ _
        rfl
    rw [hsigma1, hswap, ← hsigma2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hnk_pos : 1 ≤ n - k := by omega
    rw [← map_sum (T ^ k), ← map_sum K, ← natCast_smul_iterateAvg y hnk_pos, map_smul, map_smul,
      smul_smul, div_eq_mul_inv, mul_comm]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, mul_apply_eq_comp]

/-- The deterministic bias component $\bar{I}_n^{\mathrm{bias}}$ of the iterate-averaged 3DVAR
error (Equation (2.4)). -/
@[expose] noncomputable def threeDVarBiasTerm
    (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (v₀ : X) (n : ℕ) : X :=
  ∑ k ∈ Finset.range n,
    ((n : ℝ)⁻¹) • ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k)
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) v₀)

/-- Definitional unfolding of `threeDVarBiasTerm`. -/
theorem threeDVarBiasTerm_def (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (v₀ : X) (n : ℕ) :
    threeDVarBiasTerm K A v₀ n =
      ∑ k ∈ Finset.range n,
        ((n : ℝ)⁻¹) • ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k)
          ((LinearMap.id (R := ℝ) (M := X) - K.comp A) v₀) := rfl

/-- The stochastic variance component $\bar{I}_n^{\mathrm{var}}$ of the iterate-averaged 3DVAR
error (Equation (2.5)). -/
noncomputable def threeDVarVarTerm (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y) (η : ℕ → Y) (n : ℕ) : X :=
  ∑ k ∈ Finset.range n,
    (((n - k : ℕ) : ℝ) / (n : ℝ)) •
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (K (iterateAvg η (n - k)))

/-- Corollary 2.6: for $y_k = A u^\dagger + \eta_k$ and
$v_k = u_k - u^\dagger$, the iterate-averaged error $\bar{v}_n = \bar{u}_n - u^\dagger$
decomposes into $\bar{I}_n^{\mathrm{var}} + \bar{I}_n^{\mathrm{bias}}$. -/
theorem iterateAvg_threeDVarErrorSeq_eq (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y)
    (u₀ u_true : X) (η : ℕ → Y) (n : ℕ) :
    iterateAvg (fun k ↦ threeDVarSeq K A u₀ (fun j ↦ A u_true + η j) k - u_true) n =
      threeDVarVarTerm K A η n + threeDVarBiasTerm K A (u₀ - u_true) n := by
  have hshift :
      ∀ k : ℕ,
        threeDVarSeq K A u₀ (fun j ↦ A u_true + η j) k - u_true =
          threeDVarSeq K A (u₀ - u_true) η k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [threeDVarSeq_succ, threeDVarSeq_succ, ← ih]
      simp only [map_add, map_sub, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      abel
  simp_rw [hshift]
  exact iterateAvg_threeDVarSeq_eq K A (u₀ - u_true) η n

/-- Lemma 2.8 (bias identity, Equation (2.4)):
when $(I - \mathcal{K} A) v_0 = \Sigma^{1/2} \alpha (\alpha I + B^* B)^{-1} \Sigma^{-1/2} v_0$
and $(I - \mathcal{K} A)^k \Sigma^{1/2} w = \Sigma^{1/2} r_{k,\alpha}(B^* B) w$,
$$\bar{I}_n^{\mathrm{bias}} =
  \frac{\alpha}{n} \Sigma^{1/2} q_{n,\alpha}(B^* B) \Sigma^{-1/2} v_0.$$ -/
theorem threeDVarBiasTerm_eq_qFilter (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y)
    (sigmaHalf : X →ₗ[ℝ] X) (sigmaNegHalf : X →ₗ[ℝ] X)
    (rOp : ℕ → X →ₗ[ℝ] X) (qOp : ℕ → X →ₗ[ℝ] X)
    (α : ℝ) (v₀ : X) (n : ℕ)
    (hstep0 :
      (LinearMap.id (R := ℝ) (M := X) - K.comp A) v₀ = sigmaHalf (rOp 1 (sigmaNegHalf v₀)))
    (hpow : ∀ k : ℕ, ∀ w : X,
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (sigmaHalf (rOp 1 w)) =
        sigmaHalf (rOp (k + 1) w))
    (hrq : ∀ w : X, (∑ k ∈ Finset.range n, rOp (k + 1) w) = α • qOp n w) :
    threeDVarBiasTerm K A v₀ n =
      (α / (n : ℝ)) • sigmaHalf (qOp n (sigmaNegHalf v₀)) := by
  rw [threeDVarBiasTerm]
  simp_rw [hstep0, hpow]
  rw [← Finset.smul_sum, ← map_sum, hrq, map_smul, smul_smul, div_eq_inv_mul]

/-- Lemma 2.8 (variance identity, Equation (2.5)):
$$\bar{I}_n^{\mathrm{var}} =
  \frac{1}{n} \sum_{j=1}^n \Sigma^{1/2} q_{n - j + 1, \alpha}(B^* B) B^* \eta_j.$$ -/
theorem threeDVarVarTerm_eq_qFilter (K : Y →ₗ[ℝ] X) (A : X →ₗ[ℝ] Y)
    (sigmaHalf : X →ₗ[ℝ] X) (BAdj : Y →ₗ[ℝ] X)
    (rOp : ℕ → X →ₗ[ℝ] X) (qOp : ℕ → X →ₗ[ℝ] X)
    (α : ℝ) (hα : α ≠ 0) (η : ℕ → Y) (n : ℕ)
    (hK : ∀ y : Y, K y = (α⁻¹) • sigmaHalf (rOp 1 (BAdj y)))
    (hpow : ∀ k : ℕ, ∀ w : X,
      ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (sigmaHalf (rOp 1 w)) =
        sigmaHalf (rOp (k + 1) w))
    (hrq : ∀ m : ℕ, ∀ w : X, (∑ k ∈ Finset.range m, rOp (k + 1) w) = α • qOp m w) :
    threeDVarVarTerm K A η n =
      ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n,
        sigmaHalf (qOp (n - j) (BAdj (η (j + 1)))) := by
  rw [threeDVarVarTerm]
  have hterm :
      ∀ k ∈ Finset.range n,
        (((n - k : ℕ) : ℝ) / (n : ℝ)) •
          ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k) (K (iterateAvg η (n - k))) =
        ((n : ℝ)⁻¹) • (α⁻¹) •
          ∑ j ∈ Finset.range (n - k), sigmaHalf (rOp (k + 1) (BAdj (η (j + 1)))) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hnk : 1 ≤ n - k := by omega
    rw [div_eq_mul_inv, mul_comm, mul_smul,
      ← map_smul ((LinearMap.id (R := ℝ) (M := X) - K.comp A) ^ k),
      smul_comm ((n : ℝ)⁻¹), ← map_smul K,
      natCast_smul_iterateAvg η hnk, hK, map_smul, smul_smul, hpow,
      map_sum, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, mul_comm]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Finset.smul_sum]
  congr 1
  have hsigma1 :
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n - k), sigmaHalf (rOp (k + 1) (BAdj (η (j + 1)))) =
      ∑ p ∈ (Finset.range n).sigma (fun k ↦ Finset.range (n - k)),
        sigmaHalf (rOp (p.1 + 1) (BAdj (η (p.2 + 1)))) := by
    rw [Finset.sum_sigma]
  have hsigma2 :
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n - j), sigmaHalf (rOp (k + 1) (BAdj (η (j + 1)))) =
      ∑ q ∈ (Finset.range n).sigma (fun j ↦ Finset.range (n - j)),
        sigmaHalf (rOp (q.2 + 1) (BAdj (η (q.1 + 1)))) := by
    rw [Finset.sum_sigma]
  have hswap :
      ∑ p ∈ (Finset.range n).sigma (fun k ↦ Finset.range (n - k)),
        sigmaHalf (rOp (p.1 + 1) (BAdj (η (p.2 + 1)))) =
      ∑ q ∈ (Finset.range n).sigma (fun j ↦ Finset.range (n - j)),
        sigmaHalf (rOp (q.2 + 1) (BAdj (η (q.1 + 1)))) := by
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hk, hj⟩
      have hk' := Finset.mem_range.mp hk
      have hj' := Finset.mem_range.mp hj
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;>
        dsimp only at * <;> omega
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h_eq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h_eq ⊢
      exact ⟨h_eq.2, h_eq.1⟩
    · rintro ⟨a, b⟩ hq
      rcases Finset.mem_sigma.mp hq with ⟨hj, hk⟩
      have hj' := Finset.mem_range.mp hj
      have hk' := Finset.mem_range.mp hk
      refine ⟨⟨b, a⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, rfl⟩ <;>
        dsimp only at * <;> omega
    · intro _ _
      rfl
  rw [hsigma1, hswap, ← hsigma2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_sum, hrq, map_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]

end ThreeDVarAlgebra

/-! ### Kalman Filter Identities (Operator and Scalar Forms) -/

section KalmanAlgebra

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- General operator Kalman gain formula:
when $C_{n-1} A^* (A C_{n-1} A^* + \gamma^2 I)^{-1}$ satisfies the Woodbury push-through
relation $K_n (A C_{n-1} A^* + \gamma^2 I) = C_{n-1} A^*$, we have
$K_n = \gamma^{-2} C_n A^*$ where $C_n = (I - K_n A) C_{n-1}$. -/
theorem kalmanGainOp_eq_cov_mul_adjoint (A : X →L[ℝ] Y) (C_prev : X →L[ℝ] X)
    (K : Y →L[ℝ] X) (γ : ℝ)
    (hK_def : K.comp (A.comp (C_prev.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y) =
      C_prev.comp A.adjoint) :
    (γ ^ 2) • K = ((ContinuousLinearMap.id ℝ X - K.comp A).comp C_prev).comp A.adjoint := by
  ext y
  have h1 := DFunLike.congr_fun hK_def y
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, sub_apply] at h1 ⊢
  exact eq_sub_of_add_eq' h1

/-- Precision update identity for the operator Kalman filter:
if $C_n = (I - K_n A) C_{n-1}$ and $K_n = \gamma^{-2} C_n A^*$, then
$C_n P_{n-1} + \gamma^{-2} C_n A^* A = I$ whenever $C_{n-1} P_{n-1} = I$. -/
theorem kalmanPrecision_step (A : X →L[ℝ] Y) (C_prev C_next P_prev : X →L[ℝ] X)
    (K : Y →L[ℝ] X) (γ : ℝ)
    (hC_next : C_next = (ContinuousLinearMap.id ℝ X - K.comp A).comp C_prev)
    (hK : K = (γ ^ 2)⁻¹ • (C_next.comp A.adjoint))
    (hP : C_prev.comp P_prev = ContinuousLinearMap.id ℝ X) :
    C_next.comp (P_prev + (γ ^ 2)⁻¹ • (A.adjoint.comp A)) = ContinuousLinearMap.id ℝ X := by
  ext x
  have hCn := DFunLike.congr_fun hC_next (P_prev x)
  have hPx := DFunLike.congr_fun hP x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
    add_apply, smul_apply, map_add, map_smul, hK] at hCn hPx ⊢
  rw [hPx] at hCn
  linear_combination (norm := module) hCn

/-- Operator Kalman filter covariance sequence $C_n$ (Equation (1.3b)):
$C_{n+1} = (I - K_{n+1} A) C_n$. -/
@[expose] noncomputable def kalmanCovOp (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) : ℕ → (X →L[ℝ] X)
  | 0 => C₀
  | n + 1 =>
    let C := kalmanCovOp A C₀ γ n
    let K := (C.comp A.adjoint).comp
      (Ring.inverse (A.comp (C.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y))
    (ContinuousLinearMap.id ℝ X - K.comp A).comp C

/-- Operator Kalman filter gain sequence $K_{n+1} = C_n A^* (A C_n A^* + \gamma^2 I)^{-1}$
(Equation (1.3c)). -/
@[expose] noncomputable def kalmanGainOp (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) (n : ℕ) :
    Y →L[ℝ] X :=
  let C := kalmanCovOp A C₀ γ n
  (C.comp A.adjoint).comp
    (Ring.inverse (A.comp (C.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y))

/-- Operator Kalman filter mean sequence $m_n$ (Equation (1.3a)):
$m_{n+1} = K_{n+1} y_{n+1} + (I - K_{n+1} A) m_n$. -/
noncomputable def kalmanMeanOp (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) (m₀ : X) (y : ℕ → Y) :
    ℕ → X
  | 0 => m₀
  | n + 1 =>
    let K := kalmanGainOp A C₀ γ n
    K (y (n + 1)) + (ContinuousLinearMap.id ℝ X - K.comp A) (kalmanMeanOp A C₀ γ m₀ y n)

theorem kalmanCovOp_succ (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) (n : ℕ) :
    kalmanCovOp A C₀ γ (n + 1) =
      (ContinuousLinearMap.id ℝ X - (kalmanGainOp A C₀ γ n).comp A).comp
        (kalmanCovOp A C₀ γ n) := rfl

private lemma comp_ring_inverse_of_isUnit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : H →L[ℝ] H} (hS : IsUnit S) :
    S.comp (Ring.inverse S) = ContinuousLinearMap.id ℝ H ∧
      (Ring.inverse S).comp S = ContinuousLinearMap.id ℝ H := by
  rcases hS with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  exact ⟨Units.mul_inv u, Units.inv_mul u⟩

theorem kalmanGainOp_eq_cov_succ_mul_adjoint (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0) (n : ℕ)
    (hS : IsUnit (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) :
    kalmanGainOp A C₀ γ n = (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ (n + 1)).comp A.adjoint) := by
  have hK_def :
      (kalmanGainOp A C₀ γ n).comp
        (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y) =
      (kalmanCovOp A C₀ γ n).comp A.adjoint := by
    calc
      (kalmanGainOp A C₀ γ n).comp
          (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
            (γ ^ 2) • ContinuousLinearMap.id ℝ Y)
          = ((kalmanCovOp A C₀ γ n).comp A.adjoint).comp
              ((Ring.inverse (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
                (γ ^ 2) • ContinuousLinearMap.id ℝ Y)).comp
                (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
                  (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) := by
              simp only [kalmanGainOp, ContinuousLinearMap.comp_assoc]
      _ = ((kalmanCovOp A C₀ γ n).comp A.adjoint).comp (ContinuousLinearMap.id ℝ Y) := by
              rw [(comp_ring_inverse_of_isUnit hS).2]
      _ = (kalmanCovOp A C₀ γ n).comp A.adjoint := ContinuousLinearMap.comp_id _
  have h1 :=
    kalmanGainOp_eq_cov_mul_adjoint A (kalmanCovOp A C₀ γ n) (kalmanGainOp A C₀ γ n) γ hK_def
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  calc
    kalmanGainOp A C₀ γ n = (γ ^ 2)⁻¹ • ((γ ^ 2) • kalmanGainOp A C₀ γ n) := by
      rw [smul_smul, inv_mul_cancel₀ hγ2, one_smul]
    _ = (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ (n + 1)).comp A.adjoint) := by
      rw [h1, kalmanCovOp_succ]

private lemma kalmanCovOp_step_factor (A : X →L[ℝ] Y) (C : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0)
    (hS : IsUnit (A.comp (C.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) :
    let S : Y →L[ℝ] Y := A.comp (C.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y
    let K : Y →L[ℝ] X := (C.comp A.adjoint).comp (Ring.inverse S)
    let C' : X →L[ℝ] X := (ContinuousLinearMap.id ℝ X - K.comp A).comp C
    let V : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (γ ^ 2)⁻¹ • (A.adjoint.comp (A.comp C))
    let W : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X - A.adjoint.comp ((Ring.inverse S).comp (A.comp C))
    let Vtilde : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (γ ^ 2)⁻¹ • (C.comp (A.adjoint.comp A))
    let Wtilde : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - K.comp A
    V.comp W = ContinuousLinearMap.id ℝ X ∧ W.comp V = ContinuousLinearMap.id ℝ X ∧
      C' = C.comp W ∧ C'.comp V = C ∧
      Vtilde.comp Wtilde = ContinuousLinearMap.id ℝ X ∧
      Wtilde.comp Vtilde = ContinuousLinearMap.id ℝ X ∧
      C' = Wtilde.comp C ∧ Vtilde.comp C' = C := by
  intro S K C' V W Vtilde Wtilde
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hSS := comp_ring_inverse_of_isUnit hS
  have hVW : V.comp W = ContinuousLinearMap.id ℝ X := by
    ext x
    have hSSx := DFunLike.congr_fun hSS.1 (A (C x))
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hSSx
    simp only [V, W, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_sub]
    have hdiff : (γ ^ 2)⁻¹ • A (C x) -
        (γ ^ 2)⁻¹ • A (C (A.adjoint (Ring.inverse S (A (C x))))) = Ring.inverse S (A (C x)) := by
      have hsub : A (C x) - A (C (A.adjoint (Ring.inverse S (A (C x))))) =
          (γ ^ 2) • Ring.inverse S (A (C x)) := sub_eq_of_eq_add' hSSx.symm
      rw [← smul_sub, hsub, smul_smul, inv_mul_cancel₀ hγ2, one_smul]
    have hdiff' : (γ ^ 2)⁻¹ • A.adjoint (A (C x)) -
        (γ ^ 2)⁻¹ • A.adjoint (A (C (A.adjoint (Ring.inverse S (A (C x)))))) =
        A.adjoint (Ring.inverse S (A (C x))) := by
      simpa only [map_sub, map_smul] using congrArg (fun y : Y ↦ A.adjoint y) hdiff
    linear_combination (norm := module) hdiff'
  have hWV : W.comp V = ContinuousLinearMap.id ℝ X := by
    ext x
    have hSSx := DFunLike.congr_fun hSS.2 (A (C x))
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul] at hSSx
    simp only [V, W, ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul]
    have hdiff : Ring.inverse S (A (C x)) +
        (γ ^ 2)⁻¹ • Ring.inverse S (A (C (A.adjoint (A (C x))))) = (γ ^ 2)⁻¹ • A (C x) := by
      have h1 : (γ ^ 2) • Ring.inverse S (A (C x)) +
          Ring.inverse S (A (C (A.adjoint (A (C x))))) = A (C x) := by
        rw [add_comm]; exact hSSx
      have h2 := congrArg (fun z : Y ↦ (γ ^ 2)⁻¹ • z) h1
      simpa only [smul_add, smul_smul, inv_mul_cancel₀ hγ2, one_smul] using h2
    have hdiff' : A.adjoint (Ring.inverse S (A (C x))) +
        (γ ^ 2)⁻¹ • A.adjoint (Ring.inverse S (A (C (A.adjoint (A (C x)))))) =
        (γ ^ 2)⁻¹ • A.adjoint (A (C x)) := by
      simpa only [map_add, map_smul] using congrArg (fun y : Y ↦ A.adjoint y) hdiff
    linear_combination (norm := module) -hdiff'
  have hCW : C' = C.comp W := by
    ext x; simp only [C', K, W, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub]
  have hCV : C'.comp V = C := by
    rw [hCW, ContinuousLinearMap.comp_assoc, hWV, ContinuousLinearMap.comp_id]
  have hVtWt : Vtilde.comp Wtilde = ContinuousLinearMap.id ℝ X := by
    ext x
    have hSSx := DFunLike.congr_fun hSS.1 (A x)
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hSSx
    simp only [Vtilde, Wtilde, K, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_sub]
    have hdiff : (γ ^ 2)⁻¹ • A x - (γ ^ 2)⁻¹ • A (C (A.adjoint (Ring.inverse S (A x)))) =
        Ring.inverse S (A x) := by
      have hsub : A x - A (C (A.adjoint (Ring.inverse S (A x)))) =
          (γ ^ 2) • Ring.inverse S (A x) := sub_eq_of_eq_add' hSSx.symm
      rw [← smul_sub, hsub, smul_smul, inv_mul_cancel₀ hγ2, one_smul]
    have hdiff' : (γ ^ 2)⁻¹ • C (A.adjoint (A x)) -
        (γ ^ 2)⁻¹ • C (A.adjoint (A (C (A.adjoint (Ring.inverse S (A x)))))) =
        C (A.adjoint (Ring.inverse S (A x))) := by
      simpa only [map_sub, map_smul] using congrArg (fun y : Y ↦ C (A.adjoint y)) hdiff
    linear_combination (norm := module) hdiff'
  have hWtVt : Wtilde.comp Vtilde = ContinuousLinearMap.id ℝ X := by
    ext x
    have hSSx := DFunLike.congr_fun hSS.2 (A x)
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul] at hSSx
    simp only [Vtilde, Wtilde, K, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
    have hdiff : Ring.inverse S (A x) +
        (γ ^ 2)⁻¹ • Ring.inverse S (A (C (A.adjoint (A x)))) = (γ ^ 2)⁻¹ • A x := by
      have h1 : (γ ^ 2) • Ring.inverse S (A x) +
          Ring.inverse S (A (C (A.adjoint (A x)))) = A x := by
        rw [add_comm]; exact hSSx
      have h2 := congrArg (fun z : Y ↦ (γ ^ 2)⁻¹ • z) h1
      simpa only [smul_add, smul_smul, inv_mul_cancel₀ hγ2, one_smul] using h2
    have hdiff' : C (A.adjoint (Ring.inverse S (A x))) +
        (γ ^ 2)⁻¹ • C (A.adjoint (Ring.inverse S (A (C (A.adjoint (A x)))))) =
        (γ ^ 2)⁻¹ • C (A.adjoint (A x)) := by
      simpa only [map_add, map_smul] using congrArg (fun y : Y ↦ C (A.adjoint y)) hdiff
    linear_combination (norm := module) -hdiff'
  have hWtC : C' = Wtilde.comp C := rfl
  have hVtC : Vtilde.comp C' = C := by
    rw [hWtC, ← ContinuousLinearMap.comp_assoc, hVtWt, ContinuousLinearMap.id_comp]
  exact ⟨hVW, hWV, hCW, hCV, hVtWt, hWtVt, hWtC, hVtC⟩

private lemma isUnit_of_comp_eq_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T Tinv : H →L[ℝ] H} (h1 : T.comp Tinv = ContinuousLinearMap.id ℝ H)
    (h2 : Tinv.comp T = ContinuousLinearMap.id ℝ H) :
    IsUnit T ∧ Ring.inverse T = Tinv := by
  let u : (H →L[ℝ] H)ˣ := ⟨T, Tinv, h1, h2⟩
  exact ⟨⟨u, rfl⟩, by change Ring.inverse (u : H →L[ℝ] H) = Tinv; rw [Ring.inverse_unit]; rfl⟩

private lemma bijective_ring_inverse_of_isUnit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hT : IsUnit T) :
    Function.Bijective (⇑(Ring.inverse T)) := by
  have h2 := comp_ring_inverse_of_isUnit hT
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun x ↦ ⟨T x, ?_⟩⟩
  · have h1 : (T.comp (Ring.inverse T)) x₁ = (T.comp (Ring.inverse T)) x₂ := congrArg T hx
    simpa only [h2.1, ContinuousLinearMap.id_apply] using h1
  · exact DFunLike.congr_fun h2.2 x

/-- Push-through factorization for the operator Kalman filter covariance sequence without
assuming $C_0$ has a bounded inverse: for every $n \ge 0$, the operators
$U_n := I + \gamma^{-2} n A^* A C_0$ and $\widetilde{U}_n := I + \gamma^{-2} n C_0 A^* A$
are boundedly invertible and satisfy
$$C_n U_n = C_0, \qquad \widetilde{U}_n C_n = C_0.$$ -/
theorem kalmanCovOp_comp_one_add (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) (n : ℕ) :
    let U : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (n : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp (A.comp C₀)))
    let Utilde : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (n : ℝ) • ((γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A)))
    IsUnit U ∧ IsUnit Utilde ∧
      (kalmanCovOp A C₀ γ n).comp U = C₀ ∧
      Utilde.comp (kalmanCovOp A C₀ γ n) = C₀ ∧
      kalmanCovOp A C₀ γ n = C₀.comp (Ring.inverse U) ∧
      kalmanCovOp A C₀ γ n = (Ring.inverse Utilde).comp C₀ := by
  induction n with
  | zero =>
    dsimp only
    simp only [Nat.cast_zero, zero_smul, add_zero, kalmanCovOp]
    exact ⟨isUnit_one, isUnit_one, ContinuousLinearMap.comp_id _,
      ContinuousLinearMap.id_comp _,
      by rw [← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def,
        ContinuousLinearMap.comp_id],
      by rw [← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp]⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hUk, hUkt, hCU, hUtC, _, _⟩
    let U_k : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (k : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp (A.comp C₀)))
    let Utilde_k : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (k : ℝ) • ((γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A)))
    let U_next : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + ((k + 1 : ℕ) : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp (A.comp C₀)))
    let Utilde_next : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + ((k + 1 : ℕ) : ℝ) • ((γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A)))
    have hstep := kalmanCovOp_step_factor A (kalmanCovOp A C₀ γ k) γ hγ (hS k)
    dsimp only at hstep
    rcases hstep with ⟨hVW, hWV, _, hCV, hVtWt, hWtVt, _, hVtC⟩
    have hV_unit := (isUnit_of_comp_eq_id hVW hWV).1
    have hVt_unit := (isUnit_of_comp_eq_id hVtWt hWtVt).1
    let V : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (γ ^ 2)⁻¹ • (A.adjoint.comp (A.comp (kalmanCovOp A C₀ γ k)))
    let Vtilde : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ k).comp (A.adjoint.comp A))
    have hU_mul : V.comp U_k = U_next := by
      calc
        V.comp U_k = (ContinuousLinearMap.id ℝ X).comp U_k +
            (γ ^ 2)⁻¹ • (A.adjoint.comp (A.comp ((kalmanCovOp A C₀ γ k).comp U_k))) := by
          simp only [V, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
            ContinuousLinearMap.comp_assoc]
        _ = U_k + (γ ^ 2)⁻¹ • (A.adjoint.comp (A.comp C₀)) := by
          rw [ContinuousLinearMap.id_comp, hCU]
        _ = U_next := by
          simp only [U_k, U_next, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          abel_nf
    have hUt_mul : Utilde_k.comp Vtilde = Utilde_next := by
      calc
        Utilde_k.comp Vtilde = Utilde_k.comp (ContinuousLinearMap.id ℝ X) +
            (γ ^ 2)⁻¹ • ((Utilde_k.comp (kalmanCovOp A C₀ γ k)).comp (A.adjoint.comp A)) := by
          simp only [Vtilde, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
            ContinuousLinearMap.comp_assoc]
        _ = Utilde_k + (γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A)) := by
          rw [ContinuousLinearMap.comp_id, hUtC]
        _ = Utilde_next := by
          simp only [Utilde_k, Utilde_next, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          abel_nf
    have hU_next_unit : IsUnit U_next := hU_mul ▸ hV_unit.mul hUk
    have hUt_next_unit : IsUnit Utilde_next := hUt_mul ▸ hUkt.mul hVt_unit
    have hC_next_U : (kalmanCovOp A C₀ γ (k + 1)).comp U_next = C₀ := by
      rw [← hU_mul, ← ContinuousLinearMap.comp_assoc]
      have hCV' : (kalmanCovOp A C₀ γ (k + 1)).comp V = kalmanCovOp A C₀ γ k := by
        simpa only [kalmanCovOp_succ, kalmanGainOp] using hCV
      rw [hCV', hCU]
    have hUt_C_next : Utilde_next.comp (kalmanCovOp A C₀ γ (k + 1)) = C₀ := by
      rw [← hUt_mul, ContinuousLinearMap.comp_assoc]
      have hVtC' : Vtilde.comp (kalmanCovOp A C₀ γ (k + 1)) = kalmanCovOp A C₀ γ k := by
        simpa only [kalmanCovOp_succ, kalmanGainOp] using hVtC
      rw [hVtC', hUtC]
    have hC_next_eq1 : kalmanCovOp A C₀ γ (k + 1) = C₀.comp (Ring.inverse U_next) := by
      calc
        kalmanCovOp A C₀ γ (k + 1)
            = (kalmanCovOp A C₀ γ (k + 1)).comp (U_next.comp (Ring.inverse U_next)) := by
              rw [(comp_ring_inverse_of_isUnit hU_next_unit).1, ContinuousLinearMap.comp_id]
        _ = C₀.comp (Ring.inverse U_next) := by
              rw [← ContinuousLinearMap.comp_assoc, hC_next_U]
    have hC_next_eq2 : kalmanCovOp A C₀ γ (k + 1) = (Ring.inverse Utilde_next).comp C₀ := by
      calc
        kalmanCovOp A C₀ γ (k + 1)
            = ((Ring.inverse Utilde_next).comp Utilde_next).comp (kalmanCovOp A C₀ γ (k + 1)) := by
              rw [(comp_ring_inverse_of_isUnit hUt_next_unit).2, ContinuousLinearMap.id_comp]
        _ = (Ring.inverse Utilde_next).comp C₀ := by
              rw [ContinuousLinearMap.comp_assoc, hUt_C_next]
    exact ⟨hU_next_unit, hUt_next_unit, hC_next_U, hUt_C_next, hC_next_eq1, hC_next_eq2⟩

private lemma kalmanCovOp_inj_and_range (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0) (hC₀ : Function.Injective C₀)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) (n : ℕ) :
    Function.Injective (kalmanCovOp A C₀ γ n) ∧
      Set.range (kalmanCovOp A C₀ γ n) = Set.range C₀ := by
  let U : X →L[ℝ] X :=
    ContinuousLinearMap.id ℝ X + (n : ℝ) • ((γ ^ 2)⁻¹ • (A.adjoint.comp (A.comp C₀)))
  have hfac := kalmanCovOp_comp_one_add A C₀ γ hγ hS n
  dsimp only at hfac
  rcases hfac with ⟨hUn, _, _, _, hCeq, _⟩
  have hUinv_bij := bijective_ring_inverse_of_isUnit hUn
  refine ⟨?_, ?_⟩
  · rw [hCeq]
    exact hC₀.comp hUinv_bij.injective
  · rw [hCeq]
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨Ring.inverse U x, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨x, hx⟩ := hUinv_bij.surjective w
      exact ⟨x, by rw [ContinuousLinearMap.comp_apply, hx]⟩

/-- **Lemma 2.4 (precision identities)**:
for any injective prior covariance operator $C_0 : X \toL[\mathbb{R}] X$ (whose inverse $C_0^{-1}$
on $\mathrm{Ran}(C_0)$ may be unbounded), every Kalman covariance $C_n$ is injective with
$\mathrm{Dom}(C_n^{-1}) = \mathrm{Ran}(C_n) = \mathrm{Ran}(C_0) = \mathrm{Dom}(C_0^{-1})$, and on
this common domain $\mathrm{Ran}(C_0)$,
$$C_{n+1}^{-1} = C_n^{-1} + \gamma^{-2} A^* A, \qquad
  C_n^{-1} = C_0^{-1} + \gamma^{-2} n A^* A.$$ -/
theorem kalmanCovOp_precision_eq (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0) (hC₀ : Function.Injective C₀)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) (n : ℕ) :
    Function.Injective (kalmanCovOp A C₀ γ n) ∧
      Set.range (kalmanCovOp A C₀ γ n) = Set.range C₀ ∧
      (∀ y ∈ Set.range C₀,
        Function.invFun (kalmanCovOp A C₀ γ n) y =
          Function.invFun C₀ y + (n : ℝ) • ((γ ^ 2)⁻¹ • A.adjoint (A y))) ∧
      (∀ y ∈ Set.range C₀,
        Function.invFun (kalmanCovOp A C₀ γ (n + 1)) y =
          Function.invFun (kalmanCovOp A C₀ γ n) y + (γ ^ 2)⁻¹ • A.adjoint (A y)) := by
  have ⟨hCn_inj, hCn_range⟩ := kalmanCovOp_inj_and_range A C₀ γ hγ hC₀ hS n
  have ⟨hCnext_inj, hCnext_range⟩ := kalmanCovOp_inj_and_range A C₀ γ hγ hC₀ hS (n + 1)
  have hprec_n : ∀ y ∈ Set.range C₀,
      Function.invFun (kalmanCovOp A C₀ γ n) y =
        Function.invFun C₀ y + (n : ℝ) • ((γ ^ 2)⁻¹ • A.adjoint (A y)) := by
    intro y hy
    rcases (hCn_range ▸ hy : y ∈ Set.range (kalmanCovOp A C₀ γ n)) with ⟨x, rfl⟩
    have hfac := kalmanCovOp_comp_one_add A C₀ γ hγ hS n
    dsimp only at hfac
    have hUtCx := DFunLike.congr_fun hfac.2.2.2.1 x
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hUtCx
    have h2 : C₀ (x - (n : ℝ) • ((γ ^ 2)⁻¹ • A.adjoint (A (kalmanCovOp A C₀ γ n x)))) =
        kalmanCovOp A C₀ γ n x := by
      rw [map_sub, map_smul, map_smul]
      exact sub_eq_of_eq_add hUtCx.symm
    rw [Function.leftInverse_invFun hCn_inj x]
    have hleft0 : Function.invFun C₀ (kalmanCovOp A C₀ γ n x) =
        x - (n : ℝ) • ((γ ^ 2)⁻¹ • A.adjoint (A (kalmanCovOp A C₀ γ n x))) := by
      have hinv := Function.leftInverse_invFun hC₀
        (x - (n : ℝ) • ((γ ^ 2)⁻¹ • A.adjoint (A (kalmanCovOp A C₀ γ n x))))
      rw [h2] at hinv
      exact hinv
    rw [hleft0]
    abel
  have hprec_step : ∀ y ∈ Set.range C₀,
      Function.invFun (kalmanCovOp A C₀ γ (n + 1)) y =
        Function.invFun (kalmanCovOp A C₀ γ n) y + (γ ^ 2)⁻¹ • A.adjoint (A y) := by
    intro y hy
    rcases (hCnext_range ▸ hy : y ∈ Set.range (kalmanCovOp A C₀ γ (n + 1))) with ⟨x, rfl⟩
    have hstep := kalmanCovOp_step_factor A (kalmanCovOp A C₀ γ n) γ hγ (hS n)
    dsimp only at hstep
    have hVtC : (ContinuousLinearMap.id ℝ X +
        (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ n).comp (A.adjoint.comp A))).comp
        (kalmanCovOp A C₀ γ (n + 1)) = kalmanCovOp A C₀ γ n := by
      simpa only [kalmanCovOp_succ, kalmanGainOp] using hstep.2.2.2.2.2.2.2
    have hVtCx := DFunLike.congr_fun hVtC x
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hVtCx
    have hCnx : kalmanCovOp A C₀ γ n
        (x - (γ ^ 2)⁻¹ • A.adjoint (A (kalmanCovOp A C₀ γ (n + 1) x))) =
        kalmanCovOp A C₀ γ (n + 1) x := by
      rw [map_sub, map_smul]
      exact sub_eq_of_eq_add hVtCx.symm
    rw [Function.leftInverse_invFun hCnext_inj x]
    have hleftn : Function.invFun (kalmanCovOp A C₀ γ n) (kalmanCovOp A C₀ γ (n + 1) x) =
        x - (γ ^ 2)⁻¹ • A.adjoint (A (kalmanCovOp A C₀ γ (n + 1) x)) := by
      have hinv := Function.leftInverse_invFun hCn_inj
        (x - (γ ^ 2)⁻¹ • A.adjoint (A (kalmanCovOp A C₀ γ (n + 1) x)))
      rw [hCnx] at hinv
      exact hinv
    rw [hleftn]
    abel
  exact ⟨hCn_inj, hCn_range, hprec_n, hprec_step⟩

private lemma kalmanPrecision_solve_eq (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0) (hC₀ : Function.Injective C₀)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) (n : ℕ) (z : X) :
    let v : X := (γ ^ 2)⁻¹ • (kalmanCovOp A C₀ γ n) z
    v ∈ Set.range C₀ ∧
      γ ^ 2 • Function.invFun C₀ v + (n : ℝ) • A.adjoint (A v) = z ∧
      ∀ w ∈ Set.range C₀,
        γ ^ 2 • Function.invFun C₀ w + (n : ℝ) • A.adjoint (A w) = z → w = v := by
  intro v
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  rcases kalmanCovOp_precision_eq A C₀ γ hγ hC₀ hS n with ⟨hCn_inj, hCn_range, hprec_n, _⟩
  have hv_mem : v ∈ Set.range C₀ := hCn_range ▸ ⟨(γ ^ 2)⁻¹ • z, by simp only [v, map_smul]⟩
  have hv_inv : Function.invFun (kalmanCovOp A C₀ γ n) v = (γ ^ 2)⁻¹ • z := by
    have hv' : v = kalmanCovOp A C₀ γ n ((γ ^ 2)⁻¹ • z) := by simp only [v, map_smul]
    rw [hv']; exact Function.leftInverse_invFun hCn_inj _
  have hv_eq : γ ^ 2 • Function.invFun C₀ v + (n : ℝ) • A.adjoint (A v) = z := by
    have hpn := hprec_n v hv_mem
    rw [hv_inv] at hpn
    have h0 := eq_sub_of_add_eq hpn.symm
    have hsc : γ ^ 2 * (n : ℝ) * (γ ^ 2)⁻¹ = (n : ℝ) := by field_simp [hγ2]
    rw [h0, smul_sub, smul_smul, mul_inv_cancel₀ hγ2, one_smul, smul_smul, smul_smul, hsc,
      sub_add_cancel]
  have hv_uniq : ∀ w ∈ Set.range C₀,
      γ ^ 2 • Function.invFun C₀ w + (n : ℝ) • A.adjoint (A w) = z → w = v := by
    intro w hw hweq
    have hCn_w : Function.invFun (kalmanCovOp A C₀ γ n) w = (γ ^ 2)⁻¹ • z := by
      have hsc1 : (n : ℝ) * (γ ^ 2)⁻¹ = (γ ^ 2)⁻¹ * (n : ℝ) := mul_comm _ _
      rw [hprec_n w hw, ← hweq, smul_add, smul_smul (γ ^ 2)⁻¹, inv_mul_cancel₀ hγ2, one_smul,
        smul_smul (γ ^ 2)⁻¹, smul_smul (n : ℝ), hsc1]
    have hw' : w ∈ Set.range (kalmanCovOp A C₀ γ n) := hCn_range ▸ hw
    have hrec_w : kalmanCovOp A C₀ γ n (Function.invFun (kalmanCovOp A C₀ γ n) w) = w :=
      Function.invFun_eq hw'
    rw [← hrec_w, hCn_w, map_smul]
  exact ⟨hv_mem, hv_eq, hv_uniq⟩

/-- **Lemma 2.4 (Kalman gain identities)**:
for any injective prior covariance $C_0 : X \toL[\mathbb{R}] X$ (whose inverse $C_0^{-1}$ on
$\mathrm{Ran}(C_0)$ may be unbounded) and every $n \ge 0$, $K_{n+1} y$ lies in
$\mathrm{Ran}(C_n) = \mathrm{Ran}(C_0)$ for all $y \in Y$ and satisfies
$$K_{n+1} = (\gamma^2 C_n^{-1} + A^* A)^{-1} A^*
  = (\gamma^2 C_0^{-1} + (n + 1) A^* A)^{-1} A^*
  = \gamma^{-2} C_{n+1} A^*,$$
meaning $K_{n+1} y$ is the unique vector in $\mathrm{Ran}(C_n) = \mathrm{Ran}(C_0)$ solving
$(\gamma^2 C_n^{-1} + A^* A) v = A^* y$ and $(\gamma^2 C_0^{-1} + (n + 1) A^* A) v = A^* y$. -/
theorem kalmanGainOp_eq_inv_mul_adjoint (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0) (hC₀ : Function.Injective C₀)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) (n : ℕ) :
    let C_n : X →L[ℝ] X := kalmanCovOp A C₀ γ n
    let K : Y →L[ℝ] X := kalmanGainOp A C₀ γ n
    (∀ y : Y, K y ∈ Set.range C_n ∧ K y ∈ Set.range C₀) ∧
      (∀ y : Y, γ ^ 2 • Function.invFun C_n (K y) + A.adjoint (A (K y)) = A.adjoint y) ∧
      (∀ y : Y, ∀ v ∈ Set.range C_n,
        γ ^ 2 • Function.invFun C_n v + A.adjoint (A v) = A.adjoint y → v = K y) ∧
      (∀ y : Y, γ ^ 2 • Function.invFun C₀ (K y) +
        ((n + 1 : ℕ) : ℝ) • A.adjoint (A (K y)) = A.adjoint y) ∧
      (∀ y : Y, ∀ v ∈ Set.range C₀,
        γ ^ 2 • Function.invFun C₀ v + ((n + 1 : ℕ) : ℝ) • A.adjoint (A v) = A.adjoint y →
          v = K y) ∧
      K = (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ (n + 1)).comp A.adjoint) := by
  intro C_n K
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hK_cov := kalmanGainOp_eq_cov_succ_mul_adjoint A C₀ γ hγ n (hS n)
  rcases kalmanCovOp_precision_eq A C₀ γ hγ hC₀ hS n with ⟨_, hCn_range, _, hprec_step⟩
  have hsolve := fun y : Y ↦ kalmanPrecision_solve_eq A C₀ γ hγ hC₀ hS (n + 1) (A.adjoint y)
  have hK_app : ∀ y : Y, K y = (γ ^ 2)⁻¹ • (kalmanCovOp A C₀ γ (n + 1)) (A.adjoint y) := by
    intro y; change kalmanGainOp A C₀ γ n y = _; rw [hK_cov]; rfl
  refine ⟨fun y ↦ ⟨hCn_range ▸ hK_app y ▸ (hsolve y).1, hK_app y ▸ (hsolve y).1⟩,
    ?_, ?_, fun y ↦ hK_app y ▸ (hsolve y).2.1,
    fun y v hv hveq ↦ hK_app y ▸ (hsolve y).2.2 v hv hveq, hK_cov⟩
  · intro y
    have hKy0 : K y ∈ Set.range C₀ := hK_app y ▸ (hsolve y).1
    have hstep := hprec_step (K y) hKy0
    have hK_next :
        Function.invFun (kalmanCovOp A C₀ γ (n + 1)) (K y) = (γ ^ 2)⁻¹ • A.adjoint y := by
      have h1 : K y = kalmanCovOp A C₀ γ (n + 1) ((γ ^ 2)⁻¹ • A.adjoint y) := by
        rw [hK_app, map_smul]
      rw [h1]
      exact Function.leftInverse_invFun
        (kalmanCovOp_precision_eq A C₀ γ hγ hC₀ hS (n + 1)).1 _
    rw [hK_next] at hstep
    have h2 := eq_sub_of_add_eq hstep.symm
    rw [h2, smul_sub, smul_smul, mul_inv_cancel₀ hγ2, one_smul, smul_smul, mul_inv_cancel₀ hγ2,
      one_smul, sub_add_cancel]
  · intro y v hv hveq
    have hv0 : v ∈ Set.range C₀ := hCn_range ▸ hv
    have hstep := hprec_step v hv0
    have hprec_next := (kalmanCovOp_precision_eq A C₀ γ hγ hC₀ hS (n + 1)).2.2.1 v hv0
    have h1 : Function.invFun (kalmanCovOp A C₀ γ (n + 1)) v = (γ ^ 2)⁻¹ • A.adjoint y := by
      rw [hstep, ← hveq, smul_add, smul_smul, inv_mul_cancel₀ hγ2, one_smul]
    rw [h1] at hprec_next
    have h3 := eq_sub_of_add_eq hprec_next.symm
    have hsc : γ ^ 2 * ((n + 1 : ℕ) : ℝ) * (γ ^ 2)⁻¹ = ((n + 1 : ℕ) : ℝ) := by field_simp [hγ2]
    have hv_eq0 : γ ^ 2 • Function.invFun C₀ v +
        ((n + 1 : ℕ) : ℝ) • A.adjoint (A v) = A.adjoint y := by
      rw [h3, smul_sub, smul_smul, mul_inv_cancel₀ hγ2, one_smul, smul_smul, smul_smul, hsc,
        sub_add_cancel]
    exact hK_app y ▸ (hsolve y).2.2 v hv0 hv_eq0

/-- General bounded-operator batch identity for the operator Kalman filter mean $m_n$ without
requiring $m_0 \in \mathrm{Ran}(C_0)$ or injectivity of $C_0$:
$$(I + \gamma^{-2} n C_0 A^* A) m_n = \gamma^{-2} n C_0 A^* \bar{y}_n + m_0,$$
and hence
$$m_n = \gamma^{-2} n C_n A^* \bar{y}_n + (I + \gamma^{-2} n C_0 A^* A)^{-1} m_0.$$ -/
theorem kalmanMeanOp_eq_general (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) (m₀ : X) (y : ℕ → Y)
    (hγ : γ ≠ 0)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) (n : ℕ) :
    let Utilde : X →L[ℝ] X :=
      ContinuousLinearMap.id ℝ X + (n : ℝ) • ((γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A)))
    Utilde (kalmanMeanOp A C₀ γ m₀ y n) =
      (n : ℝ) • ((γ ^ 2)⁻¹ • C₀ (A.adjoint (iterateAvg y n))) + m₀ ∧
      kalmanMeanOp A C₀ γ m₀ y n =
        ((γ ^ 2)⁻¹ * (n : ℝ)) • (kalmanCovOp A C₀ γ n) (A.adjoint (iterateAvg y n)) +
          (Ring.inverse Utilde) m₀ := by
  intro Utilde
  have hscaled :
      ∀ k : ℕ,
        (ContinuousLinearMap.id ℝ X + (k : ℝ) • ((γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A))))
          (kalmanMeanOp A C₀ γ m₀ y k) =
          (k : ℝ) • ((γ ^ 2)⁻¹ • C₀ (A.adjoint (iterateAvg y k))) + m₀ := by
    intro k
    induction k with
    | zero => simp [kalmanMeanOp]
    | succ r ihr =>
      let Utilde_r : X →L[ℝ] X :=
        ContinuousLinearMap.id ℝ X + (r : ℝ) • ((γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A)))
      let Utilde_succ : X →L[ℝ] X :=
        ContinuousLinearMap.id ℝ X +
          ((r + 1 : ℕ) : ℝ) • ((γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A)))
      let Vtilde_r : X →L[ℝ] X :=
        ContinuousLinearMap.id ℝ X +
          (γ ^ 2)⁻¹ • ((kalmanCovOp A C₀ γ r).comp (A.adjoint.comp A))
      have hUtC_r : Utilde_r.comp (kalmanCovOp A C₀ γ r) = C₀ :=
        (kalmanCovOp_comp_one_add A C₀ γ hγ hS r).2.2.2.1
      have hstep := kalmanCovOp_step_factor A (kalmanCovOp A C₀ γ r) γ hγ (hS r)
      dsimp only at hstep
      have hVtWt : Vtilde_r.comp
          (ContinuousLinearMap.id ℝ X - (kalmanGainOp A C₀ γ r).comp A) =
          ContinuousLinearMap.id ℝ X := hstep.2.2.2.2.1
      have hVtC_succ : Vtilde_r.comp (kalmanCovOp A C₀ γ (r + 1)) = kalmanCovOp A C₀ γ r := by
        simpa only [kalmanCovOp_succ, kalmanGainOp] using hstep.2.2.2.2.2.2.2
      have hUt_mul : Utilde_r.comp Vtilde_r = Utilde_succ := by
        calc
          Utilde_r.comp Vtilde_r = Utilde_r.comp (ContinuousLinearMap.id ℝ X) +
              (γ ^ 2)⁻¹ • ((Utilde_r.comp (kalmanCovOp A C₀ γ r)).comp (A.adjoint.comp A)) := by
            simp only [Vtilde_r, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
              ContinuousLinearMap.comp_assoc]
          _ = Utilde_r + (γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A)) := by
            rw [ContinuousLinearMap.comp_id, hUtC_r]
          _ = Utilde_succ := by
            simp only [Utilde_r, Utilde_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            abel_nf
      have hK_r := kalmanGainOp_eq_cov_succ_mul_adjoint A C₀ γ hγ r (hS r)
      change Utilde_succ (kalmanMeanOp A C₀ γ m₀ y (r + 1)) = _
      rw [← hUt_mul, ContinuousLinearMap.comp_apply, kalmanMeanOp, map_add]
      have hterm1 :
          Vtilde_r ((kalmanGainOp A C₀ γ r) (y (r + 1))) =
            (γ ^ 2)⁻¹ • (kalmanCovOp A C₀ γ r) (A.adjoint (y (r + 1))) := by
        rw [hK_r]
        have h1 := DFunLike.congr_fun hVtC_succ (A.adjoint (y (r + 1)))
        simpa only [smul_apply, ContinuousLinearMap.comp_apply, map_smul] using
          congrArg (fun x : X ↦ (γ ^ 2)⁻¹ • x) h1
      have hterm2 :
          Vtilde_r ((ContinuousLinearMap.id ℝ X - (kalmanGainOp A C₀ γ r).comp A)
            (kalmanMeanOp A C₀ γ m₀ y r)) = kalmanMeanOp A C₀ γ m₀ y r :=
        DFunLike.congr_fun hVtWt (kalmanMeanOp A C₀ γ m₀ y r)
      have hterm1' :
          Utilde_r ((γ ^ 2)⁻¹ • (kalmanCovOp A C₀ γ r) (A.adjoint (y (r + 1)))) =
            (γ ^ 2)⁻¹ • C₀ (A.adjoint (y (r + 1))) := by
        have h1 := DFunLike.congr_fun hUtC_r (A.adjoint (y (r + 1)))
        simpa only [ContinuousLinearMap.comp_apply, map_smul] using
          congrArg (fun x : X ↦ (γ ^ 2)⁻¹ • x) h1
      rw [hterm1, hterm2, map_add, hterm1', ihr, ← add_assoc]
      congr 1
      have hy_avg : y (r + 1) + (r : ℝ) • iterateAvg y r =
          ((r + 1 : ℕ) : ℝ) • iterateAvg y (r + 1) := by
        rw [natCast_smul_iterateAvg y (Nat.succ_pos r), Finset.sum_range_succ, add_comm]
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp
        · rw [natCast_smul_iterateAvg y hr]
      calc
        (γ ^ 2)⁻¹ • C₀ (A.adjoint (y (r + 1))) +
            (r : ℝ) • ((γ ^ 2)⁻¹ • C₀ (A.adjoint (iterateAvg y r)))
            = (γ ^ 2)⁻¹ • C₀ (A.adjoint (y (r + 1) + (r : ℝ) • iterateAvg y r)) := by
              simp only [map_add, map_smul, smul_add, smul_comm (r : ℝ) (γ ^ 2)⁻¹]
        _ = ((r + 1 : ℕ) : ℝ) • ((γ ^ 2)⁻¹ • C₀ (A.adjoint (iterateAvg y (r + 1)))) := by
              rw [hy_avg, map_smul, map_smul, smul_comm]
  have hmain := hscaled n
  have hfac := kalmanCovOp_comp_one_add A C₀ γ hγ hS n
  dsimp only at hfac
  rcases hfac with ⟨_, hUt_unit, _, _, _, hCeq2⟩
  have hsol : kalmanMeanOp A C₀ γ m₀ y n =
      ((γ ^ 2)⁻¹ * (n : ℝ)) • (kalmanCovOp A C₀ γ n) (A.adjoint (iterateAvg y n)) +
        (Ring.inverse Utilde) m₀ := by
    calc
      kalmanMeanOp A C₀ γ m₀ y n
          = ((Ring.inverse Utilde).comp Utilde) (kalmanMeanOp A C₀ γ m₀ y n) := by
            rw [(comp_ring_inverse_of_isUnit hUt_unit).2, ContinuousLinearMap.id_apply]
      _ = (Ring.inverse Utilde)
            ((n : ℝ) • ((γ ^ 2)⁻¹ • C₀ (A.adjoint (iterateAvg y n))) + m₀) := by rw [← hmain]; rfl
      _ = ((γ ^ 2)⁻¹ * (n : ℝ)) • (kalmanCovOp A C₀ γ n) (A.adjoint (iterateAvg y n)) +
            (Ring.inverse Utilde) m₀ := by
          simp only [map_add, map_smul]
          have h1 := congrArg (fun L : X →L[ℝ] X ↦ L (A.adjoint (iterateAvg y n))) hCeq2
          simp only [ContinuousLinearMap.comp_apply] at h1
          rw [← h1, smul_smul, mul_comm (n : ℝ)]
  exact ⟨hmain, hsol⟩

/-- **Lemma 2.4 (batch mean identity)**:
for any injective prior covariance $C_0 : X \toL[\mathbb{R}] X$ (whose inverse $C_0^{-1}$ on
$\mathrm{Ran}(C_0)$ may be unbounded), every $m_0 \in \mathrm{Ran}(C_0) = \mathrm{Dom}(C_0^{-1})$,
and every $n \ge 1$, the $n$-th operator Kalman filter mean $m_n$ belongs to $\mathrm{Ran}(C_0)$ and
satisfies
$$m_n = (\gamma^2 n^{-1} C_0^{-1} + A^* A)^{-1}(A^* \bar{y}_n + \gamma^2 n^{-1} C_0^{-1} m_0),$$
meaning $m_n$ is the unique vector in $\mathrm{Ran}(C_0)$ solving
$(\gamma^2 n^{-1} C_0^{-1} + A^* A) v = A^* \bar{y}_n + \gamma^2 n^{-1} C_0^{-1} m_0$,
explicitly given by $\gamma^{-2} n C_n (A^* \bar{y}_n + \gamma^2 n^{-1} C_0^{-1} m_0)$. -/
theorem kalmanMeanOp_eq (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ) (m₀ : X) (y : ℕ → Y)
    (hγ : γ ≠ 0) (hC₀ : Function.Injective C₀) (hm₀ : m₀ ∈ Set.range C₀)
    (hS : ∀ k : ℕ, IsUnit (A.comp ((kalmanCovOp A C₀ γ k).comp A.adjoint) +
      (γ ^ 2) • ContinuousLinearMap.id ℝ Y)) {n : ℕ} (hn : 1 ≤ n) :
    kalmanMeanOp A C₀ γ m₀ y n ∈ Set.range C₀ ∧
      (γ ^ 2 * (n : ℝ)⁻¹) • Function.invFun C₀ (kalmanMeanOp A C₀ γ m₀ y n) +
        A.adjoint (A (kalmanMeanOp A C₀ γ m₀ y n)) =
        A.adjoint (iterateAvg y n) + (γ ^ 2 * (n : ℝ)⁻¹) • Function.invFun C₀ m₀ ∧
      (∀ v ∈ Set.range C₀,
        (γ ^ 2 * (n : ℝ)⁻¹) • Function.invFun C₀ v + A.adjoint (A v) =
          A.adjoint (iterateAvg y n) + (γ ^ 2 * (n : ℝ)⁻¹) • Function.invFun C₀ m₀ →
          v = kalmanMeanOp A C₀ γ m₀ y n) ∧
      kalmanMeanOp A C₀ γ m₀ y n =
        ((γ ^ 2)⁻¹ * (n : ℝ)) • (kalmanCovOp A C₀ γ n)
          (A.adjoint (iterateAvg y n) + (γ ^ 2 * (n : ℝ)⁻¹) • Function.invFun C₀ m₀) := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne'
  have hgen := (kalmanMeanOp_eq_general A C₀ γ m₀ y hγ hS n).2
  have hCeq2 := (kalmanCovOp_comp_one_add A C₀ γ hγ hS n).2.2.2.2.2
  let w₀ : X := Function.invFun C₀ m₀
  have hm₀_eq : C₀ w₀ = m₀ := Function.invFun_eq hm₀
  have hUinv_m₀ :
      (Ring.inverse (ContinuousLinearMap.id ℝ X +
        (n : ℝ) • ((γ ^ 2)⁻¹ • (C₀.comp (A.adjoint.comp A))))) m₀ =
        (kalmanCovOp A C₀ γ n) w₀ := by
    rw [← hm₀_eq, hCeq2, ContinuousLinearMap.comp_apply]
  have hmean_eq :
      kalmanMeanOp A C₀ γ m₀ y n =
        ((γ ^ 2)⁻¹ * (n : ℝ)) • (kalmanCovOp A C₀ γ n)
          (A.adjoint (iterateAvg y n) + (γ ^ 2 * (n : ℝ)⁻¹) • w₀) := by
    rw [hgen, hUinv_m₀, map_add, map_smul, smul_add, smul_smul]
    congr 1
    have hsc : ((γ ^ 2)⁻¹ * (n : ℝ)) * (γ ^ 2 * (n : ℝ)⁻¹) = 1 := by
      field_simp [hγ2, hn_ne]
    rw [hsc, one_smul]
  let z : X := (n : ℝ) • (A.adjoint (iterateAvg y n) + (γ ^ 2 * (n : ℝ)⁻¹) • w₀)
  have hsolve := kalmanPrecision_solve_eq A C₀ γ hγ hC₀ hS n z
  have hmean_v : kalmanMeanOp A C₀ γ m₀ y n = (γ ^ 2)⁻¹ • (kalmanCovOp A C₀ γ n) z := by
    rw [hmean_eq]
    change _ = (γ ^ 2)⁻¹ • (kalmanCovOp A C₀ γ n)
      ((n : ℝ) • (A.adjoint (iterateAvg y n) + (γ ^ 2 * (n : ℝ)⁻¹) • w₀))
    rw [map_smul, smul_smul, mul_comm (γ ^ 2)⁻¹ (n : ℝ)]
  have hscale_eq :
      ∀ v : X,
        (γ ^ 2 * (n : ℝ)⁻¹) • Function.invFun C₀ v + A.adjoint (A v) =
          A.adjoint (iterateAvg y n) + (γ ^ 2 * (n : ℝ)⁻¹) • w₀ ↔
        γ ^ 2 • Function.invFun C₀ v + (n : ℝ) • A.adjoint (A v) = z := by
    intro v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h1 := congrArg (fun u : X ↦ (n : ℝ) • u) hv
      change γ ^ 2 • Function.invFun C₀ v + (n : ℝ) • A.adjoint (A v) =
        (n : ℝ) • (A.adjoint (iterateAvg y n) + (γ ^ 2 * (n : ℝ)⁻¹) • w₀)
      simpa only [smul_add, smul_smul, mul_comm (n : ℝ), mul_assoc, inv_mul_cancel₀ hn_ne,
        mul_one] using h1
    · have h1 := congrArg (fun u : X ↦ (n : ℝ)⁻¹ • u) hv
      dsimp only [z] at h1
      have hsc1 : (n : ℝ)⁻¹ * γ ^ 2 = γ ^ 2 * (n : ℝ)⁻¹ := mul_comm _ _
      have hsc2 : (n : ℝ)⁻¹ * ((n : ℝ) * (γ ^ 2 * (n : ℝ)⁻¹)) = γ ^ 2 * (n : ℝ)⁻¹ := by
        field_simp [hn_ne]
      simpa only [smul_add, smul_smul, hsc1, inv_mul_cancel₀ hn_ne, one_smul, hsc2] using h1
  exact ⟨hmean_v ▸ hsolve.1, (hscale_eq _).2 (hmean_v ▸ hsolve.2.1),
    fun v hv hveq ↦ hmean_v ▸ hsolve.2.2 v hv ((hscale_eq v).1 hveq), hmean_eq⟩

private lemma isSelfAdjoint_ring_inverse_of_isUnit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsUnit S) (hsa : IsSelfAdjoint S) :
    IsSelfAdjoint (Ring.inverse S) := by
  have hcomp := comp_ring_inverse_of_isUnit hS
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  let T := Ring.inverse S
  change ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ
  have hx : S (T x) = x := DFunLike.congr_fun hcomp.1 x
  have hy : S (T y) = y := DFunLike.congr_fun hcomp.1 y
  calc
    ⟪T x, y⟫_ℝ = ⟪T x, S (T y)⟫_ℝ := by rw [hy]
    _ = ⟪S (T x), T y⟫_ℝ :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) (T x) (T y)).symm
    _ = ⟪x, T y⟫_ℝ := by rw [hx]

private lemma isUnit_of_coercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : H →L[ℝ] H}
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ y : H, c * ‖y‖ ^ 2 ≤ ⟪S y, y⟫_ℝ) :
    IsUnit S := by
  have hbound : ∀ y : H, c * ‖y‖ ≤ ‖S y‖ := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have h1 : c * ‖y‖ * ‖y‖ ≤ ‖S y‖ * ‖y‖ := by
        calc
          c * ‖y‖ * ‖y‖ = c * ‖y‖ ^ 2 := by ring
          _ ≤ ⟪S y, y⟫_ℝ := hcoerc y
          _ ≤ ‖S y‖ * ‖y‖ := real_inner_le_norm (S y) y
      exact le_of_mul_le_mul_right h1 hy_pos
  have hanti : AntilipschitzWith (NNReal.mk c⁻¹ (by positivity)) S := by
    intro y₁ y₂
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hle : ‖y₁ - y₂‖ ≤ c⁻¹ * ‖S y₁ - S y₂‖ := by
      rw [← map_sub S y₁ y₂]
      calc
        ‖y₁ - y₂‖ = c⁻¹ * (c * ‖y₁ - y₂‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * ‖S (y₁ - y₂)‖ :=
          mul_le_mul_of_nonneg_left (hbound (y₁ - y₂)) (inv_nonneg.mpr hc.le)
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ‖y₁ - y₂‖ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal ‖S y₁ - S y₂‖
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    exact ENNReal.ofReal_le_ofReal hle
  have hinj : Function.Injective S := hanti.injective
  let K : Submodule ℝ H := LinearMap.range (S : H →ₗ[ℝ] H)
  have hK_closed : IsClosed (K : Set H) := hanti.isClosed_range S.uniformContinuous
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hinner : ⟪S z, z⟫_ℝ = 0 := hz (S z) ⟨z, rfl⟩
    have hmul0 : c * ‖z‖ ^ 2 = 0 := le_antisymm (hinner ▸ hcoerc z) (by positivity)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left hc.ne'))
  have hK_top : K = ⊤ := K.orthogonal_eq_bot_iff.mp hK_orth
  let e := ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hinj) hK_top
  exact (isUnit_of_comp_eq_id (Tinv := (e.symm : H →L[ℝ] H))
    (by ext y; exact e.apply_symm_apply y) (by ext y; exact e.symm_apply_apply y)).1

/-- Under the standing positivity assumptions of `Assumption 1` ($C_0$ self-adjoint and positive
semidefinite, $\gamma \ne 0$), every operator Kalman covariance $C_n$ remains self-adjoint and
positive semidefinite, and the innovation operator $A C_n A^* + \gamma^2 I$ is automatically
boundedly invertible (`IsUnit`) at every step $n \ge 0$. -/
theorem kalmanCovOp_isUnit_innovation (A : X →L[ℝ] Y) (C₀ : X →L[ℝ] X) (γ : ℝ)
    (hγ : γ ≠ 0) (hsa : IsSelfAdjoint C₀) (hpos : ∀ x : X, 0 ≤ ⟪C₀ x, x⟫_ℝ) (n : ℕ) :
    IsSelfAdjoint (kalmanCovOp A C₀ γ n) ∧
      (∀ x : X, 0 ≤ ⟪kalmanCovOp A C₀ γ n x, x⟫_ℝ) ∧
      IsUnit (A.comp ((kalmanCovOp A C₀ γ n).comp A.adjoint) +
        (γ ^ 2) • ContinuousLinearMap.id ℝ Y) := by
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have step_sa : ∀ C : X →L[ℝ] X, IsSelfAdjoint C →
      IsSelfAdjoint (A.comp (C.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y) := by
    intro C hCsa
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro y₁ y₂
    change ⟪A (C (A.adjoint y₁)) + γ ^ 2 • y₁, y₂⟫_ℝ =
      ⟪y₁, A (C (A.adjoint y₂)) + γ ^ 2 • y₂⟫_ℝ
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    congr 1
    calc
      ⟪A (C (A.adjoint y₁)), y₂⟫_ℝ = ⟪C (A.adjoint y₁), A.adjoint y₂⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right A (C (A.adjoint y₁)) y₂).symm
      _ = ⟪A.adjoint y₁, C (A.adjoint y₂)⟫_ℝ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hCsa) _ _
      _ = ⟪y₁, A (C (A.adjoint y₂))⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_left A (C (A.adjoint y₂)) y₁
  have step_unit : ∀ C : X →L[ℝ] X,
      (∀ x : X, 0 ≤ ⟪C x, x⟫_ℝ) →
      IsUnit (A.comp (C.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y) := by
    intro C hCpos
    refine isUnit_of_coercive hγ2_pos fun y ↦ ?_
    change γ ^ 2 * ‖y‖ ^ 2 ≤ ⟪A (C (A.adjoint y)) + γ ^ 2 • y, y⟫_ℝ
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ ⟪A (C (A.adjoint y)), y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact hCpos (A.adjoint y)
    linarith
  induction n with
  | zero => exact ⟨hsa, hpos, step_unit C₀ hpos⟩
  | succ k ih =>
    rcases ih with ⟨hCksa, hCkpos, hSk⟩
    let C_k := kalmanCovOp A C₀ γ k
    let S_k : Y →L[ℝ] Y := A.comp (C_k.comp A.adjoint) + (γ ^ 2) • ContinuousLinearMap.id ℝ Y
    let K_k := kalmanGainOp A C₀ γ k
    let C_next := kalmanCovOp A C₀ γ (k + 1)
    have hSinv_sa : IsSelfAdjoint (Ring.inverse S_k) :=
      isSelfAdjoint_ring_inverse_of_isUnit hSk (step_sa C_k hCksa)
    have hCnext_sa : IsSelfAdjoint C_next := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x₁ x₂
      change ⟪C_k x₁ - C_k (A.adjoint (Ring.inverse S_k (A (C_k x₁)))), x₂⟫_ℝ =
        ⟪x₁, C_k x₂ - C_k (A.adjoint (Ring.inverse S_k (A (C_k x₂))))⟫_ℝ
      simp only [inner_sub_left, inner_sub_right]
      congr 1
      · exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hCksa) x₁ x₂
      · calc
          ⟪C_k (A.adjoint (Ring.inverse S_k (A (C_k x₁)))), x₂⟫_ℝ
              = ⟪A.adjoint (Ring.inverse S_k (A (C_k x₁))), C_k x₂⟫_ℝ :=
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hCksa) _ _
          _ = ⟪Ring.inverse S_k (A (C_k x₁)), A (C_k x₂)⟫_ℝ :=
                ContinuousLinearMap.adjoint_inner_left A (C_k x₂) _
          _ = ⟪A (C_k x₁), Ring.inverse S_k (A (C_k x₂))⟫_ℝ :=
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSinv_sa) _ _
          _ = ⟪C_k x₁, A.adjoint (Ring.inverse S_k (A (C_k x₂)))⟫_ℝ :=
                (ContinuousLinearMap.adjoint_inner_right A (C_k x₁) _).symm
          _ = ⟪x₁, C_k (A.adjoint (Ring.inverse S_k (A (C_k x₂))))⟫_ℝ :=
                (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hCksa) _ _
    have hCnext_pos : ∀ x : X, 0 ≤ ⟪C_next x, x⟫_ℝ := by
      intro x
      let T : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - K_k.comp A
      have hK_eq := kalmanGainOp_eq_cov_succ_mul_adjoint A C₀ γ hγ k hSk
      have hJoseph :
          C_next = T.comp (C_k.comp T.adjoint) + (γ ^ 2) • (K_k.comp K_k.adjoint) := by
        ext z
        have hK_z : C_next (A.adjoint (K_k.adjoint z)) = (γ ^ 2) • K_k (K_k.adjoint z) := by
          have h1 := congrArg (fun L : Y →L[ℝ] X ↦ (γ ^ 2) • L (K_k.adjoint z)) hK_eq
          simpa only [smul_apply, ContinuousLinearMap.comp_apply, smul_smul,
            mul_inv_cancel₀ hγ2_pos.ne', one_smul] using h1.symm
        have hTadj : T.adjoint z = z - A.adjoint (K_k.adjoint z) := by
          apply ext_inner_right ℝ
          intro w
          rw [ContinuousLinearMap.adjoint_inner_left]
          change ⟪z, w - K_k (A w)⟫_ℝ = ⟪z - A.adjoint (K_k.adjoint z), w⟫_ℝ
          simp only [inner_sub_left, inner_sub_right]
          congr 1
          rw [← ContinuousLinearMap.adjoint_inner_left K_k (A w) z,
            ← ContinuousLinearMap.adjoint_inner_left A w (K_k.adjoint z)]
        change C_next z = T (C_k (T.adjoint z)) + (γ ^ 2) • K_k (K_k.adjoint z)
        rw [hTadj, map_sub C_k, map_sub T]
        have hTCk : T (C_k z) = C_next z := rfl
        have hTCk' : T (C_k (A.adjoint (K_k.adjoint z))) =
            C_next (A.adjoint (K_k.adjoint z)) := rfl
        rw [hTCk, hTCk', hK_z, sub_add_cancel]
      rw [hJoseph]
      change 0 ≤ ⟪T (C_k (T.adjoint x)) + γ ^ 2 • K_k (K_k.adjoint x), x⟫_ℝ
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have h1 : 0 ≤ ⟪T (C_k (T.adjoint x)), x⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        exact hCkpos (T.adjoint x)
      have h2 : 0 ≤ γ ^ 2 * ⟪K_k (K_k.adjoint x), x⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
        positivity
      linarith
    exact ⟨hCnext_sa, hCnext_pos, step_unit C_next hCnext_pos⟩


/-- Scalar Kalman filter covariance sequence $C_n$ starting from
$C_0 = \frac{\gamma^2}{\alpha} \sigma$. -/
noncomputable def scalarKalmanCov (A σ α γ : ℝ) : ℕ → ℝ
  | 0 => (γ ^ 2 / α) * σ
  | n + 1 =>
    let C := scalarKalmanCov A σ α γ n
    let K := C * A / (A ^ 2 * C + γ ^ 2)
    (1 - K * A) * C

/-- Scalar Kalman filter gain sequence $K_n$ (Equation (1.3)). -/
noncomputable def scalarKalmanGain (A σ α γ : ℝ) (n : ℕ) : ℝ :=
  let C := scalarKalmanCov A σ α γ n
  C * A / (A ^ 2 * C + γ ^ 2)

/-- Scalar Kalman filter mean sequence $m_n$ (Equation (1.3)). -/
noncomputable def scalarKalmanMean (A σ α γ m₀ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => m₀
  | n + 1 =>
    let K := scalarKalmanGain A σ α γ n
    K * y (n + 1) + (1 - K * A) * scalarKalmanMean A σ α γ m₀ y n

/-- Closed-form covariance identity (Lemma 2.4, scalar case):
$C_n = \left(\frac{\alpha}{\gamma^2 \sigma} + \frac{n A^2}{\gamma^2}\right)^{-1}
  = \frac{\gamma^2 \sigma}{\alpha + n A^2 \sigma}$. -/
theorem scalarKalmanCov_eq (A σ α γ : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) :
    scalarKalmanCov A σ α γ n = γ ^ 2 * σ / (α + n * A ^ 2 * σ) := by
  induction n with
  | zero =>
    simp only [scalarKalmanCov, Nat.cast_zero, zero_mul, add_zero]
    ring
  | succ k ih =>
    simp only [scalarKalmanCov, ih]
    have hd1 : 0 < α + k * A ^ 2 * σ := by positivity
    have hd2 : 0 < α + (k + 1 : ℕ) * A ^ 2 * σ := by positivity
    have hγ2 : γ ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp [hd1.ne', hd2.ne', hγ2]
    ring

/-- Closed-form Kalman gain identity (Lemma 2.4, scalar case):
$K_{n+1} = \frac{A \sigma}{\alpha + (n + 1) A^2 \sigma}$. -/
theorem scalarKalmanGain_eq (A σ α γ : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) :
    scalarKalmanGain A σ α γ n = A * σ / (α + (n + 1 : ℕ) * A ^ 2 * σ) := by
  simp only [scalarKalmanGain, scalarKalmanCov_eq A σ α γ hσ hα hγ n]
  have hd1 : 0 < α + n * A ^ 2 * σ := by positivity
  have hd2 : 0 < α + (n + 1 : ℕ) * A ^ 2 * σ := by positivity
  have hγ2 : γ ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp [hd1.ne', hd2.ne', hγ2]
  ring

/-- Closed-form batch mean formula (Lemma 2.4, scalar case):
for $n \ge 1$,
$$m_n = \frac{\alpha}{\alpha + n A^2 \sigma} m_0
  + \frac{n A \sigma}{\alpha + n A^2 \sigma} \bar{y}_n.$$ -/
theorem scalarKalmanMean_eq (A σ α γ m₀ : ℝ) (y : ℕ → ℝ)
    (hσ : 0 < σ) (hα : 0 < α) (hγ : 0 < γ) (n : ℕ) :
    scalarKalmanMean A σ α γ m₀ y n =
      (α / (α + n * A ^ 2 * σ)) * m₀ +
        (n * A * σ / (α + n * A ^ 2 * σ)) * iterateAvg y n := by
  induction n with
  | zero =>
    simp [scalarKalmanMean, div_self hα.ne']
  | succ k ih =>
    simp only [scalarKalmanMean, ih, scalarKalmanGain_eq A σ α γ hσ hα hγ k, iterateAvg_succ,
      smul_eq_mul]
    have hd1 : 0 < α + k * A ^ 2 * σ := by positivity
    have hd2 : 0 < α + (k + 1 : ℕ) * A ^ 2 * σ := by positivity
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
        iterateAvg_zero, zero_div, mul_zero]
      field_simp [hα.ne', hd2.ne']
      ring
    · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk1_ne' : (1 : ℝ) + k ≠ 0 := by positivity
      push_cast
      field_simp [hd1.ne', hd2.ne', hk_ne, hk1_ne, hk1_ne']
      ring

end KalmanAlgebra

end Papers.arxiv_2110_03045
