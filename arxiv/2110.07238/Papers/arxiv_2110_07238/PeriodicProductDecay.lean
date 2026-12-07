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

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2110_07238.DynamicalSystems

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Spectral-Radius Decay and Periodic Subproduct Bounds

This module formalizes the spectral-radius norm decay and periodic Jacobian perturbation estimates
needed for Theorem 1, Remark 1, and Remark 2 of Mikhaeil, Monfared, and Durstewitz
(`arXiv:2110.07238v3`):

- **Schur-stability operator-norm decay**: `norm_pow_le_of_isSchurStable`,
  `norm_pow_le_of_forall_mem_spectrum_norm_lt_one`, and `norm_pow_le_of_spectralRadius_lt_one`,
  yielding `‖A ^ n‖ ≤ C * r ^ n` (`0 < r < 1`) from `spectralRadius ℂ A.toComplex < 1`.
- **Periodic subproduct bounds**: `clmSubProd_mul_period_eq_pow`, `norm_clmSubProd_le_pow`, and
  `norm_clmSubProd_periodic_le`, establishing uniform exponential decay `‖clmSubProd J_per a b‖
  ≤ C * r ^ (b - a)` across arbitrary start and end indices `a ≤ b`.
- **Asymptotically periodic perturbations**: `norm_clmSubProd_le_of_tendsto`,
  `norm_matSubProd_periodic_le_of_spectralRadius_lt_one`, and `norm_matProd_le_of_tendsto_periodic`,
  proving exponential vanishing `‖matProd J n‖ ≤ C * r ^ n` and negative Lyapunov exponent upper
  bound `lam ≤ Real.log r < 0` whenever `‖J n - J_per n‖ → 0`.

## Main declarations

- `Papers.arxiv_2110_07238.norm_pow_le_of_isSchurStable`,
  `Papers.arxiv_2110_07238.norm_pow_le_of_spectralRadius_lt_one`:
  exponential `ℓ²` operator-norm decay of Schur-stable matrices.
- `Papers.arxiv_2110_07238.clmSubProd_mul_period_eq_pow`,
  `Papers.arxiv_2110_07238.norm_clmSubProd_periodic_le`:
  uniform subproduct decay for `k`-periodic operator sequences.
- `Papers.arxiv_2110_07238.norm_clmSubProd_le_of_tendsto`,
  `Papers.arxiv_2110_07238.norm_matProd_le_of_tendsto_periodic`:
  exponential vanishing of subproducts and matrix products under `‖J n - J_per n‖ → 0`.

## Source correspondence

- `neurips_2022.tex` Section 3.2 Theorem 1(i) (lines 392--445) and Appendix
  A.2.1 (lines 1428--1558).

## Formalization notes

None in this module; see `Papers/arxiv_2110_07238/README.md`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix MeasureTheory Metric Topology
open scoped Matrix.Norms.L2Operator

section SpectralAndPeriodicDecay

/-- Every Schur-stable real matrix decays exponentially in the `ℓ²` operator norm:
`∃ C > 0, ∃ r ∈ Set.Ioo 0 1, ∀ n, ‖A ^ n‖ ≤ C * r ^ n`. -/
theorem norm_pow_le_of_isSchurStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSchurStable) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n := by
  obtain ⟨C, hC, r, hr, hbound⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  refine ⟨C, hC, r, hr, fun n ↦ ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC.le (pow_nonneg hr.1.le n)) fun v ↦ ?_
  have hv := hbound n v.ofLp
  simpa only [← Matrix.toEuclideanCLM_toLp, WithLp.toLp_ofLp] using hv

/-- If every eigenvalue of `A.toComplex` lies inside the open unit disk, `‖A ^ n‖` decays
exponentially in `n`. -/
theorem norm_pow_le_of_forall_mem_spectrum_norm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hspec : ∀ μ ∈ spectrum ℂ A.toComplex, ‖μ‖ < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n := by
  have hmap : A.toComplex = A.map Complex.ofRealHom := by
    rw [Matrix.toComplex_real]
    ext i j
    rfl
  apply norm_pow_le_of_isSchurStable
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one, ← hmap]
  exact hspec

/-- If `spectralRadius ℂ A.toComplex < 1`, then `‖A ^ n‖` decays exponentially in the `ℓ²`
operator norm (covering both `IsEmpty ι` and `Nonempty ι`). -/
theorem norm_pow_le_of_spectralRadius_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hρ : spectralRadius ℂ A.toComplex < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n := by
  by_cases hne : Nonempty ι
  · have hmap : A.toComplex = A.map Complex.ofRealHom := by
      rw [Matrix.toComplex_real]
      ext i j
      rfl
    apply norm_pow_le_of_isSchurStable
    rw [Matrix.isSchurStable_iff_spectralRadius_lt_one, ← hmap]
    exact hρ
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun n ↦ ?_⟩
    have h0 : A ^ n = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity

section CLMSubProdDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifting a `k`-periodic sequence by any multiple `m * k` leaves values unchanged. -/
lemma periodic_add_mul {α : Type*} (f : ℕ → α) {k : ℕ}
    (hper : ∀ n, f (n + k) = f n) (n m : ℕ) : f (n + m * k) = f n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]

/-- Shifting both endpoints of `clmSubProd` by `q * k` along a `k`-periodic sequence preserves the
subproduct. -/
lemma clmSubProd_add_mul (J : ℕ → E →L[ℝ] E) {k : ℕ}
    (hper : ∀ n, J (n + k) = J n) (a b q : ℕ) :
    clmSubProd J (a + q * k) (b + q * k) = clmSubProd J a b := by
  rw [clmSubProd_def, clmSubProd_def, show b + q * k - (a + q * k) = b - a by omega]
  congr 1
  funext t
  rw [show a + q * k + t = (a + t) + q * k by omega, periodic_add_mul J hper]

/-- For a `k`-periodic sequence `J`, the subproduct over `[q * k, q * k + m * k)` equals the
`m`-th power of the one-period product `clmProd J k`. -/
lemma clmSubProd_mul_period_eq_pow (J : ℕ → E →L[ℝ] E) {k : ℕ}
    (hper : ∀ n, J (n + k) = J n) (q m : ℕ) :
    clmSubProd J (q * k) (q * k + m * k) = (clmProd J k) ^ m := by
  induction m with
  | zero => simp only [Nat.zero_mul, add_zero, clmSubProd_self, pow_zero]; rfl
  | succ m ih =>
    have hle₁ : q * k ≤ q * k + m * k := Nat.le_add_right _ _
    have hle₂ : q * k + m * k ≤ q * k + (m + 1) * k := by
      rw [Nat.succ_mul, ← add_assoc]
      exact Nat.le_add_right _ _
    rw [clmSubProd_comp J hle₁ hle₂, ih,
      show q * k + (m + 1) * k = k + (q + m) * k by ring,
      show q * k + m * k = 0 + (q + m) * k by ring,
      clmSubProd_add_mul J hper 0 k (q + m), clmSubProd_zero, pow_succ']
    rfl

/-- If every factor in `[a, b)` has norm at most `K` (with `1 ≤ K`), then
`‖clmSubProd J a b‖ ≤ K ^ (b - a)`. -/
lemma norm_clmSubProd_le_pow (J : ℕ → E →L[ℝ] E) {a b : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (hJ : ∀ t ∈ Finset.Ico a b, ‖J t‖ ≤ K) :
    ‖clmSubProd J a b‖ ≤ K ^ (b - a) := by
  rw [clmSubProd_def]
  have hgen : ∀ d, d ≤ b - a → ‖clmProd (fun k ↦ J (a + k)) d‖ ≤ K ^ d := by
    intro d hd
    induction d with
    | zero => simp [ContinuousLinearMap.norm_id_le]
    | succ d ih =>
      rw [clmProd_succ, pow_succ']
      have hhd : ‖J (a + d)‖ ≤ K :=
        hJ (a + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
      have hih : ‖clmProd (fun k ↦ J (a + k)) d‖ ≤ K ^ d := ih (Nat.le_of_succ_le hd)
      exact ((J (a + d)).opNorm_comp_le _).trans
        (mul_le_mul hhd hih (norm_nonneg _) (by linarith))
  exact hgen (b - a) le_rfl

/-- Uniform exponential decay for arbitrary subproducts `clmSubProd J_per a b` of a `k`-periodic
operator sequence whose period product `(clmProd J_per k) ^ m` decays exponentially. -/
theorem norm_clmSubProd_periodic_le (J_per : ℕ → E →L[ℝ] E) {k : ℕ} (hk : 0 < k)
    (hper : ∀ n, J_per (n + k) = J_per n) {C₀ η₀ : ℝ} (hC₀ : 0 < C₀)
    (hη₀ : η₀ ∈ Set.Ioo 0 1) (hpow : ∀ m : ℕ, ‖(clmProd J_per k) ^ m‖ ≤ C₀ * η₀ ^ m) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ a b : ℕ, a ≤ b → ‖clmSubProd J_per a b‖ ≤ C * r ^ (b - a) := by
  let K : ℝ := 1 + ∑ j ∈ Finset.range k, ‖J_per j‖
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hJ_le : ∀ t : ℕ, ‖J_per t‖ ≤ K := fun t ↦ by
    have hdiv := Nat.div_add_mod t k
    have hmod : J_per t = J_per (t % k) := by
      have h := periodic_add_mul J_per hper (t % k) (t / k)
      rwa [show t % k + t / k * k = t by rw [mul_comm]; omega] at h
    rw [hmod]
    have hmem : t % k ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt t hk)
    exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (J_per j)) hmem).trans
      (le_add_of_nonneg_left zero_le_one)
  let r : ℝ := η₀ ^ (k : ℝ)⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hη₀.1 _
  have hr_lt : r < 1 :=
    Real.rpow_lt_one hη₀.1.le hη₀.2 (inv_pos.mpr (Nat.cast_pos.mpr hk))
  have hr_pow : r ^ k = η₀ := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη₀.1.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one]
  let C : ℝ := max (K ^ (2 * k) * (r ^ (2 * k))⁻¹) (C₀ * K ^ (2 * k) * (r ^ (2 * k))⁻¹)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, r, ⟨hr_pos, hr_lt⟩, fun a b hab ↦ ?_⟩
  by_cases hlen : b - a < 2 * k
  · have hb1 : ‖clmSubProd J_per a b‖ ≤ K ^ (b - a) :=
      norm_clmSubProd_le_pow J_per hK1 fun t _ ↦ hJ_le t
    have hk_pow : K ^ (b - a) ≤ K ^ (2 * k) := pow_le_pow_right₀ hK1 hlen.le
    have hr_inv : 1 ≤ (r ^ (2 * k))⁻¹ * r ^ (b - a) := by
      rw [← div_eq_inv_mul, one_le_div (pow_pos hr_pos _)]
      exact pow_le_pow_of_le_one hr_pos.le hr_lt.le hlen.le
    calc ‖clmSubProd J_per a b‖ ≤ K ^ (b - a) := hb1
      _ ≤ K ^ (2 * k) := hk_pow
      _ ≤ K ^ (2 * k) * ((r ^ (2 * k))⁻¹ * r ^ (b - a)) :=
          le_mul_of_one_le_right (by positivity) hr_inv
      _ = (K ^ (2 * k) * (r ^ (2 * k))⁻¹) * r ^ (b - a) := by ring
      _ ≤ C * r ^ (b - a) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le _)
  · have hlen' : 2 * k ≤ b - a := not_lt.mp hlen
    let q₁ : ℕ := (a + k - 1) / k
    let p₁ : ℕ := q₁ * k
    let q₂ : ℕ := b / k
    let p₂ : ℕ := q₂ * k
    have hap₁ : a ≤ p₁ := by
      have h1 := Nat.lt_mul_div_succ (a + k - 1) hk
      rw [mul_comm k, Nat.add_mul, one_mul] at h1
      change a + k - 1 < p₁ + k at h1
      omega
    have hp₁a : p₁ - a < k := by
      have h1 : p₁ ≤ a + k - 1 := by
        simpa [p₁, q₁, mul_comm] using Nat.mul_div_le (a + k - 1) k
      omega
    have hp₂b : p₂ ≤ b := Nat.div_mul_le_self b k
    have hbp₂ : b - p₂ < k := by
      have h1 := Nat.lt_mul_div_succ b hk
      rw [mul_comm k, Nat.add_mul, one_mul] at h1
      change b < p₂ + k at h1
      omega
    have hp₁₂ : p₁ ≤ p₂ := by omega
    have hq₁₂ : q₁ ≤ q₂ := Nat.le_of_mul_le_mul_right hp₁₂ hk
    let m : ℕ := q₂ - q₁
    have hm_eq : p₂ = p₁ + m * k := by
      dsimp only [p₁, p₂, m]
      rw [← Nat.add_mul, Nat.add_sub_cancel' hq₁₂]
    have hcomp : clmSubProd J_per a b =
        (clmSubProd J_per p₂ b).comp
          ((clmSubProd J_per p₁ p₂).comp (clmSubProd J_per a p₁)) := by
      rw [clmSubProd_comp J_per hap₁ (hp₁₂.trans hp₂b),
        clmSubProd_comp J_per hp₁₂ hp₂b, ContinuousLinearMap.comp_assoc]
    have hmid : clmSubProd J_per p₁ p₂ = (clmProd J_per k) ^ m := by
      rw [hm_eq]
      exact clmSubProd_mul_period_eq_pow J_per hper q₁ m
    have hleft : ‖clmSubProd J_per a p₁‖ ≤ K ^ k :=
      (norm_clmSubProd_le_pow J_per hK1 fun t _ ↦ hJ_le t).trans
        (pow_le_pow_right₀ hK1 hp₁a.le)
    have hright : ‖clmSubProd J_per p₂ b‖ ≤ K ^ k :=
      (norm_clmSubProd_le_pow J_per hK1 fun t _ ↦ hJ_le t).trans
        (pow_le_pow_right₀ hK1 hbp₂.le)
    have hη_pow : η₀ ^ m = r ^ (m * k) := by
      rw [← hr_pow, ← pow_mul, mul_comm]
    have hmk_le : b - a ≤ m * k + 2 * k := by
      have hm_eq' : m * k = p₂ - p₁ := by
        dsimp only [p₁, p₂, m]
        exact Nat.sub_mul q₂ q₁ k
      omega
    have hr_le : r ^ (m * k) ≤ (r ^ (2 * k))⁻¹ * r ^ (b - a) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hr_pos _), ← pow_add]
      exact pow_le_pow_of_le_one hr_pos.le hr_lt.le hmk_le
    have hprod_le : ‖clmSubProd J_per a b‖ ≤
        ‖clmSubProd J_per p₂ b‖ *
          (‖clmSubProd J_per p₁ p₂‖ * ‖clmSubProd J_per a p₁‖) :=
      hcomp ▸ ((clmSubProd J_per p₂ b).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left
          ((clmSubProd J_per p₁ p₂).opNorm_comp_le _) (norm_nonneg _))
    have hmid_nn : 0 ≤ C₀ * η₀ ^ m := mul_nonneg hC₀.le (pow_nonneg hη₀.1.le _)
    have hK_nn : 0 ≤ K ^ k := pow_nonneg (by linarith) _
    calc ‖clmSubProd J_per a b‖
        ≤ K ^ k * (C₀ * η₀ ^ m * K ^ k) :=
          hprod_le.trans (mul_le_mul hright
            (mul_le_mul (hmid ▸ hpow m) hleft (norm_nonneg _) hmid_nn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK_nn)
      _ = C₀ * K ^ (2 * k) * r ^ (m * k) := by rw [hη_pow]; ring
      _ ≤ C₀ * K ^ (2 * k) * ((r ^ (2 * k))⁻¹ * r ^ (b - a)) :=
          mul_le_mul_of_nonneg_left hr_le
            (mul_nonneg hC₀.le (pow_nonneg (by linarith) _))
      _ = (C₀ * K ^ (2 * k) * (r ^ (2 * k))⁻¹) * r ^ (b - a) := by ring
      _ ≤ C * r ^ (b - a) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le _)

private lemma norm_clmSubProd_sub_le (J J' : ℕ → E →L[ℝ] E) (n len : ℕ) {K δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 ≤ δ) (hJ : ∀ i ∈ Finset.Ico n (n + len), ‖J i‖ ≤ K)
    (hJ' : ∀ i ∈ Finset.Ico n (n + len), ‖J' i‖ ≤ K)
    (hdiff : ∀ i ∈ Finset.Ico n (n + len), ‖J i - J' i‖ ≤ δ) :
    ‖clmSubProd J n (n + len) - clmSubProd J' n (n + len)‖ ≤
      (len : ℝ) * δ * K ^ len := by
  induction len with
  | zero => simp
  | succ len ih =>
    have hmem : n + len ∈ Finset.Ico n (n + (len + 1)) :=
      Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩
    have hsub : ∀ i ∈ Finset.Ico n (n + len), i ∈ Finset.Ico n (n + (len + 1)) :=
      fun i hi ↦ Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hi).1, by have := (Finset.mem_Ico.mp hi).2; omega⟩
    have hih := ih (fun i hi ↦ hJ i (hsub i hi)) (fun i hi ↦ hJ' i (hsub i hi))
      (fun i hi ↦ hdiff i (hsub i hi))
    rw [← add_assoc, clmSubProd_succ_right J (Nat.le_add_right n len),
      clmSubProd_succ_right J' (Nat.le_add_right n len)]
    have heq : (J (n + len)).comp (clmSubProd J n (n + len)) -
        (J' (n + len)).comp (clmSubProd J' n (n + len)) =
        (J (n + len) - J' (n + len)).comp (clmSubProd J n (n + len)) +
        (J' (n + len)).comp (clmSubProd J n (n + len) - clmSubProd J' n (n + len)) := by
      ext v
      simp [sub_add_sub_cancel]
    rw [heq]
    have h1 : ‖(J (n + len) - J' (n + len)).comp (clmSubProd J n (n + len))‖ ≤
        δ * K ^ len :=
      ((J (n + len) - J' (n + len)).opNorm_comp_le _).trans
        (mul_le_mul (hdiff _ hmem)
          ((norm_clmSubProd_le_pow J hK fun i hi ↦ hJ i (hsub i hi)).trans_eq
            (by rw [Nat.add_sub_cancel_left]))
          (norm_nonneg _) hδ)
    have h2 : ‖(J' (n + len)).comp (clmSubProd J n (n + len) - clmSubProd J' n (n + len))‖ ≤
        K * ((len : ℝ) * δ * K ^ len) :=
      ((J' (n + len)).opNorm_comp_le _).trans
        (mul_le_mul (hJ' _ hmem) hih (norm_nonneg _) (by linarith))
    have hpow_le : δ * K ^ len ≤ δ * K ^ (len + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (pow_nonneg (by linarith) _) hK) hδ
    calc ‖(J (n + len) - J' (n + len)).comp (clmSubProd J n (n + len)) +
          (J' (n + len)).comp (clmSubProd J n (n + len) - clmSubProd J' n (n + len))‖
        ≤ ‖(J (n + len) - J' (n + len)).comp (clmSubProd J n (n + len))‖ +
          ‖(J' (n + len)).comp (clmSubProd J n (n + len) - clmSubProd J' n (n + len))‖ :=
          norm_add_le _ _
      _ ≤ δ * K ^ len + K * ((len : ℝ) * δ * K ^ len) := add_le_add h1 h2
      _ ≤ δ * K ^ (len + 1) + K * ((len : ℝ) * δ * K ^ len) := add_le_add hpow_le le_rfl
      _ = ((len + 1 : ℕ) : ℝ) * δ * K ^ (len + 1) := by
          rw [Nat.cast_succ, pow_succ]
          ring

/-- Uniform subproduct exponential decay under asymptotically vanishing perturbations:
if `‖J n - J_per n‖ → 0` and `J_per` is `k`-periodic with decaying period-`k` powers, then
`∃ C > 0, ∃ r ∈ Set.Ioo 0 1, ∀ a b, a ≤ b → ‖clmSubProd J a b‖ ≤ C * r ^ (b - a)`. -/
theorem norm_clmSubProd_le_of_tendsto (J J_per : ℕ → E →L[ℝ] E) {k : ℕ} (hk : 0 < k)
    (hper : ∀ n, J_per (n + k) = J_per n) {C₀ η₀ : ℝ} (hC₀ : 0 < C₀)
    (hη₀ : η₀ ∈ Set.Ioo 0 1) (hpow : ∀ m : ℕ, ‖(clmProd J_per k) ^ m‖ ≤ C₀ * η₀ ^ m)
    (htend : Tendsto (fun n ↦ ‖J n - J_per n‖) atTop (𝓝 0)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ a b : ℕ, a ≤ b → ‖clmSubProd J a b‖ ≤ C * r ^ (b - a) := by
  obtain ⟨Cp, hCp, rp, hrp, hsub_per⟩ :=
    norm_clmSubProd_periodic_le J_per hk hper hC₀ hη₀ hpow
  have hB_lim : Tendsto (fun B : ℕ ↦ Cp * rp ^ B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrp.1.le hrp.2).const_mul Cp
  obtain ⟨B₀, hB₀⟩ :=
    (hB_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).exists_forall_of_atTop
  let B : ℕ := max B₀ 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hper_B : ∀ n : ℕ, ‖clmSubProd J_per n (n + B)‖ ≤ 1 / 3 := fun n ↦ by
    have h1 := hsub_per n (n + B) (Nat.le_add_right _ _)
    rw [Nat.add_sub_cancel_left] at h1
    exact h1.trans (hB₀ B (le_max_left _ _))
  let K_per : ℝ := 1 + ∑ j ∈ Finset.range k, ‖J_per j‖
  have hJper_le : ∀ t : ℕ, ‖J_per t‖ ≤ K_per := fun t ↦ by
    have hdiv := Nat.div_add_mod t k
    have hmod : J_per t = J_per (t % k) := by
      have h := periodic_add_mul J_per hper (t % k) (t / k)
      rwa [show t % k + t / k * k = t by rw [mul_comm]; omega] at h
    rw [hmod]
    exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (J_per j))
      (Finset.mem_range.mpr (Nat.mod_lt t hk))).trans (le_add_of_nonneg_left zero_le_one)
  let K_tail : ℝ := K_per + 1
  have hKtail1 : 1 ≤ K_tail := by
    dsimp only [K_tail, K_per]
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range k) ↦ norm_nonneg (J_per j)
    linarith
  let δ : ℝ := (3 * (B : ℝ) * K_tail ^ B)⁻¹
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ :=
    (htend.eventually (Metric.ball_mem_nhds 0 (lt_min one_pos hδ_pos))).exists_forall_of_atTop
  have hJ_tail : ∀ t ≥ N₀, ‖J t‖ ≤ K_tail := fun t ht ↦ by
    have hdt : ‖J t - J_per t‖ < 1 := by
      have hball := hN₀ t ht
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hball
      exact hball.trans_le (min_le_left _ _)
    calc ‖J t‖ = ‖J_per t + (J t - J_per t)‖ := by abel_nf
      _ ≤ ‖J_per t‖ + ‖J t - J_per t‖ := norm_add_le _ _
      _ ≤ K_per + 1 := add_le_add (hJper_le t) hdt.le
  have hJ_B : ∀ n ≥ N₀, ‖clmSubProd J n (n + B)‖ ≤ 2 / 3 := fun n hn ↦ by
    have hdiff := norm_clmSubProd_sub_le J J_per n B hKtail1 hδ_pos.le
      (fun i hi ↦ hJ_tail i (hn.trans (Finset.mem_Ico.mp hi).1))
      (fun i _ ↦ (hJper_le i).trans (le_add_of_nonneg_right zero_le_one))
      (fun i hi ↦ by
        have hball := hN₀ i (hn.trans (Finset.mem_Ico.mp hi).1)
        rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hball
        exact (hball.trans_le (min_le_right _ _)).le)
    have hB_eq : (B : ℝ) * δ * K_tail ^ B = 1 / 3 := by
      dsimp only [δ]
      have hBpos : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hKpos : K_tail ^ B ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp [hBpos, hKpos]
    rw [hB_eq] at hdiff
    calc ‖clmSubProd J n (n + B)‖
        ≤ ‖clmSubProd J_per n (n + B)‖ +
          ‖clmSubProd J n (n + B) - clmSubProd J_per n (n + B)‖ := by
          have := norm_add_le (clmSubProd J_per n (n + B))
            (clmSubProd J n (n + B) - clmSubProd J_per n (n + B))
          simpa only [add_sub_cancel] using this
      _ ≤ 1 / 3 + 1 / 3 := add_le_add (hper_B n) hdiff
      _ = 2 / 3 := by norm_num
  have hJ_qB : ∀ a q : ℕ, N₀ ≤ a → ‖clmSubProd J a (a + q * B)‖ ≤ (2 / 3 : ℝ) ^ q := by
    intro a q ha
    induction q with
    | zero => simp [ContinuousLinearMap.norm_id_le]
    | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc,
        clmSubProd_comp J (Nat.le_add_right _ _) (Nat.le_add_right _ _), pow_succ']
      exact ((clmSubProd J (a + q * B) (a + q * B + B)).opNorm_comp_le _).trans
        (mul_le_mul (hJ_B _ (ha.trans (Nat.le_add_right _ _))) ih (norm_nonneg _)
          (by norm_num))
  let r : ℝ := (2 / 3 : ℝ) ^ (B : ℝ)⁻¹
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hr_pow : r ^ B = 2 / 3 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  let C₁ : ℝ := K_tail ^ B * (r ^ B)⁻¹
  have hC₁_ge : 1 ≤ C₁ := by
    dsimp only [C₁]
    have hK : 1 ≤ K_tail ^ B := one_le_pow₀ hKtail1
    have hr : 1 ≤ (r ^ B)⁻¹ :=
      (one_le_inv₀ (pow_pos hr_pos _)).mpr (pow_le_one₀ hr_pos.le hr_lt.le)
    exact one_le_mul_of_one_le_of_one_le hK hr
  have htail_bound : ∀ a b : ℕ, N₀ ≤ a → a ≤ b →
      ‖clmSubProd J a b‖ ≤ C₁ * r ^ (b - a) := by
    intro a b ha hab
    let q : ℕ := (b - a) / B
    let rem : ℕ := (b - a) % B
    have hdiv := Nat.div_add_mod (b - a) B
    have hrem : rem < B := Nat.mod_lt _ (by omega)
    have hsplit : b = a + q * B + rem := by
      dsimp only [q, rem]
      rw [mul_comm ((b - a) / B) B]
      omega
    have hcomp : clmSubProd J a b =
        (clmSubProd J (a + q * B) b).comp (clmSubProd J a (a + q * B)) :=
      clmSubProd_comp J (Nat.le_add_right _ _) (by omega)
    have hrem_le : ‖clmSubProd J (a + q * B) b‖ ≤ K_tail ^ B :=
      (norm_clmSubProd_le_pow J hKtail1 fun t ht ↦ hJ_tail t (ha.trans (by
        have := (Finset.mem_Ico.mp ht).1; omega))).trans
        (pow_le_pow_right₀ hKtail1 (by rw [show b - (a + q * B) = rem by omega]; exact hrem.le))
    have hq_eq : (2 / 3 : ℝ) ^ q = r ^ (q * B) := by
      rw [← hr_pow, ← pow_mul, mul_comm]
    have hqb_le : b - a ≤ q * B + B := by omega
    have hr_le : r ^ (q * B) ≤ (r ^ B)⁻¹ * r ^ (b - a) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hr_pos _), ← pow_add]
      exact pow_le_pow_of_le_one hr_pos.le hr_lt.le hqb_le
    calc ‖clmSubProd J a b‖
        ≤ ‖clmSubProd J (a + q * B) b‖ * ‖clmSubProd J a (a + q * B)‖ :=
          hcomp ▸ (clmSubProd J (a + q * B) b).opNorm_comp_le _
      _ ≤ K_tail ^ B * (2 / 3 : ℝ) ^ q :=
          mul_le_mul hrem_le (hJ_qB a q ha) (norm_nonneg _) (by positivity)
      _ = K_tail ^ B * r ^ (q * B) := by rw [hq_eq]
      _ ≤ K_tail ^ B * ((r ^ B)⁻¹ * r ^ (b - a)) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = C₁ * r ^ (b - a) := by dsimp only [C₁]; ring
  let K_all : ℝ := max K_tail (1 + ∑ t ∈ Finset.range N₀, ‖J t‖)
  have hKall1 : 1 ≤ K_all := hKtail1.trans (le_max_left _ _)
  have hJ_pre : ∀ t < N₀, ‖J t‖ ≤ K_all := fun t ht ↦
    ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (J j)) (Finset.mem_range.mpr ht)).trans
      (le_add_of_nonneg_left zero_le_one)).trans (le_max_right _ _)
  let C : ℝ := C₁ * (K_all / r) ^ N₀
  have hKr1 : 1 ≤ K_all / r := (one_le_div hr_pos).mpr (hr_lt.le.trans hKall1)
  refine ⟨C, by positivity, r, ⟨hr_pos, hr_lt⟩, fun a b hab ↦ ?_⟩
  by_cases haN : N₀ ≤ a
  · have h1 := htail_bound a b haN hab
    have hpow1 : 1 ≤ (K_all / r) ^ N₀ := one_le_pow₀ hKr1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hpow1) (pow_nonneg hr_pos.le _))
  · have ha_lt : a < N₀ := not_le.mp haN
    by_cases hbN : b ≤ N₀
    · have h1 : ‖clmSubProd J a b‖ ≤ K_all ^ (b - a) :=
        norm_clmSubProd_le_pow J hKall1 fun t ht ↦
          hJ_pre t ((Finset.mem_Ico.mp ht).2.trans_le hbN)
      have hpowK : K_all ^ (b - a) ≤ K_all ^ N₀ := pow_le_pow_right₀ hKall1 (by omega)
      have hpowr : r ^ N₀ ≤ r ^ (b - a) := pow_le_pow_of_le_one hr_pos.le hr_lt.le (by omega)
      calc ‖clmSubProd J a b‖ ≤ K_all ^ N₀ := h1.trans hpowK
        _ = 1 * (K_all ^ N₀ * (r ^ N₀)⁻¹) * r ^ N₀ := by
            field_simp [(pow_pos hr_pos N₀).ne']
        _ ≤ C₁ * (K_all / r) ^ N₀ * r ^ (b - a) := by
            rw [div_pow]
            exact mul_le_mul (mul_le_mul hC₁_ge le_rfl (by positivity) (by positivity))
              hpowr (pow_nonneg hr_pos.le _) (by positivity)
    · have hb_gt : N₀ < b := not_le.mp hbN
      have hcomp : clmSubProd J a b = (clmSubProd J N₀ b).comp (clmSubProd J a N₀) :=
        clmSubProd_comp J ha_lt.le hb_gt.le
      have hleft : ‖clmSubProd J a N₀‖ ≤ K_all ^ (N₀ - a) :=
        norm_clmSubProd_le_pow J hKall1 fun t ht ↦ hJ_pre t (Finset.mem_Ico.mp ht).2
      have hright : ‖clmSubProd J N₀ b‖ ≤ C₁ * r ^ (b - N₀) :=
        htail_bound N₀ b le_rfl hb_gt.le
      have hsplit_r : r ^ (b - N₀) = r ^ (b - a) * (r ^ (N₀ - a))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hr_pos.ne'), ← pow_add,
          show b - N₀ + (N₀ - a) = b - a by omega]
      have hKr_le : (K_all / r) ^ (N₀ - a) ≤ (K_all / r) ^ N₀ :=
        pow_le_pow_right₀ hKr1 (Nat.sub_le N₀ a)
      calc ‖clmSubProd J a b‖
          ≤ ‖clmSubProd J N₀ b‖ * ‖clmSubProd J a N₀‖ :=
            hcomp ▸ (clmSubProd J N₀ b).opNorm_comp_le _
        _ ≤ C₁ * r ^ (b - N₀) * K_all ^ (N₀ - a) :=
            mul_le_mul hright hleft (norm_nonneg _) (by positivity)
        _ = C₁ * (K_all / r) ^ (N₀ - a) * r ^ (b - a) := by
            rw [hsplit_r, div_pow]; ring
        _ ≤ C₁ * (K_all / r) ^ N₀ * r ^ (b - a) := by
            gcongr

end CLMSubProdDecay

/-- Periodic matrix subproduct exponential decay (`‖matSubProd J_per a b‖ ≤ C * r ^ (b - a)`)
and existence of a uniform contracting block length `B ≥ 1` with
`‖matSubProd J_per n (n + B)‖ ≤ 1 / 3`. -/
theorem norm_matSubProd_periodic_le_of_spectralRadius_lt_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (J_per : ℕ → Matrix ι ι ℝ) {k : ℕ} (hk : 0 < k)
    (hper : ∀ n, J_per (n + k) = J_per n)
    (hρ : spectralRadius ℂ (matProd J_per k).toComplex < 1) :
    (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ a b : ℕ, a ≤ b → ‖matSubProd J_per a b‖ ≤ C * r ^ (b - a)) ∧
    (∃ B : ℕ, 1 ≤ B ∧ ∀ n : ℕ, ‖matSubProd J_per n (n + B)‖ ≤ 1 / 3) := by
  obtain ⟨C₀, hC₀, η₀, hη₀, hpow⟩ := norm_pow_le_of_spectralRadius_lt_one hρ
  let Jc : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_per t)
  have hper_c : ∀ n, Jc (n + k) = Jc n := fun n ↦ by dsimp only [Jc]; rw [hper n]
  have hpow_c : ∀ m : ℕ, ‖(clmProd Jc k) ^ m‖ ≤ C₀ * η₀ ^ m := fun m ↦ by
    rw [← toEuclideanCLM_matProd, ← map_pow, Matrix.l2_opNorm_toEuclideanCLM]
    exact hpow m
  obtain ⟨C, hC, r, hr, hsub⟩ :=
    norm_clmSubProd_periodic_le Jc hk hper_c hC₀ hη₀ hpow_c
  have hmat : ∀ a b : ℕ, a ≤ b → ‖matSubProd J_per a b‖ ≤ C * r ^ (b - a) := fun a b hab ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_matSubProd]
    exact hsub a b hab
  have hlim : Tendsto (fun B : ℕ ↦ C * r ^ B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C
  obtain ⟨B₀, hB₀⟩ :=
    (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).exists_forall_of_atTop
  refine ⟨⟨C, hC, r, hr, hmat⟩, max B₀ 1, le_max_right _ _, fun n ↦ ?_⟩
  have h1 := hmat n (n + max B₀ 1) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at h1
  exact h1.trans (hB₀ (max B₀ 1) (le_max_left _ _))

/-- Convergent-perturbation Jacobian decay (`matProd`): if `‖J n - J_per n‖ → 0` and `J_per` is
`k`-periodic with `spectralRadius ℂ (matProd J_per k).toComplex < 1`, then `‖matProd J n‖`
decays exponentially, tends to `0`, and any `HasTopLyapunovExp J lam` satisfies
`lam ≤ Real.log r < 0`. -/
theorem norm_matProd_le_of_tendsto_periodic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J J_per : ℕ → Matrix ι ι ℝ) {k : ℕ} (hk : 0 < k) (hper : ∀ n, J_per (n + k) = J_per n)
    (hρ : spectralRadius ℂ (matProd J_per k).toComplex < 1)
    (htend : Tendsto (fun n ↦ ‖J n - J_per n‖) atTop (𝓝 0)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      (∀ n : ℕ, ‖matProd J n‖ ≤ C * r ^ n) ∧
      Tendsto (fun n ↦ ‖matProd J n‖) atTop (𝓝 0) ∧
      (∀ lam : ℝ, HasTopLyapunovExp J lam → lam ≤ Real.log r ∧ Real.log r < 0) := by
  obtain ⟨C₀, hC₀, η₀, hη₀, hpow⟩ := norm_pow_le_of_spectralRadius_lt_one hρ
  let Jc : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J t)
  let Jpc : ℕ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (J_per t)
  have hpow_c : ∀ m : ℕ, ‖(clmProd Jpc k) ^ m‖ ≤ C₀ * η₀ ^ m := fun m ↦ by
    rw [← toEuclideanCLM_matProd, ← map_pow, Matrix.l2_opNorm_toEuclideanCLM]
    exact hpow m
  have htend_c : Tendsto (fun n ↦ ‖Jc n - Jpc n‖) atTop (𝓝 0) := by
    refine htend.congr fun n ↦ ?_
    dsimp only [Jc, Jpc]
    rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
  obtain ⟨C, hC, r, hr, hsub⟩ :=
    norm_clmSubProd_le_of_tendsto Jc Jpc hk (fun n ↦ by dsimp only [Jpc]; rw [hper n])
      hC₀ hη₀ hpow_c htend_c
  have hprod_le : ∀ n : ℕ, ‖matProd J n‖ ≤ C * r ^ n := fun n ↦ by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_matProd, ← clmSubProd_zero]
    simpa only [Nat.sub_zero] using hsub 0 n (Nat.zero_le n)
  have hzero : Tendsto (fun n ↦ ‖matProd J n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hprod_le
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C)
  refine ⟨C, hC, r, hr, hprod_le, hzero, fun lam hlam ↦ ?_⟩
  rw [hasTopLyapunovExp_iff] at hlam
  have hlog_r_neg : Real.log r < 0 := Real.log_neg hr.1 hr.2
  have hupper : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ) + Real.log r)
      atTop (𝓝 (Real.log r)) := by
    simpa using
      ((tendsto_const_nhds (x := Real.log C)).div_atTop
        tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      Real.log ‖matProd J n‖ / (n : ℝ) ≤ Real.log C / (n : ℝ) + Real.log r := by
    filter_upwards [hlam.1, eventually_ge_atTop 1] with n hpos hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog := Real.log_le_log hpos (hprod_le n)
    rw [Real.log_mul hC.ne' (pow_ne_zero n hr.1.ne'), Real.log_pow] at hlog
    calc Real.log ‖matProd J n‖ / (n : ℝ)
        ≤ (Real.log C + n * Real.log r) / (n : ℝ) := div_le_div_of_nonneg_right hlog hn_pos.le
      _ = Real.log C / (n : ℝ) + Real.log r := by field_simp [hn_pos.ne']
  exact ⟨le_of_tendsto_of_tendsto hlam.2 hupper hle_ev, hlog_r_neg⟩

end SpectralAndPeriodicDecay

end Papers.arxiv_2110_07238
