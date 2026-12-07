module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Pan Mu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A General Descent Aggregation Framework for Gradient-based
   Bi-level Optimization", arXiv:2102.07976 (v3), https://arxiv.org/abs/2102.07976. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2102_07976.Operators

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences

/-!
# Bi-level Descent Aggregation: Specializations, Non-LLS Counterexamples, and One-Stage BDA

Specializations of the BDA update scheme (the conference scheme of Liu et al. 2020 and pure
lower-level gradient descent), rigorous counterexamples demonstrating failure of pure LL
gradient unrolling and vanishing Tikhonov regularization without the Lower-Level Singleton (LLS)
assumption (Example 1, Remark 3, and Remark 4), and the exact hypergradient and central
finite-difference limit for One-Stage BDA (Section 7.3).

## Main declarations

- `Papers.arxiv_2102_07976.bdaStep_eq_conference_scheme`
- `Papers.arxiv_2102_07976.llGradIter`, `Papers.arxiv_2102_07976.llGradIter_eq_bdaIter`
- `Papers.arxiv_2102_07976.cexBox`, `Papers.arxiv_2102_07976.cexOnes`,
  `Papers.arxiv_2102_07976.cexUpperObj`, `Papers.arxiv_2102_07976.cexLowerObj`,
  `Papers.arxiv_2102_07976.mem_lowerSolSet_cexLowerObj_iff`,
  `Papers.arxiv_2102_07976.optimisticVal_cex_eq`,
  `Papers.arxiv_2102_07976.cex_unique_global_opt`,
  `Papers.arxiv_2102_07976.cex_unique_bilevel_sol`,
  `Papers.arxiv_2102_07976.llGradIter_cexLowerObj_eq`,
  `Papers.arxiv_2102_07976.cex_cubic_lower_bound`,
  `Papers.arxiv_2102_07976.cex_first_order_optimality`,
  `Papers.arxiv_2102_07976.cex_no_subseq_tendsto_true_opt`
- `Papers.arxiv_2102_07976.rem3UpperObj`, `Papers.arxiv_2102_07976.rem3LowerObj`,
  `Papers.arxiv_2102_07976.strongConvexOn_rem3UpperObj`,
  `Papers.arxiv_2102_07976.rem3_unique_global_opt`,
  `Papers.arxiv_2102_07976.rem3_unique_bilevel_sol`,
  `Papers.arxiv_2102_07976.rem3_approx_minimizer_eq`,
  `Papers.arxiv_2102_07976.rem3_no_tendsto_true_opt`
- `Papers.arxiv_2102_07976.rem4RegLowerObj`,
  `Papers.arxiv_2102_07976.strongConvexOn_rem4RegLowerObj`,
  `Papers.arxiv_2102_07976.lowerSolSet_rem4RegLowerObj_eq`,
  `Papers.arxiv_2102_07976.rem4_unique_global_opt`,
  `Papers.arxiv_2102_07976.rem4_vanishing_reg_limit_ne_true_opt`
- `Papers.arxiv_2102_07976.φ_comb`, `Papers.arxiv_2102_07976.φ_comb_def`,
  `Papers.arxiv_2102_07976.bdaOneStage_gradient_eq`,
  `Papers.arxiv_2102_07976.bdaOneStage_finite_diff_tendsto`

## Source correspondence

- `bda_final.tex` (`arXiv:2102.07976v3`):
  - Section 3 (line 191): conference special case `β_k = (1 - μ α_k) / (1 - μ)`.
  - Section 7.1 (``, ``, ``, lines 1185–1287):
    pure LL gradient unrolling, Example 1, Remark 3, and Remark 4.
  - Section 7.3 (``, lines 1320–1336): One-stage BDA hypergradient and
    central finite-difference limit.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07976

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Convex-combination specialization and pure lower-level gradient descent -/

/-- When `β_k = (1 - μ α_k) / (1 - μ)` (`μ ≠ 1`) and `s_u = s_l = s`, `bdaStep` reduces to the
projected convex combination of the lower-level and upper-level forward gradient steps. -/
theorem bdaStep_eq_conference_scheme {n m : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin m)))
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {μ : ℝ} (hμ : μ ≠ 1) (s : ℝ) (α β : ℕ → ℝ) {k : ℕ}
    (hβ : β k = (1 - μ * α k) / (1 - μ))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    bdaStep Y F f μ s s α β k x y =
      Optimization.metricProj Y
        ((1 - μ * α k) • (y - s • gradient (f x) y) +
          (μ * α k) • (y - s • gradient (F x) y)) := by
  have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  rw [bdaStep_def, hβ]
  congr 1
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Pure lower-level gradient descent unrolling `y_{k+1}(x) = y_k(x) - s_l(k) ∇_y f(x, y_k(x))`
with variable step sizes `s_l` initialized at `y₀`. -/
noncomputable def llGradIter {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (s_l : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  | 0, _ => y₀
  | k + 1, x =>
      llGradIter f s_l y₀ k x - s_l k • gradient (f x) (llGradIter f s_l y₀ k x)

@[simp]
theorem llGradIter_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (s_l : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    llGradIter f s_l y₀ 0 x = y₀ := by rfl

@[simp]
theorem llGradIter_succ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (s_l : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    llGradIter f s_l y₀ (k + 1) x =
      llGradIter f s_l y₀ k x - s_l k • gradient (f x) (llGradIter f s_l y₀ k x) := by rfl

/-- Pure lower-level gradient descent coincides with unconstrained `bdaIter` when `μ = 0`,
`s_u = 0`, `s_l = 1`, `α = 0`, and `β = s_l`. -/
theorem llGradIter_eq_bdaIter {n m : ℕ}
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (s_l : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) :
    llGradIter f s_l y₀ = bdaIter Set.univ F f 0 0 1 (fun _ ↦ 0) s_l y₀ := by
  funext k x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [llGradIter_succ, bdaIter_univ_succ, ih]
    simp

/-! ### High-dimensional non-LLS counterexample (``) -/

/-- First `n`-coordinate block `y ∈ ℝ^n` of `w = (y, z) ∈ ℝ^{n+n}`. -/
def cexFst {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ w (Fin.castAdd n i)

/-- Last `n`-coordinate block `z ∈ ℝ^n` of `w = (y, z) ∈ ℝ^{n+n}`. -/
def cexSnd {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ w (Fin.natAdd n i)

/-- Block-pair constructor `(y, z) ∈ ℝ^{n+n}` from `y, z ∈ ℝ^n`. -/
def cexPair {n : ℕ} (y z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Fin.addCases (fun i ↦ y i) (fun i ↦ z i))

@[simp]
theorem cexFst_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    cexFst w i = w (Fin.castAdd n i) := by rfl

@[simp]
theorem cexSnd_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    cexSnd w i = w (Fin.natAdd n i) := by rfl

@[simp]
theorem cexFst_cexPair {n : ℕ} (y z : EuclideanSpace ℝ (Fin n)) :
    cexFst (cexPair y z) = y := by
  ext i
  exact Fin.addCases_left (motive := fun _ ↦ ℝ) (left := fun j ↦ y j) (right := fun j ↦ z j) i

@[simp]
theorem cexSnd_cexPair {n : ℕ} (y z : EuclideanSpace ℝ (Fin n)) :
    cexSnd (cexPair y z) = z := by
  ext i
  exact Fin.addCases_right (m := n) (n := n) (motive := fun _ ↦ ℝ)
    (left := fun j ↦ y j) (right := fun j ↦ z j) i

private theorem cexPair_ext {n : ℕ} {w₁ w₂ : EuclideanSpace ℝ (Fin (n + n))}
    (h1 : cexFst w₁ = cexFst w₂) (h2 : cexSnd w₁ = cexSnd w₂) : w₁ = w₂ := by
  ext k
  refine Fin.addCases (m := n) (n := n) (motive := fun j ↦ w₁ j = w₂ j)
    (fun i ↦ congr_fun (congr_arg WithLp.ofLp h1) i)
    (fun i ↦ congr_fun (congr_arg WithLp.ofLp h2) i) k

private theorem cexFst_zero (n : ℕ) : cexFst (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by
  ext i; rfl

private theorem cexSnd_zero (n : ℕ) : cexSnd (0 : EuclideanSpace ℝ (Fin (n + n))) = 0 := by
  ext i; rfl

private theorem cexFst_sub {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (n + n))) :
    cexFst (w₁ - w₂) = cexFst w₁ - cexFst w₂ := by
  ext i; rfl

private theorem cexSnd_sub {n : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (n + n))) :
    cexSnd (w₁ - w₂) = cexSnd w₁ - cexSnd w₂ := by
  ext i; rfl

private theorem cexFst_smul {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin (n + n))) :
    cexFst (c • w) = c • cexFst w := by
  ext i; rfl

private theorem cexSnd_smul {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin (n + n))) :
    cexSnd (c • w) = c • cexSnd w := by
  ext i; rfl

private theorem inner_eq_cexFst_add_cexSnd {n : ℕ}
    (w₁ w₂ : EuclideanSpace ℝ (Fin (n + n))) :
    ⟪w₁, w₂⟫_ℝ = ⟪cexFst w₁, cexFst w₂⟫_ℝ + ⟪cexSnd w₁, cexSnd w₂⟫_ℝ := by
  simp only [PiLp.inner_apply, cexFst_apply, cexSnd_apply]
  exact Fin.sum_univ_add _

private noncomputable def cexFstCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := cexFst
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Box constraint set `[-100, 100]^n ⊆ ℝ^n`. -/
def cexBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (-100 : ℝ) 100}

/-- Explicit set definition of `cexBox n`. -/
theorem cexBox_def (n : ℕ) :
    cexBox n = {x | ∀ i : Fin n, x i ∈ Set.Icc (-100 : ℝ) 100} := by rfl

@[simp]
theorem mem_cexBox_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cexBox n ↔ ∀ i : Fin n, x i ∈ Set.Icc (-100 : ℝ) 100 := by rfl

/-- All-ones vector `e = (1, …, 1) ∈ ℝ^n`. -/
def cexOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)

@[simp]
theorem cexOnes_apply {n : ℕ} (i : Fin n) : cexOnes n i = 1 := by rfl

/-- The all-ones vector `cexOnes n` belongs to `cexBox n`. -/
theorem cexOnes_mem_cexBox (n : ℕ) : cexOnes n ∈ cexBox n :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- Quartic upper-level objective `F(x, (y, z)) = ‖x - z‖^4 + ‖y - e‖^4` on `ℝ^n × ℝ^{n+n}`. -/
noncomputable def cexUpperObj (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  ‖x - cexSnd w‖ ^ 4 + ‖cexFst w - cexOnes n‖ ^ 4

@[simp]
theorem cexUpperObj_apply (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin (n + n))) :
    cexUpperObj n x w = ‖x - cexSnd w‖ ^ 4 + ‖cexFst w - cexOnes n‖ ^ 4 := by rfl

/-- Quadratic lower-level objective `f(x, (y, z)) = ‖y‖^2 / 2 - ⟪x, y⟫` on `ℝ^n × ℝ^{n+n}`. -/
noncomputable def cexLowerObj (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin (n + n))) : ℝ :=
  1 / 2 * ‖cexFst w‖ ^ 2 - ⟪x, cexFst w⟫_ℝ

@[simp]
theorem cexLowerObj_apply (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin (n + n))) :
    cexLowerObj n x w = 1 / 2 * ‖cexFst w‖ ^ 2 - ⟪x, cexFst w⟫_ℝ := by rfl

/-- Accumulated step-size factor `a_K := 1 - ∏_{k=0}^{K-1} (1 - s_l(k))`. -/
def cexStepFactor (s_l : ℕ → ℝ) (K : ℕ) : ℝ :=
  1 - ∏ k ∈ Finset.range K, (1 - s_l k)

@[simp]
theorem cexStepFactor_zero (s_l : ℕ → ℝ) : cexStepFactor s_l 0 = 0 := by
  simp [cexStepFactor]

/-- One-step recurrence `a_{K+1} = a_K - s_l(K) (a_K - 1)` for `cexStepFactor`. -/
theorem cexStepFactor_succ (s_l : ℕ → ℝ) (K : ℕ) :
    cexStepFactor s_l (K + 1) =
      cexStepFactor s_l K - s_l K * (cexStepFactor s_l K - 1) := by
  simp only [cexStepFactor, Finset.prod_range_succ]
  ring

/-- When every step size `s_l k` lies in `(0, 1)`, `cexStepFactor s_l K ∈ [0, 1]`. -/
theorem cexStepFactor_mem_Icc {s_l : ℕ → ℝ} (hs : ∀ k, s_l k ∈ Set.Ioo (0 : ℝ) 1) (K : ℕ) :
    cexStepFactor s_l K ∈ Set.Icc (0 : ℝ) 1 := by
  have hprod : 0 ≤ ∏ k ∈ Finset.range K, (1 - s_l k) ∧
      ∏ k ∈ Finset.range K, (1 - s_l k) ≤ 1 := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have h0 : 0 ≤ 1 - s_l k := sub_nonneg.mpr (hs k).2.le
      have h1 : 1 - s_l k ≤ 1 := sub_le_self 1 (hs k).1.le
      exact ⟨mul_nonneg ih.1 h0, (mul_le_of_le_one_right ih.1 h1).trans ih.2⟩
  exact ⟨by simp [cexStepFactor, hprod.2], by simp [cexStepFactor, hprod.1]⟩

/-- Characterization of the lower-level solution set for `cexLowerObj`: `w = (y, z)` minimizes
`cexLowerObj n x` iff `y = x` (`z ∈ ℝ^n` is unconstrained). -/
theorem mem_lowerSolSet_cexLowerObj_iff {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin (n + n))} :
    w ∈ lowerSolSet (cexLowerObj n) x ↔ cexFst w = x := by
  have hsq : ∀ u : EuclideanSpace ℝ (Fin n),
      1 / 2 * ‖u‖ ^ 2 - ⟪x, u⟫_ℝ = 1 / 2 * ‖u - x‖ ^ 2 - 1 / 2 * ‖x‖ ^ 2 := by
    intro u
    rw [norm_sub_sq_real, real_inner_comm]
    ring
  rw [mem_lowerSolSet_iff]
  constructor
  · intro hw
    have hle := hw (cexPair x 0)
    simp only [cexLowerObj_apply, cexFst_cexPair, hsq] at hle
    rw [sub_self, norm_zero] at hle
    have h0 : ‖cexFst w - x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro hwx w'
    simp only [cexLowerObj_apply, hwx, hsq]
    rw [sub_self, norm_zero]
    have : 0 ≤ 1 / 2 * ‖cexFst w' - x‖ ^ 2 := by positivity
    linarith

/-- For `0 < n`, `lowerSolSet (cexLowerObj n) x` is not a singleton. -/
theorem not_subsingleton_lowerSolSet_cexLowerObj {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ¬ (lowerSolSet (cexLowerObj n) x).Subsingleton := by
  intro hsub
  have h1 : cexPair x 0 ∈ lowerSolSet (cexLowerObj n) x := by
    rw [mem_lowerSolSet_cexLowerObj_iff, cexFst_cexPair]
  have h2 : cexPair x (cexOnes n) ∈ lowerSolSet (cexLowerObj n) x := by
    rw [mem_lowerSolSet_cexLowerObj_iff, cexFst_cexPair]
  have heq := congr_arg cexSnd (hsub h1 h2)
  rw [cexSnd_cexPair, cexSnd_cexPair] at heq
  have h01 := congr_fun (congr_arg WithLp.ofLp heq) ⟨0, hn⟩
  norm_num [cexOnes] at h01

/-- Optimistic value function `φ(x) = ‖x - e‖^4` for `(cexUpperObj n, cexLowerObj n)`. -/
theorem optimisticVal_cex_eq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    optimisticVal Set.univ (cexUpperObj n) (cexLowerObj n) x = ‖x - cexOnes n‖ ^ 4 := by
  have hw₀ : cexPair x x ∈ Set.univ ∩ lowerSolSet (cexLowerObj n) x :=
    ⟨trivial, mem_lowerSolSet_cexLowerObj_iff.mpr (cexFst_cexPair x x)⟩
  have hbdd : BddBelow (cexUpperObj n x '' (Set.univ ∩ lowerSolSet (cexLowerObj n) x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    dsimp only [cexUpperObj]
    positivity
  apply le_antisymm
  · have hle := optimisticVal_le hbdd hw₀.1 hw₀.2
    simpa [cexUpperObj] using hle
  · apply le_optimisticVal ⟨cexPair x x, hw₀⟩
    intro w _ hwS
    rw [cexUpperObj_apply, mem_lowerSolSet_cexLowerObj_iff.mp hwS]
    have : 0 ≤ ‖x - cexSnd w‖ ^ 4 := by positivity
    linarith

/-- Unique upper-level global minimizer `x* = e` of `optimisticVal` on `cexBox n`. -/
theorem cex_unique_global_opt (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (x ∈ cexBox n ∧
      IsMinOn (optimisticVal Set.univ (cexUpperObj n) (cexLowerObj n)) (cexBox n) x) ↔
      x = cexOnes n := by
  constructor
  · rintro ⟨_, hmin⟩
    have hle := isMinOn_iff.mp hmin (cexOnes n) (cexOnes_mem_cexBox n)
    rw [optimisticVal_cex_eq, optimisticVal_cex_eq, sub_self, norm_zero] at hle
    have h0 : ‖x - cexOnes n‖ ^ 4 = 0 := le_antisymm (by linarith) (by positivity)
    have hn0 : ‖x - cexOnes n‖ = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp h0
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  · rintro rfl
    refine ⟨cexOnes_mem_cexBox n, isMinOn_iff.mpr fun x' _ ↦ ?_⟩
    rw [optimisticVal_cex_eq, optimisticVal_cex_eq, sub_self, norm_zero,
      zero_pow (by decide : 4 ≠ 0)]
    positivity

/-- Unique joint optimistic bi-level solution `(x*, y*, z*) = (e, e, e)` for
`(cexUpperObj n, cexLowerObj n)` on `cexBox n × ℝ^{n+n}`. -/
theorem cex_unique_bilevel_sol (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin (n + n))) :
    (x ∈ cexBox n ∧
      IsMinOn (optimisticVal Set.univ (cexUpperObj n) (cexLowerObj n)) (cexBox n) x ∧
      w ∈ lowerSolSet (cexLowerObj n) x ∧
      cexUpperObj n x w = optimisticVal Set.univ (cexUpperObj n) (cexLowerObj n) x) ↔
      (x = cexOnes n ∧ w = cexPair (cexOnes n) (cexOnes n)) := by
  constructor
  · rintro ⟨hxBox, hmin, hwS, hval⟩
    have hx : x = cexOnes n := (cex_unique_global_opt n x).mp ⟨hxBox, hmin⟩
    subst hx
    have hfst : cexFst w = cexOnes n := mem_lowerSolSet_cexLowerObj_iff.mp hwS
    rw [cexUpperObj_apply, hfst, optimisticVal_cex_eq, sub_self, norm_zero,
      zero_pow (by decide : 4 ≠ 0), add_zero] at hval
    have hsnd : cexSnd w = cexOnes n := by
      have hn0 : ‖cexOnes n - cexSnd w‖ = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hval
      exact (sub_eq_zero.mp (norm_eq_zero.mp hn0)).symm
    exact ⟨rfl, cexPair_ext (by simpa using hfst) (by simpa using hsnd)⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨hxBox, hmin⟩ := (cex_unique_global_opt n (cexOnes n)).mpr rfl
    refine ⟨hxBox, hmin, mem_lowerSolSet_cexLowerObj_iff.mpr (cexFst_cexPair _ _), ?_⟩
    simp [cexUpperObj_apply, optimisticVal_cex_eq]

private theorem gradient_cexLowerObj_eq {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin (n + n))) :
    gradient (cexLowerObj n x) w = cexPair (cexFst w - x) 0 := by
  have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (n + n)) ↦ 1 / 2 * ‖cexFst v‖ ^ 2)
      ((innerSL ℝ (cexFst w)).comp (cexFstCLM n)) w := by
    have hfn : (fun v : EuclideanSpace ℝ (Fin (n + n)) ↦ 1 / 2 * ‖cexFst v‖ ^ 2) =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2) ∘ cexFstCLM n := by
      ext v; simp [cexFstCLM]; ring
    rw [hfn]
    exact ((TauCeti.hasLipschitzGrad_half_norm_sq).hasFDerivAt (cexFst w)).comp w
      (cexFstCLM n).hasFDerivAt
  have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (n + n)) ↦ ⟪x, cexFst v⟫_ℝ)
      ((innerSL ℝ x).comp (cexFstCLM n)) w :=
    (innerSL ℝ x).hasFDerivAt.comp w (cexFstCLM n).hasFDerivAt
  have hgrad : HasGradientAt (cexLowerObj n x) (cexPair (cexFst w - x) 0) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h1.sub h2).congr_fderiv ?_
    ext v
    have hclm : cexFstCLM n v = cexFst v := rfl
    simp [InnerProductSpace.toDual_apply_apply, hclm, inner_eq_cexFst_add_cexSnd, inner_sub_left]
  exact hgrad.gradient

/-- Closed-form lower-level gradient descent iterates `(y_K, z_K) = (a_K x, 0)` and approximated
objective `φ_K(x) = ‖x‖^4 + ‖a_K x - e‖^4` for `(cexUpperObj n, cexLowerObj n)`. -/
theorem llGradIter_cexLowerObj_eq (n : ℕ) (s_l : ℕ → ℝ) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    llGradIter (cexLowerObj n) s_l 0 K x = cexPair (cexStepFactor s_l K • x) 0 ∧
    cexFst (llGradIter (cexLowerObj n) s_l 0 K x) = cexStepFactor s_l K • x ∧
    cexSnd (llGradIter (cexLowerObj n) s_l 0 K x) = 0 ∧
    approxVal (cexUpperObj n) (llGradIter (cexLowerObj n) s_l 0) K x =
      ‖x‖ ^ 4 + ‖cexStepFactor s_l K • x - cexOnes n‖ ^ 4 := by
  have hiter : llGradIter (cexLowerObj n) s_l 0 K x = cexPair (cexStepFactor s_l K • x) 0 := by
    induction K with
    | zero =>
      apply cexPair_ext <;> simp [cexFst_zero, cexSnd_zero]
    | succ K ih =>
      rw [llGradIter_succ, ih, gradient_cexLowerObj_eq, cexFst_cexPair, cexStepFactor_succ]
      apply cexPair_ext
      · rw [cexFst_sub, cexFst_smul, cexFst_cexPair, cexFst_cexPair, cexFst_cexPair]
        ext i
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · simp [cexSnd_sub, cexSnd_smul]
  refine ⟨hiter, ?_, ?_, ?_⟩
  · rw [hiter, cexFst_cexPair]
  · rw [hiter, cexSnd_cexPair]
  · simp [approxVal_apply, hiter]

/-- Quartic polynomial lower bound `3 / 4 ≤ 1 + (a - 1)^3 * a` for every `a ∈ [0, 1]`. -/
theorem cex_cubic_lower_bound {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    3 / 4 ≤ 1 + (a - 1) ^ 3 * a := by
  rcases ha with ⟨ha0, ha1⟩
  have hid : (1 + (a - 1) ^ 3 * a) - 3 / 4 =
      (a - 1 / 2) ^ 2 + a ^ 2 * (1 - a) * (2 - a) := by ring
  have hnn : 0 ≤ (a - 1 / 2) ^ 2 + a ^ 2 * (1 - a) * (2 - a) :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
  linarith

private theorem hasFDerivAt_norm_pow_four {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4)
      ((4 * ‖u‖ ^ 2) • innerSL ℝ u) u := by
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ u) u := by
    have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq
      (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt u
    have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
        fun x ↦ (2 : ℝ) * (‖x‖ ^ 2 / 2) := by ext x; ring
    rw [hfn]
    exact hhalf.const_smul (2 : ℝ)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (‖u‖ ^ 2) ^ 1) (‖u‖ ^ 2) :=
    hasDerivAt_pow 2 (‖u‖ ^ 2)
  have hcomp := hpow.comp_hasFDerivAt u hsq
  have hfn4 : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4) =
      (fun t : ℝ ↦ t ^ 2) ∘ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
    ext x; dsimp; ring
  rw [hfn4]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, pow_one, smul_eq_mul]
  ring

/-- First-order stationarity equation `(4 ‖x*‖^2) x* + (4 a ‖a x* - e‖^2) (a x* - e) = 0` at any
interior box minimizer `x* ∈ (-100, 100)^n` of the approximated objective `φ_K`. -/
theorem cex_first_order_optimality {n : ℕ} {s_l : ℕ → ℝ} {K : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxOpen : ∀ i : Fin n, xStar i ∈ Set.Ioo (-100 : ℝ) 100)
    (hmin : IsMinOn (approxVal (cexUpperObj n) (llGradIter (cexLowerObj n) s_l 0) K)
      (cexBox n) xStar) :
    let a := cexStepFactor s_l K
    (4 * ‖xStar‖ ^ 2) • xStar +
      (4 * a * ‖a • xStar - cexOnes n‖ ^ 2) • (a • xStar - cexOnes n) = 0 := by
  intro a
  set φK := approxVal (cexUpperObj n) (llGradIter (cexLowerObj n) s_l 0) K
  have hφK_eq : φK = fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ 4 + ‖a • x - cexOnes n‖ ^ 4 :=
    funext fun x ↦ (llGradIter_cexLowerObj_eq n s_l K x).2.2.2
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (-100 : ℝ) 100} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (-100 : ℝ) 100} =
        ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioo (-100 : ℝ) 100 := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (PiLp.continuous_apply 2 _ i).isOpen_preimage _ isOpen_Ioo
  have hbox_nhds : cexBox n ∈ 𝓝 xStar :=
    Filter.mem_of_superset (hopen.mem_nhds hxOpen) fun x hx i ↦ Set.Ioo_subset_Icc_self (hx i)
  have hloc : IsLocalMin φK xStar := hmin.isLocalMin hbox_nhds
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ a • x - cexOnes n)
      (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) xStar :=
    (((hasFDerivAt_id xStar).const_smul a).sub
      (hasFDerivAt_const (cexOnes n) xStar)).congr_fderiv (by ext v; simp)
  have hfd2 := (hasFDerivAt_norm_pow_four (a • xStar - cexOnes n)).comp xStar hlin
  have hfd : HasFDerivAt φK
      (innerSL ℝ ((4 * ‖xStar‖ ^ 2) • xStar +
        (4 * a * ‖a • xStar - cexOnes n‖ ^ 2) • (a • xStar - cexOnes n))) xStar := by
    rw [hφK_eq]
    refine ((hasFDerivAt_norm_pow_four xStar).add hfd2).congr_fderiv ?_
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_add_left,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hfderiv0 : innerSL ℝ ((4 * ‖xStar‖ ^ 2) • xStar +
      (4 * a * ‖a • xStar - cexOnes n‖ ^ 2) • (a • xStar - cexOnes n)) = 0 := by
    rw [← hfd.fderiv, hloc.fderiv_eq_zero]
  have hinn0 := congr_arg (fun L ↦ L ((4 * ‖xStar‖ ^ 2) • xStar +
      (4 * a * ‖a • xStar - cexOnes n‖ ^ 2) • (a • xStar - cexOnes n))) hfderiv0
  simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at hinn0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinn0)

/-- For `0 < n` and any variable step sizes `s_l k ∈ (0, 1)`, if `x_K^*` minimizes the
pure-lower-level-gradient approximated objective `φ_K` on `cexBox n` for every `K`, then
`cexOnes n` is not a cluster point of `x_K^*` (no subsequence converges to the true global
minimizer `e`). -/
theorem cex_no_subseq_tendsto_true_opt {n : ℕ} (hn : 0 < n)
    {s_l : ℕ → ℝ} (hs : ∀ k, s_l k ∈ Set.Ioo (0 : ℝ) 1)
    {xStar : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxMin : ∀ K, IsMinOn (approxVal (cexUpperObj n) (llGradIter (cexLowerObj n) s_l 0) K)
      (cexBox n) (xStar K)) :
    ¬ MapClusterPt (cexOnes n) atTop xStar := by
  intro hclus
  obtain ⟨φ, hφ, hx_lim⟩ := hclus.tendsto_subseq
  have ha_mem : ∀ l, cexStepFactor s_l (φ l) ∈ Set.Icc (0 : ℝ) 1 :=
    fun l ↦ cexStepFactor_mem_Icc hs (φ l)
  obtain ⟨aBar, haBar, ψ, hψ, ha_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
  set K_m : ℕ → ℕ := fun m ↦ φ (ψ m)
  have hxKm_lim : Tendsto (fun m ↦ xStar (K_m m)) atTop (𝓝 (cexOnes n)) :=
    hx_lim.comp hψ.tendsto_atTop
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (-100 : ℝ) 100} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (-100 : ℝ) 100} =
        ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioo (-100 : ℝ) 100 := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (PiLp.continuous_apply 2 _ i).isOpen_preimage _ isOpen_Ioo
  have he_open : cexOnes n ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo (-100 : ℝ) 100} :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hev_eq0 : ∀ᶠ m in atTop,
      (4 * ‖xStar (K_m m)‖ ^ 2) • xStar (K_m m) +
        (4 * cexStepFactor s_l (K_m m) *
          ‖cexStepFactor s_l (K_m m) • xStar (K_m m) - cexOnes n‖ ^ 2) •
          (cexStepFactor s_l (K_m m) • xStar (K_m m) - cexOnes n) = 0 := by
    filter_upwards [hxKm_lim.eventually (hopen.mem_nhds he_open)] with m hm
    exact cex_first_order_optimality hm (hxMin (K_m m))
  set e := cexOnes n
  have hsub_lim : Tendsto (fun m ↦ cexStepFactor s_l (K_m m) • xStar (K_m m) - e)
      atTop (𝓝 (aBar • e - e)) :=
    (ha_lim.smul hxKm_lim).sub tendsto_const_nhds
  have hlhs_lim : Tendsto
      (fun m ↦ (4 * ‖xStar (K_m m)‖ ^ 2) • xStar (K_m m) +
        (4 * cexStepFactor s_l (K_m m) *
          ‖cexStepFactor s_l (K_m m) • xStar (K_m m) - e‖ ^ 2) •
          (cexStepFactor s_l (K_m m) • xStar (K_m m) - e))
      atTop
      (𝓝 ((4 * ‖e‖ ^ 2) • e +
        (4 * aBar * ‖aBar • e - e‖ ^ 2) • (aBar • e - e))) :=
    ((tendsto_const_nhds.mul (hxKm_lim.norm.pow 2)).smul hxKm_lim).add
      (((tendsto_const_nhds.mul ha_lim).mul (hsub_lim.norm.pow 2)).smul hsub_lim)
  have hzero_lim : Tendsto
      (fun m ↦ (4 * ‖xStar (K_m m)‖ ^ 2) • xStar (K_m m) +
        (4 * cexStepFactor s_l (K_m m) *
          ‖cexStepFactor s_l (K_m m) • xStar (K_m m) - e‖ ^ 2) •
          (cexStepFactor s_l (K_m m) • xStar (K_m m) - e))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hev_eq0.mono fun _ hm ↦ hm.symm)
  have hlim_eq : (4 * ‖e‖ ^ 2) • e + (4 * aBar * ‖aBar • e - e‖ ^ 2) • (aBar • e - e) = 0 :=
    tendsto_nhds_unique hlhs_lim hzero_lim
  have hae : aBar • e - e = (aBar - 1) • e := by rw [sub_smul, one_smul]
  have hnorm_ae : ‖aBar • e - e‖ ^ 2 = (aBar - 1) ^ 2 * ‖e‖ ^ 2 := by
    rw [hae, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcoord := congr_fun (congr_arg WithLp.ofLp hlim_eq) ⟨0, hn⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    hnorm_ae, smul_eq_mul, e, cexOnes_apply] at hcoord
  have hfactor : 4 * ‖cexOnes n‖ ^ 2 * (1 + (aBar - 1) ^ 3 * aBar) = 0 := by linarith
  have he_ne : cexOnes n ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hn⟩
    norm_num [cexOnes] at this
  have hnorm_pos : 0 < ‖cexOnes n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he_ne)
  have hcub := cex_cubic_lower_bound haBar
  nlinarith

/-! ### Failure under strongly convex upper-level objective (``) -/

/-- Strongly convex upper-level objective `F(x, y) = (x_0 - y_1)^2 / 2 + (y_0 - 1)^2 / 2` on
`ℝ^1 × ℝ^2`. -/
noncomputable def rem3UpperObj
    (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * (x 0 - y 1) ^ 2 + 1 / 2 * (y 0 - 1) ^ 2

/-- Non-singleton-minimizer lower-level objective `f(x, y) = y_0^2 / 2 - x_0 y_0` on
`ℝ^1 × ℝ^2`. -/
noncomputable def rem3LowerObj
    (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * (y 0) ^ 2 - x 0 * y 0

/-- For every `x`, `rem3UpperObj x` is `1`-strongly convex on `ℝ^2`. -/
theorem strongConvexOn_rem3UpperObj (x : EuclideanSpace ℝ (Fin 1)) :
    StrongConvexOn Set.univ 1 (rem3UpperObj x) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  have hnorm2 : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [rem3UpperObj, hnorm2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  rw [hb]
  linarith

/-- Lower-level minimizer characterization for `rem3LowerObj`: `y ∈ S(x)` iff `y_0 = x_0`. -/
theorem mem_lowerSolSet_rem3LowerObj_iff
    {x : EuclideanSpace ℝ (Fin 1)} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ lowerSolSet rem3LowerObj x ↔ y 0 = x 0 := by
  have hsq : ∀ t : ℝ, 1 / 2 * t ^ 2 - x 0 * t = 1 / 2 * (t - x 0) ^ 2 - 1 / 2 * (x 0) ^ 2 := by
    intro t; ring
  rw [mem_lowerSolSet_iff]
  constructor
  · intro hy
    have hle := hy (WithLp.toLp 2 ![x 0, 0])
    simp only [rem3LowerObj, Matrix.cons_val_zero, hsq, sub_self] at hle
    have h0 : (y 0 - x 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro hy0 y'
    simp only [rem3LowerObj, hy0, hsq, sub_self]
    nlinarith [sq_nonneg (y' 0 - x 0)]

/-- Optimistic value function `φ(x) = (x_0 - 1)^2 / 2` for `(rem3UpperObj, rem3LowerObj)`. -/
theorem optimisticVal_rem3_eq (x : EuclideanSpace ℝ (Fin 1)) :
    optimisticVal Set.univ rem3UpperObj rem3LowerObj x = 1 / 2 * (x 0 - 1) ^ 2 := by
  set yOpt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 0]
  have hyOpt : yOpt ∈ Set.univ ∩ lowerSolSet rem3LowerObj x :=
    ⟨trivial, mem_lowerSolSet_rem3LowerObj_iff.mpr rfl⟩
  have hbdd : BddBelow (rem3UpperObj x '' (Set.univ ∩ lowerSolSet rem3LowerObj x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    dsimp only [rem3UpperObj]; positivity
  apply le_antisymm
  · have hle := optimisticVal_le hbdd hyOpt.1 hyOpt.2
    simpa [rem3UpperObj, yOpt] using hle
  · apply le_optimisticVal ⟨yOpt, hyOpt⟩
    intro y _ hyS
    rw [rem3UpperObj, mem_lowerSolSet_rem3LowerObj_iff.mp hyS]
    nlinarith [sq_nonneg (x 0 - y 1)]

/-- Unique upper-level global minimizer `x* = (1)` of `(rem3UpperObj, rem3LowerObj)` on
`[-100, 100]`. -/
theorem rem3_unique_global_opt (x : EuclideanSpace ℝ (Fin 1)) :
    (x ∈ cexBox 1 ∧
      IsMinOn (optimisticVal Set.univ rem3UpperObj rem3LowerObj) (cexBox 1) x) ↔
      x = cexOnes 1 := by
  constructor
  · rintro ⟨_, hmin⟩
    have hle := isMinOn_iff.mp hmin (cexOnes 1) (cexOnes_mem_cexBox 1)
    rw [optimisticVal_rem3_eq, optimisticVal_rem3_eq, cexOnes_apply, sub_self] at hle
    have h0 : (x 0 - 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    ext i
    rw [Subsingleton.elim i 0, cexOnes_apply]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl
    refine ⟨cexOnes_mem_cexBox 1, isMinOn_iff.mpr fun x' _ ↦ ?_⟩
    rw [optimisticVal_rem3_eq, optimisticVal_rem3_eq, cexOnes_apply, sub_self]
    nlinarith [sq_nonneg (x' 0 - 1)]

/-- Unique joint optimistic bi-level solution `x* = (1)`, `y* = (1, 1)` for
`(rem3UpperObj, rem3LowerObj)` on `cexBox 1 × ℝ^2`. -/
theorem rem3_unique_bilevel_sol
    (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ cexBox 1 ∧
      IsMinOn (optimisticVal Set.univ rem3UpperObj rem3LowerObj) (cexBox 1) x ∧
      y ∈ lowerSolSet rem3LowerObj x ∧
      rem3UpperObj x y = optimisticVal Set.univ rem3UpperObj rem3LowerObj x) ↔
      (x = cexOnes 1 ∧ y = WithLp.toLp 2 ![1, 1]) := by
  constructor
  · rintro ⟨hxBox, hmin, hyS, hval⟩
    have hx : x = cexOnes 1 := (rem3_unique_global_opt x).mp ⟨hxBox, hmin⟩
    subst hx
    have hy0 : y 0 = 1 := by simpa using mem_lowerSolSet_rem3LowerObj_iff.mp hyS
    rw [rem3UpperObj, optimisticVal_rem3_eq, hy0, cexOnes_apply, sub_self] at hval
    have hy1_sq : (1 - y 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have hy1 : y 1 = 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp hy1_sq)).symm
    refine ⟨rfl, ?_⟩
    ext i; fin_cases i
    · simpa using hy0
    · simpa using hy1
  · rintro ⟨rfl, rfl⟩
    obtain ⟨hxBox, hmin⟩ := (rem3_unique_global_opt (cexOnes 1)).mpr rfl
    refine ⟨hxBox, hmin, mem_lowerSolSet_rem3LowerObj_iff.mpr rfl, ?_⟩
    simp [rem3UpperObj, optimisticVal_rem3_eq]

private theorem gradient_rem3LowerObj_eq
    (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) :
    gradient (rem3LowerObj x) y = WithLp.toLp 2 ![y 0 - x 0, 0] := by
  have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (y 0) ^ 1) (y 0) := hasDerivAt_pow 2 (y 0)
  have hcomp := hpow.comp_hasFDerivAt y hc0
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2)
      ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    hcomp.congr_fderiv (by ext v; simp)
  have hfd : HasFDerivAt (rem3LowerObj x)
      ((1 / 2 : ℝ) • ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
        (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    (hsq.const_smul (1 / 2 : ℝ)).sub (hc0.const_smul (x 0))
  have hgrad : HasGradientAt (rem3LowerObj x) (WithLp.toLp 2 ![y 0 - x 0, 0]) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_apply, smul_apply,
      EuclideanSpace.proj, PiLp.proj_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  exact hgrad.gradient

/-- Closed-form iterates `y_K(x) = (a_K x_0, 0)` and unique global minimizer
`x_K^* = a_K / (1 + a_K^2) ≤ 1 / 2` of the approximated problem for
`(rem3UpperObj, rem3LowerObj)`. -/
theorem rem3_approx_minimizer_eq (s_l : ℕ → ℝ) (K : ℕ) :
    let a := cexStepFactor s_l K
    let xOpt : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (a / (1 + a ^ 2))
    (∀ x, llGradIter rem3LowerObj s_l 0 K x = WithLp.toLp 2 ![a * x 0, 0]) ∧
    xOpt ∈ cexBox 1 ∧ xOpt 0 ≤ 1 / 2 ∧
    ∀ x ∈ cexBox 1,
      IsMinOn (approxVal rem3UpperObj (llGradIter rem3LowerObj s_l 0) K) (cexBox 1) x ↔
        x = xOpt := by
  intro a xOpt
  have hiter : ∀ x, llGradIter rem3LowerObj s_l 0 K x =
      WithLp.toLp 2 ![cexStepFactor s_l K * x 0, 0] := by
    intro x
    induction K with
    | zero =>
      ext i; fin_cases i <;> simp
    | succ K ih =>
      rw [llGradIter_succ, ih, gradient_rem3LowerObj_eq, cexStepFactor_succ]
      ext i
      fin_cases i
      · change cexStepFactor s_l K * x 0 - s_l K * (cexStepFactor s_l K * x 0 - x 0) =
          (cexStepFactor s_l K - s_l K * (cexStepFactor s_l K - 1)) * x 0
        ring
      · simp
  have hden : 0 < 1 + a ^ 2 := by positivity
  have ha_ub : a / (1 + a ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden two_pos]
    nlinarith [sq_nonneg (a - 1)]
  have ha_lb : -1 / 2 ≤ a / (1 + a ^ 2) := by
    rw [div_le_div_iff₀ two_pos hden]
    nlinarith [sq_nonneg (a + 1)]
  have hxOpt0 : xOpt 0 = a / (1 + a ^ 2) := by simp [xOpt]
  have hxOptBox : xOpt ∈ cexBox 1 := by
    intro i
    rw [Subsingleton.elim i 0]
    exact ⟨by linarith [hxOpt0], by linarith [hxOpt0]⟩
  have hval : ∀ x : EuclideanSpace ℝ (Fin 1),
      approxVal rem3UpperObj (llGradIter rem3LowerObj s_l 0) K x =
        1 / 2 * (1 + a ^ 2) * (x 0 - a / (1 + a ^ 2)) ^ 2 + 1 / (2 * (1 + a ^ 2)) := by
    intro x
    rw [approxVal_apply, hiter x]
    simp only [rem3UpperObj, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    have hne : 1 + a ^ 2 ≠ 0 := hden.ne'
    field_simp
    ring
  refine ⟨hiter, hxOptBox, by linarith [hxOpt0], fun x _ ↦ ?_⟩
  constructor
  · intro hmin
    have hle := isMinOn_iff.mp hmin xOpt hxOptBox
    rw [hval x, hval xOpt, hxOpt0, sub_self] at hle
    have hsq0 : (1 + a ^ 2) * (x 0 - a / (1 + a ^ 2)) ^ 2 ≤ 0 := by linarith
    have h0 : (x 0 - a / (1 + a ^ 2)) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq0 hden) (sq_nonneg _)
    ext i
    rw [Subsingleton.elim i 0, hxOpt0]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl
    refine isMinOn_iff.mpr fun x' _ ↦ ?_
    rw [hval xOpt, hval x', hxOpt0, sub_self]
    have : 0 ≤ 1 / 2 * (1 + a ^ 2) * (x' 0 - a / (1 + a ^ 2)) ^ 2 := by positivity
    linarith

/-- Every sequence `x_K^*` of global minimizers of the approximated problem for
`(rem3UpperObj, rem3LowerObj)` satisfies `‖x_K^* - x*‖ ≥ 1 / 2` for all `K` and has no
subsequence converging to `x* = cexOnes 1`. -/
theorem rem3_no_tendsto_true_opt (s_l : ℕ → ℝ)
    {xStar : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hxBox : ∀ K, xStar K ∈ cexBox 1)
    (hxMin : ∀ K, IsMinOn (approxVal rem3UpperObj (llGradIter rem3LowerObj s_l 0) K)
      (cexBox 1) (xStar K)) :
    (∀ K, 1 / 2 ≤ ‖xStar K - cexOnes 1‖) ∧ ¬ MapClusterPt (cexOnes 1) atTop xStar := by
  have hdist : ∀ K, 1 / 2 ≤ ‖xStar K - cexOnes 1‖ := by
    intro K
    obtain ⟨_, _, hub, hiff⟩ := rem3_approx_minimizer_eq s_l K
    have heq := (hiff (xStar K) (hxBox K)).mp (hxMin K)
    have hle : xStar K 0 ≤ 1 / 2 := heq ▸ hub
    have hn : ‖xStar K - cexOnes 1‖ = |xStar K 0 - 1| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [hn, abs_of_neg (by linarith)]
    linarith
  refine ⟨hdist, fun hclus ↦ ?_⟩
  obtain ⟨φ, _, hlim⟩ := hclus.tendsto_subseq
  have hev := (Metric.tendsto_nhds.mp hlim) (1 / 4) (by norm_num)
  obtain ⟨m, hm⟩ := hev.exists
  rw [dist_eq_norm] at hm
  dsimp only [Function.comp_apply] at hm
  linarith [hdist (φ m)]

/-! ### Failure of vanishing strongly convex quadratic regularization -/

/-- Quadratically regularized lower-level objective
`f_ε(x, y) = y_0^2 / 2 + ε y_1^2 / 2 - x_0 y_0`. -/
noncomputable def rem4RegLowerObj (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * (y 0) ^ 2 + 1 / 2 * ε * (y 1) ^ 2 - x 0 * y 0

/-- For every `ε : ℝ`, `rem4RegLowerObj ε x` is `min 1 ε`-strongly convex on `ℝ^2`
(hence strongly convex whenever `0 < ε`). -/
theorem strongConvexOn_rem4RegLowerObj (ε : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    StrongConvexOn Set.univ (min 1 ε) (rem4RegLowerObj ε x) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hnorm2 : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [rem4RegLowerObj, hnorm2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  set m := min (1 : ℝ) ε
  have hm1 : 0 ≤ 1 - m := sub_nonneg.mpr (min_le_left 1 ε)
  have hm2 : 0 ≤ ε - m := sub_nonneg.mpr (min_le_right 1 ε)
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  have hdiff :
      (a * (1 / 2 * (y₁ 0) ^ 2 + 1 / 2 * ε * (y₁ 1) ^ 2 - x 0 * y₁ 0 -
          m / 2 * ((y₁ 0) ^ 2 + (y₁ 1) ^ 2)) +
        (1 - a) * (1 / 2 * (y₂ 0) ^ 2 + 1 / 2 * ε * (y₂ 1) ^ 2 - x 0 * y₂ 0 -
          m / 2 * ((y₂ 0) ^ 2 + (y₂ 1) ^ 2))) -
      (1 / 2 * (a * y₁ 0 + (1 - a) * y₂ 0) ^ 2 +
        1 / 2 * ε * (a * y₁ 1 + (1 - a) * y₂ 1) ^ 2 -
        x 0 * (a * y₁ 0 + (1 - a) * y₂ 0) -
        m / 2 * ((a * y₁ 0 + (1 - a) * y₂ 0) ^ 2 + (a * y₁ 1 + (1 - a) * y₂ 1) ^ 2)) =
      1 / 2 * a * (1 - a) * ((1 - m) * (y₁ 0 - y₂ 0) ^ 2 + (ε - m) * (y₁ 1 - y₂ 1) ^ 2) := by
    ring
  have hnn : 0 ≤ 1 / 2 * a * (1 - a) *
      ((1 - m) * (y₁ 0 - y₂ 0) ^ 2 + (ε - m) * (y₁ 1 - y₂ 1) ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (add_nonneg (mul_nonneg hm1 (sq_nonneg _)) (mul_nonneg hm2 (sq_nonneg _)))
  linarith

/-- For every `ε > 0`, `rem4RegLowerObj ε x` has unique singleton minimizer `(x_0, 0)`. -/
theorem lowerSolSet_rem4RegLowerObj_eq {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 1)) :
    lowerSolSet (rem4RegLowerObj ε) x = {WithLp.toLp 2 ![x 0, 0]} := by
  have hid : ∀ y : EuclideanSpace ℝ (Fin 2), rem4RegLowerObj ε x y =
      1 / 2 * (y 0 - x 0) ^ 2 + 1 / 2 * ε * (y 1) ^ 2 - 1 / 2 * (x 0) ^ 2 := by
    intro y; dsimp only [rem4RegLowerObj]; ring
  ext y
  simp only [mem_lowerSolSet_iff, mem_singleton_iff, hid]
  constructor
  · intro hy
    have hle := hy (WithLp.toLp 2 ![x 0, 0])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self] at hle
    have hsum : 1 / 2 * (y 0 - x 0) ^ 2 + 1 / 2 * ε * (y 1) ^ 2 ≤ 0 := by linarith
    have hy0_sq : (y 0 - x 0) ^ 2 = 0 := by
      have : 0 ≤ 1 / 2 * ε * (y 1) ^ 2 := by positivity
      exact le_antisymm (by linarith) (sq_nonneg _)
    have hy1_sq : (y 1) ^ 2 = 0 := by
      have : 0 ≤ 1 / 2 * (y 0 - x 0) ^ 2 := by positivity
      have hmul : ε * (y 1) ^ 2 ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hmul hε) (sq_nonneg _)
    ext i; fin_cases i
    · simpa using sub_eq_zero.mp (sq_eq_zero_iff.mp hy0_sq)
    · simpa using sq_eq_zero_iff.mp hy1_sq
  · rintro rfl y'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    have : 0 ≤ 1 / 2 * (y' 0 - x 0) ^ 2 + 1 / 2 * ε * (y' 1) ^ 2 := by positivity
    linarith

/-- For every `ε > 0`, the regularized problem `(rem3UpperObj, rem4RegLowerObj ε)` has optimistic
value `(x_0 - 1 / 2)^2 + 1 / 4` and unique global solution `x*(ε) = (1 / 2)`,
`y*(ε) = (1 / 2, 0)` independently of `ε > 0`. -/
theorem rem4_unique_global_opt {ε : ℝ} (hε : 0 < ε) :
    let xHalf : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    let yHalf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    (∀ x, optimisticVal Set.univ rem3UpperObj (rem4RegLowerObj ε) x =
      (x 0 - 1 / 2) ^ 2 + 1 / 4) ∧
    (∀ x y, (x ∈ cexBox 1 ∧
      IsMinOn (optimisticVal Set.univ rem3UpperObj (rem4RegLowerObj ε)) (cexBox 1) x ∧
      y ∈ lowerSolSet (rem4RegLowerObj ε) x) ↔ (x = xHalf ∧ y = yHalf)) := by
  intro xHalf yHalf
  have hopt : ∀ x, optimisticVal Set.univ rem3UpperObj (rem4RegLowerObj ε) x =
      (x 0 - 1 / 2) ^ 2 + 1 / 4 := by
    intro x
    rw [optimisticVal_def, lowerSolSet_rem4RegLowerObj_eq hε x, univ_inter,
      image_singleton, csInf_singleton]
    simp only [rem3UpperObj, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    ring
  have hxHalf0 : xHalf 0 = 1 / 2 := by simp [xHalf]
  have hxHalfBox : xHalf ∈ cexBox 1 := by
    intro i; rw [Subsingleton.elim i 0, hxHalf0]; exact ⟨by norm_num, by norm_num⟩
  refine ⟨hopt, fun x y ↦ ?_⟩
  constructor
  · rintro ⟨_, hmin, hy⟩
    have hle := isMinOn_iff.mp hmin xHalf hxHalfBox
    rw [hopt x, hopt xHalf, hxHalf0, sub_self] at hle
    have h0 : (x 0 - 1 / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have hx_eq : x = xHalf := by
      ext i; rw [Subsingleton.elim i 0, hxHalf0]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    subst hx_eq
    rw [lowerSolSet_rem4RegLowerObj_eq hε xHalf, mem_singleton_iff] at hy
    refine ⟨rfl, hy.trans ?_⟩
    ext i; fin_cases i <;> simp [hxHalf0, yHalf]
  · rintro ⟨rfl, rfl⟩
    refine ⟨hxHalfBox, isMinOn_iff.mpr fun x' _ ↦ ?_, ?_⟩
    · rw [hopt xHalf, hopt x', hxHalf0, sub_self]
      nlinarith [sq_nonneg (x' 0 - 1 / 2)]
    · rw [lowerSolSet_rem4RegLowerObj_eq hε xHalf, mem_singleton_iff]
      ext i; fin_cases i <;> simp [hxHalf0, yHalf]

/-- As `ε → 0⁺`, the regularized optimal solutions `(x*(ε), y*(ε))` converge to
`((1 / 2), (1 / 2, 0)) ≠ ((1), (1, 1))`, failing to recover the unregularized optimum. -/
theorem rem4_vanishing_reg_limit_ne_true_opt
    {xEps : ℝ → EuclideanSpace ℝ (Fin 1)} {yEps : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : ∀ ε > 0, xEps ε ∈ cexBox 1 ∧
      IsMinOn (optimisticVal Set.univ rem3UpperObj (rem4RegLowerObj ε)) (cexBox 1) (xEps ε) ∧
      yEps ε ∈ lowerSolSet (rem4RegLowerObj ε) (xEps ε)) :
    let xHalf : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    let yHalf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let yTrue : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    Tendsto (fun ε ↦ (xEps ε, yEps ε)) (𝓝[>] 0) (𝓝 (xHalf, yHalf)) ∧
    (xHalf, yHalf) ≠ (cexOnes 1, yTrue) ∧
    ¬ Tendsto (fun ε ↦ (xEps ε, yEps ε)) (𝓝[>] 0) (𝓝 (cexOnes 1, yTrue)) := by
  intro xHalf yHalf yTrue
  have hev : (fun ε ↦ (xEps ε, yEps ε)) =ᶠ[𝓝[>] 0] fun _ ↦ (xHalf, yHalf) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨hx, hy⟩ := ((rem4_unique_global_opt hε).2 (xEps ε) (yEps ε)).mp (hsol ε hε)
    exact Prod.ext hx hy
  have hlim : Tendsto (fun ε ↦ (xEps ε, yEps ε)) (𝓝[>] 0) (𝓝 (xHalf, yHalf)) :=
    tendsto_const_nhds.congr' hev.symm
  have hne : (xHalf, yHalf) ≠ (cexOnes 1, yTrue) := by
    intro heq
    have h0 := congr_fun (congr_arg WithLp.ofLp (congr_arg Prod.fst heq)) 0
    simp [xHalf] at h0
  refine ⟨hlim, hne, fun hlim2 ↦ hne ?_⟩
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique hlim hlim2

/-! ### One-stage BDA hypergradient and finite-difference limit (``) -/

/-- Aggregated objective `φ_comb(x, y) := α F(x, y) + β f(x, y)` of One-Stage BDA. -/
def φ_comb {n m : ℕ} (α β : ℝ)
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  α * F x y + β * f x y

/-- Unapplied function equation for `φ_comb`. -/
theorem φ_comb_def {n m : ℕ} (α β : ℝ)
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    φ_comb α β F f = fun x y ↦ α * F x y + β * f x y := by rfl

@[simp]
theorem φ_comb_apply {n m : ℕ} (α β : ℝ)
    (F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    φ_comb α β F f x y = α * F x y + β * f x y := by rfl

private theorem tendsto_central_finite_diff_of_hasFDerivAt
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} {dg : E →L[ℝ] G} {y₀ v : E}
    (hg : HasFDerivAt g dg y₀) :
    Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹ • (g (y₀ + ε • v) - g (y₀ - ε • v)))
      (𝓝[≠] 0) (𝓝 (dg v)) := by
  let h : ℝ → G := fun t ↦ g (y₀ + t • v)
  have hh_deriv : HasDerivAt h (dg v) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ y₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
    have hg0 : HasFDerivAt g dg (y₀ + (0 : ℝ) • v) := by simpa using hg
    exact hg0.comp_hasDerivAt 0 hlin
  have hpos : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (h ε - h 0)) (𝓝[≠] 0) (𝓝 (dg v)) := by
    simpa [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hh_deriv
  have hneg_map : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun ε hε ↦ neg_ne_zero.mpr hε⟩
  have hneg : Tendsto (fun ε : ℝ ↦ (-ε)⁻¹ • (h (-ε) - h 0)) (𝓝[≠] 0) (𝓝 (dg v)) :=
    hpos.comp hneg_map
  have havg : Tendsto
      (fun ε : ℝ ↦ (2 : ℝ)⁻¹ • (ε⁻¹ • (h ε - h 0) + (-ε)⁻¹ • (h (-ε) - h 0)))
      (𝓝[≠] 0) (𝓝 ((2 : ℝ)⁻¹ • (dg v + dg v))) :=
    (hpos.add hneg).const_smul (2 : ℝ)⁻¹
  have htarget : (2 : ℝ)⁻¹ • (dg v + dg v) = dg v := by
    rw [← two_smul ℝ (dg v), smul_smul]; norm_num
  rw [htarget] at havg
  refine havg.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
  dsimp only [h]
  have hsub : y₀ + (-ε) • v = y₀ - ε • v := by rw [neg_smul, sub_eq_add_neg]
  rw [hsub, inv_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_right,
    smul_smul, mul_inv]

private noncomputable def rieszH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (H →L[ℝ] ℝ) →L[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem toDual_rieszH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] ℝ) :
    InnerProductSpace.toDual ℝ H (rieszH H L) = L :=
  (InnerProductSpace.toDual ℝ H).apply_symm_apply L

private theorem inner_rieszH {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] ℝ) (u : H) :
    ⟪rieszH H L, u⟫_ℝ = L u := by
  rw [← InnerProductSpace.toDual_apply_apply, toDual_rieszH]

private noncomputable def compInlH (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    (E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip (ContinuousLinearMap.inl ℝ E₁ E₂)

private noncomputable def compInrH (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    (E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] (E₂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip (ContinuousLinearMap.inr ℝ E₁ E₂)

private theorem gradient_fst_eq_rieszH
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {G : E₁ → E₂ → ℝ} (hG : Differentiable ℝ (Function.uncurry G)) (x : E₁) (y : E₂) :
    gradient (fun x' ↦ G x' y) x =
      rieszH E₁ (compInlH E₁ E₂ (fderiv ℝ (Function.uncurry G) (x, y))) := by
  have hin : HasFDerivAt (fun x' : E₁ ↦ (x', y)) (ContinuousLinearMap.inl ℝ E₁ E₂) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv (by ext u <;> simp)
  have hcomp := (hG (x, y)).hasFDerivAt.comp x hin
  have hfd : HasFDerivAt (fun x' ↦ G x' y)
      (compInlH E₁ E₂ (fderiv ℝ (Function.uncurry G) (x, y))) x :=
    hcomp.congr_fderiv rfl
  have hgr : HasGradientAt (fun x' ↦ G x' y)
      (rieszH E₁ (compInlH E₁ E₂ (fderiv ℝ (Function.uncurry G) (x, y)))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hfd.congr_fderiv (toDual_rieszH _).symm
  exact hgr.gradient

private theorem gradient_snd_eq_rieszH
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {G : E₁ → E₂ → ℝ} (hG : Differentiable ℝ (Function.uncurry G)) (x : E₁) (y : E₂) :
    gradient (G x) y =
      rieszH E₂ (compInrH E₁ E₂ (fderiv ℝ (Function.uncurry G) (x, y))) := by
  have hin : HasFDerivAt (fun y' : E₂ ↦ (x, y')) (ContinuousLinearMap.inr ℝ E₁ E₂) y :=
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv (by ext v <;> simp)
  have hcomp := (hG (x, y)).hasFDerivAt.comp y hin
  have hfd : HasFDerivAt (G x)
      (compInrH E₁ E₂ (fderiv ℝ (Function.uncurry G) (x, y))) y :=
    hcomp.congr_fderiv rfl
  have hgr : HasGradientAt (G x)
      (rieszH E₂ (compInrH E₁ E₂ (fderiv ℝ (Function.uncurry G) (x, y)))) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hfd.congr_fderiv (toDual_rieszH _).symm
  exact hgr.gradient

private theorem oneStage_gradient_eq_aux
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {s α β : ℝ} {x₀ : E₁} {y₀ : E₂}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hint : y₀ - s • gradient (fun y ↦ α * F x₀ y + β * f x₀ y) y₀ ∈ interior Y) :
    let step : E₁ → E₂ := fun x ↦
      Optimization.metricProj Y (y₀ - s • (α • gradient (F x) y₀ + β • gradient (f x) y₀))
    let y₁ := step x₀
    gradient (fun x ↦ F x (step x)) x₀ =
      gradient (fun x ↦ F x y₁) x₀ -
        s • (fderiv ℝ (fun y ↦ gradient (fun x ↦ α * F x y + β * f x y) x₀) y₀)
          (gradient (F x₀) y₁) := by
  intro step y₁
  let Φ : E₁ → E₂ → ℝ := fun x y ↦ α * F x y + β * f x y
  have hΦ : ContDiff ℝ 2 (Function.uncurry Φ) := by
    have hfn : Function.uncurry Φ =
        fun p ↦ α • Function.uncurry F p + β • Function.uncurry f p := by
      ext ⟨x, y⟩; simp [Φ, smul_eq_mul]
    rw [hfn]
    exact (hF.const_smul α).add (hf.const_smul β)
  have hF_diff : Differentiable ℝ (Function.uncurry F) := hF.differentiable two_ne_zero
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable two_ne_zero
  have hΦ_diff : Differentiable ℝ (Function.uncurry Φ) := hΦ.differentiable two_ne_zero
  have hDΦ_diff : Differentiable ℝ (fderiv ℝ (Function.uncurry Φ)) :=
    (hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hgrad_comb : ∀ x, gradient (Φ x) y₀ = α • gradient (F x) y₀ + β • gradient (f x) y₀ := by
    intro x
    have hF_y : DifferentiableAt ℝ (F x) y₀ :=
      (hF_diff (x, y₀)).comp y₀ ((differentiableAt_const x).prodMk differentiableAt_id)
    have hf_y : DifferentiableAt ℝ (f x) y₀ :=
      (hf_diff (x, y₀)).comp y₀ ((differentiableAt_const x).prodMk differentiableAt_id)
    have hfd_F := hasGradientAt_iff_hasFDerivAt.mp hF_y.hasGradientAt
    have hfd_f := hasGradientAt_iff_hasFDerivAt.mp hf_y.hasGradientAt
    have hgr : HasGradientAt (Φ x) (α • gradient (F x) y₀ + β • gradient (f x) y₀) y₀ := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((hfd_F.const_smul α).add (hfd_f.const_smul β)).congr_fderiv (by simp)
    exact hgr.gradient
  set gy : E₁ → E₂ := fun x ↦ gradient (Φ x) y₀
  set gx : E₂ → E₁ := fun y ↦ gradient (fun x ↦ Φ x y) x₀
  have hgy_eq : gy = fun x ↦
      rieszH E₂ (compInrH E₁ E₂ (fderiv ℝ (Function.uncurry Φ) (x, y₀))) :=
    funext fun x ↦ gradient_snd_eq_rieszH hΦ_diff x y₀
  have hgx_eq : gx = fun y ↦
      rieszH E₁ (compInlH E₁ E₂ (fderiv ℝ (Function.uncurry Φ) (x₀, y))) :=
    funext fun y ↦ gradient_fst_eq_rieszH hΦ_diff x₀ y
  have hin_x : HasFDerivAt (fun x : E₁ ↦ (x, y₀)) (ContinuousLinearMap.inl ℝ E₁ E₂) x₀ :=
    ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)).congr_fderiv (by ext u <;> simp)
  have hin_y : HasFDerivAt (fun y : E₂ ↦ (x₀, y)) (ContinuousLinearMap.inr ℝ E₁ E₂) y₀ :=
    ((hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀)).congr_fderiv (by ext v <;> simp)
  have hgy_fd : HasFDerivAt gy
      (((rieszH E₂).comp (compInrH E₁ E₂)).comp
        ((fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (x₀, y₀)).comp
          (ContinuousLinearMap.inl ℝ E₁ E₂))) x₀ := by
    rw [hgy_eq]
    exact ((rieszH E₂).comp (compInrH E₁ E₂)).hasFDerivAt.comp x₀
      ((hDΦ_diff (x₀, y₀)).hasFDerivAt.comp x₀ hin_x)
  have hgx_fd : HasFDerivAt gx
      (((rieszH E₁).comp (compInlH E₁ E₂)).comp
        ((fderiv ℝ (fderiv ℝ (Function.uncurry Φ)) (x₀, y₀)).comp
          (ContinuousLinearMap.inr ℝ E₁ E₂))) y₀ := by
    rw [hgx_eq]
    exact ((rieszH E₁).comp (compInlH E₁ E₂)).hasFDerivAt.comp y₀
      ((hDΦ_diff (x₀, y₀)).hasFDerivAt.comp y₀ hin_y)
  have hsymm : ∀ (u : E₁) (v : E₂), ⟪v, fderiv ℝ gy x₀ u⟫_ℝ = ⟪fderiv ℝ gx y₀ v, u⟫_ℝ := by
    intro u v
    rw [real_inner_comm _ v, hgy_fd.fderiv, hgx_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, inner_rieszH, compInlH, compInrH,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    exact second_derivative_symmetric (fun p ↦ (hΦ_diff p).hasFDerivAt)
      (hDΦ_diff (x₀, y₀)).hasFDerivAt (u, 0) (0, v)
  have hz_cont : ContinuousAt (fun x ↦ y₀ - s • gy x) x₀ :=
    continuousAt_const.sub (hgy_fd.continuousAt.const_smul s)
  have hev_Y : ∀ᶠ x in 𝓝 x₀, y₀ - s • gy x ∈ Y :=
    (hz_cont.eventually (isOpen_interior.mem_nhds hint)).mono fun _ hx ↦ interior_subset hx
  have hev_one : step =ᶠ[𝓝 x₀] fun x ↦ y₀ - s • gy x := by
    filter_upwards [hev_Y] with x hx
    dsimp only [step]
    rw [← hgrad_comb x]
    exact Optimization.metricProj_eq_self hx
  have hy1_fd : HasFDerivAt step (-s • fderiv ℝ gy x₀) x₀ := by
    have hunproj : HasFDerivAt (fun x ↦ y₀ - s • gy x) (-s • fderiv ℝ gy x₀) x₀ :=
      ((hasFDerivAt_const y₀ x₀).sub (hgy_fd.const_smul s)).congr_fderiv
        (by rw [hgy_fd.fderiv]; ext u; simp)
    exact hunproj.congr_of_eventuallyEq hev_one
  have hcomp_F : HasFDerivAt (fun x ↦ F x (step x))
      ((fderiv ℝ (Function.uncurry F) (x₀, y₁)).comp
        ((ContinuousLinearMap.id ℝ E₁).prod (-s • fderiv ℝ gy x₀))) x₀ := by
    have hin_F : HasFDerivAt (fun x ↦ (x, step x))
        ((ContinuousLinearMap.id ℝ E₁).prod (-s • fderiv ℝ gy x₀)) x₀ :=
      (hasFDerivAt_id x₀).prodMk hy1_fd
    exact (hF_diff (x₀, step x₀)).hasFDerivAt.comp x₀ hin_F
  have hgrad_final : HasGradientAt (fun x ↦ F x (step x))
      (gradient (fun x ↦ F x y₁) x₀ -
        s • (fderiv ℝ gx y₀) (gradient (F x₀) y₁)) x₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp_F.congr_fderiv ?_
    ext u
    have hFx : fderiv ℝ (Function.uncurry F) (x₀, y₁) (u, 0) =
        ⟪gradient (fun x ↦ F x y₁) x₀, u⟫_ℝ := by
      rw [gradient_fst_eq_rieszH hF_diff x₀ y₁, inner_rieszH]
      rfl
    have hFy : fderiv ℝ (Function.uncurry F) (x₀, y₁) (0, -s • fderiv ℝ gy x₀ u) =
        ⟪gradient (F x₀) y₁, -s • fderiv ℝ gy x₀ u⟫_ℝ := by
      rw [gradient_snd_eq_rieszH hF_diff x₀ y₁, inner_rieszH]
      rfl
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply]
    have hpair : (u, -s • (fderiv ℝ gy x₀) u) = (u, 0) + (0, -s • (fderiv ℝ gy x₀) u) := by
      simp
    rw [hpair, map_add, hFx, hFy, inner_sub_left, real_inner_smul_left, neg_smul,
      inner_neg_right, real_inner_smul_right, hsymm u (gradient (F x₀) y₁)]
    ring
  exact hgrad_final.gradient

/-- Exact gradient of the One-Stage BDA objective `x ↦ F(x, bdaOneStage Y F f s α β y₀ x)` at
`x₀` when `F, f` are `C^2` and the unprojected step lies in `interior Y`. -/
theorem bdaOneStage_gradient_eq {n m : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {s α β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hint : y₀ - s • gradient (φ_comb α β F f x₀) y₀ ∈ interior Y) :
    let y₁ := bdaOneStage Y F f s α β y₀ x₀
    gradient (fun x ↦ F x (bdaOneStage Y F f s α β y₀ x)) x₀ =
      gradient (fun x ↦ F x y₁) x₀ -
        s • (fderiv ℝ (fun y ↦ gradient (fun x ↦ φ_comb α β F f x y) x₀) y₀)
          (gradient (F x₀) y₁) := by
  have hbda : bdaOneStage Y F f s α β y₀ = fun x ↦
      Optimization.metricProj Y (y₀ - s • (α • gradient (F x) y₀ + β • gradient (f x) y₀)) :=
    funext (bdaOneStage_def Y F f s α β y₀)
  dsimp only
  rw [φ_comb_def] at hint ⊢
  rw [hbda]
  exact oneStage_gradient_eq_aux hF hf hint

private theorem oneStage_finite_diff_tendsto_aux
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {F f : E₁ → E₂ → ℝ} {α β : ℝ} (x₀ : E₁) (y₀ v : E₂)
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Tendsto
      (fun ε : ℝ ↦ (2 * ε)⁻¹ •
        (gradient (fun x ↦ α * F x (y₀ + ε • v) + β * f x (y₀ + ε • v)) x₀ -
          gradient (fun x ↦ α * F x (y₀ - ε • v) + β * f x (y₀ - ε • v)) x₀))
      (𝓝[≠] 0)
      (𝓝 ((fderiv ℝ (fun y ↦ gradient (fun x ↦ α * F x y + β * f x y) x₀) y₀) v)) := by
  let Φ : E₁ → E₂ → ℝ := fun x y ↦ α * F x y + β * f x y
  have hΦ : ContDiff ℝ 2 (Function.uncurry Φ) := by
    have hfn : Function.uncurry Φ =
        fun p ↦ α • Function.uncurry F p + β • Function.uncurry f p := by
      ext ⟨x, y⟩; simp [Φ, smul_eq_mul]
    rw [hfn]
    exact (hF.const_smul α).add (hf.const_smul β)
  have hΦ_diff : Differentiable ℝ (Function.uncurry Φ) := hΦ.differentiable two_ne_zero
  have hDΦ_diff : Differentiable ℝ (fderiv ℝ (Function.uncurry Φ)) :=
    (hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  let gx : E₂ → E₁ := fun y ↦ gradient (fun x ↦ Φ x y) x₀
  have hgx_eq : gx = fun y ↦
      rieszH E₁ (compInlH E₁ E₂ (fderiv ℝ (Function.uncurry Φ) (x₀, y))) :=
    funext fun y ↦ gradient_fst_eq_rieszH hΦ_diff x₀ y
  have hgx_diff : DifferentiableAt ℝ gx y₀ := by
    rw [hgx_eq]
    exact ((rieszH E₁).comp (compInlH E₁ E₂)).differentiableAt.comp y₀
      ((hDΦ_diff (x₀, y₀)).comp y₀ ((differentiableAt_const x₀).prodMk differentiableAt_id))
  exact tendsto_central_finite_diff_of_hasFDerivAt hgx_diff.hasFDerivAt

/-- Central finite-difference convergence for the Hessian–vector product in One-Stage BDA:
as `ε → 0` (`ε ≠ 0`), `(2 ε)⁻¹ (∇_x φ_comb(x₀, y₀ + ε v) - ∇_x φ_comb(x₀, y₀ - ε v))`
converges to `D_y (y ↦ ∇_x φ_comb(x₀, y))(y₀)(v)`. -/
theorem bdaOneStage_finite_diff_tendsto {n m : ℕ}
    {F f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {α β : ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ v : EuclideanSpace ℝ (Fin m))
    (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Tendsto
      (fun ε : ℝ ↦ (2 * ε)⁻¹ •
        (gradient (fun x ↦ φ_comb α β F f x (y₀ + ε • v)) x₀ -
          gradient (fun x ↦ φ_comb α β F f x (y₀ - ε • v)) x₀))
      (𝓝[≠] 0)
      (𝓝 ((fderiv ℝ (fun y ↦ gradient (fun x ↦ φ_comb α β F f x y) x₀) y₀) v)) := by
  rw [φ_comb_def]
  exact oneStage_finite_diff_tendsto_aux x₀ y₀ v hF hf

end Papers.arxiv_2102_07976
