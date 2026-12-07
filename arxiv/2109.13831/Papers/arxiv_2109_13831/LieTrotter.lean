module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "T-product Tensor Expander
   Chernoff Bound", arXiv:2109.13831 (v1), https://arxiv.org/abs/2109.13831. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_13831.CompoundNorms
public import Papers.arxiv_2109_13831.TProduct

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Ordered Matrix/Tensor Products and Lie–Trotter Product Formula (Section 3.4, Lemma 7)

Formalizes the ordered product and Lie–Trotter product infrastructure for Section 3.4 of
*T-product Tensor Expander Chernoff Bound* (`arXiv:2109.13831v1`):

1. **Ordered finite matrix and tensor products & powers**: `matFinProd`, `tFinProd`, `matPow`,
   and `tPow`, together with `bcirc`, determinant, unitarity, continuity, and differentiability
   APIs.
2. **Lie–Trotter product formula (Lemma 7)**: both the discrete exponential product limit
   (`tendsto_matFinProd_exp_div_pow`, `tendsto_tFinProd_tExp_div_pow`) and the continuous
   Hermitian modulus limit as `θ → 0⁺` (`tendsto_cfc_abs_matFinProd_exp_smul`,
   `tendsto_tRpow_tAbs_tFinProd_tCpow`, `tCfc_tToComplex`).
-/

public section

noncomputable section

open Finset Filter Matrix Set Topology
open scoped BigOperators ComplexOrder MatrixOrder NNReal Real
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_13831

theorem isHermitian_cfc {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (f : ℝ → ℝ) (A : Matrix ι ι 𝕜) : (cfc f A).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← cfc_star]
  simp only [star_trivial]

/-! ### 1. Ordered Finite Matrix and Tensor Products and Powers -/

section OrderedProducts

private lemma fin_foldl_mul_eq {S : Type*} [Monoid S] :
    ∀ {n : ℕ} (a : S) (M : Fin n → S),
      Fin.foldl n (fun acc i ↦ acc * M i) a = a * Fin.foldl n (fun acc i ↦ acc * M i) 1
  | 0, a, M => by simp [Fin.foldl_zero]
  | n + 1, a, M => by
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
        fin_foldl_mul_eq a (fun i ↦ M i.castSucc), mul_assoc]

/-- Left-to-right ordered product `M 0 * M 1 * ⋯ * M (n - 1)` of square matrices. -/
def matFinProd {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    {n : ℕ} (M : Fin n → Matrix α α 𝕜) : Matrix α α 𝕜 :=
  Fin.foldl n (fun acc i ↦ acc * M i) 1

theorem matFinProd_def {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    {n : ℕ} (M : Fin n → Matrix α α 𝕜) :
    matFinProd M = Fin.foldl n (fun acc i ↦ acc * M i) 1 := by rfl

@[simp]
theorem matFinProd_zero {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    (M : Fin 0 → Matrix α α 𝕜) : matFinProd M = 1 :=
  Fin.foldl_zero _ _

theorem matFinProd_succ_last {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    {n : ℕ} (M : Fin (n + 1) → Matrix α α 𝕜) :
    matFinProd M = matFinProd (fun i ↦ M i.castSucc) * M (Fin.last n) :=
  Fin.foldl_succ_last _ _

@[simp]
theorem matFinProd_succ {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    {n : ℕ} (M : Fin (n + 1) → Matrix α α 𝕜) :
    matFinProd M = M 0 * matFinProd (fun i ↦ M i.succ) := by
  rw [matFinProd_def, Fin.foldl_succ, Matrix.one_mul, fin_foldl_mul_eq]; rfl

theorem matFinProd_unitary {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [CommRing 𝕜] [StarRing 𝕜] :
    ∀ {n : ℕ} {U : Fin n → Matrix α α 𝕜},
      (∀ i, U i ∈ Matrix.unitaryGroup α 𝕜) → matFinProd U ∈ Matrix.unitaryGroup α 𝕜
  | 0, _, _ => by simp [matFinProd_zero]
  | n + 1, U, hU => by
      rw [matFinProd_succ_last]
      exact mul_mem (matFinProd_unitary fun i ↦ hU i.castSucc) (hU (Fin.last n))

@[simp]
theorem det_matFinProd {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [CommRing 𝕜] :
    ∀ {n : ℕ} (M : Fin n → Matrix α α 𝕜),
      (matFinProd M).det = ∏ i : Fin n, (M i).det
  | 0, M => by simp [matFinProd_zero]
  | n + 1, M => by
      rw [matFinProd_succ_last, Matrix.det_mul, det_matFinProd (fun i ↦ M i.castSucc),
        Fin.prod_univ_castSucc]

theorem isUnit_matFinProd {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [CommRing 𝕜] :
    ∀ {n : ℕ} {M : Fin n → Matrix α α 𝕜},
      (∀ i, IsUnit (M i)) → IsUnit (matFinProd M)
  | 0, _, _ => by rw [matFinProd_zero]; exact isUnit_one
  | n + 1, M, hM => by
      rw [matFinProd_succ_last]
      exact (isUnit_matFinProd fun i ↦ hM i.castSucc).mul (hM (Fin.last n))

theorem norm_matFinProd_le {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜] :
    ∀ {n : ℕ} (M : Fin n → Matrix α α 𝕜),
      ‖matFinProd M‖ ≤ ∏ i : Fin n, ‖M i‖
  | 0, M => by simpa [matFinProd_zero] using Matrix.l2_opNorm_one_le
  | n + 1, M => by
      rw [matFinProd_succ_last, Fin.prod_univ_castSucc]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_matFinProd_le fun i ↦ M i.castSucc) (norm_nonneg _))

@[continuity, fun_prop]
theorem continuous_matFinProd {α 𝕜 X : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] [TopologicalSpace X] :
    ∀ {n : ℕ} {M : X → Fin n → Matrix α α 𝕜},
      (∀ i, Continuous fun x ↦ M x i) → Continuous fun x ↦ matFinProd (M x)
  | 0, _, _ => by simp only [matFinProd_zero]; exact continuous_const
  | n + 1, M, hM => by
      simp_rw [matFinProd_succ_last]
      exact (continuous_matFinProd fun i ↦ hM i.castSucc).mul (hM (Fin.last n))

@[fun_prop]
theorem differentiable_matFinProd {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜] :
    ∀ {n : ℕ} {M : 𝕜 → Fin n → Matrix α α 𝕜},
      (∀ i, Differentiable 𝕜 fun z ↦ M z i) → Differentiable 𝕜 fun z ↦ matFinProd (M z)
  | 0, _, _ => by simp only [matFinProd_zero]; exact differentiable_const _
  | n + 1, M, hM => by
      simp_rw [matFinProd_succ_last]
      exact (differentiable_matFinProd fun i ↦ hM i.castSucc).mul (hM (Fin.last n))

theorem matFinProd_mul_matFinProd_rev {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜] :
    ∀ {n : ℕ} (A B : Fin n → Matrix α α 𝕜),
      (∀ i, A i * B i = 1) → matFinProd A * matFinProd (fun i ↦ B (Fin.rev i)) = 1
  | 0, _, _, _ => by simp [matFinProd_zero]
  | n + 1, A, B, hAB => by
      have hrev : ∀ i : Fin n, Fin.rev i.succ = (Fin.rev i).castSucc := fun i ↦ by
        ext; simp [Fin.val_rev]
      rw [matFinProd_succ_last A, matFinProd_succ (fun i ↦ B (Fin.rev i)), Fin.rev_zero]
      simp_rw [hrev]
      calc (matFinProd (fun i ↦ A i.castSucc) * A (Fin.last n)) *
            (B (Fin.last n) * matFinProd (fun i ↦ B (Fin.castSucc (Fin.rev i))))
          = matFinProd (fun i ↦ A i.castSucc) * (A (Fin.last n) * B (Fin.last n)) *
              matFinProd (fun i ↦ B (Fin.castSucc (Fin.rev i))) := by
            simp only [Matrix.mul_assoc]
        _ = matFinProd (fun i ↦ A i.castSucc) *
              matFinProd (fun i ↦ B (Fin.castSucc (Fin.rev i))) := by
            rw [hAB (Fin.last n), Matrix.mul_one]
        _ = 1 := matFinProd_mul_matFinProd_rev (fun i ↦ A i.castSucc)
            (fun i ↦ B i.castSucc) (fun i ↦ hAB i.castSucc)

/-- Left-to-right ordered T-product `C 0 ⋆ₜ C 1 ⋆ₜ ⋯ ⋆ₜ C (n - 1)`. -/
def tFinProd {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    {n : ℕ} (C : Fin n → Tensor3 m m p 𝕜) : Tensor3 m m p 𝕜 :=
  Fin.foldl n (fun acc i ↦ acc ⋆ₜ C i) (tOne m p 𝕜)

theorem tFinProd_def {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    {n : ℕ} (C : Fin n → Tensor3 m m p 𝕜) :
    tFinProd C = Fin.foldl n (fun acc i ↦ acc ⋆ₜ C i) (tOne m p 𝕜) := by rfl

@[simp]
theorem tFinProd_zero {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (C : Fin 0 → Tensor3 m m p 𝕜) : tFinProd C = tOne m p 𝕜 :=
  Fin.foldl_zero _ _

theorem tFinProd_succ_last {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    {n : ℕ} (C : Fin (n + 1) → Tensor3 m m p 𝕜) :
    tFinProd C = tFinProd (fun i ↦ C i.castSucc) ⋆ₜ C (Fin.last n) :=
  Fin.foldl_succ_last _ _

@[simp]
theorem bcirc_tFinProd {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜] :
    ∀ {n : ℕ} (C : Fin n → Tensor3 m m p 𝕜),
      bcirc (tFinProd C) = matFinProd (fun i ↦ bcirc (C i))
  | 0, C => by simp [tFinProd_zero, matFinProd_zero]
  | n + 1, C => by
      rw [tFinProd_succ_last, bcirc_tMul, bcirc_tFinProd (fun i ↦ C i.castSucc),
        matFinProd_succ_last]

@[simp]
theorem tFinProd_succ {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    {n : ℕ} (C : Fin (n + 1) → Tensor3 m m p 𝕜) :
    tFinProd C = C 0 ⋆ₜ tFinProd (fun i ↦ C i.succ) := by
  apply bcirc_injective; simp

@[simp]
theorem tCompound_tFinProd {m p : ℕ} [NeZero p] {𝕜 : Type*} [CommRing 𝕜] (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * m))] :
    ∀ {n : ℕ} (C : Fin n → Tensor3 m m p 𝕜),
      tCompound k (tFinProd C) = matFinProd (fun i ↦ tCompound k (C i))
  | 0, C => by
      rw [tFinProd_zero, matFinProd_zero, tCompound_tOne]
  | n + 1, C => by
      rw [tFinProd_succ_last, tCompound_tMul, tCompound_tFinProd k (fun i ↦ C i.castSucc),
        matFinProd_succ_last]

/-- Matrix natural power `M ^ N`. -/
def matPow {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    (M : Matrix α α 𝕜) (N : ℕ) : Matrix α α 𝕜 :=
  M ^ N

theorem matPow_def {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    (M : Matrix α α 𝕜) (N : ℕ) : matPow M N = M ^ N := by rfl

@[simp]
theorem matPow_zero {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    (M : Matrix α α 𝕜) : matPow M 0 = 1 := pow_zero M

@[simp]
theorem matPow_succ {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    (M : Matrix α α 𝕜) (N : ℕ) : matPow M (N + 1) = matPow M N * M := pow_succ M N

/-- T-product natural power `C^{⋆ N}` defined iteratively by `tOne` and `⋆ₜ`. -/
def tPow {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m m p 𝕜) (N : ℕ) : Tensor3 m m p 𝕜 :=
  Nat.iterate (· ⋆ₜ C) N (tOne m p 𝕜)

theorem tPow_def {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m m p 𝕜) (N : ℕ) :
    tPow C N = Nat.iterate (· ⋆ₜ C) N (tOne m p 𝕜) := by rfl

@[simp]
theorem tPow_zero {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m m p 𝕜) : tPow C 0 = tOne m p 𝕜 := by rfl

@[simp]
theorem tPow_succ {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m m p 𝕜) (N : ℕ) : tPow C (N + 1) = tPow C N ⋆ₜ C :=
  Function.iterate_succ_apply' _ _ _

@[simp]
theorem bcirc_tPow {m p : ℕ} [NeZero p] {𝕜 : Type*} [Semiring 𝕜]
    (C : Tensor3 m m p 𝕜) : ∀ N : ℕ, bcirc (tPow C N) = (bcirc C) ^ N
  | 0 => by simp [tPow_zero]
  | N + 1 => by rw [tPow_succ, bcirc_tMul, bcirc_tPow C N, pow_succ]

end OrderedProducts

/-! ### 2. Lie–Trotter Product Formula (Lemma 7) -/

section LieTrotter

private lemma matFinProd_exp_zero {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜] :
    ∀ {n : ℕ} (L : Fin n → Matrix α α 𝕜),
      matFinProd (fun i ↦ NormedSpace.exp (((0 : ℝ) : 𝕜) • L i)) = 1
  | 0, _ => by simp
  | n + 1, L => by
      have ih := matFinProd_exp_zero fun i ↦ L i.castSucc
      rw [matFinProd_succ_last]
      conv_lhs => rhs; rw [RCLike.ofReal_zero, zero_smul, NormedSpace.exp_zero]
      rwa [Matrix.mul_one]

private lemma foldl_exp_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    ∀ {n : ℕ} (L : Fin n → A),
      Fin.foldl n (fun acc i ↦ acc * NormedSpace.exp ((0 : ℝ) • L i)) (1 : A) = 1
  | 0, _ => by simp [Fin.foldl_zero]
  | n + 1, L => by
      rw [Fin.foldl_succ_last, zero_smul, NormedSpace.exp_zero, mul_one]
      exact foldl_exp_zero fun i ↦ L i.castSucc

private lemma hasDerivAt_foldl_exp_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] :
    ∀ {n : ℕ} (L : Fin n → A),
      HasDerivAt (fun t : ℝ ↦ Fin.foldl n (fun acc i ↦ acc * NormedSpace.exp (t • L i)) 1)
        (∑ i, L i) 0
  | 0, _ => by
      simp only [Fin.foldl_zero, Finset.univ_eq_empty, Finset.sum_empty]
      exact hasDerivAt_const (0 : ℝ) (1 : A)
  | n + 1, L => by
      have ih := hasDerivAt_foldl_exp_smul (fun i : Fin n ↦ L i.castSucc)
      have hlast : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • L (Fin.last n)))
          (L (Fin.last n)) 0 := by
        have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (L (Fin.last n)) 0
        simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h
      have hmul := ih.mul hlast
      rw [foldl_exp_zero, zero_smul, NormedSpace.exp_zero, mul_one, one_mul,
        ← Fin.sum_univ_castSucc] at hmul
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.mul_apply]
        exact Fin.foldl_succ_last (fun acc i ↦ acc * NormedSpace.exp (t • L i)) (1 : A))

private lemma norm_foldl_le {A : Type*} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) :
    ∀ {n : ℕ} (M : Fin n → A),
      ‖Fin.foldl n (fun acc i ↦ acc * M i) (1 : A)‖ ≤ ∏ i : Fin n, ‖M i‖
  | 0, _ => by simpa [Fin.foldl_zero] using h1
  | n + 1, M => by
      rw [Fin.foldl_succ_last, Fin.prod_univ_castSucc]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_foldl_le h1 fun i ↦ M i.castSucc) (norm_nonneg _))

private lemma norm_pow_sub_pow_le {A : Type*} [NormedRing A] {c : ℝ} (hc : 0 ≤ c) :
    ∀ {k : ℕ} {x y : A}, ‖x‖ ≤ c → ‖y‖ ≤ c →
      ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * c ^ (k - 1) * ‖x - y‖
  | 0, _, _, _, _ => by simp
  | k + 1, x, y, hx, hy => by
      have hid : x ^ (k + 1) - y ^ (k + 1) = x ^ k * (x - y) + (x ^ k - y ^ k) * y := by
        rw [pow_succ, pow_succ]; noncomm_ring
      have h1 : ‖x ^ k * (x - y)‖ ≤ c ^ k * ‖x - y‖ := by
        cases k with
        | zero => simp
        | succ m =>
            refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (norm_pow_le' _ m.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
      have h2 : ‖(x ^ k - y ^ k) * y‖ ≤ (k : ℝ) * c ^ k * ‖x - y‖ := by
        have ih := norm_pow_sub_pow_le hc (k := k) hx hy
        refine (norm_mul_le _ _).trans ((mul_le_mul ih hy (norm_nonneg _)
          (by positivity)).trans_eq ?_)
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_one_sub_one]; rw [pow_succ]; ring
      refine hid ▸ (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      push_cast; ring

private lemma tendsto_foldl_exp_div_pow {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) {n : ℕ} (L : Fin n → A) :
    Tendsto
      (fun N : ℕ ↦
        (Fin.foldl n (fun acc i ↦ acc * NormedSpace.exp ((N : ℝ)⁻¹ • L i)) (1 : A)) ^ N)
      atTop (𝓝 (NormedSpace.exp (∑ i, L i))) := by
  let S : A := ∑ i, L i
  let M : ℝ → A := fun t ↦ Fin.foldl n (fun acc i ↦ acc * NormedSpace.exp (t • L i)) (1 : A)
  let E : ℝ → A := fun t ↦ NormedSpace.exp (t • S)
  have hM0 : M 0 = 1 := foldl_exp_zero L
  have hE0 : E 0 = 1 := by simp [E]
  have hdM : HasDerivAt M S 0 := hasDerivAt_foldl_exp_smul L
  have hdE : HasDerivAt E S 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) S 0
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using h
  have hdF := hdM.sub hdE
  have hslope : Tendsto (fun N : ℕ ↦ (N : ℝ) * ‖M (N : ℝ)⁻¹ - E (N : ℝ)⁻¹‖) atTop (𝓝 0) := by
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hdF).norm
    simp only [sub_self, norm_zero] at h0
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
        (eventually_ge_atTop 1).mono fun N hN ↦ inv_ne_zero (by positivity)⟩
    refine (h0.comp hinv).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hNpos : (0 : ℝ) < N := by positivity
    simp only [Function.comp_apply, slope, vsub_eq_sub, Pi.sub_apply, hM0, hE0, sub_self,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hNpos.le, inv_inv]
  let r : ℝ := ∑ i, ‖L i‖
  have hr : 0 ≤ r := sum_nonneg fun i _ ↦ norm_nonneg _
  have hS : ‖S‖ ≤ r := norm_sum_le univ L
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ‖(M (N : ℝ)⁻¹) ^ N - NormedSpace.exp S‖ ≤
        Real.exp r * ((N : ℝ) * ‖M (N : ℝ)⁻¹ - E (N : ℝ)⁻¹‖) := fun N hN ↦ by
    have hNpos : (0 : ℝ) < N := by positivity
    let tN : ℝ := (N : ℝ)⁻¹
    have hexp_pow : ∀ k : ℕ, (E tN) ^ k = E ((k : ℝ) * tN) := fun k ↦ by
      induction k with
      | zero => simp [E]
      | succ k ih =>
          dsimp only [E] at ih ⊢
          rw [pow_succ, ih, ← NormedSpace.exp_add_smul S]
          congr 2; push_cast; ring
    have hEN : (E tN) ^ N = NormedSpace.exp S := by
      rw [hexp_pow N]; dsimp only [E, tN]
      rw [mul_inv_cancel₀ hNpos.ne', one_smul]
    have hMn : ‖M tN‖ ≤ Real.exp (r / N) := by
      refine (norm_foldl_le h1 _).trans ?_
      have hi : ∀ i, ‖NormedSpace.exp (tN • L i)‖ ≤ Real.exp (tN * ‖L i‖) := fun i ↦
        (TauCeti.norm_exp_smul_le h1 (L i) tN).trans_eq
          (by rw [Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), mul_comm])
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hi i).trans_eq ?_
      rw [← Real.exp_sum, ← Finset.mul_sum, show tN * r = r / N by dsimp [tN]; ring]
    have hEn : ‖E tN‖ ≤ Real.exp (r / N) := by
      dsimp only [E]
      refine (TauCeti.norm_exp_smul_le h1 S tN).trans ?_
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), Real.exp_le_exp,
        show r / N = ‖S‖ * tN + (r - ‖S‖) * tN by dsimp [tN]; ring]
      nlinarith [inv_nonneg.mpr hNpos.le]
    rw [← hEN]
    refine (norm_pow_sub_pow_le (Real.exp_pos (r / N)).le hMn hEn).trans ?_
    have hpow : Real.exp (r / N) ^ (N - 1) ≤ Real.exp r := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hle : ((N - 1 : ℕ) : ℝ) * (r / N) ≤ (N : ℝ) * (r / N) := by
        gcongr; exact Nat.cast_le.mpr (Nat.sub_le N 1)
      exact hle.trans_eq (mul_div_cancel₀ r hNpos.ne')
    calc (N : ℝ) * Real.exp (r / N) ^ (N - 1) * ‖M tN - E tN‖
        ≤ (N : ℝ) * Real.exp r * ‖M tN - E tN‖ := by gcongr
      _ = Real.exp r * ((N : ℝ) * ‖M tN - E tN‖) := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun N hN ↦ hbound N hN) ?_
  simpa only [mul_zero] using hslope.const_mul (Real.exp r)

/-- Discrete **Lie–Trotter product formula** for matrices over `ℝ` or `ℂ`:
`(∏ i, exp (N⁻¹ • L i)) ^ N → exp (∑ i, L i)` as `N → ∞`. -/
theorem tendsto_matFinProd_exp_div_pow {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [RCLike 𝕜]
    {n : ℕ} (L : Fin n → Matrix α α 𝕜) :
    Tendsto
      (fun N : ℕ ↦ matPow (matFinProd fun i ↦ NormedSpace.exp (((N : ℝ)⁻¹ : 𝕜) • L i)) N)
      atTop (𝓝 (NormedSpace.exp (∑ i, L i))) := by
  let : NormedAlgebra ℝ (Matrix α α 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hfold := tendsto_foldl_exp_div_pow (A := Matrix α α 𝕜) Matrix.l2_opNorm_one_le L
  rw [tendsto_iff_norm_sub_tendsto_zero] at hfold ⊢
  refine hfold.congr fun N ↦ ?_
  rw [matPow_def, matFinProd_def]
  congr 1; congr 1; congr 1
  refine congrArg (fun f ↦ Fin.foldl n f (1 : Matrix α α 𝕜)) ?_
  funext acc i
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  congr 2; push_cast; rfl

private lemma continuous_bcircInv {m p : ℕ} [NeZero p] {𝕜 : Type*} [TopologicalSpace 𝕜] :
    Continuous (bcircInv : Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜 → Tensor3 m m p 𝕜) := by
  refine continuous_pi fun k ↦ continuous_matrix fun i j ↦ ?_
  exact continuous_apply_apply (k, i) (0, j)

/-- Discrete **Lie–Trotter product formula** for third-order T-product tensors (Lemma 7,
Eq. 1288–1289). -/
theorem tendsto_tFinProd_tExp_div_pow {m p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} (L : Fin n → Tensor3 m m p 𝕜) :
    Tendsto
      (fun N : ℕ ↦ tPow (tFinProd fun i ↦ tExp (((N : ℝ)⁻¹ : 𝕜) • L i)) N)
      atTop (𝓝 (tExp (∑ i, L i))) := by
  have hmat := tendsto_matFinProd_exp_div_pow (fun i ↦ bcirc (L i))
  have hsum : (∑ i, bcirc (L i)) = bcirc (∑ i, L i) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [bcirc_apply, Matrix.sum_apply, Finset.sum_apply]
  have hmat' : Tendsto
      (fun N : ℕ ↦ bcirc (tPow (tFinProd fun i ↦ tExp (((N : ℝ)⁻¹ : 𝕜) • L i)) N))
      atTop (𝓝 (bcirc (tExp (∑ i, L i)))) := by
    rw [bcirc_tExp, ← hsum]
    refine hmat.congr fun N ↦ ?_
    rw [matPow_def, bcirc_tPow, bcirc_tFinProd]
    congr 2; funext i; rw [bcirc_tExp, bcirc_smul]
  have hcont := (continuous_bcircInv (m := m) (p := p) (𝕜 := 𝕜)).tendsto _ |>.comp hmat'
  simpa only [Function.comp_def, bcircInv_bcirc] using hcont

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx1 : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have h1p : 0 < 1 + x := by linarith
  have hhi : Real.log (1 + x) - x ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1p]
  have hlo : -Real.log (1 + x) ≤ (1 + x)⁻¹ - 1 := by
    simpa only [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
  have hsub : x - Real.log (1 + x) ≤ x ^ 2 / (1 + x) := by
    have : (1 + x)⁻¹ - 1 + x = x ^ 2 / (1 + x) := by field_simp [h1p.ne']; ring
    linarith
  have hdiv : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ h1p]; nlinarith [sq_nonneg x]
  rw [abs_of_nonpos hhi, neg_sub]
  exact hsub.trans hdiv

private lemma cfc_diagonal_ofReal {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : 𝕜)) = Matrix.diagonal fun i ↦ (f (d i) : 𝕜) := by
  let D : Matrix ι ι 𝕜 := Matrix.diagonal fun i ↦ (d i : 𝕜)
  have hD : D.IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij, Matrix.conjTranspose_apply]
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = ∑ i : ι, x.ofLp i • (EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have heig : ∀ i : ι,
      D.toEuclideanLin ((EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1)) =
        (d i : 𝕜) • (EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1) := fun i ↦ by
    ext j
    change (D *ᵥ Pi.single i 1) j =
      ((d i : 𝕜) • (EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1)).ofLp j
    rw [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hcfc_e : ∀ i : ι,
      (cfc f D).toEuclideanLin ((EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1)) =
        (Matrix.diagonal fun j ↦ (f (d j) : 𝕜)).toEuclideanLin
          ((EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1)) := fun i ↦ by
    rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (heig i)]
    ext j
    change ((f (d i) : 𝕜) • (EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1)).ofLp j =
      ((Matrix.diagonal fun j ↦ (f (d j) : 𝕜)) *ᵥ Pi.single i 1) j
    rw [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  calc (cfc f D).toEuclideanLin x
      = ∑ i, x.ofLp i •
          (cfc f D).toEuclideanLin ((EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1)) := by
          conv_lhs => rw [hx]; simp only [map_sum, map_smul]
    _ = ∑ i, x.ofLp i •
          (Matrix.diagonal fun j ↦ (f (d j) : 𝕜)).toEuclideanLin
            ((EuclideanSpace.equiv ι 𝕜).symm (Pi.single i 1)) :=
          Finset.sum_congr rfl fun i _ ↦ congrArg _ (hcfc_e i)
    _ = (Matrix.diagonal fun j ↦ (f (d j) : 𝕜)).toEuclideanLin x := by
          conv_rhs => rw [hx]; simp only [map_sum, map_smul]

private lemma norm_cfc_log_one_add_sub_le {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {E : Matrix ι ι 𝕜} (hE : E.IsHermitian) (hEn : ‖E‖ ≤ 1 / 2) :
    ‖cfc Real.log (1 + E) - E‖ ≤ 2 * ‖E‖ ^ 2 := by
  let U : Matrix ι ι 𝕜 := hE.eigenvectorUnitary
  let d : ι → ℝ := hE.eigenvalues
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hE.eigenvectorUnitary
  have hspec : E = U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
    have h0 := hE.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have h1E : 1 + E = U * Matrix.diagonal (fun i ↦ ((1 + d i : ℝ) : 𝕜)) * Uᴴ := by
    calc 1 + E = U * 1 * Uᴴ + U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
          rw [Matrix.mul_one, hUU, ← hspec]
      _ = U * (1 + Matrix.diagonal fun i ↦ (d i : 𝕜)) * Uᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i ↦ ((1 + d i : ℝ) : 𝕜)) * Uᴴ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have h1Eh : (1 + E).IsHermitian := Matrix.isHermitian_one.add hE
  have hDh : (Matrix.diagonal (fun i ↦ ((1 + d i : ℝ) : 𝕜))).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hinter : (1 + E) * U = U * Matrix.diagonal (fun i ↦ ((1 + d i : ℝ) : 𝕜)) := by
    rw [h1E, Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hlog : cfc Real.log (1 + E) =
      U * Matrix.diagonal (fun i ↦ (Real.log (1 + d i) : 𝕜)) * Uᴴ := by
    have hm := h1Eh.cfc_mul_eq_mul_cfc hDh hinter Real.log
    rw [cfc_diagonal_ofReal] at hm
    calc cfc Real.log (1 + E) = cfc Real.log (1 + E) * (U * Uᴴ) := by rw [hUU, Matrix.mul_one]
      _ = (cfc Real.log (1 + E) * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (Real.log (1 + d i) : 𝕜)) * Uᴴ := by rw [hm]
  have hdiff : cfc Real.log (1 + E) - E =
      U * Matrix.diagonal (fun i ↦ ((Real.log (1 + d i) - d i : ℝ) : 𝕜)) * Uᴴ := by
    rw [hlog]; conv_lhs => rhs; rw [hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
    by_cases hij : i = j <;> simp [hij]
  have hnorm : ‖cfc Real.log (1 + E) - E‖ =
      ‖Matrix.diagonal (fun i ↦ ((Real.log (1 + d i) - d i : ℝ) : 𝕜))‖ := by
    rw [hdiff, show U = (hE.eigenvectorUnitary : Matrix ι ι 𝕜) from rfl,
      ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  rw [hnorm, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [RCLike.norm_ofReal]
  have hdi : |d i| ≤ ‖E‖ := by
    rw [hE.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm d i
  exact (abs_log_one_add_sub_le (hdi.trans hEn)).trans (by rw [← sq_abs (d i)]; gcongr)

/-- Continuous Hermitian-modulus **Lie–Trotter product formula** (Lemma 7, Eq. 1289 / 117):
for Hermitian `L i`, `|∏ i, exp (θ • L i)| ^ θ⁻¹ → exp (∑ i, L i)` as `θ → 0⁺`. -/
theorem tendsto_cfc_abs_matFinProd_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {L : Fin n → Matrix ι ι ℂ} (hL : ∀ i, (L i).IsHermitian) :
    Tendsto
      (fun θ : ℝ ↦ (CFC.abs (matFinProd fun i ↦ NormedSpace.exp ((θ : ℂ) • L i))) ^ θ⁻¹)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (NormedSpace.exp (∑ i, L i))) := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let M : ℝ → Matrix ι ι ℂ := fun θ ↦ matFinProd fun i ↦ NormedSpace.exp ((θ : ℂ) • L i)
  let Q : ℝ → Matrix ι ι ℂ := fun θ ↦ (M θ)ᴴ * M θ
  let E : ℝ → Matrix ι ι ℂ := fun θ ↦ Q θ - 1
  have hM_unit : ∀ θ : ℝ, IsUnit (M θ) := fun θ ↦
    isUnit_matFinProd fun i ↦ Matrix.isUnit_exp _
  have hQ_pd : ∀ θ : ℝ, (Q θ).PosDef := fun θ ↦
    Matrix.PosDef.conjTranspose_mul_self (M θ) (Matrix.mulVec_injective_of_isUnit (hM_unit θ))
  have hM0 : M 0 = 1 := matFinProd_exp_zero L
  have hQ0 : Q 0 = 1 := by simp [Q, hM0]
  have hE0 : E 0 = 0 := by simp [E, hQ0]
  have hdM_foldl := hasDerivAt_foldl_exp_smul (A := Matrix ι ι ℂ) L
  have hM_eq : (fun θ : ℝ ↦ Fin.foldl n (fun acc i ↦ acc * NormedSpace.exp (θ • L i)) 1) = M :=
    funext fun θ ↦ by
      simp only [M, matFinProd_def]
      refine congrArg (fun f ↦ Fin.foldl n f (1 : Matrix ι ι ℂ)) ?_
      funext acc i
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
  have hdM := hdM_foldl.congr_of_eventuallyEq
    (Eventually.of_forall fun θ ↦ (congrFun hM_eq θ).symm)
  let adjL : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r X ↦ by ext i j; simp [Matrix.conjTranspose_apply] }
  let adjCL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    adjL.mkContinuous 1 fun X ↦ by
      simp only [adjL, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [← Matrix.star_eq_conjTranspose, norm_star]
  have hdM_adj := adjCL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdM
  have hsum : adjCL (∑ i : Fin n, L i) = ∑ i, L i := by
    change (∑ i : Fin n, L i)ᴴ = ∑ i, L i
    rw [Matrix.conjTranspose_sum]
    exact sum_congr rfl fun i _ ↦ (hL i).eq
  rw [hsum] at hdM_adj
  have hdQ := hdM_adj.mul hdM
  have hdQ' : HasDerivAt Q ((2 : ℝ) • ∑ i, L i) 0 := by
    refine (hdQ.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    change (∑ i, L i) * M 0 + (M 0)ᴴ * ∑ i, L i = (2 : ℝ) • ∑ i, L i
    rw [hM0, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← two_smul ℝ]
  have hdE := hdQ'.sub_const 1
  have hslope_E : Tendsto (fun θ : ℝ ↦ (2 * θ)⁻¹ • E θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∑ i, L i)) := by
    have h0 := ((hasDerivAt_iff_tendsto_slope.mp hdE).mono_left
      (nhdsWithin_mono _ (fun _ (ht : _ ∈ Set.Ioi 0) ↦ ne_of_gt ht))).const_smul (2⁻¹ : ℝ)
    simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul] at h0
    refine h0.congr (fun θ ↦ ?_)
    simp only [slope, vsub_eq_sub, show Q 0 - 1 = 0 from hE0, sub_zero, smul_smul,
      _root_.mul_inv_rev, mul_comm θ⁻¹ 2⁻¹]
    rfl
  have hE_lim : Tendsto E (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    hdE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
      (by dsimp only [E] at hE0 ⊢; rw [hE0])
  have hE_half : ∀ᶠ θ in nhdsWithin 0 (Set.Ioi 0), ‖E θ‖ ≤ 1 / 2 :=
    (Metric.tendsto_nhds.mp hE_lim (1 / 2) (by norm_num)).mono fun θ hθ ↦ by
      simpa only [dist_zero_right] using hθ.le
  have hnorm_slope : Tendsto (fun θ : ℝ ↦ (2 * θ)⁻¹ * ‖E θ‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ‖∑ i, L i‖) := by
    refine (hslope_E.norm).congr' (eventually_nhdsWithin_of_forall fun θ (hθ : 0 < θ) ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hrem_norm : Tendsto (fun θ : ℝ ↦ ((2 * θ)⁻¹ * ‖E θ‖) * (2 * ‖E θ‖))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [mul_zero, norm_zero] using hnorm_slope.mul ((hE_lim.norm).const_mul 2)
  have hlog_rem : Tendsto (fun θ : ℝ ↦ (2 * θ)⁻¹ • cfc Real.log (Q θ) - (2 * θ)⁻¹ • E θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_nhdsWithin_of_forall fun θ (hθ : 0 < θ) ↦ hθ).and hE_half |>.mono
        fun θ ⟨hθ, hEn⟩ ↦ ?_) hrem_norm
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have h1E : Q θ = 1 + E θ := by simp [E]
    have hEh : (E θ).IsHermitian := (hQ_pd θ).isHermitian.sub Matrix.isHermitian_one
    calc (2 * θ)⁻¹ * ‖cfc Real.log (Q θ) - E θ‖
        ≤ (2 * θ)⁻¹ * (2 * ‖E θ‖ ^ 2) := by
          rw [h1E]; exact mul_le_mul_of_nonneg_left (norm_cfc_log_one_add_sub_le hEh hEn)
            (inv_nonneg.mpr (by positivity))
      _ = ((2 * θ)⁻¹ * ‖E θ‖) * (2 * ‖E θ‖) := by ring
  have harg : Tendsto (fun θ : ℝ ↦ (2 * θ)⁻¹ • cfc Real.log (Q θ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∑ i, L i)) := by
    simpa only [sub_add_cancel, zero_add] using hlog_rem.add hslope_E
  have hexp_lim := ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).continuous.tendsto _).comp harg
  refine hexp_lim.congr' (eventually_nhdsWithin_of_forall fun θ (hθ : 0 < θ) ↦ ?_)
  dsimp only [Function.comp_apply]
  have hQ_rpow : (CFC.abs (M θ)) ^ θ⁻¹ = NormedSpace.exp ((2 * θ)⁻¹ • cfc Real.log (Q θ)) := by
    have habs : CFC.abs (M θ) = (Q θ) ^ ((1 : ℝ) / 2) := by
      rw [CFC.abs, Matrix.star_eq_conjTranspose, CFC.sqrt_eq_rpow]
    rw [habs, CFC.rpow_rpow _ _ _ (hQ_pd θ).isStrictlyPositive,
      (hQ_pd θ).rpow_eq_exp_smul_cfc_log]
    congr 2; ring
  exact hQ_rpow.symm

private lemma exp_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (NormedSpace.exp M).map Complex.ofReal = NormedSpace.exp (M.map Complex.ofReal) := by
  ext i j
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • (M ^ k) i j : ℂ))
      (((NormedSpace.exp M i j : ℝ) : ℂ)) := by
    have hs := (Matrix.exp_series_hasSum_exp_apply M i j).map Complex.ofRealHom
      Complex.continuous_ofReal
    refine hs.congr fun k ↦ ?_
    simp [Rat.smul_def]
  have h2 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((M.map Complex.ofReal) ^ k) i j)
      (NormedSpace.exp (M.map Complex.ofReal) i j) :=
    Matrix.exp_series_hasSum_exp_apply (M.map Complex.ofReal) i j
  have hpow : ∀ k : ℕ, ((M ^ k) i j : ℂ) = ((M.map Complex.ofReal) ^ k) i j := fun k ↦ by
    have : (M.map Complex.ofRealHom) ^ k = (M ^ k).map Complex.ofRealHom :=
      (RingHom.mapMatrix Complex.ofRealHom).map_pow M k |>.symm
    exact congrFun₂ this.symm i j
  simp_rw [Rat.smul_def, hpow] at h1
  exact h1.unique (h2.congr fun k ↦ by simp [Rat.smul_def])

private lemma cfc_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    cfc f (M.map Complex.ofReal) = (cfc f M).map Complex.ofReal := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  let d : ι → ℝ := hM.eigenvalues
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal d * Uᴴ := by
    have h0 := hM.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  let UC : Matrix ι ι ℂ := U.map Complex.ofReal
  have hUC_uu : UC * UCᴴ = 1 := by
    ext i j; have h := congrArg (fun A : Matrix ι ι ℝ ↦ (A i j : ℂ)) hUU
    by_cases hij : i = j
    · subst hij; simpa [UC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    · simpa [UC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hij] using h
  have hUC_uu' : UCᴴ * UC = 1 := by
    ext i j; have h := congrArg (fun A : Matrix ι ι ℝ ↦ (A i j : ℂ)) hUU'
    by_cases hij : i = j
    · subst hij; simpa [UC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    · simpa [UC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hij] using h
  have hspecC : M.map Complex.ofReal = UC * Matrix.diagonal (fun i ↦ (d i : ℂ)) * UCᴴ := by
    conv_lhs => rw [hspec]
    ext i j; simp only [UC, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]; push_cast
    refine sum_congr rfl fun k _ ↦ ?_; rw [sum_mul, sum_eq_single k]
    · simp [Complex.conj_ofReal]
    · intro l _ hl; simp [hl]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hMC : (M.map Complex.ofReal).IsHermitian := by
    ext i j; have hij := congrFun₂ hM i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, star_trivial] at hij ⊢; rw [hij]
  have hDh : (Matrix.diagonal fun i ↦ (d i : ℂ)).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hinter : M.map Complex.ofReal * UC = UC * Matrix.diagonal fun i ↦ (d i : ℂ) := by
    rw [hspecC, Matrix.mul_assoc, hUC_uu', Matrix.mul_one]
  have hcfcC := hMC.cfc_mul_eq_mul_cfc hDh hinter f
  have hcfcC_diag : cfc f (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Matrix.diagonal fun i ↦ (f (d i) : ℂ) := by
    convert cfc_diagonal_ofReal (𝕜 := ℂ) f d
  rw [hcfcC_diag] at hcfcC
  have hcfcM : cfc f M = U * Matrix.diagonal (fun i ↦ f (d i)) * Uᴴ := by
    have hDhr : (Matrix.diagonal d).IsHermitian := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hinterR : M * U = U * Matrix.diagonal d := by
      rw [hspec, Matrix.mul_assoc, hUU', Matrix.mul_one]
    have hm := hM.cfc_mul_eq_mul_cfc hDhr hinterR f
    have hcfcM_diag : cfc f (Matrix.diagonal d) = Matrix.diagonal fun i ↦ f (d i) := by
      convert cfc_diagonal_ofReal (𝕜 := ℝ) f d
    rw [hcfcM_diag] at hm
    calc cfc f M = cfc f M * (U * Uᴴ) := by rw [hUU, Matrix.mul_one]
      _ = (cfc f M * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ f (d i)) * Uᴴ := by rw [hm]
  have hmap_cfc : (cfc f M).map Complex.ofReal =
      UC * Matrix.diagonal (fun i ↦ (f (d i) : ℂ)) * UCᴴ := by
    conv_lhs => rw [hcfcM]
    ext i j; simp only [UC, Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]; push_cast
    refine sum_congr rfl fun k _ ↦ ?_; rw [sum_mul, sum_eq_single k]
    · simp [Complex.conj_ofReal]
    · intro l _ hl; simp [hl]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  calc cfc f (M.map Complex.ofReal) = cfc f (M.map Complex.ofReal) * (UC * UCᴴ) := by
        rw [hUC_uu, Matrix.mul_one]
    _ = (cfc f (M.map Complex.ofReal) * UC) * UCᴴ := by rw [Matrix.mul_assoc]
    _ = UC * Matrix.diagonal (fun i ↦ (f (d i) : ℂ)) * UCᴴ := by rw [hcfcC]
    _ = (cfc f M).map Complex.ofReal := hmap_cfc.symm

/-- For any T-symmetric real tensor `A`, `tCfc f` commutes with `tToComplex`. -/
theorem tCfc_tToComplex {m p : ℕ} [NeZero p] (f : ℝ → ℝ) {A : Tensor3 m m p ℝ}
    (hA : IsTSymm A) :
    tCfc f (tToComplex A) = tToComplex (tCfc f A) := by
  apply bcirc_injective
  rw [bcirc_tCfc, bcirc_tToComplex, bcirc_tToComplex, bcirc_tCfc]
  exact cfc_map_ofReal f (Matrix.isHermitian_iff_isSymm.mpr ((isTSymm_iff_bcirc_isSymm A).mp hA))

/-- Continuous Hermitian-modulus **Lie–Trotter product formula** for TPD tensors (Lemma 7,
Eq. 117): `|∏ i, C i ^ θ| ^ θ⁻¹ → tToComplex (tExp (∑ i, tLog (C i)))` as `θ → 0⁺`. -/
theorem tendsto_tRpow_tAbs_tFinProd_tCpow {m p : ℕ} [NeZero p] {n : ℕ}
    {C : Fin n → Tensor3 m m p ℝ} (hC : ∀ i, IsTPD (C i)) :
    Tendsto
      (fun θ : ℝ ↦ tRpow (tAbs (tFinProd fun i ↦ tCpow (C i) (θ : ℂ))) θ⁻¹)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (tToComplex (tExp (∑ i, tLog (C i))))) := by
  let L : Fin n → Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    fun i ↦ cfc Real.log (bcirc (tToComplex (C i)))
  have hL : ∀ i, (L i).IsHermitian := fun i ↦ isHermitian_cfc _ _
  have hmat := tendsto_cfc_abs_matFinProd_exp_smul hL
  have hsum : bcirc (tToComplex (tExp (∑ i, tLog (C i)))) = NormedSpace.exp (∑ i, L i) := by
    rw [bcirc_tToComplex, bcirc_tExp, exp_map_ofReal]
    congr 1
    have hsum_b : (∑ i, bcirc (tLog (C i))) = bcirc (∑ i, tLog (C i)) := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp only [bcirc_apply, Matrix.sum_apply, Finset.sum_apply]
    rw [← hsum_b]
    have hmap_sum : (∑ i, bcirc (tLog (C i))).map Complex.ofReal =
        ∑ i, (bcirc (tLog (C i))).map Complex.ofReal := by
      ext a b; simp [Matrix.sum_apply]
    rw [hmap_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [bcirc_tLog]
    have hCi : (bcirc (C i)).IsHermitian := ((isTPD_iff_bcirc_posDef (C i)).mp (hC i)).isHermitian
    exact (cfc_map_ofReal Real.log hCi).symm
  have hmat' : Tendsto
      (fun θ : ℝ ↦ bcirc (tRpow (tAbs (tFinProd fun i ↦ tCpow (C i) (θ : ℂ))) θ⁻¹))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (bcirc (tToComplex (tExp (∑ i, tLog (C i)))))) := by
    rw [hsum]
    refine hmat.congr fun θ ↦ ?_
    simp only [bcirc_tRpow, bcirc_tAbs, bcirc_tFinProd, bcirc_tCpow, L]
  have hcont := (continuous_bcircInv (m := m) (p := p) (𝕜 := ℂ)).tendsto _ |>.comp hmat'
  simpa only [Function.comp_def, bcircInv_bcirc] using hcont

end LieTrotter

end Papers.arxiv_2109_13831
end
