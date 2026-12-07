module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable discrete time
   birth and death processes", arXiv:2106.03284, https://arxiv.org/abs/2106.03284, DOI:
   https://doi.org/10.1063/5.0079228. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03284.DiscreteBDMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Finite-Lattice Birth-and-Death Processes and Jacobi Spectral Solutions

Formalization under standard Lean axioms of the finite-lattice (`Fin (N + 1)`) spectral theory of
continuous-time and discrete-time birth-and-death processes in Section 3 (`\label{sec:dtbd}`,
lines 273–710) of Ryu Sasaki, *Exactly solvable discrete time birth and death processes*,
`arXiv:2106.03284v1` (`main.tex`), covering `L_{BD}`,
`L = 1 + t_S • L_{BD}`, `\widetilde{\mathcal H}`, `\phi_0`, `\mathcal H`,
`{}^t\mathcal A \mathcal A`, `\pi`, automatic finite completeness, IVPs, spectral representations,
dual norm-ratio theorems, sinusoidal coordinates, and the `N = 2` Ehrenfest/Krawtchouk witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03284

open Filter Finset
open scoped BigOperators Matrix Topology

private lemma sum_fin_ite_val {N : ℕ} {P : Fin (N + 1) → Prop} [DecidablePred P]
    (f : Fin (N + 1) → ℝ) (u : Fin (N + 1)) (hu : ∀ z, P z ↔ z = u) :
    ∑ z : Fin (N + 1), (if P z then f z else 0) = f u := by
  simp only [hu, sum_ite_eq', mem_univ, ↓reduceIte]
private lemma tendsto_sum_univ {N : ℕ} {α : Type*} {l : Filter α} {f : Fin (N + 1) → α → ℝ}
    {g : Fin (N + 1) → ℝ} (hf : ∀ n, Tendsto (f n) l (𝓝 (g n))) :
    Tendsto (fun a ↦ ∑ n : Fin (N + 1), f n a) l (𝓝 (∑ n : Fin (N + 1), g n)) :=
  ((continuous_finsetSum univ fun n _ ↦ continuous_apply n).tendsto g).comp
    (tendsto_pi_nhds.mpr hf)
private lemma diagonal_conj_apply {N : ℕ} (d₁ d₂ : Fin (N + 1) → ℝ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (x y : Fin (N + 1)) :
    (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) x y = d₁ x * M x y * d₂ y := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-! ### 1. Continuous-time finite birth-and-death rates and generator `L_{BD}` -/
section FiniteContinuousBD
variable {N : ℕ} {B D : ℕ → ℝ}

/-- Admissible continuous-time BD rates on `{0, ..., N}` with reflecting boundaries. -/
def IsFinContBDRates (N : ℕ) (B D : ℕ → ℝ) : Prop :=
  D 0 = 0 ∧ B N = 0 ∧ (∀ x < N, 0 < B x) ∧ ∀ x, 1 ≤ x → x ≤ N → 0 < D x
lemma isFinContBDRates_def (N : ℕ) (B D : ℕ → ℝ) : IsFinContBDRates N B D =
    (D 0 = 0 ∧ B N = 0 ∧ (∀ x < N, 0 < B x) ∧ ∀ x, 1 ≤ x → x ≤ N → 0 < D x) := by rfl
@[grind =] lemma isFinContBDRates_iff : IsFinContBDRates N B D ↔
    D 0 = 0 ∧ B N = 0 ∧ (∀ x < N, 0 < B x) ∧ ∀ x, 1 ≤ x → x ≤ N → 0 < D x := by rfl
lemma IsFinContBDRates.D_zero (h : IsFinContBDRates N B D) : D 0 = 0 := h.1
lemma IsFinContBDRates.B_last (h : IsFinContBDRates N B D) : B N = 0 := h.2.1
lemma IsFinContBDRates.B_pos (h : IsFinContBDRates N B D) {x : ℕ} (hx : x < N) :
    0 < B x := h.2.2.1 x hx
lemma IsFinContBDRates.D_pos (h : IsFinContBDRates N B D) {x : ℕ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ N) :
    0 < D x := h.2.2.2 x hx₁ hx₂
lemma IsFinContBDRates.B_nonneg (h : IsFinContBDRates N B D) {x : ℕ} (hx : x ≤ N) : 0 ≤ B x :=
  (lt_or_eq_of_le hx).elim (fun hlt ↦ (h.B_pos hlt).le) fun hEq ↦ by simp [hEq, h.B_last]
lemma IsFinContBDRates.D_nonneg (h : IsFinContBDRates N B D) {x : ℕ} (hx : x ≤ N) : 0 ≤ D x :=
  (eq_or_ne x 0).elim (fun h0 ↦ by simp [h0, h.D_zero]) fun hne ↦
    (h.D_pos (Nat.one_le_iff_ne_zero.mpr hne) hx).le
lemma IsFinContBDRates.add_pos (h : IsFinContBDRates N B D) (hN : 1 ≤ N) {x : ℕ} (hx : x ≤ N) :
    0 < B x + D x :=
  (eq_or_ne x 0).elim (fun h0 ↦ by subst h0; linarith [h.B_pos (by omega : 0 < N), h.D_zero])
    fun hne ↦ by linarith [h.B_nonneg hx, h.D_pos (Nat.one_le_iff_ne_zero.mpr hne) hx]
/-- Tri-diagonal continuous-time birth-and-death generator `L_{BD}` on `Fin (N + 1)`. -/
def finContBDMatrix (N : ℕ) (B D : ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦ if (x : ℕ) = (y : ℕ) then -B y - D y
    else if (x : ℕ) = (y : ℕ) + 1 then B y else if (x : ℕ) + 1 = (y : ℕ) then D y else 0
lemma finContBDMatrix_def (N : ℕ) (B D : ℕ → ℝ) : finContBDMatrix N B D =
    Matrix.of fun (x y : Fin (N + 1)) ↦ if (x : ℕ) = (y : ℕ) then -B y - D y
      else if (x : ℕ) = (y : ℕ) + 1 then B y else if (x : ℕ) + 1 = (y : ℕ) then D y else 0 :=
  by rfl
lemma finContBDMatrix_apply (N : ℕ) (B D : ℕ → ℝ) (x y : Fin (N + 1)) :
    finContBDMatrix N B D x y = if (x : ℕ) = (y : ℕ) then -B y - D y
      else if (x : ℕ) = (y : ℕ) + 1 then B y else if (x : ℕ) + 1 = (y : ℕ) then D y else 0 :=
  by rfl
@[simp, grind =] lemma finContBDMatrix_diag (N : ℕ) (B D : ℕ → ℝ) (x : Fin (N + 1)) :
    finContBDMatrix N B D x x = -B x - D x := by simp [finContBDMatrix_apply]
@[simp, grind =] lemma finContBDMatrix_succ_castSucc (N : ℕ) (B D : ℕ → ℝ) (y : Fin N) :
    finContBDMatrix N B D y.succ y.castSucc = B y := by simp [finContBDMatrix_apply]
@[simp, grind =] lemma finContBDMatrix_castSucc_succ (N : ℕ) (B D : ℕ → ℝ) (x : Fin N) :
    finContBDMatrix N B D x.castSucc x.succ = D ((x : ℕ) + 1) := by
  rw [finContBDMatrix_apply]; simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | rfl
/-- Tri-diagonality of `finContBDMatrix`: entries vanish whenever `2 ≤ |(x : ℤ) - (y : ℤ)|`. -/
theorem finContBDMatrix_eq_zero_of_two_le_abs_sub (N : ℕ) (B D : ℕ → ℝ) {x y : Fin (N + 1)}
    (h : 2 ≤ |(x : ℤ) - (y : ℤ)|) : finContBDMatrix N B D x y = 0 := by
  rcases abs_cases ((x : ℤ) - (y : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    · rw [hab] at h; rw [finContBDMatrix_apply]; split_ifs <;> first | omega | rfl
private lemma finContBDMatrix_eq_add_three (N : ℕ) (B D : ℕ → ℝ) (x y : Fin (N + 1)) :
    finContBDMatrix N B D x y = (if x = y then -B y - D y else 0) +
      (if (x : ℕ) = (y : ℕ) + 1 then B y else 0) +
      (if (x : ℕ) + 1 = (y : ℕ) then D y else 0) := by
  rw [finContBDMatrix_apply, if_congr Fin.ext_iff.symm rfl rfl]
  split_ifs with h₀ <;> first | (subst h₀; omega) | omega | ring
/-- Under `D 0 = 0` and `B N = 0`, every column of `finContBDMatrix N B D` sums to zero. -/
theorem col_sum_finContBDMatrix (N : ℕ) (hD₀ : D 0 = 0) (hB_N : B N = 0) (y : Fin (N + 1)) :
    ∑ x : Fin (N + 1), finContBDMatrix N B D x y = 0 := by
  simp only [finContBDMatrix_eq_add_three, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [(lt_or_eq_of_le (Nat.le_of_lt_succ y.isLt)).elim (fun _ ↦ sum_fin_ite_val
      (fun _ ↦ B y) ⟨(y : ℕ) + 1, by omega⟩ fun x ↦ by rw [Fin.ext_iff])
      fun hy ↦ by simp [hy, hB_N],
    (eq_or_ne (y : ℕ) 0).elim (fun hy ↦ by simp [hy, hD₀]) fun _ ↦ sum_fin_ite_val
      (fun _ ↦ D y) ⟨(y : ℕ) - 1, by omega⟩ fun x ↦ by rw [Fin.ext_iff]; dsimp; omega]
  ring
/-- Inner-point forward rate formula for `finContBDMatrix` at `1 ≤ (x : ℕ)` with `x + 1 ≤ N`. -/
theorem finContBDMatrix_mulVec_inner (N : ℕ) (B D : ℕ → ℝ) (p : Fin (N + 1) → ℝ)
    {x : Fin (N + 1)} (hx₁ : 1 ≤ (x : ℕ)) (hx₂ : (x : ℕ) + 1 ≤ N) :
    (finContBDMatrix N B D).mulVec p x = -(B x + D x) * p x +
      B ((x : ℕ) - 1) * p ⟨(x : ℕ) - 1, by omega⟩ +
      D ((x : ℕ) + 1) * p ⟨(x : ℕ) + 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, finContBDMatrix_eq_add_three, right_distrib,
    sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_fin_ite_val (fun y ↦ B y * p y) ⟨(x : ℕ) - 1, by omega⟩
      (fun y ↦ by rw [Fin.ext_iff]; dsimp; omega),
    sum_fin_ite_val (fun y ↦ D y * p y) ⟨(x : ℕ) + 1, by omega⟩
      (fun y ↦ by rw [Fin.ext_iff]; dsimp; omega)]; ring
/-- Left-endpoint (`0`) forward rate formula when `1 ≤ N` and `D 0 = 0`. -/
theorem finContBDMatrix_mulVec_zero (hN : 1 ≤ N) (hD₀ : D 0 = 0) (p : Fin (N + 1) → ℝ) :
    (finContBDMatrix N B D).mulVec p 0 = -B 0 * p 0 + D 1 * p ⟨1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, finContBDMatrix_eq_add_three, right_distrib,
    sum_add_distrib, ite_mul, zero_mul]
  rw [show ∑ y : Fin (N + 1), (if (0 : Fin (N + 1)) = y then (-B y - D y) * p y else 0) =
      -B 0 * p 0 by simp [hD₀],
    show ∑ y : Fin (N + 1), (if ((0 : Fin (N + 1)) : ℕ) = (y : ℕ) + 1 then B y * p y else 0) = 0
      by simp, add_zero, sum_fin_ite_val (fun y ↦ D y * p y) ⟨1, by omega⟩
      (fun y ↦ by rw [Fin.ext_iff]; dsimp; omega)]
/-- Right-endpoint (`Fin.last N`) forward rate formula when `1 ≤ N` and `B N = 0`. -/
theorem finContBDMatrix_mulVec_last (hN : 1 ≤ N) (hB_N : B N = 0) (p : Fin (N + 1) → ℝ) :
    (finContBDMatrix N B D).mulVec p (Fin.last N) =
      B (N - 1) * p ⟨N - 1, by omega⟩ - D N * p (Fin.last N) := by
  simp only [Matrix.mulVec, dotProduct, finContBDMatrix_eq_add_three, right_distrib,
    sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, Fin.val_last, hB_N]
  rw [sum_fin_ite_val (fun y ↦ B y * p y) ⟨N - 1, by omega⟩
      (fun y ↦ by rw [Fin.ext_iff]; dsimp; omega),
    sum_eq_zero fun y _ ↦ by have hy := y.isLt; split_ifs <;> first | omega | rfl]; ring
/-- Conservation of total probability along solutions of the Kolmogorov forward ODE. -/
theorem hasDerivAt_sum_eq_zero_of_finContBDMatrix (hD₀ : D 0 = 0) (hB_N : B N = 0)
    {P : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hP : ∀ x, HasDerivAt (fun s ↦ P s x) (((finContBDMatrix N B D).mulVec (P t)) x) t) :
    HasDerivAt (fun s ↦ ∑ x : Fin (N + 1), P s x) 0 t := by
  have hsum : ∑ x : Fin (N + 1), (finContBDMatrix N B D).mulVec (P t) x = 0 := by
    simp only [Matrix.mulVec, dotProduct]; rw [sum_comm]
    simp_rw [← sum_mul, col_sum_finContBDMatrix N hD₀ hB_N, zero_mul, sum_const_zero]
  simpa only [sum_fn, hsum] using
    HasDerivAt.sum (u := (univ : Finset (Fin (N + 1)))) fun x _ ↦ hP x
/-- Global conservation `∑ x, P t x = 1` across all `t : ℝ` for forward ODE solutions. -/
theorem sum_eq_one_of_hasDerivAt_finContBDMatrix (hD₀ : D 0 = 0) (hB_N : B N = 0)
    {P : ℝ → Fin (N + 1) → ℝ}
    (hP : ∀ t x, HasDerivAt (fun s ↦ P s x) (((finContBDMatrix N B D).mulVec (P t)) x) t)
    (h0 : ∑ x : Fin (N + 1), P 0 x = 1) (t : ℝ) : ∑ x : Fin (N + 1), P t x = 1 :=
  have hf := fun s ↦ hasDerivAt_sum_eq_zero_of_finContBDMatrix hD₀ hB_N (hP s)
  (is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt)
    (fun s ↦ (hf s).deriv) t 0).trans h0
end FiniteContinuousBD

/-! ### 2. Affine bridge between continuous-time and discrete-time birth-and-death chains -/
section DiscreteContinuousBridge
variable {N : ℕ} {B D : ℕ → ℝ} {t_S : ℝ}

/-- Rescaling continuous-time rates by `0 < t_S` with `t_S * (B x + D x) < 1` gives discrete. -/
theorem IsFinContBDRates.isFinDiscreteBDRates_mul (h : IsFinContBDRates N B D) (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (B x + D x) < 1) :
    IsFinDiscreteBDRates N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x) :=
  isFinDiscreteBDRates_iff.mpr ⟨by simp [h.D_zero], by simp [h.B_last],
    fun _ hx ↦ mul_pos ht (h.B_pos hx), fun _ h₁ h₂ ↦ mul_pos ht (h.D_pos h₁ h₂),
    fun x hx ↦ by linarith [hbdd x hx]⟩
/-- Exact operator affine relation `L = 1 + t_S • L_{BD}`. -/
theorem finDiscreteBDMatrix_mul_eq (N : ℕ) (B D : ℕ → ℝ) (t_S : ℝ) :
    finDiscreteBDMatrix N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x) =
      1 + t_S • finContBDMatrix N B D := by
  ext x y; rw [finDiscreteBDMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    finContBDMatrix_apply, Matrix.one_apply, smul_eq_mul]
  rcases eq_or_ne x y with rfl | hne
  · simp; ring
  · simp only [hne, (Fin.val_ne_iff.mpr hne : (x : ℕ) ≠ (y : ℕ)), ↓reduceIte, zero_add]
    split_ifs <;> ring
/-- Common-eigenvector and affine-eigenvalue equivalence for `t_S ≠ 0`. -/
theorem finDiscreteBDMatrix_mul_eigenvector_iff (ht : t_S ≠ 0) (v : Fin (N + 1) → ℝ) (μ : ℝ) :
    (finDiscreteBDMatrix N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x)).mulVec v =
      (1 + t_S * μ) • v ↔ (finContBDMatrix N B D).mulVec v = μ • v := by
  rw [finDiscreteBDMatrix_mul_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    add_smul, one_smul, mul_smul, add_right_inj]
  exact ⟨fun h ↦ by have h' := congrArg (t_S⁻¹ • ·) h; rwa [smul_smul, smul_smul,
    inv_mul_cancel₀ ht, one_smul, one_smul] at h', fun h ↦ by rw [h]⟩
end DiscreteContinuousBridge

/-! ### 3. Difference operator `\widetilde{\mathcal H}`, ground state `\phi_0`, Jacobi matrix
`\mathcal H = {}^t\mathcal A \mathcal A`, and stationary distribution `\pi` -/
section DifferenceAndJacobiMatrices
variable {N : ℕ} {B D : ℕ → ℝ}

/-- Tri-diagonal backward difference matrix `\widetilde{\mathcal H}` on `Fin (N + 1)`. -/
def finDiffMatrix (N : ℕ) (B D : ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦ if (x : ℕ) = (y : ℕ) then B x + D x
    else if (x : ℕ) + 1 = (y : ℕ) then -B x else if (x : ℕ) = (y : ℕ) + 1 then -D x else 0
lemma finDiffMatrix_def (N : ℕ) (B D : ℕ → ℝ) : finDiffMatrix N B D =
    Matrix.of fun (x y : Fin (N + 1)) ↦ if (x : ℕ) = (y : ℕ) then B x + D x
      else if (x : ℕ) + 1 = (y : ℕ) then -B x else if (x : ℕ) = (y : ℕ) + 1 then -D x else 0 :=
  by rfl
lemma finDiffMatrix_apply (N : ℕ) (B D : ℕ → ℝ) (x y : Fin (N + 1)) :
    finDiffMatrix N B D x y = if (x : ℕ) = (y : ℕ) then B x + D x
      else if (x : ℕ) + 1 = (y : ℕ) then -B x else if (x : ℕ) = (y : ℕ) + 1 then -D x else 0 :=
  by rfl
@[simp, grind =] lemma finDiffMatrix_diag (N : ℕ) (B D : ℕ → ℝ) (x : Fin (N + 1)) :
    finDiffMatrix N B D x x = B x + D x := by simp [finDiffMatrix_apply]
lemma finDiffMatrix_eq_zero_of_two_le_abs_sub (N : ℕ) (B D : ℕ → ℝ) {x y : Fin (N + 1)}
    (h : 2 ≤ |(x : ℤ) - (y : ℤ)|) : finDiffMatrix N B D x y = 0 := by
  rcases abs_cases ((x : ℤ) - (y : ℤ)) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    · rw [hab] at h; rw [finDiffMatrix_apply]; split_ifs <;> first | omega | rfl
/-- Duality relation `\widetilde{\mathcal H} = -(L_{BD})ᵀ`. -/
theorem finDiffMatrix_eq_neg_transpose (N : ℕ) (B D : ℕ → ℝ) :
    finDiffMatrix N B D = -(finContBDMatrix N B D)ᵀ := by
  ext x y; simp only [finDiffMatrix_apply, Matrix.neg_apply, Matrix.transpose_apply,
    finContBDMatrix_apply]; split_ifs <;> first | omega | ring
private lemma finDiffMatrix_eq_add_three (N : ℕ) (B D : ℕ → ℝ) (x y : Fin (N + 1)) :
    finDiffMatrix N B D x y = (if x = y then B x + D x else 0) +
      (if (x : ℕ) + 1 = (y : ℕ) then -B x else 0) +
      (if (x : ℕ) = (y : ℕ) + 1 then -D x else 0) := by
  rw [finDiffMatrix_apply, if_congr Fin.ext_iff.symm rfl rfl]
  split_ifs with h₀ <;> first | (subst h₀; omega) | omega | ring
/-- Bridge from `finDiffMatrix` to `ℕ → ℝ` difference equations under `D 0 = 0`, `B N = 0`. -/
theorem finDiffMatrix_mulVec_comp_val (hD₀ : D 0 = 0) (hB_N : B N = 0) (u : ℕ → ℝ)
    (x : Fin (N + 1)) : ((finDiffMatrix N B D).mulVec (fun y : Fin (N + 1) ↦ u y)) x =
      B x * (u x - u ((x : ℕ) + 1)) + D x * (u x - u ((x : ℕ) - 1)) := by
  simp only [Matrix.mulVec, dotProduct, finDiffMatrix_eq_add_three, right_distrib,
    sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  have hsup : ∑ y : Fin (N + 1), (if (x : ℕ) + 1 = (y : ℕ) then -B x * u y else 0) =
      -B x * u ((x : ℕ) + 1) := (lt_or_eq_of_le (Nat.le_of_lt_succ x.isLt)).elim
    (fun _ ↦ sum_fin_ite_val _ ⟨(x : ℕ) + 1, by omega⟩ fun y ↦ by rw [Fin.ext_iff]; dsimp; omega)
    fun hx ↦ (sum_eq_zero fun y _ ↦ by
      have hy := y.isLt; split_ifs <;> first | omega | rfl).trans (by rw [hx, hB_N]; ring)
  have hsub : ∑ y : Fin (N + 1), (if (x : ℕ) = (y : ℕ) + 1 then -D x * u y else 0) =
      -D x * u ((x : ℕ) - 1) := (eq_or_ne (x : ℕ) 0).elim (fun hx ↦ by simp [hx, hD₀]) fun _ ↦
    sum_fin_ite_val _ ⟨(x : ℕ) - 1, by omega⟩ fun y ↦ by rw [Fin.ext_iff]; dsimp; omega
  rw [hsup, hsub]; ring
lemma row_sum_finDiffMatrix (hD₀ : D 0 = 0) (hB_N : B N = 0) (x : Fin (N + 1)) :
    ∑ y : Fin (N + 1), finDiffMatrix N B D x y = 0 := by
  simpa [Matrix.mulVec, dotProduct] using finDiffMatrix_mulVec_comp_val hD₀ hB_N (fun _ ↦ 1) x
/-- The constant vector `fun _ ↦ 1` is a zero-eigenvalue eigenvector of `finDiffMatrix N B D`. -/
@[simp] theorem finDiffMatrix_mulVec_ones (hD₀ : D 0 = 0) (hB_N : B N = 0) :
    (finDiffMatrix N B D).mulVec (fun _ : Fin (N + 1) ↦ (1 : ℝ)) = 0 := by
  ext x; simpa using finDiffMatrix_mulVec_comp_val hD₀ hB_N (fun _ ↦ (1 : ℝ)) x
private def extendFinZero (v : Fin (N + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < N + 1 then v ⟨k, hk⟩ else 0
private lemma extendFinZero_val (v : Fin (N + 1) → ℝ) (y : Fin (N + 1)) :
    extendFinZero v y = v y := by simp [extendFinZero, y.isLt]
/-- Any eigenvector of `finDiffMatrix N B D` vanishing at `0` vanishes identically. -/
theorem eq_zero_of_finDiffMatrix_mulVec_eq (h : IsFinContBDRates N B D)
    {v : Fin (N + 1) → ℝ} {E : ℝ} (heig : (finDiffMatrix N B D).mulVec v = E • v)
    (hv₀ : v 0 = 0) : v = 0 := by
  let u := extendFinZero v
  have hu : ∀ k ≤ N, ∀ j ≤ k, u j = 0 := fun k ↦ by
    induction k with
    | zero =>
      intro _ j hj; obtain rfl : j = 0 := by omega
      exact (extendFinZero_val v 0).trans hv₀
    | succ m ih =>
      intro hm j hj; rcases lt_or_eq_of_le hj with _ | rfl
      · exact ih (by omega) j (by omega)
      · have hx := congr_fun heig ⟨m, by omega⟩
        rw [← funext (extendFinZero_val v), finDiffMatrix_mulVec_comp_val h.D_zero h.B_last u,
          Pi.smul_apply, smul_eq_mul] at hx; dsimp at hx
        rw [show extendFinZero v m = u m by rfl, ih (by omega) m le_rfl,
          ih (by omega) (m - 1) (by omega)] at hx
        nlinarith [h.B_pos (show m < N by omega)]
  ext x; exact (extendFinZero_val v x).symm.trans (hu N le_rfl x (Nat.le_of_lt_succ x.isLt))
/-- The top (`0`-th) component of any nonzero eigenvector of `finDiffMatrix N B D` is nonzero. -/
theorem apply_zero_ne_zero_of_finDiffMatrix_mulVec_eq (h : IsFinContBDRates N B D)
    {v : Fin (N + 1) → ℝ} {E : ℝ} (heig : (finDiffMatrix N B D).mulVec v = E • v)
    (hv : v ≠ 0) : v 0 ≠ 0 := fun hv₀ ↦ hv (eq_zero_of_finDiffMatrix_mulVec_eq h heig hv₀)
/-- Uniqueness of eigenvectors of `finDiffMatrix N B D` normalized at `0`. -/
theorem eq_of_finDiffMatrix_mulVec_eq (h : IsFinContBDRates N B D)
    {v₁ v₂ : Fin (N + 1) → ℝ} {E : ℝ} (heig₁ : (finDiffMatrix N B D).mulVec v₁ = E • v₁)
    (heig₂ : (finDiffMatrix N B D).mulVec v₂ = E • v₂) (h0 : v₁ 0 = v₂ 0) : v₁ = v₂ :=
  sub_eq_zero.mp (eq_zero_of_finDiffMatrix_mulVec_eq h
    (by rw [Matrix.mulVec_sub, heig₁, heig₂, smul_sub]) (by simp [h0]))
/-- Gershgorin bound `|E| ≤ 2 * (B x₀ + D x₀)` for any nonzero eigenvector of `finDiffMatrix`. -/
lemma exists_abs_eigenvalue_le_two_mul_of_finDiffMatrix (h : IsFinContBDRates N B D)
    {v : Fin (N + 1) → ℝ} {E : ℝ} (hv : v ≠ 0)
    (heig : (finDiffMatrix N B D).mulVec v = E • v) :
    ∃ x₀ : Fin (N + 1), |E| ≤ 2 * (B x₀ + D x₀) := by
  obtain ⟨x₀, _, hx₀⟩ := exists_max_image univ (fun x : Fin (N + 1) ↦ |v x|) univ_nonempty
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
  let u := extendFinZero v
  have hu_le : ∀ k : ℕ, |u k| ≤ |v x₀| := fun k ↦
    if hk : k < N + 1 then by simpa [u, extendFinZero, hk] using hx₀ ⟨k, hk⟩ (mem_univ _)
    else by simp [u, extendFinZero, hk]
  have hx := congr_fun heig x₀
  rw [← funext (extendFinZero_val v), finDiffMatrix_mulVec_comp_val h.D_zero h.B_last u x₀,
    Pi.smul_apply, smul_eq_mul, extendFinZero_val v x₀] at hx
  have hB := h.B_nonneg (Nat.le_of_lt_succ x₀.isLt)
  have hD := h.D_nonneg (Nat.le_of_lt_succ x₀.isLt)
  have htri := abs_add_le (B x₀ * (u x₀ - u ((x₀ : ℕ) + 1))) (D x₀ * (u x₀ - u ((x₀ : ℕ) - 1)))
  rw [hx, abs_mul E (v x₀), abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg hD] at htri
  refine ⟨x₀, le_of_mul_le_mul_right ?_ (lt_of_lt_of_le (abs_pos.mpr hz) (hx₀ z (mem_univ z)))⟩
  linarith [mul_le_mul_of_nonneg_left ((abs_sub (u x₀) (u ((x₀ : ℕ) + 1))).trans
      (add_le_add (hu_le x₀) (hu_le _))) hB,
    mul_le_mul_of_nonneg_left ((abs_sub (u x₀) (u ((x₀ : ℕ) - 1))).trans
      (add_le_add (hu_le x₀) (hu_le _))) hD]
/-- Ground-state weight function `\phi_0(x) = \sqrt{\prod_{y=0}^{x-1} B(y) / D(y + 1)}`. -/
noncomputable def finPhi0 (B D : ℕ → ℝ) (x : ℕ) : ℝ := √(∏ y ∈ range x, (B y / D (y + 1)))
lemma finPhi0_def (B D : ℕ → ℝ) :
    finPhi0 B D = fun x ↦ √(∏ y ∈ range x, (B y / D (y + 1))) := by rfl
lemma finPhi0_apply (B D : ℕ → ℝ) (x : ℕ) :
    finPhi0 B D x = √(∏ y ∈ range x, (B y / D (y + 1))) := by rfl
@[simp, grind =] lemma finPhi0_zero (B D : ℕ → ℝ) : finPhi0 B D 0 = 1 := by simp [finPhi0_apply]
private lemma prod_div_pos (h : IsFinContBDRates N B D) {x : ℕ} (hx : x ≤ N) :
    0 < ∏ y ∈ range x, (B y / D (y + 1)) := prod_pos fun y hy ↦ by
  rw [mem_range] at hy; exact div_pos (h.B_pos (by omega)) (h.D_pos (by omega) (by omega))
lemma IsFinContBDRates.finPhi0_pos (h : IsFinContBDRates N B D) {x : ℕ} (hx : x ≤ N) :
    0 < finPhi0 B D x := Real.sqrt_pos.mpr (prod_div_pos h hx)
lemma IsFinContBDRates.finPhi0_ne_zero (h : IsFinContBDRates N B D) {x : ℕ} (hx : x ≤ N) :
    finPhi0 B D x ≠ 0 := (h.finPhi0_pos hx).ne'
lemma IsFinContBDRates.finPhi0_sq (h : IsFinContBDRates N B D) {x : ℕ} (hx : x ≤ N) :
    (finPhi0 B D x) ^ 2 = ∏ y ∈ range x, (B y / D (y + 1)) := Real.sq_sqrt (prod_div_pos h hx).le
lemma IsFinContBDRates.finPhi0_succ (h : IsFinContBDRates N B D) {x : ℕ} (hx : x < N) :
    finPhi0 B D (x + 1) = finPhi0 B D x * (√(B x) / √(D (x + 1))) := by
  rw [finPhi0_apply, prod_range_succ, Real.sqrt_mul (prod_div_pos h hx.le).le,
    Real.sqrt_div (h.B_pos hx).le, ← finPhi0_apply]
lemma IsFinContBDRates.finPhi0_div (h : IsFinContBDRates N B D) {x : ℕ} (hx : x < N) :
    finPhi0 B D (x + 1) / finPhi0 B D x = √(B x) / √(D (x + 1)) := by
  rw [h.finPhi0_succ hx, mul_div_cancel_left₀ _ (h.finPhi0_ne_zero hx.le)]
lemma IsFinContBDRates.sqrt_D_mul_finPhi0_succ (h : IsFinContBDRates N B D) {x : ℕ} (hx : x < N) :
    √(D (x + 1)) * finPhi0 B D (x + 1) = √(B x) * finPhi0 B D x := by
  rw [h.finPhi0_succ hx]; field_simp [(Real.sqrt_pos.mpr (h.D_pos (Nat.succ_pos x) hx)).ne']
lemma finPhi0_mul_left {t_S : ℝ} (ht : t_S ≠ 0) (B D : ℕ → ℝ) (x : ℕ) :
    finPhi0 (fun y ↦ t_S * B y) (fun y ↦ t_S * D y) x = finPhi0 B D x := by
  simp only [finPhi0_apply, mul_div_mul_left _ _ ht]
/-- Diagonal ground-state matrix `\Phi = \mathrm{diag}(\phi_0(0), \dots, \phi_0(N))`. -/
noncomputable def finPhiDiag (N : ℕ) (B D : ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun x : Fin (N + 1) ↦ finPhi0 B D x
/-- Inverse diagonal ground-state matrix `\Phi^{-1} = \mathrm{diag}(\phi_0(0)^{-1}, \dots)`. -/
noncomputable def finPhiInvDiag (N : ℕ) (B D : ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun x : Fin (N + 1) ↦ (finPhi0 B D x)⁻¹
lemma finPhiDiag_def (N : ℕ) (B D : ℕ → ℝ) :
    finPhiDiag N B D = Matrix.diagonal fun x : Fin (N + 1) ↦ finPhi0 B D x := by rfl
lemma finPhiInvDiag_def (N : ℕ) (B D : ℕ → ℝ) :
    finPhiInvDiag N B D = Matrix.diagonal fun x : Fin (N + 1) ↦ (finPhi0 B D x)⁻¹ := by rfl
@[simp, grind =] lemma finPhiDiag_apply_same (N : ℕ) (B D : ℕ → ℝ) (x : Fin (N + 1)) :
    finPhiDiag N B D x x = finPhi0 B D x := by simp [finPhiDiag_def]
@[simp, grind =] lemma finPhiInvDiag_apply_same (N : ℕ) (B D : ℕ → ℝ) (x : Fin (N + 1)) :
    finPhiInvDiag N B D x x = (finPhi0 B D x)⁻¹ := by simp [finPhiInvDiag_def]
lemma IsFinContBDRates.finPhiDiag_mul_finPhiInvDiag (h : IsFinContBDRates N B D) :
    finPhiDiag N B D * finPhiInvDiag N B D = 1 := by
  rw [finPhiDiag_def, finPhiInvDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x; exact mul_inv_cancel₀ (h.finPhi0_ne_zero (by omega))
lemma IsFinContBDRates.finPhiInvDiag_mul_finPhiDiag (h : IsFinContBDRates N B D) :
    finPhiInvDiag N B D * finPhiDiag N B D = 1 := by
  rw [finPhiDiag_def, finPhiInvDiag_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x; exact inv_mul_cancel₀ (h.finPhi0_ne_zero (by omega))
/-- Real symmetric tri-diagonal Jacobi Hamiltonian `\mathcal H` on `Fin (N + 1)`. -/
noncomputable def finSymHamiltonian (N : ℕ) (B D : ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦ if (x : ℕ) = (y : ℕ) then B x + D x
    else if (x : ℕ) + 1 = (y : ℕ) then -√(B x * D y)
    else if (x : ℕ) = (y : ℕ) + 1 then -√(B y * D x) else 0
lemma finSymHamiltonian_def (N : ℕ) (B D : ℕ → ℝ) : finSymHamiltonian N B D =
    Matrix.of fun (x y : Fin (N + 1)) ↦ if (x : ℕ) = (y : ℕ) then B x + D x
      else if (x : ℕ) + 1 = (y : ℕ) then -√(B x * D y)
      else if (x : ℕ) = (y : ℕ) + 1 then -√(B y * D x) else 0 := by rfl
lemma finSymHamiltonian_apply (N : ℕ) (B D : ℕ → ℝ) (x y : Fin (N + 1)) :
    finSymHamiltonian N B D x y = if (x : ℕ) = (y : ℕ) then B x + D x
      else if (x : ℕ) + 1 = (y : ℕ) then -√(B x * D y)
      else if (x : ℕ) = (y : ℕ) + 1 then -√(B y * D x) else 0 := by rfl
@[simp, grind =] lemma finSymHamiltonian_diag (N : ℕ) (B D : ℕ → ℝ) (x : Fin (N + 1)) :
    finSymHamiltonian N B D x x = B x + D x := by simp [finSymHamiltonian_apply]
/-- Symmetry `(finSymHamiltonian N B D).IsSymm` of the Jacobi Hamiltonian. -/
theorem finSymHamiltonian_isSymm (N : ℕ) (B D : ℕ → ℝ) : (finSymHamiltonian N B D).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, finSymHamiltonian_apply]
  rcases eq_or_ne (x : ℕ) (y : ℕ) with h₀ | h₀
  · simp [h₀]
  · simp only [h₀, h₀.symm, ↓reduceIte]; split_ifs <;> first | omega | rfl
/-- Similarity identity `\Phi \widetilde{\mathcal H} \Phi^{-1} = \mathcal H`. -/
theorem IsFinContBDRates.finPhiDiag_mul_finDiffMatrix_mul_finPhiInvDiag
    (h : IsFinContBDRates N B D) :
    finPhiDiag N B D * finDiffMatrix N B D * finPhiInvDiag N B D = finSymHamiltonian N B D := by
  ext x y; rw [finPhiDiag_def, finPhiInvDiag_def, diagonal_conj_apply, finDiffMatrix_apply,
    finSymHamiltonian_apply]
  rcases eq_or_ne (x : ℕ) (y : ℕ) with heq | hne
  · obtain rfl := Fin.ext heq; simp only [↓reduceIte]
    field_simp [h.finPhi0_ne_zero (Nat.le_of_lt_succ x.isLt)]
  · simp only [hne, ↓reduceIte]; split_ifs with h₁ h₂
    · have hx_lt : (x : ℕ) < N := by have hy := y.isLt; omega
      rw [← h₁, Real.sqrt_mul (h.B_pos hx_lt).le, show finPhi0 B D x * -B x =
        -√(B x) * (√(B x) * finPhi0 B D x) by
          nth_rw 1 [← Real.mul_self_sqrt (h.B_pos hx_lt).le]; ring,
        ← h.sqrt_D_mul_finPhi0_succ hx_lt]
      field_simp [h.finPhi0_ne_zero (by omega : (x : ℕ) + 1 ≤ N)]
    · have hy_lt : (y : ℕ) < N := by have hx := x.isLt; omega
      rw [h₂, Real.sqrt_mul (h.B_pos hy_lt).le, show finPhi0 B D ((y : ℕ) + 1) * -D ((y : ℕ) + 1) =
        -√(D ((y : ℕ) + 1)) * (√(D ((y : ℕ) + 1)) * finPhi0 B D ((y : ℕ) + 1)) by
          nth_rw 1 [← Real.mul_self_sqrt
            (h.D_pos (by omega : 1 ≤ (y : ℕ) + 1) (by omega)).le]; ring,
        h.sqrt_D_mul_finPhi0_succ hy_lt]; field_simp [h.finPhi0_ne_zero hy_lt.le]
    · simp
/-- Inverse similarity identity `\widetilde{\mathcal H} = \Phi^{-1} \mathcal H \Phi`. -/
theorem IsFinContBDRates.finDiffMatrix_eq_similarity (h : IsFinContBDRates N B D) :
    finDiffMatrix N B D = finPhiInvDiag N B D * finSymHamiltonian N B D * finPhiDiag N B D := by
  rw [← h.finPhiDiag_mul_finDiffMatrix_mul_finPhiInvDiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    h.finPhiInvDiag_mul_finPhiDiag, Matrix.one_mul, Matrix.mul_assoc,
    h.finPhiInvDiag_mul_finPhiDiag, Matrix.mul_one]
/-- Generator similarity identity `L_{BD} = -\Phi \mathcal H \Phi^{-1}`. -/
theorem IsFinContBDRates.finContBDMatrix_eq_neg_similarity (h : IsFinContBDRates N B D) :
    finContBDMatrix N B D =
      -(finPhiDiag N B D * finSymHamiltonian N B D * finPhiInvDiag N B D) := by
  rw [show finContBDMatrix N B D = -(finDiffMatrix N B D)ᵀ by
      rw [finDiffMatrix_eq_neg_transpose]; simp,
    h.finDiffMatrix_eq_similarity, Matrix.transpose_mul, Matrix.transpose_mul,
    (finSymHamiltonian_isSymm N B D).eq, finPhiDiag_def, finPhiInvDiag_def,
    Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
/-- Eigenvector transport between `finDiffMatrix` and `finSymHamiltonian`. -/
theorem IsFinContBDRates.finSymHamiltonian_eigenvector_iff (h : IsFinContBDRates N B D)
    (v : Fin (N + 1) → ℝ) (E : ℝ) :
    (finSymHamiltonian N B D).mulVec (fun x : Fin (N + 1) ↦ finPhi0 B D x * v x) =
      E • (fun x : Fin (N + 1) ↦ finPhi0 B D x * v x) ↔
      (finDiffMatrix N B D).mulVec v = E • v := by
  have hinv : ∀ w, (finPhiInvDiag N B D).mulVec ((finPhiDiag N B D).mulVec w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, h.finPhiInvDiag_mul_finPhiDiag, Matrix.one_mulVec]
  rw [show (fun x : Fin (N + 1) ↦ finPhi0 B D x * v x) = (finPhiDiag N B D).mulVec v from
      funext fun x ↦ by simp [finPhiDiag_def, Matrix.mulVec_diagonal],
    ← h.finPhiDiag_mul_finDiffMatrix_mul_finPhiInvDiag, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv]
  refine ⟨fun heig ↦ ?_, fun heig ↦ by rw [heig, Matrix.mulVec_smul]⟩
  have hm := congrArg (finPhiInvDiag N B D).mulVec heig; rwa [hinv, Matrix.mulVec_smul, hinv] at hm
/-- Eigenvector transport from `finSymHamiltonian` to `finContBDMatrix`. -/
theorem IsFinContBDRates.finContBDMatrix_mulVec_finPhi0_mul (h : IsFinContBDRates N B D)
    {φ : Fin (N + 1) → ℝ} {E : ℝ} (heig : (finSymHamiltonian N B D).mulVec φ = E • φ) :
    (finContBDMatrix N B D).mulVec (fun x : Fin (N + 1) ↦ finPhi0 B D x * φ x) =
      (-E) • (fun x : Fin (N + 1) ↦ finPhi0 B D x * φ x) := by
  rw [show (fun x : Fin (N + 1) ↦ finPhi0 B D x * φ x) = (finPhiDiag N B D).mulVec φ from
      funext fun x ↦ by simp [finPhiDiag_def, Matrix.mulVec_diagonal],
    h.finContBDMatrix_eq_neg_similarity, Matrix.neg_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    show (finPhiInvDiag N B D).mulVec ((finPhiDiag N B D).mulVec φ) = φ by
      rw [Matrix.mulVec_mulVec, h.finPhiInvDiag_mul_finPhiDiag, Matrix.one_mulVec],
    heig, Matrix.mulVec_smul, neg_smul]
/-- Upper bidiagonal factorization matrix `\mathcal A` on `Fin (N + 1)`. -/
noncomputable def finUpperAMatrix (N : ℕ) (B D : ℕ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun x y ↦ if (x : ℕ) = (y : ℕ) then √(B x)
    else if (x : ℕ) + 1 = (y : ℕ) then -√(D y) else 0
lemma finUpperAMatrix_def (N : ℕ) (B D : ℕ → ℝ) : finUpperAMatrix N B D =
    Matrix.of fun (x y : Fin (N + 1)) ↦ if (x : ℕ) = (y : ℕ) then √(B x)
      else if (x : ℕ) + 1 = (y : ℕ) then -√(D y) else 0 := by rfl
lemma finUpperAMatrix_apply (N : ℕ) (B D : ℕ → ℝ) (x y : Fin (N + 1)) :
    finUpperAMatrix N B D x y = if (x : ℕ) = (y : ℕ) then √(B x)
      else if (x : ℕ) + 1 = (y : ℕ) then -√(D y) else 0 := by rfl
@[simp, grind =] lemma finUpperAMatrix_diag (N : ℕ) (B D : ℕ → ℝ) (x : Fin (N + 1)) :
    finUpperAMatrix N B D x x = √(B x) := by simp [finUpperAMatrix_apply]
private lemma finUpperAMatrix_eq_add_two (N : ℕ) (B D : ℕ → ℝ) (z w : Fin (N + 1)) :
    finUpperAMatrix N B D z w =
      (if z = w then √(B z) else 0) + (if (z : ℕ) + 1 = (w : ℕ) then -√(D w) else 0) := by
  rw [finUpperAMatrix_apply, if_congr Fin.ext_iff.symm rfl rfl]
  split_ifs with h₀ <;> first | (subst h₀; omega) | ring
private lemma transpose_finUpperAMatrix_mul_self_of_le (h : IsFinContBDRates N B D)
    {x y : Fin (N + 1)} (hle : (x : ℕ) ≤ (y : ℕ)) :
    ((finUpperAMatrix N B D)ᵀ * finUpperAMatrix N B D) x y = finSymHamiltonian N B D x y := by
  rw [Matrix.mul_apply, finSymHamiltonian_apply]; have hx_le : (x : ℕ) ≤ N := by omega
  rcases eq_or_lt_of_le hle with heq | hlt
  · obtain rfl := Fin.ext heq; simp only [↓reduceIte, Matrix.transpose_apply]
    rw [sum_congr rfl fun z _ ↦ show finUpperAMatrix N B D z x * finUpperAMatrix N B D z x =
        (if z = x then B x else 0) + (if (z : ℕ) + 1 = (x : ℕ) then D x else 0) by
      rw [finUpperAMatrix_eq_add_two]; rcases eq_or_ne z x with rfl | hzx
      · simp [Real.mul_self_sqrt (h.B_nonneg hx_le)]
      · by_cases h₂ : (z : ℕ) + 1 = (x : ℕ) <;>
          simp [hzx, h₂, Real.mul_self_sqrt (h.D_nonneg hx_le)]]
    rw [sum_add_distrib, sum_ite_eq']; simp only [mem_univ, ↓reduceIte]
    exact (eq_or_ne (x : ℕ) 0).elim (fun hx0 ↦ by simp [hx0, h.D_zero]) fun _ ↦ by
      rw [sum_fin_ite_val _ ⟨(x : ℕ) - 1, by omega⟩ fun z ↦ by rw [Fin.ext_iff]; dsimp; omega]
  · have hne : (x : ℕ) ≠ (y : ℕ) := hlt.ne; have hnot₂ : (x : ℕ) ≠ (y : ℕ) + 1 := by omega
    simp only [hne, hnot₂, ↓reduceIte, Matrix.transpose_apply]; split_ifs with h₁
    · simp_rw [fun z : Fin (N + 1) ↦ show finUpperAMatrix N B D z x * finUpperAMatrix N B D z y =
          if z = x then -√(B x * D y) else 0 by
        rcases eq_or_ne z x with rfl | hzx
        · simp [finUpperAMatrix_apply, hne, h₁, Real.sqrt_mul (h.B_nonneg hx_le)]
        · have : (z : ℕ) ≠ (x : ℕ) := Fin.val_ne_iff.mpr hzx
          rw [finUpperAMatrix_apply, finUpperAMatrix_apply]; split_ifs <;> first | omega | ring]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    · exact sum_eq_zero fun z _ ↦ by
        rw [finUpperAMatrix_apply, finUpperAMatrix_apply]; split_ifs <;> first | omega | ring
/-- Exact positive-semidefinite factorization `{}^t\mathcal A \mathcal A = \mathcal H`. -/
theorem IsFinContBDRates.transpose_finUpperAMatrix_mul_self (h : IsFinContBDRates N B D) :
    (finUpperAMatrix N B D)ᵀ * finUpperAMatrix N B D = finSymHamiltonian N B D := by
  ext x y; rcases le_total (x : ℕ) (y : ℕ) with hle | hle
  · exact transpose_finUpperAMatrix_mul_self_of_le h hle
  · rw [show ((finUpperAMatrix N B D)ᵀ * finUpperAMatrix N B D) x y =
        ((finUpperAMatrix N B D)ᵀ * finUpperAMatrix N B D) y x by
        simp [Matrix.mul_apply, mul_comm], transpose_finUpperAMatrix_mul_self_of_le h hle,
      ← Matrix.transpose_apply (finSymHamiltonian N B D), (finSymHamiltonian_isSymm N B D).eq]
lemma finUpperAMatrix_mulVec_apply (N : ℕ) (B D : ℕ → ℝ) (v : Fin (N + 1) → ℝ)
    (x : Fin (N + 1)) : (finUpperAMatrix N B D).mulVec v x =
      if hx : (x : ℕ) < N then √(B x) * v x - √(D ((x : ℕ) + 1)) * v ⟨(x : ℕ) + 1, by omega⟩
      else √(B N) * v x := by
  simp only [Matrix.mulVec, dotProduct, finUpperAMatrix_eq_add_two, right_distrib,
    sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  split_ifs with hx
  · rw [sum_fin_ite_val (fun y ↦ -√(D y) * v y) ⟨(x : ℕ) + 1, by omega⟩
      fun y ↦ by rw [Fin.ext_iff]; dsimp; omega]; ring
  · rw [sum_eq_zero fun y _ ↦ by have hy := y.isLt; split_ifs <;> first | omega | rfl,
      show (x : ℕ) = N by omega, add_zero]
/-- Ground-state annihilation `\mathcal A \phi_0 = 0`. -/
theorem IsFinContBDRates.finUpperAMatrix_mulVec_finPhi0 (h : IsFinContBDRates N B D) :
    (finUpperAMatrix N B D).mulVec (fun x : Fin (N + 1) ↦ finPhi0 B D x) = 0 := by
  ext x; rw [finUpperAMatrix_mulVec_apply]
  split_ifs with hx <;> simp [h.sqrt_D_mul_finPhi0_succ, h.B_last, *]
/-- Ground-state zero-mode equation `\mathcal H \phi_0 = 0`. -/
theorem IsFinContBDRates.finSymHamiltonian_mulVec_finPhi0 (h : IsFinContBDRates N B D) :
    (finSymHamiltonian N B D).mulVec (fun x : Fin (N + 1) ↦ finPhi0 B D x) = 0 := by
  rw [← h.transpose_finUpperAMatrix_mul_self, ← Matrix.mulVec_mulVec,
    h.finUpperAMatrix_mulVec_finPhi0, Matrix.mulVec_zero]
/-- Quadratic form identity `\langle v, \mathcal H v \rangle = \sum_x (\mathcal A v)(x)^2`. -/
theorem IsFinContBDRates.dotProduct_finSymHamiltonian_mulVec (h : IsFinContBDRates N B D)
    (v : Fin (N + 1) → ℝ) : dotProduct v ((finSymHamiltonian N B D).mulVec v) =
      ∑ x : Fin (N + 1), ((finUpperAMatrix N B D).mulVec v x) ^ 2 := by
  rw [← h.transpose_finUpperAMatrix_mul_self, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]; simp [dotProduct, sq]
/-- Kernel characterization: `\mathcal A \varphi = 0 ↔ ∀ x, \varphi x = \varphi 0 * \phi_0 x`. -/
theorem IsFinContBDRates.finUpperAMatrix_mulVec_eq_zero_iff (h : IsFinContBDRates N B D)
    (φ : Fin (N + 1) → ℝ) :
    (finUpperAMatrix N B D).mulVec φ = 0 ↔ ∀ x : Fin (N + 1), φ x = φ 0 * finPhi0 B D x := by
  refine ⟨fun hA ⟨k, hk⟩ ↦ ?_, fun hφ ↦ ?_⟩
  · have hrec : ∀ m (hm : m < N + 1), φ ⟨m, hm⟩ = φ 0 * finPhi0 B D m := fun m ↦ by
      induction m with
      | zero => intro _; change φ 0 = _; simp
      | succ j ih =>
        intro hj1; have hj : j < N := Nat.lt_of_succ_lt_succ hj1
        have hEq := congr_fun hA ⟨j, by omega⟩
        rw [finUpperAMatrix_mulVec_apply] at hEq; simp only [hj, ↓reduceDIte, Pi.zero_apply] at hEq
        refine mul_left_cancel₀ (Real.sqrt_pos.mpr (h.D_pos (Nat.succ_pos j) hj)).ne' ?_
        have hstep : √(D (j + 1)) * φ ⟨j + 1, hj1⟩ = √(B j) * (φ 0 * finPhi0 B D j) := by
          rw [← ih (by omega)]; linarith
        rw [hstep, show √(B j) * (φ 0 * finPhi0 B D j) = φ 0 * (√(B j) * finPhi0 B D j) by ring,
          ← h.sqrt_D_mul_finPhi0_succ hj]; ring
    exact hrec k hk
  · rw [show φ = φ 0 • (fun x : Fin (N + 1) ↦ finPhi0 B D x) from funext hφ,
      Matrix.mulVec_smul, h.finUpperAMatrix_mulVec_finPhi0, smul_zero]
private lemma quad_finSymHamiltonian_eig (h : IsFinContBDRates N B D)
    {φ : Fin (N + 1) → ℝ} {E : ℝ} (heig : (finSymHamiltonian N B D).mulVec φ = E • φ) :
    E * ∑ x : Fin (N + 1), (φ x) ^ 2 =
      ∑ x : Fin (N + 1), ((finUpperAMatrix N B D).mulVec φ x) ^ 2 := by
  have hquad := h.dotProduct_finSymHamiltonian_mulVec φ
  rw [heig, dotProduct_smul, smul_eq_mul] at hquad; simpa [dotProduct, sq] using hquad
lemma IsFinContBDRates.eigenvalue_nonneg_of_finSymHamiltonian (h : IsFinContBDRates N B D)
    {φ : Fin (N + 1) → ℝ} {E : ℝ} (hφ : φ ≠ 0)
    (heig : (finSymHamiltonian N B D).mulVec φ = E • φ) : 0 ≤ E := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hφ
  exact nonneg_of_mul_nonneg_left
    (quad_finSymHamiltonian_eig h heig ▸ sum_nonneg fun x _ ↦ sq_nonneg _)
    (lt_of_lt_of_le (sq_pos_of_ne_zero hz) (single_le_sum (fun x _ ↦ sq_nonneg _) (mem_univ z)))
/-- Spectral interval bound `0 ≤ E ≤ 2 * M` for `finSymHamiltonian` when `B x + D x ≤ M`. -/
theorem IsFinContBDRates.eigenvalue_mem_Icc_of_finSymHamiltonian (h : IsFinContBDRates N B D)
    {φ : Fin (N + 1) → ℝ} {E M : ℝ} (hφ : φ ≠ 0)
    (heig : (finSymHamiltonian N B D).mulVec φ = E • φ) (hbdd : ∀ x ≤ N, B x + D x ≤ M) :
    0 ≤ E ∧ E ≤ 2 * M := by
  let v : Fin (N + 1) → ℝ := fun x ↦ (finPhi0 B D x)⁻¹ * φ x
  obtain ⟨x₀, hx₀⟩ := exists_abs_eigenvalue_le_two_mul_of_finDiffMatrix h
    (fun hv0 ↦ hφ (funext fun x ↦ (mul_eq_zero.mp (congr_fun hv0 x)).resolve_left
      (inv_ne_zero (h.finPhi0_ne_zero (by omega)))))
    ((h.finSymHamiltonian_eigenvector_iff v E).mp (by
      rwa [show (fun x : Fin (N + 1) ↦ finPhi0 B D x * v x) = φ from
        funext fun x ↦ mul_inv_cancel_left₀ (h.finPhi0_ne_zero (by omega)) (φ x)]))
  exact ⟨h.eigenvalue_nonneg_of_finSymHamiltonian hφ heig,
    by linarith [le_abs_self E, hbdd x₀ (Nat.le_of_lt_succ x₀.isLt)]⟩
lemma sum_finPhi0_sq_pos (N : ℕ) (B D : ℕ → ℝ) : 0 < ∑ y : Fin (N + 1), (finPhi0 B D y) ^ 2 :=
  lt_of_lt_of_le (by simp) (single_le_sum
    (f := fun y : Fin (N + 1) ↦ (finPhi0 B D y) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ 0))
/-- Any nonzero eigenvector of `finSymHamiltonian` orthogonal to `finPhi0 B D` has `0 < E`. -/
theorem IsFinContBDRates.eigenvalue_pos_of_dotProduct_finPhi0_eq_zero
    (h : IsFinContBDRates N B D) {φ : Fin (N + 1) → ℝ} {E : ℝ} (hφ : φ ≠ 0)
    (heig : (finSymHamiltonian N B D).mulVec φ = E • φ)
    (horth : dotProduct (fun x : Fin (N + 1) ↦ finPhi0 B D x) φ = 0) : 0 < E := by
  refine lt_of_le_of_ne (h.eigenvalue_nonneg_of_finSymHamiltonian hφ heig) fun hE0 ↦ ?_
  subst hE0; have hquad := quad_finSymHamiltonian_eig h heig; rw [zero_mul] at hquad
  have hφ_eq := (h.finUpperAMatrix_mulVec_eq_zero_iff φ).mp (funext fun x ↦ sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad.symm x (mem_univ x)))
  have hφ0 : φ 0 = 0 := (mul_eq_zero.mp (show φ 0 * ∑ x : Fin (N + 1), (finPhi0 B D x) ^ 2 = 0 by
    rw [mul_sum, ← horth]; exact sum_congr rfl fun x _ ↦ by rw [hφ_eq x]; ring)).resolve_right
      (sum_finPhi0_sq_pos N B D).ne'
  exact hφ (funext fun x ↦ by simp [hφ_eq x, hφ0])
/-- Eigenvectors of `finSymHamiltonian N B D` with distinct eigenvalues are orthogonal. -/
theorem dotProduct_eq_zero_of_finSymHamiltonian_mulVec_eq {φ₁ φ₂ : Fin (N + 1) → ℝ} {E₁ E₂ : ℝ}
    (heig₁ : (finSymHamiltonian N B D).mulVec φ₁ = E₁ • φ₁)
    (heig₂ : (finSymHamiltonian N B D).mulVec φ₂ = E₂ • φ₂) (hne : E₁ ≠ E₂) :
    dotProduct φ₁ φ₂ = 0 := by
  have hsym : dotProduct φ₁ ((finSymHamiltonian N B D).mulVec φ₂) =
      dotProduct ((finSymHamiltonian N B D).mulVec φ₁) φ₂ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (finSymHamiltonian_isSymm N B D).eq]
  rw [heig₁, heig₂, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsym
  exact (mul_eq_zero.mp (show (E₁ - E₂) * dotProduct φ₁ φ₂ = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)
/-- Stationary probability distribution `\pi(x) = \phi_0(x)^2 / \sum_y \phi_0(y)^2`. -/
noncomputable def finStationaryDist (N : ℕ) (B D : ℕ → ℝ) (x : Fin (N + 1)) : ℝ :=
  (finPhi0 B D x) ^ 2 / ∑ y : Fin (N + 1), (finPhi0 B D y) ^ 2
lemma finStationaryDist_def (N : ℕ) (B D : ℕ → ℝ) : finStationaryDist N B D =
    fun x : Fin (N + 1) ↦ (finPhi0 B D x) ^ 2 / ∑ y : Fin (N + 1), (finPhi0 B D y) ^ 2 := by rfl
lemma finStationaryDist_apply (N : ℕ) (B D : ℕ → ℝ) (x : Fin (N + 1)) : finStationaryDist N B D x =
    (finPhi0 B D x) ^ 2 / ∑ y : Fin (N + 1), (finPhi0 B D y) ^ 2 := by rfl
lemma IsFinContBDRates.finStationaryDist_pos (h : IsFinContBDRates N B D) (x : Fin (N + 1)) :
    0 < finStationaryDist N B D x :=
  div_pos (sq_pos_of_pos (h.finPhi0_pos (Nat.le_of_lt_succ x.isLt))) (sum_finPhi0_sq_pos N B D)
/-- `finStationaryDist N B D` is a valid probability distribution on `Fin (N + 1)`. -/
theorem IsFinContBDRates.isFinProbDist_finStationaryDist (h : IsFinContBDRates N B D) :
    IsFinProbDist (finStationaryDist N B D) :=
  isFinProbDist_iff.mpr ⟨fun x ↦ (h.finStationaryDist_pos x).le, by
    simp only [finStationaryDist_apply, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (sum_finPhi0_sq_pos N B D).ne'⟩
/-- `finStationaryDist N B D` is stationary for `finContBDMatrix N B D`. -/
theorem IsFinContBDRates.finContBDMatrix_mulVec_finStationaryDist (h : IsFinContBDRates N B D) :
    (finContBDMatrix N B D).mulVec (finStationaryDist N B D) = 0 := by
  have hcont := h.finContBDMatrix_mulVec_finPhi0_mul
    (h.finSymHamiltonian_mulVec_finPhi0.trans (zero_smul _ _).symm)
  rw [show finStationaryDist N B D = (∑ y : Fin (N + 1), (finPhi0 B D y) ^ 2)⁻¹ •
      (fun x : Fin (N + 1) ↦ finPhi0 B D x * finPhi0 B D x) by
      ext x; simp [finStationaryDist_apply, div_eq_inv_mul, sq],
    Matrix.mulVec_smul, hcont, neg_zero, zero_smul, smul_zero]
/-- `finStationaryDist N B D` is stationary for `finDiscreteBDMatrix N (t_S * B) (t_S * D)`. -/
theorem IsFinContBDRates.finDiscreteBDMatrix_mul_mulVec_finStationaryDist
    (h : IsFinContBDRates N B D) (t_S : ℝ) :
    (finDiscreteBDMatrix N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x)).mulVec
      (finStationaryDist N B D) = finStationaryDist N B D := by
  rw [finDiscreteBDMatrix_mul_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    h.finContBDMatrix_mulVec_finStationaryDist, smul_zero, add_zero]
lemma finStationaryDist_mul_left {t_S : ℝ} (ht : t_S ≠ 0) (N : ℕ) (B D : ℕ → ℝ) :
    finStationaryDist N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x) = finStationaryDist N B D := by
  ext x; simp [finStationaryDist_apply, finPhi0_mul_left ht]
end DifferenceAndJacobiMatrices

/-! ### 4. Complete eigensystems, initial value problems, spectral representations, and duality -/
section SpectralSolutionsAndDuality
variable {N : ℕ} {B D : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {E d : ℕ → ℝ}

/-- Orthonormalized Jacobi eigenfunctions `\hat{\phi}_n(x) = d_n \phi_0(x) \check{P}_n(x)`. -/
noncomputable def finPhiHat (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (n x : ℕ) : ℝ :=
  d n * finPhi0 B D x * P n x
lemma finPhiHat_def (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (d : ℕ → ℝ) :
    finPhiHat B D P d = fun n x ↦ d n * finPhi0 B D x * P n x := by rfl
@[simp, grind =] lemma finPhiHat_apply (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (n x : ℕ) :
    finPhiHat B D P d n x = d n * finPhi0 B D x * P n x := by rfl
/-- Spectral expansion coefficients `c_n = \sum_y \hat{\phi}_n(y) \hat{\phi}_0(y)^{-1} p_0(y)`. -/
noncomputable def finExpansionCoeff (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (p₀ : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : ℝ :=
  ∑ y : Fin (N + 1), finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ * p₀ y
lemma finExpansionCoeff_def (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (d : ℕ → ℝ) :
    finExpansionCoeff N B D P d = fun (p₀ : Fin (N + 1) → ℝ) (n : Fin (N + 1)) ↦
      ∑ y : Fin (N + 1), finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ * p₀ y := by rfl
@[simp, grind =] lemma finExpansionCoeff_apply (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (p₀ : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : finExpansionCoeff N B D P d p₀ n =
      ∑ y : Fin (N + 1), finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ * p₀ y := by rfl
private lemma finExpansionCoeff_single_one (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (y n : Fin (N + 1)) : finExpansionCoeff N B D P d (Pi.single y 1) n =
      finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ := by
  simp [finExpansionCoeff_apply, Pi.single_apply]
/-- Continuous-time birth-and-death initial-value solution `\mathcal P(x; t)`. -/
noncomputable def finContBDSol (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (E d : ℕ → ℝ)
    (p₀ : Fin (N + 1) → ℝ) (t : ℝ) (x : Fin (N + 1)) : ℝ :=
  finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
    finExpansionCoeff N B D P d p₀ n * Real.exp (-E n * t) * finPhiHat B D P d n x
lemma finContBDSol_def (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (E d : ℕ → ℝ) :
    finContBDSol N B D P E d = fun (p₀ : Fin (N + 1) → ℝ) (t : ℝ) (x : Fin (N + 1)) ↦
      finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d p₀ n * Real.exp (-E n * t) * finPhiHat B D P d n x := by rfl
@[simp, grind =] lemma finContBDSol_apply (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (E d : ℕ → ℝ)
    (p₀ : Fin (N + 1) → ℝ) (t : ℝ) (x : Fin (N + 1)) :
    finContBDSol N B D P E d p₀ t x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      finExpansionCoeff N B D P d p₀ n * Real.exp (-E n * t) * finPhiHat B D P d n x := by rfl
/-- Continuous-time transition probability kernel `\mathcal P(x, y; t)` from `y` to `x`. -/
noncomputable def finContBDTransition (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (E d : ℕ → ℝ)
    (t : ℝ) (x y : Fin (N + 1)) : ℝ := finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ *
    ∑ n : Fin (N + 1), Real.exp (-E n * t) * finPhiHat B D P d n x * finPhiHat B D P d n y
lemma finContBDTransition_def (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (E d : ℕ → ℝ) :
    finContBDTransition N B D P E d = fun (t : ℝ) (x y : Fin (N + 1)) ↦
      finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ * ∑ n : Fin (N + 1),
        Real.exp (-E n * t) * finPhiHat B D P d n x * finPhiHat B D P d n y := by rfl
@[simp, grind =] lemma finContBDTransition_apply (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (E d : ℕ → ℝ) (t : ℝ) (x y : Fin (N + 1)) : finContBDTransition N B D P E d t x y =
      finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ * ∑ n : Fin (N + 1),
        Real.exp (-E n * t) * finPhiHat B D P d n x * finPhiHat B D P d n y := by rfl
private lemma diffMatrix_mulVec_of_diff_eq (hBD : IsFinContBDRates N B D) {u : ℕ → ℝ} {μ : ℝ}
    (hu : ∀ x ≤ N, B x * (u x - u (x + 1)) + D x * (u x - u (x - 1)) = μ * u x) :
    (finDiffMatrix N B D).mulVec (fun x : Fin (N + 1) ↦ u x) = μ • (fun x : Fin (N + 1) ↦ u x) :=
  funext fun x ↦ by rw [finDiffMatrix_mulVec_comp_val hBD.D_zero hBD.B_last u x,
    hu x (Nat.le_of_lt_succ x.isLt), Pi.smul_apply, smul_eq_mul]
/-- Normalized complete eigenfamily `(P, E, d)` for a finite BD process on `{0, ..., N}`. -/
def IsFinBDEigensystem (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (E d : ℕ → ℝ) : Prop :=
  IsFinContBDRates N B D ∧ (∀ n ≤ N, P n 0 = 1) ∧
    (∀ n ≤ N, ∀ x ≤ N, B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x) ∧
    E 0 = 0 ∧ Set.InjOn E (Set.Iic N) ∧ (∀ n ≤ N, 0 < d n) ∧
    ∀ n ≤ N, (d n) ^ 2 * (∑ x : Fin (N + 1), (finPhi0 B D x * P n x) ^ 2) = 1
lemma isFinBDEigensystem_def (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (E d : ℕ → ℝ) :
    IsFinBDEigensystem N B D P E d = (IsFinContBDRates N B D ∧ (∀ n ≤ N, P n 0 = 1) ∧
      (∀ n ≤ N, ∀ x ≤ N,
        B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x) ∧
      E 0 = 0 ∧ Set.InjOn E (Set.Iic N) ∧ (∀ n ≤ N, 0 < d n) ∧
      ∀ n ≤ N, (d n) ^ 2 * (∑ x : Fin (N + 1), (finPhi0 B D x * P n x) ^ 2) = 1) := by rfl
@[grind =] lemma isFinBDEigensystem_iff : IsFinBDEigensystem N B D P E d ↔
    IsFinContBDRates N B D ∧ (∀ n ≤ N, P n 0 = 1) ∧
      (∀ n ≤ N, ∀ x ≤ N,
        B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x) ∧
      E 0 = 0 ∧ Set.InjOn E (Set.Iic N) ∧ (∀ n ≤ N, 0 < d n) ∧
      ∀ n ≤ N, (d n) ^ 2 * (∑ x : Fin (N + 1), (finPhi0 B D x * P n x) ^ 2) = 1 := by rfl
lemma IsFinBDEigensystem.bd (h : IsFinBDEigensystem N B D P E d) : IsFinContBDRates N B D := h.1
lemma IsFinBDEigensystem.P_at_zero (h : IsFinBDEigensystem N B D P E d) {n : ℕ} (hn : n ≤ N) :
    P n 0 = 1 := h.2.1 n hn
lemma IsFinBDEigensystem.diff_eq (h : IsFinBDEigensystem N B D P E d) {n x : ℕ} (hn : n ≤ N)
    (hx : x ≤ N) : B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x :=
  h.2.2.1 n hn x hx
lemma IsFinBDEigensystem.E_zero (h : IsFinBDEigensystem N B D P E d) : E 0 = 0 := h.2.2.2.1
lemma IsFinBDEigensystem.E_injOn (h : IsFinBDEigensystem N B D P E d) : Set.InjOn E (Set.Iic N) :=
  h.2.2.2.2.1
lemma IsFinBDEigensystem.d_pos (h : IsFinBDEigensystem N B D P E d) {n : ℕ} (hn : n ≤ N) :
    0 < d n := h.2.2.2.2.2.1 n hn
lemma IsFinBDEigensystem.norm_eq (h : IsFinBDEigensystem N B D P E d) {n : ℕ} (hn : n ≤ N) :
    (d n) ^ 2 * (∑ x : Fin (N + 1), (finPhi0 B D x * P n x) ^ 2) = 1 := h.2.2.2.2.2.2 n hn
lemma IsFinBDEigensystem.finDiffMatrix_mulVec (h : IsFinBDEigensystem N B D P E d)
    (n : Fin (N + 1)) : (finDiffMatrix N B D).mulVec (fun x : Fin (N + 1) ↦ P n x) =
      E n • (fun x : Fin (N + 1) ↦ P n x) :=
  diffMatrix_mulVec_of_diff_eq h.bd fun _ hx ↦ h.diff_eq (Nat.le_of_lt_succ n.isLt) hx
/-- The zero-mode polynomial `P 0` is identically `1` on `{0, ..., N}`. -/
lemma IsFinBDEigensystem.P_zero (h : IsFinBDEigensystem N B D P E d) {x : ℕ} (hx : x ≤ N) :
    P 0 x = 1 :=
  congr_fun (eq_of_finDiffMatrix_mulVec_eq h.bd
    (by simpa only [Fin.val_zero, h.E_zero] using h.finDiffMatrix_mulVec 0)
    (by rw [finDiffMatrix_mulVec_ones h.bd.D_zero h.bd.B_last, zero_smul])
    (h.P_at_zero (Nat.zero_le N))) ⟨x, by omega⟩
lemma IsFinBDEigensystem.finSymHamiltonian_mulVec_finPhiHat (h : IsFinBDEigensystem N B D P E d)
    (n : Fin (N + 1)) :
    (finSymHamiltonian N B D).mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d n x) =
      E n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d n x) := by
  rw [show (fun x : Fin (N + 1) ↦ finPhiHat B D P d n x) =
      d n • (fun x : Fin (N + 1) ↦ finPhi0 B D x * P n x) from
      funext fun x ↦ by simp [finPhiHat_apply, mul_assoc],
    Matrix.mulVec_smul, (h.bd.finSymHamiltonian_eigenvector_iff _ _).mpr
      (h.finDiffMatrix_mulVec n), smul_comm]
lemma IsFinBDEigensystem.finPhiHat_zero_eq (h : IsFinBDEigensystem N B D P E d)
    (x : Fin (N + 1)) : finPhiHat B D P d 0 x = d 0 * finPhi0 B D x := by
  simp [finPhiHat_apply, h.P_zero (Nat.le_of_lt_succ x.isLt)]
lemma IsFinBDEigensystem.finPhiHat_zero_pos (h : IsFinBDEigensystem N B D P E d)
    (x : Fin (N + 1)) : 0 < finPhiHat B D P d 0 x :=
  (h.finPhiHat_zero_eq x).symm ▸
    mul_pos (h.d_pos (Nat.zero_le N)) (h.bd.finPhi0_pos (Nat.le_of_lt_succ x.isLt))
lemma IsFinBDEigensystem.finPhiHat_at_zero (h : IsFinBDEigensystem N B D P E d) {n : ℕ}
    (hn : n ≤ N) : finPhiHat B D P d n 0 = d n := by simp [finPhiHat_apply, h.P_at_zero hn]
lemma IsFinBDEigensystem.finContBDMatrix_mulVec_finPhiHat_mul
    (h : IsFinBDEigensystem N B D P E d) (n : Fin (N + 1)) :
    (finContBDMatrix N B D).mulVec
      (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
      (-E n) • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) := by
  rw [show (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
      d 0 • (fun x : Fin (N + 1) ↦ finPhi0 B D x * finPhiHat B D P d n x) from
      funext fun x ↦ by rw [h.finPhiHat_zero_eq x]; simp [mul_assoc],
    Matrix.mulVec_smul, h.bd.finContBDMatrix_mulVec_finPhi0_mul
      (h.finSymHamiltonian_mulVec_finPhiHat n), smul_comm]
/-- Primal orthonormality `\sum_x \hat{\phi}_n(x) \hat{\phi}_m(x) = \delta_{n, m}`. -/
theorem IsFinBDEigensystem.primal_orthonormal (h : IsFinBDEigensystem N B D P E d)
    (n m : Fin (N + 1)) :
    ∑ x : Fin (N + 1), finPhiHat B D P d n x * finPhiHat B D P d m x =
      if n = m then 1 else 0 := by
  rcases eq_or_ne n m with rfl | hne
  · simp only [↓reduceIte]
    exact (show _ = (d n) ^ 2 * ∑ x : Fin (N + 1), (finPhi0 B D x * P n x) ^ 2 by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by simp [finPhiHat_apply]; ring).trans
      (h.norm_eq (Nat.le_of_lt_succ n.isLt))
  · simp only [hne, ↓reduceIte]
    exact dotProduct_eq_zero_of_finSymHamiltonian_mulVec_eq
      (h.finSymHamiltonian_mulVec_finPhiHat n) (h.finSymHamiltonian_mulVec_finPhiHat m)
      fun hEq ↦ hne (Fin.ext
        (h.E_injOn (Nat.le_of_lt_succ n.isLt) (Nat.le_of_lt_succ m.isLt) hEq))
/-- Strict positivity `0 < E n` of all excited eigenvalues `1 ≤ n ≤ N`. -/
theorem IsFinBDEigensystem.E_pos (h : IsFinBDEigensystem N B D P E d) {n : ℕ}
    (hn₁ : 1 ≤ n) (hn₂ : n ≤ N) : 0 < E n := by
  let n' : Fin (N + 1) := ⟨n, by omega⟩
  have hn_ne : n' ≠ 0 := fun h0 ↦ by have hv := congrArg Fin.val h0; dsimp [n'] at hv; omega
  have horth := h.primal_orthonormal 0 n'; simp only [hn_ne.symm, ↓reduceIte] at horth
  exact h.bd.eigenvalue_pos_of_dotProduct_finPhi0_eq_zero
    (fun h0 ↦ (h.d_pos hn₂).ne' (by
      have h00 := congr_fun h0 0; rwa [Fin.val_zero, h.finPhiHat_at_zero hn₂] at h00))
    (h.finSymHamiltonian_mulVec_finPhiHat n')
    ((mul_eq_zero.mp (show d 0 * dotProduct (fun x : Fin (N + 1) ↦ finPhi0 B D x)
        (fun x : Fin (N + 1) ↦ finPhiHat B D P d n' x) = 0 by
      rw [← horth, dotProduct, mul_sum]; exact sum_congr rfl fun x _ ↦ by
        rw [Fin.val_zero, h.finPhiHat_zero_eq x, mul_assoc])).resolve_left
      (h.d_pos (Nat.zero_le N)).ne')
/-- Dual orthonormality (automatic completeness) `\sum_n \hat{\phi}_n(x) \hat{\phi}_n(y)`. -/
theorem IsFinBDEigensystem.dual_orthonormal (h : IsFinBDEigensystem N B D P E d)
    (x y : Fin (N + 1)) :
    ∑ n : Fin (N + 1), finPhiHat B D P d n x * finPhiHat B D P d n y =
      if x = y then 1 else 0 := by
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun z n ↦ finPhiHat B D P d n z
  have hUtU : Uᵀ * U = 1 := by
    ext n m; simpa [U, Matrix.mul_apply, Matrix.one_apply] using h.primal_orthonormal n m
  have hUinv : U * U⁻¹ = 1 := U.mul_nonsing_inv (Matrix.isUnit_det_of_left_inverse hUtU)
  simpa [U, Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun (show U * Uᵀ = 1 by
    rw [show U * Uᵀ = U * (Uᵀ * U) * U⁻¹ by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ U⁻¹, hUinv, Matrix.mul_one],
      hUtU, Matrix.mul_one, hUinv]) x) y
/-- Normalization-constant sum identity `\sum_{n=0}^N d_n^2 = 1`. -/
theorem IsFinBDEigensystem.sum_d_sq (h : IsFinBDEigensystem N B D P E d) :
    ∑ n : Fin (N + 1), (d n) ^ 2 = 1 := by
  have h00 := h.dual_orthonormal 0 0; simp only [↓reduceIte, Fin.val_zero] at h00; rw [← h00]
  exact sum_congr rfl fun n _ ↦ by rw [h.finPhiHat_at_zero (Nat.le_of_lt_succ n.isLt), sq]
lemma IsFinBDEigensystem.finPhiHat_zero_sq (h : IsFinBDEigensystem N B D P E d)
    (x : Fin (N + 1)) : (finPhiHat B D P d 0 x) ^ 2 = finStationaryDist N B D x := by
  have h0 := h.norm_eq (Nat.zero_le N)
  rw [show ∑ y : Fin (N + 1), (finPhi0 B D y * P 0 y) ^ 2 =
      ∑ y : Fin (N + 1), (finPhi0 B D y) ^ 2 from
    sum_congr rfl fun y _ ↦ by rw [h.P_zero (Nat.le_of_lt_succ y.isLt), mul_one]] at h0
  rw [h.finPhiHat_zero_eq x, mul_pow, eq_inv_of_mul_eq_one_left h0, finStationaryDist_apply,
    div_eq_inv_mul]
private lemma finStationaryDist_eq_mul_sum_ite (h : IsFinBDEigensystem N B D P E d)
    (x : Fin (N + 1)) : finStationaryDist N B D x = finPhiHat B D P d 0 x *
      ∑ n : Fin (N + 1), if n = 0 then finPhiHat B D P d 0 x else 0 := by
  simp [← h.finPhiHat_zero_sq x, sq]
lemma IsFinBDEigensystem.finContBDSol_zero (h : IsFinBDEigensystem N B D P E d)
    (p₀ : Fin (N + 1) → ℝ) : finContBDSol N B D P E d p₀ 0 = p₀ := by
  ext x; simp only [finContBDSol_apply, finExpansionCoeff_apply, mul_zero, Real.exp_zero, mul_one,
    sum_mul]; rw [sum_comm]
  rw [show (∑ y : Fin (N + 1), ∑ n : Fin (N + 1),
        finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ * p₀ y * finPhiHat B D P d n x) =
      (finPhiHat B D P d 0 x)⁻¹ * p₀ x by
    rw [show (∑ y : Fin (N + 1), ∑ n : Fin (N + 1),
          finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ * p₀ y * finPhiHat B D P d n x) =
        ∑ y : Fin (N + 1), (finPhiHat B D P d 0 y)⁻¹ * p₀ y *
          ∑ n : Fin (N + 1), finPhiHat B D P d n x * finPhiHat B D P d n y from
        sum_congr rfl fun y _ ↦ by rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring]
    simp_rw [h.dual_orthonormal x]; simp,
    ← mul_assoc, mul_inv_cancel₀ (h.finPhiHat_zero_pos x).ne', one_mul]
lemma IsFinBDEigensystem.hasDerivAt_finContBDSol (h : IsFinBDEigensystem N B D P E d)
    (p₀ : Fin (N + 1) → ℝ) (t : ℝ) (x : Fin (N + 1)) :
    HasDerivAt (fun s ↦ finContBDSol N B D P E d p₀ s x)
      (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t := by
  let c := finExpansionCoeff N B D P d p₀
  have hsum := HasDerivAt.sum (u := (univ : Finset (Fin (N + 1)))) fun n _ ↦
    ((((hasDerivAt_id t).const_mul (-E n)).exp.const_mul (c n)).mul_const
      (finPhiHat B D P d 0 x * finPhiHat B D P d n x)).congr_deriv
      (show _ = c n * (-E n * Real.exp (-E n * t)) *
        (finPhiHat B D P d 0 x * finPhiHat B D P d n x) by dsimp; ring)
  rw [sum_fn, show (fun s ↦ ∑ n : Fin (N + 1), c n * Real.exp (-E n * id s) *
      (finPhiHat B D P d 0 x * finPhiHat B D P d n x)) =
      fun s ↦ finContBDSol N B D P E d p₀ s x from funext fun s ↦ by
    simp only [finContBDSol_apply, c, id_eq, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring] at hsum
  refine hsum.congr_deriv (Eq.symm ?_)
  rw [show finContBDSol N B D P E d p₀ t = ∑ n : Fin (N + 1), (c n * Real.exp (-E n * t)) •
      (fun z : Fin (N + 1) ↦ finPhiHat B D P d 0 z * finPhiHat B D P d n z) from funext fun z ↦ by
    simp only [finContBDSol_apply, c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring, Matrix.mulVec_sum, Finset.sum_apply]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.mulVec_smul, h.finContBDMatrix_mulVec_finPhiHat_mul n]
  simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma IsFinBDEigensystem.finExpansionCoeff_zero_of_isFinProbDist
    (h : IsFinBDEigensystem N B D P E d) {p₀ : Fin (N + 1) → ℝ} (hp₀ : IsFinProbDist p₀) :
    finExpansionCoeff N B D P d p₀ 0 = 1 := by
  simp only [finExpansionCoeff_apply, Fin.val_zero]
  exact (sum_congr rfl fun y _ ↦ by
    rw [mul_inv_cancel₀ (h.finPhiHat_zero_pos y).ne', one_mul]).trans hp₀.sum_eq_one
lemma IsFinBDEigensystem.tendsto_finContBDSol_atTop (h : IsFinBDEigensystem N B D P E d)
    {p₀ : Fin (N + 1) → ℝ} (hp₀ : IsFinProbDist p₀) (x : Fin (N + 1)) :
    Tendsto (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop (𝓝 (finStationaryDist N B D x)) := by
  rw [finStationaryDist_eq_mul_sum_ite h x]
  refine tendsto_const_nhds.mul (tendsto_sum_univ fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hne
  · simp only [↓reduceIte, Fin.val_zero, h.E_zero, neg_zero, zero_mul, Real.exp_zero,
      h.finExpansionCoeff_zero_of_isFinProbDist hp₀, one_mul]; exact tendsto_const_nhds
  · have hbot := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (h.E_pos
      (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne (Fin.ext h0)) (Nat.le_of_lt_succ n.isLt)))
      tendsto_id
    simpa [hne] using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)).mul
      tendsto_const_nhds
private lemma finContBDTransition_eq_finContBDSol_single (N : ℕ) (B D : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (E d : ℕ → ℝ) (t : ℝ) (x y : Fin (N + 1)) :
    finContBDTransition N B D P E d t x y = finContBDSol N B D P E d (Pi.single y 1) t x := by
  simp only [finContBDSol_apply, finContBDTransition_apply, finExpansionCoeff_single_one, mul_sum]
  exact sum_congr rfl fun n _ ↦ by ring
/-- Continuous-time BD initial value problem, transition kernel, and stationary relaxation. -/
theorem finContBD_ivp_and_transition (h : IsFinBDEigensystem N B D P E d) (p₀ : Fin (N + 1) → ℝ) :
    finContBDSol N B D P E d p₀ 0 = p₀ ∧
      (∀ t x, HasDerivAt (fun s ↦ finContBDSol N B D P E d p₀ s x)
        (((finContBDMatrix N B D).mulVec (finContBDSol N B D P E d p₀ t)) x) t) ∧
      (IsFinProbDist p₀ → finExpansionCoeff N B D P d p₀ 0 = 1) ∧
      (IsFinProbDist p₀ → ∀ x,
        Tendsto (fun t ↦ finContBDSol N B D P E d p₀ t x) atTop (𝓝 (finStationaryDist N B D x))) ∧
      (∀ x y, finContBDTransition N B D P E d 0 x y = if x = y then 1 else 0) ∧
      (∀ t x y, HasDerivAt (fun s ↦ finContBDTransition N B D P E d s x y)
        (((finContBDMatrix N B D).mulVec (fun z ↦ finContBDTransition N B D P E d t z y)) x) t) ∧
      ∀ x y, Tendsto (fun t ↦ finContBDTransition N B D P E d t x y) atTop
        (𝓝 (finStationaryDist N B D x)) := by
  refine ⟨h.finContBDSol_zero p₀, h.hasDerivAt_finContBDSol p₀,
    fun hp₀ ↦ h.finExpansionCoeff_zero_of_isFinProbDist hp₀,
    fun hp₀ x ↦ h.tendsto_finContBDSol_atTop hp₀ x, fun x y ↦ ?_,
    fun t x y ↦ by simpa only [finContBDTransition_eq_finContBDSol_single] using
      h.hasDerivAt_finContBDSol (Pi.single y 1) t x,
    fun x y ↦ by simpa only [finContBDTransition_eq_finContBDSol_single] using
      h.tendsto_finContBDSol_atTop (isFinProbDist_single y) x⟩
  rw [finContBDTransition_eq_finContBDSol_single, h.finContBDSol_zero]
  rcases eq_or_ne x y with rfl | hne <;> simp [*]
/-- Discrete-time BD `ℓ`-step IVP, transition matrix, and stationary relaxation. -/
theorem finDiscreteBD_ivp_and_transition (h : IsFinBDEigensystem N B D P E d)
    {t_S : ℝ} (ht : 0 < t_S) (hbdd : ∀ x ≤ N, t_S * (B x + D x) < 1) (p₀ : Fin (N + 1) → ℝ) :
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    (∀ n : Fin (N + 1),
      L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x)) ∧
      κ 0 = 1 ∧ (∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1) ∧
      (∀ ℓ x, ((L ^ ℓ).mulVec p₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d p₀ n * (κ n) ^ ℓ * finPhiHat B D P d n x) ∧
      (∀ ℓ x y, (L ^ ℓ) x y = finPhiHat B D P d 0 x * (finPhiHat B D P d 0 y)⁻¹ *
        ∑ n : Fin (N + 1), (κ n) ^ ℓ * finPhiHat B D P d n x * finPhiHat B D P d n y) ∧
      (IsFinProbDist p₀ → (∀ ℓ, IsFinProbDist ((L ^ ℓ).mulVec p₀)) ∧
        ∀ x, Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec p₀) x) atTop (𝓝 (finStationaryDist N B D x))) ∧
      ∀ x y, Tendsto (fun ℓ ↦ (L ^ ℓ) x y) atTop (𝓝 (finStationaryDist N B D x)) := by
  intro L κ
  have hL_eig : ∀ n : Fin (N + 1),
      L.mulVec (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) =
        κ n • (fun x : Fin (N + 1) ↦ finPhiHat B D P d 0 x * finPhiHat B D P d n x) := fun n ↦ by
    rw [show κ n = 1 + t_S * (-E n) by simp [κ]; ring]
    exact (finDiscreteBDMatrix_mul_eigenvector_iff ht.ne' _ (-E n)).mpr
      (h.finContBDMatrix_mulVec_finPhiHat_mul n)
  have hκ0 : κ 0 = 1 := by simp [κ, h.E_zero]
  have hκ_lt : ∀ n : Fin (N + 1), n ≠ 0 → |κ n| < 1 := fun n hne ↦ by
    have hEpos := h.E_pos (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne (Fin.ext h0))
      (Nat.le_of_lt_succ n.isLt)
    obtain ⟨x₀, hx₀⟩ := exists_abs_eigenvalue_le_two_mul_of_finDiffMatrix h.bd (fun hv0 ↦ by
      have h00 := congr_fun hv0 0; simp [h.P_at_zero (Nat.le_of_lt_succ n.isLt)] at h00)
      (h.finDiffMatrix_mulVec n)
    have hle₁ := mul_le_mul_of_nonneg_left ((le_abs_self (E n)).trans hx₀) ht.le
    have htE_lt : t_S * E n < 2 := by linarith [hbdd x₀ (Nat.le_of_lt_succ x₀.isLt)]
    exact abs_lt.mpr ⟨by dsimp [κ]; linarith, by dsimp [κ]; nlinarith⟩
  have hpow_ivp : ∀ (q₀ : Fin (N + 1) → ℝ) (ℓ : ℕ) (x : Fin (N + 1)),
      ((L ^ ℓ).mulVec q₀) x = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
        finExpansionCoeff N B D P d q₀ n * (κ n) ^ ℓ * finPhiHat B D P d n x := fun q₀ ℓ ↦ by
    induction ℓ with
    | zero => intro x; simpa [finContBDSol_apply] using (congr_fun (h.finContBDSol_zero q₀) x).symm
    | succ m ih =>
      intro x; rw [pow_succ', ← Matrix.mulVec_mulVec, show (L ^ m).mulVec q₀ = ∑ n : Fin (N + 1),
          (finExpansionCoeff N B D P d q₀ n * (κ n) ^ m) •
            (fun z : Fin (N + 1) ↦ finPhiHat B D P d 0 z * finPhiHat B D P d n z) from by
        ext z; rw [ih z, mul_sum, Finset.sum_apply]
        exact sum_congr rfl fun n _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
        Matrix.mulVec_sum, Finset.sum_apply, mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.mulVec_smul, hL_eig n, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        pow_succ]; ring
  have htendsto_ivp : ∀ {q₀ : Fin (N + 1) → ℝ}, IsFinProbDist q₀ → ∀ x,
      Tendsto (fun ℓ ↦ ((L ^ ℓ).mulVec q₀) x) atTop (𝓝 (finStationaryDist N B D x)) := by
    intro q₀ hq₀ x; simp_rw [hpow_ivp q₀ _ x]; rw [finStationaryDist_eq_mul_sum_ite h x]
    refine tendsto_const_nhds.mul (tendsto_sum_univ fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hne
    · simp only [↓reduceIte, Fin.val_zero, hκ0, one_pow,
        h.finExpansionCoeff_zero_of_isFinProbDist hq₀, one_mul]; exact tendsto_const_nhds
    · simpa [hne] using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hκ_lt n hne))).mul tendsto_const_nhds
  refine ⟨hL_eig, hκ0, hκ_lt, hpow_ivp p₀, fun ℓ x y ↦ by
      rw [← pow_mulVec_single_one L ℓ x y, hpow_ivp (Pi.single y 1) ℓ x]
      simp only [finExpansionCoeff_single_one, mul_sum]; exact sum_congr rfl fun n _ ↦ by ring,
    fun hp₀ ↦ ⟨fun ℓ ↦ (h.bd.isFinDiscreteBDRates_mul ht hbdd).isColStochasticMatrix
      |>.isFinProbDist_pow_mulVec ℓ hp₀, htendsto_ivp hp₀⟩,
    fun x y ↦ by
      simp_rw [← pow_mulVec_single_one L _ x y]; exact htendsto_ivp (isFinProbDist_single y) x⟩
/-- Spectral expansions of `finSymHamiltonian`, `finContBDMatrix`, and `finDiscreteBDMatrix`. -/
theorem finBD_spectral_representations (h : IsFinBDEigensystem N B D P E d) (t_S : ℝ)
    (x y : Fin (N + 1)) :
    let L := finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z)
    let κ : Fin (N + 1) → ℝ := fun n ↦ 1 - t_S * E n
    finSymHamiltonian N B D x y =
      ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x * finPhiHat B D P d n y ∧
    finContBDMatrix N B D x y = -finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      E n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    finContBDMatrix N B D x y = -finStationaryDist N B D x * ∑ n : Fin (N + 1),
      E n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y ∧
    L x y = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      κ n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ ∧
    L x y = finStationaryDist N B D x * ∑ n : Fin (N + 1),
      κ n * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y := by
  intro L κ
  have hH : finSymHamiltonian N B D x y =
      ∑ n : Fin (N + 1), E n * finPhiHat B D P d n x * finPhiHat B D P d n y := by
    rw [show finSymHamiltonian N B D x y = ((finSymHamiltonian N B D).mulVec (Pi.single y 1)) x by
      simp [Matrix.mulVec], show Pi.single y (1 : ℝ) = ∑ n : Fin (N + 1),
        finPhiHat B D P d n y • (fun z : Fin (N + 1) ↦ finPhiHat B D P d n z) from by
      ext z; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hdual := h.dual_orthonormal z y
      rcases eq_or_ne z y with rfl | hne <;>
        · simp only [*, ↓reduceIte] at hdual; simpa [*, mul_comm] using hdual.symm,
      Matrix.mulVec_sum, Finset.sum_apply]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.mulVec_smul, h.finSymHamiltonian_mulVec_finPhiHat n]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hd0_ne : d 0 ≠ 0 := (h.d_pos (Nat.zero_le N)).ne'
  have hphi_ne : finPhi0 B D y ≠ 0 := h.bd.finPhi0_ne_zero (Nat.le_of_lt_succ y.isLt)
  have hterm : ∀ (a : ℝ) (n : Fin (N + 1)), finPhiHat B D P d 0 x *
      (a * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹) =
        finStationaryDist N B D x * (a * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y) := fun a n ↦ by
    rw [← h.finPhiHat_zero_sq x, h.finPhiHat_zero_eq x, h.finPhiHat_zero_eq y, finPhiHat_apply,
      finPhiHat_apply]; field_simp [hd0_ne, hphi_ne]
  have hLBD : finContBDMatrix N B D x y = -finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      E n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ := by
    have hsim := congr_fun (congr_fun h.bd.finContBDMatrix_eq_neg_similarity x) y
    rw [Matrix.neg_apply, finPhiDiag_def, finPhiInvDiag_def, diagonal_conj_apply, hH] at hsim
    rw [hsim, h.finPhiHat_zero_eq x, h.finPhiHat_zero_eq y, mul_sum, sum_mul, neg_mul, mul_sum]
    refine congrArg Neg.neg (sum_congr rfl fun n _ ↦ ?_); field_simp [hd0_ne, hphi_ne]
  have hL : L x y = finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
      κ n * finPhiHat B D P d n x * finPhiHat B D P d n y * (finPhiHat B D P d 0 y)⁻¹ := by
    have hId : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) x y = finPhiHat B D P d 0 x *
        ∑ n : Fin (N + 1), finPhiHat B D P d n x * finPhiHat B D P d n y *
          (finPhiHat B D P d 0 y)⁻¹ := by
      simp_rw [← sum_mul, h.dual_orthonormal x y, Matrix.one_apply]
      rcases eq_or_ne x y with rfl | hne
      · simp only [↓reduceIte, one_mul, mul_inv_cancel₀ (h.finPhiHat_zero_pos x).ne']
      · simp only [hne, ↓reduceIte, zero_mul, mul_zero]
    have hL_eq := congr_fun (congr_fun (finDiscreteBDMatrix_mul_eq N B D t_S) x) y
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hL_eq
    dsimp only [L]; rw [hL_eq, hId, hLBD, show ∀ S₁ S₂ : ℝ, finPhiHat B D P d 0 x * S₁ +
        t_S * (-finPhiHat B D P d 0 x * S₂) = finPhiHat B D P d 0 x * (S₁ - t_S * S₂) from
        fun _ _ ↦ by ring, mul_sum, ← sum_sub_distrib]
    exact congrArg (finPhiHat B D P d 0 x * ·) (sum_congr rfl fun n _ ↦ by dsimp [κ]; ring)
  refine ⟨hH, hLBD, ?_, hL, ?_⟩
  · rw [hLBD, neg_mul, neg_mul, mul_sum, mul_sum]
    exact congrArg Neg.neg (sum_congr rfl fun n _ ↦ hterm (E n) n)
  · rw [hL, mul_sum, mul_sum]; exact sum_congr rfl fun n _ ↦ hterm (κ n) n
/-- Finite three-term recurrence norm-ratio theorem on `Fin (N + 1)`. -/
theorem fin_sum_sq_eq_of_threeTermRecurrence {η A C : ℕ → ℝ} (hP0 : ∀ x ≤ N, P 0 x = 1)
    (horth : ∀ {n m : ℕ}, n ≤ N → m ≤ N → n ≠ m →
      ∑ x : Fin (N + 1), (finPhi0 B D x * P n x) * (finPhi0 B D x * P m x) = 0)
    (hrec : ∀ n ≤ N, ∀ x ≤ N,
      η x * P n x = A n * (P (n + 1) x - P n x) + C n * (P (n - 1) x - P n x))
    (hAN : A N = 0) (hA_ne : ∀ k < N, A k ≠ 0) {n : ℕ} (hn : n ≤ N) :
    ∑ x : Fin (N + 1), (finPhi0 B D x * P n x) ^ 2 =
      (∏ k ∈ range n, (C (k + 1) / A k)) * ∑ x : Fin (N + 1), (finPhi0 B D x) ^ 2 := by
  let w : Fin (N + 1) → ℝ := fun x ↦ (finPhi0 B D x) ^ 2
  have hw : ∀ {i j : ℕ}, i ≤ N → j ≤ N → i ≠ j →
      ∑ x : Fin (N + 1), w x * P i x * P j x = 0 := fun hi hj hij ↦ by
    rw [← horth hi hj hij]; exact sum_congr rfl fun x _ ↦ by dsimp [w]; ring
  have hmain : ∀ m ≤ N, ∑ x : Fin (N + 1), w x * (P m x) ^ 2 =
      (∏ k ∈ range m, (C (k + 1) / A k)) * ∑ x : Fin (N + 1), w x := fun m ↦ by
    induction m with
    | zero =>
      intro _; simp only [prod_range_zero, one_mul]
      exact sum_congr rfl fun x _ ↦ by rw [hP0 x (by omega), one_pow, mul_one]
    | succ k ih =>
      intro hk1; have hk : k < N := by omega
      have hS₁ : ∑ x : Fin (N + 1), w x * (η x * P k x) * P (k + 1) x =
          A k * ∑ x : Fin (N + 1), w x * (P (k + 1) x) ^ 2 := by
        simp_rw [fun x : Fin (N + 1) ↦ show w x * (η x * P k x) * P (k + 1) x =
          A k * (w x * (P (k + 1) x) ^ 2) - (A k + C k) * (w x * P k x * P (k + 1) x) +
            C k * (w x * P (k - 1) x * P (k + 1) x) by
          rw [hrec k hk.le x (by omega)]; ring, sum_add_distrib, sum_sub_distrib, ← mul_sum]
        rw [hw hk.le hk1 (by omega), hw (by omega) hk1 (by omega)]; ring
      have hS₂ : ∑ x : Fin (N + 1), w x * (η x * P k x) * P (k + 1) x =
          C (k + 1) * ∑ x : Fin (N + 1), w x * (P k x) ^ 2 := by
        simp_rw [fun x : Fin (N + 1) ↦ show w x * (η x * P k x) * P (k + 1) x =
          A (k + 1) * (w x * P (k + 2) x * P k x) - (A (k + 1) + C (k + 1)) *
            (w x * P (k + 1) x * P k x) + C (k + 1) * (w x * (P k x) ^ 2) by
          rw [show w x * (η x * P k x) * P (k + 1) x = w x * (η x * P (k + 1) x) * P k x by ring,
            hrec (k + 1) hk1 x (by omega), Nat.add_sub_cancel]; ring,
          sum_add_distrib, sum_sub_distrib, ← mul_sum]
        rw [hw hk1 hk.le (by omega), show A (k + 1) * ∑ x : Fin (N + 1), w x * P (k + 2) x * P k x =
            0 from (lt_or_eq_of_le hk1).elim
              (fun _ ↦ by rw [hw (by omega) hk.le (by omega), mul_zero])
              fun heq ↦ by rw [heq, hAN, zero_mul]]; ring
      have hdiv : ∑ x : Fin (N + 1), w x * (P (k + 1) x) ^ 2 =
          (C (k + 1) / A k) * ∑ x : Fin (N + 1), w x * (P k x) ^ 2 := by
        field_simp [hA_ne k hk]; linarith [hS₁.symm.trans hS₂]
      rw [hdiv, ih hk.le, prod_range_succ]; ring
  simpa only [w, mul_pow] using hmain n hn
private lemma prod_neg_div_eq_inv_finPhi0_sq {Btilde Dtilde : ℕ → ℝ}
    (hDual : IsFinContBDRates N Btilde Dtilde) {n : ℕ} (hn : n ≤ N) :
    ∏ k ∈ range n, (-Dtilde (k + 1) / -Btilde k) = ((finPhi0 Btilde Dtilde n) ^ 2)⁻¹ := by
  rw [hDual.finPhi0_sq hn, ← prod_inv_distrib]; refine prod_congr rfl fun k hk ↦ ?_
  have hk_lt : k < N := lt_of_lt_of_le (mem_range.mp hk) hn
  field_simp [(hDual.B_pos hk_lt).ne', (hDual.D_pos (Nat.succ_pos k) hk_lt).ne']
/-- Dual birth-and-death norm-ratio theorem via `((finPhi0 B̃ D̃ n) ^ 2)⁻¹`. -/
theorem fin_sum_sq_eq_of_dualDiffEq {Btilde Dtilde η : ℕ → ℝ}
    (hDual : IsFinContBDRates N Btilde Dtilde) (hP0 : ∀ x ≤ N, P 0 x = 1)
    (horth : ∀ {n m : ℕ}, n ≤ N → m ≤ N → n ≠ m →
      ∑ x : Fin (N + 1), (finPhi0 B D x * P n x) * (finPhi0 B D x * P m x) = 0)
    (hdual_eq : ∀ n ≤ N, ∀ x ≤ N,
      Btilde n * (P n x - P (n + 1) x) + Dtilde n * (P n x - P (n - 1) x) = η x * P n x)
    {n : ℕ} (hn : n ≤ N) : ∑ x : Fin (N + 1), (finPhi0 B D x * P n x) ^ 2 =
      ((finPhi0 Btilde Dtilde n) ^ 2)⁻¹ * ∑ x : Fin (N + 1), (finPhi0 B D x) ^ 2 := by
  have h3 := fin_sum_sq_eq_of_threeTermRecurrence hP0 horth
    (fun m hm x hx ↦ show η x * P m x = (-Btilde m) * (P (m + 1) x - P m x) +
      (-Dtilde m) * (P (m - 1) x - P m x) by linarith [hdual_eq m hm x hx])
    (by simp [hDual.B_last]) (fun k hk ↦ neg_ne_zero.mpr (hDual.B_pos hk).ne') hn
  rwa [prod_neg_div_eq_inv_finPhi0_sq hDual hn] at h3
/-- Master exact-solvability constructor from primal difference equation and 3-term recurrence. -/
theorem finBD_exactSolvable_of_threeTerm {η A C : ℕ → ℝ} (hBD : IsFinContBDRates N B D)
    (hP_at_zero : ∀ n ≤ N, P n 0 = 1)
    (hdiff : ∀ n ≤ N, ∀ x ≤ N,
      B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x)
    (hrec : ∀ n ≤ N, ∀ x ≤ N,
      η x * P n x = A n * (P (n + 1) x - P n x) + C n * (P (n - 1) x - P n x))
    (hAN : A N = 0) (hA_ne : ∀ k < N, A k ≠ 0) (hE0 : E 0 = 0) (hE_inj : Set.InjOn E (Set.Iic N))
    (hd_pos : ∀ n ≤ N, 0 < d n) (hd0 : (d 0) ^ 2 * (∑ x : Fin (N + 1), (finPhi0 B D x) ^ 2) = 1)
    (hdn : ∀ n ≤ N, (d n) ^ 2 * (∏ k ∈ range n, (C (k + 1) / A k)) = (d 0) ^ 2) :
    IsFinBDEigensystem N B D P E d := by
  have hm := fun n (hn : n ≤ N) ↦ diffMatrix_mulVec_of_diff_eq hBD (hdiff n hn)
  have hP0 : ∀ x ≤ N, P 0 x = 1 := fun x hx ↦ congr_fun (eq_of_finDiffMatrix_mulVec_eq hBD
    (by simpa only [hE0] using hm 0 (Nat.zero_le N))
    (by rw [finDiffMatrix_mulVec_ones hBD.D_zero hBD.B_last, zero_smul])
    (hP_at_zero 0 (Nat.zero_le N))) ⟨x, by omega⟩
  have horth : ∀ {n m : ℕ}, n ≤ N → m ≤ N → n ≠ m →
      ∑ x : Fin (N + 1), (finPhi0 B D x * P n x) * (finPhi0 B D x * P m x) = 0 :=
    fun hn hm' hne ↦ dotProduct_eq_zero_of_finSymHamiltonian_mulVec_eq
      ((hBD.finSymHamiltonian_eigenvector_iff _ _).mpr (hm _ hn))
      ((hBD.finSymHamiltonian_eigenvector_iff _ _).mpr (hm _ hm'))
      fun hEq ↦ hne (hE_inj hn hm' hEq)
  refine isFinBDEigensystem_iff.mpr ⟨hBD, hP_at_zero, hdiff, hE0, hE_inj, hd_pos, fun n hn ↦ ?_⟩
  rw [fin_sum_sq_eq_of_threeTermRecurrence hP0 horth hrec hAN hA_ne hn, ← mul_assoc, hdn n hn, hd0]
/-- Master exact-solvability constructor from primal rates `(B, D)` and dual rates `(B̃, D̃)`. -/
theorem finBD_exactSolvable_of_dualRates {Btilde Dtilde η : ℕ → ℝ}
    (hBD : IsFinContBDRates N B D) (hDual : IsFinContBDRates N Btilde Dtilde)
    (hP_at_zero : ∀ n ≤ N, P n 0 = 1)
    (hdiff : ∀ n ≤ N, ∀ x ≤ N,
      B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x)
    (hdual_eq : ∀ n ≤ N, ∀ x ≤ N,
      Btilde n * (P n x - P (n + 1) x) + Dtilde n * (P n x - P (n - 1) x) = η x * P n x)
    (hE0 : E 0 = 0) (hE_inj : Set.InjOn E (Set.Iic N)) (hd_pos : ∀ n ≤ N, 0 < d n)
    (hd0 : (d 0) ^ 2 * (∑ x : Fin (N + 1), (finPhi0 B D x) ^ 2) = 1)
    (hdn : ∀ n ≤ N, (d n) ^ 2 = (finPhi0 Btilde Dtilde n) ^ 2 * (d 0) ^ 2) :
    IsFinBDEigensystem N B D P E d := by
  refine finBD_exactSolvable_of_threeTerm hBD hP_at_zero hdiff
    (fun m hm x hx ↦ show η x * P m x = (-Btilde m) * (P (m + 1) x - P m x) +
      (-Dtilde m) * (P (m - 1) x - P m x) by linarith [hdual_eq m hm x hx])
    (by simp [hDual.B_last]) (fun k hk ↦ neg_ne_zero.mpr (hDual.B_pos hk).ne')
    hE0 hE_inj hd_pos hd0 fun n hn ↦ ?_
  rw [prod_neg_div_eq_inv_finPhi0_sq hDual hn, hdn n hn, mul_comm ((finPhi0 Btilde Dtilde n) ^ 2),
    mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos (hDual.finPhi0_pos hn)).ne', mul_one]
/-- The five Askey-scheme sinusoidal coordinates `η(x)` with `0 < q < 1`. -/
def IsSinusoidalCoord (η : ℕ → ℝ) : Prop :=
  η = (fun x : ℕ ↦ (x : ℝ)) ∨ (∃ c : ℝ, η = fun x : ℕ ↦ (x : ℝ) * ((x : ℝ) + c)) ∨
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ 1 - q ^ x) ∨
    (∃ q : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ (q ^ x)⁻¹ - 1) ∨
    ∃ q c : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ ((q ^ x)⁻¹ - 1) * (1 - c * q ^ x)
lemma isSinusoidalCoord_def (η : ℕ → ℝ) : IsSinusoidalCoord η =
    (η = (fun x : ℕ ↦ (x : ℝ)) ∨ (∃ c : ℝ, η = fun x : ℕ ↦ (x : ℝ) * ((x : ℝ) + c)) ∨
      (∃ q : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ 1 - q ^ x) ∨
      (∃ q : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ (q ^ x)⁻¹ - 1) ∨
      ∃ q c : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ ((q ^ x)⁻¹ - 1) * (1 - c * q ^ x)) := by rfl
@[grind =] lemma isSinusoidalCoord_iff {η : ℕ → ℝ} : IsSinusoidalCoord η ↔
    η = (fun x : ℕ ↦ (x : ℝ)) ∨ (∃ c : ℝ, η = fun x : ℕ ↦ (x : ℝ) * ((x : ℝ) + c)) ∨
      (∃ q : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ 1 - q ^ x) ∨
      (∃ q : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ (q ^ x)⁻¹ - 1) ∨
      ∃ q c : ℝ, 0 < q ∧ q < 1 ∧ η = fun x : ℕ ↦ ((q ^ x)⁻¹ - 1) * (1 - c * q ^ x) := by rfl
/-- Every sinusoidal coordinate vanishes at the origin (`η 0 = 0`). -/
theorem IsSinusoidalCoord.apply_zero {η : ℕ → ℝ} (hη : IsSinusoidalCoord η) : η 0 = 0 := by
  rcases hη with rfl | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
/-- Continuous-time sinusoidal-polynomial eigensystem characterization. -/
theorem finContBD_sinusoidal_eigensystem (hBD : IsFinContBDRates N B D)
    {Q : ℕ → ℝ → ℝ} {η : ℕ → ℝ} (hη₀ : η 0 = 0) (hQ₀ : ∀ n ≤ N, Q n 0 = 1) :
    let P : ℕ → ℕ → ℝ := fun n x ↦ Q n (η x)
    (∀ n ≤ N, P n 0 = 1) ∧
      (∀ n ≤ N,
        (∀ x ≤ N, B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x) ↔
          (finDiffMatrix N B D).mulVec (fun x : Fin (N + 1) ↦ P n x) =
            E n • (fun x : Fin (N + 1) ↦ P n x)) ∧
      ∀ n ≤ N,
        (∀ x ≤ N, B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x) →
          (finContBDMatrix N B D).mulVec (fun x : Fin (N + 1) ↦ (finPhi0 B D x) ^ 2 * P n x) =
            (-E n) • (fun x : Fin (N + 1) ↦ (finPhi0 B D x) ^ 2 * P n x) := by
  intro P
  have hiff : ∀ n ≤ N,
      (∀ x ≤ N, B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x) ↔
        (finDiffMatrix N B D).mulVec (fun x : Fin (N + 1) ↦ P n x) =
          E n • (fun x : Fin (N + 1) ↦ P n x) := fun n _ ↦
    ⟨diffMatrix_mulVec_of_diff_eq hBD, fun hm x hx ↦ by
      have hx' := congr_fun hm ⟨x, by omega⟩
      rwa [finDiffMatrix_mulVec_comp_val hBD.D_zero hBD.B_last (P n) ⟨x, by omega⟩,
        Pi.smul_apply, smul_eq_mul] at hx'⟩
  refine ⟨fun n hn ↦ by simp [P, hη₀, hQ₀ n hn], hiff, fun n hn hd ↦ ?_⟩
  simpa only [sq, mul_assoc] using hBD.finContBDMatrix_mulVec_finPhi0_mul
    ((hBD.finSymHamiltonian_eigenvector_iff _ _).mpr ((hiff n hn).mp hd))
/-- Discrete-time sinusoidal-polynomial eigensystem via `Bbar = t_S * B`, `Dbar = t_S * D`. -/
theorem finDiscreteBD_sinusoidal_eigensystem (hBD : IsFinContBDRates N B D)
    {Q : ℕ → ℝ → ℝ} {η : ℕ → ℝ} {t_S : ℝ} (ht : 0 < t_S)
    (hbdd : ∀ x ≤ N, t_S * (B x + D x) < 1) {n : ℕ}
    (hdiff : ∀ x ≤ N, B x * (Q n (η x) - Q n (η (x + 1))) +
      D x * (Q n (η x) - Q n (η (x - 1))) = E n * Q n (η x)) :
    IsFinDiscreteBDRates N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x) ∧
      (finDiscreteBDMatrix N (fun x ↦ t_S * B x) (fun x ↦ t_S * D x)).mulVec
        (fun x : Fin (N + 1) ↦ (finPhi0 B D x) ^ 2 * Q n (η x)) =
        (1 - t_S * E n) • (fun x : Fin (N + 1) ↦ (finPhi0 B D x) ^ 2 * Q n (η x)) := by
  refine ⟨hBD.isFinDiscreteBDRates_mul ht hbdd, ?_⟩
  rw [show 1 - t_S * E n = 1 + t_S * (-E n) by ring]
  exact (finDiscreteBDMatrix_mul_eigenvector_iff ht.ne' _ (-E n)).mpr (by
    simpa only [sq, mul_assoc] using hBD.finContBDMatrix_mulVec_finPhi0_mul
      ((hBD.finSymHamiltonian_eigenvector_iff _ _).mpr (diffMatrix_mulVec_of_diff_eq hBD hdiff)))
/-- Master solution theorem for sinusoidal-coordinate finite birth-and-death processes. -/
theorem finBD_sinusoidal_master_solution {Q : ℕ → ℝ → ℝ} {η : ℕ → ℝ} (hη₀ : η 0 = 0)
    (hBD : IsFinContBDRates N B D) (hQ₀ : ∀ n ≤ N, Q n 0 = 1)
    (hdiff : ∀ n ≤ N, ∀ x ≤ N, B x * (Q n (η x) - Q n (η (x + 1))) +
      D x * (Q n (η x) - Q n (η (x - 1))) = E n * Q n (η x))
    (hE0 : E 0 = 0) (hE_inj : Set.InjOn E (Set.Iic N)) (hd_pos : ∀ n ≤ N, 0 < d n)
    (hd_norm : ∀ n ≤ N, (d n) ^ 2 * (∑ x : Fin (N + 1), (finPhi0 B D x * Q n (η x)) ^ 2) = 1) :
    let P : ℕ → ℕ → ℝ := fun n x ↦ Q n (η x)
    IsFinBDEigensystem N B D P E d ∧
      (∀ (t_S : ℝ) (x y : Fin (N + 1)),
        finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) x y =
          finStationaryDist N B D x * ∑ n : Fin (N + 1),
            (1 - t_S * E n) * ((d n) ^ 2 / (d 0) ^ 2) * P n x * P n y) ∧
      ∀ (p₀ : Fin (N + 1) → ℝ), finContBDSol N B D P E d p₀ 0 = p₀ ∧
        ∀ {t_S : ℝ}, 0 < t_S → (∀ x ≤ N, t_S * (B x + D x) < 1) → ∀ ℓ x,
          ((finDiscreteBDMatrix N (fun z ↦ t_S * B z) (fun z ↦ t_S * D z) ^ ℓ).mulVec p₀) x =
            finPhiHat B D P d 0 x * ∑ n : Fin (N + 1),
              finExpansionCoeff N B D P d p₀ n * (1 - t_S * E n) ^ ℓ * finPhiHat B D P d n x := by
  intro P
  have hSys : IsFinBDEigensystem N B D P E d := isFinBDEigensystem_iff.mpr
    ⟨hBD, fun n hn ↦ by simp [P, hη₀, hQ₀ n hn], hdiff, hE0, hE_inj, hd_pos, hd_norm⟩
  exact ⟨hSys, fun t_S x y ↦ (finBD_spectral_representations hSys t_S x y).2.2.2.2,
    fun p₀ ↦ ⟨hSys.finContBDSol_zero p₀,
      fun ht hbdd ℓ x ↦ (finDiscreteBD_ivp_and_transition hSys ht hbdd p₀).2.2.2.1 ℓ x⟩⟩
end SpectralSolutionsAndDuality

/-! ### 5. Concrete intended-domain witness: `N = 2` symmetric Krawtchouk / Ehrenfest chain -/
section Witnesses

/-- Complete spectral witness on `N = 2` (`Fin 3`, Ehrenfest chain with `t_S = 1 / 2`). -/
theorem finBD_ehrenfest_krawtchouk_witness :
    let B : ℕ → ℝ := fun x ↦ if x ≤ 2 then (2 - (x : ℝ)) / 2 else 0
    let D : ℕ → ℝ := fun x ↦ if x ≤ 2 then (x : ℝ) / 2 else 0
    let P : ℕ → ℕ → ℝ := fun n x ↦
      1 - (n : ℝ) * (x : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * (x : ℝ) * ((x : ℝ) - 1)
    let E : ℕ → ℝ := fun n ↦ (n : ℝ)
    let d : ℕ → ℝ := fun n ↦ finPhi0 B D n / 2
    IsFinBDEigensystem 2 B D P E d ∧ finStationaryDist 2 B D = ![1 / 4, 1 / 2, 1 / 4] ∧
      ∑ n : Fin 3, (d n) ^ 2 = 1 ∧ ∀ p₀ : Fin 3 → ℝ, IsFinProbDist p₀ → ∀ x : Fin 3,
        Tendsto (fun t ↦ finContBDSol 2 B D P E d p₀ t x) atTop (𝓝 (![1 / 4, 1 / 2, 1 / 4] x)) ∧
        Tendsto (fun ℓ ↦ ((finDiscreteBDMatrix 2 (fun z ↦ (1 / 2 : ℝ) * B z)
          (fun z ↦ (1 / 2 : ℝ) * D z) ^ ℓ).mulVec p₀) x) atTop
          (𝓝 (![1 / 4, 1 / 2, 1 / 4] x)) := by
  intro B D P E d
  have hBD : IsFinContBDRates 2 B D :=
    ⟨by norm_num [D], by norm_num [B], fun x hx ↦ by interval_cases x <;> norm_num [B],
      fun x hx₁ hx₂ ↦ by interval_cases x <;> norm_num [D]⟩
  have hdiff : ∀ n ≤ 2, ∀ x ≤ 2,
      B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x :=
    fun n hn x hx ↦ by interval_cases n <;> interval_cases x <;> norm_num [B, D, P, E]
  have hdual : ∀ n ≤ 2, ∀ x ≤ 2,
      B n * (P n x - P (n + 1) x) + D n * (P n x - P (n - 1) x) = E x * P n x :=
    fun n hn x hx ↦ by
      have hsym : ∀ a b : ℕ, P a b = P b a := fun a b ↦ by simp only [P]; ring
      rw [hsym n x, hsym (n + 1) x, hsym (n - 1) x]; exact hdiff x hx n hn
  have hphi_sq : ∀ x : Fin 3, (finPhi0 B D x) ^ 2 = ![1, 2, 1] x := fun x ↦ by
    rw [hBD.finPhi0_sq (Nat.le_of_lt_succ x.isLt)]
    fin_cases x <;> norm_num [prod_range_succ, prod_range_zero, B, D]
  have hsum_sq : ∑ x : Fin 3, (finPhi0 B D x) ^ 2 = 4 := by
    simp [Fin.sum_univ_three, hphi_sq]; norm_num
  have hSys : IsFinBDEigensystem 2 B D P E d :=
    finBD_exactSolvable_of_dualRates hBD hBD (fun n _ ↦ by simp [P]) hdiff hdual (by simp [E])
      (fun a _ b _ hab ↦ Nat.cast_injective hab)
      (fun n hn ↦ div_pos (hBD.finPhi0_pos hn) (by norm_num))
      (by rw [hsum_sq]; simp [d]; norm_num) (fun n _ ↦ by simp [d]; ring)
  have hstat : finStationaryDist 2 B D = ![1 / 4, 1 / 2, 1 / 4] := by
    ext x; rw [finStationaryDist_apply, hphi_sq x, hsum_sq]; fin_cases x <;> norm_num
  refine ⟨hSys, hstat, hSys.sum_d_sq, fun p₀ hp₀ x ↦ ?_⟩; rw [← hstat]
  exact ⟨hSys.tendsto_finContBDSol_atTop hp₀ x,
    ((finDiscreteBD_ivp_and_transition hSys (by norm_num)
      (fun z hz ↦ by interval_cases z <;> norm_num [B, D]) p₀).2.2.2.2.2.1 hp₀).2 x⟩
end Witnesses

end Papers.arxiv_2106_03284
