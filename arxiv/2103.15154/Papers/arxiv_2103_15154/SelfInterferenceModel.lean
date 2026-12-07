module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_15154.SystemModel
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Active RIS Self-Interference Feedback Model, Taylor Approximation, and MSE Costs

Formalizes Sections V-A, V-B, and the MSE formulation in Section V-C of the self-interference
suppression scheme:
1. steady-state feedback loop equivalence `si_feedback_iff_steady` under `IsUnit (1 - Φ * H)` and
   zero self-interference reduction `siEquivPrecoding_zero`;
2. first-order Taylor approximation, exact remainder identity `taylor_inv_sub_one_add`, channel
   transformation `siMatrixHk`, and adjoint equivalent precoding vector `φ + diag(φ) H_kᴴ φ`;
3. MSE minimization problems `(P_4)` and `(P_5)` (`siCostF`, `siBilinCostF`, `siPenalizedCostQ`),
   nonnegativity, diagonal consistency, and unique zero-SI global optimality at `ψ^{opt}`.

## Main declarations

* `siEquivPrecoding`, `siSteadySignal`, `si_feedback_iff_steady`, `siEquivPrecoding_zero`,
  `siSteadySignal_zero`
* `siEquivChannel`, `siEquivChannel_eq_equivChannel`, `star_siEquivChannel_dotProduct`,
  `taylor_inv_sub_one_add`, `siMatrixHk`, `siMatrixHk_zero`, `siMatrixHk_conjTranspose`,
  `si_taylor_step_a`, `si_taylor_step_b`, `si_taylor_equiv_precoding_vec`,
  `si_taylor_approx_channel`, `siEquivChannel_eq_taylor_add_rem`
* `siCostF`, `siBilinCostF`, `siPenalizedCostQ`, `siCostF_nonneg`, `siBilinCostF_nonneg`,
  `siPenalizedCostQ_nonneg`, `siBilinCostF_diag`, `siPenalizedCostQ_diag`,
  `siCostF_zero_eq_vecNormSq`, `siCostF_zero_self`, `siCostF_zero_eq_zero_iff`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section V-A: feedback-loop model Eq. (23)
  and steady state Eq. (24).
* Section V-B: equivalent channel Eq. (25), Taylor expansion steps `(a)`, `(b)` and `H_k` Eq.
  (26), and MSE problem `(P_4)` Eq. (27).
* Section V-C: SUMT/ADMM reformulation `(P_5)` Eqs. (28)-(29).

## Formalization Notes

None for the steady-state, Taylor-expansion, and MSE objective declarations in this module.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

private lemma star_vecMul {m n : Type*} [Fintype m]
    (u : m → ℂ) (M : Matrix m n ℂ) :
    star (u ᵥ* M) = Mᴴ *ᵥ star u := by
  have h := Matrix.star_mulVec Mᴴ (star u)
  rw [Matrix.conjTranspose_conjTranspose, star_star] at h
  rw [← h, star_star]

private lemma vecMul_diagonal_comm {N : ℕ} (u v : Fin N → ℂ) :
    u ᵥ* Matrix.diagonal v = v ᵥ* Matrix.diagonal u := by
  ext j
  simp [Matrix.vecMul_diagonal, mul_comm]

/-! ### 1. Self-Interference Steady-State Model (Eqs. (23)-(24)) -/

/-- Equivalent active RIS precoding matrix `(I_N - Φ H)⁻¹ Φ` under self-interference. -/
def siEquivPrecoding {N : ℕ} (Φ H : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 - Φ * H)⁻¹ * Φ

lemma siEquivPrecoding_def {N : ℕ} :
    siEquivPrecoding (N := N) = fun Φ H ↦ (1 - Φ * H)⁻¹ * Φ := by rfl

@[simp] lemma siEquivPrecoding_apply {N : ℕ} (Φ H : Matrix (Fin N) (Fin N) ℂ) :
    siEquivPrecoding Φ H = (1 - Φ * H)⁻¹ * Φ := by rfl

/-- Steady-state reflected active RIS signal `y = (I_N - Φ H)⁻¹ Φ (x + v)`. -/
def siSteadySignal {N : ℕ} (Φ H : Matrix (Fin N) (Fin N) ℂ) (x v : Fin N → ℂ) : Fin N → ℂ :=
  siEquivPrecoding Φ H *ᵥ (x + v)

lemma siSteadySignal_def {N : ℕ} :
    siSteadySignal (N := N) = fun Φ H x v ↦ siEquivPrecoding Φ H *ᵥ (x + v) := by rfl

@[simp] lemma siSteadySignal_apply {N : ℕ} (Φ H : Matrix (Fin N) (Fin N) ℂ) (x v : Fin N → ℂ) :
    siSteadySignal Φ H x v = siEquivPrecoding Φ H *ᵥ (x + v) := by rfl

/-- Steady-state equivalence between the feedback-loop equation `y = Φ x + Φ H y + Φ v` and
the closed-form solution `y = (I_N - Φ H)⁻¹ Φ (x + v)` when `I_N - Φ H` is invertible. -/
theorem si_feedback_iff_steady {N : ℕ} {Φ H : Matrix (Fin N) (Fin N) ℂ}
    (hunit : IsUnit (1 - Φ * H)) (x v y : Fin N → ℂ) :
    y = Φ *ᵥ x + Φ *ᵥ (H *ᵥ y) + Φ *ᵥ v ↔ y = siSteadySignal Φ H x v := by
  have hdet : IsUnit (1 - Φ * H).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmulL : (1 - Φ * H)⁻¹ * (1 - Φ * H) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmulR : (1 - Φ * H) * (1 - Φ * H)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hlin : (1 - Φ * H) *ᵥ y = y - Φ *ᵥ (H *ᵥ y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro hy
    have hEq : (1 - Φ * H) *ᵥ y = Φ *ᵥ (x + v) := by
      rw [hlin, Matrix.mulVec_add]
      calc
        y - Φ *ᵥ (H *ᵥ y) = (Φ *ᵥ x + Φ *ᵥ (H *ᵥ y) + Φ *ᵥ v) - Φ *ᵥ (H *ᵥ y) := by
          conv_lhs => lhs; rw [hy]
        _ = Φ *ᵥ x + Φ *ᵥ v := by abel
    calc
      y = 1 *ᵥ y := (Matrix.one_mulVec y).symm
      _ = ((1 - Φ * H)⁻¹ * (1 - Φ * H)) *ᵥ y := by rw [hmulL]
      _ = (1 - Φ * H)⁻¹ *ᵥ ((1 - Φ * H) *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (1 - Φ * H)⁻¹ *ᵥ (Φ *ᵥ (x + v)) := by rw [hEq]
      _ = siSteadySignal Φ H x v := by
        rw [siSteadySignal_apply, siEquivPrecoding_apply, Matrix.mulVec_mulVec]
  · intro hy
    have hEq : (1 - Φ * H) *ᵥ y = Φ *ᵥ (x + v) := by
      calc
        (1 - Φ * H) *ᵥ y = (1 - Φ * H) *ᵥ (((1 - Φ * H)⁻¹ * Φ) *ᵥ (x + v)) := by
          rw [hy, siSteadySignal_apply, siEquivPrecoding_apply]
        _ = ((1 - Φ * H) * ((1 - Φ * H)⁻¹ * Φ)) *ᵥ (x + v) := Matrix.mulVec_mulVec _ _ _
        _ = ((1 - Φ * H) * (1 - Φ * H)⁻¹ * Φ) *ᵥ (x + v) := by rw [Matrix.mul_assoc]
        _ = Φ *ᵥ (x + v) := by rw [hmulR, Matrix.one_mul]
    rw [hlin, Matrix.mulVec_add] at hEq
    calc
      y = (y - Φ *ᵥ (H *ᵥ y)) + Φ *ᵥ (H *ᵥ y) := by abel
      _ = (Φ *ᵥ x + Φ *ᵥ v) + Φ *ᵥ (H *ᵥ y) := by rw [hEq]
      _ = Φ *ᵥ x + Φ *ᵥ (H *ᵥ y) + Φ *ᵥ v := by abel

/-- Zero self-interference (`H = 0`) reduces `siEquivPrecoding Φ 0` to `Φ`. -/
theorem siEquivPrecoding_zero {N : ℕ} (Φ : Matrix (Fin N) (Fin N) ℂ) :
    siEquivPrecoding Φ 0 = Φ := by
  have hinv1 : (1 : Matrix (Fin N) (Fin N) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_left_inv (one_mul (1 : Matrix (Fin N) (Fin N) ℂ))
  rw [siEquivPrecoding_apply, mul_zero, sub_zero, hinv1, one_mul]

/-- Zero self-interference (`H = 0`) reduces `siSteadySignal Φ 0 x v` to `Φ *ᵥ x + Φ *ᵥ v`. -/
theorem siSteadySignal_zero {N : ℕ} (Φ : Matrix (Fin N) (Fin N) ℂ) (x v : Fin N → ℂ) :
    siSteadySignal Φ 0 x v = Φ *ᵥ x + Φ *ᵥ v := by
  rw [siSteadySignal_apply, siEquivPrecoding_zero, Matrix.mulVec_add]

/-! ### 2. Taylor Approximation & `H_k` Channel Identity (Eqs. (25)-(26)) -/

/-- Equivalent BS-to-user channel column vector `h̄_k = h_k + Gᴴ ((I_N - Φ H)⁻¹ Φ)ᴴ f_k`
under self-interference. -/
def siEquivChannel (sys : ActiveRISSystem) (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (k : Fin sys.K) : Fin sys.M → ℂ :=
  sys.h k + sys.Gᴴ *ᵥ ((siEquivPrecoding Φ H)ᴴ *ᵥ sys.f k)

lemma siEquivChannel_def (sys : ActiveRISSystem) :
    siEquivChannel sys =
      fun Φ H k ↦ sys.h k + sys.Gᴴ *ᵥ ((siEquivPrecoding Φ H)ᴴ *ᵥ sys.f k) := by rfl

@[simp] lemma siEquivChannel_apply (sys : ActiveRISSystem)
    (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (k : Fin sys.K) :
    siEquivChannel sys Φ H k =
      sys.h k + sys.Gᴴ *ᵥ ((siEquivPrecoding Φ H)ᴴ *ᵥ sys.f k) := by rfl

/-- `siEquivChannel sys Φ H k` equals `equivChannel sys (siEquivPrecoding Φ H) k`. -/
theorem siEquivChannel_eq_equivChannel (sys : ActiveRISSystem)
    (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (k : Fin sys.K) :
    siEquivChannel sys Φ H k = equivChannel sys (siEquivPrecoding Φ H) k := by
  rw [siEquivChannel_apply, equivChannel_apply]

/-- Adjoint inner product form of `siEquivChannel`:
`h̄_kᴴ w = h_kᴴ w + f_kᴴ (I_N - Φ H)⁻¹ Φ G w`. -/
theorem star_siEquivChannel_dotProduct (sys : ActiveRISSystem)
    (Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (k : Fin sys.K) (w : Fin sys.M → ℂ) :
    star (siEquivChannel sys Φ H k) ⬝ᵥ w =
      star (sys.h k) ⬝ᵥ w + star (sys.f k) ⬝ᵥ (siEquivPrecoding Φ H *ᵥ (sys.G *ᵥ w)) := by
  rw [siEquivChannel_eq_equivChannel, star_equivChannel_dotProduct]

/-- Exact first-order Neumann/Taylor remainder identity
`(1 - A)⁻¹ - (1 + A) = A * A * (1 - A)⁻¹` whenever `1 - A` is invertible. -/
theorem taylor_inv_sub_one_add {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hunit : IsUnit (1 - A)) :
    (1 - A)⁻¹ - (1 + A) = A * A * (1 - A)⁻¹ := by
  have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmulR : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hdiff : (1 + A) * (1 - A) = 1 - A * A := by noncomm_ring
  calc
    (1 - A)⁻¹ - (1 + A) = (1 - A)⁻¹ - (1 + A) * ((1 - A) * (1 - A)⁻¹) := by
      rw [hmulR, mul_one]
    _ = (1 - A)⁻¹ - ((1 + A) * (1 - A)) * (1 - A)⁻¹ := by rw [Matrix.mul_assoc]
    _ = (1 - A)⁻¹ - (1 - A * A) * (1 - A)⁻¹ := by rw [hdiff]
    _ = (1 - A)⁻¹ - ((1 - A)⁻¹ - A * A * (1 - A)⁻¹) := by rw [sub_mul, one_mul]
    _ = A * A * (1 - A)⁻¹ := by abel

/-- Transformed per-user self-interference matrix
`H_k = diag(f_kᴴ) H (diag(f_kᴴ))⁻¹`. -/
def siMatrixHk (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (k : Fin sys.K) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  Matrix.diagonal (star (sys.f k)) * H * Matrix.diagonal (fun n ↦ (star (sys.f k n))⁻¹)

lemma siMatrixHk_def (sys : ActiveRISSystem) :
    siMatrixHk sys =
      fun H k ↦
        Matrix.diagonal (star (sys.f k)) * H *
          Matrix.diagonal (fun n ↦ (star (sys.f k n))⁻¹) := by rfl

@[simp] lemma siMatrixHk_apply (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (k : Fin sys.K) :
    siMatrixHk sys H k =
      Matrix.diagonal (star (sys.f k)) * H *
        Matrix.diagonal (fun n ↦ (star (sys.f k n))⁻¹) := by rfl

/-- Zero self-interference yields `H_k = 0`. -/
lemma siMatrixHk_zero (sys : ActiveRISSystem) (k : Fin sys.K) :
    siMatrixHk sys 0 k = 0 := by
  rw [siMatrixHk_apply, mul_zero, zero_mul]

/-- Conjugate transpose of `siMatrixHk`:
`H_kᴴ = diag(f_k)⁻¹ Hᴴ diag(f_k)`. -/
lemma siMatrixHk_conjTranspose (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (k : Fin sys.K) :
    (siMatrixHk sys H k)ᴴ =
      Matrix.diagonal (fun n ↦ (sys.f k n)⁻¹) * Hᴴ * Matrix.diagonal (sys.f k) := by
  rw [siMatrixHk_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have h1 : star (fun n ↦ (star (sys.f k n))⁻¹) = fun n ↦ (sys.f k n)⁻¹ := by
    ext n
    simp
  have h2 : star (star (sys.f k)) = sys.f k := star_star _
  rw [h1, h2]

/-- First Taylor-expansion identity: for `Φ = diag(φᴴ)`,
`f_kᴴ (I_N + Φ H) Φ G = (f_kᴴ + φᴴ diag(f_kᴴ) H) Φ G`. -/
theorem si_taylor_step_a (sys : ActiveRISSystem)
    {Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ} {k : Fin sys.K} {φ : Fin sys.N → ℂ}
    (hΦ : Φ = Matrix.diagonal (star φ)) :
    star (sys.f k) ᵥ* ((1 + Φ * H) * Φ * sys.G) =
      (star (sys.f k) + star φ ᵥ* (Matrix.diagonal (star (sys.f k)) * H)) ᵥ* (Φ * sys.G) := by
  have hcomm : star (sys.f k) ᵥ* Φ = star φ ᵥ* Matrix.diagonal (star (sys.f k)) := by
    rw [hΦ, vecMul_diagonal_comm]
  rw [Matrix.mul_assoc ((1 + Φ * H)), ← Matrix.vecMul_vecMul]
  congr 1
  rw [Matrix.vecMul_add, Matrix.vecMul_one, ← Matrix.vecMul_vecMul,
    hcomm, Matrix.vecMul_vecMul]

/-- Second Taylor-expansion identity: when `∀ n, sys.f k n ≠ 0` and `Φ = diag(φᴴ)`,
`(f_kᴴ + φᴴ diag(f_kᴴ) H) Φ G = (φᴴ + φᴴ H_k diag(φᴴ)) diag(f_kᴴ) G`. -/
theorem si_taylor_step_b (sys : ActiveRISSystem)
    {Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ} {k : Fin sys.K} {φ : Fin sys.N → ℂ}
    (hΦ : Φ = Matrix.diagonal (star φ)) (hf : ∀ n, sys.f k n ≠ 0) :
    (star (sys.f k) + star φ ᵥ* (Matrix.diagonal (star (sys.f k)) * H)) ᵥ* (Φ * sys.G) =
      (star φ + star φ ᵥ* (siMatrixHk sys H k * Matrix.diagonal (star φ))) ᵥ*
        (Matrix.diagonal (star (sys.f k)) * sys.G) := by
  have hdiag_inv :
      Matrix.diagonal (fun n ↦ (star (sys.f k n))⁻¹) * Matrix.diagonal (star (sys.f k)) = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ (star_ne_zero.mpr (hf i))
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hcomm :
      Matrix.diagonal (star φ) * Matrix.diagonal (star (sys.f k)) =
        Matrix.diagonal (star (sys.f k)) * Matrix.diagonal (star φ) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_comm]
    · simp [hij]
  have hmid :
      Matrix.diagonal (star (sys.f k)) * H * Matrix.diagonal (star φ) =
        siMatrixHk sys H k * Matrix.diagonal (star φ) * Matrix.diagonal (star (sys.f k)) := by
    calc
      Matrix.diagonal (star (sys.f k)) * H * Matrix.diagonal (star φ)
          = Matrix.diagonal (star (sys.f k)) * H * 1 * Matrix.diagonal (star φ) := by
            rw [mul_one]
      _ = Matrix.diagonal (star (sys.f k)) * H *
            (Matrix.diagonal (fun n ↦ (star (sys.f k n))⁻¹) *
              Matrix.diagonal (star (sys.f k))) * Matrix.diagonal (star φ) := by
            rw [hdiag_inv]
      _ = siMatrixHk sys H k *
            (Matrix.diagonal (star (sys.f k)) * Matrix.diagonal (star φ)) := by
            rw [siMatrixHk_apply]
            simp only [Matrix.mul_assoc]
      _ = siMatrixHk sys H k *
            (Matrix.diagonal (star φ) * Matrix.diagonal (star (sys.f k))) := by rw [hcomm]
      _ = siMatrixHk sys H k * Matrix.diagonal (star φ) * Matrix.diagonal (star (sys.f k)) := by
            rw [Matrix.mul_assoc]
  rw [hΦ, Matrix.add_vecMul, Matrix.add_vecMul]
  congr 1
  · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_diagonal_comm (star (sys.f k))]
  · calc
      star φ ᵥ* (Matrix.diagonal (star (sys.f k)) * H) ᵥ* (Matrix.diagonal (star φ) * sys.G)
          = star φ ᵥ*
              ((Matrix.diagonal (star (sys.f k)) * H * Matrix.diagonal (star φ)) * sys.G) := by
            simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]
      _ = star φ ᵥ*
            ((siMatrixHk sys H k * Matrix.diagonal (star φ) * Matrix.diagonal (star (sys.f k))) *
              sys.G) := by
            rw [hmid]
      _ = star φ ᵥ* (siMatrixHk sys H k * Matrix.diagonal (star φ)) ᵥ*
            (Matrix.diagonal (star (sys.f k)) * sys.G) := by
            simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc]

/-- Adjoint vector equivalence for the first-order Taylor expansion:
`(φᴴ + φᴴ H_k diag(φᴴ))ᴴ = φ + diag(φ) H_kᴴ φ`. -/
theorem si_taylor_equiv_precoding_vec (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (k : Fin sys.K) (φ : Fin sys.N → ℂ) :
    star (star φ + star φ ᵥ* (siMatrixHk sys H k * Matrix.diagonal (star φ))) =
      φ + Matrix.diagonal φ *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) := by
  rw [star_add, star_star, star_vecMul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, star_star, Matrix.mulVec_mulVec]

/-- Column-vector form of the first-order Taylor approximation:
when `∀ n, sys.f k n ≠ 0` and `Φ = diag(φᴴ)`,
`h_k + Gᴴ Φᴴ (I_N + Φ H)ᴴ f_k = h_k + (diag(f_kᴴ) G)ᴴ (φ + diag(φ) H_kᴴ φ)`. -/
theorem si_taylor_approx_channel (sys : ActiveRISSystem)
    {Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ} {k : Fin sys.K} {φ : Fin sys.N → ℂ}
    (hΦ : Φ = Matrix.diagonal (star φ)) (hf : ∀ n, sys.f k n ≠ 0) :
    sys.h k + sys.Gᴴ *ᵥ (Φᴴ *ᵥ ((1 + Φ * H)ᴴ *ᵥ sys.f k)) =
      sys.h k + (Matrix.diagonal (star (sys.f k)) * sys.G)ᴴ *ᵥ
        (φ + Matrix.diagonal φ *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ)) := by
  have hrow := (si_taylor_step_a sys (H := H) hΦ).trans (si_taylor_step_b sys (H := H) hΦ hf)
  have hstar := congrArg star hrow
  rw [star_vecMul, star_vecMul, star_star, si_taylor_equiv_precoding_vec,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec] at hstar
  rw [hstar]

/-- Exact channel decomposition combining `siEquivChannel`, the Neumann remainder
`taylor_inv_sub_one_add`, and the first-order Taylor expansion: when `IsUnit (1 - Φ * H)`,
`Φ = diag(φᴴ)`, and `∀ n, sys.f k n ≠ 0`, `siEquivChannel sys Φ H k` equals the first-order
approximation plus the exact remainder `Gᴴ ((Φ H)² (I_N - Φ H)⁻¹ Φ)ᴴ f_k`. -/
theorem siEquivChannel_eq_taylor_add_rem (sys : ActiveRISSystem)
    {Φ H : Matrix (Fin sys.N) (Fin sys.N) ℂ} {k : Fin sys.K} {φ : Fin sys.N → ℂ}
    (hunit : IsUnit (1 - Φ * H)) (hΦ : Φ = Matrix.diagonal (star φ))
    (hf : ∀ n, sys.f k n ≠ 0) :
    siEquivChannel sys Φ H k =
      (sys.h k + (Matrix.diagonal (star (sys.f k)) * sys.G)ᴴ *ᵥ
        (φ + Matrix.diagonal φ *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ))) +
        sys.Gᴴ *ᵥ ((((Φ * H) * (Φ * H) * (1 - Φ * H)⁻¹ * Φ))ᴴ *ᵥ sys.f k) := by
  have hinv : (1 - Φ * H)⁻¹ = (1 + Φ * H) + Φ * H * (Φ * H) * (1 - Φ * H)⁻¹ := by
    have hrem := taylor_inv_sub_one_add hunit
    calc
      (1 - Φ * H)⁻¹ = (1 + Φ * H) + ((1 - Φ * H)⁻¹ - (1 + Φ * H)) := by abel
      _ = (1 + Φ * H) + Φ * H * (Φ * H) * (1 - Φ * H)⁻¹ := by rw [hrem]
  have hprec : siEquivPrecoding Φ H =
      (1 + Φ * H) * Φ + (Φ * H * (Φ * H) * (1 - Φ * H)⁻¹ * Φ) := by
    rw [siEquivPrecoding_apply]
    nth_rw 1 [hinv]
    rw [add_mul]
  have hmain : sys.Gᴴ *ᵥ (((1 + Φ * H) * Φ)ᴴ *ᵥ sys.f k) =
      sys.Gᴴ *ᵥ (Φᴴ *ᵥ ((1 + Φ * H)ᴴ *ᵥ sys.f k)) := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
  rw [siEquivChannel_apply, hprec, Matrix.conjTranspose_add, Matrix.add_mulVec,
    Matrix.mulVec_add, hmain, ← add_assoc, si_taylor_approx_channel sys hΦ hf]

/-! ### 3. MSE Problems `P_4` and `P_5` (Eqs. (27)-(29)) -/

/-- Cost function `f(φ) = (1 / K) ∑_k ‖(φ + diag(φ) H_kᴴ φ) - ψ^{opt}‖^2` of problem `P_4`. -/
def siCostF (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ : Fin sys.N → ℂ) : ℝ :=
  (1 / (sys.K : ℝ)) *
    ∑ k : Fin sys.K, vecNormSq (φ + Matrix.diagonal φ *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt)

lemma siCostF_def (sys : ActiveRISSystem) :
    siCostF sys = fun H ψOpt φ ↦
      (1 / (sys.K : ℝ)) *
        ∑ k : Fin sys.K,
          vecNormSq (φ + Matrix.diagonal φ *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt) := by rfl

@[simp] lemma siCostF_apply (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ : Fin sys.N → ℂ) :
    siCostF sys H ψOpt φ =
      (1 / (sys.K : ℝ)) *
        ∑ k : Fin sys.K,
          vecNormSq (φ + Matrix.diagonal φ *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt) := by rfl

/-- Bilinearized MSE cost `f(φ, φ') = (1 / K) ∑_k ‖(φ + diag(φ') H_kᴴ φ) - ψ^{opt}‖^2`. -/
def siBilinCostF (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ φ' : Fin sys.N → ℂ) : ℝ :=
  (1 / (sys.K : ℝ)) *
    ∑ k : Fin sys.K, vecNormSq (φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt)

lemma siBilinCostF_def (sys : ActiveRISSystem) :
    siBilinCostF sys = fun H ψOpt φ φ' ↦
      (1 / (sys.K : ℝ)) *
        ∑ k : Fin sys.K,
          vecNormSq (φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt) := by rfl

@[simp] lemma siBilinCostF_apply (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ φ' : Fin sys.N → ℂ) :
    siBilinCostF sys H ψOpt φ φ' =
      (1 / (sys.K : ℝ)) *
        ∑ k : Fin sys.K,
          vecNormSq (φ + Matrix.diagonal φ' *ᵥ ((siMatrixHk sys H k)ᴴ *ᵥ φ) - ψOpt) := by rfl

/-- Penalized SUMT/ADMM objective `q(ζ, φ, φ') = f(φ, φ') + ζ ‖φ' - φ‖^2` of problem `P_5`. -/
def siPenalizedCostQ (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ φ' : Fin sys.N → ℂ) : ℝ :=
  siBilinCostF sys H ψOpt φ φ' + ζ * vecNormSq (φ' - φ)

lemma siPenalizedCostQ_def (sys : ActiveRISSystem) :
    siPenalizedCostQ sys =
      fun H ψOpt ζ φ φ' ↦ siBilinCostF sys H ψOpt φ φ' + ζ * vecNormSq (φ' - φ) := by rfl

@[simp] lemma siPenalizedCostQ_apply (sys : ActiveRISSystem)
    (H : Matrix (Fin sys.N) (Fin sys.N) ℂ) (ψOpt : Fin sys.N → ℂ)
    (ζ : ℝ) (φ φ' : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ φ' =
      siBilinCostF sys H ψOpt φ φ' + ζ * vecNormSq (φ' - φ) := by rfl

/-- Nonnegativity of `siCostF`. -/
theorem siCostF_nonneg (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ : Fin sys.N → ℂ) : 0 ≤ siCostF sys H ψOpt φ := by
  rw [siCostF_apply]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)

/-- Nonnegativity of `siBilinCostF`. -/
theorem siBilinCostF_nonneg (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ φ' : Fin sys.N → ℂ) : 0 ≤ siBilinCostF sys H ψOpt φ φ' := by
  rw [siBilinCostF_apply]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)

/-- Nonnegativity of `siPenalizedCostQ` when `0 ≤ ζ`. -/
theorem siPenalizedCostQ_nonneg (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) {ζ : ℝ} (hζ : 0 ≤ ζ) (φ φ' : Fin sys.N → ℂ) :
    0 ≤ siPenalizedCostQ sys H ψOpt ζ φ φ' := by
  rw [siPenalizedCostQ_apply]
  exact add_nonneg (siBilinCostF_nonneg sys H ψOpt φ φ') (mul_nonneg hζ (vecNormSq_nonneg _))

/-- Diagonal consistency `f(φ, φ) = f(φ)`. -/
theorem siBilinCostF_diag (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt φ : Fin sys.N → ℂ) :
    siBilinCostF sys H ψOpt φ φ = siCostF sys H ψOpt φ := by rfl

/-- Diagonal consistency `q(ζ, φ, φ) = f(φ)`. -/
theorem siPenalizedCostQ_diag (sys : ActiveRISSystem) (H : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (ψOpt : Fin sys.N → ℂ) (ζ : ℝ) (φ : Fin sys.N → ℂ) :
    siPenalizedCostQ sys H ψOpt ζ φ φ = siCostF sys H ψOpt φ := by
  rw [siPenalizedCostQ_apply sys H ψOpt ζ φ φ, siBilinCostF_diag sys H ψOpt φ]
  simp

/-- Ideal zero self-interference simplifies `f(φ)` to `‖φ - ψ^{opt}‖^2` when `0 < sys.K`. -/
theorem siCostF_zero_eq_vecNormSq (sys : ActiveRISSystem) (ψOpt φ : Fin sys.N → ℂ)
    (hK : 0 < sys.K) :
    siCostF sys 0 ψOpt φ = vecNormSq (φ - ψOpt) := by
  have hK0 : (sys.K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [siCostF_apply]
  simp only [siMatrixHk_zero, Matrix.conjTranspose_zero, Matrix.zero_mulVec, Matrix.mulVec_zero,
    add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp

/-- Under zero self-interference (`H = 0`), `ψ^{opt}` attains `f(ψ^{opt}) = 0`. -/
theorem siCostF_zero_self (sys : ActiveRISSystem) (ψOpt : Fin sys.N → ℂ) :
    siCostF sys 0 ψOpt ψOpt = 0 := by
  rw [siCostF_apply sys 0 ψOpt ψOpt]
  simp

/-- Under zero self-interference (`H = 0`) and `0 < sys.K`, `ψ^{opt}` is the unique global
minimizer of `P_4`, satisfying `f(φ) = 0 ↔ φ = ψ^{opt}`. -/
theorem siCostF_zero_eq_zero_iff (sys : ActiveRISSystem) (ψOpt φ : Fin sys.N → ℂ)
    (hK : 0 < sys.K) :
    siCostF sys 0 ψOpt φ = 0 ↔ φ = ψOpt := by
  rw [siCostF_zero_eq_vecNormSq sys ψOpt φ hK, vecNormSq_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext n
    have hn := sq_eq_zero_iff.mp (h n (Finset.mem_univ n))
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  · rintro rfl n _
    simp

end Papers.arxiv_2103_15154
