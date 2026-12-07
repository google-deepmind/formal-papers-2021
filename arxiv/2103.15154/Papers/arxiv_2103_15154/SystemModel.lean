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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Active vs. Passive RIS Signal and System Models

Formalizes the passive and active reconfigurable intelligent surface (RIS) reflection models,
line-of-sight element-count threshold, and the active RIS aided downlink MU-MISO system model,
SINR, sum-rate, transmit/reflect power formulas, and feasibility predicate.

## Main declarations

* `vecNormSq`, `frobNormSq`, `frobNormSq_eq_frobenius_norm_sq`
* `passiveReflectionMatrix`, `passiveRISSignal`, `remark1LoSThreshold`, `remark1_numerical_values`
* `activeReflectionMatrix`, `activeReflectVec`, `activeRISSignal`,
  `isDiag_iff_exists_diagonal_star`, `isDiag_iff_exists_activeReflectionMatrix`
* `ActiveRISSystem`, `equivChannel`, `receivedSignal`, `userInterferencePlusNoise`, `userSINR`,
  `sumRate`, `bsPower`, `risPower`, `IsFeasible`, `exists_feasible_activeRISSystem_witness`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section II-A: passive RIS reflection model Eq. (1) and Remark 1 LoS array-size threshold.
* Section II-B: active RIS reflection model Eq. (2).
* Section II-C: MU-MISO downlink received signal Eq. (3).
* Section IV-A: SINR Eq. (9) and sum-rate maximization problem `(P_o)`
  Eqs. (11a)-(11c).

## Formalization Notes

None for the signal and system model declarations in this module.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

/-! ### 1. Euclidean vector norm-squared and Frobenius norm-squared helpers -/

/-- Squared Euclidean norm `∑ i, ‖x i‖^2` on `ι → ℂ` (distinct from Pi sup-norm `‖x‖`). -/
def vecNormSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ i, ‖x i‖ ^ 2

lemma vecNormSq_def {ι : Type*} [Fintype ι] :
    vecNormSq (ι := ι) = fun x ↦ ∑ i, ‖x i‖ ^ 2 := by rfl

@[simp, grind =] lemma vecNormSq_apply {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    vecNormSq x = ∑ i, ‖x i‖ ^ 2 := by rfl

lemma vecNormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma vecNormSq_eq_re_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    vecNormSq x = (star x ⬝ᵥ x).re := by
  simp only [vecNormSq_apply, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Squared Frobenius norm `∑ i, ∑ j, ‖A i j‖^2` on `Matrix m n ℂ`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma frobNormSq_def {m n : Type*} [Fintype m] [Fintype n] :
    frobNormSq (m := m) (n := n) = fun A ↦ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by rfl

@[simp, grind =] lemma frobNormSq_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobNormSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by rfl

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
lemma frobNormSq_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobNormSq A = ‖A‖ ^ 2 := by
  rw [frobNormSq_apply, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Complex.normSq_eq_norm_sq]

lemma frobNormSq_diagonal {N : ℕ} (d : Fin N → ℂ) :
    frobNormSq (Matrix.diagonal d) = vecNormSq d := by
  rw [frobNormSq_apply, vecNormSq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### 2. Passive and active RIS reflection models -/

/-- Passive RIS diagonal reflection matrix `Θ = diag(e^{j θ₁}, ..., e^{j θ_N})`. -/
def passiveReflectionMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * θ n)

lemma passiveReflectionMatrix_def {N : ℕ} :
    passiveReflectionMatrix (N := N) =
      fun θ ↦ Matrix.diagonal fun n ↦ Complex.exp (Complex.I * θ n) := by rfl

@[simp] lemma passiveReflectionMatrix_apply {N : ℕ} (θ : Fin N → ℝ) :
    passiveReflectionMatrix θ = Matrix.diagonal fun n ↦ Complex.exp (Complex.I * θ n) := by rfl

lemma passiveReflectionMatrix_conjTranspose_mul_self {N : ℕ} (θ : Fin N → ℝ) :
    (passiveReflectionMatrix θ)ᴴ * passiveReflectionMatrix θ = 1 := by
  ext i j
  rw [passiveReflectionMatrix_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hmul :
        (starRingEnd ℂ) (Complex.exp (Complex.I * (θ i : ℂ))) *
          Complex.exp (Complex.I * (θ i : ℂ)) = 1 := by
      rw [← Complex.exp_conj]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp [hmul]
  · simp [hij]

/-- Reflected signal `y = Θ x` of a passive RIS. -/
def passiveRISSignal {N : ℕ} (θ : Fin N → ℝ) (x : Fin N → ℂ) : Fin N → ℂ :=
  passiveReflectionMatrix θ *ᵥ x

lemma passiveRISSignal_def {N : ℕ} :
    passiveRISSignal (N := N) = fun θ x ↦ passiveReflectionMatrix θ *ᵥ x := by rfl

@[simp] lemma passiveRISSignal_apply {N : ℕ} (θ : Fin N → ℝ) (x : Fin N → ℂ) :
    passiveRISSignal θ x = passiveReflectionMatrix θ *ᵥ x := by rfl

/-- Line-of-sight element-count threshold `N = 4 d_t d_r / (d λ)` equating reflected and
direct link gains. -/
def remark1LoSThreshold (d dt dr lam : ℝ) : ℝ :=
  4 * dt * dr / (d * lam)

lemma remark1LoSThreshold_def :
    remark1LoSThreshold = fun d dt dr lam ↦ 4 * dt * dr / (d * lam) := by rfl

@[simp] lemma remark1LoSThreshold_apply (d dt dr lam : ℝ) :
    remark1LoSThreshold d dt dr lam = 4 * dt * dr / (d * lam) := by rfl

/-- Numerical bounds on `remark1LoSThreshold` (`d = 200`, `d_t = d_r = 110`) at 5, 10, and
28 GHz. -/
theorem remark1_numerical_values :
    (4033 : ℝ) < remark1LoSThreshold 200 110 110 (3e8 / 5e9) ∧
      remark1LoSThreshold 200 110 110 (3e8 / 5e9) ≤ 4034 ∧
    (8066 : ℝ) < remark1LoSThreshold 200 110 110 (3e8 / 10e9) ∧
      remark1LoSThreshold 200 110 110 (3e8 / 10e9) ≤ 8067 ∧
    (22586 : ℝ) < remark1LoSThreshold 200 110 110 (3e8 / 28e9) ∧
      remark1LoSThreshold 200 110 110 (3e8 / 28e9) ≤ 22587 := by
  simp only [remark1LoSThreshold_apply]
  norm_num

/-- Active RIS diagonal reflection matrix `Ψ = diag(p₁ e^{j θ₁}, ..., p_N e^{j θ_N})`. -/
def activeReflectionMatrix {N : ℕ} (p θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ (p n : ℂ) * Complex.exp (Complex.I * θ n)

lemma activeReflectionMatrix_def {N : ℕ} :
    activeReflectionMatrix (N := N) =
      fun p θ ↦ Matrix.diagonal fun n ↦ (p n : ℂ) * Complex.exp (Complex.I * θ n) := by rfl

@[simp] lemma activeReflectionMatrix_apply {N : ℕ} (p θ : Fin N → ℝ) :
    activeReflectionMatrix p θ =
      Matrix.diagonal fun n ↦ (p n : ℂ) * Complex.exp (Complex.I * θ n) := by rfl

/-- Vectorized active RIS precoding vector `ψ = [p₁ e^{j θ₁}, ..., p_N e^{j θ_N}]ᴴ`, so
`diag(ψᴴ) = Ψ`. -/
def activeReflectVec {N : ℕ} (p θ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ (p n : ℂ) * Complex.exp (-Complex.I * θ n)

lemma activeReflectVec_def {N : ℕ} :
    activeReflectVec (N := N) =
      fun p θ n ↦ (p n : ℂ) * Complex.exp (-Complex.I * θ n) := by rfl

@[simp] lemma activeReflectVec_apply {N : ℕ} (p θ : Fin N → ℝ) (n : Fin N) :
    activeReflectVec p θ n = (p n : ℂ) * Complex.exp (-Complex.I * θ n) := by rfl

lemma diagonal_star_activeReflectVec {N : ℕ} (p θ : Fin N → ℝ) :
    Matrix.diagonal (star (activeReflectVec p θ)) = activeReflectionMatrix p θ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hconj : star ((p i : ℂ) * Complex.exp (-Complex.I * (θ i : ℂ))) =
        (p i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)) := by
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, activeReflectVec_apply,
      activeReflectionMatrix_apply]
    exact hconj
  · simp [activeReflectionMatrix_apply, Matrix.diagonal_apply_ne _ hij]

/-- A complex `N × N` matrix is diagonal iff it equals `diag(ψᴴ)` for some `ψ : Fin N → ℂ`. -/
lemma isDiag_iff_exists_diagonal_star {N : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    Ψ.IsDiag ↔ ∃ ψ : Fin N → ℂ, Ψ = Matrix.diagonal (star ψ) := by
  constructor
  · intro h
    refine ⟨star Ψ.diag, ?_⟩
    rw [star_star]
    exact h.diagonal_diag.symm
  · rintro ⟨ψ, rfl⟩
    exact Matrix.isDiag_diagonal _

/-- A complex `N × N` matrix is diagonal iff it is an `activeReflectionMatrix p θ` with
nonnegative gains `∀ n, 0 ≤ p n` as in `(P_o)` (Eq. (2)). -/
lemma isDiag_iff_exists_activeReflectionMatrix {N : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    Ψ.IsDiag ↔ ∃ p θ : Fin N → ℝ, (∀ n, 0 ≤ p n) ∧ Ψ = activeReflectionMatrix p θ := by
  constructor
  · intro h
    refine ⟨fun n ↦ ‖Ψ n n‖, fun n ↦ Complex.arg (Ψ n n), fun _ ↦ norm_nonneg _, ?_⟩
    rw [← h.diagonal_diag]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, activeReflectionMatrix_apply]
      rw [mul_comm Complex.I]
      exact (Complex.norm_mul_exp_arg_mul_I (Ψ i i)).symm
    · simp [activeReflectionMatrix_apply, Matrix.diagonal_apply_ne _ hij]
  · rintro ⟨p, θ, _, rfl⟩
    rw [activeReflectionMatrix_apply]
    exact Matrix.isDiag_diagonal _

/-- Reflected and amplified active RIS signal `y = Ψ x + Ψ v + n_s`. -/
def activeRISSignal {N : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℂ)
    (x v ns : Fin N → ℂ) : Fin N → ℂ :=
  Ψ *ᵥ x + Ψ *ᵥ v + ns

lemma activeRISSignal_def {N : ℕ} :
    activeRISSignal (N := N) = fun Ψ x v ns ↦ Ψ *ᵥ x + Ψ *ᵥ v + ns := by rfl

@[simp] lemma activeRISSignal_apply {N : ℕ} (Ψ : Matrix (Fin N) (Fin N) ℂ)
    (x v ns : Fin N → ℂ) :
    activeRISSignal Ψ x v ns = Ψ *ᵥ x + Ψ *ᵥ v + ns := by rfl

/-! ### 3. Active RIS aided MU-MISO system model and power budgets -/

/-- Downlink MU-MISO system aided by an active RIS. -/
structure ActiveRISSystem where
  /-- Number of base-station antennas `M`. -/
  M : ℕ
  /-- Number of active RIS reflecting elements `N`. -/
  N : ℕ
  /-- Number of single-antenna downlink users `K`. -/
  K : ℕ
  /-- BS-to-RIS channel matrix `G ∈ ℂ^{N × M}`. -/
  G : Matrix (Fin N) (Fin M) ℂ
  /-- Direct BS-to-user channel vectors `h_k ∈ ℂ^M`. -/
  h : Fin K → Fin M → ℂ
  /-- RIS-to-user channel vectors `f_k ∈ ℂ^N`. -/
  f : Fin K → Fin N → ℂ
  /-- Receiver AWGN variance `σ^2 > 0` at each user. -/
  σsq : ℝ
  /-- Active RIS dynamic thermal noise variance `σ_v^2 > 0` per element. -/
  σvsq : ℝ
  /-- Maximum BS transmit power budget `P_BS^max > 0`. -/
  pBsMax : ℝ
  /-- Maximum active RIS reflect power budget `P_A^max > 0`. -/
  pAMax : ℝ
  /-- Positivity of receiver AWGN variance `σ^2`. -/
  hσsq : 0 < σsq
  /-- Positivity of active RIS dynamic noise variance `σ_v^2`. -/
  hσvsq : 0 < σvsq
  /-- Positivity of BS transmit power budget `P_BS^max`. -/
  hP_bs : 0 < pBsMax
  /-- Positivity of active RIS reflect power budget `P_A^max`. -/
  hP_a : 0 < pAMax

/-- Equivalent channel column vector `h̄_k = h_k + Gᴴ Ψᴴ f_k` so
`h̄_kᴴ w = h_kᴴ w + f_kᴴ Ψ G w`. -/
def equivChannel (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (k : Fin sys.K) : Fin sys.M → ℂ :=
  sys.h k + sys.Gᴴ *ᵥ (Ψᴴ *ᵥ sys.f k)

lemma equivChannel_def (sys : ActiveRISSystem) :
    equivChannel sys = fun Ψ k ↦ sys.h k + sys.Gᴴ *ᵥ (Ψᴴ *ᵥ sys.f k) := by rfl

@[simp] lemma equivChannel_apply (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (k : Fin sys.K) :
    equivChannel sys Ψ k = sys.h k + sys.Gᴴ *ᵥ (Ψᴴ *ᵥ sys.f k) := by rfl

/-- Adjoint inner product identity `h̄_kᴴ w = h_kᴴ w + f_kᴴ (Ψ (G w))`. -/
theorem star_equivChannel_dotProduct (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (k : Fin sys.K) (w : Fin sys.M → ℂ) :
    star (equivChannel sys Ψ k) ⬝ᵥ w =
      star (sys.h k) ⬝ᵥ w + star (sys.f k) ⬝ᵥ (Ψ *ᵥ (sys.G *ᵥ w)) := by
  rw [equivChannel_apply, star_add, add_dotProduct]
  congr 1
  have h1 : star (sys.Gᴴ *ᵥ (Ψᴴ *ᵥ sys.f k)) ⬝ᵥ w =
      ((star (Ψᴴ *ᵥ sys.f k)) ᵥ* sys.G) ⬝ᵥ w := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have h2 : star (Ψᴴ *ᵥ sys.f k) = star (sys.f k) ᵥ* Ψ := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]

/-- Received signal `r_k` at user `k` in the active RIS aided MU-MISO system. -/
def receivedSignal (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (s : Fin sys.K → ℂ)
    (v : Fin sys.N → ℂ) (z : Fin sys.K → ℂ) (k : Fin sys.K) : ℂ :=
  star (equivChannel sys Ψ k) ⬝ᵥ (∑ j, s j • w j) +
    star (sys.f k) ⬝ᵥ (Ψ *ᵥ v) + z k

lemma receivedSignal_def (sys : ActiveRISSystem) :
    receivedSignal sys =
      fun Ψ w s v z k ↦
        star (equivChannel sys Ψ k) ⬝ᵥ (∑ j, s j • w j) +
          star (sys.f k) ⬝ᵥ (Ψ *ᵥ v) + z k := by rfl

@[simp] lemma receivedSignal_apply (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (s : Fin sys.K → ℂ) (v : Fin sys.N → ℂ) (z : Fin sys.K → ℂ) (k : Fin sys.K) :
    receivedSignal sys Ψ w s v z k =
      star (equivChannel sys Ψ k) ⬝ᵥ (∑ j, s j • w j) +
        star (sys.f k) ⬝ᵥ (Ψ *ᵥ v) + z k := by rfl

/-- Interference-plus-noise denominator for user `k` in the MU-MISO SINR expression. -/
def userInterferencePlusNoise (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (k : Fin sys.K) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
    vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq

lemma userInterferencePlusNoise_def (sys : ActiveRISSystem) :
    userInterferencePlusNoise sys =
      fun Ψ w k ↦
        ∑ j ∈ Finset.univ.erase k, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
          vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq := by rfl

@[simp] lemma userInterferencePlusNoise_apply (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (k : Fin sys.K) :
    userInterferencePlusNoise sys Ψ w k =
      ∑ j ∈ Finset.univ.erase k, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 +
        vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq + sys.σsq := by rfl

lemma userInterferencePlusNoise_pos (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (k : Fin sys.K) : 0 < userInterferencePlusNoise sys Ψ w k := by
  rw [userInterferencePlusNoise_apply]
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase k, ‖star (equivChannel sys Ψ k) ⬝ᵥ w j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ vecNormSq (Ψᴴ *ᵥ sys.f k) * sys.σvsq :=
    mul_nonneg (vecNormSq_nonneg _) sys.hσvsq.le
  linarith [sys.hσsq]

/-- Achievable SINR `γ_k` at user `k`. -/
def userSINR (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (k : Fin sys.K) : ℝ :=
  ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 / userInterferencePlusNoise sys Ψ w k

lemma userSINR_def (sys : ActiveRISSystem) :
    userSINR sys =
      fun Ψ w k ↦
        ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 /
          userInterferencePlusNoise sys Ψ w k := by rfl

@[simp] lemma userSINR_apply (sys : ActiveRISSystem)
    (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (k : Fin sys.K) :
    userSINR sys Ψ w k =
      ‖star (equivChannel sys Ψ k) ⬝ᵥ w k‖ ^ 2 /
        userInterferencePlusNoise sys Ψ w k := by rfl

lemma userSINR_nonneg (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) (k : Fin sys.K) : 0 ≤ userSINR sys Ψ w k := by
  rw [userSINR_apply]
  exact div_nonneg (sq_nonneg _) (userInterferencePlusNoise_pos sys Ψ w k).le

/-- System sum-rate `R_sum(w, Ψ) = ∑ k, log₂ (1 + γ_k)` in bps/Hz. -/
def sumRate (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) : ℝ :=
  ∑ k, Real.logb 2 (1 + userSINR sys Ψ w k)

lemma sumRate_def (sys : ActiveRISSystem) :
    sumRate sys = fun Ψ w ↦ ∑ k, Real.logb 2 (1 + userSINR sys Ψ w k) := by rfl

@[simp] lemma sumRate_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) :
    sumRate sys Ψ w = ∑ k, Real.logb 2 (1 + userSINR sys Ψ w k) := by rfl

/-- BS transmit power `P_BS = ∑ k, ‖w_k‖^2`. -/
def bsPower (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) : ℝ :=
  ∑ k, vecNormSq (w k)

lemma bsPower_def (sys : ActiveRISSystem) :
    bsPower sys = fun w ↦ ∑ k, vecNormSq (w k) := by rfl

@[simp] lemma bsPower_apply (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) :
    bsPower sys w = ∑ k, vecNormSq (w k) := by rfl

/-- Active RIS reflect power `P_A = ∑ k, ‖Ψ G w_k‖^2 + ‖Ψ‖_F^2 σ_v^2`. -/
def risPower (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) : ℝ :=
  ∑ k, vecNormSq (Ψ *ᵥ (sys.G *ᵥ w k)) + frobNormSq Ψ * sys.σvsq

lemma risPower_def (sys : ActiveRISSystem) :
    risPower sys =
      fun Ψ w ↦ ∑ k, vecNormSq (Ψ *ᵥ (sys.G *ᵥ w k)) + frobNormSq Ψ * sys.σvsq := by rfl

@[simp] lemma risPower_apply (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) :
    risPower sys Ψ w =
      ∑ k, vecNormSq (Ψ *ᵥ (sys.G *ᵥ w k)) + frobNormSq Ψ * sys.σvsq := by rfl

/-- Power-budget feasibility predicate `(C₁)–(C₂)` combining the BS transmit power constraint
(`bsPower ≤ pBsMax`) and the active RIS reflect power constraint (`risPower ≤ pAMax`). It
applies both to ideal diagonal active RIS reflection matrices (`Ψ.IsDiag` / `diag(ψᴴ)` in
`(P_o)–(P_3)`) and to non-diagonal steady-state matrices `(I_N - Φ H)⁻¹ Φ` under self-interference
in Section V. -/
def IsFeasible (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) : Prop :=
  bsPower sys w ≤ sys.pBsMax ∧ risPower sys Ψ w ≤ sys.pAMax

lemma isFeasible_def (sys : ActiveRISSystem) :
    IsFeasible sys =
      fun Ψ w ↦ bsPower sys w ≤ sys.pBsMax ∧ risPower sys Ψ w ≤ sys.pAMax := by rfl

lemma isFeasible_iff (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
    (w : Fin sys.K → Fin sys.M → ℂ) :
    IsFeasible sys Ψ w ↔ bsPower sys w ≤ sys.pBsMax ∧ risPower sys Ψ w ≤ sys.pAMax := by
  rfl

/-- Non-vacuous feasible witness instantiating `ActiveRISSystem` on `M = N = K = 2`. -/
theorem exists_feasible_activeRISSystem_witness :
    ∃ (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
      (w : Fin sys.K → Fin sys.M → ℂ),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧ IsFeasible sys Ψ w ∧ 0 < sumRate sys Ψ w := by
  let sys : ActiveRISSystem :=
    { M := 2
      N := 2
      K := 2
      G := 1
      h := fun k ↦ if k = 0 then ![1, 0] else ![0, 1]
      f := fun k ↦ if k = 0 then ![1, 0] else ![0, 1]
      σsq := 1
      σvsq := 1
      pBsMax := 2
      pAMax := 4
      hσsq := one_pos
      hσvsq := one_pos
      hP_bs := two_pos
      hP_a := by norm_num }
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ := activeReflectionMatrix ![1, 1] ![0, 0]
  let w : Fin 2 → Fin 2 → ℂ := fun k ↦ if k = 0 then ![1, 0] else ![0, 1]
  have hΨ : Ψ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ψ, activeReflectionMatrix_apply]
  refine ⟨sys, Ψ, w, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · simp only [sys, w, bsPower_apply, vecNormSq_apply, Fin.sum_univ_two]
    norm_num
  · simp only [sys, w, hΨ, risPower_apply, Matrix.one_mulVec, frobNormSq_apply,
      vecNormSq_apply, Fin.sum_univ_two]
    norm_num
  · have hsum_erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have hsum_erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    have hsinr0 : userSINR sys Ψ w 0 = 2 := by
      simp only [sys, w, hΨ, userSINR_apply, equivChannel_apply,
        userInterferencePlusNoise_apply, Matrix.conjTranspose_one, Matrix.one_mulVec,
        dotProduct, vecNormSq_apply, Fin.sum_univ_two, hsum_erase0]
      norm_num
    have hsinr1 : userSINR sys Ψ w 1 = 2 := by
      simp only [sys, w, hΨ, userSINR_apply, equivChannel_apply,
        userInterferencePlusNoise_apply, Matrix.conjTranspose_one, Matrix.one_mulVec,
        dotProduct, vecNormSq_apply, Fin.sum_univ_two, hsum_erase1]
      norm_num
    rw [sumRate_apply, Fin.sum_univ_two, hsinr0, hsinr1]
    have hlog : 0 < Real.logb 2 (1 + 2) := by
      rw [Real.logb_pos_iff one_lt_two (by norm_num)]
      norm_num
    linarith

end Papers.arxiv_2103_15154
