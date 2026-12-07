module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yampolsky, N. L. Harshman, Vanja
   Dunjko, Zaijong Hwang, Maxim Olshanii, "Quantum Chirikov criterion: Two particles in a box as
   a toy model for a quantum gas", arXiv:2104.12193 (v4), https://arxiv.org/abs/2104.12193, DOI:
   https://doi.org/10.21468/SciPostPhys.12.1.035. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12193.Model
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Sign

/-!
# Two-Stage Classical Unfolding and Trajectory Predicates

Formalization of the two-stage classical billiard unfolding from Appendix A.1–A.2 of Yampolsky,
Harshman, Dunjko, Hwang, and Olshanii (`arXiv:2104.12193v4`) under standard Lean axioms,
together with the sawtooth wave, unfolded trajectories, and Cesàro time-average predicates.

## Main declarations

- `dihedralSquareMatrix`, `TwoParticleSystem.exists_dihedral_to_triangle`,
  `classicalV_dihedral_eq`: $D_4$ square unfolding (`\eqref{V_square}`).
- `offsetMod`, `classicalVPlane`, `sign_abs_offsetMod_sub_eq_sign_sin_mul`: offset modulo plane
  unfolding and checkerboard sign factorization (`\eqref{V_plane}`).
- `sawWave`, `trajectoryPoint`, `isGreyPoint`, `HasGreyProbability`, `HasTimeAveragedSign`,
  `HasTimeAveragedV`: $2$-periodic sawtooth wave, unit-speed plane trajectories, and Cesàro
  averages.
- `hasGreyProbability_iff_hasTimeAveragedSign`, `hasTimeAveragedSign_iff_hasTimeAveragedV`,
  `hasGreyProbability_iff_hasTimeAveragedV`: equivalences relating grey-square occupation
  probability, time-averaged sign, and time-averaged perturbation potential.

## Source correspondence

- Appendix A.1 (`\eqref{V_square}`, `\eqref{V_plane}`): Stage 1–2 unfoldings and checkerboard
  sign factorization.
- Appendix A.2: trajectory parameterization and Cesàro average predicates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12193

open Real MeasureTheory intervalIntegral
open scoped Matrix

/-! ### Stage 1: $D_4$ Square Unfolding -/

private def dihedralSquareMatrixInt : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | .r 0 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0
  | .r 1 => Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  | .r 2 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => -1 | _, _ => 0
  | .r 3 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
  | .sr 0 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
  | .sr 1 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0
  | .sr 2 => Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => -1 | _, _ => 0
  | .sr 3 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0

/-- Exact $2 \times 2$ orthogonal matrix representation of the dihedral symmetry group $D_4$ of
the square $[-L, L]^2$. -/
noncomputable def dihedralSquareMatrix : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun g := (Int.castRingHom ℝ).mapMatrix (dihedralSquareMatrixInt g)
  map_one' := by rw [show dihedralSquareMatrixInt 1 = 1 from by decide, map_one]
  map_mul' g h := by
    rw [show ∀ a b, dihedralSquareMatrixInt (a * b) =
      dihedralSquareMatrixInt a * dihedralSquareMatrixInt b from by decide, map_mul]

/-- Definitional formula for `dihedralSquareMatrix` on rotations and reflections. -/
lemma dihedralSquareMatrix_def (g : DihedralGroup 4) :
    dihedralSquareMatrix g = match g with
      | .r 0 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0
      | .r 1 => Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
      | .r 2 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => -1 | _, _ => 0
      | .r 3 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
      | .sr 0 => Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
      | .sr 1 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0
      | .sr 2 => Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => -1 | _, _ => 0
      | .sr 3 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 1, 1 => 1 | _, _ => 0 := by
  rcases g with i | i <;> fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [dihedralSquareMatrix, dihedralSquareMatrixInt]

/-- Every matrix in the $D_4$ representation is orthogonal with determinant $\pm 1$. -/
theorem dihedralSquareMatrix_orth (g : DihedralGroup 4) :
    (dihedralSquareMatrix g)ᵀ * dihedralSquareMatrix g = 1 ∧
      ((dihedralSquareMatrix g).det = 1 ∨ (dihedralSquareMatrix g).det = -1) := by
  have ho : (dihedralSquareMatrixInt g)ᵀ * dihedralSquareMatrixInt g = 1 := by revert g; decide
  have hd : (dihedralSquareMatrixInt g).det = 1 ∨ (dihedralSquareMatrixInt g).det = -1 := by
    revert g; decide
  let φ := Int.castRingHom ℝ; refine ⟨?_, ?_⟩
  · change (φ.mapMatrix (dihedralSquareMatrixInt g))ᵀ *
      φ.mapMatrix (dihedralSquareMatrixInt g) = 1
    rw [show (φ.mapMatrix (dihedralSquareMatrixInt g))ᵀ =
      φ.mapMatrix (dihedralSquareMatrixInt g)ᵀ from rfl, ← map_mul, ho, map_one]
  · change (φ.mapMatrix (dihedralSquareMatrixInt g)).det = 1 ∨
      (φ.mapMatrix (dihedralSquareMatrixInt g)).det = -1
    rw [← RingHom.map_det]; rcases hd with h | h <;> simp [h]

/-- Inverse and transpose coincide for every $D_4$ matrix. -/
theorem dihedralSquareMatrix_inv_eq_transpose (g : DihedralGroup 4) :
    (dihedralSquareMatrix g)⁻¹ = (dihedralSquareMatrix g)ᵀ :=
  Matrix.inv_eq_left_inv (dihedralSquareMatrix_orth g).1

/-- Every $D_4$ matrix is invertible, with matrix inverse equal to the image of $g^{-1}$. -/
theorem dihedralSquareMatrix_inv_eq (g : DihedralGroup 4) :
    (dihedralSquareMatrix g)⁻¹ = dihedralSquareMatrix g⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

/-- Kinetic energy invariance under $\vec{p} = \hat{g}^{-1} \vec{\pi}$ for any $g \in D_4$. -/
theorem classicalH0_dihedral_inv (sys : TwoParticleSystem) (g : DihedralGroup 4) (π₁ π₂ : ℝ) :
    let p := (dihedralSquareMatrix g)⁻¹ *ᵥ ![π₁, π₂]
    sys.classicalH0 (p 0) (p 1) = sys.classicalH0 π₁ π₂ := by
  dsimp only; rw [sys.classicalH0_def, sys.classicalH0_def, dihedralSquareMatrix_inv_eq_transpose]
  rcases g with i | i <;> fin_cases i <;>
    simp only [dihedralSquareMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring

private lemma dihedral_abs_pick (ρ₁ ρ₂ : ℝ) :
    ∃ g : DihedralGroup 4, (dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]) 0 = |ρ₁| ∧
      (dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]) 1 = |ρ₂| := by
  rcases le_total 0 ρ₁ with s₁ | s₁ <;> rcases le_total 0 ρ₂ with s₂ | s₂ <;>
    [refine ⟨.r 0, ?_⟩; refine ⟨.sr 1, ?_⟩; refine ⟨.sr 3, ?_⟩; refine ⟨.r 2, ?_⟩] <;>
    · rw [dihedralSquareMatrix_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, abs_of_nonneg, abs_of_nonpos, *]

private lemma exists_dihedral_to_triangle {L ρ₁ ρ₂ : ℝ} (h₁ : |ρ₁| ≤ L) (h₂ : |ρ₂| ≤ L) :
    ∃ g : DihedralGroup 4,
      let x := dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]
      0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ L ∧
        ((|ρ₁| ≤ |ρ₂| → x 0 = |ρ₁| ∧ x 1 = |ρ₂|) ∧
         (|ρ₂| < |ρ₁| → x 0 = |ρ₂| ∧ x 1 = |ρ₁|)) := by
  obtain ⟨g, hg₀, hg₁⟩ := dihedral_abs_pick ρ₁ ρ₂
  by_cases hcmp : |ρ₁| ≤ |ρ₂|
  · exact ⟨g, by dsimp only; rw [hg₀, hg₁]; exact ⟨abs_nonneg _, hcmp, h₂,
      fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd h (not_lt.mpr hcmp)⟩⟩
  · have hlt : |ρ₂| < |ρ₁| := lt_of_not_ge hcmp
    have hm : (dihedralSquareMatrix (.sr 0 * g) *ᵥ ![ρ₁, ρ₂]) 0 = |ρ₂| ∧
        (dihedralSquareMatrix (.sr 0 * g) *ᵥ ![ρ₁, ρ₂]) 1 = |ρ₁| := by
      rw [map_mul, ← Matrix.mulVec_mulVec, dihedralSquareMatrix_def]
      generalize dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂] = v at hg₀ hg₁ ⊢
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg₀, hg₁]
    exact ⟨.sr 0 * g, by dsimp only; rw [hm.1, hm.2]; exact ⟨abs_nonneg _, hlt.le, h₁,
      fun h ↦ absurd h (not_le.mpr hlt), fun _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- Every $(\rho_1, \rho_2) \in [-L, L]^2$ maps via some $g \in D_4$ into the fundamental
triangle $0 \le x_1 \le x_2 \le L$, preserving or swapping coordinate magnitudes. -/
theorem TwoParticleSystem.exists_dihedral_to_triangle (sys : TwoParticleSystem)
    {ρ₁ ρ₂ : ℝ} (h₁ : |ρ₁| ≤ sys.boxLength) (h₂ : |ρ₂| ≤ sys.boxLength) :
    ∃ g : DihedralGroup 4,
      let x := dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]
      0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ sys.boxLength ∧
        ((|ρ₁| ≤ |ρ₂| → x 0 = |ρ₁| ∧ x 1 = |ρ₂|) ∧
         (|ρ₂| < |ρ₁| → x 0 = |ρ₂| ∧ x 1 = |ρ₁|)) :=
  arxiv_2104_12193.exists_dihedral_to_triangle h₁ h₂

/-- Unfolded square potential: whenever $g \in D_4$ maps
$(\rho_1, \rho_2)$ with $|\rho_1| \neq |\rho_2|$ into $\{0 \le x_1 \le x_2\}$ and
$\vec{p} = (\hat{g})^{-1} \vec{\pi}$, we have
$V(p_1, p_2) = -\eta^{(0)} (\pi_2^2 - \pi_1^2)\,\mathrm{sign}(|\rho_2| - |\rho_1|)$. -/
theorem classicalV_dihedral_eq (sys : TwoParticleSystem) {g : DihedralGroup 4}
    {ρ₁ ρ₂ π₁ π₂ : ℝ} (hne : |ρ₁| ≠ |ρ₂|)
    (hx₀ : 0 ≤ (dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]) 0)
    (hx₁ : (dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]) 0 ≤
      (dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]) 1) :
    let p := (dihedralSquareMatrix g)⁻¹ *ᵥ ![π₁, π₂]
    sys.classicalV (p 0) (p 1) = -sys.etaZero * (π₂ ^ 2 - π₁ ^ 2) * Real.sign (|ρ₂| - |ρ₁|) := by
  dsimp only; rw [sys.classicalV_def, dihedralSquareMatrix_inv_eq_transpose]
  have hsq_x : (dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]) 0 ^ 2 ≤
      (dihedralSquareMatrix g *ᵥ ![ρ₁, ρ₂]) 1 ^ 2 := by nlinarith
  rcases g with i | i <;> fin_cases i <;>
    simp only [dihedralSquareMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsq_x ⊢ <;>
    first
      | (rw [Real.sign_of_pos (sub_pos.mpr (lt_of_le_of_ne (sq_le_sq.mp (by linarith)) hne))];
         ring)
      | (rw [Real.sign_of_neg
          (sub_neg.mpr (lt_of_le_of_ne (sq_le_sq.mp (by linarith)) hne.symm))]; ring)

/-! ### Stage 2: Offset Modulo and Plane Unfolding -/

/-- Multiplicativity of `Real.sign`. -/
lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [*, Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg,
      mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg]

/-- Offset modulo $a \bmod_d b \equiv a - b \lfloor (a - d) / b \rfloor$. -/
noncomputable def offsetMod (a d b : ℝ) : ℝ := a - b * (⌊(a - d) / b⌋ : ℝ)

/-- Definitional formula for `offsetMod`. -/
lemma offsetMod_def (a d b : ℝ) : offsetMod a d b = a - b * (⌊(a - d) / b⌋ : ℝ) := by rfl

/-- For $b > 0$, `offsetMod a d b` lies in $[d, d + b)$. -/
theorem offsetMod_mem_Ico (a d : ℝ) {b : ℝ} (hb : 0 < b) :
    offsetMod a d b ∈ Set.Ico d (d + b) :=
  ⟨by rw [offsetMod_def]; linarith [(le_div_iff₀' hb).mp (Int.floor_le ((a - d) / b))],
   by rw [offsetMod_def]; linarith [(div_lt_iff₀' hb).mp (Int.lt_floor_add_one ((a - d) / b))]⟩

/-- Adding an integer multiple of $b$ leaves `offsetMod a d b` invariant. -/
@[simp]
theorem offsetMod_add_int_mul (a d b : ℝ) (k : ℤ) :
    offsetMod (a + (k : ℝ) * b) d b = offsetMod a d b := by
  by_cases hb : b = 0; · subst hb; simp [offsetMod_def]
  rw [offsetMod_def, offsetMod_def, show (a + (k : ℝ) * b - d) / b = (a - d) / b + k by
    field_simp; ring, Int.floor_add_intCast]; push_cast; ring

/-- On $[-L, L)$, `offsetMod x (-L) (2 * L)` reduces to $x$. -/
theorem offsetMod_eq_self_of_mem_Ico {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ico (-L) L) :
    offsetMod x (-L) (2 * L) = x := by
  rw [offsetMod_def, Int.floor_eq_zero_iff.mpr ⟨div_nonneg (by linarith [hx.1]) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [hx.2])⟩]; simp

/-- Symmetric range bound $|\mathrm{offsetMod}\,x\,(-L)\,(2L)| \le L$ for $L > 0$. -/
theorem abs_offsetMod_neg_self_le (x : ℝ) {L : ℝ} (hL : 0 < L) :
    |offsetMod x (-L) (2 * L)| ≤ L :=
  have hm := offsetMod_mem_Ico x (-L) (by positivity : 0 < 2 * L)
  abs_le.mpr ⟨hm.1, by linarith [hm.2]⟩

/-- Cosine invariance under the symmetric offset modulo:
$\cos(\pi \cdot (x \bmod_{-L} 2L) / L) = \cos(\pi x / L)$. -/
theorem cos_pi_div_eq_cos_offsetMod (x L : ℝ) :
    Real.cos (π * offsetMod x (-L) (2 * L) / L) = Real.cos (π * x / L) := by
  by_cases hL : L = 0; · subst hL; simp
  rw [offsetMod_def, show π * (x - 2 * L * (⌊(x - -L) / (2 * L)⌋ : ℝ)) / L =
    π * x / L - (⌊(x - -L) / (2 * L)⌋ : ℤ) * (2 * π) by field_simp, Real.cos_sub_int_mul_two_pi]

/-- Plane-unfolded perturbation potential:
$V(p_1, p_2, x_1, x_2) = -\eta^{(0)} (p_2^2 - p_1^2) \,
\mathrm{sign}(|x_2 \bmod_{-L} 2L| - |x_1 \bmod_{-L} 2L|)$. -/
noncomputable def classicalVPlane (sys : TwoParticleSystem) (p₁ p₂ x₁ x₂ : ℝ) : ℝ :=
  -sys.etaZero * (p₂ ^ 2 - p₁ ^ 2) *
    Real.sign (|offsetMod x₂ (-sys.boxLength) (2 * sys.boxLength)| -
      |offsetMod x₁ (-sys.boxLength) (2 * sys.boxLength)|)

/-- Definitional formula for `classicalVPlane`. -/
lemma classicalVPlane_def (sys : TwoParticleSystem) (p₁ p₂ x₁ x₂ : ℝ) :
    classicalVPlane sys p₁ p₂ x₁ x₂ = -sys.etaZero * (p₂ ^ 2 - p₁ ^ 2) *
      Real.sign (|offsetMod x₂ (-sys.boxLength) (2 * sys.boxLength)| -
        |offsetMod x₁ (-sys.boxLength) (2 * sys.boxLength)|) := by rfl

/-- Exact checkerboard sign factorization for ALL $L > 0$ and ALL $(x_1, x_2) \in \mathbb{R}^2$:
$\mathrm{sign}(|x_2 \bmod_{-L} 2L| - |x_1 \bmod_{-L} 2L|) =
\mathrm{sign}(\sin(\frac{\pi(x_1+x_2)}{2L})) \cdot
\mathrm{sign}(\sin(\frac{\pi(x_2-x_1)}{2L}))$. -/
theorem sign_abs_offsetMod_sub_eq_sign_sin_mul {L : ℝ} (hL : 0 < L) (x₁ x₂ : ℝ) :
    Real.sign (|offsetMod x₂ (-L) (2 * L)| - |offsetMod x₁ (-L) (2 * L)|) =
      Real.sign (Real.sin (π * (x₁ + x₂) / (2 * L))) *
        Real.sign (Real.sin (π * (x₂ - x₁) / (2 * L))) := by
  let ρ₁ := offsetMod x₁ (-L) (2 * L); let ρ₂ := offsetMod x₂ (-L) (2 * L)
  let θ₁ := π * |ρ₁| / L; let θ₂ := π * |ρ₂| / L
  have hθ (y : ℝ) : π * |offsetMod y (-L) (2 * L)| / L ∈ Set.Icc 0 π := ⟨by positivity,
    (div_le_iff₀ hL).mpr (mul_le_mul_of_nonneg_left (abs_offsetMod_neg_self_le y hL) pi_pos.le)⟩
  have hcos_eq (y : ℝ) :
      Real.cos (π * |offsetMod y (-L) (2 * L)| / L) = Real.cos (π * y / L) := by
    rcases abs_choice (offsetMod y (-L) (2 * L)) with h | h <;>
      simp [h, neg_div, cos_pi_div_eq_cos_offsetMod]
  have hdiff : Real.cos θ₁ - Real.cos θ₂ =
      2 * Real.sin (π * (x₁ + x₂) / (2 * L)) * Real.sin (π * (x₂ - x₁) / (2 * L)) := by
    rw [hcos_eq x₁, hcos_eq x₂, Real.cos_sub_cos,
      show (π * x₁ / L + π * x₂ / L) / 2 = π * (x₁ + x₂) / (2 * L) by ring,
      show (π * x₁ / L - π * x₂ / L) / 2 = -(π * (x₂ - x₁) / (2 * L)) by ring, Real.sin_neg]
    ring
  have hsign_eq : Real.sign (|ρ₂| - |ρ₁|) = Real.sign (Real.cos θ₁ - Real.cos θ₂) := by
    rcases lt_trichotomy |ρ₂| |ρ₁| with h | heq | h
    · have ht := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h pi_pos) hL
      rw [Real.sign_of_neg (sub_neg.mpr h),
        Real.sign_of_neg (sub_neg.mpr (Real.strictAntiOn_cos (hθ x₂) (hθ x₁) ht))]
    · simp [heq, θ₁, θ₂]
    · have ht := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h pi_pos) hL
      rw [Real.sign_of_pos (sub_pos.mpr h),
        Real.sign_of_pos (sub_pos.mpr (Real.strictAntiOn_cos (hθ x₁) (hθ x₂) ht))]
  rw [hsign_eq, hdiff, mul_assoc, real_sign_mul, Real.sign_of_pos two_pos, one_mul, real_sign_mul]

/-! ### Stage 3a: Sawtooth Wave, Trajectories, and Cesàro Time Averages -/

/-- $2$-periodic sawtooth wave $\mathrm{saw}[\xi]$ equal to $1 - 2|\xi|$ on $[-1, 1]$. -/
noncomputable def sawWave (ξ : ℝ) : ℝ := 1 - 2 * |offsetMod ξ (-1) 2|

/-- Definitional formula for `sawWave`. -/
lemma sawWave_def (ξ : ℝ) : sawWave ξ = 1 - 2 * |offsetMod ξ (-1) 2| := by rfl

/-- On $[-1, 1]$, `sawWave ξ = 1 - 2 * |ξ|`. -/
theorem sawWave_eq_of_mem_Icc {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1) 1) : sawWave ξ = 1 - 2 * |ξ| := by
  rw [sawWave_def]; rcases eq_or_lt_of_le hξ.2 with rfl | hlt
  · rw [show offsetMod 1 (-1) 2 = -1 by
      rw [offsetMod_def, show ⌊((1 : ℝ) - -1) / 2⌋ = 1 from by norm_num]; norm_num]; norm_num
  · have h := offsetMod_eq_self_of_mem_Ico zero_lt_one ⟨hξ.1, hlt⟩; norm_num at h; rw [h]

/-- Periodicity of `sawWave` with period $2$. -/
theorem sawWave_periodic : Function.Periodic sawWave 2 := fun ξ ↦ by
  have h := offsetMod_add_int_mul ξ (-1) 2 1; norm_num at h; simp [sawWave_def, h]

/-- Shift invariance of `sawWave` by integer multiples of $2$. -/
@[simp]
theorem sawWave_add_int_mul_two (ξ : ℝ) (k : ℤ) : sawWave (ξ + (k : ℝ) * 2) = sawWave ξ := by
  rw [sawWave_def, sawWave_def, offsetMod_add_int_mul]

/-- Even symmetry `sawWave (-ξ) = sawWave ξ`. -/
@[simp]
theorem sawWave_neg (ξ : ℝ) : sawWave (-ξ) = sawWave ξ := by
  let k : ℤ := ⌊(ξ - -1) / 2⌋; let r := offsetMod ξ (-1) 2
  have hm := offsetMod_mem_Ico ξ (-1) two_pos
  have hd : ξ = r + (k : ℝ) * 2 := by dsimp only [r, k]; rw [offsetMod_def]; ring
  rw [show -ξ = -r + ((-k : ℤ) : ℝ) * 2 by rw [hd]; push_cast; ring,
    sawWave_add_int_mul_two, hd, sawWave_add_int_mul_two]
  rcases eq_or_lt_of_le hm.1 with hb | hg
  · rw [show r = -1 from hb.symm]; norm_num [sawWave_eq_of_mem_Icc]
  · rw [sawWave_eq_of_mem_Icc ⟨by linarith [hm.2], by linarith⟩,
      sawWave_eq_of_mem_Icc ⟨hm.1, by linarith [hm.2]⟩, abs_neg]

/-- Half-period anti-symmetry `sawWave (ξ + 1) = -sawWave ξ`. -/
@[simp]
theorem sawWave_add_one (ξ : ℝ) : sawWave (ξ + 1) = -sawWave ξ := by
  let k : ℤ := ⌊(ξ - -1) / 2⌋; let r := offsetMod ξ (-1) 2
  have hm := offsetMod_mem_Ico ξ (-1) two_pos
  have hd : ξ = r + (k : ℝ) * 2 := by dsimp only [r, k]; rw [offsetMod_def]; ring
  rw [show ξ + 1 = r + 1 + (k : ℝ) * 2 by rw [hd]; ring, sawWave_add_int_mul_two,
    hd, sawWave_add_int_mul_two, sawWave_eq_of_mem_Icc ⟨hm.1, by linarith [hm.2]⟩]
  by_cases hr : r < 0
  · rw [sawWave_eq_of_mem_Icc ⟨by linarith [hm.1], by linarith⟩,
      abs_of_nonneg (by linarith [hm.1]), abs_of_neg hr]; ring
  · rw [show r + 1 = (r - 1) + ((1 : ℤ) : ℝ) * 2 by ring, sawWave_add_int_mul_two,
      sawWave_eq_of_mem_Icc ⟨by linarith, by linarith [hm.2]⟩,
      abs_of_nonneg (le_of_not_gt hr), abs_of_nonpos (by linarith [hm.2])]; ring

/-- Value of `sawWave` at $0$. -/
@[simp]
theorem sawWave_zero : sawWave 0 = 1 := by rw [sawWave_eq_of_mem_Icc (by norm_num)]; norm_num

/-- Value of `sawWave` at $1$. -/
@[simp]
theorem sawWave_one : sawWave 1 = -1 := by rw [sawWave_eq_of_mem_Icc (by norm_num)]; norm_num

/-- Unperturbed straight trajectory in the unfolded plane with momentum $(p_1, p_2)$ and
intercept $\mathfrak{x}_1'^{(0)} = x_0$, parameterized at unit speed in $\mathbb{R}^2$. -/
noncomputable def trajectoryPoint (p₁ p₂ x₀ t : ℝ) : ℝ × ℝ :=
  let r := Real.sqrt (p₁ ^ 2 + p₂ ^ 2)
  (x₀ * (p₂ / r) + t * (p₁ / r), x₀ * (-p₁ / r) + t * (p₂ / r))

/-- Definitional formula for `trajectoryPoint`. -/
lemma trajectoryPoint_def (p₁ p₂ x₀ t : ℝ) :
    trajectoryPoint p₁ p₂ x₀ t = let r := Real.sqrt (p₁ ^ 2 + p₂ ^ 2)
      (x₀ * (p₂ / r) + t * (p₁ / r), x₀ * (-p₁ / r) + t * (p₂ / r)) := by rfl

/-- Predicate that $(x_1, x_2)$ lies in a grey square:
$|x_1 \bmod_{-L} 2L| < |x_2 \bmod_{-L} 2L|$. -/
def isGreyPoint (L x₁ x₂ : ℝ) : Prop :=
  |offsetMod x₁ (-L) (2 * L)| < |offsetMod x₂ (-L) (2 * L)|

/-- Definitional equivalence for `isGreyPoint`. -/
lemma isGreyPoint_def (L x₁ x₂ : ℝ) :
    isGreyPoint L x₁ x₂ ↔ |offsetMod x₁ (-L) (2 * L)| < |offsetMod x₂ (-L) (2 * L)| := by rfl

/-- Cesàro time-averaged grey-square occupation probability along `trajectoryPoint p₁ p₂ x₀`. -/
noncomputable def HasGreyProbability (L p₁ p₂ x₀ P : ℝ) : Prop :=
  Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
    Set.indicator {s : ℝ | let x := trajectoryPoint p₁ p₂ x₀ s; isGreyPoint L x.1 x.2}
      (fun _ ↦ (1 : ℝ)) t) Filter.atTop (nhds P)

/-- Definitional equivalence for `HasGreyProbability`. -/
lemma hasGreyProbability_def (L p₁ p₂ x₀ P : ℝ) :
    HasGreyProbability L p₁ p₂ x₀ P ↔ Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
      Set.indicator {s : ℝ | let x := trajectoryPoint p₁ p₂ x₀ s; isGreyPoint L x.1 x.2}
        (fun _ ↦ (1 : ℝ)) t) Filter.atTop (nhds P) := by rfl

/-- Cesàro time average of $\mathrm{sign}(|x_2 \bmod_{-L} 2L| - |x_1 \bmod_{-L} 2L|)$ along
`trajectoryPoint p₁ p₂ x₀`. -/
noncomputable def HasTimeAveragedSign (L p₁ p₂ x₀ S : ℝ) : Prop :=
  Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, let x := trajectoryPoint p₁ p₂ x₀ t
    Real.sign (|offsetMod x.2 (-L) (2 * L)| - |offsetMod x.1 (-L) (2 * L)|)) Filter.atTop (nhds S)

/-- Definitional equivalence for `HasTimeAveragedSign`. -/
lemma hasTimeAveragedSign_def (L p₁ p₂ x₀ S : ℝ) :
    HasTimeAveragedSign L p₁ p₂ x₀ S ↔ Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
      let x := trajectoryPoint p₁ p₂ x₀ t; Real.sign (|offsetMod x.2 (-L) (2 * L)| -
        |offsetMod x.1 (-L) (2 * L)|)) Filter.atTop (nhds S) := by rfl

/-- Cesàro time-averaged perturbation potential along
`trajectoryPoint p₁ p₂ x₀`. -/
noncomputable def HasTimeAveragedV (sys : TwoParticleSystem) (p₁ p₂ x₀ Vbar : ℝ) : Prop :=
  Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
    let x := trajectoryPoint p₁ p₂ x₀ t; classicalVPlane sys p₁ p₂ x.1 x.2)
    Filter.atTop (nhds Vbar)

/-- Definitional equivalence for `HasTimeAveragedV`. -/
lemma hasTimeAveragedV_def (sys : TwoParticleSystem) (p₁ p₂ x₀ Vbar : ℝ) :
    HasTimeAveragedV sys p₁ p₂ x₀ Vbar ↔ Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
      let x := trajectoryPoint p₁ p₂ x₀ t; classicalVPlane sys p₁ p₂ x.1 x.2)
      Filter.atTop (nhds Vbar) := by rfl

private lemma measurable_floor_real : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable fun y ↦ by
    rw [show (Int.floor : ℝ → ℤ) ⁻¹' {⌊y⌋} = Set.Ico (⌊y⌋ : ℝ) ((⌊y⌋ : ℝ) + 1) by ext x; simp]
    exact measurableSet_Ico

/-- Measurability of `offsetMod` composed with a measurable function. -/
lemma measurable_offsetMod_comp {f : ℝ → ℝ} (hf : Measurable f) (d b : ℝ) :
    Measurable (fun t ↦ offsetMod (f t) d b) := by
  simp only [offsetMod_def]
  exact hf.sub (measurable_const.mul (measurable_from_top.comp
    (measurable_floor_real.comp ((hf.sub measurable_const).div_const b))))

/-- Measurability of `Real.sign` composed with a measurable function. -/
lemma measurable_sign_comp {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun t ↦ Real.sign (f t)) :=
  (funext fun t ↦ by rcases lt_trichotomy (f t) 0 with h | h | h <;>
    simp [h, not_lt.mpr h.le, Real.sign_of_neg, Real.sign_of_pos] :
    (fun t ↦ if 0 < f t then (1 : ℝ) else if f t < 0 then -1 else 0) = fun t ↦ Real.sign (f t)) ▸
  Measurable.ite (measurableSet_lt measurable_const hf) measurable_const
    (Measurable.ite (measurableSet_lt hf measurable_const) measurable_const measurable_const)

/-- Uniformly bounded measurable real functions are interval-integrable on every `[a, b]`. -/
lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ t, |f t| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  have hb : ∀ t, ‖f t‖ ≤ C := fun t ↦ by simpa [Real.norm_eq_abs] using hC t
  ⟨IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable.restrict C (ae_of_all _ hb),
   IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable.restrict C (ae_of_all _ hb)⟩

/-- Indicator of a measurable set with value `1` is interval-integrable on every `[a, b]`. -/
lemma intervalIntegrable_indicator_one {S : Set ℝ} (hS : MeasurableSet S) (a b : ℝ) :
    IntervalIntegrable (S.indicator fun _ ↦ (1 : ℝ)) volume a b := by
  classical
  exact intervalIntegrable_of_measurable_bounded (measurable_const.indicator hS)
    (C := 1) (fun _ ↦ by rw [Set.indicator_apply]; split_ifs <;> norm_num) a b

/-- Uniform bound `|Real.sign x| ≤ 1`. -/
lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- For `m ≠ 0`, `sin (π * (c + m * t)) ≠ 0` almost everywhere with respect to `volume`. -/
lemma ae_sin_affine_ne_zero {c m : ℝ} (hm : m ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, Real.sin (π * (c + m * t)) ≠ 0 := by
  have hsub : {t : ℝ | Real.sin (π * (c + m * t)) = 0} ⊆
      ⋃ k : ℤ, ({((k : ℝ) - c) / m} : Set ℝ) := fun t ht ↦ by
    rw [Set.mem_ofPred_eq, Real.sin_eq_zero_iff] at ht; rcases ht with ⟨k, hk⟩
    have h1 : c + m * t = (k : ℝ) := mul_left_cancel₀ pi_ne_zero (by linarith)
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_singleton_iff.mpr (by field_simp; linarith)⟩
  simpa [ae_iff] using ((Set.countable_iUnion fun k : ℤ ↦
    Set.countable_singleton (((k : ℝ) - c) / m)).mono hsub).measure_zero volume

private lemma ae_abs_offsetMod_ne {L p₁ p₂ : ℝ} (hL : 0 < L) (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (x₀ : ℝ) : ∀ᵐ t : ℝ ∂volume, let x := trajectoryPoint p₁ p₂ x₀ t
      |offsetMod x.1 (-L) (2 * L)| ≠ |offsetMod x.2 (-L) (2 * L)| := by
  let r := Real.sqrt (p₁ ^ 2 + p₂ ^ 2); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [ae_sin_affine_ne_zero (c := x₀ * (p₂ - p₁) / (2 * L * r))
      (m := (p₁ + p₂) / (2 * L * r)) (div_ne_zero (by linarith) (by positivity)),
    ae_sin_affine_ne_zero (c := x₀ * (-p₁ - p₂) / (2 * L * r)) (m := (p₂ - p₁) / (2 * L * r))
      (div_ne_zero (sub_ne_zero.mpr hp₁₂.ne') (by positivity))] with t ht₁ ht₂
  dsimp only; intro heq
  have hs := sign_abs_offsetMod_sub_eq_sign_sin_mul hL
    (trajectoryPoint p₁ p₂ x₀ t).1 (trajectoryPoint p₁ p₂ x₀ t).2
  rw [heq, sub_self, Real.sign_zero,
    show π * ((trajectoryPoint p₁ p₂ x₀ t).1 + (trajectoryPoint p₁ p₂ x₀ t).2) / (2 * L) =
      π * (x₀ * (p₂ - p₁) / (2 * L * r) + (p₁ + p₂) / (2 * L * r) * t) by
      rw [trajectoryPoint_def]; dsimp [r]; ring,
    show π * ((trajectoryPoint p₁ p₂ x₀ t).2 - (trajectoryPoint p₁ p₂ x₀ t).1) / (2 * L) =
      π * (x₀ * (-p₁ - p₂) / (2 * L * r) + (p₂ - p₁) / (2 * L * r) * t) by
      rw [trajectoryPoint_def]; dsimp [r]; ring] at hs
  rcases mul_eq_zero.mp hs.symm with h | h <;> exact absurd (Real.sign_eq_zero_iff.mp h) ‹_›

/-- Measurability of the set of times at which `trajectoryPoint p₁ p₂ x₀` lies in a grey
square. -/
lemma measurableSet_isGreyPoint_traj (L p₁ p₂ x₀ : ℝ) :
    MeasurableSet {s : ℝ | let x := trajectoryPoint p₁ p₂ x₀ s; isGreyPoint L x.1 x.2} :=
  measurableSet_lt
    (continuous_abs.measurable.comp (measurable_offsetMod_comp
      (measurable_const.add (measurable_id.mul measurable_const)) (-L) (2 * L)))
    (continuous_abs.measurable.comp (measurable_offsetMod_comp
      (measurable_const.add (measurable_id.mul measurable_const)) (-L) (2 * L)))

/-- Link between Cesàro grey-square probability and Cesàro time-averaged sign for any
$0 < L$ and $0 < p_1 < p_2$. -/
theorem hasGreyProbability_iff_hasTimeAveragedSign {L p₁ p₂ : ℝ} (hL : 0 < L)
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (x₀ P : ℝ) :
    HasGreyProbability L p₁ p₂ x₀ P ↔ HasTimeAveragedSign L p₁ p₂ x₀ (2 * P - 1) := by
  let x := trajectoryPoint p₁ p₂ x₀; let S : Set ℝ := {s : ℝ | isGreyPoint L (x s).1 (x s).2}
  have hS := measurableSet_isGreyPoint_traj L p₁ p₂ x₀
  have hevent : ∀ᶠ T : ℝ in Filter.atTop, (1 / T) * ∫ t in (0 : ℝ)..T, Real.sign
      (|offsetMod (x t).2 (-L) (2 * L)| - |offsetMod (x t).1 (-L) (2 * L)|) =
      2 * ((1 / T) * ∫ t in (0 : ℝ)..T, S.indicator (fun _ ↦ (1 : ℝ)) t) - 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hcongr : ∫ t in (0 : ℝ)..T, Real.sign (|offsetMod (x t).2 (-L) (2 * L)| -
        |offsetMod (x t).1 (-L) (2 * L)|) =
        ∫ t in (0 : ℝ)..T, (2 * S.indicator (fun _ ↦ (1 : ℝ)) t - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_abs_offsetMod_ne hL hp₁ hp₁₂ x₀] with t ht _; dsimp only at ht
      rcases lt_or_gt_of_ne ht with h | h
      · rw [Set.indicator_of_mem (h : t ∈ S), Real.sign_of_pos (sub_pos.mpr h)]; norm_num
      · rw [Set.indicator_of_notMem (not_lt.mpr h.le : t ∉ S),
          Real.sign_of_neg (sub_neg.mpr h)]; norm_num
    rw [hcongr, intervalIntegral.integral_sub
      ((intervalIntegrable_indicator_one hS 0 T).const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]; field_simp; ring
  rw [hasGreyProbability_def, hasTimeAveragedSign_def, Filter.tendsto_congr' hevent]
  exact ⟨fun h ↦ by simpa using (h.const_mul 2).sub_const 1, fun h ↦ by
    simpa [mul_add, add_sub_cancel_right] using (h.add_const (1 : ℝ)).const_mul ((2 : ℝ)⁻¹)⟩

/-- Link between Cesàro time-averaged sign and Cesàro time-averaged perturbation potential
for $0 < p_1 < p_2$. -/
theorem hasTimeAveragedSign_iff_hasTimeAveragedV (sys : TwoParticleSystem)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (x₀ S : ℝ) :
    HasTimeAveragedSign sys.boxLength p₁ p₂ x₀ S ↔
      HasTimeAveragedV sys p₁ p₂ x₀ (-sys.etaZero * (p₂ ^ 2 - p₁ ^ 2) * S) := by
  let c : ℝ := -sys.etaZero * (p₂ ^ 2 - p₁ ^ 2)
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr sys.etaZero_pos.ne') (by nlinarith)
  let avgS : ℝ → ℝ := fun T ↦ (1 / T) * ∫ t in (0 : ℝ)..T, let x := trajectoryPoint p₁ p₂ x₀ t
    Real.sign (|offsetMod x.2 (-sys.boxLength) (2 * sys.boxLength)| -
      |offsetMod x.1 (-sys.boxLength) (2 * sys.boxLength)|)
  have hfn : (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, let x := trajectoryPoint p₁ p₂ x₀ t
      classicalVPlane sys p₁ p₂ x.1 x.2) = fun T ↦ c * avgS T := by
    ext T; simp only [avgS, classicalVPlane_def, c, intervalIntegral.integral_const_mul]; ring
  rw [hasTimeAveragedSign_def, hasTimeAveragedV_def, hfn]
  change Filter.Tendsto avgS Filter.atTop (nhds S) ↔
    Filter.Tendsto (fun T ↦ c * avgS T) Filter.atTop (nhds (c * S))
  exact ⟨fun h ↦ h.const_mul c,
    fun h ↦ by simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.const_mul c⁻¹⟩

/-- Direct link between grey-square probability and time-averaged perturbation potential
$\overline{V} = -\eta^{(0)}(p_2^2 - p_1^2)(2\mathrm{Prob}_{\mathrm{grey}} - 1)$. -/
theorem hasGreyProbability_iff_hasTimeAveragedV (sys : TwoParticleSystem)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (x₀ P : ℝ) :
    HasGreyProbability sys.boxLength p₁ p₂ x₀ P ↔
      HasTimeAveragedV sys p₁ p₂ x₀ (-sys.etaZero * (p₂ ^ 2 - p₁ ^ 2) * (2 * P - 1)) :=
  (hasGreyProbability_iff_hasTimeAveragedSign sys.boxLength_pos hp₁ hp₁₂ x₀ P).trans
    (hasTimeAveragedSign_iff_hasTimeAveragedV sys hp₁ hp₁₂ x₀ (2 * P - 1))

end Papers.arxiv_2104_12193
