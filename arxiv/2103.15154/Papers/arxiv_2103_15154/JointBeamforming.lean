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

public import Papers.arxiv_2103_15154.BeamformingSubproblem
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Active RIS Reflect Precoding Subproblem `(P_3)` and Joint Algorithm 1 Cycle

Formalizes Section IV-B.4 and the Algorithm 1 one-cycle ascent guarantee of the active RIS joint
beamforming and reflect precoding scheme:
1. vectorized QCQP `(P_3)` for `Ψ = diag(ψ^H)` (`p3VecUpsilon`, `p3MatOmega`, `p3MatPi`,
   `p3SystemMatrix`, `p3OptPsi`), including PSD/PD guarantees and KKT global optimality;
2. one-cycle alternating ascent (`algorithm1_cycle_monotone`, Eq. (33)) combining `rhoUpdateSharp`,
   `varpiUpdate`, `(P_2)`, and `(P_3)`;
3. joint non-degenerate `M = N = K = 2` KKT witness (`exists_p2_p3_kkt_feasible_witness`).

## Main declarations

* `p3VecUpsilon`, `p3MatOmega`, `p3MatPi`, `p3SystemMatrix`, `p3OptPsi`
* `p3MatOmega_posSemidef`, `p3MatPi_posDef`, `risPower_diagonal_eq_re_dotProduct`,
  `fpSumRate_diagonal_eq_p3Obj_add`
* `p3SystemMatrix_posDef`, `p3SystemMatrix_mulVec_p3OptPsi`, `p3_kkt_optimal`,
  `p3OptPsi_kkt_optimal`
* `algorithm1_cycle_monotone`, `exists_p2_p3_kkt_feasible_witness`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Section IV-B.4: equivalent channel Eq. (19), RIS QCQP `(P_3)`
  Eq. (20), matrices Eqs. (21a)-(21c), and closed-form update Eq. (22).
* Section VI-A: one-cycle monotonic ascent chain Eq. (33).

## Formalization Notes

See `FractionalReformulation.lean` and `BeamformingSubproblem.lean` for Eq. (14) and Eq. (16a).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

private lemma real_smul_matrix {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

private lemma re_dotProduct_vecMulVec_self_star {m : ℕ} (a x : Fin m → ℂ) :
    (star x ⬝ᵥ (Matrix.vecMulVec a (star a) *ᵥ x)).re = ‖star a ⬝ᵥ x‖ ^ 2 := by
  have hmv : Matrix.vecMulVec a (star a) *ᵥ x = (star a ⬝ᵥ x) • a := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdp : star x ⬝ᵥ ((star a ⬝ᵥ x) • a) = (star a ⬝ᵥ x) * (star x ⬝ᵥ a) := by
    rw [dotProduct_smul, smul_eq_mul]
  have hconj : star x ⬝ᵥ a = star (star a ⬝ᵥ x) := by rw [Matrix.star_dotProduct]
  rw [hmv, hdp, hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Linear-term vector `υ` in subproblem `(P_3)`. -/
def p3VecUpsilon (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) : Fin sys.N → ℂ :=
  ∑ k, (Real.sqrt (1 + rho k) : ℂ) •
      (Matrix.diagonal (star (varpi k) • star (sys.f k)) *ᵥ (sys.G *ᵥ w k)) -
    ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
      (Matrix.diagonal (star (sys.f k)) *ᵥ
        (sys.G *ᵥ ((∑ j, Matrix.vecMulVec (w j) (star (w j))) *ᵥ sys.h k)))

lemma p3VecUpsilon_def (sys : ActiveRISSystem) :
    p3VecUpsilon sys =
      fun w rho varpi ↦
        ∑ k, (Real.sqrt (1 + rho k) : ℂ) •
            (Matrix.diagonal (star (varpi k) • star (sys.f k)) *ᵥ (sys.G *ᵥ w k)) -
          ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
            (Matrix.diagonal (star (sys.f k)) *ᵥ
              (sys.G *ᵥ ((∑ j, Matrix.vecMulVec (w j) (star (w j))) *ᵥ sys.h k))) := by rfl

@[simp] lemma p3VecUpsilon_apply (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    p3VecUpsilon sys w rho varpi =
      ∑ k, (Real.sqrt (1 + rho k) : ℂ) •
          (Matrix.diagonal (star (varpi k) • star (sys.f k)) *ᵥ (sys.G *ᵥ w k)) -
        ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
          (Matrix.diagonal (star (sys.f k)) *ᵥ
            (sys.G *ᵥ ((∑ j, Matrix.vecMulVec (w j) (star (w j))) *ᵥ sys.h k))) := by rfl

/-- Quadratic objective matrix `Ω` in subproblem `(P_3)`. -/
def p3MatOmega (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  ∑ k, ((‖varpi k‖ ^ 2 * sys.σvsq : ℝ) : ℂ) •
      (Matrix.diagonal (star (sys.f k)) * Matrix.diagonal (sys.f k)) +
    ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
      ∑ j, Matrix.diagonal (star (sys.f k)) * sys.G *
        Matrix.vecMulVec (w j) (star (w j)) * sys.Gᴴ * Matrix.diagonal (sys.f k)

lemma p3MatOmega_def (sys : ActiveRISSystem) :
    p3MatOmega sys =
      fun w varpi ↦
        ∑ k, ((‖varpi k‖ ^ 2 * sys.σvsq : ℝ) : ℂ) •
            (Matrix.diagonal (star (sys.f k)) * Matrix.diagonal (sys.f k)) +
          ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
            ∑ j, Matrix.diagonal (star (sys.f k)) * sys.G *
              Matrix.vecMulVec (w j) (star (w j)) * sys.Gᴴ * Matrix.diagonal (sys.f k) := by
  rfl

@[simp] lemma p3MatOmega_apply (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) :
    p3MatOmega sys w varpi =
      ∑ k, ((‖varpi k‖ ^ 2 * sys.σvsq : ℝ) : ℂ) •
          (Matrix.diagonal (star (sys.f k)) * Matrix.diagonal (sys.f k)) +
        ∑ k, ((‖varpi k‖ ^ 2 : ℝ) : ℂ) •
          ∑ j, Matrix.diagonal (star (sys.f k)) * sys.G *
            Matrix.vecMulVec (w j) (star (w j)) * sys.Gᴴ * Matrix.diagonal (sys.f k) := by rfl

/-- Active RIS power constraint matrix `Π = ∑_k diag(G w_k) (diag(G w_k))^H + σ_v^2 I_N`
in subproblem `(P_3)`. -/
def p3MatPi (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) :
    Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  ∑ k, Matrix.diagonal (sys.G *ᵥ w k) * (Matrix.diagonal (sys.G *ᵥ w k))ᴴ +
    (sys.σvsq : ℂ) • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ)

lemma p3MatPi_def (sys : ActiveRISSystem) :
    p3MatPi sys =
      fun w ↦
        ∑ k, Matrix.diagonal (sys.G *ᵥ w k) * (Matrix.diagonal (sys.G *ᵥ w k))ᴴ +
          (sys.σvsq : ℂ) • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) := by rfl

@[simp] lemma p3MatPi_apply (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) :
    p3MatPi sys w =
      ∑ k, Matrix.diagonal (sys.G *ᵥ w k) * (Matrix.diagonal (sys.G *ᵥ w k))ᴴ +
        (sys.σvsq : ℂ) • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) := by rfl

/-- KKT system matrix `Ω + μ Π` for subproblem `(P_3)`. -/
def p3SystemMatrix (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) (mu : ℝ) : Matrix (Fin sys.N) (Fin sys.N) ℂ :=
  p3MatOmega sys w varpi + (mu : ℂ) • p3MatPi sys w

lemma p3SystemMatrix_def (sys : ActiveRISSystem) :
    p3SystemMatrix sys =
      fun w varpi (mu : ℝ) ↦ p3MatOmega sys w varpi + (mu : ℂ) • p3MatPi sys w := by rfl

@[simp] lemma p3SystemMatrix_apply (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) (mu : ℝ) :
    p3SystemMatrix sys w varpi mu = p3MatOmega sys w varpi + (mu : ℂ) • p3MatPi sys w := by rfl

/-- Closed-form RIS precoding vector update `ψ^opt = (Ω + μ Π)^{-1} υ`. -/
def p3OptPsi (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) (mu : ℝ) : Fin sys.N → ℂ :=
  (p3SystemMatrix sys w varpi mu)⁻¹ *ᵥ p3VecUpsilon sys w rho varpi

lemma p3OptPsi_def (sys : ActiveRISSystem) :
    p3OptPsi sys =
      fun w rho varpi mu ↦ (p3SystemMatrix sys w varpi mu)⁻¹ *ᵥ p3VecUpsilon sys w rho varpi := by
  rfl

@[simp] lemma p3OptPsi_apply (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) (mu : ℝ) :
    p3OptPsi sys w rho varpi mu =
      (p3SystemMatrix sys w varpi mu)⁻¹ *ᵥ p3VecUpsilon sys w rho varpi := by rfl

/-- `p3MatOmega` is Hermitian positive semidefinite. -/
theorem p3MatOmega_posSemidef (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) : (p3MatOmega sys w varpi).PosSemidef := by
  rw [p3MatOmega_apply]
  refine (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_).add
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_)
  · have hdiag : (Matrix.diagonal (star (sys.f k)) * Matrix.diagonal (sys.f k)).PosSemidef := by
      rw [← Matrix.diagonal_conjTranspose]
      exact Matrix.posSemidef_conjTranspose_mul_self (Matrix.diagonal (sys.f k))
    rw [real_smul_matrix]
    exact hdiag.smul (mul_nonneg (sq_nonneg _) sys.hσvsq.le)
  · have hsum : (∑ j, Matrix.diagonal (star (sys.f k)) * sys.G *
        Matrix.vecMulVec (w j) (star (w j)) * sys.Gᴴ * Matrix.diagonal (sys.f k)).PosSemidef := by
      refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
      set B : Matrix (Fin sys.N) (Fin sys.M) ℂ := Matrix.diagonal (star (sys.f k)) * sys.G
      have hBconj : Bᴴ = sys.Gᴴ * Matrix.diagonal (sys.f k) := by
        dsimp [B]
        rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, star_star]
      have hconj :
          Matrix.diagonal (star (sys.f k)) * sys.G * Matrix.vecMulVec (w j) (star (w j)) *
              sys.Gᴴ * Matrix.diagonal (sys.f k) =
            B * Matrix.vecMulVec (w j) (star (w j)) * Bᴴ := by
        rw [hBconj]
        simp only [B, Matrix.mul_assoc]
      rw [hconj]
      exact (Matrix.posSemidef_vecMulVec_self_star (w j)).mul_mul_conjTranspose_same B
    rw [real_smul_matrix]
    exact hsum.smul (sq_nonneg ‖varpi k‖)

/-- `p3MatPi` is strictly positive definite because `0 < sys.σvsq`. -/
theorem p3MatPi_posDef (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ) :
    (p3MatPi sys w).PosDef := by
  rw [p3MatPi_apply]
  have hsum : (∑ k, Matrix.diagonal (sys.G *ᵥ w k) *
      (Matrix.diagonal (sys.G *ᵥ w k))ᴴ).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_self_mul_conjTranspose _
  exact Optimization.posDef_add_pos_smul_one hsum sys.hσvsq

private lemma equivChannel_diagonal_star_dotProduct (sys : ActiveRISSystem)
    (psi : Fin sys.N → ℂ) (k : Fin sys.K) (w_vec : Fin sys.M → ℂ) :
    star (equivChannel sys (Matrix.diagonal (star psi)) k) ⬝ᵥ w_vec =
      star (sys.h k) ⬝ᵥ w_vec +
        star psi ⬝ᵥ (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w_vec)) := by
  rw [star_equivChannel_dotProduct]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

private lemma re_dotProduct_diagonal_conjTranspose_mul_diagonal {N : ℕ}
    (u psi : Fin N → ℂ) :
    (star psi ⬝ᵥ ((Matrix.diagonal (star u) * Matrix.diagonal u) *ᵥ psi)).re =
      vecNormSq (Matrix.diagonal psi *ᵥ u) := by
  rw [Matrix.diagonal_mul_diagonal, vecNormSq_apply]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 : star (psi n) * (star (u n) * u n * psi n) =
      (psi n * star (psi n)) * (u n * star (u n)) := by ring
  rw [h1, Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]

private lemma re_dotProduct_diagonal_mul_conjTranspose {N : ℕ}
    (u psi : Fin N → ℂ) :
    (star psi ⬝ᵥ ((Matrix.diagonal u * (Matrix.diagonal u)ᴴ) *ᵥ psi)).re =
      vecNormSq (Matrix.diagonal (star psi) *ᵥ u) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, vecNormSq_apply]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 : star (psi n) * (u n * star (u n) * psi n) =
      (psi n * star (psi n)) * (u n * star (u n)) := by ring
  rw [h1, Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
    Complex.norm_conj]

/-- Active RIS reflect power for `Ψ = diag(ψ^H)` equals `Re(ψ^H Π ψ)`. -/
theorem risPower_diagonal_eq_re_dotProduct (sys : ActiveRISSystem)
    (psi : Fin sys.N → ℂ) (w : Fin sys.K → Fin sys.M → ℂ) :
    risPower sys (Matrix.diagonal (star psi)) w =
      (star psi ⬝ᵥ (p3MatPi sys w *ᵥ psi)).re := by
  rw [risPower_apply, p3MatPi_apply, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add,
    dotProduct_sum, Complex.add_re, Complex.re_sum, frobNormSq_diagonal, vecNormSq_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul, ← vecNormSq_eq_re_dotProduct, vecNormSq_apply]
  have hpsi : ∑ n, ‖star psi n‖ ^ 2 = ∑ n, ‖psi n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ by simp
  rw [hpsi, mul_comm sys.σvsq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (re_dotProduct_diagonal_mul_conjTranspose (sys.G *ᵥ w k) psi).symm

private lemma p3VecUpsilon_re_dotProduct_eq (sys : ActiveRISSystem)
    (psi : Fin sys.N → ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    (star (p3VecUpsilon sys w rho varpi) ⬝ᵥ psi).re =
      ∑ k, Real.sqrt (1 + rho k) *
          (star (varpi k) * (star psi ⬝ᵥ
            (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w k)))).re -
        ∑ k, ‖varpi k‖ ^ 2 * ∑ j,
          (star (star (sys.h k) ⬝ᵥ w j) *
            (star psi ⬝ᵥ (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w j)))).re := by
  have hre_comm : (star (p3VecUpsilon sys w rho varpi) ⬝ᵥ psi).re =
      (star psi ⬝ᵥ p3VecUpsilon sys w rho varpi).re := by
    rw [← Complex.conj_re (star (p3VecUpsilon sys w rho varpi) ⬝ᵥ psi), ← Complex.star_def,
      Matrix.star_dotProduct, star_star]
  rw [hre_comm, p3VecUpsilon_apply, dotProduct_sub, Complex.sub_re, dotProduct_sum,
    dotProduct_sum, Complex.re_sum, Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    have hdiag :
        Matrix.diagonal (star (varpi k) • star (sys.f k)) *ᵥ (sys.G *ᵥ w k) =
          star (varpi k) • (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w k)) := by
      funext n
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hdiag, dotProduct_smul, smul_eq_mul]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    have hvec :
        (∑ j, Matrix.vecMulVec (w j) (star (w j))) *ᵥ sys.h k =
          ∑ j, (star (w j) ⬝ᵥ sys.h k) • w j := by
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      funext m
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hvec, Matrix.mulVec_sum, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconj : star (star (sys.h k) ⬝ᵥ w j) = star (w j) ⬝ᵥ sys.h k := by
      rw [Matrix.star_dotProduct, star_star]
    rw [hconj]

private lemma p3MatOmega_quad_re_dotProduct_eq (sys : ActiveRISSystem)
    (psi : Fin sys.N → ℂ) (w : Fin sys.K → Fin sys.M → ℂ) (varpi : Fin sys.K → ℂ) :
    (star psi ⬝ᵥ (p3MatOmega sys w varpi *ᵥ psi)).re =
      ∑ k, ‖varpi k‖ ^ 2 * sys.σvsq *
          vecNormSq ((Matrix.diagonal (star psi))ᴴ *ᵥ sys.f k) +
        ∑ k, ‖varpi k‖ ^ 2 * ∑ j,
          ‖star psi ⬝ᵥ (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w j))‖ ^ 2 := by
  rw [p3MatOmega_apply, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec, dotProduct_add,
    dotProduct_sum, dotProduct_sum, Complex.add_re, Complex.re_sum, Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.diagonal_conjTranspose, star_star,
      re_dotProduct_diagonal_conjTranspose_mul_diagonal]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    congr 1
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set B : Matrix (Fin sys.N) (Fin sys.M) ℂ := Matrix.diagonal (star (sys.f k)) * sys.G
    have hBconj : Bᴴ = sys.Gᴴ * Matrix.diagonal (sys.f k) := by
      dsimp [B]
      rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, star_star]
    have hconj :
        Matrix.diagonal (star (sys.f k)) * sys.G * Matrix.vecMulVec (w j) (star (w j)) *
            sys.Gᴴ * Matrix.diagonal (sys.f k) =
          B * Matrix.vecMulVec (w j) (star (w j)) * Bᴴ := by
      rw [hBconj]
      simp only [B, Matrix.mul_assoc]
    have hmv :
        (B * Matrix.vecMulVec (w j) (star (w j)) * Bᴴ) *ᵥ psi =
          B *ᵥ (Matrix.vecMulVec (w j) (star (w j)) *ᵥ (Bᴴ *ᵥ psi)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hdp :
        star psi ⬝ᵥ (B *ᵥ (Matrix.vecMulVec (w j) (star (w j)) *ᵥ (Bᴴ *ᵥ psi))) =
          star (Bᴴ *ᵥ psi) ⬝ᵥ
            (Matrix.vecMulVec (w j) (star (w j)) *ᵥ (Bᴴ *ᵥ psi)) := by
      rw [Matrix.dotProduct_mulVec]
      nth_rw 1 [← Matrix.conjTranspose_conjTranspose B, ← Matrix.star_mulVec]
    have hv :
        star (w j) ⬝ᵥ (Bᴴ *ᵥ psi) =
          star (star psi ⬝ᵥ (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w j))) := by
      have h1 : star (w j) ⬝ᵥ (Bᴴ *ᵥ psi) = (star (w j) ᵥ* Bᴴ) ⬝ᵥ psi :=
        Matrix.dotProduct_mulVec _ _ _
      have h2 : star (w j) ᵥ* Bᴴ = star (B *ᵥ w j) := by rw [Matrix.star_mulVec]
      rw [h1, h2, Matrix.star_dotProduct]
      have hBw : B *ᵥ w j = Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w j) := by
        dsimp [B]
        rw [Matrix.mulVec_mulVec]
      rw [hBw]
    rw [hconj, hmv, hdp, re_dotProduct_vecMulVec_self_star, hv, norm_star]

/-- Exact additive equivalence between `fpSumRate` at `Ψ = diag(ψ^H)` and
`hermitianQuadraticObj` for `(P_3)`. -/
theorem fpSumRate_diagonal_eq_p3Obj_add (sys : ActiveRISSystem)
    (psi : Fin sys.N → ℂ) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) :
    fpSumRate sys (Matrix.diagonal (star psi)) w rho varpi =
      Optimization.hermitianQuadraticObj (p3MatOmega sys w varpi)
          (p3VecUpsilon sys w rho varpi) psi +
        ∑ k, (Real.log (1 + rho k) - rho k +
          2 * Real.sqrt (1 + rho k) * (star (varpi k) * (star (sys.h k) ⬝ᵥ w k)).re -
          ‖varpi k‖ ^ 2 * (∑ j, ‖star (sys.h k) ⬝ᵥ w j‖ ^ 2 + sys.σsq)) := by
  have hnorm_add (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [Optimization.hermitianQuadraticObj_apply, p3VecUpsilon_re_dotProduct_eq,
    p3MatOmega_quad_re_dotProduct_eq, fpSumRate_apply]
  let A (k : Fin sys.K) : ℝ :=
    Real.log (1 + rho k) - rho k +
      2 * Real.sqrt (1 + rho k) * (star (varpi k) * (star (sys.h k) ⬝ᵥ w k)).re -
      ‖varpi k‖ ^ 2 * (∑ j, ‖star (sys.h k) ⬝ᵥ w j‖ ^ 2 + sys.σsq)
  let B1 (k : Fin sys.K) : ℝ :=
    2 * (Real.sqrt (1 + rho k) * (star (varpi k) * (star psi ⬝ᵥ
      (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w k)))).re)
  let B2 (k : Fin sys.K) : ℝ :=
    2 * (‖varpi k‖ ^ 2 * ∑ j, (star (star (sys.h k) ⬝ᵥ w j) *
      (star psi ⬝ᵥ (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w j)))).re)
  let C1 (k : Fin sys.K) : ℝ :=
    ‖varpi k‖ ^ 2 * sys.σvsq * vecNormSq ((Matrix.diagonal (star psi))ᴴ *ᵥ sys.f k)
  let C2 (k : Fin sys.K) : ℝ :=
    ‖varpi k‖ ^ 2 * ∑ j,
      ‖star psi ⬝ᵥ (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w j))‖ ^ 2
  have hterm (k : Fin sys.K) :
      Real.log (1 + rho k) - rho k +
          fpInnerG sys (Matrix.diagonal (star psi)) w k (rho k) (varpi k) =
        A k + (B1 k - B2 k) - (C1 k + C2 k) := by
    dsimp only [A, B1, B2, C1, C2]
    rw [fpInnerG_apply]
    simp only [equivChannel_diagonal_star_dotProduct, mul_add, Complex.add_re]
    simp_rw [hnorm_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  calc
    ∑ k, Real.log (1 + rho k) - ∑ k, rho k +
        ∑ k, fpInnerG sys (Matrix.diagonal (star psi)) w k (rho k) (varpi k)
      = ∑ k, (Real.log (1 + rho k) - rho k +
          fpInnerG sys (Matrix.diagonal (star psi)) w k (rho k) (varpi k)) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    _ = ∑ k, (A k + (B1 k - B2 k) - (C1 k + C2 k)) :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∑ k, A k + (∑ k, B1 k - ∑ k, B2 k) - (∑ k, C1 k + ∑ k, C2 k) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 2 * (∑ k, Real.sqrt (1 + rho k) * (star (varpi k) * (star psi ⬝ᵥ
            (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w k)))).re -
          ∑ k, ‖varpi k‖ ^ 2 * ∑ j, (star (star (sys.h k) ⬝ᵥ w j) *
            (star psi ⬝ᵥ (Matrix.diagonal (star (sys.f k)) *ᵥ (sys.G *ᵥ w j)))).re) -
        (∑ k, C1 k + ∑ k, C2 k) + ∑ k, A k := by
          dsimp only [B1, B2]
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          ring

/-- For `0 < mu`, the KKT system matrix `Ω + μ Π` of `(P_3)` is strictly positive definite. -/
theorem p3SystemMatrix_posDef (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (varpi : Fin sys.K → ℂ) {mu : ℝ} (hmu : 0 < mu) :
    (p3SystemMatrix sys w varpi mu).PosDef := by
  rw [p3SystemMatrix_apply]
  exact Optimization.posDef_add_pos_smul_of_posDef
    (p3MatOmega_posSemidef sys w varpi) (p3MatPi_posDef sys w) hmu

/-- Stationarity identity `(Ω + μ Π) ψ^opt = υ` for `0 < mu`. -/
theorem p3SystemMatrix_mulVec_p3OptPsi (sys : ActiveRISSystem)
    (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ)
    {mu : ℝ} (hmu : 0 < mu) :
    p3SystemMatrix sys w varpi mu *ᵥ p3OptPsi sys w rho varpi mu =
      p3VecUpsilon sys w rho varpi := by
  have hpd := p3SystemMatrix_posDef sys w varpi hmu
  have hdet : IsUnit (p3SystemMatrix sys w varpi mu).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [p3OptPsi_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- KKT global optimality for `(P_3)` and `psi ↦ fpSumRate sys (diag(psi^H)) w rho varpi` over
all RIS-power-feasible `psi`. -/
theorem p3_kkt_optimal (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) {psi₀ : Fin sys.N → ℂ}
    (hris : risPower sys (Matrix.diagonal (star psi₀)) w ≤ sys.pAMax)
    {mu : ℝ} (hmu : 0 ≤ mu)
    (hstat : p3SystemMatrix sys w varpi mu *ᵥ psi₀ = p3VecUpsilon sys w rho varpi)
    (hcs : mu * (risPower sys (Matrix.diagonal (star psi₀)) w - sys.pAMax) = 0) :
    risPower sys (Matrix.diagonal (star psi₀)) w ≤ sys.pAMax ∧
      IsMaxOn (fun psi ↦ Optimization.hermitianQuadraticObj (p3MatOmega sys w varpi)
          (p3VecUpsilon sys w rho varpi) psi)
          {psi | risPower sys (Matrix.diagonal (star psi)) w ≤ sys.pAMax} psi₀ ∧
        IsMaxOn (fun psi ↦ fpSumRate sys (Matrix.diagonal (star psi)) w rho varpi)
          {psi | risPower sys (Matrix.diagonal (star psi)) w ≤ sys.pAMax} psi₀ := by
  have hpi : (p3MatPi sys w).PosSemidef := (p3MatPi_posDef sys w).posSemidef
  have hstat' :
      (p3MatOmega sys w varpi +
        ((0 : ℝ) : ℂ) • (1 : Matrix (Fin sys.N) (Fin sys.N) ℂ) +
        (mu : ℂ) • p3MatPi sys w) *ᵥ psi₀ = p3VecUpsilon sys w rho varpi := by
    simpa [p3SystemMatrix_apply] using hstat
  have hcs₂ :
      mu * ((star psi₀ ⬝ᵥ (p3MatPi sys w *ᵥ psi₀)).re - sys.pAMax) = 0 := by
    rwa [← risPower_diagonal_eq_re_dotProduct]
  have hmaxP3 :
      IsMaxOn (fun psi ↦ Optimization.hermitianQuadraticObj (p3MatOmega sys w varpi)
          (p3VecUpsilon sys w rho varpi) psi)
        {psi | risPower sys (Matrix.diagonal (star psi)) w ≤ sys.pAMax} psi₀ := by
    intro psi hpsi
    dsimp only
    have hpsi₂ : (star psi ⬝ᵥ (p3MatPi sys w *ᵥ psi)).re ≤ sys.pAMax := by
      rwa [← risPower_diagonal_eq_re_dotProduct]
    exact Optimization.hermitianQuadraticObj_le_of_kkt (p3MatOmega_posSemidef sys w varpi) hpi
      le_rfl hmu hstat' (zero_mul _) hcs₂
      (le_max_right (star psi₀ ⬝ᵥ psi₀).re (star psi ⬝ᵥ psi).re) hpsi₂
  refine ⟨hris, hmaxP3, fun psi hpsi ↦ ?_⟩
  change fpSumRate sys (Matrix.diagonal (star psi)) w rho varpi ≤
    fpSumRate sys (Matrix.diagonal (star psi₀)) w rho varpi
  have hmax_le := hmaxP3 hpsi
  change Optimization.hermitianQuadraticObj (p3MatOmega sys w varpi)
      (p3VecUpsilon sys w rho varpi) psi ≤
    Optimization.hermitianQuadraticObj (p3MatOmega sys w varpi)
      (p3VecUpsilon sys w rho varpi) psi₀ at hmax_le
  rw [fpSumRate_diagonal_eq_p3Obj_add, fpSumRate_diagonal_eq_p3Obj_add]
  linarith

/-- Closed-form `p3OptPsi` globally optimizes `(P_3)` and
`psi ↦ fpSumRate sys (diag(psi^H)) w rho varpi` when `0 < mu` and complementary slackness
holds (`C₂` feasibility follows from `0 < mu` and `hcs`). -/
theorem p3OptPsi_kkt_optimal (sys : ActiveRISSystem) (w : Fin sys.K → Fin sys.M → ℂ)
    (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ) {mu : ℝ} (hmu : 0 < mu)
    (hcs : mu * (risPower sys (Matrix.diagonal (star (p3OptPsi sys w rho varpi mu))) w -
      sys.pAMax) = 0) :
    risPower sys (Matrix.diagonal (star (p3OptPsi sys w rho varpi mu))) w ≤ sys.pAMax ∧
      IsMaxOn (fun psi ↦ Optimization.hermitianQuadraticObj (p3MatOmega sys w varpi)
          (p3VecUpsilon sys w rho varpi) psi)
          {psi | risPower sys (Matrix.diagonal (star psi)) w ≤ sys.pAMax}
          (p3OptPsi sys w rho varpi mu) ∧
        IsMaxOn (fun psi ↦ fpSumRate sys (Matrix.diagonal (star psi)) w rho varpi)
          {psi | risPower sys (Matrix.diagonal (star psi)) w ≤ sys.pAMax}
          (p3OptPsi sys w rho varpi mu) := by
  have hris :
      risPower sys (Matrix.diagonal (star (p3OptPsi sys w rho varpi mu))) w ≤ sys.pAMax := by
    have hsub :
        risPower sys (Matrix.diagonal (star (p3OptPsi sys w rho varpi mu))) w - sys.pAMax = 0 :=
      (mul_eq_zero.mp hcs).resolve_left hmu.ne'
    linarith
  exact p3_kkt_optimal sys w rho varpi hris hmu.le
    (p3SystemMatrix_mulVec_p3OptPsi sys w rho varpi hmu) hcs

/-- One full alternating cycle of Algorithm 1 (updating `ρ` via `rhoUpdateSharp`, `ϖ` via
`varpiUpdate`, `w` via a feasible KKT solution of `(P_2)`, and `ψ` via a feasible KKT solution of
`(P_3)`) monotonically does not decrease `fpSumRate` and preserves feasibility. -/
theorem algorithm1_cycle_monotone (sys : ActiveRISSystem)
    {psi_t psi_next : Fin sys.N → ℂ} {w_t w_next : Fin sys.K → Fin sys.M → ℂ}
    {rho_t : Fin sys.K → ℝ} {varpi_t : Fin sys.K → ℂ}
    (hρ_t : ∀ k, 0 ≤ rho_t k)
    (hfeas_t : IsFeasible sys (Matrix.diagonal (star psi_t)) w_t)
    (hfeas_mid : IsFeasible sys (Matrix.diagonal (star psi_t)) w_next)
    (hfeas_next : risPower sys (Matrix.diagonal (star psi_next)) w_next ≤ sys.pAMax)
    {lam1 lam2 mu : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmu : 0 ≤ mu)
    (hstat_w :
      p2SystemMatrix sys (Matrix.diagonal (star psi_t))
          (varpiUpdate sys (Matrix.diagonal (star psi_t)) w_t
            (rhoUpdateSharp sys (Matrix.diagonal (star psi_t)) w_t varpi_t))
          lam1 lam2 *ᵥ stackVec w_next =
        p2VecB sys (Matrix.diagonal (star psi_t))
          (rhoUpdateSharp sys (Matrix.diagonal (star psi_t)) w_t varpi_t)
          (varpiUpdate sys (Matrix.diagonal (star psi_t)) w_t
            (rhoUpdateSharp sys (Matrix.diagonal (star psi_t)) w_t varpi_t)))
    (hcs_w₁ : lam1 * (bsPower sys w_next - sys.pBsMax) = 0)
    (hcs_w₂ : lam2 * (risPower sys (Matrix.diagonal (star psi_t)) w_next - sys.pAMax) = 0)
    (hstat_psi :
      p3SystemMatrix sys w_next
          (varpiUpdate sys (Matrix.diagonal (star psi_t)) w_t
            (rhoUpdateSharp sys (Matrix.diagonal (star psi_t)) w_t varpi_t))
          mu *ᵥ psi_next =
        p3VecUpsilon sys w_next
          (rhoUpdateSharp sys (Matrix.diagonal (star psi_t)) w_t varpi_t)
          (varpiUpdate sys (Matrix.diagonal (star psi_t)) w_t
            (rhoUpdateSharp sys (Matrix.diagonal (star psi_t)) w_t varpi_t)))
    (hcs_psi : mu * (risPower sys (Matrix.diagonal (star psi_next)) w_next - sys.pAMax) = 0) :
    let Ψ_t := Matrix.diagonal (star psi_t)
    let Ψ_next := Matrix.diagonal (star psi_next)
    let rho_next := rhoUpdateSharp sys Ψ_t w_t varpi_t
    let varpi_next := varpiUpdate sys Ψ_t w_t rho_next
    IsFeasible sys Ψ_next w_next ∧
      fpSumRate sys Ψ_t w_t rho_t varpi_t ≤ fpSumRate sys Ψ_t w_t rho_next varpi_t ∧
      fpSumRate sys Ψ_t w_t rho_next varpi_t ≤ fpSumRate sys Ψ_t w_t rho_next varpi_next ∧
      fpSumRate sys Ψ_t w_t rho_next varpi_next ≤ fpSumRate sys Ψ_t w_next rho_next varpi_next ∧
      fpSumRate sys Ψ_t w_next rho_next varpi_next ≤
        fpSumRate sys Ψ_next w_next rho_next varpi_next := by
  dsimp only
  set Ψ_t := Matrix.diagonal (star psi_t)
  set Ψ_next := Matrix.diagonal (star psi_next)
  set rho_next := rhoUpdateSharp sys Ψ_t w_t varpi_t
  set varpi_next := varpiUpdate sys Ψ_t w_t rho_next
  refine ⟨(isFeasible_iff sys Ψ_next w_next).mpr ⟨(isFeasible_iff sys Ψ_t w_next |>.mp
    hfeas_mid).1, hfeas_next⟩, ?_, ?_, ?_, ?_⟩
  · exact isMaxOn_Ici_fpSumRate_rho sys Ψ_t w_t varpi_t hρ_t
  · exact isMax_fpSumRate_varpi sys Ψ_t w_t rho_next (Set.mem_univ varpi_t)
  · exact (p2_kkt_optimal sys Ψ_t rho_next varpi_next hfeas_mid hlam1 hlam2 hstat_w
      hcs_w₁ hcs_w₂).2.2 hfeas_t
  · exact (p3_kkt_optimal sys w_next rho_next varpi_next hfeas_next hmu hstat_psi
      hcs_psi).2.2 (isFeasible_iff sys Ψ_t w_next |>.mp hfeas_mid).2

/-- Joint non-vacuity witness on a genuine non-degenerate `ActiveRISSystem` (`M = N = K = 2`,
linearly independent user channels) where `p2OptW` (`0 < lam1`) and `p3OptPsi` (`0 < mu`) satisfy
feasibility and complementary slackness, realizing `p2OptW_kkt_optimal` and
`p3OptPsi_kkt_optimal`. -/
theorem exists_p2_p3_kkt_feasible_witness :
    ∃ (sys : ActiveRISSystem) (Ψ : Matrix (Fin sys.N) (Fin sys.N) ℂ)
      (w : Fin sys.K → Fin sys.M → ℂ) (rho : Fin sys.K → ℝ) (varpi : Fin sys.K → ℂ)
      (lam1 mu : ℝ),
      sys.M = 2 ∧ sys.N = 2 ∧ sys.K = 2 ∧
      0 < lam1 ∧ 0 < mu ∧
      IsFeasible sys Ψ (p2OptW sys Ψ rho varpi lam1 0) ∧
      lam1 * (bsPower sys (p2OptW sys Ψ rho varpi lam1 0) - sys.pBsMax) = 0 ∧
      risPower sys (Matrix.diagonal (star (p3OptPsi sys w rho varpi mu))) w ≤ sys.pAMax ∧
      mu * (risPower sys (Matrix.diagonal (star (p3OptPsi sys w rho varpi mu))) w -
        sys.pAMax) = 0 := by
  let sys : ActiveRISSystem :=
    { M := 2
      N := 2
      K := 2
      G := 1
      h := fun k m ↦ if k = m then 1 else 0
      f := fun k m ↦ if k = m then 1 else 0
      σsq := 1
      σvsq := 1
      pBsMax := 1 / 2
      pAMax := 1 / 40
      hσsq := one_pos
      hσvsq := one_pos
      hP_bs := by norm_num
      hP_a := by norm_num }
  let Ψ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 10 : ℂ) • 1
  let w : Fin 2 → Fin 2 → ℂ := fun k m ↦ if k = m then 1 / 2 else 0
  let rho : Fin 2 → ℝ := fun _ ↦ 0
  let varpi : Fin 2 → ℂ := fun _ ↦ 1
  have hp2_mat : p2SystemMatrix sys Ψ varpi (99 / 100) 0 = (11 / 5 : ℂ) • 1 := by
    ext i j
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [sys, Ψ, varpi, Matrix.vecMulVec_apply, Matrix.smul_mulVec] <;> norm_num
  have hp2_inv : (p2SystemMatrix sys Ψ varpi (99 / 100) 0)⁻¹ = (5 / 11 : ℂ) • 1 := by
    rw [hp2_mat]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hp2 : p2OptW sys Ψ rho varpi (99 / 100) 0 = w := by
    funext k m
    rw [p2OptW_apply, unstackVec_apply, hp2_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
    fin_cases k <;> fin_cases m <;>
      simp [sys, Ψ, rho, varpi, w, equivChannel_apply, Matrix.smul_mulVec] <;> norm_num
  have hbs : bsPower sys (p2OptW sys Ψ rho varpi (99 / 100) 0) = 1 / 2 := by
    rw [hp2]
    simp [sys, w, bsPower_apply, vecNormSq_apply, Fin.sum_univ_two]
    norm_num
  have hris2 : risPower sys Ψ (p2OptW sys Ψ rho varpi (99 / 100) 0) = 1 / 40 := by
    rw [hp2]
    simp [sys, Ψ, w, risPower_apply, frobNormSq_apply, vecNormSq_apply, Matrix.smul_mulVec,
      Fin.sum_univ_two]
    norm_num
  have hp3_mat : p3SystemMatrix sys w varpi 1 = (5 / 2 : ℂ) • 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [sys, w, varpi, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
        map_ofNat] <;> norm_num
  have hp3_inv : (p3SystemMatrix sys w varpi 1)⁻¹ = (2 / 5 : ℂ) • 1 := by
    rw [hp3_mat]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hpsi3 : p3OptPsi sys w rho varpi 1 = fun _ ↦ 1 / 10 := by
    funext i
    rw [p3OptPsi_apply, hp3_inv, Matrix.smul_mulVec, Matrix.one_mulVec]
    fin_cases i <;>
      simp [sys, w, rho, varpi, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hris3 : risPower sys (Matrix.diagonal (star (p3OptPsi sys w rho varpi 1))) w = 1 / 40 := by
    rw [hpsi3]
    simp [sys, w, risPower_apply, frobNormSq_apply, vecNormSq_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct]
    norm_num
  refine ⟨sys, Ψ, w, rho, varpi, 99 / 100, 1, rfl, rfl, rfl, by norm_num, one_pos, ?_, ?_, ?_, ?_⟩
  · rw [isFeasible_iff, hbs, hris2]
    norm_num [sys]
  · rw [hbs]
    norm_num [sys]
  · rw [hris3]
  · rw [hris3]
    norm_num [sys]

end Papers.arxiv_2103_15154
